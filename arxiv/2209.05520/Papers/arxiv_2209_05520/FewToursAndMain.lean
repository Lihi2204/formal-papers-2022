module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabrizio Grandoni, Claire Mathieu, Hang
   Zhou, "Unsplittable Euclidean Capacitated Vehicle Routing: A $(2+\epsilon)$-Approximation
   Algorithm", arXiv:2209.05520, https://arxiv.org/abs/2209.05520. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_05520.ManyTours
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2209_05520.BoundedDistance
import Papers.arxiv_2209_05520.PolyListUtils
import Papers.arxiv_2209_05520.QuadtreeDP

/-!
# Few-Tours Algorithm, General Algorithm, and Main Theorem (Sections 5 & 5.2)

Completes the formalization of `arXiv:2209.05520` under standard Lean axioms:

- `roundDemandsFew`, `fewPrefixStep`, `splitTourFew`, `algFewTours` (Algorithm 4,
  `main.tex:610-631`): rounds each demand down to an integer multiple of `1 / (2n)`, invokes the
  Arora–Asano bounded-tours PTAS (`arora_asano_bounded_tours`), and splits each tour into at most
  two feasible subtours preserving visit order.
- `thm_fewtours` (**Theorem 5**, `main.tex:604-608`): polynomial-time `(2 * (1 + ε))`-approximation
  when `OPT` has at most `2 * Γ` tours.
- `algMain` (Algorithm 3, `main.tex:416-429`) and `thm_general_demands` (**Theorem 3**,
  `main.tex:411-414`): polynomial-time `(2 + 300 * ε)`-approximation under `HasBoundedDistance ε`.
- `thm_main` (**Theorem 1**, `main.tex:117-121`): for every `ε > 0`, a deterministic
  polynomial-time `(2 + ε)`-approximation algorithm for unsplittable Euclidean CVRP.
- Unconditional non-degenerate joint-hypothesis non-vacuity witness theorems covering all main
  regimes.
-/

public section

namespace Papers.arxiv_2209_05520

open Turing.MultiTapeTM

/-! ### Demand Rounding for Algorithm 4 (`main.tex:614`) -/

/-- Rounds every terminal demand down to the largest integer multiple of `1 / (2n)` not exceeding
it (`main.tex:614`). -/
@[expose] def roundDemandsFew (x : RatCVRPInput) : RatCVRPInput :=
  let n := x.2.length
  if n = 0 then x
  else (x.1, x.2.map fun p => (p.1, (snapDemand n p.2 : ℚ) / ((2 * n : ℕ) : ℚ)))

private theorem computableInPolyTime_roundDemandsFew :
    ComputableInPolyTime roundDemandsFew encCVRPInput encCVRPInput := by
  have hdep := ComputableInPolyTime.fst encRatPoint (encList encTerminal)
  have hterms := ComputableInPolyTime.snd encRatPoint (encList encTerminal)
  have hn : ComputableInPolyTime (fun x : RatCVRPInput => x.2.length) encCVRPInput encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.length encTerminal).comp hterms)
  have hn0 : ComputableInPolyTime (fun x : RatCVRPInput => decide (x.2.length = 0))
      encCVRPInput encBool :=
    ComputableInPolyTime.decide_eq' hn
      (ComputableInPolyTime.const (encIn := encCVRPInput) (encOut := encNat) 0)
  let encP := encPair encCVRPInput encTerminal
  have hnP : ComputableInPolyTime (fun p : RatCVRPInput × (RatPoint × ℚ) => p.1.2.length)
      encP encNat :=
    hn.comp (ComputableInPolyTime.fst encCVRPInput encTerminal)
  have h2n : ComputableInPolyTime (fun p : RatCVRPInput × (RatPoint × ℚ) => 2 * p.1.2.length)
      encP encNat :=
    ComputableInPolyTime.binary_mul'
      (ComputableInPolyTime.const (encIn := encP) (encOut := encNat) 2) hnP
  have h2nQ : ComputableInPolyTime
      (fun p : RatCVRPInput × (RatPoint × ℚ) => ((2 * p.1.2.length : ℕ) : ℚ)) encP encRat :=
    ComputableInPolyTime.rat_natCast.comp h2n
  have hdP : ComputableInPolyTime (fun p : RatCVRPInput × (RatPoint × ℚ) => p.2.2) encP encRat :=
    (ComputableInPolyTime.snd encRatPoint encRat).comp
      (ComputableInPolyTime.snd encCVRPInput encTerminal)
  have hptP : ComputableInPolyTime (fun p : RatCVRPInput × (RatPoint × ℚ) => p.2.1)
      encP encRatPoint :=
    (ComputableInPolyTime.fst encRatPoint encRat).comp
      (ComputableInPolyTime.snd encCVRPInput encTerminal)
  have hsnap : ComputableInPolyTime
      (fun p : RatCVRPInput × (RatPoint × ℚ) => snapDemand p.1.2.length p.2.2) encP encNat :=
    computableInPolyTime_congr
      (computableInPolyTime_ratFloorNat.comp (ComputableInPolyTime.rat_mul' hdP h2nQ))
      fun _ => rfl
  have hnewD : ComputableInPolyTime
      (fun p : RatCVRPInput × (RatPoint × ℚ) =>
        (snapDemand p.1.2.length p.2.2 : ℚ) / ((2 * p.1.2.length : ℕ) : ℚ)) encP encRat :=
    ComputableInPolyTime.rat_div' (ComputableInPolyTime.rat_natCast.comp hsnap) h2nQ
  have hmapBody : ComputableInPolyTime
      (fun p : RatCVRPInput × (RatPoint × ℚ) =>
        (p.2.1, (snapDemand p.1.2.length p.2.2 : ℚ) / ((2 * p.1.2.length : ℕ) : ℚ)))
      encP encTerminal :=
    hptP.prod hnewD
  have hmapped := ComputableInPolyTime.mapWithInput
    (f := fun (x : RatCVRPInput) (p : RatPoint × ℚ) =>
      (p.1, (snapDemand x.2.length p.2 : ℚ) / ((2 * x.2.length : ℕ) : ℚ)))
    hterms hmapBody
  have hbranch := hdep.prod hmapped
  exact computableInPolyTime_congr
    (hn0.ite (ComputableInPolyTime.id' (encIn := encCVRPInput)) hbranch)
    fun x => by
      unfold roundDemandsFew
      by_cases h : x.2.length = 0 <;> simp [h]

private theorem roundDemandsFew_spec (x : RatCVRPInput) (hx : x.ValidNonneg)
    (hpos : 0 < x.2.length) :
    let xHat := roundDemandsFew x
    ∃ hxHat : xHat.ValidNonneg,
      (xHat.toInstance hxHat).n = x.2.length ∧
      (∀ i < x.2.length, (xHat.toInstance hxHat).posNat i = (x.toInstance hx).posNat i) ∧
      (∀ i < x.2.length,
        (xHat.toInstance hxHat).demandNat i ≤ (x.toInstance hx).demandNat i ∧
        (x.toInstance hx).demandNat i <
          (xHat.toInstance hxHat).demandNat i + 1 / ((2 * x.2.length : ℕ) : ℝ)) ∧
      (0 < xHat.2.length →
        ∀ p ∈ xHat.2, ∃ m : ℕ, p.2 = (m : ℚ) / ((2 * xHat.2.length : ℕ) : ℚ)) := by
  intro xHat
  have hne0 : x.2.length ≠ 0 := hpos.ne'
  have hxHat_eq : xHat =
      (x.1, x.2.map fun p =>
        (p.1, (snapDemand x.2.length p.2 : ℚ) / ((2 * x.2.length : ℕ) : ℚ))) := by
    dsimp only [xHat]; unfold roundDemandsFew; simp [hne0]
  have h2n_pos : 0 < 2 * x.2.length := by omega
  have h2nR : (0 : ℝ) < ((2 * x.2.length : ℕ) : ℝ) := by exact_mod_cast h2n_pos
  have h2nQ : (0 : ℚ) < ((2 * x.2.length : ℕ) : ℚ) := by exact_mod_cast h2n_pos
  have hbounds : ∀ p ∈ x.2,
      (0 : ℚ) ≤ (snapDemand x.2.length p.2 : ℚ) / ((2 * x.2.length : ℕ) : ℚ) ∧
      ((snapDemand x.2.length p.2 : ℚ) / ((2 * x.2.length : ℕ) : ℚ) : ℚ) ≤ p.2 ∧
      (p.2 : ℝ) < (((snapDemand x.2.length p.2 : ℚ) / ((2 * x.2.length : ℕ) : ℚ) : ℚ) : ℝ) +
        1 / ((2 * x.2.length : ℕ) : ℝ) := by
    intro p hp
    have hp0 : 0 ≤ p.2 := (hx p hp).1
    have hprod_nn : 0 ≤ p.2 * ((2 * x.2.length : ℕ) : ℚ) := mul_nonneg hp0 h2nQ.le
    obtain ⟨hlo, hhi⟩ := ratFloorNat_bounds hprod_nn
    have hlo' : (snapDemand x.2.length p.2 : ℝ) / ((2 * x.2.length : ℕ) : ℝ) ≤ (p.2 : ℝ) := by
      rw [div_le_iff₀ h2nR]; simpa [snapDemand_eq] using hlo
    have hhi' : (p.2 : ℝ) <
        (snapDemand x.2.length p.2 : ℝ) / ((2 * x.2.length : ℕ) : ℝ) +
          1 / ((2 * x.2.length : ℕ) : ℝ) := by
      rw [← add_div, lt_div_iff₀ h2nR]; simpa [snapDemand_eq] using hhi
    refine ⟨by positivity, ?_, ?_⟩
    · have hcast : (((snapDemand x.2.length p.2 : ℚ) / ((2 * x.2.length : ℕ) : ℚ) : ℚ) : ℝ) ≤
          (p.2 : ℝ) := by simpa using hlo'
      exact_mod_cast hcast
    · simpa using hhi'
  have hxHat_val : xHat.ValidNonneg := by
    intro p hp
    rw [hxHat_eq] at hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    have hb := hbounds q hq
    exact ⟨hb.1, hb.2.1.trans (hx q hq).2⟩
  refine ⟨hxHat_val, ?_, ?_, ?_, ?_⟩
  · change xHat.2.length = x.2.length
    rw [hxHat_eq]; simp
  · intro i hi
    have hiHat : i < (xHat.toInstance hxHat_val).n := by
      change i < xHat.2.length; rw [hxHat_eq]; simp [hi]
    rw [(xHat.toInstance hxHat_val).posNat_of_lt hiHat, (x.toInstance hx).posNat_of_lt hi]
    change ratPointToPlane (xHat.2[i]'hiHat).1 = ratPointToPlane (x.2[i]'hi).1
    simp [hxHat_eq]
  · intro i hi
    have hiHat : i < (xHat.toInstance hxHat_val).n := by
      change i < xHat.2.length; rw [hxHat_eq]; simp [hi]
    rw [(xHat.toInstance hxHat_val).demandNat_of_lt hiHat, (x.toInstance hx).demandNat_of_lt hi]
    change ((xHat.2[i]'hiHat).2 : ℝ) ≤ ((x.2[i]'hi).2 : ℝ) ∧
      ((x.2[i]'hi).2 : ℝ) < ((xHat.2[i]'hiHat).2 : ℝ) + 1 / ((2 * x.2.length : ℕ) : ℝ)
    have hb := hbounds (x.2[i]'hi) (List.getElem_mem hi)
    have hget : (xHat.2[i]'hiHat).2 =
        (snapDemand x.2.length (x.2[i]'hi).2 : ℚ) / ((2 * x.2.length : ℕ) : ℚ) := by
      simp [hxHat_eq]
    rw [hget]
    exact ⟨by exact_mod_cast hb.2.1, hb.2.2⟩
  · intro _ p hp
    have hlen : xHat.2.length = x.2.length := by rw [hxHat_eq]; simp
    rw [hxHat_eq] at hp
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp
    exact ⟨snapDemand x.2.length q.2, by rw [hlen]⟩

/-! ### Greedy Prefix Tour Splitting for Algorithm 4 (`main.tex:617-628`) -/

/-- Single step of greedy prefix selection collecting the longest prefix of scaled natural demands
summing to at most `D`. -/
@[expose] def fewPrefixStep (D : ℕ) (st : (ℕ × Bool) × List ℕ) (p : ℕ × ℕ) :
    (ℕ × Bool) × List ℕ :=
  if st.1.2 then st
  else if st.1.1 + p.2 ≤ D then ((st.1.1 + p.2, false), p.1 :: st.2)
  else ((st.1.1, true), st.2)

private theorem fewPrefix_spec (D : ℕ) (sorted : List (ℕ × ℕ)) :
    let res := sorted.foldl (fewPrefixStep D) ((0, false), [])
    ∃ pre suf : List (ℕ × ℕ),
      pre ++ suf = sorted ∧
      res.2.reverse = pre.map Prod.fst ∧
      (pre.map Prod.snd).sum ≤ D ∧
      (∀ p ps, suf = p :: ps → D < (pre.map Prod.snd).sum + p.2) := by
  let Inv (seen : List (ℕ × ℕ)) (st : (ℕ × Bool) × List ℕ) : Prop :=
    ∃ pre suf : List (ℕ × ℕ),
      pre ++ suf = seen ∧
      st.2.reverse = pre.map Prod.fst ∧
      st.1.1 = (pre.map Prod.snd).sum ∧
      st.1.1 ≤ D ∧
      (if st.1.2 then
        ∃ p ps, suf = p :: ps ∧ D < st.1.1 + p.2
      else suf = [])
  have hstep : ∀ (seen : List (ℕ × ℕ)) (st : (ℕ × Bool) × List ℕ) (a : ℕ × ℕ),
      Inv seen st → Inv (seen ++ [a]) (fewPrefixStep D st a) := by
    intro seen st a ⟨pre, suf, happ, hrev, hsum, hle, hflag⟩
    unfold fewPrefixStep
    cases hst : st.1.2 with
    | true =>
      simp only [hst, ↓reduceIte] at hflag ⊢
      obtain ⟨p, ps, hsuf, hgt⟩ := hflag
      refine ⟨pre, suf ++ [a], by rw [← List.append_assoc, happ], hrev, hsum, hle, ?_⟩
      simp only [hst, ↓reduceIte]
      exact ⟨p, ps ++ [a], by rw [hsuf, List.cons_append], hgt⟩
    | false =>
      simp only [hst, Bool.false_eq_true, ↓reduceIte] at hflag ⊢
      subst hflag
      simp only [List.append_nil] at happ
      split_ifs with hfit
      · refine ⟨pre ++ [a], [], by simp [happ], by simp [hrev],
          by simp [hsum], hfit, by simp⟩
      · refine ⟨pre, [a], by simp [happ], hrev, hsum, hle, ?_⟩
        exact ⟨a, [], rfl, Nat.lt_of_not_le hfit⟩
  have hfold : ∀ (l seen : List (ℕ × ℕ)) (st : (ℕ × Bool) × List ℕ),
      Inv seen st → Inv (seen ++ l) (l.foldl (fewPrefixStep D) st) := by
    intro l; induction l with
    | nil => intro seen st h; simpa using h
    | cons a as ih =>
      intro seen st h
      simpa [List.foldl_cons, List.append_assoc] using
        ih (seen ++ [a]) (fewPrefixStep D st a) (hstep seen st a h)
  have hinit : Inv [] ((0, false), []) := ⟨[], [], rfl, rfl, rfl, Nat.zero_le D, by simp⟩
  have hres := hfold sorted [] ((0, false), []) hinit
  simp only [List.nil_append] at hres
  obtain ⟨pre, suf, happ, hrev, hsum, hle, hflag⟩ := hres
  refine ⟨pre, suf, happ, hrev, hsum ▸ hle, ?_⟩
  intro p ps hsuf
  cases hfl : (sorted.foldl (fewPrefixStep D) ((0, false), [])).1.2 with
  | false =>
    simp only [hfl, Bool.false_eq_true, ↓reduceIte] at hflag
    rw [hflag] at hsuf; exact nomatch hsuf
  | true =>
    simp only [hfl, ↓reduceIte] at hflag
    obtain ⟨p', ps', hsuf', hgt⟩ := hflag
    rw [hsuf] at hsuf'
    have hp : p = p' := (List.cons.inj hsuf').1
    rw [hp, ← hsum]; exact hgt

private theorem length_encPair_eq' {α β : Type} (encA : α ↪ List Bool) (encB : β ↪ List Bool)
    (a : α) (b : β) :
    (encPair encA encB (a, b)).length = 2 * (encA a).length + 1 + (encB b).length := by
  simp [encPair, List.length_append, frame]; omega

private theorem length_encNat_add_le' (a b : ℕ) :
    (encNat (a + b)).length ≤ (encNat a).length + (encNat b).length + 1 := by
  simp only [encNat_apply, Nat.size_eq_bits_len]
  have := Nat.size_add_le a b
  omega

private theorem computableInPolyTime_fewPrefix :
    ComputableInPolyTime
      (fun q : ℕ × List (ℕ × ℕ) => (q.2.foldl (fewPrefixStep q.1) ((0, false), [])).2)
      (encPair encNat (encList (encPair encNat encNat))) (encList encNat) := by
  let encItem := encPair encNat encNat
  let encSt := encPair (encPair encNat encBool) (encList encNat)
  let encIn := encPair encNat (encList encItem)
  let encStep := encPair (encPair encNat encSt) encItem
  have hstep : ComputableInPolyTime
      (fun r : (ℕ × ((ℕ × Bool) × List ℕ)) × (ℕ × ℕ) => fewPrefixStep r.1.1 r.1.2 r.2)
      encStep encSt := by
    have hD := (ComputableInPolyTime.fst encNat encSt).comp
      (ComputableInPolyTime.fst (encPair encNat encSt) encItem)
    have hst := (ComputableInPolyTime.snd encNat encSt).comp
      (ComputableInPolyTime.fst (encPair encNat encSt) encItem)
    have hsum := (ComputableInPolyTime.fst encNat encBool).comp
      ((ComputableInPolyTime.fst (encPair encNat encBool) (encList encNat)).comp hst)
    have hstop := (ComputableInPolyTime.snd encNat encBool).comp
      ((ComputableInPolyTime.fst (encPair encNat encBool) (encList encNat)).comp hst)
    have hacc := (ComputableInPolyTime.snd (encPair encNat encBool) (encList encNat)).comp hst
    have hp := ComputableInPolyTime.snd (encPair encNat encSt) encItem
    have hp1 := (ComputableInPolyTime.fst encNat encNat).comp hp
    have hp2 := (ComputableInPolyTime.snd encNat encNat).comp hp
    have hnewSum := ComputableInPolyTime.binary_add' hsum hp2
    have hfit := ComputableInPolyTime.binary_le' hnewSum hD
    have hbrAdd := (hnewSum.prod
      (ComputableInPolyTime.const (encIn := encStep) (encOut := encBool) false)).prod
      (ComputableInPolyTime.cons' hp1 hacc)
    have hbrStop := (hsum.prod
      (ComputableInPolyTime.const (encIn := encStep) (encOut := encBool) true)).prod hacc
    exact computableInPolyTime_congr (hstop.ite hst (hfit.ite hbrAdd hbrStop)) fun r => by
      unfold fewPrefixStep
      dsimp only [Function.comp_apply]
      by_cases hs : r.1.2.1.2 = true
      · simp only [hs, ↓reduceIte]
      · simp only [hs, Bool.false_eq_true, ↓reduceIte]
        by_cases hle : r.1.2.1.1 + r.2.2 ≤ r.1.1
        · simp only [hle, decide_true, ↓reduceIte]
        · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte]
  have hpoly : PolyBounded (fun q : ℕ × List (ℕ × ℕ) => (encIn q).length)
      (fun q : ℕ × List (ℕ × ℕ) => 12 * (encIn q).length + 24) :=
    ((PolyBounded.const 12).mul (ComputableInPolyTime.id' (encIn := encIn)).polyBounded_length).add
      (PolyBounded.const 24)
  have hfold := ComputableInPolyTime.foldlWith_of_bounded_growth
    (encIn := encIn) (encP := encNat) (encA := encItem) (encB := encSt) (encL := encList encItem)
    (par := fun q : ℕ × List (ℕ × ℕ) => q.1)
    (list := fun q : ℕ × List (ℕ × ℕ) => q.2)
    (init := fun _ : ℕ × List (ℕ × ℕ) => ((0, false), ([] : List ℕ)))
    (step := fewPrefixStep)
    (ComputableInPolyTime.fst encNat (encList encItem))
    (ComputableInPolyTime.snd encNat (encList encItem))
    (ComputableInPolyTime.const (encIn := encIn) (encOut := encSt) ((0, false), []))
    hstep hpoly
    (fun q st item hitem => by
      have hit_le : (encItem item).length ≤ (encList encItem q.2).length :=
        length_le_encList_of_mem encItem hitem
      have hlist_le : (encList encItem q.2).length ≤ (encIn q).length := by
        dsimp only [encIn]; rw [length_encPair_eq']; omega
      have hit_in : (encItem item).length ≤ (encIn q).length := hit_le.trans hlist_le
      have hp1_le : (encNat item.1).length ≤ (encItem item).length := by
        dsimp only [encItem]; rw [length_encPair_eq']; omega
      have hp2_le : (encNat item.2).length ≤ (encItem item).length := by
        dsimp only [encItem]; rw [length_encPair_eq']; omega
      have hbool : ∀ b : Bool, (encBool b).length = 1 := fun b => by cases b <;> rfl
      have hst_len : (encSt st).length =
          2 * (2 * (encNat st.1.1).length + 1 + 1) + 1 + (encList encNat st.2).length := by
        dsimp only [encSt]; rw [length_encPair_eq', length_encPair_eq', hbool]
      unfold fewPrefixStep
      split_ifs
      · omega
      · have hadd := length_encNat_add_le' st.1.1 item.2
        have hcons : (encList encNat (item.1 :: st.2)).length =
            2 * (encNat item.1).length + 1 + (encList encNat st.2).length := by
          simp only [length_encList, List.map_cons, List.sum_cons]
        dsimp only [encSt]
        rw [length_encPair_eq', length_encPair_eq', hbool, hcons, hst_len]
        omega
      · dsimp only [encSt]
        rw [length_encPair_eq', length_encPair_eq', hbool, hst_len]
        omega)
  exact computableInPolyTime_congr
    ((ComputableInPolyTime.snd (encPair encNat encBool) (encList encNat)).comp hfold)
    fun _ => rfl

/-- Splits a single tour `t` of `S_hat` into at most two visit-order-preserving feasible subtours
by greedily packing terminals in non-increasing order of unrounded demand (`main.tex:618-626`). -/
@[expose] def splitTourFew (D : ℕ) (x : RatCVRPInput) (t : List ℕ) : CVRPSolution :=
  let tagged := t.map fun i => (i, natDem D (x.2.getD i ((0, 0), 0)).2)
  let sorted := (sortByKey (fun p : ℕ × ℕ => (p.2 : ℚ)) tagged).reverse
  let topSet := (sorted.foldl (fewPrefixStep D) ((0, false), [])).2
  let t₁ := t.filter fun i => topSet.any fun j => decide (i = j)
  let t₂ := t.filter fun i => !(topSet.any fun j => decide (i = j))
  if t₂.isEmpty then [t₁] else [t₁, t₂]

/-- **Algorithm 4 (`alg:fewtours`, `main.tex:610-631`)**:
Rounds demands down to multiples of `1 / (2n)`, runs `algArora`, and splits every tour via
`splitTourFew`. -/
@[expose] def algFewTours (algArora : RatCVRPInput → CVRPSolution) (x : RatCVRPInput) :
    CVRPSolution :=
  if x.2.isEmpty then []
  else
    let D := demandCommonDen x
    let S_hat := algArora (roundDemandsFew x)
    S_hat.flatMap (splitTourFew D x)

private theorem computableInPolyTime_splitTourFew :
    ComputableInPolyTime
      (fun p : (ℕ × RatCVRPInput) × List ℕ => splitTourFew p.1.1 p.1.2 p.2)
      (encPair (encPair encNat encCVRPInput) (encList encNat)) encCVRPSolution := by
  let encP := encPair encNat encCVRPInput
  let encIn := encPair encP (encList encNat)
  let encItem := encPair encNat encNat
  have hD : ComputableInPolyTime (fun p : (ℕ × RatCVRPInput) × List ℕ => p.1.1) encIn encNat :=
    (ComputableInPolyTime.fst encNat encCVRPInput).comp
      (ComputableInPolyTime.fst encP (encList encNat))
  have hX : ComputableInPolyTime (fun p : (ℕ × RatCVRPInput) × List ℕ => p.1.2)
      encIn encCVRPInput :=
    (ComputableInPolyTime.snd encNat encCVRPInput).comp
      (ComputableInPolyTime.fst encP (encList encNat))
  have hT : ComputableInPolyTime (fun p : (ℕ × RatCVRPInput) × List ℕ => p.2)
      encIn (encList encNat) :=
    ComputableInPolyTime.snd encP (encList encNat)
  have hterms : ComputableInPolyTime (fun p : (ℕ × RatCVRPInput) × List ℕ => p.1.2.2)
      encIn (encList encTerminal) :=
    (ComputableInPolyTime.snd encRatPoint (encList encTerminal)).comp hX
  have htagBody : ComputableInPolyTime
      (fun r : ((ℕ × RatCVRPInput) × List ℕ) × ℕ =>
        (r.2, natDem r.1.1.1 (r.1.1.2.2.getD r.2 ((0, 0), 0)).2))
      (encPair encIn encNat) encItem := by
    have hget := ComputableInPolyTime.listGetD_binary (encA := encTerminal)
      (encL := encList encTerminal) ((0, 0), (0 : ℚ))
      (hterms.comp (ComputableInPolyTime.fst encIn encNat))
      (ComputableInPolyTime.snd encIn encNat)
    have hnd := computableInPolyTime_natDem.comp
      ((hD.comp (ComputableInPolyTime.fst encIn encNat)).prod
        ((ComputableInPolyTime.snd encRatPoint encRat).comp hget))
    exact (ComputableInPolyTime.snd encIn encNat).prod hnd
  have htagged : ComputableInPolyTime
      (fun p : (ℕ × RatCVRPInput) × List ℕ =>
        p.2.map fun i => (i, natDem p.1.1 (p.1.2.2.getD i ((0, 0), 0)).2))
      encIn (encList encItem) :=
    computableInPolyTime_congr (ComputableInPolyTime.mapWithInput hT htagBody) fun _ => rfl
  have hkey : ComputableInPolyTime (fun q : ℕ × ℕ => (q.2 : ℚ)) encItem encRat :=
    ComputableInPolyTime.rat_natCast.comp (ComputableInPolyTime.snd encNat encNat)
  have hsorted : ComputableInPolyTime
      (fun p : (ℕ × RatCVRPInput) × List ℕ =>
        (sortByKey (fun q : ℕ × ℕ => (q.2 : ℚ))
          (p.2.map fun i => (i, natDem p.1.1 (p.1.2.2.getD i ((0, 0), 0)).2))).reverse)
      encIn (encList encItem) :=
    computableInPolyTime_congr
      ((ComputableInPolyTime.listReverse encItem).comp
        ((computableInPolyTime_sortByKey hkey).comp htagged))
      fun _ => rfl
  have htop : ComputableInPolyTime
      (fun p : (ℕ × RatCVRPInput) × List ℕ =>
        (((sortByKey (fun q : ℕ × ℕ => (q.2 : ℚ))
          (p.2.map fun i => (i, natDem p.1.1 (p.1.2.2.getD i ((0, 0), 0)).2))).reverse).foldl
          (fewPrefixStep p.1.1) ((0, false), [])).2)
      encIn (encList encNat) :=
    computableInPolyTime_congr (computableInPolyTime_fewPrefix.comp (hD.prod hsorted)) fun _ => rfl
  -- Membership predicate `topSet.any fun j => decide (i = j)`
  have hmemPred : ComputableInPolyTime
      (fun r : ((ℕ × RatCVRPInput) × List ℕ) × ℕ =>
        (((sortByKey (fun q : ℕ × ℕ => (q.2 : ℚ))
          (r.1.2.map fun i => (i, natDem r.1.1.1 (r.1.1.2.2.getD i ((0, 0), 0)).2))).reverse).foldl
          (fewPrefixStep r.1.1.1) ((0, false), [])).2.any fun j => decide (r.2 = j))
      (encPair encIn encNat) encBool := by
    let encR := encPair encIn encNat
    have hlist := htop.comp (ComputableInPolyTime.fst encIn encNat)
    have htest : ComputableInPolyTime
        (fun s : (((ℕ × RatCVRPInput) × List ℕ) × ℕ) × ℕ => decide (s.1.2 = s.2))
        (encPair encR encNat) encBool :=
      ComputableInPolyTime.decide_eq'
        ((ComputableInPolyTime.snd encIn encNat).comp (ComputableInPolyTime.fst encR encNat))
        (ComputableInPolyTime.snd encR encNat)
    exact computableInPolyTime_congr (ComputableInPolyTime.anyWithInput hlist htest) fun _ => rfl
  have hnmemPred : ComputableInPolyTime
      (fun r : ((ℕ × RatCVRPInput) × List ℕ) × ℕ =>
        !((((sortByKey (fun q : ℕ × ℕ => (q.2 : ℚ))
          (r.1.2.map fun i => (i, natDem r.1.1.1 (r.1.1.2.2.getD i ((0, 0), 0)).2))).reverse).foldl
          (fewPrefixStep r.1.1.1) ((0, false), [])).2.any fun j => decide (r.2 = j)))
      (encPair encIn encNat) encBool :=
    ComputableInPolyTime.bool_not.comp hmemPred
  have ht1 := ComputableInPolyTime.filterWithInput
    (test := fun (p : (ℕ × RatCVRPInput) × List ℕ) (i : ℕ) =>
      (((sortByKey (fun q : ℕ × ℕ => (q.2 : ℚ))
        (p.2.map fun j => (j, natDem p.1.1 (p.1.2.2.getD j ((0, 0), 0)).2))).reverse).foldl
        (fewPrefixStep p.1.1) ((0, false), [])).2.any fun j => decide (i = j))
    hT hmemPred
  have ht2 := ComputableInPolyTime.filterWithInput
    (test := fun (p : (ℕ × RatCVRPInput) × List ℕ) (i : ℕ) =>
      !((((sortByKey (fun q : ℕ × ℕ => (q.2 : ℚ))
        (p.2.map fun j => (j, natDem p.1.1 (p.1.2.2.getD j ((0, 0), 0)).2))).reverse).foldl
        (fewPrefixStep p.1.1) ((0, false), [])).2.any fun j => decide (i = j)))
    hT hnmemPred
  have ht2Empty := (ComputableInPolyTime.listIsEmpty' encNat).comp ht2
  have hnil : ComputableInPolyTime
      (fun _ : (ℕ × RatCVRPInput) × List ℕ => ([] : CVRPSolution)) encIn encCVRPSolution :=
    ComputableInPolyTime.const (encIn := encIn) (encOut := encCVRPSolution) []
  have hbr1 := ComputableInPolyTime.cons' ht1 hnil
  have hbr2 := ComputableInPolyTime.cons' ht1 (ComputableInPolyTime.cons' ht2 hnil)
  exact computableInPolyTime_congr (ht2Empty.ite hbr1 hbr2) fun p => by
    unfold splitTourFew; rfl

private theorem computableInPolyTime_algFewTours {algArora : RatCVRPInput → CVRPSolution}
    (halg : ComputableInPolyTime algArora encCVRPInput encCVRPSolution) :
    ComputableInPolyTime (algFewTours algArora) encCVRPInput encCVRPSolution := by
  have hterms := ComputableInPolyTime.snd encRatPoint (encList encTerminal)
  have hempty : ComputableInPolyTime (fun x : RatCVRPInput => x.2.isEmpty) encCVRPInput encBool :=
    computableInPolyTime_congr ((ComputableInPolyTime.listIsEmpty' encTerminal).comp hterms)
      fun _ => rfl
  have hD := computableInPolyTime_demandCommonDen
  have hShat := halg.comp computableInPolyTime_roundDemandsFew
  have hsplitArg : ComputableInPolyTime
      (fun r : RatCVRPInput × List ℕ => splitTourFew (demandCommonDen r.1) r.1 r.2)
      (encPair encCVRPInput (encList encNat)) encCVRPSolution :=
    computableInPolyTime_congr
      (computableInPolyTime_splitTourFew.comp
        (((hD.comp (ComputableInPolyTime.fst encCVRPInput (encList encNat))).prod
          (ComputableInPolyTime.fst encCVRPInput (encList encNat))).prod
          (ComputableInPolyTime.snd encCVRPInput (encList encNat))))
      fun _ => rfl
  have hbody := ComputableInPolyTime.flatMapWithInput
    (f := fun (x : RatCVRPInput) (t : List ℕ) => splitTourFew (demandCommonDen x) x t)
    hShat hsplitArg
  exact computableInPolyTime_congr
    (hempty.ite (ComputableInPolyTime.const (encIn := encCVRPInput) (encOut := encCVRPSolution) [])
      hbody)
    fun x => by
      unfold algFewTours
      by_cases h : x.2.isEmpty = true
      · simp only [h, ↓reduceIte]
      · simp only [h, Bool.false_eq_true, ↓reduceIte]; rfl

/-! ### Theorem 5 (`thm:fewtours`, `main.tex:604-608`) -/

/-- General bounded-tours version of Theorem 5 (`algFewTours`): for every `K : ℕ` and `ε > 0`,
there is a deterministic polynomial-time `(2 * (1 + ε))`-approximation algorithm whenever an
optimal solution has at most `K` tours. -/
theorem thm_fewtours_general (K : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ alg : RatCVRPInput → CVRPSolution,
      IsPolyTimeApprox
        (fun x => ∀ hx : x.ValidNonneg,
          ∃ OPT, IsOptimal (x.toInstance hx) OPT ∧ OPT.length ≤ K)
        (2 * (1 + ε)) alg := by
  let K' : ℕ := max 1 (2 * K)
  obtain ⟨algArora, halgArora_pt, halgArora_spec⟩ := arora_asano_bounded_tours (K := K') hε
  refine ⟨algFewTours algArora, computableInPolyTime_algFewTours halgArora_pt, ?_⟩
  intro x hx hP
  set I := x.toInstance hx
  by_cases hemp : x.2.isEmpty = true
  · have hnil : x.2 = [] := by cases hx2 : x.2 <;> simp [hx2] at hemp; rfl
    have hn0 : I.n = 0 := by simp [I, hnil]
    have hout : algFewTours algArora x = [] := by simp [algFewTours, hemp]
    rw [hout]
    refine ⟨⟨(fun _ h => nomatch h), by simp [hn0], (fun _ h => nomatch h)⟩, ?_⟩
    rw [solCost_nil]; exact mul_nonneg (by linarith) (opt_nonneg I)
  · have hpos : 0 < x.2.length := by
      cases hx2 : x.2 with
      | nil => simp [hx2] at hemp
      | cons _ _ => simp
    have hIpos : 0 < I.n := hpos
    set xHat := roundDemandsFew x
    obtain ⟨hxHat, hnHat, hposHat, hdemHat, hmultHat⟩ := roundDemandsFew_spec x hx hpos
    set IHat := xHat.toInstance hxHat
    have hnHat' : IHat.n = I.n := hnHat
    have hdep_eq : IHat.depot = I.depot := by
      have hne0 : x.2.length ≠ 0 := hpos.ne'
      change ratPointToPlane xHat.1 = ratPointToPlane x.1
      dsimp only [xHat]; unfold roundDemandsFew; simp [hne0]
    have hcost_same : ∀ S : CVRPSolution, (∀ t ∈ S, ∀ i ∈ t, i < I.n) →
        solCost IHat S = solCost I S := fun S hS => by
      rw [solCost_eq, solCost_eq]; congr 1
      refine List.map_congr_left fun t ht => ?_
      rw [tourCost_eq, tourCost_eq, hdep_eq]; congr 1
      exact List.map_congr_left fun i hi => hposHat i (hS t ht i hi)
    have hfeas_hat : ∀ S : CVRPSolution, Feasible I S → Feasible IHat S := fun S hS =>
      ⟨hS.nonempty_tours, hnHat.symm ▸ hS.covers_exact, fun t ht => by
        have hcap := hS.cap t ht
        rw [tourDemand_eq] at hcap ⊢
        exact (List.sum_le_sum fun i hi => (hdemHat i (hS.mem_lt ht hi)).1).trans hcap⟩
    obtain ⟨OPT_I, hOPT_I, hOPT_I_len⟩ := hP hx
    have hopt_hat_le : opt IHat ≤ opt I := by
      rw [← hOPT_I.2, ← hcost_same OPT_I fun t ht i hi => hOPT_I.1.mem_lt ht hi]
      exact opt_le_solCost (hfeas_hat OPT_I hOPT_I.1)
    have hYhat_le : IHat.totalDemand ≤ (K : ℝ) := by
      have h1 : IHat.totalDemand ≤ I.totalDemand := by
        rw [← sum_map_demandNat_range IHat, ← sum_map_demandNat_range I, hnHat]
        exact List.sum_le_sum fun i hi => (hdemHat i (List.mem_range.mp hi)).1
      have h2 : I.totalDemand ≤ (OPT_I.length : ℝ) := totalDemand_le_length hOPT_I.1
      have h3 : (OPT_I.length : ℝ) ≤ (K : ℝ) := by exact_mod_cast hOPT_I_len
      linarith
    have hOPT_hat_ex : ∃ OPT_H : CVRPSolution, IsOptimal IHat OPT_H ∧ OPT_H.length ≤ K' := by
      by_cases hY1 : 1 ≤ IHat.totalDemand
      · obtain ⟨OPT_H, hOPT_H, _, hlen_le⟩ := exists_optimal_numTours_bounds hY1
        refine ⟨OPT_H, hOPT_H, ?_⟩
        have h2K : (OPT_H.length : ℝ) ≤ ((2 * K : ℕ) : ℝ) := by push_cast; linarith
        have h2Kn : OPT_H.length ≤ 2 * K := by exact_mod_cast h2K
        exact h2Kn.trans (le_max_right 1 _)
      · push Not at hY1
        obtain ⟨S0, hS0, hS0_eq⟩ := exists_optimal IHat
        have hne_fl : S0.flatten ≠ [] := by
          intro hnil
          have := hS0.covers_exact.length_eq
          rw [hnil, List.length_nil, List.length_range, hnHat] at this; omega
        have hfeas1 : Feasible IHat [S0.flatten] := by
          refine ⟨fun t ht => by simp only [List.mem_singleton] at ht; exact ht ▸ hne_fl,
            by simpa using hS0.covers_exact, fun t ht => ?_⟩
          simp only [List.mem_singleton] at ht; subst ht
          rw [tourDemand_eq, (hS0.covers_exact.map IHat.demandNat).sum_eq,
            sum_map_demandNat_range IHat]
          linarith
        have hcost1 : solCost IHat [S0.flatten] ≤ solCost IHat S0 := by
          rw [solCost_cons, solCost_nil, add_zero]
          have hcat : ∀ L : List (List ℕ), tourCost IHat L.flatten ≤ solCost IHat L := by
            intro L; induction L with
            | nil => simp [tourCost_nil]
            | cons u us ih =>
              rw [List.flatten_cons, solCost_cons, tourCost_eq, List.map_append]
              have h1 := tourCostPoints_append_le IHat.depot
                (u.map IHat.posNat) (us.flatten.map IHat.posNat)
              rw [← tourCost_eq, ← tourCost_eq] at h1; linarith
          exact hcat S0
        exact ⟨[S0.flatten],
          ⟨hfeas1, le_antisymm (hcost1.trans hS0_eq.le) (opt_le_solCost hfeas1)⟩,
          le_max_left 1 _⟩
    obtain ⟨hShat_feas, _, hShat_cost⟩ := halgArora_spec xHat hxHat hmultHat hOPT_hat_ex
    set D := demandCommonDen x
    have hD_pos : 0 < D := demandCommonDen_pos x
    have hDR_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos
    have hnd_eq : ∀ i < I.n,
        ((natDem D (x.2.getD i ((0, 0), 0)).2 : ℕ) : ℝ) / (D : ℝ) = I.demandNat i := fun i hi => by
      rw [getD_of_lt _ _ hi, I.demandNat_of_lt hi]
      exact natDem_div_eq_real hD_pos (hx _ (List.getElem_mem hi)).1
        (dvd_demandCommonDen_of_mem (List.getElem_mem hi))
    have hnd_le_D : ∀ i < I.n, natDem D (x.2.getD i ((0, 0), 0)).2 ≤ D := fun i hi => by
      have h1 : ((natDem D (x.2.getD i ((0, 0), 0)).2 : ℕ) : ℝ) / (D : ℝ) ≤ 1 := by
        rw [hnd_eq i hi]; exact I.demandNat_le_one i
      rw [div_le_one hDR_pos] at h1
      exact_mod_cast h1
    set S_hat := algArora xHat
    have hShat_nd : S_hat.flatten.Nodup :=
      hShat_feas.covers_exact.nodup_iff.mpr List.nodup_range
    -- Per-tour properties of `splitTourFew D x t` for every `t ∈ S_hat`.
    have hsplit_tour : ∀ t ∈ S_hat,
        (∀ u ∈ splitTourFew D x t, u ≠ []) ∧
        (splitTourFew D x t).flatten.Perm t ∧
        (∀ u ∈ splitTourFew D x t, tourDemand I u ≤ 1) ∧
        solCost I (splitTourFew D x t) ≤ 2 * tourCost I t := by
      intro t ht
      have ht_ne : t ≠ [] := hShat_feas.nonempty_tours t ht
      have ht_nd : t.Nodup := (List.nodup_flatten.mp hShat_nd).1 t ht
      have ht_lt : ∀ i ∈ t, i < I.n := fun i hi => by
        have hlt : i < IHat.n := hShat_feas.mem_lt ht hi
        omega
      have ht_len_le : t.length ≤ I.n := by
        have hsub : t.toFinset ⊆ (List.range I.n).toFinset := fun i hi =>
          List.mem_toFinset.mpr (List.mem_range.mpr (ht_lt i (List.mem_toFinset.mp hi)))
        have hc := Finset.card_le_card hsub
        rw [List.toFinset_card_of_nodup ht_nd, List.toFinset_card_of_nodup List.nodup_range,
          List.length_range] at hc
        exact hc
      have ht_dem_le_32 : tourDemand I t ≤ 3 / 2 := by
        have hcap := hShat_feas.cap t ht
        rw [tourDemand_eq] at hcap ⊢
        have h1 : (t.map I.demandNat).sum ≤
            (t.map fun i => IHat.demandNat i + 1 / ((2 * x.2.length : ℕ) : ℝ)).sum :=
          List.sum_le_sum fun i hi => (hdemHat i (ht_lt i hi)).2.le
        have hadd : ∀ l : List ℕ,
            (l.map fun i => IHat.demandNat i + 1 / ((2 * x.2.length : ℕ) : ℝ)).sum =
              (l.map IHat.demandNat).sum +
                (l.length : ℝ) * (1 / ((2 * x.2.length : ℕ) : ℝ)) := by
          intro l; induction l with
          | nil => simp
          | cons a as ih =>
            simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one,
              ih]
            ring
        rw [hadd] at h1
        have h2nR : (0 : ℝ) < ((2 * x.2.length : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 0 < 2 * x.2.length)
        have hfrac : (t.length : ℝ) * (1 / ((2 * x.2.length : ℕ) : ℝ)) ≤ 1 / 2 := by
          rw [mul_one_div, div_le_div_iff₀ h2nR two_pos]
          have : (t.length : ℝ) ≤ (x.2.length : ℝ) := by exact_mod_cast ht_len_le
          push_cast; linarith
        linarith
      set tagged := t.map fun i => (i, natDem D (x.2.getD i ((0, 0), 0)).2)
      set sorted := (sortByKey (fun p : ℕ × ℕ => (p.2 : ℚ)) tagged).reverse
      set topSet := (sorted.foldl (fewPrefixStep D) ((0, false), [])).2
      let pred : ℕ → Bool := fun i => topSet.any fun j => decide (i = j)
      set t₁ := t.filter pred
      set t₂ := t.filter fun i => !pred i
      obtain ⟨pre, suf, happ, hrev, hpre_sum, hpre_max⟩ := fewPrefix_spec D sorted
      have hsorted_perm : sorted.Perm tagged :=
        (List.reverse_perm _).trans (sortByKey_perm _ tagged)
      have hsorted_pw : sorted.Pairwise fun a b => b.2 ≤ a.2 := by
        have hpw0 := sortByKey_pairwise (fun p : ℕ × ℕ => (p.2 : ℚ)) tagged
        have hpw_nat : (sortByKey (fun p : ℕ × ℕ => (p.2 : ℚ)) tagged).Pairwise
            fun a b => a.2 ≤ b.2 := hpw0.imp fun h => by exact_mod_cast h
        exact List.pairwise_reverse.mpr hpw_nat
      have hsorted_fst_perm : (sorted.map Prod.fst).Perm t := by
        have h1 : tagged.map Prod.fst = t := by
          dsimp only [tagged]; simp [List.map_map, Function.comp_def]
        exact (hsorted_perm.map Prod.fst).trans (by rw [h1])
      have hsorted_fst_nd : (sorted.map Prod.fst).Nodup := hsorted_fst_perm.nodup_iff.mpr ht_nd
      have hpre_suf_nd : (pre.map Prod.fst ++ suf.map Prod.fst).Nodup := by
        rw [← List.map_append, happ]; exact hsorted_fst_nd
      have hpre_nd : (pre.map Prod.fst).Nodup := (List.nodup_append.mp hpre_suf_nd).1
      have hsuf_nd : (suf.map Prod.fst).Nodup := (List.nodup_append.mp hpre_suf_nd).2.1
      have hdisj_ps : List.Disjoint (pre.map Prod.fst) (suf.map Prod.fst) :=
        List.disjoint_iff_ne.mpr (List.nodup_append.mp hpre_suf_nd).2.2
      have hpred_iff : ∀ i, pred i = true ↔ i ∈ pre.map Prod.fst := fun i => by
        dsimp only [pred]
        rw [List.any_eq_true]
        constructor
        · rintro ⟨j, hj, hij⟩
          have hEq : i = j := of_decide_eq_true hij
          rw [hEq, ← hrev, List.mem_reverse]; exact hj
        · intro hi
          exact ⟨i, List.mem_reverse.mp (hrev.symm ▸ hi), decide_eq_true rfl⟩
      have ht1_perm : t₁.Perm (pre.map Prod.fst) := by
        refine (List.perm_ext_iff_of_nodup (ht_nd.filter _) hpre_nd).mpr fun i => ?_
        simp only [List.mem_filter, hpred_iff]
        refine ⟨fun h => h.2, fun h => ?_⟩
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
        exact ⟨hsorted_fst_perm.subset (happ ▸ List.mem_map_of_mem (List.mem_append_left suf hp)),
          List.mem_map_of_mem hp⟩
      have ht2_perm : t₂.Perm (suf.map Prod.fst) := by
        refine (List.perm_ext_iff_of_nodup (ht_nd.filter _) hsuf_nd).mpr fun i => ?_
        simp only [List.mem_filter, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, hpred_iff]
        constructor
        · rintro ⟨hit, hnot⟩
          have hi_s := hsorted_fst_perm.symm.subset hit
          rw [← happ, List.map_append, List.mem_append] at hi_s
          exact hi_s.resolve_left hnot
        · intro hi_suf
          refine ⟨hsorted_fst_perm.subset (by
              rw [← happ, List.map_append]; exact List.mem_append_right _ hi_suf),
            fun hi_pre => List.disjoint_left.mp hdisj_ps hi_pre hi_suf⟩
      have hsum_pair : ∀ l : List (ℕ × ℕ), (∀ p ∈ l, p ∈ sorted) →
          ((l.map Prod.fst).map I.demandNat).sum = ((l.map Prod.snd).sum : ℝ) / (D : ℝ) := by
        intro l hl
        have hsum_div : ∀ m : List (ℕ × ℕ),
            ((m.map Prod.snd).sum : ℝ) / (D : ℝ) = (m.map fun u => (u.2 : ℝ) / (D : ℝ)).sum := by
          intro m; induction m with
          | nil => simp
          | cons a as ih => simp only [List.map_cons, List.sum_cons, Nat.cast_add, add_div, ih]
        rw [List.map_map, hsum_div]
        refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
        have hptag : p ∈ tagged := hsorted_perm.subset (hl p hp)
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hptag
        exact (hnd_eq i (ht_lt i hi)).symm
      have ht1_dem_eq : tourDemand I t₁ = ((pre.map Prod.snd).sum : ℝ) / (D : ℝ) := by
        rw [tourDemand_eq, (ht1_perm.map I.demandNat).sum_eq]
        exact hsum_pair pre fun p hp => happ ▸ List.mem_append_left suf hp
      have ht1_cap : tourDemand I t₁ ≤ 1 := by
        rw [ht1_dem_eq, div_le_one hDR_pos]; exact_mod_cast hpre_sum
      have ht_split_perm : (t₁ ++ t₂).Perm t := perm_filter_sublist_split pred t
      have ht1_cost : tourCost I t₁ ≤ tourCost I t := by
        rw [tourCost_eq, tourCost_eq]
        exact tourCostPoints_sublist_le ((List.filter_sublist).map I.posNat)
      have ht2_cost : tourCost I t₂ ≤ tourCost I t := by
        rw [tourCost_eq, tourCost_eq]
        exact tourCostPoints_sublist_le ((List.filter_sublist).map I.posNat)
      have hsplit_eq : splitTourFew D x t = if t₂.isEmpty then [t₁] else [t₁, t₂] := rfl
      by_cases ht2e : t₂.isEmpty = true
      · have ht2_nil : t₂ = [] := by cases h2 : t₂ <;> simp [h2] at ht2e; rfl
        have ht1_perm_t : t₁.Perm t := by simpa [ht2_nil] using ht_split_perm
        have ht1_ne : t₁ ≠ [] := fun h =>
          ht_ne (List.eq_nil_of_length_eq_zero (by rw [← ht1_perm_t.length_eq, h]; rfl))
        rw [hsplit_eq]
        simp only [ht2e, ↓reduceIte]
        refine ⟨fun u hu => by simp only [List.mem_singleton] at hu; exact hu ▸ ht1_ne,
          by simpa using ht1_perm_t,
          fun u hu => by simp only [List.mem_singleton] at hu; exact hu ▸ ht1_cap,
          by rw [solCost_cons, solCost_nil, add_zero]; linarith [tourCost_nonneg I t]⟩
      · have ht2_ne : t₂ ≠ [] := fun h => ht2e (by simp [h])
        have hsuf_ne : suf ≠ [] := fun h => ht2_ne
          (List.eq_nil_of_length_eq_zero (by rw [ht2_perm.length_eq, h]; rfl))
        cases hsuf_eq : suf with
        | nil => exact absurd hsuf_eq hsuf_ne
        | cons p_next ps =>
          have hgt_D := hpre_max p_next ps hsuf_eq
          have hp_next_le_D : p_next.2 ≤ D := by
            have hmem : p_next ∈ tagged := hsorted_perm.subset
              (happ ▸ List.mem_append_right pre (hsuf_eq ▸ List.mem_cons_self))
            obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hmem
            exact hnd_le_D i (ht_lt i hi)
          have hpre_ne : pre ≠ [] := fun hnil => by
            rw [hnil, List.map_nil, List.sum_nil, zero_add] at hgt_D; omega
          have ht1_ne : t₁ ≠ [] := fun hnil => hpre_ne
            (List.eq_nil_of_length_eq_zero (by
              have := ht1_perm.length_eq; rw [hnil, List.length_nil, List.length_map] at this
              exact this.symm))
          cases hpre_eq : pre with
          | nil => exact absurd hpre_eq hpre_ne
          | cons p1 pre_rest =>
            have hp_next_le_p1 : p_next.2 ≤ p1.2 := by
              have hsorted_eq : sorted = p1 :: (pre_rest ++ p_next :: ps) := by
                rw [← happ, hpre_eq, hsuf_eq, List.cons_append]
              rw [hsorted_eq, List.pairwise_cons] at hsorted_pw
              exact hsorted_pw.1 p_next (List.mem_append_right pre_rest List.mem_cons_self)
            have ht1_ge_half : (1 / 2 : ℝ) ≤ tourDemand I t₁ := by
              rw [ht1_dem_eq, div_le_div_iff₀ two_pos hDR_pos, one_mul]
              have h2sum : D ≤ (pre.map Prod.snd).sum * 2 := by
                have hp1_le : p1.2 ≤ (pre.map Prod.snd).sum := by
                  rw [hpre_eq, List.map_cons, List.sum_cons]; omega
                by_cases hbig1 : D ≤ 2 * p1.2
                · omega
                · omega
              exact_mod_cast h2sum
            have ht2_cap : tourDemand I t₂ ≤ 1 := by
              have htot : tourDemand I t₁ + tourDemand I t₂ = tourDemand I t := by
                rw [tourDemand_eq, tourDemand_eq, tourDemand_eq,
                  ← (ht_split_perm.map I.demandNat).sum_eq, List.map_append, List.sum_append]
              linarith
            rw [hsplit_eq]
            simp only [ht2e, Bool.false_eq_true, ↓reduceIte]
            refine ⟨fun u hu => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
                rcases hu with rfl | rfl <;> assumption,
              by simpa using ht_split_perm,
              fun u hu => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
                rcases hu with rfl | rfl <;> assumption,
              by rw [solCost_cons, solCost_cons, solCost_nil, add_zero]; linarith⟩
    have hout_eq : algFewTours algArora x = S_hat.flatMap (splitTourFew D x) := by
      unfold algFewTours; simp [hemp, D, S_hat, xHat]
    rw [hout_eq]
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · intro u hu
      obtain ⟨t, ht, hut⟩ := List.mem_flatMap.mp hu
      exact (hsplit_tour t ht).1 u hut
    · have hfl_perm : (S_hat.flatMap (splitTourFew D x)).flatten.Perm S_hat.flatten := by
        have hgen : ∀ L : CVRPSolution,
            (∀ t ∈ L, (splitTourFew D x t).flatten.Perm t) →
            (L.flatMap (splitTourFew D x)).flatten.Perm L.flatten := by
          intro L hL; induction L with
          | nil => simp
          | cons t ts ih =>
            simp only [List.flatMap_cons, List.flatten_append, List.flatten_cons]
            exact (hL t List.mem_cons_self).append (ih fun u hu => hL u (List.mem_cons_of_mem _ hu))
        exact hgen S_hat fun t ht => (hsplit_tour t ht).2.1
      have hcov_hat : S_hat.flatten.Perm (List.range IHat.n) := hShat_feas.covers_exact
      rw [hnHat] at hcov_hat
      exact hfl_perm.trans hcov_hat
    · intro u hu
      obtain ⟨t, ht, hut⟩ := List.mem_flatMap.mp hu
      exact (hsplit_tour t ht).2.2.1 u hut
    · have hcost_out : solCost I (S_hat.flatMap (splitTourFew D x)) ≤ 2 * solCost I S_hat := by
        have hgen : ∀ L : CVRPSolution,
            (∀ t ∈ L, solCost I (splitTourFew D x t) ≤ 2 * tourCost I t) →
            solCost I (L.flatMap (splitTourFew D x)) ≤ 2 * solCost I L := by
          intro L hL; induction L with
          | nil => simp
          | cons t ts ih =>
            rw [List.flatMap_cons, solCost_append, solCost_cons]
            have h1 := hL t List.mem_cons_self
            have h2 := ih fun u hu => hL u (List.mem_cons_of_mem _ hu)
            linarith
        exact hgen S_hat fun t ht => (hsplit_tour t ht).2.2.2
      have hShat_same : solCost I S_hat = solCost IHat S_hat :=
        (hcost_same S_hat fun t ht i hi => by
          have hlt : i < IHat.n := hShat_feas.mem_lt ht hi
          omega).symm
      rw [hShat_same] at hcost_out
      have h1 : solCost IHat S_hat ≤ (1 + ε) * opt I :=
        hShat_cost.trans (mul_le_mul_of_nonneg_left hopt_hat_le (by linarith))
      linarith

/-- **Theorem 5 (`thm:fewtours`, `main.tex:604-608`)**:
For every `ε > 0`, there is a deterministic polynomial-time `(2 * (1 + ε))`-approximation algorithm
for unsplittable Euclidean CVRP when an optimal solution has at most `2 * Γ` tours. -/
theorem thm_fewtours {ε : ℝ} (hε : 0 < ε) :
    ∃ alg : RatCVRPInput → CVRPSolution,
      IsPolyTimeApprox
        (fun x => ∀ hx : x.ValidNonneg,
          ∃ OPT, IsOptimal (x.toInstance hx) OPT ∧ (OPT.length : ℝ) ≤ 2 * gammaThreshold ε)
        (2 * (1 + ε)) alg := by
  let K : ℕ := max 1 (Nat.floor (2 * gammaThreshold ε))
  obtain ⟨alg, hpt, hspec⟩ := thm_fewtours_general K hε
  refine ⟨alg, hpt, fun x hx hP => hspec x hx fun hx' => ?_⟩
  obtain ⟨OPT, hOPT, hlenR⟩ := hP hx'
  exact ⟨OPT, hOPT, (Nat.le_floor hlenR).trans (le_max_right 1 _)⟩

/-! ### Algorithm 3 (`algMain`) and Theorem 3 (`thm:general-demands`, `main.tex:411-441`) -/

/-- **Algorithm 3 (`alg:main`, `main.tex:416-429`)**:
Computes exact scaled total demand `Y_nat / D`, delegating to `algTSP` when `Y ≤ 1`, to `algMany`
when `Y ≥ gammaNat`, and to `algFew` otherwise. -/
@[expose] def algMain (gammaNat : ℕ) (algTSP algMany algFew : RatCVRPInput → CVRPSolution)
    (x : RatCVRPInput) : CVRPSolution :=
  let D := demandCommonDen x
  let Y_nat := (x.2.map fun p => natDem D p.2).sum
  if Y_nat ≤ D then algTSP x
  else if gammaNat * D ≤ Y_nat then algMany x
  else algFew x

private theorem computableInPolyTime_algMain (gammaNat : ℕ)
    {algTSP algMany algFew : RatCVRPInput → CVRPSolution}
    (hTSP : ComputableInPolyTime algTSP encCVRPInput encCVRPSolution)
    (hMany : ComputableInPolyTime algMany encCVRPInput encCVRPSolution)
    (hFew : ComputableInPolyTime algFew encCVRPInput encCVRPSolution) :
    ComputableInPolyTime (algMain gammaNat algTSP algMany algFew)
      encCVRPInput encCVRPSolution := by
  have hterms := ComputableInPolyTime.snd encRatPoint (encList encTerminal)
  have hD := computableInPolyTime_demandCommonDen
  have hY : ComputableInPolyTime
      (fun x : RatCVRPInput => (x.2.map fun p => natDem (demandCommonDen x) p.2).sum)
      encCVRPInput encNat := by
    have hmapBody : ComputableInPolyTime
        (fun r : RatCVRPInput × (RatPoint × ℚ) => natDem (demandCommonDen r.1) r.2.2)
        (encPair encCVRPInput encTerminal) encNat :=
      computableInPolyTime_congr
        (computableInPolyTime_natDem.comp
          ((hD.comp (ComputableInPolyTime.fst encCVRPInput encTerminal)).prod
            ((ComputableInPolyTime.snd encRatPoint encRat).comp
              (ComputableInPolyTime.snd encCVRPInput encTerminal))))
        fun _ => rfl
    exact ComputableInPolyTime.binary_sum.comp
      (ComputableInPolyTime.mapWithInput hterms hmapBody)
  have hc1 := ComputableInPolyTime.binary_le' hY hD
  have hgammaD := ComputableInPolyTime.binary_mul'
    (ComputableInPolyTime.const (encIn := encCVRPInput) (encOut := encNat) gammaNat) hD
  have hc2 := ComputableInPolyTime.binary_le' hgammaD hY
  exact computableInPolyTime_congr (hc1.ite hTSP (hc2.ite hMany hFew)) fun x => by
    unfold algMain
    by_cases h1 : (x.2.map fun p => natDem (demandCommonDen x) p.2).sum ≤ demandCommonDen x
    · simp [h1]
    · by_cases h2 : gammaNat * demandCommonDen x ≤
          (x.2.map fun p => natDem (demandCommonDen x) p.2).sum <;> simp [h1, h2]

/-- **Theorem 3 (`thm:general-demands`, `main.tex:411-414`)**:
For every `ε > 0`, there is a deterministic polynomial-time `(2 + 300 * ε)`-approximation
algorithm for unsplittable Euclidean CVRP under `HasBoundedDistance ε`. -/
theorem thm_general_demands {ε : ℝ} (hε : 0 < ε) :
    ∃ alg : RatCVRPInput → CVRPSolution,
      IsPolyTimeApprox
        (fun x => ∀ hx : x.ValidNonneg, HasBoundedDistance ε (x.toInstance hx))
        (2 + 300 * ε) alg := by
  let gammaNat : ℕ := max 1 (Nat.ceil (gammaThreshold ε))
  obtain ⟨algTSP, hTSP_pt, hTSP_spec⟩ := euclidean_tsp_ptas hε
  obtain ⟨algMany, hMany_pt, hMany_spec⟩ := thm_manytours hε
  obtain ⟨algFew, hFew_pt, hFew_spec⟩ := thm_fewtours_general (2 * gammaNat) hε
  refine ⟨algMain gammaNat algTSP algMany algFew,
    computableInPolyTime_algMain gammaNat hTSP_pt hMany_pt hFew_pt, ?_⟩
  intro x hx hbd_all
  set I := x.toInstance hx
  set D := demandCommonDen x
  set Y_nat := (x.2.map fun p => natDem D p.2).sum
  have hD_pos : 0 < D := demandCommonDen_pos x
  have hDR_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos
  have hY_eq : (Y_nat : ℝ) / (D : ℝ) = I.totalDemand := by
    rw [← sum_map_demandNat_range I]
    have hsum_div : ∀ l : List (RatPoint × ℚ),
        ((l.map fun p => natDem D p.2).sum : ℝ) / (D : ℝ) =
          (l.map fun p => ((natDem D p.2 : ℕ) : ℝ) / (D : ℝ)).sum := by
      intro l; induction l with
      | nil => simp
      | cons a as ih => simp only [List.map_cons, List.sum_cons, Nat.cast_add, add_div, ih]
    rw [hsum_div]
    have hlist_eq : (x.2.map fun p => ((natDem D p.2 : ℕ) : ℝ) / (D : ℝ)) =
        (List.range I.n).map I.demandNat := by
      refine List.ext_getElem (by simp [I]) fun i hi1 hi2 => by
        have hi : i < I.n := by simpa using hi2
        simp only [List.getElem_map, List.getElem_range, I.demandNat_of_lt hi]
        exact natDem_div_eq_real hD_pos (hx _ (List.getElem_mem hi)).1
          (dvd_demandCommonDen_of_mem (List.getElem_mem hi))
    rw [hlist_eq]
  have hgamma_le : gammaThreshold ε ≤ (gammaNat : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 (Nat.ceil (gammaThreshold ε)))
  unfold algMain
  dsimp only
  change Feasible I (if Y_nat ≤ D then algTSP x else if gammaNat * D ≤ Y_nat then algMany x
    else algFew x) ∧
    solCost I (if Y_nat ≤ D then algTSP x else if gammaNat * D ≤ Y_nat then algMany x
      else algFew x) ≤ (2 + 300 * ε) * opt I
  by_cases hY1 : Y_nat ≤ D
  · simp only [hY1, ↓reduceIte]
    have hY_le1 : I.totalDemand ≤ 1 := by
      rw [← hY_eq, div_le_one hDR_pos]; exact_mod_cast hY1
    obtain ⟨hfeas, _, hcost⟩ := hTSP_spec x hx hY_le1
    refine ⟨hfeas, hcost.trans (mul_le_mul_of_nonneg_right (by linarith) (opt_nonneg I))⟩
  · simp only [hY1, ↓reduceIte]
    have hY_gt1 : 1 ≤ I.totalDemand := by
      rw [← hY_eq, one_le_div hDR_pos]; exact_mod_cast (by omega : D ≤ Y_nat)
    obtain ⟨OPT, hOPT, hOPT_lo, hOPT_hi⟩ := exists_optimal_numTours_bounds hY_gt1
    by_cases hmany : gammaNat * D ≤ Y_nat
    · simp only [hmany, ↓reduceIte]
      have hY_ge_gamma : gammaThreshold ε ≤ I.totalDemand := by
        have h1 : (gammaNat : ℝ) ≤ (Y_nat : ℝ) / (D : ℝ) := by
          rw [le_div_iff₀ hDR_pos]; exact_mod_cast hmany
        linarith
      exact hMany_spec x hx fun hx' =>
        ⟨hbd_all hx', OPT, hOPT, hY_ge_gamma.trans hOPT_lo⟩
    · simp only [hmany, ↓reduceIte]
      have hY_lt_gamma : I.totalDemand < (gammaNat : ℝ) := by
        rw [← hY_eq, div_lt_iff₀ hDR_pos]
        exact_mod_cast (by omega : Y_nat < gammaNat * D)
      have hOPT_le_2g : OPT.length ≤ 2 * gammaNat := by
        have hR : (OPT.length : ℝ) ≤ ((2 * gammaNat : ℕ) : ℝ) := by push_cast; linarith
        exact_mod_cast hR
      obtain ⟨hfeas, hcost⟩ := hFew_spec x hx fun _ => ⟨OPT, hOPT, hOPT_le_2g⟩
      refine ⟨hfeas, hcost.trans (mul_le_mul_of_nonneg_right (by linarith) (opt_nonneg I))⟩

/-! ### Main Theorem (`thm:main`, Theorem 1, `main.tex:117-121`) -/

/-- **Theorem 1 (`thm:main`, `main.tex:117-121`)**:
For every `ε > 0`, there is a deterministic polynomial-time `(2 + ε)`-approximation algorithm for
the unsplittable Euclidean capacitated vehicle routing problem. -/
theorem thm_main {ε : ℝ} (hε : 0 < ε) :
    ∃ alg : RatCVRPInput → CVRPSolution,
      IsPolyTimeApprox (fun _ => True) (2 + ε) alg := by
  set δ : ℝ := min ε 1
  have hδ0 : 0 < δ := lt_min hε one_pos
  have hδ1 : δ ≤ 1 := min_le_right ε 1
  have hδε : δ ≤ ε := min_le_left ε 1
  set ε_out : ℝ := δ / 2
  have hε_out0 : 0 < ε_out := by positivity
  set R : ℝ := 600
  set ε' : ℝ := min (ε_out / R) ((2 : ℝ) ^ (-100 : ℤ))
  have hε'0 : 0 < ε' := lt_min (by positivity) (zpow_pos (by norm_num) _)
  have hε'_le : ε' ≤ ε_out / R := min_le_left _ _
  set ρ : ℝ := 2 + 300 * ε'
  have hρ1 : 1 ≤ ρ := by dsimp only [ρ]; linarith
  have hρR : ρ ≤ R := by
    have : ε' ≤ δ / 1200 := by dsimp only [ε_out, R] at hε'_le; linarith
    dsimp only [ρ, R]; linarith
  obtain ⟨alg_bd, hbd_pt, hbd_spec⟩ := thm_general_demands hε'0
  have halg_bd : IsPolyTimeApprox
      (fun x => True ∧ ∀ hx : x.ValidNonneg, HasBoundedDistance ε' (x.toInstance hx)) ρ alg_bd :=
    ⟨hbd_pt, fun x hx hP => hbd_spec x hx hP.2⟩
  obtain ⟨alg, halg_pt, halg_spec⟩ :=
    lem_bounded_distance_of_bounded_rho hε_out0 hρ1 hρR (fun _ _ _ _ => trivial) halg_bd
  refine ⟨alg, halg_pt, fun x hx hT => ?_⟩
  obtain ⟨hfeas, hcost⟩ := halg_spec x hx hT
  have hratio : ρ + ε_out ≤ 2 + ε := by
    have : 300 * ε' ≤ δ / 4 := by dsimp only [ε_out, R] at hε'_le; linarith
    dsimp only [ρ, ε_out]; linarith
  exact ⟨hfeas, hcost.trans (mul_le_mul_of_nonneg_right hratio (opt_nonneg _))⟩

/-! ### Unconditional Non-Degenerate Joint-Hypothesis Non-Vacuity Witnesses -/

/-- Concrete 4-terminal non-collinear rational CVRP instance with depot `(0, 0)`, terminals at
`(1, 0), (0, 1), (-1, 0), (0, -1)` (all at distance `1` from the depot), and mixed demands
`3/4, 3/4, 1/4, 1/4` (`totalDemand = 2`). -/
@[expose] def sampleCVRPInput : RatCVRPInput :=
  ((0, 0), [((1, 0), 3 / 4), ((0, 1), 3 / 4), ((-1, 0), 1 / 4), ((0, -1), 1 / 4)])

private theorem dist_sample_point_origin (a b : ℚ) (h : (a : ℝ) ^ 2 + (b : ℝ) ^ 2 = 1) :
    dist (ratPointToPlane (a, b)) (ratPointToPlane (0, 0)) = 1 := by
  rw [dist_eq_sqrt_plane]
  simp only [ratPointToPlane_eq_mkPlane, mkPlane_zero, mkPlane_one, Rat.cast_zero, sub_zero]
  rw [h, Real.sqrt_one]

/-- Unconditional non-degenerate non-vacuity witness for `thm_main`, `thm_big_demands`,
`thm_general_demands`, `thm_fewtours`, and `lem_arora_modified` (4 distinct non-collinear rational
terminals, positive unequal demands in `(0, 1]`, bounded distance, all demands multiples of
`1 / (2 * 4) = 1 / 8`). -/
theorem nonvacuity_cvrp_main_and_big :
    ∃ (x : RatCVRPInput) (hx : x.Valid),
      x.2.length = 4 ∧
      (x.2.map Prod.fst).Nodup ∧
      AllBig (1 / 4) (x.toInstance hx.toValidNonneg) ∧
      HasBoundedDistance (1 / 4) (x.toInstance hx.toValidNonneg) ∧
      (∃ OPT, IsOptimal (x.toInstance hx.toValidNonneg) OPT ∧
        (OPT.length : ℝ) ≤ 2 * gammaThreshold (1 / 4)) ∧
      (∀ p ∈ x.2, ∃ m : ℕ, p.2 = (m : ℚ) / ((2 * x.2.length : ℕ) : ℚ)) := by
  have hx : sampleCVRPInput.Valid := by
    intro p hp
    simp only [sampleCVRPInput, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> norm_num
  set I := sampleCVRPInput.toInstance hx.toValidNonneg
  have hdep1 : ∀ v : Fin I.n, I.depotDist v = 1 := fun v => by
    rw [CVRPInstance.depotDist_eq]
    fin_cases v
    · exact dist_sample_point_origin 1 0 (by norm_num)
    · exact dist_sample_point_origin 0 1 (by norm_num)
    · exact dist_sample_point_origin (-1) 0 (by norm_num)
    · exact dist_sample_point_origin 0 (-1) (by norm_num)
  have hbd : HasBoundedDistance (1 / 4) I := fun hpos => by
    obtain ⟨vmin, hvmin⟩ := I.exists_depotDist_eq_minDist hpos
    obtain ⟨vmax, hvmax⟩ := I.exists_depotDist_eq_maxDist hpos
    have hmin1 : I.minDist hpos = 1 := by rw [← hvmin, hdep1 vmin]
    have hmax1 : I.maxDist hpos = 1 := by rw [← hvmax, hdep1 vmax]
    have hC1 : 1 ≤ boundedDistConst (1 / 4) := one_le_boundedDistConst (by norm_num) (by norm_num)
    rw [hmin1, hmax1]
    exact ⟨one_pos, by linarith⟩
  have hbig : AllBig (1 / 4) I := fun v => by
    change (1 / 4 : ℝ) ≤ ((sampleCVRPInput.2[v.1]'v.2).2 : ℝ)
    fin_cases v <;> norm_num [sampleCVRPInput]
  have hY : I.totalDemand = 2 := by
    rw [← sum_map_demandNat_range]
    have h0 : I.n = 4 := rfl
    rw [h0]
    have hd0 : I.demandNat 0 = (3 / 4 : ℝ) := by
      rw [I.demandNat_of_lt (by omega : 0 < I.n)]
      change ((sampleCVRPInput.2[0]'(by decide)).2 : ℝ) = 3 / 4; norm_num [sampleCVRPInput]
    have hd1 : I.demandNat 1 = (3 / 4 : ℝ) := by
      rw [I.demandNat_of_lt (by omega : 1 < I.n)]
      change ((sampleCVRPInput.2[1]'(by decide)).2 : ℝ) = 3 / 4; norm_num [sampleCVRPInput]
    have hd2 : I.demandNat 2 = (1 / 4 : ℝ) := by
      rw [I.demandNat_of_lt (by omega : 2 < I.n)]
      change ((sampleCVRPInput.2[2]'(by decide)).2 : ℝ) = 1 / 4; norm_num [sampleCVRPInput]
    have hd3 : I.demandNat 3 = (1 / 4 : ℝ) := by
      rw [I.demandNat_of_lt (by omega : 3 < I.n)]
      change ((sampleCVRPInput.2[3]'(by decide)).2 : ℝ) = 1 / 4; norm_num [sampleCVRPInput]
    simp only [List.range_succ, List.range_zero, List.nil_append, List.map_append, List.map_cons,
      List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero, hd0, hd1, hd2, hd3]
    norm_num
  obtain ⟨OPT, hOPT, _, hOPT_hi⟩ := exists_optimal_numTours_bounds (by linarith : 1 ≤ I.totalDemand)
  have hgamma_ge : (4 : ℝ) ≤ 2 * gammaThreshold (1 / 4) := by
    rw [gammaThreshold_eq]
    have hC1 : 1 ≤ boundedDistConst (1 / 4) := one_le_boundedDistConst (by norm_num) (by norm_num)
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hC3 : 1 ≤ boundedDistConst (1 / 4) ^ 3 := one_le_pow₀ hC1
    have hpow : ((1 / 4 : ℝ) ^ 5) = 1 / 1024 := by norm_num
    rw [hpow]
    have h1 : (32 : ℝ) * 3 * 1 / (1 / 1024 : ℝ) ≤
        32 * Real.pi * boundedDistConst (1 / 4) ^ 3 / (1 / 1024 : ℝ) :=
      div_le_div_of_nonneg_right (by nlinarith) (by norm_num)
    linarith
  refine ⟨sampleCVRPInput, hx, rfl, by decide, hbig, hbd,
    ⟨OPT, hOPT, hOPT_hi.trans (by linarith)⟩, ?_⟩
  have hlen : sampleCVRPInput.2.length = 4 := rfl
  rw [hlen]
  intro p hp
  simp only [sampleCVRPInput, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact ⟨6, by norm_num⟩
  · exact ⟨6, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨2, by norm_num⟩

private theorem nonvacuity_manytours_of_ge (N : ℕ) (hN : 262144 ≤ N) :
    ∃ (x : RatCVRPInput) (hx : x.Valid),
      0 < x.2.length ∧
      (x.2.map Prod.fst).Nodup ∧
      HasBoundedDistance (1 / 2) (x.toInstance hx.toValidNonneg) ∧
      ∃ OPT, IsOptimal (x.toInstance hx.toValidNonneg) OPT ∧
        gammaThreshold (1 / 2) ≤ (OPT.length : ℝ) := by
  have hN_pos : 0 < N := by omega
  let pts : List (RatPoint × ℚ) :=
    ((0, 1), 1) :: (List.range N).map fun (k : ℕ) => (((1 : ℚ), (k : ℚ) / (N : ℚ)), (1 : ℚ))
  let x : RatCVRPInput := ((0, 0), pts)
  have hx : x.Valid := by
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hm
    · exact ⟨zero_lt_one, le_rfl⟩
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hm
      exact ⟨zero_lt_one, le_rfl⟩
  set I := x.toInstance hx.toValidNonneg
  have hnd : (x.2.map Prod.fst).Nodup := by
    dsimp only [x, pts]
    rw [List.map_cons, List.nodup_cons, List.map_map]
    refine ⟨?_, ?_⟩
    · intro hmem
      obtain ⟨k, _, hEq⟩ := List.mem_map.mp hmem
      have h1 : (1 : ℚ) = 0 := congrArg Prod.fst hEq
      norm_num at h1
    · rw [List.nodup_map_iff_inj_on List.nodup_range]
      intro a _ b _ hEq
      have h2 : (a : ℚ) / (N : ℚ) = (b : ℚ) / (N : ℚ) := congrArg Prod.snd hEq
      have hN0 : (N : ℚ) ≠ 0 := by exact_mod_cast hN_pos.ne'
      have hab : (a : ℚ) = (b : ℚ) := by
        have := congrArg (· * (N : ℚ)) h2
        simpa [div_mul_cancel₀ _ hN0] using this
      exact_mod_cast hab
  have hdist_bounds : ∀ v : Fin I.n, 1 ≤ I.depotDist v ∧ I.depotDist v ≤ 2 := fun v => by
    rw [CVRPInstance.depotDist_eq]
    have hmem : x.2[v.1]'v.2 ∈ pts := List.getElem_mem v.2
    change 1 ≤ dist (ratPointToPlane (x.2[v.1]'v.2).1) (ratPointToPlane (0, 0)) ∧
      dist (ratPointToPlane (x.2[v.1]'v.2).1) (ratPointToPlane (0, 0)) ≤ 2
    rcases List.mem_cons.mp hmem with h0 | hm
    · rw [h0, dist_sample_point_origin 0 1 (by norm_num)]
      exact ⟨le_rfl, by norm_num⟩
    · obtain ⟨k, hk, hEq⟩ := List.mem_map.mp hm
      have hk_lt : k < N := List.mem_range.mp hk
      rw [← hEq, dist_eq_sqrt_plane]
      simp only [ratPointToPlane_eq_mkPlane, mkPlane_zero, mkPlane_one, Rat.cast_zero, Rat.cast_one,
        Rat.cast_div, Rat.cast_natCast, sub_zero]
      have hNR_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
      have hfrac_le1 : ((k : ℝ) / (N : ℝ)) ≤ 1 := by
        rw [div_le_one hNR_pos]
        exact_mod_cast hk_lt.le
      have hfrac_nn : 0 ≤ (k : ℝ) / (N : ℝ) := by positivity
      have hsq_le1 : ((k : ℝ) / (N : ℝ)) ^ 2 ≤ 1 := by nlinarith
      constructor
      · exact Real.le_sqrt_of_sq_le (by nlinarith)
      · exact Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith⟩
  have hbd : HasBoundedDistance (1 / 2) I := fun hpos => by
    obtain ⟨vmin, hvmin⟩ := I.exists_depotDist_eq_minDist hpos
    obtain ⟨vmax, hvmax⟩ := I.exists_depotDist_eq_maxDist hpos
    have hmin_ge : 1 ≤ I.minDist hpos := by rw [← hvmin]; exact (hdist_bounds vmin).1
    have hmax_le : I.maxDist hpos ≤ 2 := by rw [← hvmax]; exact (hdist_bounds vmax).2
    have hC4 : boundedDistConst (1 / 2) = 4 := by
      rw [boundedDistConst_eq]; norm_num
    rw [hC4]
    exact ⟨by linarith, by linarith⟩
  have hY : (N : ℝ) ≤ I.totalDemand := by
    rw [← sum_map_demandNat_range I]
    have hall1 : ∀ i ∈ List.range I.n, I.demandNat i = 1 := fun i hi => by
      have hilt : i < I.n := List.mem_range.mp hi
      rw [I.demandNat_of_lt hilt]
      have hmem : x.2[i]'hilt ∈ pts := List.getElem_mem hilt
      change ((x.2[i]'hilt).2 : ℝ) = 1
      rcases List.mem_cons.mp hmem with h0 | hm
      · rw [h0]; simp
      · obtain ⟨_, _, hEq⟩ := List.mem_map.mp hm; rw [← hEq]; simp
    have hmap1 : (List.range I.n).map I.demandNat = (List.range I.n).map fun _ => (1 : ℝ) :=
      List.map_congr_left hall1
    rw [hmap1]
    simp only [List.map_const', List.length_range, List.sum_replicate, nsmul_eq_mul, mul_one]
    have hlen : I.n = N + 1 := by simp [I, x, pts]
    rw [hlen]; push_cast; linarith
  obtain ⟨OPT, hOPT⟩ := exists_optimal I
  have hgamma_le : gammaThreshold (1 / 2) ≤ (OPT.length : ℝ) := by
    have hC4 : boundedDistConst (1 / 2) = 4 := by rw [boundedDistConst_eq]; norm_num
    have hpi4 : Real.pi < 4 := Real.pi_lt_four
    have hNR : (262144 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hgt : gammaThreshold (1 / 2) ≤ (N : ℝ) := by
      rw [gammaThreshold_eq, hC4]
      have hpow : ((1 / 2 : ℝ) ^ 5) = 1 / 32 := by norm_num
      rw [hpow]
      linarith
    exact (hgt.trans hY).trans (totalDemand_le_length hOPT.1)
  refine ⟨x, hx, by simp [x, pts], hnd, hbd, OPT, hOPT, hgamma_le⟩

/-- Unconditional non-degenerate non-vacuity witness for the many-tours regime (`thm_manytours`,
`lem_W`, `lem_coarse` at `ε = 1 / 2`): `262145` distinct non-collinear unit-demand rational
terminals at distances in `[1, √2]` from `(0, 0)` satisfying `HasBoundedDistance (1 / 2)` and
`OPT.length ≥ gammaThreshold (1 / 2)`. -/
theorem nonvacuity_manytours_regime :
    ∃ (x : RatCVRPInput) (hx : x.Valid),
      0 < x.2.length ∧
      (x.2.map Prod.fst).Nodup ∧
      HasBoundedDistance (1 / 2) (x.toInstance hx.toValidNonneg) ∧
      ∃ OPT, IsOptimal (x.toInstance hx.toValidNonneg) OPT ∧
        gammaThreshold (1 / 2) ≤ (OPT.length : ℝ) :=
  nonvacuity_manytours_of_ge 262144 le_rfl

end Papers.arxiv_2209_05520
