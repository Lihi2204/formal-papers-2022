module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lane A. Hemaspaandra, Mandar Juvekar, Arian
   Nadjimzadah, and Patrick A. Phillips, "Gaps, Ambiguity, and Establishing Complexity-Class
   Containments via Iterative Constant-Setting", lipics-mfcs-2022-57, DOI:
   https://doi.org/10.4230/LIPIcs.MFCS.2022.57. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.P
public import Mathlib.Algebra.Polynomial.Basic
public import Papers.lipics_mfcs_2022_57.Defs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Basic

/-!
# Ambiguity-Bounded One-Way Functions (Proposition 2.1)

This module formalizes Proposition 2.1 of Hemaspaandra, Juvekar, Nadjimzadah, and Phillips:
characterizing `P ≠ UP_{≤ f(n)}` in terms of complexity-theoretic `f(n)`-to-one partial
one-way functions, together with the monotone and class-level versions (`UP_{≤ O(1)}`,
`UP_{≤ O(log n)}`, `FewP`).

## Main definitions

* `Papers.lipics_mfcs_2022_57.IsPartialOneWayFunction`: polynomial-time partial function
  `List Bool → Option (List Bool)` that is polynomially honest, at most `f(|y|)`-to-one, and
  not polynomial-time invertible.

## Main results

* `Papers.lipics_mfcs_2022_57.exists_owf_of_P_ne_UPle`: if `P ≠ UP_{≤ f(n)}`, then an
  `f(n)`-to-one partial one-way function exists (for arbitrary, possibly non-monotone and
  uncomputable `f : ℕ → ℕ⁺`).
* `Papers.lipics_mfcs_2022_57.P_ne_UPle_of_exists_owf`: if `f` is nondecreasing, then an
  `f(n)`-to-one partial one-way function yields `P ≠ UP_{≤ f(n)}`.
* `Papers.lipics_mfcs_2022_57.P_ne_UPle_iff_exists_owf`: full equivalence for nondecreasing
  `f : ℕ → ℕ⁺`.
* `Papers.lipics_mfcs_2022_57.P_ne_UPleBigOConst_iff_exists_owf`,
  `P_ne_UPleLog_iff_exists_owf`, `P_ne_FewP_iff_exists_owf`: class versions without monotonicity
  assumptions on individual functions in the family.
-/

public section

namespace Papers.lipics_mfcs_2022_57

open Cslib.Complexity Turing.MultiTapeTM

/-- A partial complexity-theoretic `f(n)`-to-one one-way function
`g : List Bool → Option (List Bool)`:
`g` is computable in polynomial time, polynomially honest (`|u| ≤ q(|y|)` whenever `g u = some y`),
at most `f(|y|)`-to-one (`|{u | g u = some y}| ≤ f(|y|)`), and admits no polynomial-time inverter
returning a preimage whenever one exists. -/
def IsPartialOneWayFunction (f : ℕ → ℕ) (g : List Bool → Option (List Bool)) : Prop :=
  ComputableInPolyTime g encBits (encOption encBits) ∧
    (∃ q : Polynomial ℕ, ∀ u y, g u = some y → u.length ≤ q.eval y.length) ∧
    (∀ y : List Bool, ∃ B : Finset (List Bool),
      (∀ u, g u = some y ↔ u ∈ B) ∧ B.card ≤ f y.length) ∧
    ¬∃ h : List Bool → Option (List Bool),
      ComputableInPolyTime h encBits (encOption encBits) ∧
        ∀ y : List Bool, (∃ u, g u = some y) → ∃ u, h y = some u ∧ g u = some y

/-- `P ⊆ UP_{≤ f}` whenever `∀ n, 1 ≤ f n`. -/
theorem P_subset_UPle {α : Type} (enc : α ↪ List Bool) {f : ℕ → ℕ} (hf : ∀ n, 1 ≤ f n) :
    P enc ⊆ UPle enc f := by
  intro L hL
  obtain ⟨dec, hdec, hmem⟩ := hL
  refine ⟨fun a => if dec a then 1 else 0, ?_, fun a => ?_⟩
  · refine ⟨0, fun x => dec x.1, hdec.comp (ComputableInPolyTime.fst enc encBits), fun a => ?_⟩
    simp only [Polynomial.eval_zero, acceptCount_zero]
  · constructor
    · intro ha
      have hfalse : dec a = false := by
        by_contra htrue
        simp only [Bool.not_eq_false] at htrue
        exact ha ((hmem a).2 htrue)
      simp [hfalse]
    · intro ha
      simp only [(hmem a).1 ha, ↓reduceIte]
      exact ⟨le_rfl, hf _⟩

/-- Prefix-bit scanning helper: index of the first `true` in `z`, packaged with whether a `true`
bit was seen. -/
private def firstTrueState (z : List Bool) : ℕ × Bool :=
  z.foldl (fun st b => if st.2 then st else if b then (st.1, true) else (st.1 + 1, false))
    (0, false)

private lemma firstTrueState_prefix_step (xs ys : List Bool) :
    firstTrueState (xs ++ ys) =
      ys.foldl (fun st b => if st.2 then st else if b then (st.1, true) else (st.1 + 1, false))
        (firstTrueState xs) := by
  simp [firstTrueState, List.foldl_append]

private lemma firstTrueState_le (z : List Bool) : (firstTrueState z).1 ≤ z.length := by
  have h : ∀ (l : List Bool) (st : ℕ × Bool),
      (l.foldl (fun st b => if st.2 then st else if b then (st.1, true) else (st.1 + 1, false))
        st).1 ≤ st.1 + l.length := by
    intro l
    induction l with
    | nil => intro st; simp
    | cons b l ih =>
      intro ⟨n, f⟩
      rw [List.foldl_cons, List.length_cons]
      have hsub := ih (if f then (n, f) else if b then (n, true) else (n + 1, false))
      cases f <;> cases b <;> simp at hsub ⊢ <;> omega
  simpa [firstTrueState] using h z (0, false)

private lemma firstTrueState_replicate_false (m : ℕ) :
    firstTrueState (List.replicate m false) = (m, false) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have ih' : (List.replicate m false).foldl
        (fun st b => if st.2 then st else if b then (st.1, true) else (st.1 + 1, false))
        (0, false) = (m, false) := ih
    rw [firstTrueState, List.replicate_succ', List.foldl_append, ih']
    simp

private lemma firstTrueState_replicate_false_cons_true (k : ℕ) (suf : List Bool) :
    firstTrueState (List.replicate k false ++ [true] ++ suf) = (k, true) := by
  have hconst : ∀ (l : List Bool) (k : ℕ),
      l.foldl (fun st b => if st.2 then st else if b then (st.1, true) else (st.1 + 1, false))
        (k, true) = (k, true) := by
    intro l
    induction l with
    | nil => intro k; rfl
    | cons b l ih =>
      intro k
      rw [List.foldl_cons]
      simpa using ih k
  have h1 : (List.replicate k false).foldl
      (fun st b => if st.2 then st else if b then (st.1, true) else (st.1 + 1, false))
      (0, false) = (k, false) := firstTrueState_replicate_false k
  rw [firstTrueState, List.append_assoc, List.foldl_append, h1]
  change suf.foldl _ (k, true) = (k, true)
  exact hconst suf k

private lemma computable_firstTrueState :
    ComputableInPolyTime firstTrueState encBits (encPair encUnary encBool) := by
  let step : (ℕ × Bool) → Bool → ℕ × Bool :=
    fun st b => if st.2 then st else if b then (st.1, true) else (st.1 + 1, false)
  have hstep : ComputableInPolyTime (fun p : (ℕ × Bool) × Bool => step p.1 p.2)
      (encPair (encPair encUnary encBool) encBool) (encPair encUnary encBool) := by
    dsimp [step]
    fun_prop
  refine ComputableInPolyTime.foldl' (encA := encBool) (encL := encBits)
    (encB := encPair encUnary encBool)
    (list := id) (init := fun _ => (0, false)) (step := step)
    ComputableInPolyTime.id' (ComputableInPolyTime.const (0, false)) hstep
    (B := fun z => 2 * z.length + 2)
    ((PolyBounded.const 2 |>.mul .self).add (.const 2))
    fun z i hi => ?_
  have hle := firstTrueState_le (z.take i)
  have hlen : (encPair encUnary encBool (firstTrueState (z.take i))).length =
      2 * (firstTrueState (z.take i)).1 + 2 := by
    rw [length_encPair, encUnary_apply, List.length_replicate, encBool_apply, List.length_singleton]
  have htake_le : (z.take i).length ≤ z.length := by simp
  change (encPair encUnary encBool (firstTrueState (z.take i))).length ≤ 2 * z.length + 2
  omega

/-- Forward direction of Proposition 2.1 (holds for arbitrary `f : ℕ → ℕ⁺`, even non-monotone and
uncomputable): if `P ≠ UP_{≤ f(n)}`, then an `f(n)`-to-one partial one-way function exists. -/
theorem exists_owf_of_P_ne_UPle {f : ℕ → ℕ} (hf : ∀ n, 0 < f n)
    (hne : P encBits ≠ UPle encBits f) :
    ∃ g : List Bool → Option (List Bool), IsPartialOneWayFunction f g := by
  have hL_ex : ∃ L ∈ UPle encBits f, L ∉ P encBits := by
    by_contra hsub
    push Not at hsub
    exact hne (Set.Subset.antisymm (P_subset_UPle encBits hf) fun L hL => hsub L hL)
  obtain ⟨L, ⟨c, ⟨p, V, hV, hc⟩, hacc⟩, hnotP⟩ := hL_ex
  let decPair := Decoder.pair Decoder.bits Decoder.bits
  let gCond : List Bool → Bool := fun w =>
    let xy := decPair.decode w
    (w == encPair encBits encBits xy) && (xy.2.length == p.eval xy.1.length) && V xy
  let g : List Bool → Option (List Bool) := fun w =>
    if gCond w then some (decPair.decode w).1 else none
  have hg_iff : ∀ w y, g w = some y ↔
      w = encPair encBits encBits (decPair.decode w) ∧
        (decPair.decode w).2.length = p.eval (decPair.decode w).1.length ∧
        V (decPair.decode w) = true ∧ (decPair.decode w).1 = y := by
    intro w y
    by_cases hcond : gCond w = true
    · simp only [g, hcond, ↓reduceIte, Option.some.injEq]
      dsimp [gCond] at hcond
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      exact ⟨fun h => ⟨hcond.1.1, hcond.1.2, hcond.2, h⟩, fun h => h.2.2.2⟩
    · have hfalse : gCond w = false := Bool.eq_false_iff.2 hcond
      simp only [g, hfalse, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_iff, not_and]
      intro hw hlen hVxy _
      apply hcond
      dsimp [gCond]
      simp only [Bool.and_eq_true, beq_iff_eq]
      exact ⟨⟨hw, hlen⟩, hVxy⟩
  have hg_poly : ComputableInPolyTime g encBits (encOption encBits) := by
    have hdec : ComputableInPolyTime decPair.decode encBits (encPair encBits encBits) :=
      decPair.computableInPolyTime
    have henc : ComputableInPolyTime (fun xy : List Bool × List Bool => encPair encBits encBits xy)
        (encPair encBits encBits) encBits := by
      have h1 : ComputableInPolyTime (fun xy : List Bool × List Bool => frame xy.1)
          (encPair encBits encBits) encBits :=
        (ComputableInPolyTime.bitsFrame encBits).comp (ComputableInPolyTime.fst encBits encBits)
      have h2 : ComputableInPolyTime (fun xy : List Bool × List Bool => xy.2)
          (encPair encBits encBits) encBits := ComputableInPolyTime.snd encBits encBits
      exact ComputableInPolyTime.bitsAppend h1 h2
    have hcond : ComputableInPolyTime gCond encBits encBool := by
      have h1 : ComputableInPolyTime
          (fun w => w == encPair encBits encBits (decPair.decode w)) encBits encBool :=
        ComputableInPolyTime.beq ComputableInPolyTime.id' (henc.comp hdec)
      have h2 : ComputableInPolyTime
          (fun w => (decPair.decode w).2.length == p.eval (decPair.decode w).1.length)
          encBits encBool :=
        ComputableInPolyTime.unary_beq
          ((ComputableInPolyTime.length encBool).comp hdec.snd')
          ((ComputableInPolyTime.unary_eval p).comp
            ((ComputableInPolyTime.length encBool).comp hdec.fst'))
      have h3 : ComputableInPolyTime (fun w => V (decPair.decode w)) encBits encBool :=
        hV.comp hdec
      exact ComputableInPolyTime.bool_and.comp
        ((ComputableInPolyTime.bool_and.comp (h1.prod h2)).prod h3)
    exact hcond.ite ((ComputableInPolyTime.optionSome encBits).comp hdec.fst')
      (ComputableInPolyTime.const none)
  refine ⟨g, hg_poly, ?_, ?_, ?_⟩
  · refine ⟨2 * Polynomial.X + 1 + p, fun w y hw => ?_⟩
    rw [hg_iff] at hw
    rcases hw with ⟨hw_eq, hlen, _, hy_eq⟩
    conv_lhs => rw [hw_eq, length_encPair, encBits_apply, encBits_apply, hlen]
    rw [hy_eq]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X,
      Polynomial.eval_one]
    omega
  · intro y
    let A := Finset.univ.filter fun v : Fin (p.eval y.length) → Bool => V (y, List.ofFn v) = true
    refine ⟨A.image (fun v => encPair encBits encBits (y, List.ofFn v)), fun u => ?_, ?_⟩
    · constructor
      · intro hu
        rw [hg_iff] at hu
        rcases hu with ⟨hu_eq, hlen, hVxy, hy_eq⟩
        rw [hy_eq] at hlen
        have hVxy' : V (y, (decPair.decode u).2) = true := by
          rw [← hy_eq, Prod.mk.eta]
          exact hVxy
        let v : Fin (p.eval y.length) → Bool := fun i => (decPair.decode u).2[i]'(by omega)
        have hv_eq : List.ofFn v = (decPair.decode u).2 := by
          apply List.ext_getElem
          · simp [hlen]
          · intro i hi1 hi2
            simp [v]
        refine Finset.mem_image.2 ⟨v, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · simpa [hv_eq] using hVxy'
        · rw [hv_eq, ← hy_eq, ← hu_eq]
      · intro hu
        rcases Finset.mem_image.1 hu with ⟨v, hv, rfl⟩
        rw [Finset.mem_filter] at hv
        have hdec_eq : decPair.decode (encPair encBits encBits (y, List.ofFn v)) =
            (y, List.ofFn v) := decPair.decode_enc _
        rw [hg_iff, hdec_eq]
        exact ⟨rfl, List.length_ofFn, hv.2, rfl⟩
    · refine (Finset.card_image_le).trans ?_
      have hcard : A.card = c y := by
        rw [hc y, encBits_apply]
        rfl
      rw [hcard]
      by_cases hy : y ∈ L
      · exact ((hacc y).2 hy).2
      · rw [(hacc y).1 hy]; exact Nat.zero_le _
  · rintro ⟨h, hh, hinv⟩
    let dec : List Bool → Bool := fun y =>
      (h y).elim false fun u => g u == some y
    have hdec_poly : ComputableInPolyTime dec encBits encBool := by
      have hbody : ComputableInPolyTime (fun p : List Bool × List Bool => g p.2 == some p.1)
          (encPair encBits encBits) encBool := by
        have hg' : ComputableInPolyTime (fun p : List Bool × List Bool => g p.2)
            (encPair encBits encBits) (encOption encBits) :=
          hg_poly.comp (ComputableInPolyTime.snd encBits encBits)
        have hsome : ComputableInPolyTime (fun p : List Bool × List Bool => some p.1)
            (encPair encBits encBits) (encOption encBits) :=
          (ComputableInPolyTime.optionSome encBits).comp
            (ComputableInPolyTime.fst encBits encBits)
        exact ComputableInPolyTime.beq hg' hsome
      exact ComputableInPolyTime.optionElimWithInput (body := fun y u => g u == some y)
        hh (ComputableInPolyTime.const false) hbody
    apply hnotP
    refine ⟨dec, hdec_poly, fun y => ?_⟩
    constructor
    · intro hy
      have hc_pos : 1 ≤ c y := ((hacc y).2 hy).1
      rw [hc y, encBits_apply] at hc_pos
      have hne : ∃ v : Fin (p.eval y.length) → Bool, V (y, List.ofFn v) = true := by
        by_contra hnone
        push Not at hnone
        have h0 : acceptCount V y (p.eval y.length) = 0 := by
          rw [acceptCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro v _
          exact hnone v
        omega
      obtain ⟨v, hv⟩ := hne
      have hg_ex : ∃ u, g u = some y := by
        refine ⟨encPair encBits encBits (y, List.ofFn v), ?_⟩
        have hdec_eq : decPair.decode (encPair encBits encBits (y, List.ofFn v)) =
            (y, List.ofFn v) := decPair.decode_enc _
        rw [hg_iff, hdec_eq]
        exact ⟨rfl, List.length_ofFn, hv, rfl⟩
      obtain ⟨u, hu, hgu⟩ := hinv y hg_ex
      simp [dec, hu, hgu]
    · intro hy_true
      dsimp [dec] at hy_true
      cases hres : h y with
      | none => simp [hres] at hy_true
      | some u =>
        simp only [hres, Option.elim_some, beq_iff_eq] at hy_true
        by_contra hy_not
        have hc0 : c y = 0 := (hacc y).1 hy_not
        rw [hc y, encBits_apply] at hc0
        rw [hg_iff] at hy_true
        rcases hy_true with ⟨_, hlen, hVxy, hy_eq⟩
        rw [hy_eq] at hlen
        have hVxy' : V (y, (decPair.decode u).2) = true := by
          rw [← hy_eq, Prod.mk.eta]
          exact hVxy
        let v : Fin (p.eval y.length) → Bool := fun i => (decPair.decode u).2[i]'(by omega)
        have hv_eq : List.ofFn v = (decPair.decode u).2 := by
          apply List.ext_getElem
          · simp [hlen]
          · intro i hi1 hi2
            simp [v]
        have hmem : v ∈ Finset.univ.filter fun w : Fin (p.eval y.length) → Bool =>
            V (y, List.ofFn w) = true := by
          simpa [hv_eq] using hVxy'
        have hpos : 0 < acceptCount V y (p.eval y.length) := Finset.card_pos.2 ⟨v, hmem⟩
        omega

private lemma isPrefix_iff_len_take {α : Type*} {a b : List α} :
    a <+: b ↔ a.length ≤ b.length ∧ a = b.take a.length := by
  constructor
  · rintro ⟨t, rfl⟩
    simp
  · rintro ⟨_, heq⟩
    refine ⟨b.drop a.length, ?_⟩
    conv_rhs => rw [← List.take_append_drop a.length b, ← heq]

/-- Reverse direction of Proposition 2.1 for nondecreasing `f`: an `f(n)`-to-one partial
one-way function implies `P ≠ UP_{≤ f(n)}`. -/
theorem P_ne_UPle_of_exists_owf {f : ℕ → ℕ} (hf_mono : Monotone f)
    {g : List Bool → Option (List Bool)} (hg : IsPartialOneWayFunction f g) :
    P encBits ≠ UPle encBits f := by
  rcases hg with ⟨hg_poly, ⟨q, hq⟩, hdeg, hnot_inv⟩
  let decPair := Decoder.pair Decoder.bits Decoder.bits
  let L_g : Set (List Bool) :=
    {w | ∃ y pref : List Bool, w = encPair encBits encBits (y, pref) ∧
      ∃ u : List Bool, g u = some y ∧ pref <+: u}
  have hLg_mem : L_g ∈ UPle encBits f := by
    let P_len : Polynomial ℕ := 2 * q + 1
    let V : List Bool × List Bool → Bool := fun p =>
      let w := p.1
      let z := p.2
      let yp := decPair.decode w
      let y := yp.1
      let pref := yp.2
      let k := (firstTrueState z).1
      let u := (z.drop (k + 1)).take k
      (w == encPair encBits encBits yp) && (firstTrueState z).2 && (k ≤ q.eval y.length) &&
        (u.length == k) && ((z.drop (2 * k + 1)).all (fun b => !b)) &&
        (g u == some y) && (pref <+: u)
    have hV_poly : ComputableInPolyTime V (encPair encBits encBits) encBool := by
      have hgw : ComputableInPolyTime (fun p : List Bool × List Bool => p.1)
          (encPair encBits encBits) encBits := ComputableInPolyTime.fst encBits encBits
      have hgz : ComputableInPolyTime (fun p : List Bool × List Bool => p.2)
          (encPair encBits encBits) encBits := ComputableInPolyTime.snd encBits encBits
      have hyp : ComputableInPolyTime (fun p : List Bool × List Bool => decPair.decode p.1)
          (encPair encBits encBits) (encPair encBits encBits) :=
        decPair.computableInPolyTime.comp hgw
      have hy : ComputableInPolyTime (fun p : List Bool × List Bool => (decPair.decode p.1).1)
          (encPair encBits encBits) encBits := hyp.fst'
      have hpref : ComputableInPolyTime (fun p : List Bool × List Bool => (decPair.decode p.1).2)
          (encPair encBits encBits) encBits := hyp.snd'
      have henc_yp : ComputableInPolyTime
          (fun p : List Bool × List Bool => encPair encBits encBits (decPair.decode p.1))
          (encPair encBits encBits) encBits :=
        ComputableInPolyTime.bitsAppend
          ((ComputableInPolyTime.bitsFrame encBits).comp hy) hpref
      have hc1 : ComputableInPolyTime
          (fun p : List Bool × List Bool => p.1 == encPair encBits encBits (decPair.decode p.1))
          (encPair encBits encBits) encBool := ComputableInPolyTime.beq hgw henc_yp
      have hst : ComputableInPolyTime (fun p : List Bool × List Bool => firstTrueState p.2)
          (encPair encBits encBits) (encPair encUnary encBool) :=
        computable_firstTrueState.comp hgz
      have hk : ComputableInPolyTime (fun p : List Bool × List Bool => (firstTrueState p.2).1)
          (encPair encBits encBits) encUnary := hst.fst'
      have hc2 : ComputableInPolyTime (fun p : List Bool × List Bool => (firstTrueState p.2).2)
          (encPair encBits encBits) encBool := hst.snd'
      have hylen : ComputableInPolyTime
          (fun p : List Bool × List Bool => (decPair.decode p.1).1.length)
          (encPair encBits encBits) encUnary :=
        (ComputableInPolyTime.length encBool).comp hy
      have hqeval : ComputableInPolyTime
          (fun p : List Bool × List Bool => q.eval (decPair.decode p.1).1.length)
          (encPair encBits encBits) encUnary :=
        (ComputableInPolyTime.unary_eval q).comp hylen
      have hc3 : ComputableInPolyTime
          (fun p : List Bool × List Bool =>
            decide ((firstTrueState p.2).1 ≤ q.eval (decPair.decode p.1).1.length))
          (encPair encBits encBits) encBool :=
        ComputableInPolyTime.unary_le' hk hqeval
      have hu : ComputableInPolyTime
          (fun p : List Bool × List Bool => (p.2.drop ((firstTrueState p.2).1 + 1)).take
            (firstTrueState p.2).1)
          (encPair encBits encBits) encBits := by
        have hk1 : ComputableInPolyTime
            (fun p : List Bool × List Bool => (firstTrueState p.2).1 + 1)
            (encPair encBits encBits) encUnary :=
          ComputableInPolyTime.unary_add' hk (ComputableInPolyTime.const 1)
        exact ComputableInPolyTime.bitsTakeWithInput
          (ComputableInPolyTime.bitsDropWithInput hgz hk1) hk
      have hc4 : ComputableInPolyTime
          (fun p : List Bool × List Bool =>
            ((p.2.drop ((firstTrueState p.2).1 + 1)).take (firstTrueState p.2).1).length ==
              (firstTrueState p.2).1)
          (encPair encBits encBits) encBool :=
        ComputableInPolyTime.unary_beq ((ComputableInPolyTime.length encBool).comp hu) hk
      have hc5 : ComputableInPolyTime
          (fun p : List Bool × List Bool =>
            (p.2.drop (2 * (firstTrueState p.2).1 + 1)).all (fun b => !b))
          (encPair encBits encBits) encBool := by
        have hidx : ComputableInPolyTime
            (fun p : List Bool × List Bool => 2 * (firstTrueState p.2).1 + 1)
            (encPair encBits encBits) encUnary :=
          ComputableInPolyTime.unary_add'
            (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hk)
            (ComputableInPolyTime.const 1)
        have hdrop := ComputableInPolyTime.bitsDropWithInput hgz hidx
        exact ComputableInPolyTime.bitsAllWithInput hdrop
          ((ComputableInPolyTime.of_finite (fun b : Bool => !b)).comp
            (ComputableInPolyTime.snd _ _))
      have hc6 : ComputableInPolyTime
          (fun p : List Bool × List Bool =>
            g ((p.2.drop ((firstTrueState p.2).1 + 1)).take (firstTrueState p.2).1) ==
              some (decPair.decode p.1).1)
          (encPair encBits encBits) encBool :=
        ComputableInPolyTime.beq (hg_poly.comp hu)
          ((ComputableInPolyTime.optionSome encBits).comp hy)
      have hc7 : ComputableInPolyTime
          (fun p : List Bool × List Bool => decide ((decPair.decode p.1).2 <+:
            ((p.2.drop ((firstTrueState p.2).1 + 1)).take (firstTrueState p.2).1)))
          (encPair encBits encBits) encBool := by
        have htake := ComputableInPolyTime.bitsTakeWithInput hu
          ((ComputableInPolyTime.length encBool).comp hpref)
        have hle := ComputableInPolyTime.unary_le'
          ((ComputableInPolyTime.length encBool).comp hpref)
          ((ComputableInPolyTime.length encBool).comp hu)
        have heq := ComputableInPolyTime.beq hpref htake
        convert ComputableInPolyTime.bool_and.comp (hle.prod heq) using 1
        funext p
        apply Bool.eq_iff_iff.2
        simp only [Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        exact isPrefix_iff_len_take
      have h12 := ComputableInPolyTime.bool_and.comp (hc1.prod hc2)
      have h123 := ComputableInPolyTime.bool_and.comp (h12.prod hc3)
      have h1234 := ComputableInPolyTime.bool_and.comp (h123.prod hc4)
      have h12345 := ComputableInPolyTime.bool_and.comp (h1234.prod hc5)
      have h123456 := ComputableInPolyTime.bool_and.comp (h12345.prod hc6)
      exact ComputableInPolyTime.bool_and.comp (h123456.prod hc7)
    refine ⟨fun w => acceptCount V w (P_len.eval w.length), ⟨P_len, V, hV_poly, fun _ => rfl⟩,
      fun w => ?_⟩
    have hzero : ∀ {w}, w ∉ L_g → acceptCount V w (P_len.eval w.length) = 0 := by
      intro w hw
      rw [acceptCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro v _
      by_contra htrue
      dsimp [V] at htrue
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at htrue
      rcases htrue with ⟨⟨⟨⟨⟨⟨hw_eq, _⟩, _⟩, _⟩, _⟩, hgu⟩, hpref_u⟩
      exact hw ⟨(decPair.decode w).1, (decPair.decode w).2, hw_eq, _, hgu, hpref_u⟩
    refine ⟨hzero, fun hw => ?_⟩
    rcases hw with ⟨y, pref, rfl, u₀, hgu₀, hpref₀⟩
    set w := encPair encBits encBits (y, pref)
    have hdec_w : decPair.decode w = (y, pref) := decPair.decode_enc _
    have hy_le_w : y.length ≤ w.length := by
      change y.length ≤ (encPair encBits encBits (y, pref)).length
      rw [length_encPair, encBits_apply, encBits_apply]
      dsimp
      omega
    have hq_mono : q.eval y.length ≤ q.eval w.length := by
      clear * - hy_le_w
      induction q using Polynomial.induction_on' with
      | add a b ha hb => simpa [Polynomial.eval_add] using add_le_add ha hb
      | monomial d c =>
        simp only [Polynomial.eval_monomial]
        exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left hy_le_w d)
    let encodeWitness : List Bool → List Bool := fun u =>
      List.replicate u.length false ++ [true] ++ u ++
        List.replicate (P_len.eval w.length - (2 * u.length + 1)) false
    have henc_len : ∀ u, u.length ≤ q.eval y.length →
        (encodeWitness u).length = P_len.eval w.length := by
      intro u hu
      dsimp [encodeWitness, P_len]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
        Polynomial.eval_one,
        List.length_append, List.length_replicate, List.length_cons, List.length_nil]
      omega
    have henc_V : ∀ u, g u = some y → pref <+: u →
        ∀ hlen : (encodeWitness u).length = P_len.eval w.length,
        V (w, List.ofFn (fun i : Fin (P_len.eval w.length) =>
          (encodeWitness u)[i]'(by omega))) = true := by
      intro u hgu hpref hlen
      have hof : List.ofFn (fun i : Fin (P_len.eval w.length) =>
          (encodeWitness u)[i]'(by omega)) = encodeWitness u := by
        apply List.ext_getElem <;> simp [hlen]
      rw [hof]
      have hu_q : u.length ≤ q.eval y.length := hq u y hgu
      have hft : firstTrueState (encodeWitness u) = (u.length, true) := by
        dsimp [encodeWitness]
        rw [List.append_assoc]
        exact firstTrueState_replicate_false_cons_true u.length _
      have hdrop1 : (encodeWitness u).drop (u.length + 1) =
          u ++ List.replicate (P_len.eval w.length - (2 * u.length + 1)) false := by
        dsimp [encodeWitness]
        rw [List.append_assoc, List.drop_append]
        have hlen1 : (List.replicate u.length false ++ [true]).length = u.length + 1 := by simp
        rw [hlen1, Nat.sub_self, List.drop_of_length_le hlen1.le, List.nil_append, List.drop_zero]
      have htake1 : ((encodeWitness u).drop (u.length + 1)).take u.length = u := by
        rw [hdrop1, List.take_left' rfl]
      have hdrop2 : (encodeWitness u).drop (2 * u.length + 1) =
          List.replicate (P_len.eval w.length - (2 * u.length + 1)) false := by
        dsimp [encodeWitness]
        have hlen2 : (List.replicate u.length false ++ [true] ++ u).length = 2 * u.length + 1 := by
          simp; omega
        rw [List.drop_append, hlen2, Nat.sub_self, List.drop_of_length_le hlen2.le, List.nil_append,
          List.drop_zero]
      dsimp [V]
      simp only [hdec_w, hft, htake1, hdrop2, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
        List.all_replicate]
      simp [w, hu_q, hgu, hpref]
    have hpos : 1 ≤ acceptCount V w (P_len.eval w.length) := by
      have hlen0 := henc_len u₀ (hq u₀ y hgu₀)
      let v₀ : Fin (P_len.eval w.length) → Bool := fun i => (encodeWitness u₀)[i]'(by omega)
      exact Finset.card_pos.2 ⟨v₀, Finset.mem_filter.2 ⟨Finset.mem_univ _,
        henc_V u₀ hgu₀ hpref₀ hlen0⟩⟩
    obtain ⟨B, hB_mem, hB_card⟩ := hdeg y
    have hle_B : acceptCount V w (P_len.eval w.length) ≤ B.card := by
      let decodeWitness : (Fin (P_len.eval w.length) → Bool) → List Bool := fun v =>
        let z := List.ofFn v
        let k := (firstTrueState z).1
        (z.drop (k + 1)).take k
      refine Finset.card_le_card_of_injOn decodeWitness (fun v hv => ?_)
        (fun v₁ hv₁ v₂ hv₂ heq => ?_)
      · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hv
        dsimp [V] at hv
        simp only [hdec_w, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv
        exact (hB_mem _).1 hv.1.2
      · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
        dsimp [V] at hv₁ hv₂
        simp only [hdec_w, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
          List.all_eq_true, Bool.not_eq_true'] at hv₁ hv₂
        set z₁ := List.ofFn v₁
        set z₂ := List.ofFn v₂
        set k₁ := (firstTrueState z₁).1
        set k₂ := (firstTrueState z₂).1
        have hlen₁ : (decodeWitness v₁).length = k₁ := hv₁.1.1.1.2
        have hlen₂ : (decodeWitness v₂).length = k₂ := hv₂.1.1.1.2
        have hk_eq : k₁ = k₂ := by rw [← hlen₁, ← hlen₂, heq]
        have hz_eq : z₁ = z₂ := by
          have hdecomp : ∀ (z : List Bool) (k : ℕ),
              (firstTrueState z).2 = true → (firstTrueState z).1 = k →
              ((z.drop (k + 1)).take k).length = k →
              (∀ x ∈ z.drop (2 * k + 1), x = false) →
              z = List.replicate k false ++ [true] ++ (z.drop (k + 1)).take k ++
                List.replicate (z.length - (2 * k + 1)) false := by
            intro z k hst2 hst1 hulen hsuf
            have hz_pos : 0 < z.length := by
              by_contra h0
              have hz_nil : z = [] := List.eq_nil_iff_length_eq_zero.2 (by omega)
              rw [hz_nil] at hst2
              simp [firstTrueState] at hst2
            have hle_drop : k ≤ (z.drop (k + 1)).length := by
              calc k = ((z.drop (k + 1)).take k).length := hulen.symm
                _ ≤ (z.drop (k + 1)).length := by
                  rw [List.length_take]; exact Nat.min_le_right _ _
            have hlen_drop : (z.drop (k + 1)).length = z.length - (k + 1) := List.length_drop
            rw [hlen_drop] at hle_drop
            have hk2 : 2 * k + 1 ≤ z.length := by omega
            have hlt : k < z.length := by omega
            have hprefix_false : ∀ (i : ℕ) (hi : i < k),
                z[i]'(Nat.lt_trans hi hlt) = false := by
              intro i hi
              by_contra htrue
              simp only [Bool.not_eq_false] at htrue
              have htake := firstTrueState_prefix_step (z.take (i + 1)) (z.drop (i + 1))
              rw [List.take_append_drop] at htake
              have hsplit : z.take (i + 1) = z.take i ++ [z[i]'(Nat.lt_trans hi hlt)] :=
                List.take_succ_eq_append_getElem (Nat.lt_trans hi hlt)
              have hstep_eq := firstTrueState_prefix_step (z.take i) [z[i]'(Nat.lt_trans hi hlt)]
              rw [← hsplit] at hstep_eq
              have hle_ft : (firstTrueState (z.take (i + 1))).1 ≤ i := by
                have hft_i : (firstTrueState (z.take i)).1 ≤ i := by
                  simpa [List.length_take_of_le (by omega : i ≤ z.length)] using
                    firstTrueState_le (z.take i)
                rw [hstep_eq, List.foldl_cons, List.foldl_nil, htrue]
                by_cases hst : (firstTrueState (z.take i)).2 = true
                · simp only [hst, ↓reduceIte]; exact hft_i
                · simp only [hst, ↓reduceIte]; exact hft_i
              have hmono : ∀ (l : List Bool) (st : ℕ × Bool),
                  st.2 = true → (l.foldl (fun st b =>
                    if st.2 then st else if b then (st.1, true) else (st.1 + 1, false)) st) =
                      st := by
                intro l
                induction l with
                | nil => intro st _; rfl
                | cons b l ih => intro st hs; rw [List.foldl_cons]; simp [hs, ih st hs]
              have hst_i : (firstTrueState (z.take (i + 1))).2 = true := by
                rw [hstep_eq, List.foldl_cons, List.foldl_nil, htrue]
                by_cases hst : (firstTrueState (z.take i)).2 = true
                · simp [hst]
                · simp [hst]
              have hfinal : firstTrueState z = firstTrueState (z.take (i + 1)) := by
                rw [htake]
                exact hmono _ _ hst_i
              rw [hfinal] at hst1
              omega
            have hk_true : z[k]'hlt = true := by
              by_contra hfalse
              simp only [Bool.not_eq_true] at hfalse
              have htake : z.take (k + 1) = List.replicate (k + 1) false := by
                apply List.ext_getElem
                · simp; omega
                · intro i hi1 hi2
                  simp only [List.length_take, Nat.lt_min] at hi1
                  rw [List.getElem_take, List.getElem_replicate]
                  rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hi1.1) with hlt_i | rfl
                  · exact hprefix_false i hlt_i
                  · exact hfalse
              have hrem : ∀ (l : List Bool) (st : ℕ × Bool),
                  st.1 ≤ (l.foldl (fun st b =>
                    if st.2 then st else if b then (st.1, true) else (st.1 + 1, false)) st).1 := by
                intro l
                induction l with
                | nil => intro st; exact le_rfl
                | cons b l ih =>
                  intro st
                  rw [List.foldl_cons]
                  have hstep : st.1 ≤
                    (if st.2 then st else if b then (st.1, true) else (st.1 + 1, false)).1 := by
                    split_ifs <;> simp
                  exact hstep.trans (ih _)
              have hsplit := firstTrueState_prefix_step (z.take (k + 1)) (z.drop (k + 1))
              rw [List.take_append_drop, htake, firstTrueState_replicate_false] at hsplit
              have hge := hrem (z.drop (k + 1)) (k + 1, false)
              rw [← hsplit] at hge
              omega
            apply List.ext_getElem
            · simp only [List.length_append, List.length_replicate, List.length_cons,
              List.length_nil,
                hulen]
              omega
            · intro i hi1 hi2
              by_cases hi_k : i < k
              · rw [List.getElem_append_left (by simp; omega)]
                rw [List.getElem_append_left (by simp; omega)]
                rw [List.getElem_append_left (by simp; omega)]
                rw [List.getElem_replicate]
                exact hprefix_false i hi_k
              · by_cases hi_eq : i = k
                · subst hi_eq
                  rw [List.getElem_append_left (by simp)]
                  rw [List.getElem_append_left (by simp)]
                  rw [List.getElem_append_right (by simp)]
                  simp [hk_true]
                · by_cases hi_2k : i < 2 * k + 1
                  · rw [List.getElem_append_left (by simp [hulen]; omega)]
                    rw [List.getElem_append_right (by simp; omega)]
                    simp only [List.length_append, List.length_replicate, List.length_cons,
                      List.length_nil]
                    rw [List.getElem_take, List.getElem_drop]
                    congr 1; omega
                  · rw [List.getElem_append_right (by simp [hulen]; omega)]
                    simp only [List.length_append, List.length_replicate, List.length_cons,
                      List.length_nil, hulen, List.getElem_replicate]
                    have hmem_drop : z[i]'hi1 ∈ z.drop (2 * k + 1) := by
                      have hdrop_eq : z[i]'hi1 =
                          (z.drop (2 * k + 1))[i - (2 * k + 1)]'(by simp; omega) := by
                        rw [List.getElem_drop]
                        congr 1; omega
                      rw [hdrop_eq]
                      exact List.getElem_mem _
                    exact hsuf _ hmem_drop
          have hz1 := hdecomp z₁ k₁ hv₁.1.1.1.1.1.2 rfl hv₁.1.1.1.2 hv₁.1.1.2
          have hz2 := hdecomp z₂ k₂ hv₂.1.1.1.1.1.2 rfl hv₂.1.1.1.2 hv₂.1.1.2
          have hlen_eq : z₁.length = z₂.length := by simp [z₁, z₂]
          have heq' : (z₁.drop (k₁ + 1)).take k₁ = (z₂.drop (k₂ + 1)).take k₂ := heq
          rw [← hk_eq] at heq'
          rw [hz1, hz2, ← hk_eq, heq', hlen_eq]
        ext i
        have := congrArg (fun l : List Bool => l[i]?) hz_eq
        simpa [z₁, z₂] using this
    exact ⟨hpos, hle_B.trans (hB_card.trans (hf_mono hy_le_w))⟩
  -- Now assume L_g ∈ P encBits and derive a polynomial-time inverter for g!
  intro hP
  rw [← hP] at hLg_mem
  obtain ⟨dec, hdec_poly, hLg_dec⟩ := hLg_mem
  let extendStep : List Bool → List Bool → List Bool := fun y pref =>
    if (g pref == some y) then pref
    else if dec (encPair encBits encBits (y, pref ++ [false])) then pref ++ [false]
    else if dec (encPair encBits encBits (y, pref ++ [true])) then pref ++ [true]
    else pref
  have hextend_poly : ComputableInPolyTime (fun p : List Bool × List Bool => extendStep p.1 p.2)
      (encPair encBits encBits) encBits := by
    have hy : ComputableInPolyTime (fun p : List Bool × List Bool => p.1)
        (encPair encBits encBits) encBits := ComputableInPolyTime.fst encBits encBits
    have hpref : ComputableInPolyTime (fun p : List Bool × List Bool => p.2)
        (encPair encBits encBits) encBits := ComputableInPolyTime.snd encBits encBits
    have h0 : ComputableInPolyTime (fun p : List Bool × List Bool => p.2 ++ [false])
        (encPair encBits encBits) encBits :=
      ComputableInPolyTime.bitsAppend hpref (ComputableInPolyTime.const [false])
    have h1 : ComputableInPolyTime (fun p : List Bool × List Bool => p.2 ++ [true])
        (encPair encBits encBits) encBits :=
      ComputableInPolyTime.bitsAppend hpref (ComputableInPolyTime.const [true])
    have hp0 : ComputableInPolyTime
        (fun p : List Bool × List Bool => encPair encBits encBits (p.1, p.2 ++ [false]))
        (encPair encBits encBits) encBits :=
      ComputableInPolyTime.bitsAppend ((ComputableInPolyTime.bitsFrame encBits).comp hy) h0
    have hp1 : ComputableInPolyTime
        (fun p : List Bool × List Bool => encPair encBits encBits (p.1, p.2 ++ [true]))
        (encPair encBits encBits) encBits :=
      ComputableInPolyTime.bitsAppend ((ComputableInPolyTime.bitsFrame encBits).comp hy) h1
    have hc0 : ComputableInPolyTime (fun p : List Bool × List Bool => g p.2 == some p.1)
        (encPair encBits encBits) encBool :=
      ComputableInPolyTime.beq (hg_poly.comp hpref)
        ((ComputableInPolyTime.optionSome encBits).comp hy)
    have hc1 : ComputableInPolyTime
        (fun p : List Bool × List Bool => dec (encPair encBits encBits (p.1, p.2 ++ [false])))
        (encPair encBits encBits) encBool := hdec_poly.comp hp0
    have hc2 : ComputableInPolyTime
        (fun p : List Bool × List Bool => dec (encPair encBits encBits (p.1, p.2 ++ [true])))
        (encPair encBits encBits) encBool := hdec_poly.comp hp1
    exact hc0.ite hpref (hc1.ite h0 (hc2.ite h1 hpref))
  let count : List Bool → ℕ := fun y => q.eval y.length
  have hcount : ComputableInPolyTime count encBits encUnary :=
    (ComputableInPolyTime.unary_eval q).comp (ComputableInPolyTime.length encBool)
  have hcand_poly : ComputableInPolyTime
      (fun y => (extendStep y)^[count y] []) encBits encBits := by
    refine ComputableInPolyTime.iterateWith (par := id) (count := count) (init := fun _ => [])
      (step := extendStep) ComputableInPolyTime.id' hcount (ComputableInPolyTime.const [])
      hextend_poly (bound := count) hcount.polyBounded fun y i hi => ?_
    have hlen_fn : ∀ u : List Bool, (extendStep y u).length ≤ u.length + 1 := by
      intro u
      have hite : ∀ (p : Prop) [Decidable p] (a b : List Bool),
          a.length ≤ u.length + 1 → b.length ≤ u.length + 1 →
          (if p then a else b).length ≤ u.length + 1 := by
        intro p _ a b ha hb
        split_ifs <;> assumption
      dsimp [extendStep]
      refine hite _ _ _ (Nat.le_succ _) (hite _ _ _ ?_ (hite _ _ _ ?_ (Nat.le_succ _))) <;>
        simp
    have hlen_step : ∀ m pref, ((extendStep y)^[m] pref).length ≤ pref.length + m := by
      intro m
      induction m with
      | zero => intro pref; simp
      | succ m ih =>
        intro pref
        rw [Function.iterate_succ_apply']
        exact (hlen_fn ((extendStep y)^[m] pref)).trans (by have := ih pref; omega)
    change ((extendStep y)^[i] []).length ≤ count y
    have hle := hlen_step i []
    simp only [List.length_nil, zero_add] at hle
    exact hle.trans hi
  let h : List Bool → Option (List Bool) := fun y =>
    let u := (extendStep y)^[count y] []
    if g u == some y then some u else none
  have hh_poly : ComputableInPolyTime h encBits (encOption encBits) :=
    ComputableInPolyTime.ite
      (ComputableInPolyTime.beq (hg_poly.comp hcand_poly)
        ((ComputableInPolyTime.optionSome encBits).comp ComputableInPolyTime.id'))
      ((ComputableInPolyTime.optionSome encBits).comp hcand_poly)
      (ComputableInPolyTime.const none)
  refine hnot_inv ⟨h, hh_poly, fun y hy_ex => ?_⟩
  have hinv_spec : ∀ i : ℕ,
      (∃ u, g u = some y ∧ ((extendStep y)^[i] []) <+: u) ∧
        (g ((extendStep y)^[i] []) = some y ∨ ((extendStep y)^[i] []).length = i) := by
    intro i
    induction i with
    | zero =>
      obtain ⟨u, hu⟩ := hy_ex
      exact ⟨⟨u, hu, List.nil_prefix⟩, Or.inr rfl⟩
    | succ i ih =>
      rcases ih with ⟨⟨u, hgu, hpref⟩, hdone_or_len⟩
      rw [Function.iterate_succ_apply']
      set cur := (extendStep y)^[i] []
      by_cases hcur : g cur = some y
      · have hstep : extendStep y cur = cur := by simp [extendStep, hcur]
        rw [hstep]
        exact ⟨⟨u, hgu, hpref⟩, Or.inl hcur⟩
      · have hlen_i : cur.length = i := hdone_or_len.resolve_left hcur
        have hlt_u : cur.length < u.length := by
          have hle := hpref.length_le
          by_contra hge
          have heq_len : cur.length = u.length := by omega
          have heq_list : cur = u := List.IsPrefix.eq_of_length hpref heq_len
          exact hcur (heq_list ▸ hgu)
        have hnext_pref : cur ++ [u[cur.length]'hlt_u] <+: u := by
          rw [isPrefix_iff_len_take] at hpref ⊢
          refine ⟨by simp; omega, ?_⟩
          rw [List.length_append, List.length_singleton,
            List.take_succ_eq_append_getElem hlt_u, ← hpref.2]
        have hdec_next : dec (encPair encBits encBits (y, cur ++ [u[cur.length]'hlt_u])) = true :=
          (hLg_dec _).1 ⟨y, cur ++ [u[cur.length]'hlt_u], rfl, u, hgu, hnext_pref⟩
        have hbeq_false : (g cur == some y) = false := beq_eq_false_iff_ne.2 hcur
        have hstep_unfold : extendStep y cur =
            if dec (encPair encBits encBits (y, cur ++ [false])) then cur ++ [false]
            else if dec (encPair encBits encBits (y, cur ++ [true])) then cur ++ [true]
            else cur := by
          dsimp [extendStep]
          rw [hbeq_false]
          rfl
        rw [hstep_unfold]
        cases hbit : u[cur.length]'hlt_u
        · rw [hbit] at hdec_next hnext_pref
          simp only [hdec_next, ↓reduceIte]
          exact ⟨⟨u, hgu, hnext_pref⟩, Or.inr (by simp [hlen_i])⟩
        · by_cases hdec0 : dec (encPair encBits encBits (y, cur ++ [false])) = true
          · simp only [hdec0, ↓reduceIte]
            obtain ⟨_, _, h_eq, u', hgu', hpref'⟩ := (hLg_dec _).2 hdec0
            have hpair := encPair encBits encBits |>.injective h_eq
            cases hpair
            exact ⟨⟨u', hgu', hpref'⟩, Or.inr (by simp [hlen_i])⟩
          · rw [hbit] at hdec_next hnext_pref
            simp only [hdec0, ↓reduceIte, hdec_next]
            exact ⟨⟨u, hgu, hnext_pref⟩, Or.inr (by simp [hlen_i])⟩
  rcases hinv_spec (count y) with ⟨⟨u, hgu, hpref⟩, hdone_or_len⟩
  have hcur_eq : g ((extendStep y)^[count y] []) = some y := by
    cases hdone_or_len with
    | inl h => exact h
    | inr hlen =>
      have hu_le : u.length ≤ count y := hq u y hgu
      have hpref_le : ((extendStep y)^[count y] []).length ≤ u.length := hpref.length_le
      have heq_len : ((extendStep y)^[count y] []).length = u.length := by omega
      have heq : (extendStep y)^[count y] [] = u := List.IsPrefix.eq_of_length hpref heq_len
      rw [heq]; exact hgu
  refine ⟨(extendStep y)^[count y] [], ?_, hcur_eq⟩
  simp [h, hcur_eq]

/-- Bidirectional Proposition 2.1 for nondecreasing `f : ℕ → ℕ⁺`. -/
theorem P_ne_UPle_iff_exists_owf {f : ℕ → ℕ} (hf : ∀ n, 0 < f n) (hf_mono : Monotone f) :
    P encBits ≠ UPle encBits f ↔
      ∃ g : List Bool → Option (List Bool), IsPartialOneWayFunction f g :=
  ⟨exists_owf_of_P_ne_UPle hf, fun ⟨_, hg⟩ => P_ne_UPle_of_exists_owf hf_mono hg⟩

/-- Class-level Proposition 2.1 for `UP_{≤ O(1)}`: holds without any monotonicity restriction
on individual witness functions. -/
theorem P_ne_UPleBigOConst_iff_exists_owf :
    P encBits ≠ UPleBigOConst encBits ↔
      ∃ k : ℕ, 0 < k ∧ ∃ g : List Bool → Option (List Bool),
        IsPartialOneWayFunction (fun _ => k) g := by
  rw [UPleBigOConst_eq_iUnion]
  constructor
  · intro hne
    have hL : ∃ L ∈ ⋃ (k : ℕ) (_ : 0 < k), UPleConst encBits k, L ∉ P encBits := by
      by_contra hsub
      push Not at hsub
      refine hne (Set.Subset.antisymm ?_ fun L hL => hsub L hL)
      intro L hLP
      exact Set.mem_iUnion.2 ⟨1, Set.mem_iUnion.2 ⟨Nat.one_pos,
        show L ∈ UPle encBits (fun _ => 1) from P_subset_UPle encBits (fun _ => Nat.one_pos) hLP⟩⟩
    obtain ⟨L, hmem, hnotP⟩ := hL
    simp only [Set.mem_iUnion] at hmem
    obtain ⟨k, hk, hLk⟩ := hmem
    have hne_k : P encBits ≠ UPle encBits (fun _ => k) := fun heq => by
      apply hnotP
      rw [heq]
      exact hLk
    obtain ⟨g, hg⟩ := exists_owf_of_P_ne_UPle (fun _ => hk) hne_k
    exact ⟨k, hk, g, hg⟩
  · rintro ⟨k, hk, g, hg⟩ heq
    have hne_k := P_ne_UPle_of_exists_owf (f := fun _ => k) (fun _ _ _ => le_rfl) hg
    apply hne_k
    refine Set.Subset.antisymm (P_subset_UPle encBits fun _ => hk) ?_
    rw [heq]
    intro L hL
    exact Set.mem_iUnion.2 ⟨k, Set.mem_iUnion.2 ⟨hk, show L ∈ UPleConst encBits k from hL⟩⟩

/-- Class-level Proposition 2.1 for `UP_{≤ O(log n)}`. -/
theorem P_ne_UPleLog_iff_exists_owf :
    P encBits ≠ UPleClass encBits (BigO fun n => log2p n) ↔
      ∃ f : ℕ → ℕ, (fun n => (f n : ℝ)) ∈ BigO (fun n => log2p n) ∧ (∀ n, 0 < f n) ∧
        ∃ g : List Bool → Option (List Bool), IsPartialOneWayFunction f g := by
  constructor
  · intro hne
    have hL : ∃ L ∈ UPleClass encBits (BigO fun n => log2p n), L ∉ P encBits := by
      by_contra hsub
      push Not at hsub
      refine hne (Set.Subset.antisymm ?_ fun L hL => hsub L hL)
      intro L hLP
      refine Set.mem_iUnion₂.2 ⟨fun _ => 1, ⟨⟨1, Nat.one_pos, 2, by decide, fun n hn => by
        have h1 : (1 : ℝ) ≤ log2p n := by
          rw [log2p_of_one_le (by exact_mod_cast le_trans (by decide : 1 ≤ 2) hn)]
          exact (Real.le_logb_iff_rpow_le one_lt_two (by exact_mod_cast (by omega : 0 < n))).2
            (by simpa using (by exact_mod_cast hn : (2 : ℝ) ≤ n))
        simp only [Nat.cast_one, one_mul]
        exact h1⟩, fun _ => le_rfl⟩, ?_⟩
      simpa [UPle_eq_UPleReal] using P_subset_UPle encBits (fun _ => Nat.one_pos) hLP
    obtain ⟨L, hmem, hnotP⟩ := hL
    rw [mem_UPleClass_iff] at hmem
    obtain ⟨f₀, ⟨c, hc, n₀, hn₀, hf₀⟩, hf1, hLf⟩ := hmem
    rw [UPleReal_eq_floor encBits hf1] at hLf
    have hne_f : P encBits ≠ UPle encBits (fun n => ⌊f₀ n⌋₊) := fun heq =>
      hnotP (heq ▸ hLf)
    obtain ⟨g, hg⟩ := exists_owf_of_P_ne_UPle (fun n => Nat.floor_pos.2 (hf1 n)) hne_f
    refine ⟨fun n => ⌊f₀ n⌋₊, ⟨c, hc, n₀, hn₀, fun n hn => ?_⟩,
      fun n => Nat.floor_pos.2 (hf1 n), g, hg⟩
    exact (Nat.floor_le (le_trans zero_le_one (hf1 n))).trans (hf₀ n hn)
  · rintro ⟨f, ⟨c, hc, n₀, hn₀, hfO⟩, hfpos, g, hg⟩ heq
    let K : ℕ := max c (Finset.sup (Finset.range n₀) fun n => f n) + 1
    let f' : ℕ → ℕ := fun n => K * ⌈max 1 (log2p n)⌉₊
    have hf'_mono : Monotone f' := by
      intro a b hab
      refine Nat.mul_le_mul_left K (Nat.ceil_mono (max_le_max_left 1 (log2p_monotone ?_)))
      exact Nat.cast_le.2 hab
    have hf_le_f' : ∀ n, f n ≤ f' n := by
      intro n
      have hceil_pos : 1 ≤ ⌈max 1 (log2p n)⌉₊ :=
        Nat.ceil_pos.2 (lt_of_lt_of_le zero_lt_one (le_max_left 1 _))
      by_cases hn : n₀ ≤ n
      · have h1 : (f n : ℝ) ≤ c * log2p n := hfO n hn
        have h2 : c * log2p n ≤ K * max 1 (log2p n) := by
          have hcK : (c : ℝ) ≤ K := by exact_mod_cast le_trans (le_max_left _ _) (Nat.le_succ _)
          have hlog_nn : 0 ≤ log2p n := log2p_nonneg n
          exact mul_le_mul hcK (le_max_right 1 _) hlog_nn (by positivity)
        have h3 : (K : ℝ) * max 1 (log2p n) ≤ f' n := by
          dsimp [f']
          push_cast
          exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) (Nat.cast_nonneg _)
        exact_mod_cast h1.trans (h2.trans h3)
      · push Not at hn
        have hmem : n ∈ Finset.range n₀ := Finset.mem_range.2 hn
        have hsup := Finset.le_sup (f := fun m => f m) hmem
        have hfK : f n ≤ K := (hsup.trans (le_max_right _ _)).trans (Nat.le_succ _)
        exact hfK.trans (Nat.le_mul_of_pos_right K hceil_pos)
    have hg' : IsPartialOneWayFunction f' g := by
      refine ⟨hg.1, hg.2.1, fun y => ?_, hg.2.2.2⟩
      obtain ⟨B, hBmem, hBcard⟩ := hg.2.2.1 y
      exact ⟨B, hBmem, hBcard.trans (hf_le_f' y.length)⟩
    have hne_f' := P_ne_UPle_of_exists_owf hf'_mono hg'
    apply hne_f'
    refine Set.Subset.antisymm (P_subset_UPle encBits fun n => ?_) ?_
    · exact Nat.mul_pos (Nat.succ_pos _)
        (Nat.ceil_pos.2 (lt_of_lt_of_le zero_lt_one (le_max_left 1 _)))
    · rw [heq]
      intro L hL
      refine Set.mem_iUnion₂.2 ⟨fun n => (f' n : ℝ), ⟨⟨2 * K, by positivity, 2, by decide,
        fun n hn => ?_⟩, fun n => ?_⟩, ?_⟩
      · have hlog1 : (1 : ℝ) ≤ log2p n := by
          rw [log2p_of_one_le (by exact_mod_cast le_trans (by decide : 1 ≤ 2) hn)]
          exact (Real.le_logb_iff_rpow_le one_lt_two (by exact_mod_cast (by omega : 0 < n))).2
            (by simpa using (by exact_mod_cast hn : (2 : ℝ) ≤ n))
        have hceil_lt : (⌈max 1 (log2p n)⌉₊ : ℝ) ≤ 2 * log2p n := by
          rw [max_eq_right hlog1]
          have hlt := Nat.ceil_lt_add_one (log2p_nonneg n)
          linarith
        dsimp [f']
        push_cast
        nlinarith [show (0 : ℝ) ≤ K from Nat.cast_nonneg K]
      · have h1 : 1 ≤ f' n := Nat.mul_pos (Nat.succ_pos _)
          (Nat.ceil_pos.2 (lt_of_lt_of_le zero_lt_one (le_max_left 1 _)))
        exact Nat.one_le_cast.2 h1
      · rwa [← UPle_eq_UPleReal]

/-- Class-level Proposition 2.1 for `FewP`. -/
theorem P_ne_FewP_iff_exists_owf :
    P encBits ≠ FewP encBits ↔
      ∃ p : Polynomial ℕ, ∃ g : List Bool → Option (List Bool),
        IsPartialOneWayFunction (fun n => p.eval n + 1) g := by
  rw [FewP_eq_UPle_poly]
  constructor
  · intro hne
    have hL : ∃ L ∈ ⋃ p : Polynomial ℕ, UPle encBits (fun n => p.eval n), L ∉ P encBits := by
      by_contra hsub
      push Not at hsub
      refine hne (Set.Subset.antisymm ?_ fun L hL => hsub L hL)
      intro L hLP
      exact Set.mem_iUnion.2 ⟨1, P_subset_UPle encBits (fun _ => by simp) hLP⟩
    obtain ⟨L, hmem, hnotP⟩ := hL
    rw [Set.mem_iUnion] at hmem
    obtain ⟨p, hLp⟩ := hmem
    have hLp1 : L ∈ UPle encBits (fun n => p.eval n + 1) :=
      UPle_mono encBits (fun n => Nat.le_succ _) hLp
    have hne_p : P encBits ≠ UPle encBits (fun n => p.eval n + 1) := fun heq =>
      hnotP (heq ▸ hLp1)
    obtain ⟨g, hg⟩ := exists_owf_of_P_ne_UPle (fun n => Nat.succ_pos _) hne_p
    exact ⟨p, g, hg⟩
  · rintro ⟨p, g, hg⟩ heq
    have hmono : Monotone (fun n => p.eval n + 1) := by
      intro a b hab
      refine Nat.add_le_add_right ?_ 1
      clear * - hab
      induction p using Polynomial.induction_on' with
      | add p₁ p₂ h₁ h₂ => simpa [Polynomial.eval_add] using add_le_add h₁ h₂
      | monomial d c =>
        simp only [Polynomial.eval_monomial]
        exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left hab d)
    have hne_p := P_ne_UPle_of_exists_owf hmono hg
    apply hne_p
    refine Set.Subset.antisymm (P_subset_UPle encBits fun n => Nat.succ_pos _) ?_
    rw [heq]
    intro L hL
    exact Set.mem_iUnion.2 ⟨p + 1, by simpa [Polynomial.eval_add] using hL⟩

end Papers.lipics_mfcs_2022_57
