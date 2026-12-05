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

public import Papers.arxiv_2209_05520.BigTerminals
public import Papers.arxiv_2209_05520.QuadtreeDP
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algorithm 2 (`alg:manytours`, Section 5.1) and Polynomial-Time Certificate

Implements Algorithm 2 (`alg:manytours`, `main.tex:451-479`) for the many-tours regime
(`OPT.length ≥ Γ`):

- `demandCommonDen`, `natDem`: exact polynomial-time common-denominator integer scaling of
  terminal demands (avoiding rational denominator blowup during greedy segmentation).
- `greedySegsNat`: exact greedy segmentation of each Voronoi-cell TSP tour into consecutive
  nonempty segments of demand in `[1/qDen, 2/qDen)` (except at most one final segment `< 1/qDen`),
  proved `ComputableInPolyTime` via `foldlWith_of_bounded_growth`.
- `cellTspTour`, `cellClusters`, `manyToursItems`, `manyToursCoarseInput`, `expandTour`,
  `algManyTours`: Voronoi clustering of small terminals, per-cell Euclidean TSP PTAS, coarse
  big-only instance `I'`, and segment splicing back into `S'`.
- `computableInPolyTime_algManyTours`: full multi-tape Turing-machine polynomial-time certificate.
-/

public section

namespace Papers.arxiv_2209_05520

open Turing.MultiTapeTM

/-! ### Common Denominator for Rational Demands -/

/-- Common positive denominator `D ≥ 1` divisible by all terminal demand denominators of `x`. -/
@[expose] def demandCommonDen (x : RatCVRPInput) : ℕ :=
  ((x.2.map fun p => (p.2.den : ℤ)).prod).natAbs

theorem demandCommonDen_pos (x : RatCVRPInput) : 0 < demandCommonDen x := by
  unfold demandCommonDen
  have hpos : ∀ l : List ℤ, (∀ z ∈ l, (0 : ℤ) < z) → 0 < l.prod := by
    intro l hl
    induction l with
    | nil => simp
    | cons a as ih =>
      rw [List.prod_cons]
      exact mul_pos (hl a List.mem_cons_self) (ih fun z hz => hl z (List.mem_cons_of_mem _ hz))
  have hall : ∀ z ∈ x.2.map (fun p => (p.2.den : ℤ)), (0 : ℤ) < z := by
    intro z hz
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hz
    exact Int.natCast_pos.mpr p.2.pos
  have hp := hpos _ hall
  omega

theorem dvd_demandCommonDen_of_mem {x : RatCVRPInput} {p : RatPoint × ℚ} (hp : p ∈ x.2) :
    p.2.den ∣ demandCommonDen x := by
  unfold demandCommonDen
  have hmem : (p.2.den : ℤ) ∈ x.2.map fun q => (q.2.den : ℤ) := List.mem_map_of_mem hp
  have hdvd := Int.natAbs_dvd_natAbs.mpr (List.dvd_prod hmem)
  simpa using hdvd

/-- Integer-scaled nonnegative demand `(D / q.den) * q.num.natAbs`, satisfying
`(natDem D q : ℚ) / D = q` whenever `0 ≤ q` and `q.den ∣ D`. -/
@[expose] def natDem (D : ℕ) (q : ℚ) : ℕ :=
  (D / q.den) * q.num.natAbs

theorem natDem_div_eq_rat {D : ℕ} {q : ℚ} (hD : 0 < D) (hq : 0 ≤ q) (hdvd : q.den ∣ D) :
    ((natDem D q : ℕ) : ℚ) / (D : ℚ) = q := by
  unfold natDem
  have hnum_nn : 0 ≤ q.num := Rat.num_nonneg.mpr hq
  have hnum_eq : ((q.num.natAbs : ℕ) : ℤ) = q.num := Int.natAbs_of_nonneg hnum_nn
  have hmul : (D / q.den) * q.den = D := Nat.div_mul_cancel hdvd
  have hD0 : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  have hqden0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.pos.ne'
  have hqdef : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
  have hnumQ : ((q.num.natAbs : ℕ) : ℚ) = (q.num : ℚ) := by
    have : (((q.num.natAbs : ℕ) : ℤ) : ℚ) = (q.num : ℚ) := congrArg Int.cast hnum_eq
    simpa using this
  have hmulQ : ((D / q.den : ℕ) : ℚ) * (q.den : ℚ) = (D : ℚ) := by exact_mod_cast hmul
  rw [Nat.cast_mul, hnumQ]
  conv_rhs => rw [hqdef]
  field_simp [hD0, hqden0]
  rw [mul_comm (q.num : ℚ) (D : ℚ), ← hmulQ]
  ring

theorem natDem_div_eq_real {D : ℕ} {q : ℚ} (hD : 0 < D) (hq : 0 ≤ q) (hdvd : q.den ∣ D) :
    ((natDem D q : ℕ) : ℝ) / (D : ℝ) = (q : ℝ) := by
  have h := congrArg (Rat.cast (K := ℝ)) (natDem_div_eq_rat hD hq hdvd)
  simpa using h

theorem computableInPolyTime_demandCommonDen :
    ComputableInPolyTime demandCommonDen encCVRPInput encNat := by
  have hterms := ComputableInPolyTime.snd encRatPoint (encList encTerminal)
  have hden : ComputableInPolyTime (fun p : RatPoint × ℚ => (p.2.den : ℤ)) encTerminal encIntBin :=
    ComputableInPolyTime.intBin_natCast.comp
      (ComputableInPolyTime.rat_den.comp (ComputableInPolyTime.snd encRatPoint encRat))
  have hprod := ComputableInPolyTime.intBin_natAbs.comp
    (ComputableInPolyTime.intBin_prod.comp ((ComputableInPolyTime.map hden).comp hterms))
  exact computableInPolyTime_congr hprod fun _ => rfl

theorem computableInPolyTime_natDem :
    ComputableInPolyTime (fun p : ℕ × ℚ => natDem p.1 p.2) (encPair encNat encRat) encNat := by
  have hD := ComputableInPolyTime.fst encNat encRat
  have hq := ComputableInPolyTime.snd encNat encRat
  have hqden := ComputableInPolyTime.rat_den.comp hq
  have hqnum := ComputableInPolyTime.intBin_natAbs.comp (ComputableInPolyTime.rat_num.comp hq)
  exact computableInPolyTime_congr
    (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.binary_div' hD hqden) hqnum)
    fun _ => rfl

/-! ### Greedy Tour Segmentation (`main.tex:461`) -/

/-- State `((curSum, isOpen), revSegs)` for single-pass greedy segmentation in reverse order. -/
abbrev SegState := (ℕ × Bool) × List (List (ℕ × ℕ))

/-- One step of greedy segmentation along a cell tour of `(origIdx, natDem)` entries with
rational demand threshold `1 / qDen` scaled by `D`. -/
@[expose] def greedySegStepNat (qDen D : ℕ) (st : SegState) (item : ℕ × ℕ) : SegState :=
  let segs' :=
    if st.1.2 then
      match st.2 with
      | [] => [[item]]
      | cur :: rest => (item :: cur) :: rest
    else [item] :: st.2
  let dem' := if st.1.2 then st.1.1 + item.2 else item.2
  if decide (D ≤ dem' * qDen) then ((0, false), segs') else ((dem', true), segs')

/-- Greedily partitions a cell tour `tour : List (ℕ × ℕ)` into consecutive nonempty segments
preserving exact tour order, with every segment except possibly the last having scaled demand
`≥ D / qDen` (`main.tex:461`). -/
@[expose] def greedySegsNat (qDen D : ℕ) (tour : List (ℕ × ℕ)) : List (List (ℕ × ℕ)) :=
  let res := tour.foldl (greedySegStepNat qDen D) ((0, false), [])
  (res.2.reverse).map List.reverse

/-- Invariant for `tour.foldl (greedySegStepNat qDen D)`. -/
private def SegInv (qDen D : ℕ) (seen : List (ℕ × ℕ)) (st : SegState) : Prop :=
  ((st.2.reverse).map List.reverse).flatten = seen ∧
  (∀ seg ∈ st.2, seg ≠ []) ∧
  (if st.1.2 then
    match st.2 with
    | [] => False
    | cur :: rest =>
      st.1.1 = (cur.map Prod.snd).sum ∧
      st.1.1 * qDen < D ∧
      (∀ seg ∈ rest, D ≤ (seg.map Prod.snd).sum * qDen)
  else
    st.1.1 = 0 ∧ ∀ seg ∈ st.2, D ≤ (seg.map Prod.snd).sum * qDen)

/-- Additional upper-bound invariant when every item has scaled demand `< D / qDen`. -/
private def SegSmallInv (qDen D : ℕ) (st : SegState) : Prop :=
  ∀ seg ∈ st.2, (seg.map Prod.snd).sum * qDen < 2 * D

private theorem flatten_rev_map_rev_cons (a : List (ℕ × ℕ)) (rest : List (List (ℕ × ℕ))) :
    (((a :: rest).reverse).map List.reverse).flatten =
      ((rest.reverse).map List.reverse).flatten ++ a.reverse := by
  simp [List.reverse_cons, List.map_append, List.flatten_append]

private theorem greedySegStepNat_inv (qDen D : ℕ) {seen : List (ℕ × ℕ)} {st : SegState}
    (hinv : SegInv qDen D seen st) (item : ℕ × ℕ) :
    SegInv qDen D (seen ++ [item]) (greedySegStepNat qDen D st item) := by
  rcases hinv with ⟨hfl, hne, hstate⟩
  unfold greedySegStepNat
  cases hopen : st.1.2 with
  | false =>
    simp only [hopen, Bool.false_eq_true, ↓reduceIte] at hstate ⊢
    have hfl' : ((([item] :: st.2).reverse).map List.reverse).flatten = seen ++ [item] := by
      rw [flatten_rev_map_rev_cons, hfl]; simp
    have hne' : ∀ seg ∈ [item] :: st.2, seg ≠ [] := fun seg hs => by
      rcases List.mem_cons.mp hs with rfl | hs'
      · simp
      · exact hne seg hs'
    by_cases hge : D ≤ item.2 * qDen
    · simp only [hge, decide_true, ↓reduceIte]
      refine ⟨hfl', hne', rfl, fun seg hs => ?_⟩
      rcases List.mem_cons.mp hs with rfl | hs'
      · simpa using hge
      · exact hstate.2 seg hs'
    · simp only [hge, decide_false, Bool.false_eq_true, ↓reduceIte]
      refine ⟨hfl', hne', ?_⟩
      simp only [List.map_singleton, List.sum_singleton]
      exact ⟨trivial, Nat.lt_of_not_le hge, hstate.2⟩
  | true =>
    simp only [hopen, ↓reduceIte] at hstate ⊢
    cases hst2 : st.2 with
    | nil => simp [hst2] at hstate
    | cons cur rest =>
      simp only [hst2] at hstate hfl hne ⊢
      obtain ⟨hsum, hlt, hrest⟩ := hstate
      have hfl' :
          ((((item :: cur) :: rest).reverse).map List.reverse).flatten = seen ++ [item] := by
        rw [flatten_rev_map_rev_cons, List.reverse_cons, ← List.append_assoc,
          ← flatten_rev_map_rev_cons, hfl]
      have hne' : ∀ seg ∈ (item :: cur) :: rest, seg ≠ [] := fun seg hs => by
        rcases List.mem_cons.mp hs with rfl | hs'
        · simp
        · exact hne seg (List.mem_cons_of_mem _ hs')
      have hcur_sum : ((item :: cur).map Prod.snd).sum = st.1.1 + item.2 := by
        simp [hsum, Nat.add_comm]
      by_cases hge : D ≤ (st.1.1 + item.2) * qDen
      · simp only [hge, decide_true, ↓reduceIte]
        refine ⟨hfl', hne', rfl, fun seg hs => ?_⟩
        rcases List.mem_cons.mp hs with rfl | hs'
        · rwa [hcur_sum]
        · exact hrest seg hs'
      · simp only [hge, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact ⟨hfl', hne', hcur_sum.symm, Nat.lt_of_not_le hge, hrest⟩

private theorem greedySegStepNat_smallInv (qDen D : ℕ) {seen : List (ℕ × ℕ)} {st : SegState}
    (hinv : SegInv qDen D seen st) (hsm : SegSmallInv qDen D st) {item : ℕ × ℕ}
    (hitem : item.2 * qDen < D) :
    SegSmallInv qDen D (greedySegStepNat qDen D st item) := by
  rcases hinv with ⟨_, _, hstate⟩
  unfold greedySegStepNat SegSmallInv at *
  cases hopen : st.1.2 with
  | false =>
    simp only [hopen, Bool.false_eq_true, ↓reduceIte] at hstate ⊢
    split_ifs <;> intro seg hs <;> rcases List.mem_cons.mp hs with rfl | hs'
    · simp only [List.map_singleton, List.sum_singleton]; omega
    · exact hsm seg hs'
    · simp only [List.map_singleton, List.sum_singleton]; omega
    · exact hsm seg hs'
  | true =>
    simp only [hopen, ↓reduceIte] at hstate ⊢
    cases hst2 : st.2 with
    | nil => simp [hst2] at hstate
    | cons cur rest =>
      simp only [hst2] at hstate ⊢
      obtain ⟨hsum, hlt, _⟩ := hstate
      have hcur_lt : ((item :: cur).map Prod.snd).sum * qDen < 2 * D := by
        simp only [List.map_cons, List.sum_cons]
        have hmul : (item.2 + (cur.map Prod.snd).sum) * qDen =
            item.2 * qDen + (cur.map Prod.snd).sum * qDen := Nat.add_mul _ _ _
        rw [hmul, ← hsum]; omega
      split_ifs <;> intro seg hs <;> rcases List.mem_cons.mp hs with rfl | hs'
      · exact hcur_lt
      · exact hsm seg (by rw [hst2]; exact List.mem_cons_of_mem _ hs')
      · exact hcur_lt
      · exact hsm seg (by rw [hst2]; exact List.mem_cons_of_mem _ hs')

/-- Full structural specification of `greedySegsNat`: exact order-preserving partition into
nonempty segments, decomposing as `goodSegs ++ badSegs` with `badSegs.length ≤ 1`. -/
theorem greedySegsNat_spec (qDen D : ℕ) (tour : List (ℕ × ℕ)) :
    let segs := greedySegsNat qDen D tour
    segs.flatten = tour ∧
    (∀ seg ∈ segs, seg ≠ []) ∧
    ∃ goodSegs badSegs : List (List (ℕ × ℕ)),
      segs = goodSegs ++ badSegs ∧
      badSegs.length ≤ 1 ∧
      (∀ seg ∈ goodSegs, D ≤ (seg.map Prod.snd).sum * qDen) ∧
      (∀ seg ∈ badSegs, (seg.map Prod.snd).sum * qDen < D) ∧
      ((∀ p ∈ tour, p.2 * qDen < D) →
        ∀ seg ∈ goodSegs, (seg.map Prod.snd).sum * qDen < 2 * D) := by
  have hfold : ∀ (l seen : List (ℕ × ℕ)) (st : SegState),
      SegInv qDen D seen st →
      SegInv qDen D (seen ++ l) (l.foldl (greedySegStepNat qDen D) st) := by
    intro l
    induction l with
    | nil => intro seen st h; simpa using h
    | cons a as ih =>
      intro seen st h
      simpa [List.foldl_cons, List.append_assoc] using
        ih (seen ++ [a]) (greedySegStepNat qDen D st a) (greedySegStepNat_inv qDen D h a)
  have hfold_sm : ∀ (l seen : List (ℕ × ℕ)) (st : SegState),
      SegInv qDen D seen st → SegSmallInv qDen D st →
      (∀ p ∈ l, p.2 * qDen < D) →
      SegSmallInv qDen D (l.foldl (greedySegStepNat qDen D) st) := by
    intro l
    induction l with
    | nil => intro _ _ _ hsm _; exact hsm
    | cons a as ih =>
      intro seen st hinv hsm hall
      exact ih (seen ++ [a]) _ (greedySegStepNat_inv qDen D hinv a)
        (greedySegStepNat_smallInv qDen D hinv hsm (hall a List.mem_cons_self))
        (fun p hp => hall p (List.mem_cons_of_mem a hp))
  have hinit : SegInv qDen D [] ((0, false), []) := by
    refine ⟨by simp, (fun _ h => nomatch h), by simp⟩
  have hinit_sm : SegSmallInv qDen D ((0, false), []) := fun _ h => nomatch h
  have hres := hfold tour [] ((0, false), []) hinit
  simp only [List.nil_append] at hres
  set res := tour.foldl (greedySegStepNat qDen D) ((0, false), [])
  rcases hres with ⟨hfl, hne, hstate⟩
  dsimp only [greedySegsNat]
  refine ⟨hfl, fun seg hseg => ?_, ?_⟩
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hseg
    have hne_s := hne s (List.mem_reverse.mp hs)
    exact fun hnil => hne_s (List.reverse_eq_nil_iff.mp hnil)
  · have hsum_rev : ∀ s : List (ℕ × ℕ), (s.reverse.map Prod.snd).sum = (s.map Prod.snd).sum := by
      intro s; rw [List.map_reverse, List.sum_reverse]
    cases hopen : res.1.2 with
    | false =>
      simp only [hopen, Bool.false_eq_true, ↓reduceIte] at hstate
      refine ⟨res.2.reverse.map List.reverse, [], by simp [res], by simp, ?_,
        (fun _ h => nomatch h), ?_⟩
      · intro seg hseg
        obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hseg
        rw [hsum_rev]
        exact hstate.2 s (List.mem_reverse.mp hs)
      · intro hall seg hseg
        have hsm := hfold_sm tour [] ((0, false), []) hinit hinit_sm hall
        obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hseg
        rw [hsum_rev]
        exact hsm s (List.mem_reverse.mp hs)
    | true =>
      simp only [hopen, ↓reduceIte] at hstate
      cases hres2 : res.2 with
      | nil => simp [hres2] at hstate
      | cons cur rest =>
        simp only [hres2] at hstate ⊢
        obtain ⟨hsum, hlt, hrest⟩ := hstate
        refine ⟨rest.reverse.map List.reverse, [cur.reverse], ?_, by simp, ?_, ?_, ?_⟩
        · simp [List.reverse_cons, List.map_append]
        · intro seg hseg
          obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hseg
          rw [hsum_rev]
          exact hrest s (List.mem_reverse.mp hs)
        · intro seg hseg
          simp only [List.mem_singleton] at hseg
          subst hseg
          rw [hsum_rev, ← hsum]
          exact hlt
        · intro hall seg hseg
          have hsm := hfold_sm tour [] ((0, false), []) hinit hinit_sm hall
          obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hseg
          rw [hsum_rev]
          exact hsm s (by rw [hres2]; exact List.mem_cons_of_mem _ (List.mem_reverse.mp hs))

private theorem length_encPair_eq {α β : Type*} (eA : α ↪ List Bool) (eB : β ↪ List Bool)
    (a : α) (b : β) :
    (encPair eA eB (a, b)).length = 2 * (eA a).length + 1 + (eB b).length := by
  simp [encPair, List.length_append, frame]
  omega

private theorem length_encNat_add_le_sum (a b : ℕ) :
    (encNat (a + b)).length ≤ (encNat a).length + (encNat b).length + 1 := by
  simp only [encNat_apply, Nat.size_eq_bits_len]
  have := Nat.size_add_le a b
  omega

theorem computableInPolyTime_greedySegsNat (qDen : ℕ) :
    ComputableInPolyTime (fun q : ℕ × List (ℕ × ℕ) => greedySegsNat qDen q.1 q.2)
      (encPair encNat (encList (encPair encNat encNat)))
      (encList (encList (encPair encNat encNat))) := by
  let encItem := encPair encNat encNat
  let encSegs := encList (encList encItem)
  let encSt := encPair (encPair encNat encBool) encSegs
  let encIn := encPair encNat (encList encItem)
  let encStep := encPair (encPair encNat encSt) encItem
  have hstep : ComputableInPolyTime
      (fun r : (ℕ × SegState) × (ℕ × ℕ) => greedySegStepNat qDen r.1.1 r.1.2 r.2)
      encStep encSt := by
    have hD : ComputableInPolyTime (fun r : (ℕ × SegState) × (ℕ × ℕ) => r.1.1) encStep encNat :=
      (ComputableInPolyTime.fst encNat encSt).comp
        (ComputableInPolyTime.fst (encPair encNat encSt) encItem)
    have hst : ComputableInPolyTime (fun r : (ℕ × SegState) × (ℕ × ℕ) => r.1.2) encStep encSt :=
      (ComputableInPolyTime.snd encNat encSt).comp
        (ComputableInPolyTime.fst (encPair encNat encSt) encItem)
    have hcurSum : ComputableInPolyTime (fun r : (ℕ × SegState) × (ℕ × ℕ) => r.1.2.1.1)
        encStep encNat :=
      (ComputableInPolyTime.fst encNat encBool).comp
        ((ComputableInPolyTime.fst (encPair encNat encBool) encSegs).comp hst)
    have hopen : ComputableInPolyTime (fun r : (ℕ × SegState) × (ℕ × ℕ) => r.1.2.1.2)
        encStep encBool :=
      (ComputableInPolyTime.snd encNat encBool).comp
        ((ComputableInPolyTime.fst (encPair encNat encBool) encSegs).comp hst)
    have hsegs : ComputableInPolyTime (fun r : (ℕ × SegState) × (ℕ × ℕ) => r.1.2.2)
        encStep encSegs :=
      (ComputableInPolyTime.snd (encPair encNat encBool) encSegs).comp hst
    have hitem : ComputableInPolyTime (fun r : (ℕ × SegState) × (ℕ × ℕ) => r.2) encStep encItem :=
      ComputableInPolyTime.snd (encPair encNat encSt) encItem
    have hitemDem : ComputableInPolyTime (fun r : (ℕ × SegState) × (ℕ × ℕ) => r.2.2)
        encStep encNat :=
      (ComputableInPolyTime.snd encNat encNat).comp hitem
    have hsing : ComputableInPolyTime (fun r : (ℕ × SegState) × (ℕ × ℕ) => [r.2])
        encStep (encList encItem) :=
      ComputableInPolyTime.cons' hitem
        (ComputableInPolyTime.const (encIn := encStep) (encOut := encList encItem) [])
    have hnewSeg : ComputableInPolyTime (fun r : (ℕ × SegState) × (ℕ × ℕ) => [r.2] :: r.1.2.2)
        encStep encSegs :=
      ComputableInPolyTime.cons' hsing hsegs
    have hhd : ComputableInPolyTime (fun r : (ℕ × SegState) × (ℕ × ℕ) => r.1.2.2.head?)
        encStep (encOption (encList encItem)) :=
      (ComputableInPolyTime.head? (encList encItem)).comp hsegs
    have htl : ComputableInPolyTime (fun r : (ℕ × SegState) × (ℕ × ℕ) => r.1.2.2.tail)
        encStep encSegs :=
      (ComputableInPolyTime.listTail (encList encItem)).comp hsegs
    have hconsBody : ComputableInPolyTime
        (fun p : ((ℕ × SegState) × (ℕ × ℕ)) × List (ℕ × ℕ) => (p.1.2 :: p.2) :: p.1.1.2.2.tail)
        (encPair encStep (encList encItem)) encSegs :=
      ComputableInPolyTime.cons'
        (ComputableInPolyTime.cons'
          (hitem.comp (ComputableInPolyTime.fst encStep (encList encItem)))
          (ComputableInPolyTime.snd encStep (encList encItem)))
        (htl.comp (ComputableInPolyTime.fst encStep (encList encItem)))
    have happOpen : ComputableInPolyTime
        (fun r : (ℕ × SegState) × (ℕ × ℕ) =>
          match r.1.2.2 with
          | [] => [[r.2]]
          | cur :: rest => (r.2 :: cur) :: rest)
        encStep encSegs :=
      computableInPolyTime_congr
        (ComputableInPolyTime.optionElimWithInput
          (body := fun (r : (ℕ × SegState) × (ℕ × ℕ)) (cur : List (ℕ × ℕ)) =>
            (r.2 :: cur) :: r.1.2.2.tail)
          hhd
          (ComputableInPolyTime.cons' hsing
            (ComputableInPolyTime.const (encIn := encStep) (encOut := encSegs) []))
          hconsBody)
        fun r => by
          rcases r with ⟨⟨_, ⟨_, segs⟩⟩, _⟩
          cases segs <;> rfl
    have hsegs' := hopen.ite happOpen hnewSeg
    have hdem' := hopen.ite (ComputableInPolyTime.binary_add' hcurSum hitemDem) hitemDem
    have hcond := ComputableInPolyTime.binary_le' hD
      (ComputableInPolyTime.binary_mul' hdem'
        (ComputableInPolyTime.const (encIn := encStep) (encOut := encNat) qDen))
    have hclosed : ComputableInPolyTime (fun _ : (ℕ × SegState) × (ℕ × ℕ) => (0, false))
        encStep (encPair encNat encBool) :=
      ComputableInPolyTime.const (encIn := encStep) (encOut := encPair encNat encBool) (0, false)
    have hopenSt := hdem'.prod
      (ComputableInPolyTime.const (encIn := encStep) (encOut := encBool) true)
    exact computableInPolyTime_congr ((hcond.ite hclosed hopenSt).prod hsegs') fun r => by
      unfold greedySegStepNat
      dsimp only [Function.comp_apply]
      split_ifs <;> rfl
  have hpoly : PolyBounded (fun q : ℕ × List (ℕ × ℕ) => (encIn q).length)
      (fun q : ℕ × List (ℕ × ℕ) => 16 * (encIn q).length + 32) :=
    ((PolyBounded.const 16).mul (ComputableInPolyTime.id' (encIn := encIn)).polyBounded_length).add
      (PolyBounded.const 32)
  have hfold := ComputableInPolyTime.foldlWith_of_bounded_growth
    (encIn := encIn) (encP := encNat) (encA := encItem) (encB := encSt) (encL := encList encItem)
    (par := fun q : ℕ × List (ℕ × ℕ) => q.1)
    (list := fun q : ℕ × List (ℕ × ℕ) => q.2)
    (init := fun _ : ℕ × List (ℕ × ℕ) => ((0, false), ([] : List (List (ℕ × ℕ)))))
    (step := fun D st item => greedySegStepNat qDen D st item)
    (ComputableInPolyTime.fst encNat (encList encItem))
    (ComputableInPolyTime.snd encNat (encList encItem))
    (ComputableInPolyTime.const (encIn := encIn) (encOut := encSt) ((0, false), []))
    hstep
    hpoly
    (fun q st item hitem => by
      have hit_le : (encItem item).length ≤ (encList encItem q.2).length :=
        length_le_encList_of_mem encItem hitem
      have hlist_le : (encList encItem q.2).length ≤ (encIn q).length := by
        dsimp only [encIn]; rw [length_encPair_eq]; omega
      have hit_in : (encItem item).length ≤ (encIn q).length := hit_le.trans hlist_le
      have hitem2_le : (encNat item.2).length ≤ (encItem item).length := by
        dsimp only [encItem]; rw [length_encPair_eq]; omega
      have hst_len : (encSt st).length =
          2 * (2 * (encNat st.1.1).length + 1 + (encBool st.1.2).length) + 1 +
            (encSegs st.2).length := by
        dsimp only [encSt]; rw [length_encPair_eq, length_encPair_eq]
      have hbool_len : ∀ b : Bool, (encBool b).length = 1 := fun b => by cases b <;> rfl
      have h0_len : (encNat 0).length ≤ 1 := by simp [encNat_apply]
      unfold greedySegStepNat
      set segs' := if st.1.2 then (match st.2 with | [] => [[item]] | c :: r => (item :: c) :: r)
        else [item] :: st.2
      set dem' := if st.1.2 then st.1.1 + item.2 else item.2
      have hsegs'_le :
          (encSegs segs').length ≤ (encSegs st.2).length + 4 * (encItem item).length + 5 := by
        dsimp only [segs', encSegs]
        split_ifs
        · cases st.2 with
          | nil =>
            simp only [length_encList, List.map_singleton, List.sum_singleton, List.map_nil,
              List.sum_nil]
            omega
          | cons c r =>
            simp only [length_encList, List.map_cons, List.sum_cons]
            omega
        · simp only [length_encList, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil]
          omega
      have hdem'_le :
          (encNat dem').length ≤ (encNat st.1.1).length + (encNat item.2).length + 1 := by
        dsimp only [dem']
        split_ifs
        · exact length_encNat_add_le_sum st.1.1 item.2
        · omega
      dsimp only
      split_ifs
      · dsimp only [encSt]
        rw [length_encPair_eq, length_encPair_eq, hbool_len, hst_len, hbool_len]
        omega
      · dsimp only [encSt]
        rw [length_encPair_eq, length_encPair_eq, hbool_len, hst_len, hbool_len]
        omega)
  have hsegsOut := (ComputableInPolyTime.snd (encPair encNat encBool) encSegs).comp hfold
  have hrev1 := (ComputableInPolyTime.listReverse (encList encItem)).comp hsegsOut
  have hrev2 := (ComputableInPolyTime.map (ComputableInPolyTime.listReverse encItem)).comp hrev1
  exact computableInPolyTime_congr hrev2 fun _ => rfl

/-! ### Algorithm 2 (`algManyTours`, `main.tex:451-479`) -/

/-- TSP input on a nonempty Voronoi cell `v0 :: rest` with depot at `v0`'s location and zero
demands on `rest`. -/
@[expose] def cellTspInput (x : RatCVRPInput) (v0 : ℕ × ℕ) (rest : List (ℕ × ℕ)) : RatCVRPInput :=
  ((x.2.getD v0.1 ((0, 0), 0)).1,
    rest.map fun u => ((x.2.getD u.1 ((0, 0), 0)).1, (0 : ℚ)))

theorem cellTspInput_eq (x : RatCVRPInput) (v0 : ℕ × ℕ) (rest : List (ℕ × ℕ)) :
    cellTspInput x v0 rest =
      ((x.2.getD v0.1 ((0, 0), 0)).1,
        rest.map fun u => ((x.2.getD u.1 ((0, 0), 0)).1, (0 : ℚ))) := rfl

/-- Compute a `(1 + δ)`-approximate TSP tour on a cell's small terminals `Qij : List (ℕ × ℕ)`
using `algTSP`. -/
@[expose] def cellTspTour (algTSP : RatCVRPInput → CVRPSolution) (x : RatCVRPInput)
    (Qij : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  match Qij with
  | [] => []
  | [v0] => [v0]
  | v0 :: r0 :: rs =>
    let rest := r0 :: rs
    let tspIn := cellTspInput x v0 rest
    let ord := (algTSP tspIn).headD (List.range rest.length)
    v0 :: ord.map fun k => rest.getD k v0

@[simp] theorem cellTspTour_nil (algTSP : RatCVRPInput → CVRPSolution) (x : RatCVRPInput) :
    cellTspTour algTSP x [] = [] := rfl

@[simp] theorem cellTspTour_singleton (algTSP : RatCVRPInput → CVRPSolution) (x : RatCVRPInput)
    (v0 : ℕ × ℕ) :
    cellTspTour algTSP x [v0] = [v0] := rfl

theorem cellTspTour_cons_cons (algTSP : RatCVRPInput → CVRPSolution) (x : RatCVRPInput)
    (v0 r0 : ℕ × ℕ) (rs : List (ℕ × ℕ)) :
    cellTspTour algTSP x (v0 :: r0 :: rs) =
      let rest := r0 :: rs
      let tspIn := cellTspInput x v0 rest
      let ord := (algTSP tspIn).headD (List.range rest.length)
      v0 :: ord.map fun k => rest.getD k v0 := rfl

/-- Clustered terminals `(ratPoint, demand)` paired with their original small-terminal index
segments for a single polar grid center `ij = (i, j)`. -/
@[expose] def cellClusters (rp : RatPolarParams) (qDen : ℕ)
    (algTSP : RatCVRPInput → CVRPSolution) (x : RatCVRPInput) (dminHat : ℚ) (D : ℕ)
    (smallTagged : List ((ℕ × ℕ) × (ℕ × ℕ))) (ij : ℕ × ℕ) :
    List ((RatPoint × ℚ) × List ℕ) :=
  let Qij := (smallTagged.filter fun t => decide (t.1 = ij)).map Prod.snd
  let tour := cellTspTour algTSP x Qij
  let segs := greedySegsNat qDen D tour
  let z := rp.ratCenter x.1 dminHat ij.1 ij.2
  segs.map fun seg =>
    let s := (seg.map Prod.snd).sum
    let dQ : ℚ := if D ≤ s * qDen then (s : ℚ) / (D : ℚ) else (1 : ℚ) / (qDen : ℚ)
    ((z, dQ), seg.map Prod.fst)

theorem cellClusters_eq (rp : RatPolarParams) (qDen : ℕ)
    (algTSP : RatCVRPInput → CVRPSolution) (x : RatCVRPInput) (dminHat : ℚ) (D : ℕ)
    (smallTagged : List ((ℕ × ℕ) × (ℕ × ℕ))) (ij : ℕ × ℕ) :
    cellClusters rp qDen algTSP x dminHat D smallTagged ij =
      let Qij := (smallTagged.filter fun t => decide (t.1 = ij)).map Prod.snd
      let tour := cellTspTour algTSP x Qij
      let segs := greedySegsNat qDen D tour
      let z := rp.ratCenter x.1 dminHat ij.1 ij.2
      segs.map fun seg =>
        let s := (seg.map Prod.snd).sum
        let dQ : ℚ := if D ≤ s * qDen then (s : ℚ) / (D : ℚ) else (1 : ℚ) / (qDen : ℚ)
        ((z, dQ), seg.map Prod.fst) := rfl

/-- Tagged small terminals `(closestCenterIdx, (origIdx, natDem))` for all terminals with
`demand < 1 / qDen`. -/
@[expose] def manyToursSmallTagged (rp : RatPolarParams) (qDen : ℕ)
    (x : RatCVRPInput) (dminHat : ℚ) (D : ℕ) : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  let smallEntries := x.2.zipIdx.filter fun e => decide (e.1.2 < (1 : ℚ) / (qDen : ℚ))
  smallEntries.map fun e => (rp.closestRatCenter x.1 dminHat e.1.1, (e.2, natDem D e.1.2))

theorem manyToursSmallTagged_eq (rp : RatPolarParams) (qDen : ℕ)
    (x : RatCVRPInput) (dminHat : ℚ) (D : ℕ) :
    manyToursSmallTagged rp qDen x dminHat D =
      let smallEntries := x.2.zipIdx.filter fun e => decide (e.1.2 < (1 : ℚ) / (qDen : ℚ))
      smallEntries.map fun e =>
        (rp.closestRatCenter x.1 dminHat e.1.1, (e.2, natDem D e.1.2)) := rfl

/-- All `(coarseTerminal, origIndices)` items of the big-only instance `I'`: original big
terminals (`demand ≥ 1 / qDen`) followed by clustered small-terminal segments across all polar
grid centers `rp.allIdxs`. -/
@[expose] def manyToursItems (rp : RatPolarParams) (qDen : ℕ)
    (algTSP : RatCVRPInput → CVRPSolution) (x : RatCVRPInput) (dminHat : ℚ) (D : ℕ) :
    List ((RatPoint × ℚ) × List ℕ) :=
  let bigEntries := x.2.zipIdx.filter fun e => decide ((1 : ℚ) / (qDen : ℚ) ≤ e.1.2)
  let bigItems := bigEntries.map fun e => (e.1, [e.2])
  let smallTagged := manyToursSmallTagged rp qDen x dminHat D
  let clusters := rp.allIdxs.flatMap (cellClusters rp qDen algTSP x dminHat D smallTagged)
  bigItems ++ clusters

theorem manyToursItems_eq (rp : RatPolarParams) (qDen : ℕ)
    (algTSP : RatCVRPInput → CVRPSolution) (x : RatCVRPInput) (dminHat : ℚ) (D : ℕ) :
    manyToursItems rp qDen algTSP x dminHat D =
      let bigEntries := x.2.zipIdx.filter fun e => decide ((1 : ℚ) / (qDen : ℚ) ≤ e.1.2)
      let bigItems := bigEntries.map fun e => (e.1, [e.2])
      let smallTagged := manyToursSmallTagged rp qDen x dminHat D
      let clusters := rp.allIdxs.flatMap (cellClusters rp qDen algTSP x dminHat D smallTagged)
      bigItems ++ clusters := rfl

/-- Coarse big-only rational CVRP instance `I'` constructed in Algorithm 2 (`main.tex:470`). -/
@[expose] def manyToursCoarseInput (rp : RatPolarParams) (qDen : ℕ)
    (algTSP : RatCVRPInput → CVRPSolution) (x : RatCVRPInput) (dminHat : ℚ) (D : ℕ) :
    RatCVRPInput :=
  (x.1, (manyToursItems rp qDen algTSP x dminHat D).map Prod.fst)

theorem manyToursCoarseInput_eq (rp : RatPolarParams) (qDen : ℕ)
    (algTSP : RatCVRPInput → CVRPSolution) (x : RatCVRPInput) (dminHat : ℚ) (D : ℕ) :
    manyToursCoarseInput rp qDen algTSP x dminHat D =
      (x.1, (manyToursItems rp qDen algTSP x dminHat D).map Prod.fst) := rfl

/-- Splices each coarse tour `t'` back into original terminal indices by replacing each clustered
terminal with its ordered segment (`main.tex:472-477`). -/
@[expose] def expandTour (items : List ((RatPoint × ℚ) × List ℕ)) (t' : List ℕ) : List ℕ :=
  t'.flatMap fun k => (items.getD k (((0, 0), 0), [])).2

theorem expandTour_eq (items : List ((RatPoint × ℚ) × List ℕ)) (t' : List ℕ) :
    expandTour items t' = t'.flatMap fun k => (items.getD k (((0, 0), 0), [])).2 := rfl

/-- **Algorithm 2 (`alg:manytours`, `main.tex:451-479`)**: clusters small terminals per Voronoi
cell via `algTSP` and greedy segmentation, solves the resulting big-only instance `I'` via
`algBig`, and splices every clustered segment back into its tour. -/
@[expose] def algManyTours (rp : RatPolarParams) (qDen : ℕ)
    (algTSP algBig : RatCVRPInput → CVRPSolution) (x : RatCVRPInput) : CVRPSolution :=
  if x.2.isEmpty then []
  else
    let dminSq := minRatSqDist x
    if dminSq = 0 then singletonSol x.2.length
    else
      let dminHat := ratSqrtApprox rp.sqrtPrec dminSq
      let D := demandCommonDen x
      let items := manyToursItems rp qDen algTSP x dminHat D
      let x' : RatCVRPInput := (x.1, items.map Prod.fst)
      let S' := algBig x'
      S'.map (expandTour items)

theorem algManyTours_eq (rp : RatPolarParams) (qDen : ℕ)
    (algTSP algBig : RatCVRPInput → CVRPSolution) (x : RatCVRPInput) :
    algManyTours rp qDen algTSP algBig x =
      if x.2.isEmpty then []
      else
        let dminSq := minRatSqDist x
        if dminSq = 0 then singletonSol x.2.length
        else
          let dminHat := ratSqrtApprox rp.sqrtPrec dminSq
          let D := demandCommonDen x
          let items := manyToursItems rp qDen algTSP x dminHat D
          let x' : RatCVRPInput := (x.1, items.map Prod.fst)
          let S' := algBig x'
          S'.map (expandTour items) := rfl

/-! ### Polynomial-Time Computability of `algManyTours` -/

private theorem computableInPolyTime_cellTspTour {algTSP : RatCVRPInput → CVRPSolution}
    (halgTSP : ComputableInPolyTime algTSP encCVRPInput encCVRPSolution) :
    ComputableInPolyTime
      (fun q : RatCVRPInput × List (ℕ × ℕ) => cellTspTour algTSP q.1 q.2)
      (encPair encCVRPInput (encList (encPair encNat encNat)))
      (encList (encPair encNat encNat)) := by
  let encItem := encPair encNat encNat
  let encQ := encPair encCVRPInput (encList encItem)
  have hX := ComputableInPolyTime.fst encCVRPInput (encList encItem)
  have hL := ComputableInPolyTime.snd encCVRPInput (encList encItem)
  have hhd1 := (ComputableInPolyTime.head? encItem).comp hL
  have htl1 := (ComputableInPolyTime.listTail encItem).comp hL
  let encQ1 := encPair encQ encItem
  have hrest : ComputableInPolyTime
      (fun r : (RatCVRPInput × List (ℕ × ℕ)) × (ℕ × ℕ) => r.1.2.tail)
      encQ1 (encList encItem) :=
    htl1.comp (ComputableInPolyTime.fst encQ encItem)
  have hrest_empty : ComputableInPolyTime
      (fun r : (RatCVRPInput × List (ℕ × ℕ)) × (ℕ × ℕ) => r.1.2.tail.isEmpty)
      encQ1 encBool :=
    (ComputableInPolyTime.listIsEmpty' encItem).comp hrest
  have hsing : ComputableInPolyTime
      (fun r : (RatCVRPInput × List (ℕ × ℕ)) × (ℕ × ℕ) => [r.2]) encQ1 (encList encItem) :=
    ComputableInPolyTime.cons' (ComputableInPolyTime.snd encQ encItem)
      (ComputableInPolyTime.const (encIn := encQ1) (encOut := encList encItem) [])
  have hX1 : ComputableInPolyTime
      (fun r : (RatCVRPInput × List (ℕ × ℕ)) × (ℕ × ℕ) => r.1.1) encQ1 encCVRPInput :=
    hX.comp (ComputableInPolyTime.fst encQ encItem)
  have hterms1 : ComputableInPolyTime
      (fun r : (RatCVRPInput × List (ℕ × ℕ)) × (ℕ × ℕ) => r.1.1.2) encQ1 (encList encTerminal) :=
    (ComputableInPolyTime.snd encRatPoint (encList encTerminal)).comp hX1
  have hv0Pt : ComputableInPolyTime
      (fun r : (RatCVRPInput × List (ℕ × ℕ)) × (ℕ × ℕ) => (r.1.1.2.getD r.2.1 ((0, 0), 0)).1)
      encQ1 encRatPoint :=
    (ComputableInPolyTime.fst encRatPoint encRat).comp
      (ComputableInPolyTime.listGetD_binary (encA := encTerminal) (encL := encList encTerminal)
        ((0, 0), (0 : ℚ)) hterms1
        ((ComputableInPolyTime.fst encNat encNat).comp (ComputableInPolyTime.snd encQ encItem)))
  have hmapBody : ComputableInPolyTime
      (fun p : ((RatCVRPInput × List (ℕ × ℕ)) × (ℕ × ℕ)) × (ℕ × ℕ) =>
        ((p.1.1.1.2.getD p.2.1 ((0, 0), 0)).1, (0 : ℚ)))
      (encPair encQ1 encItem) encTerminal := by
    let encP := encPair encQ1 encItem
    have htp := (ComputableInPolyTime.fst encRatPoint encRat).comp
      (ComputableInPolyTime.listGetD_binary (encA := encTerminal) (encL := encList encTerminal)
        ((0, 0), (0 : ℚ))
        (hterms1.comp (ComputableInPolyTime.fst encQ1 encItem))
        ((ComputableInPolyTime.fst encNat encNat).comp (ComputableInPolyTime.snd encQ1 encItem)))
    exact htp.prod (ComputableInPolyTime.const (encIn := encP) (encOut := encRat) (0 : ℚ))
  have htspTerms := ComputableInPolyTime.mapWithInput
    (f := fun (r : (RatCVRPInput × List (ℕ × ℕ)) × (ℕ × ℕ)) (u : ℕ × ℕ) =>
      ((r.1.1.2.getD u.1 ((0, 0), 0)).1, (0 : ℚ)))
    hrest hmapBody
  have htspIn : ComputableInPolyTime
      (fun r : (RatCVRPInput × List (ℕ × ℕ)) × (ℕ × ℕ) => cellTspInput r.1.1 r.2 r.1.2.tail)
      encQ1 encCVRPInput :=
    computableInPolyTime_congr (hv0Pt.prod htspTerms) fun _ => rfl
  have hsol := halgTSP.comp htspIn
  have hfallback : ComputableInPolyTime
      (fun r : (RatCVRPInput × List (ℕ × ℕ)) × (ℕ × ℕ) => List.range r.1.2.tail.length)
      encQ1 (encList encNat) :=
    computableInPolyTime_congr
      ((ComputableInPolyTime.map ComputableInPolyTime.unary_to_binary).comp
        (ComputableInPolyTime.range.comp ((ComputableInPolyTime.length encItem).comp hrest)))
      fun _ => by simp
  have hord : ComputableInPolyTime
      (fun r : (RatCVRPInput × List (ℕ × ℕ)) × (ℕ × ℕ) =>
        (algTSP (cellTspInput r.1.1 r.2 r.1.2.tail)).headD (List.range r.1.2.tail.length))
      encQ1 (encList encNat) :=
    computableInPolyTime_congr
      (ComputableInPolyTime.listHeadDWithInput hsol hfallback) fun _ => rfl
  have hgetBody : ComputableInPolyTime
      (fun p : ((RatCVRPInput × List (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ => p.1.1.2.tail.getD p.2 p.1.2)
      (encPair encQ1 encNat) encItem := by
    let encP := encPair encQ1 encNat
    have hgetOpt := ComputableInPolyTime.listGetD_binary
      (encA := encItem) (encL := encList encItem) (0, 0)
      (hrest.comp (ComputableInPolyTime.fst encQ1 encNat))
      (ComputableInPolyTime.snd encQ1 encNat)
    have hlt := ComputableInPolyTime.binary_lt'
      (ComputableInPolyTime.snd encQ1 encNat)
      (ComputableInPolyTime.unary_to_binary.comp
        ((ComputableInPolyTime.length encItem).comp
          (hrest.comp (ComputableInPolyTime.fst encQ1 encNat))))
    have hdef := (ComputableInPolyTime.snd encQ encItem).comp
      (ComputableInPolyTime.fst encQ1 encNat)
    exact computableInPolyTime_congr (hlt.ite hgetOpt hdef) fun p => by
      change (if decide (p.2 < p.1.1.2.tail.length) = true
        then p.1.1.2.tail.getD p.2 (0, 0) else p.1.2) = p.1.1.2.tail.getD p.2 p.1.2
      by_cases h : p.2 < p.1.1.2.tail.length
      · simp only [decide_eq_true h, ↓reduceIte, getD_of_lt _ _ h]
      · simp only [decide_eq_false h, Bool.false_eq_true, ↓reduceIte,
          getD_of_ge _ _ (Nat.le_of_not_lt h)]
  have hmapped := ComputableInPolyTime.mapWithInput
    (f := fun (r : (RatCVRPInput × List (ℕ × ℕ)) × (ℕ × ℕ)) (k : ℕ) => r.1.2.tail.getD k r.2)
    hord hgetBody
  have hcons := ComputableInPolyTime.cons' (ComputableInPolyTime.snd encQ encItem) hmapped
  have hbody := hrest_empty.ite hsing hcons
  exact computableInPolyTime_congr
    (ComputableInPolyTime.optionElimWithInput
      (body := fun (q : RatCVRPInput × List (ℕ × ℕ)) (v0 : ℕ × ℕ) =>
        if q.2.tail.isEmpty then [v0]
        else v0 :: ((algTSP (cellTspInput q.1 v0 q.2.tail)).headD
          (List.range q.2.tail.length)).map fun k => q.2.tail.getD k v0)
      hhd1
      (ComputableInPolyTime.const (encIn := encQ) (encOut := encList encItem) [])
      hbody)
    fun q => by
      rcases q with ⟨x, l⟩
      cases l with
      | nil => rfl
      | cons v0 rest =>
        cases rest with
        | nil => rfl
        | cons r0 rs => rfl

private theorem computableInPolyTime_cellClusters (rp : RatPolarParams) (qDen : ℕ)
    {algTSP : RatCVRPInput → CVRPSolution}
    (halgTSP : ComputableInPolyTime algTSP encCVRPInput encCVRPSolution) (ij : ℕ × ℕ) :
    ComputableInPolyTime
      (fun q : (RatCVRPInput × (ℚ × ℕ)) × List ((ℕ × ℕ) × (ℕ × ℕ)) =>
        cellClusters rp qDen algTSP q.1.1 q.1.2.1 q.1.2.2 q.2 ij)
      (encPair (encPair encCVRPInput (encPair encRat encNat))
        (encList (encPair (encPair encNat encNat) (encPair encNat encNat))))
      (encList (encPair encTerminal (encList encNat))) := by
  let encItem := encPair encNat encNat
  let encTagged := encPair encItem encItem
  let encP := encPair encCVRPInput (encPair encRat encNat)
  let encQ := encPair encP (encList encTagged)
  have hX : ComputableInPolyTime
      (fun q : (RatCVRPInput × (ℚ × ℕ)) × List ((ℕ × ℕ) × (ℕ × ℕ)) => q.1.1) encQ encCVRPInput :=
    (ComputableInPolyTime.fst encCVRPInput (encPair encRat encNat)).comp
      (ComputableInPolyTime.fst encP (encList encTagged))
  have hdmin : ComputableInPolyTime
      (fun q : (RatCVRPInput × (ℚ × ℕ)) × List ((ℕ × ℕ) × (ℕ × ℕ)) => q.1.2.1) encQ encRat :=
    (ComputableInPolyTime.fst encRat encNat).comp
      ((ComputableInPolyTime.snd encCVRPInput (encPair encRat encNat)).comp
        (ComputableInPolyTime.fst encP (encList encTagged)))
  have hD : ComputableInPolyTime
      (fun q : (RatCVRPInput × (ℚ × ℕ)) × List ((ℕ × ℕ) × (ℕ × ℕ)) => q.1.2.2) encQ encNat :=
    (ComputableInPolyTime.snd encRat encNat).comp
      ((ComputableInPolyTime.snd encCVRPInput (encPair encRat encNat)).comp
        (ComputableInPolyTime.fst encP (encList encTagged)))
  have hst : ComputableInPolyTime
      (fun q : (RatCVRPInput × (ℚ × ℕ)) × List ((ℕ × ℕ) × (ℕ × ℕ)) => q.2)
      encQ (encList encTagged) :=
    ComputableInPolyTime.snd encP (encList encTagged)
  have hpred : ComputableInPolyTime (fun t : (ℕ × ℕ) × (ℕ × ℕ) => decide (t.1 = ij))
      encTagged encBool :=
    ComputableInPolyTime.decide_eq' (ComputableInPolyTime.fst encItem encItem)
      (ComputableInPolyTime.const (encIn := encTagged) (encOut := encItem) ij)
  have hQij : ComputableInPolyTime
      (fun q : (RatCVRPInput × (ℚ × ℕ)) × List ((ℕ × ℕ) × (ℕ × ℕ)) =>
        (q.2.filter fun t => decide (t.1 = ij)).map Prod.snd) encQ (encList encItem) :=
    (ComputableInPolyTime.map (ComputableInPolyTime.snd encItem encItem)).comp
      ((ComputableInPolyTime.filter hpred).comp hst)
  have htour := (computableInPolyTime_cellTspTour halgTSP).comp (hX.prod hQij)
  have hsegs := (computableInPolyTime_greedySegsNat qDen).comp (hD.prod htour)
  -- Rational center `z = rp.ratCenter x.1 dminHat ij.1 ij.2` for fixed constant `ij`.
  have hz : ComputableInPolyTime
      (fun q : (RatCVRPInput × (ℚ × ℕ)) × List ((ℕ × ℕ) × (ℕ × ℕ)) =>
        rp.ratCenter q.1.1.1 q.1.2.1 ij.1 ij.2) encQ encRatPoint := by
    have hdep := (ComputableInPolyTime.fst encRatPoint (encList encTerminal)).comp hX
    have hrad : ComputableInPolyTime
        (fun q : (RatCVRPInput × (ℚ × ℕ)) × List ((ℕ × ℕ) × (ℕ × ℕ)) =>
          rp.ratRad q.1.2.1 ij.1) encQ encRat :=
      computableInPolyTime_congr
        (ComputableInPolyTime.rat_mul'
          (ComputableInPolyTime.const (encIn := encQ) (encOut := encRat)
            (1 + (ij.1 : ℚ) * rp.qStep))
          hdmin)
        fun _ => rfl
    let hu := pythagRay rp.m ij.2
    have hcx := ComputableInPolyTime.rat_add'
      ((ComputableInPolyTime.fst encRat encRat).comp hdep)
      (ComputableInPolyTime.rat_mul' hrad
        (ComputableInPolyTime.const (encIn := encQ) (encOut := encRat) hu.1))
    have hcy := ComputableInPolyTime.rat_add'
      ((ComputableInPolyTime.snd encRat encRat).comp hdep)
      (ComputableInPolyTime.rat_mul' hrad
        (ComputableInPolyTime.const (encIn := encQ) (encOut := encRat) hu.2))
    exact computableInPolyTime_congr (hcx.prod hcy) fun _ => rfl
  let encR := encPair encQ (encList encItem)
  have hsegBody : ComputableInPolyTime
      (fun r : ((RatCVRPInput × (ℚ × ℕ)) × List ((ℕ × ℕ) × (ℕ × ℕ))) × List (ℕ × ℕ) =>
        let s := (r.2.map Prod.snd).sum
        let dQ : ℚ := if r.1.1.2.2 ≤ s * qDen then (s : ℚ) / (r.1.1.2.2 : ℚ)
          else (1 : ℚ) / (qDen : ℚ)
        ((rp.ratCenter r.1.1.1.1 r.1.1.2.1 ij.1 ij.2, dQ), r.2.map Prod.fst))
      encR (encPair encTerminal (encList encNat)) := by
    have hqR := ComputableInPolyTime.fst encQ (encList encItem)
    have hsegR := ComputableInPolyTime.snd encQ (encList encItem)
    have hDR := hD.comp hqR
    have hzR := hz.comp hqR
    have hs : ComputableInPolyTime
        (fun r : ((RatCVRPInput × (ℚ × ℕ)) × List ((ℕ × ℕ) × (ℕ × ℕ))) × List (ℕ × ℕ) =>
          (r.2.map Prod.snd).sum) encR encNat :=
      ComputableInPolyTime.binary_sum.comp
        ((ComputableInPolyTime.map (ComputableInPolyTime.snd encNat encNat)).comp hsegR)
    have hcond := ComputableInPolyTime.binary_le' hDR
      (ComputableInPolyTime.binary_mul' hs
        (ComputableInPolyTime.const (encIn := encR) (encOut := encNat) qDen))
    have hd1 := ComputableInPolyTime.rat_div' (ComputableInPolyTime.rat_natCast.comp hs)
      (ComputableInPolyTime.rat_natCast.comp hDR)
    have hd2 := ComputableInPolyTime.const (encIn := encR) (encOut := encRat)
      ((1 : ℚ) / (qDen : ℚ))
    have hdQ := hcond.ite hd1 hd2
    have hidxs := (ComputableInPolyTime.map (ComputableInPolyTime.fst encNat encNat)).comp hsegR
    exact computableInPolyTime_congr ((hzR.prod hdQ).prod hidxs) fun r => by
      dsimp only [Function.comp_apply]
      by_cases h : r.1.1.2.2 ≤ (r.2.map Prod.snd).sum * qDen <;> simp [h]
  exact computableInPolyTime_congr
    (ComputableInPolyTime.mapWithInput
      (f := fun (q : (RatCVRPInput × (ℚ × ℕ)) × List ((ℕ × ℕ) × (ℕ × ℕ))) (seg : List (ℕ × ℕ)) =>
        let s := (seg.map Prod.snd).sum
        let dQ : ℚ := if q.1.2.2 ≤ s * qDen then (s : ℚ) / (q.1.2.2 : ℚ)
          else (1 : ℚ) / (qDen : ℚ)
        ((rp.ratCenter q.1.1.1 q.1.2.1 ij.1 ij.2, dQ), seg.map Prod.fst))
      hsegs hsegBody)
    fun _ => rfl

private theorem computableInPolyTime_manyToursItems (rp : RatPolarParams) (qDen : ℕ)
    {algTSP : RatCVRPInput → CVRPSolution}
    (halgTSP : ComputableInPolyTime algTSP encCVRPInput encCVRPSolution) :
    ComputableInPolyTime
      (fun q : RatCVRPInput × (ℚ × ℕ) => manyToursItems rp qDen algTSP q.1 q.2.1 q.2.2)
      (encPair encCVRPInput (encPair encRat encNat))
      (encList (encPair encTerminal (encList encNat))) := by
  let encP := encPair encCVRPInput (encPair encRat encNat)
  let encEntry := encPair encTerminal encUnary
  let encItem := encPair encNat encNat
  let encTagged := encPair encItem encItem
  let encOutItem := encPair encTerminal (encList encNat)
  have hX := ComputableInPolyTime.fst encCVRPInput (encPair encRat encNat)
  have hdmin := (ComputableInPolyTime.fst encRat encNat).comp
    (ComputableInPolyTime.snd encCVRPInput (encPair encRat encNat))
  have hD := (ComputableInPolyTime.snd encRat encNat).comp
    (ComputableInPolyTime.snd encCVRPInput (encPair encRat encNat))
  have hterms := (ComputableInPolyTime.snd encRatPoint (encList encTerminal)).comp hX
  have hzip := (ComputableInPolyTime.zipIdx encTerminal).comp hterms
  have hbigPred : ComputableInPolyTime
      (fun e : (RatPoint × ℚ) × ℕ => decide ((1 : ℚ) / (qDen : ℚ) ≤ e.1.2)) encEntry encBool :=
    computableInPolyTime_congr
      (ComputableInPolyTime.rat_le.comp
        ((ComputableInPolyTime.const (encIn := encEntry) (encOut := encRat)
            ((1 : ℚ) / (qDen : ℚ))).prod
          ((ComputableInPolyTime.snd encRatPoint encRat).comp
            (ComputableInPolyTime.fst encTerminal encUnary))))
      fun _ => rfl
  have hsmallPred : ComputableInPolyTime
      (fun e : (RatPoint × ℚ) × ℕ => decide (e.1.2 < (1 : ℚ) / (qDen : ℚ))) encEntry encBool :=
    computableInPolyTime_congr
      (ComputableInPolyTime.rat_lt.comp
        (((ComputableInPolyTime.snd encRatPoint encRat).comp
            (ComputableInPolyTime.fst encTerminal encUnary)).prod
          (ComputableInPolyTime.const (encIn := encEntry) (encOut := encRat)
            ((1 : ℚ) / (qDen : ℚ)))))
      fun _ => rfl
  have hbigItem : ComputableInPolyTime
      (fun e : (RatPoint × ℚ) × ℕ => (e.1, [e.2])) encEntry encOutItem :=
    (ComputableInPolyTime.fst encTerminal encUnary).prod
      (ComputableInPolyTime.cons'
        (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd encTerminal encUnary))
        (ComputableInPolyTime.const (encIn := encEntry) (encOut := encList encNat) []))
  have hbigItems := (ComputableInPolyTime.map hbigItem).comp
    ((ComputableInPolyTime.filter hbigPred).comp hzip)
  have hsmallEntries := (ComputableInPolyTime.filter hsmallPred).comp hzip
  have htagBody : ComputableInPolyTime
      (fun r : (RatCVRPInput × (ℚ × ℕ)) × ((RatPoint × ℚ) × ℕ) =>
        (rp.closestRatCenter r.1.1.1 r.1.2.1 r.2.1.1, (r.2.2, natDem r.1.2.2 r.2.1.2)))
      (encPair encP encEntry) encTagged := by
    let encR := encPair encP encEntry
    have hP := ComputableInPolyTime.fst encP encEntry
    have hE := ComputableInPolyTime.snd encP encEntry
    have hdep := (ComputableInPolyTime.fst encRatPoint (encList encTerminal)).comp (hX.comp hP)
    have hpt := (ComputableInPolyTime.fst encRatPoint encRat).comp
      ((ComputableInPolyTime.fst encTerminal encUnary).comp hE)
    have hdem := (ComputableInPolyTime.snd encRatPoint encRat).comp
      ((ComputableInPolyTime.fst encTerminal encUnary).comp hE)
    have hidx := ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.snd encTerminal encUnary).comp hE)
    have hclosest := rp.computableInPolyTime_closestRatCenter.comp
      (((hdep.prod (hdmin.comp hP)).prod hpt))
    have hnd := computableInPolyTime_natDem.comp ((hD.comp hP).prod hdem)
    exact computableInPolyTime_congr (hclosest.prod (hidx.prod hnd)) fun _ => rfl
  have hsmallTagged : ComputableInPolyTime
      (fun q : RatCVRPInput × (ℚ × ℕ) => manyToursSmallTagged rp qDen q.1 q.2.1 q.2.2)
      encP (encList encTagged) :=
    computableInPolyTime_congr
      (ComputableInPolyTime.mapWithInput
        (f := fun (q : RatCVRPInput × (ℚ × ℕ)) (e : (RatPoint × ℚ) × ℕ) =>
          (rp.closestRatCenter q.1.1 q.2.1 e.1.1, (e.2, natDem q.2.2 e.1.2)))
        hsmallEntries htagBody)
      fun _ => rfl
  have hclusters : ComputableInPolyTime
      (fun q : RatCVRPInput × (ℚ × ℕ) =>
        rp.allIdxs.flatMap (cellClusters rp qDen algTSP q.1 q.2.1 q.2.2
          (manyToursSmallTagged rp qDen q.1 q.2.1 q.2.2)))
      encP (encList encOutItem) :=
    (ComputableInPolyTime.flatMapConst rp.allIdxs fun ij _ =>
      computableInPolyTime_cellClusters rp qDen halgTSP ij).comp
      ((ComputableInPolyTime.id' (encIn := encP)).prod hsmallTagged)
  exact computableInPolyTime_congr
    (ComputableInPolyTime.listAppend' hbigItems hclusters) fun _ => rfl

private theorem computableInPolyTime_expandTour :
    ComputableInPolyTime
      (fun q : List ((RatPoint × ℚ) × List ℕ) × List ℕ => expandTour q.1 q.2)
      (encPair (encList (encPair encTerminal (encList encNat))) (encList encNat))
      (encList encNat) := by
  let encOutItem := encPair encTerminal (encList encNat)
  let encQ := encPair (encList encOutItem) (encList encNat)
  have hbody : ComputableInPolyTime
      (fun r : (List ((RatPoint × ℚ) × List ℕ) × List ℕ) × ℕ =>
        (r.1.1.getD r.2 (((0, 0), 0), [])).2)
      (encPair encQ encNat) (encList encNat) :=
    (ComputableInPolyTime.snd encTerminal (encList encNat)).comp
      (ComputableInPolyTime.listGetD_binary
        (encA := encOutItem) (encL := encList encOutItem) (((0, 0), (0 : ℚ)), [])
        ((ComputableInPolyTime.fst (encList encOutItem) (encList encNat)).comp
          (ComputableInPolyTime.fst encQ encNat))
        (ComputableInPolyTime.snd encQ encNat))
  exact computableInPolyTime_congr
    (ComputableInPolyTime.flatMapWithInput
      (f := fun (q : List ((RatPoint × ℚ) × List ℕ) × List ℕ) (k : ℕ) =>
        (q.1.getD k (((0, 0), 0), [])).2)
      (ComputableInPolyTime.snd (encList encOutItem) (encList encNat))
      hbody)
    fun _ => rfl

/-- Polynomial-time computability of Algorithm 2 (`algManyTours`) given polynomial-time
subroutines `algTSP` and `algBig`. -/
theorem computableInPolyTime_algManyTours (rp : RatPolarParams) (qDen : ℕ)
    {algTSP algBig : RatCVRPInput → CVRPSolution}
    (halgTSP : ComputableInPolyTime algTSP encCVRPInput encCVRPSolution)
    (halgBig : ComputableInPolyTime algBig encCVRPInput encCVRPSolution) :
    ComputableInPolyTime (algManyTours rp qDen algTSP algBig) encCVRPInput encCVRPSolution := by
  let encOutItem := encPair encTerminal (encList encNat)
  have hdep := ComputableInPolyTime.fst encRatPoint (encList encTerminal)
  have hterms := ComputableInPolyTime.snd encRatPoint (encList encTerminal)
  have hempty : ComputableInPolyTime (fun x : RatCVRPInput => x.2.isEmpty) encCVRPInput encBool :=
    (ComputableInPolyTime.listIsEmpty' encTerminal).comp hterms
  have hnU : ComputableInPolyTime (fun x : RatCVRPInput => x.2.length) encCVRPInput encUnary :=
    (ComputableInPolyTime.length encTerminal).comp hterms
  have hsingSol : ComputableInPolyTime (fun x : RatCVRPInput => singletonSol x.2.length)
      encCVRPInput encCVRPSolution := by
    have hr := (ComputableInPolyTime.map ComputableInPolyTime.unary_to_binary).comp
      (ComputableInPolyTime.range.comp hnU)
    have hwrap : ComputableInPolyTime (fun i : ℕ => [i]) encNat (encList encNat) :=
      ComputableInPolyTime.cons' (ComputableInPolyTime.id' (encIn := encNat))
        (ComputableInPolyTime.const (encIn := encNat) (encOut := encList encNat) [])
    exact computableInPolyTime_congr ((ComputableInPolyTime.map hwrap).comp hr) fun x => by
      simp [singletonSol_eq]
  have hdminSq := computableInPolyTime_minRatSqDist
  have hzeroD : ComputableInPolyTime (fun x : RatCVRPInput => decide (minRatSqDist x = 0))
      encCVRPInput encBool :=
    ComputableInPolyTime.decide_eq' hdminSq
      (ComputableInPolyTime.const (encIn := encCVRPInput) (encOut := encRat) (0 : ℚ))
  have hdminHat : ComputableInPolyTime
      (fun x : RatCVRPInput => ratSqrtApprox rp.sqrtPrec (minRatSqDist x))
      encCVRPInput encRat :=
    computableInPolyTime_congr
      (computableInPolyTime_ratSqrtApprox.comp
        ((ComputableInPolyTime.const (encIn := encCVRPInput) (encOut := encNat) rp.sqrtPrec).prod
          hdminSq))
      fun _ => rfl
  have hD := computableInPolyTime_demandCommonDen
  have hitems : ComputableInPolyTime
      (fun x : RatCVRPInput =>
        manyToursItems rp qDen algTSP x (ratSqrtApprox rp.sqrtPrec (minRatSqDist x))
          (demandCommonDen x))
      encCVRPInput (encList encOutItem) :=
    computableInPolyTime_congr
      ((computableInPolyTime_manyToursItems rp qDen halgTSP).comp
        ((ComputableInPolyTime.id' (encIn := encCVRPInput)).prod (hdminHat.prod hD)))
      fun _ => rfl
  have hx' : ComputableInPolyTime
      (fun x : RatCVRPInput =>
        (x.1, (manyToursItems rp qDen algTSP x (ratSqrtApprox rp.sqrtPrec (minRatSqDist x))
          (demandCommonDen x)).map Prod.fst))
      encCVRPInput encCVRPInput :=
    hdep.prod
      ((ComputableInPolyTime.map (ComputableInPolyTime.fst encTerminal (encList encNat))).comp
        hitems)
  have hS' := halgBig.comp hx'
  have hexp : ComputableInPolyTime
      (fun x : RatCVRPInput =>
        (algBig (x.1, (manyToursItems rp qDen algTSP x (ratSqrtApprox rp.sqrtPrec (minRatSqDist x))
          (demandCommonDen x)).map Prod.fst)).map
          (expandTour (manyToursItems rp qDen algTSP x (ratSqrtApprox rp.sqrtPrec (minRatSqDist x))
            (demandCommonDen x))))
      encCVRPInput encCVRPSolution :=
    computableInPolyTime_congr
      (ComputableInPolyTime.mapWithInput
        (f := fun (x : RatCVRPInput) (t' : List ℕ) =>
          expandTour (manyToursItems rp qDen algTSP x (ratSqrtApprox rp.sqrtPrec (minRatSqDist x))
            (demandCommonDen x)) t')
        hS'
        (computableInPolyTime_expandTour.comp
          ((hitems.comp (ComputableInPolyTime.fst encCVRPInput (encList encNat))).prod
            (ComputableInPolyTime.snd encCVRPInput (encList encNat)))))
      fun _ => rfl
  exact computableInPolyTime_congr
    (hempty.ite (ComputableInPolyTime.const (encIn := encCVRPInput) (encOut := encCVRPSolution) [])
      (hzeroD.ite hsingSol hexp))
    fun x => by
      unfold algManyTours
      by_cases h1 : x.2.isEmpty = true
      · simp [h1]
      · by_cases h2 : minRatSqDist x = 0 <;> simp [h1, h2]

end Papers.arxiv_2209_05520
