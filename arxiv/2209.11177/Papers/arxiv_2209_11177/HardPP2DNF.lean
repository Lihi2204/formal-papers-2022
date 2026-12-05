module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Amarilli, "Uniform Reliability for
   Unbounded Homomorphism-Closed Graph Queries", arXiv:2209.11177,
   https://arxiv.org/abs/2209.11177. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2209_11177.TwoCNFGraph
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
import CslibFrontier.Foundations.Data.Nat.BinarySize
import CslibFrontier.Logics.Propositional.CNF.PolyTime
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# `#P`-Hardness of Positive Partitioned 2-DNF Reliability (`λ,μ,ν-#PP2DNF`)

Formalizes Definition 2.1 (`pp2dnfProb`, `prelim.tex:123–128`) and Proposition 2.2
(`pp2dnfProb_sharpPHard`, `prelim.tex:146–148`, extending Provan–Ball 1983,
Amarilli–Capelli–Monet–Senellart 2020, and Amarilli–Ceylan 2021) of Antoine Amarilli,
*"Uniform Reliability for Unbounded Homomorphism-Closed Graph Queries"* (`arXiv:2209.11177`),
establishing `RatCountingTuringHard encBipartiteGraph (pp2dnfProb λ μ ν)` for all rational
parameters `0 < λ < 1`, `0 < ν < 1`, and `0 < μ ≤ 1` under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2209_11177

open Cslib.Complexity Cslib.Logic.PL PaperLib PaperLib.Computability Polynomial Turing.MultiTapeTM

/-! ### Definition 2.1: `λ,μ,ν-#PP2DNF` (`prelim.tex:123–128`) -/

/-- A finite bipartite graph `G = (U, V, E)` with `U, V ⊆ ℕ` and `E ⊆ U × V`
(`prelim.tex:125–128`). -/
@[ext]
structure BipartiteGraph where
  /-- Left vertex set `U`. -/
  U : Finset ℕ
  /-- Right vertex set `V`. -/
  V : Finset ℕ
  /-- Bipartite edge set `E ⊆ U × V`. -/
  E : Finset (ℕ × ℕ)
  /-- Every edge `(u, v) ∈ E` satisfies `u ∈ U` and `v ∈ V`. -/
  valid : ∀ ⦃e⦄, e ∈ E → e.1 ∈ U ∧ e.2 ∈ V
  deriving DecidableEq

/-- Canonical binary encoding of `BipartiteGraph` as sorted lists `(U, (V, E))`. -/
@[expose] def encBipartiteGraph : BipartiteGraph ↪ List Bool where
  toFun G := encPair (encList encNat)
    (encPair (encList encNat) (encList (encPair encNat encNat)))
    (G.U.sort (· ≤ ·), (G.V.sort (· ≤ ·), G.E.sort prodNatLe))
  inj' G₁ G₂ h := by
    have hp := (encPair (encList encNat)
      (encPair (encList encNat) (encList (encPair encNat encNat)))).injective h
    have hU : G₁.U = G₂.U := by
      ext x
      have h1 : G₁.U.sort (· ≤ ·) = G₂.U.sort (· ≤ ·) := congrArg Prod.fst hp
      rw [← Finset.mem_sort (· ≤ ·), ← Finset.mem_sort (· ≤ ·), h1]
    have hV : G₁.V = G₂.V := by
      ext x
      have h2 : G₁.V.sort (· ≤ ·) = G₂.V.sort (· ≤ ·) := congrArg (fun q ↦ q.2.1) hp
      rw [← Finset.mem_sort (· ≤ ·), ← Finset.mem_sort (· ≤ ·), h2]
    have hE : G₁.E = G₂.E := by
      ext e
      have h3 : G₁.E.sort prodNatLe = G₂.E.sort prodNatLe := congrArg (fun q ↦ q.2.2) hp
      rw [← Finset.mem_sort prodNatLe, ← Finset.mem_sort prodNatLe, h3]
    exact BipartiteGraph.ext hU hV hE

/-- Construct a `BipartiteGraph` from raw vertex and edge lists. -/
def mkBipartiteGraph (us vs : List ℕ) (es : List (ℕ × ℕ)) : BipartiteGraph where
  U := us.toFinset
  V := vs.toFinset
  E := (es.filter fun e ↦ decide (e.1 ∈ us ∧ e.2 ∈ vs)).toFinset
  valid e he := by
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at he
    exact ⟨List.mem_toFinset.mpr he.2.1, List.mem_toFinset.mpr he.2.2⟩

/-- `mkBipartiteGraph` is computable in polynomial time. -/
theorem computableInPolyTime_mkBipartiteGraph :
    ComputableInPolyTime
      (fun p : List ℕ × (List ℕ × List (ℕ × ℕ)) ↦ mkBipartiteGraph p.1 p.2.1 p.2.2)
      (encPair (encList encNat) (encPair (encList encNat) (encList (encPair encNat encNat))))
      encBipartiteGraph := by
  have hus := ComputableInPolyTime.fst (encList encNat)
    (encPair (encList encNat) (encList (encPair encNat encNat)))
  have hrest := ComputableInPolyTime.snd (encList encNat)
    (encPair (encList encNat) (encList (encPair encNat encNat)))
  have hvs := (ComputableInPolyTime.fst (encList encNat)
    (encList (encPair encNat encNat))).comp hrest
  have hes := (ComputableInPolyTime.snd (encList encNat)
    (encList (encPair encNat encNat))).comp hrest
  let encIn := encPair (encList encNat) (encPair (encList encNat) (encList (encPair encNat encNat)))
  have hfilt := ComputableInPolyTime.filterWithInput
      (test := fun p e ↦ decide (e.1 ∈ p.1 ∧ e.2 ∈ p.2.1)) hes <| by
    have hp := ComputableInPolyTime.fst encIn (encPair encNat encNat)
    have he := ComputableInPolyTime.snd encIn (encPair encNat encNat)
    have hm1 := computableInPolyTime_memNatList.comp
      (((ComputableInPolyTime.fst encNat encNat).comp he).prod (hus.comp hp))
    have hm2 := computableInPolyTime_memNatList.comp
      (((ComputableInPolyTime.snd encNat encNat).comp he).prod (hvs.comp hp))
    exact (ComputableInPolyTime.bool_and' hm1 hm2).of_enc_eq fun _ ↦ by simp [Bool.decide_and]
  exact ((computableInPolyTime_sortNatList.comp hus).prod
    ((computableInPolyTime_sortNatList.comp hvs).prod
      (computableInPolyTime_sortNatPairList.comp hfilt))).of_enc_eq fun _ ↦ rfl

/-- Polynomial-time decoder for `encBipartiteGraph`. -/
def decoderBipartiteGraph : Decoder encBipartiteGraph := by
  let rawDec : Decoder (encPair (encList encNat)
      (encPair (encList encNat) (encList (encPair encNat encNat)))) :=
    Decoder.pair (Decoder.list Decoder.nat)
      (Decoder.pair (Decoder.list Decoder.nat)
        (Decoder.list (Decoder.pair Decoder.nat Decoder.nat)))
  refine ⟨fun w ↦ let p := rawDec.decode w; mkBipartiteGraph p.1 p.2.1 p.2.2,
    fun G ↦ ?_,
    ((computableInPolyTime_mkBipartiteGraph.comp rawDec.computableInPolyTime).of_enc_eq
      fun _ ↦ rfl).exists_degree⟩
  change mkBipartiteGraph _ _ _ = G
  have hdec : rawDec.decode (encBipartiteGraph G) =
      (G.U.sort (· ≤ ·), (G.V.sort (· ≤ ·), G.E.sort prodNatLe)) := rawDec.decode_enc _
  rw [hdec]
  ext x
  · simp [mkBipartiteGraph]
  · simp [mkBipartiteGraph]
  · simp only [mkBipartiteGraph, List.mem_toFinset, List.mem_filter, Finset.mem_sort,
      decide_eq_true_eq, and_iff_left_iff_imp]
    exact fun hx ↦ G.valid hx

/-- Product Bernoulli probability of a triple `(U', V', E') ⊆ (G.U, G.V, G.E)` with retention
probabilities `(lam, mu, nu)` for `(U, E, V)` respectively (`prelim.tex:125–128`). -/
@[expose] def pp2dnfWeight (lam mu nu : ℚ) (G : BipartiteGraph)
    (U' V' : Finset ℕ) (E' : Finset (ℕ × ℕ)) : ℚ :=
  lam ^ U'.card * (1 - lam) ^ (G.U.card - U'.card) *
  (mu ^ E'.card * (1 - mu) ^ (G.E.card - E'.card)) *
  (nu ^ V'.card * (1 - nu) ^ (G.V.card - V'.card))

/-- **Definition 2.1** (`λ,μ,ν-#PP2DNF`, `prelim.tex:123–128`): exact probability that independent
random subsets `U' ⊆ U` (prob. `lam`), `E' ⊆ E` (prob. `mu`), and `V' ⊆ V` (prob. `nu`) satisfy
`(U' × V') ∩ E' ≠ ∅`. -/
@[expose] def pp2dnfProb (lam mu nu : ℚ) (G : BipartiteGraph) : ℚ :=
  ∑ U' ∈ G.U.powerset, ∑ V' ∈ G.V.powerset, ∑ E' ∈ G.E.powerset,
    if ((U' ×ˢ V') ∩ E').Nonempty then pp2dnfWeight lam mu nu G U' V' E' else 0

/-- When `G.E = ∅`, `pp2dnfProb lam mu nu G = 0`. -/
@[simp]
theorem pp2dnfProb_of_edges_empty (lam mu nu : ℚ) {G : BipartiteGraph} (hE : G.E = ∅) :
    pp2dnfProb lam mu nu G = 0 := by
  simp [pp2dnfProb, hE]

/-- Specialization of `pp2dnfProb` when edge retention probability is `mu = 1`. -/
theorem pp2dnfProb_edgeOne (lam nu : ℚ) (G : BipartiteGraph) :
    pp2dnfProb lam 1 nu G =
      ∑ U' ∈ G.U.powerset, ∑ V' ∈ G.V.powerset,
        if ((U' ×ˢ V') ∩ G.E).Nonempty then
          lam ^ U'.card * (1 - lam) ^ (G.U.card - U'.card) *
          (nu ^ V'.card * (1 - nu) ^ (G.V.card - V'.card))
        else 0 := by
  unfold pp2dnfProb
  refine Finset.sum_congr rfl fun U' _ ↦ Finset.sum_congr rfl fun V' _ ↦ ?_
  rw [Finset.sum_eq_single G.E (fun E' hE' hne ↦ by
    have hlt := Finset.card_lt_card
      (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.mem_powerset.mp hE', hne⟩)
    simp [pp2dnfWeight, zero_pow (show G.E.card - E'.card ≠ 0 by omega)]) (by simp)]
  simp [pp2dnfWeight]

/-- Dyadic ratio expansion of `pp2dnfProb ((1/2)^ΨL) ((1/2)^Θ) ((1/2)^ΨR) G`. -/
theorem pp2dnfProb_dyadic (ΨL Θ ΨR : ℕ) (G : BipartiteGraph) :
    pp2dnfProb ((1 / 2 : ℚ) ^ ΨL) ((1 / 2 : ℚ) ^ Θ) ((1 / 2 : ℚ) ^ ΨR) G =
      (∑ U' ∈ G.U.powerset, ∑ V' ∈ G.V.powerset, ∑ E' ∈ G.E.powerset,
        if ((U' ×ˢ V') ∩ E').Nonempty then
          ((2 : ℚ) ^ ΨL - 1) ^ (G.U.card - U'.card) *
          ((2 : ℚ) ^ ΨR - 1) ^ (G.V.card - V'.card) *
          ((2 : ℚ) ^ Θ - 1) ^ (G.E.card - E'.card)
        else 0) /
      (2 : ℚ) ^ (ΨL * G.U.card + ΨR * G.V.card + Θ * G.E.card) := by
  unfold pp2dnfProb
  simp_rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun U' hU' ↦ Finset.sum_congr rfl fun V' hV' ↦
    Finset.sum_congr rfl fun E' hE' ↦ ?_
  split_ifs
  · have hfac (c m s : ℕ) (hs : s ≤ m) :
        ((2 : ℚ) ^ c - 1) ^ (m - s) / (2 : ℚ) ^ (c * m) =
        ((1 / 2 : ℚ) ^ c) ^ s * (1 - (1 / 2 : ℚ) ^ c) ^ (m - s) := by
      have h2c : (2 : ℚ) ^ c ≠ 0 := pow_ne_zero c (by norm_num)
      have h1 : 1 - (1 / 2 : ℚ) ^ c = ((2 : ℚ) ^ c - 1) / (2 : ℚ) ^ c := by
        rw [div_pow, one_pow, one_sub_div h2c]
      rw [h1, div_pow, div_pow, one_pow, div_pow, one_pow, ← pow_mul, ← pow_mul,
        div_mul_div_comm, one_mul, ← pow_add,
        show c * s + c * (m - s) = c * m by rw [← Nat.mul_add, Nat.add_sub_cancel' hs]]
    rw [pow_add, pow_add,
      show (((2 : ℚ) ^ ΨL - 1) ^ (G.U.card - U'.card) *
        ((2 : ℚ) ^ ΨR - 1) ^ (G.V.card - V'.card) *
        ((2 : ℚ) ^ Θ - 1) ^ (G.E.card - E'.card)) /
        ((2 : ℚ) ^ (ΨL * G.U.card) * (2 : ℚ) ^ (ΨR * G.V.card) * (2 : ℚ) ^ (Θ * G.E.card)) =
        (((2 : ℚ) ^ ΨL - 1) ^ (G.U.card - U'.card) / (2 : ℚ) ^ (ΨL * G.U.card)) *
        (((2 : ℚ) ^ Θ - 1) ^ (G.E.card - E'.card) / (2 : ℚ) ^ (Θ * G.E.card)) *
        (((2 : ℚ) ^ ΨR - 1) ^ (G.V.card - V'.card) / (2 : ℚ) ^ (ΨR * G.V.card)) by
        rw [mul_div_mul_comm, mul_div_mul_comm]; ring,
      hfac ΨL G.U.card U'.card (Finset.card_le_card (Finset.mem_powerset.mp hU')),
      hfac Θ G.E.card E'.card (Finset.card_le_card (Finset.mem_powerset.mp hE')),
      hfac ΨR G.V.card V'.card (Finset.card_le_card (Finset.mem_powerset.mp hV'))]
    rfl
  · simp

/-- Equivalence with positive partitioned 2-DNF satisfaction `⋁_{(u, v) ∈ E} (u ∧ e ∧ v)`
(`prelim.tex:129–133`). -/
theorem pp2dnf_event_iff (G : BipartiteGraph) {U' V' : Finset ℕ} {E' : Finset (ℕ × ℕ)}
    (hE' : E' ⊆ G.E) :
    ((U' ×ˢ V') ∩ E').Nonempty ↔ ∃ e ∈ G.E, e.1 ∈ U' ∧ e ∈ E' ∧ e.2 ∈ V' := by
  constructor
  · rintro ⟨e, he⟩
    obtain ⟨huv, heE'⟩ := Finset.mem_inter.mp he
    obtain ⟨hu, hv⟩ := Finset.mem_product.mp huv
    exact ⟨e, hE' heE', hu, heE', hv⟩
  · rintro ⟨e, _, hu, heE', hv⟩
    exact ⟨e, Finset.mem_inter.mpr ⟨Finset.mem_product.mpr ⟨hu, hv⟩, heE'⟩⟩

/-- Bounds `0 ≤ pp2dnfProb lam mu nu G ≤ 1` for probabilities in `[0, 1]`. -/
theorem pp2dnfProb_bounds {lam mu nu : ℚ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (hmu0 : 0 ≤ mu) (hmu1 : mu ≤ 1)
    (hnu0 : 0 ≤ nu) (hnu1 : nu ≤ 1) (G : BipartiteGraph) :
    0 ≤ pp2dnfProb lam mu nu G ∧ pp2dnfProb lam mu nu G ≤ 1 := by
  have hw0 : ∀ U' V' E', 0 ≤ pp2dnfWeight lam mu nu G U' V' E' := fun _ _ _ ↦ by
    unfold pp2dnfWeight
    positivity
  have htot : ∑ U' ∈ G.U.powerset, ∑ V' ∈ G.V.powerset, ∑ E' ∈ G.E.powerset,
      pp2dnfWeight lam mu nu G U' V' E' = 1 := by
    have h1 : ∀ U', ∑ V' ∈ G.V.powerset, ∑ E' ∈ G.E.powerset, pp2dnfWeight lam mu nu G U' V' E' =
        lam ^ U'.card * (1 - lam) ^ (G.U.card - U'.card) := fun U' ↦ by
      have h2 : ∀ V', ∑ E' ∈ G.E.powerset, pp2dnfWeight lam mu nu G U' V' E' =
          lam ^ U'.card * (1 - lam) ^ (G.U.card - U'.card) *
            (nu ^ V'.card * (1 - nu) ^ (G.V.card - V'.card)) := fun V' ↦ by
        calc _ = lam ^ U'.card * (1 - lam) ^ (G.U.card - U'.card) *
              (nu ^ V'.card * (1 - nu) ^ (G.V.card - V'.card)) *
              ∑ E' ∈ G.E.powerset, mu ^ E'.card * (1 - mu) ^ (G.E.card - E'.card) := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun _ _ ↦ by simp only [pp2dnfWeight]; ring
          _ = _ := by rw [sum_powerset_bernoulli, mul_one]
      simp_rw [h2, ← Finset.mul_sum, sum_powerset_bernoulli, mul_one]
    simp_rw [h1, sum_powerset_bernoulli]
  refine ⟨Finset.sum_nonneg fun U' _ ↦ Finset.sum_nonneg fun V' _ ↦
    Finset.sum_nonneg fun E' _ ↦ by split_ifs <;> [exact hw0 _ _ _; exact le_rfl], ?_⟩
  rw [← htot]
  refine Finset.sum_le_sum fun U' _ ↦ Finset.sum_le_sum fun V' _ ↦
    Finset.sum_le_sum fun E' _ ↦ by split_ifs <;> [exact le_rfl; exact hw0 _ _ _]

/-- Polynomial bit-size bound on `pp2dnfProb lam mu nu G`. -/
theorem ratBitSize_pp2dnfProb_le {lam mu nu : ℚ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (hmu0 : 0 ≤ mu) (hmu1 : mu ≤ 1)
    (hnu0 : 0 ≤ nu) (hnu1 : nu ≤ 1) (G : BipartiteGraph) :
    ratBitSize (pp2dnfProb lam mu nu G) ≤
      lam.den.size * G.U.card + mu.den.size * G.E.card + nu.den.size * G.V.card + 3 := by
  let D : ℕ := lam.den ^ G.U.card * mu.den ^ G.E.card * nu.den ^ G.V.card
  have hD : 0 < D := by positivity
  obtain ⟨h0, h1⟩ := pp2dnfProb_bounds hlam0 hlam1 hmu0 hmu1 hnu0 hnu1 G
  have hbern_int (r : ℚ) (m s : ℕ) (hs : s ≤ m) :
      ∃ z : ℤ, r ^ s * (1 - r) ^ (m - s) = (z : ℚ) / ((r.den ^ m : ℕ) : ℚ) := by
    refine ⟨r.num ^ s * ((r.den : ℤ) - r.num) ^ (m - s), ?_⟩
    have hr : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_pos.ne'
    have h1r : 1 - r = (((r.den : ℤ) - r.num : ℤ) : ℚ) / (r.den : ℚ) := by
      conv_lhs => arg 2; rw [← Rat.num_div_den r]
      rw [one_sub_div hr, Int.cast_sub, Int.cast_natCast]
    rw [h1r]
    conv_lhs => arg 1; arg 1; rw [← Rat.num_div_den r]
    rw [div_pow, div_pow, div_mul_div_comm, ← pow_add, Nat.add_sub_cancel' hs]
    push_cast
    rfl
  have hex : ∃ z : ℤ, pp2dnfProb lam mu nu G = (z : ℚ) / (D : ℚ) := by
    have hterm : ∀ U' ∈ G.U.powerset, ∀ V' ∈ G.V.powerset, ∀ E' ∈ G.E.powerset,
        ∃ z : ℤ, (if ((U' ×ˢ V') ∩ E').Nonempty then pp2dnfWeight lam mu nu G U' V' E' else 0) =
          (z : ℚ) / (D : ℚ) := by
      intro U' hU' V' hV' E' hE'
      split_ifs
      · obtain ⟨z₁, hz₁⟩ := hbern_int lam G.U.card U'.card
          (Finset.card_le_card (Finset.mem_powerset.mp hU'))
        obtain ⟨z₂, hz₂⟩ := hbern_int mu G.E.card E'.card
          (Finset.card_le_card (Finset.mem_powerset.mp hE'))
        obtain ⟨z₃, hz₃⟩ := hbern_int nu G.V.card V'.card
          (Finset.card_le_card (Finset.mem_powerset.mp hV'))
        refine ⟨z₁ * z₂ * z₃, ?_⟩
        simp only [pp2dnfWeight, hz₁, hz₂, hz₃, D]
        push_cast
        ring
      · exact ⟨0, by simp⟩
    let zOf (U' V' : Finset ℕ) (E' : Finset (ℕ × ℕ)) : ℤ :=
      if h : U' ∈ G.U.powerset ∧ V' ∈ G.V.powerset ∧ E' ∈ G.E.powerset then
        (hterm U' h.1 V' h.2.1 E' h.2.2).choose
      else 0
    refine ⟨∑ U' ∈ G.U.powerset, ∑ V' ∈ G.V.powerset, ∑ E' ∈ G.E.powerset, zOf U' V' E', ?_⟩
    rw [pp2dnfProb]
    push_cast
    simp_rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun U' hU' ↦ Finset.sum_congr rfl fun V' hV' ↦
      Finset.sum_congr rfl fun E' hE' ↦ ?_
    have h : U' ∈ G.U.powerset ∧ V' ∈ G.V.powerset ∧ E' ∈ G.E.powerset := ⟨hU', hV', hE'⟩
    simp only [zOf, hU', hV', hE', and_self, ↓reduceDIte]
    exact (hterm U' hU' V' hV' E' hE').choose_spec
  calc ratBitSize (pp2dnfProb lam mu nu G)
      ≤ D.size := ratBitSize_of_nonneg_le_one_div hD h0 h1 hex
    _ ≤ (lam.den ^ G.U.card * mu.den ^ G.E.card).size + (nu.den ^ G.V.card).size :=
        nat_size_mul_le _ _
    _ ≤ (lam.den ^ G.U.card).size + (mu.den ^ G.E.card).size + (nu.den ^ G.V.card).size :=
        Nat.add_le_add_right (nat_size_mul_le _ _) _
    _ ≤ (lam.den.size * G.U.card + 1) + (mu.den.size * G.E.card + 1) +
        (nu.den.size * G.V.card + 1) :=
        Nat.add_le_add (Nat.add_le_add (nat_size_pow_le _ _) (nat_size_pow_le _ _))
          (nat_size_pow_le _ _)
    _ = lam.den.size * G.U.card + mu.den.size * G.E.card + nu.den.size * G.V.card + 3 := by ring

/-- Exact complement product formula for `pp2dnfProb`: conditioned on `U' ⊆ U`, survival of
`(U' × V') ∩ E' = ∅` factors independently over right vertices `v ∈ V`. -/
theorem one_sub_pp2dnfProb (lam mu nu : ℚ) (G : BipartiteGraph) :
    1 - pp2dnfProb lam mu nu G =
      ∑ U' ∈ G.U.powerset,
        lam ^ U'.card * (1 - lam) ^ (G.U.card - U'.card) *
          ∏ v ∈ G.V,
            (1 - nu + nu * (1 - mu) ^ (G.E.filter fun e ↦ e.1 ∈ U' ∧ e.2 = v).card) := by
  have htot : (1 : ℚ) = ∑ U' ∈ G.U.powerset, ∑ V' ∈ G.V.powerset, ∑ E' ∈ G.E.powerset,
      pp2dnfWeight lam mu nu G U' V' E' := by
    symm
    have h1 : ∀ U', ∑ V' ∈ G.V.powerset, ∑ E' ∈ G.E.powerset, pp2dnfWeight lam mu nu G U' V' E' =
        lam ^ U'.card * (1 - lam) ^ (G.U.card - U'.card) := fun U' ↦ by
      have h2 : ∀ V', ∑ E' ∈ G.E.powerset, pp2dnfWeight lam mu nu G U' V' E' =
          lam ^ U'.card * (1 - lam) ^ (G.U.card - U'.card) *
            (nu ^ V'.card * (1 - nu) ^ (G.V.card - V'.card)) := fun V' ↦ by
        calc _ = lam ^ U'.card * (1 - lam) ^ (G.U.card - U'.card) *
              (nu ^ V'.card * (1 - nu) ^ (G.V.card - V'.card)) *
              ∑ E' ∈ G.E.powerset, mu ^ E'.card * (1 - mu) ^ (G.E.card - E'.card) := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun _ _ ↦ by simp only [pp2dnfWeight]; ring
          _ = _ := by rw [sum_powerset_bernoulli, mul_one]
      simp_rw [h2, ← Finset.mul_sum, sum_powerset_bernoulli, mul_one]
    simp_rw [h1, sum_powerset_bernoulli]
  conv_lhs => rw [htot, pp2dnfProb]
  simp_rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun U' _ ↦ ?_
  have hinner : ∑ V' ∈ G.V.powerset, ∑ E' ∈ G.E.powerset,
      (pp2dnfWeight lam mu nu G U' V' E' -
        if ((U' ×ˢ V') ∩ E').Nonempty then pp2dnfWeight lam mu nu G U' V' E' else 0) =
      lam ^ U'.card * (1 - lam) ^ (G.U.card - U'.card) *
        ∑ V' ∈ G.V.powerset,
          nu ^ V'.card * (1 - nu) ^ (G.V.card - V'.card) *
            (1 - mu) ^ (G.E ∩ (U' ×ˢ V')).card := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun V' _ ↦ ?_
    have hEsum : ∑ E' ∈ G.E.powerset,
        (if ¬ ((U' ×ˢ V') ∩ E').Nonempty then mu ^ E'.card * (1 - mu) ^ (G.E.card - E'.card)
         else 0) = (1 - mu) ^ (G.E ∩ (U' ×ˢ V')).card := by
      set B := G.E ∩ (U' ×ˢ V')
      set R := G.E \ B
      have hBR : B ⊆ G.E := Finset.inter_subset_left
      have hcardE : G.E.card = B.card + R.card := by
        rw [← Finset.card_sdiff_add_card_eq_card hBR, Nat.add_comm]
      rw [← Finset.sum_filter]
      have hfilt : (G.E.powerset.filter fun E' ↦ ¬ ((U' ×ˢ V') ∩ E').Nonempty) = R.powerset := by
        ext E'
        simp only [Finset.mem_filter, Finset.mem_powerset, Finset.not_nonempty_iff_eq_empty, R, B,
          Finset.subset_sdiff, Finset.disjoint_left, Finset.eq_empty_iff_forall_notMem,
          Finset.mem_inter]
        constructor
        · rintro ⟨hsub, hno⟩
          exact ⟨hsub, fun e heE' ⟨_, heUV⟩ ↦ hno e ⟨heUV, heE'⟩⟩
        · rintro ⟨hsub, hno⟩
          exact ⟨hsub, fun e ⟨heUV, heE'⟩ ↦ hno heE' ⟨hsub heE', heUV⟩⟩
      rw [hfilt]
      have hsplit : ∑ E' ∈ R.powerset, mu ^ E'.card * (1 - mu) ^ (G.E.card - E'.card) =
          (1 - mu) ^ B.card * ∑ E' ∈ R.powerset, mu ^ E'.card * (1 - mu) ^ (R.card - E'.card) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun E' hE' ↦ ?_
        have hle : E'.card ≤ R.card := Finset.card_le_card (Finset.mem_powerset.mp hE')
        rw [show G.E.card - E'.card = B.card + (R.card - E'.card) by omega, pow_add]
        ring
      rw [hsplit, sum_powerset_bernoulli, mul_one]
    calc _ = lam ^ U'.card * (1 - lam) ^ (G.U.card - U'.card) *
          (nu ^ V'.card * (1 - nu) ^ (G.V.card - V'.card)) *
          ∑ E' ∈ G.E.powerset,
            (if ¬ ((U' ×ˢ V') ∩ E').Nonempty then mu ^ E'.card * (1 - mu) ^ (G.E.card - E'.card)
             else 0) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun E' _ ↦ ?_
          split_ifs <;> simp [pp2dnfWeight]; ring
      _ = _ := by rw [hEsum]; ring
  rw [hinner]
  congr 1
  let d (v : ℕ) : ℕ := (G.E.filter fun e ↦ e.1 ∈ U' ∧ e.2 = v).card
  have hcard_inter : ∀ V' ∈ G.V.powerset, (G.E ∩ (U' ×ˢ V')).card = ∑ v ∈ V', d v := by
    intro V' _
    have hbi : G.E ∩ (U' ×ˢ V') = V'.biUnion fun v ↦ G.E.filter fun e ↦ e.1 ∈ U' ∧ e.2 = v := by
      ext e
      simp only [Finset.mem_inter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · rintro ⟨he, hu, hv⟩; exact ⟨e.2, hv, he, hu, rfl⟩
      · rintro ⟨_, hv, he, hu, rfl⟩; exact ⟨he, hu, hv⟩
    have hdisj : (V' : Set ℕ).PairwiseDisjoint (fun v ↦ G.E.filter fun e ↦ e.1 ∈ U' ∧ e.2 = v) := by
      intro v₁ _ v₂ _ hne
      exact Finset.disjoint_left.mpr fun e h1 h2 ↦
        hne ((Finset.mem_filter.mp h1).2.2.symm.trans (Finset.mem_filter.mp h2).2.2)
    rw [hbi, Finset.card_biUnion hdisj]
  have hVsum : ∑ V' ∈ G.V.powerset,
      nu ^ V'.card * (1 - nu) ^ (G.V.card - V'.card) * (1 - mu) ^ (G.E ∩ (U' ×ˢ V')).card =
      ∑ V' ∈ G.V.powerset,
        (∏ v ∈ V', (nu * (1 - mu) ^ d v)) * (∏ _v ∈ G.V \ V', (1 - nu)) := by
    refine Finset.sum_congr rfl fun V' hV' ↦ ?_
    rw [hcard_inter V' hV', Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
      Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hV'), ← Finset.prod_pow_eq_pow_sum]
    ring
  rw [hVsum, sum_powerset_prod_sdiff]
  exact Finset.prod_congr rfl fun v _ ↦ add_comm _ _

/-! ### Proposition 2.2: `#P`-hardness of `λ,μ,ν-#PP2DNF` (`prelim.tex:146–148`) -/

/-- Degree-regularized bipartite gadget `G_{k, l}(H)` used to interpolate `N_{i, j}(H)` from
`pp2dnfProb lam mu nu`:
* left vertices `U = H.W`;
* for each edge `e_a = (x, y) ∈ H.F` and `t < k`, an even right vertex `2 * (a * k + t)` adjacent
  to both `x` and `y`;
* for each vertex `w_b ∈ H.W` and `t < (|W| - deg_H(w_b)) * k + l`, an odd right vertex
  `2 * (b * (|W| * k + l) + t) + 1` adjacent solely to `w_b`. -/
def pp2dnfGadget (H : FinSimpleGraph) (k l : ℕ) : BipartiteGraph :=
  let Δ := H.W.card
  let ws := H.W.sort (· ≤ ·)
  let es := H.F.sort prodNatLe
  let stride := Δ * k + l
  let edgeVs : List ℕ :=
    es.zipIdx.flatMap fun p ↦ (List.range k).map fun t ↦ 2 * (p.2 * k + t)
  let vertVs : List ℕ :=
    ws.zipIdx.flatMap fun p ↦
      (List.range ((Δ - H.deg p.1) * k + l)).map fun t ↦ 2 * (p.2 * stride + t) + 1
  let edgeEs : List (ℕ × ℕ) :=
    es.zipIdx.flatMap fun p ↦
      (List.range k).flatMap fun t ↦
        let v := 2 * (p.2 * k + t)
        [(p.1.1, v), (p.1.2, v)]
  let vertEs : List (ℕ × ℕ) :=
    ws.zipIdx.flatMap fun p ↦
      (List.range ((Δ - H.deg p.1) * k + l)).map fun t ↦ (p.1, 2 * (p.2 * stride + t) + 1)
  mkBipartiteGraph ws (edgeVs ++ vertVs) (edgeEs ++ vertEs)

/-- `pp2dnfGadget` is computable in polynomial time when `k` and `l` are given in unary. -/
theorem computableInPolyTime_pp2dnfGadget :
    ComputableInPolyTime (fun p : FinSimpleGraph × (ℕ × ℕ) ↦ pp2dnfGadget p.1 p.2.1 p.2.2)
      (encPair encFinSimpleGraph (encPair encUnary encUnary)) encBipartiteGraph := by
  let encP := encPair encFinSimpleGraph (encPair encUnary encUnary)
  let encEIdx := encPair (encPair encNat encNat) encUnary
  let encWIdx := encPair encNat encUnary
  have hH := ComputableInPolyTime.fst encFinSimpleGraph (encPair encUnary encUnary)
  have hkl := ComputableInPolyTime.snd encFinSimpleGraph (encPair encUnary encUnary)
  have hk := (ComputableInPolyTime.fst encUnary encUnary).comp hkl
  have hl := (ComputableInPolyTime.snd encUnary encUnary).comp hkl
  have hΔ := computableInPolyTime_graphCardW.comp hH
  have hws := computableInPolyTime_graphVertices.comp hH
  have hes := computableInPolyTime_graphEdges.comp hH
  have hstride : ComputableInPolyTime
      (fun p : FinSimpleGraph × (ℕ × ℕ) ↦ p.1.W.card * p.2.1 + p.2.2) encP encUnary :=
    ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' hΔ hk) hl
  have hevId : ∀ {α : Type} {enc : α ↪ List Bool} {a k' t : α → ℕ},
      ComputableInPolyTime a enc encUnary → ComputableInPolyTime k' enc encUnary →
      ComputableInPolyTime t enc encUnary →
      ComputableInPolyTime (fun x ↦ 2 * (a x * k' x + t x)) enc encNat := fun ha hk' ht ↦
    (ComputableInPolyTime.unary_to_binary.comp <|
      ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2)
        (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' ha hk') ht)).of_enc_eq
      fun _ ↦ rfl
  have hodId : ∀ {α : Type} {enc : α ↪ List Bool} {b s t : α → ℕ},
      ComputableInPolyTime b enc encUnary → ComputableInPolyTime s enc encUnary →
      ComputableInPolyTime t enc encUnary →
      ComputableInPolyTime (fun x ↦ 2 * (b x * s x + t x) + 1) enc encNat := fun hb hs ht ↦
    (ComputableInPolyTime.unary_to_binary.comp <|
      ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2)
          (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' hb hs) ht))
        (ComputableInPolyTime.const 1)).of_enc_eq fun _ ↦ rfl
  have hvCnt : ComputableInPolyTime
      (fun q : (FinSimpleGraph × (ℕ × ℕ)) × (ℕ × ℕ) ↦
        (q.1.1.W.card - q.1.1.deg q.2.1) * q.1.2.1 + q.1.2.2)
      (encPair encP encWIdx) encUnary := by
    have hq1 := ComputableInPolyTime.fst encP encWIdx
    have hw := (ComputableInPolyTime.fst encNat encUnary).comp
      (ComputableInPolyTime.snd encP encWIdx)
    have hdeg := computableInPolyTime_graphDeg.comp ((hH.comp hq1).prod hw)
    have hsub := ComputableInPolyTime.unary_sub' (hΔ.comp hq1) hdeg
    exact (ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul' hsub (hk.comp hq1)) (hl.comp hq1)).of_enc_eq fun _ ↦ rfl
  let fEV (p : FinSimpleGraph × (ℕ × ℕ)) (q : (ℕ × ℕ) × ℕ) : List ℕ :=
    (List.range p.2.1).map fun t ↦ 2 * (q.2 * p.2.1 + t)
  have hedgeVs : ComputableInPolyTime
      (fun p : FinSimpleGraph × (ℕ × ℕ) ↦ (p.1.F.sort prodNatLe).zipIdx.flatMap (fEV p))
      encP (encList encNat) := by
    have hfEV : ComputableInPolyTime (fun q : (FinSimpleGraph × (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ) ↦
        fEV q.1 q.2) (encPair encP encEIdx) (encList encNat) := by
      have hq1 := ComputableInPolyTime.fst encP encEIdx
      have ha := (ComputableInPolyTime.snd (encPair encNat encNat) encUnary).comp
        (ComputableInPolyTime.snd encP encEIdx)
      refine ComputableInPolyTime.mapWithInput (f := fun q t ↦ 2 * (q.2.2 * q.1.2.1 + t))
        ((ComputableInPolyTime.range.comp (hk.comp hq1)).of_enc_eq fun _ ↦ rfl) ?_
      have hr1 := ComputableInPolyTime.fst (encPair encP encEIdx) encUnary
      have ht := ComputableInPolyTime.snd (encPair encP encEIdx) encUnary
      exact (hevId (ha.comp hr1) ((hk.comp hq1).comp hr1) ht).of_enc_eq fun _ ↦ rfl
    exact ((ComputableInPolyTime.flatten encNat).comp
      (ComputableInPolyTime.mapWithInput (f := fEV)
        (((ComputableInPolyTime.zipIdx (encPair encNat encNat)).comp hes).of_enc_eq fun _ ↦ rfl)
        hfEV)).of_enc_eq fun _ ↦ by simp [List.flatMap_def]
  let fVV (p : FinSimpleGraph × (ℕ × ℕ)) (q : ℕ × ℕ) : List ℕ :=
    (List.range ((p.1.W.card - p.1.deg q.1) * p.2.1 + p.2.2)).map
      fun t ↦ 2 * (q.2 * (p.1.W.card * p.2.1 + p.2.2) + t) + 1
  have hvertVs : ComputableInPolyTime
      (fun p : FinSimpleGraph × (ℕ × ℕ) ↦ (p.1.W.sort (· ≤ ·)).zipIdx.flatMap (fVV p))
      encP (encList encNat) := by
    have hfVV : ComputableInPolyTime (fun q : (FinSimpleGraph × (ℕ × ℕ)) × (ℕ × ℕ) ↦ fVV q.1 q.2)
        (encPair encP encWIdx) (encList encNat) := by
      have hq1 := ComputableInPolyTime.fst encP encWIdx
      have hb := (ComputableInPolyTime.snd encNat encUnary).comp
        (ComputableInPolyTime.snd encP encWIdx)
      refine ComputableInPolyTime.mapWithInput
        (f := fun q t ↦ 2 * (q.2.2 * (q.1.1.W.card * q.1.2.1 + q.1.2.2) + t) + 1)
        ((ComputableInPolyTime.range.comp hvCnt).of_enc_eq fun _ ↦ rfl) ?_
      have hr1 := ComputableInPolyTime.fst (encPair encP encWIdx) encUnary
      have ht := ComputableInPolyTime.snd (encPair encP encWIdx) encUnary
      exact (hodId (hb.comp hr1) ((hstride.comp hq1).comp hr1) ht).of_enc_eq fun _ ↦ rfl
    exact ((ComputableInPolyTime.flatten encNat).comp
      (ComputableInPolyTime.mapWithInput (f := fVV)
        (((ComputableInPolyTime.zipIdx encNat).comp hws).of_enc_eq fun _ ↦ rfl)
        hfVV)).of_enc_eq fun _ ↦ by simp [List.flatMap_def]
  let fEE (p : FinSimpleGraph × (ℕ × ℕ)) (q : (ℕ × ℕ) × ℕ) : List (ℕ × ℕ) :=
    (List.range p.2.1).flatMap fun t ↦
      [(q.1.1, 2 * (q.2 * p.2.1 + t)), (q.1.2, 2 * (q.2 * p.2.1 + t))]
  have hedgeEs : ComputableInPolyTime
      (fun p : FinSimpleGraph × (ℕ × ℕ) ↦ (p.1.F.sort prodNatLe).zipIdx.flatMap (fEE p))
      encP (encList (encPair encNat encNat)) := by
    have hfEE : ComputableInPolyTime (fun q : (FinSimpleGraph × (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ) ↦
        fEE q.1 q.2) (encPair encP encEIdx) (encList (encPair encNat encNat)) := by
      have hq1 := ComputableInPolyTime.fst encP encEIdx
      have hq2 := ComputableInPolyTime.snd encP encEIdx
      have he := (ComputableInPolyTime.fst (encPair encNat encNat) encUnary).comp hq2
      have ha := (ComputableInPolyTime.snd (encPair encNat encNat) encUnary).comp hq2
      let pairStep (q : (FinSimpleGraph × (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ)) (t : ℕ) : List (ℕ × ℕ) :=
        [(q.2.1.1, 2 * (q.2.2 * q.1.2.1 + t)), (q.2.1.2, 2 * (q.2.2 * q.1.2.1 + t))]
      have hpairStep : ComputableInPolyTime (fun r ↦ pairStep r.1 r.2)
          (encPair (encPair encP encEIdx) encUnary) (encList (encPair encNat encNat)) := by
        have hr1 := ComputableInPolyTime.fst (encPair encP encEIdx) encUnary
        have ht := ComputableInPolyTime.snd (encPair encP encEIdx) encUnary
        have hv := hevId (ha.comp hr1) ((hk.comp hq1).comp hr1) ht
        have hx := ((ComputableInPolyTime.fst encNat encNat).comp he).comp hr1
        have hy := ((ComputableInPolyTime.snd encNat encNat).comp he).comp hr1
        have hp2 := (ComputableInPolyTime.cons (encPair encNat encNat)).comp
          ((hy.prod hv).prod (ComputableInPolyTime.const []))
        exact ((ComputableInPolyTime.cons (encPair encNat encNat)).comp
          ((hx.prod hv).prod hp2)).of_enc_eq fun _ ↦ rfl
      exact ((ComputableInPolyTime.flatten (encPair encNat encNat)).comp
        (ComputableInPolyTime.mapWithInput (f := pairStep)
          ((ComputableInPolyTime.range.comp (hk.comp hq1)).of_enc_eq fun _ ↦ rfl)
          hpairStep)).of_enc_eq fun _ ↦ by simp [fEE, List.flatMap_def, pairStep]
    exact ((ComputableInPolyTime.flatten (encPair encNat encNat)).comp
      (ComputableInPolyTime.mapWithInput (f := fEE)
        (((ComputableInPolyTime.zipIdx (encPair encNat encNat)).comp hes).of_enc_eq fun _ ↦ rfl)
        hfEE)).of_enc_eq fun _ ↦ by simp [List.flatMap_def]
  let fVE (p : FinSimpleGraph × (ℕ × ℕ)) (q : ℕ × ℕ) : List (ℕ × ℕ) :=
    (List.range ((p.1.W.card - p.1.deg q.1) * p.2.1 + p.2.2)).map
      fun t ↦ (q.1, 2 * (q.2 * (p.1.W.card * p.2.1 + p.2.2) + t) + 1)
  have hvertEs : ComputableInPolyTime
      (fun p : FinSimpleGraph × (ℕ × ℕ) ↦ (p.1.W.sort (· ≤ ·)).zipIdx.flatMap (fVE p))
      encP (encList (encPair encNat encNat)) := by
    have hfVE : ComputableInPolyTime (fun q : (FinSimpleGraph × (ℕ × ℕ)) × (ℕ × ℕ) ↦ fVE q.1 q.2)
        (encPair encP encWIdx) (encList (encPair encNat encNat)) := by
      have hq1 := ComputableInPolyTime.fst encP encWIdx
      have hq2 := ComputableInPolyTime.snd encP encWIdx
      have hw := (ComputableInPolyTime.fst encNat encUnary).comp hq2
      have hb := (ComputableInPolyTime.snd encNat encUnary).comp hq2
      refine ComputableInPolyTime.mapWithInput
        (f := fun q t ↦ (q.2.1, 2 * (q.2.2 * (q.1.1.W.card * q.1.2.1 + q.1.2.2) + t) + 1))
        ((ComputableInPolyTime.range.comp hvCnt).of_enc_eq fun _ ↦ rfl) ?_
      have hr1 := ComputableInPolyTime.fst (encPair encP encWIdx) encUnary
      have ht := ComputableInPolyTime.snd (encPair encP encWIdx) encUnary
      have hv := hodId (hb.comp hr1) ((hstride.comp hq1).comp hr1) ht
      exact ((hw.comp hr1).prod hv).of_enc_eq fun _ ↦ rfl
    exact ((ComputableInPolyTime.flatten (encPair encNat encNat)).comp
      (ComputableInPolyTime.mapWithInput (f := fVE)
        (((ComputableInPolyTime.zipIdx encNat).comp hws).of_enc_eq fun _ ↦ rfl)
        hfVE)).of_enc_eq fun _ ↦ by simp [List.flatMap_def]
  exact (computableInPolyTime_mkBipartiteGraph.comp
    (hws.prod (((ComputableInPolyTime.listAppend encNat).comp (hedgeVs.prod hvertVs)).prod
      ((ComputableInPolyTime.listAppend (encPair encNat encNat)).comp
        (hedgeEs.prod hvertEs))))).of_enc_eq fun _ ↦ rfl

/-- Cardinality bounds on `pp2dnfGadget H k l` for oracle bit-size bounding. -/
theorem card_pp2dnfGadget_le (H : FinSimpleGraph) (k l : ℕ) :
    (pp2dnfGadget H k l).U.card = H.W.card ∧
    (pp2dnfGadget H k l).V.card ≤ H.F.card * k + H.W.card * (H.W.card * k + l) ∧
    (pp2dnfGadget H k l).E.card ≤ 2 * H.F.card * k + H.W.card * (H.W.card * k + l) := by
  set Δ := H.W.card
  set ws := H.W.sort (· ≤ ·)
  set es := H.F.sort prodNatLe
  have hU : (pp2dnfGadget H k l).U.card = H.W.card := by
    simp [pp2dnfGadget, mkBipartiteGraph]
  have hlen_flat {α β : Type} (xs : List α) (f : α → List β) (M : ℕ)
      (hM : ∀ x ∈ xs, (f x).length ≤ M) : (xs.flatMap f).length ≤ xs.length * M := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
      have hx := hM x List.mem_cons_self
      have hxs := ih fun y hy ↦ hM y (List.mem_cons_of_mem x hy)
      omega
  have hV : (pp2dnfGadget H k l).V.card ≤ H.F.card * k + Δ * (Δ * k + l) := by
    refine (List.toFinset_card_le _).trans ?_
    rw [List.length_append]
    refine Nat.add_le_add ?_ ?_
    · have h1 := hlen_flat es.zipIdx
        (fun p : (ℕ × ℕ) × ℕ ↦ (List.range k).map fun t ↦ 2 * (p.2 * k + t)) k
        (fun _ _ ↦ by rw [List.length_map, List.length_range])
      rwa [List.length_zipIdx, Finset.length_sort] at h1
    · have h2 := hlen_flat ws.zipIdx
        (fun p : ℕ × ℕ ↦ (List.range ((Δ - H.deg p.1) * k + l)).map
          fun t ↦ 2 * (p.2 * (Δ * k + l) + t) + 1)
        (Δ * k + l) fun p _ ↦ by
          rw [List.length_map, List.length_range]
          exact Nat.add_le_add_right (Nat.mul_le_mul_right k (Nat.sub_le Δ _)) l
      simpa [ws, Δ] using h2
  have hE : (pp2dnfGadget H k l).E.card ≤ 2 * H.F.card * k + Δ * (Δ * k + l) := by
    refine (List.toFinset_card_le _).trans ((List.length_filter_le _ _).trans ?_)
    rw [List.length_append]
    refine Nat.add_le_add ?_ ?_
    · have h1 := hlen_flat es.zipIdx
        (fun p : (ℕ × ℕ) × ℕ ↦ (List.range k).flatMap fun t ↦
          [(p.1.1, 2 * (p.2 * k + t)), (p.1.2, 2 * (p.2 * k + t))])
        (k * 2) fun p _ ↦ by
          have := hlen_flat (List.range k)
            (fun t ↦ [(p.1.1, 2 * (p.2 * k + t)), (p.1.2, 2 * (p.2 * k + t))]) 2
            (fun _ _ ↦ le_rfl)
          rwa [List.length_range] at this
      simp only [List.length_zipIdx, Finset.length_sort, es] at h1
      linarith
    · have h2 := hlen_flat ws.zipIdx
        (fun p : ℕ × ℕ ↦ (List.range ((Δ - H.deg p.1) * k + l)).map
          fun t ↦ (p.1, 2 * (p.2 * (Δ * k + l) + t) + 1))
        (Δ * k + l) fun p _ ↦ by
          rw [List.length_map, List.length_range]
          exact Nat.add_le_add_right (Nat.mul_le_mul_right k (Nat.sub_le Δ _)) l
      simpa [ws, Δ] using h2
  exact ⟨hU, hV, hE⟩

/-- Bivariate polynomial identity for `1 - pp2dnfProb lam mu nu (pp2dnfGadget H k l)`. -/
theorem one_sub_pp2dnfProb_gadget {lam mu nu : ℚ}
    (hnu0 : 0 < nu) (hnu1 : nu < 1) (hmu1 : mu ≤ 1)
    (H : FinSimpleGraph) (k l : ℕ) :
    let α : ℚ := 1 - nu * mu
    let γ : ℚ := (1 - nu + nu * (1 - mu) ^ 2) / α ^ 2
    let Δ : ℕ := H.W.card
    1 - pp2dnfProb lam mu nu (pp2dnfGadget H k l) =
      ∑ i ∈ Finset.range (Δ + 1),
        (lam ^ i * (1 - lam) ^ (Δ - i) * (α ^ (Δ * k)) ^ i *
          ∑ j ∈ Finset.range (H.F.card + 1),
            (H.inducedEdgeCount i j : ℚ) * (γ ^ k) ^ j) *
        (α ^ l) ^ i := by
  intro α γ Δ
  have hα_pos : 0 < α := by
    have : nu * mu ≤ nu * 1 := mul_le_mul_of_nonneg_left hmu1 hnu0.le
    dsimp [α]; linarith
  have hβ_eq : 1 - nu + nu * (1 - mu) ^ 2 = α ^ 2 * γ := by
    dsimp [γ]; rw [mul_div_cancel₀ _ (pow_ne_zero 2 hα_pos.ne')]
  set G := pp2dnfGadget H k l
  set ws := H.W.sort (· ≤ ·)
  set es := H.F.sort prodNatLe
  set stride := Δ * k + l
  have hGU : G.U = H.W := by ext x; simp [G, pp2dnfGadget, mkBipartiteGraph]
  let evSet : Finset ℕ := ((Finset.range es.length) ×ˢ (Finset.range k)).image
    fun at_ ↦ 2 * (at_.1 * k + at_.2)
  let odSet : Finset ℕ := (Finset.range ws.length).biUnion fun b ↦
    (Finset.range ((Δ - H.deg (ws.getD b 0)) * k + l)).image fun t ↦ 2 * (b * stride + t) + 1
  have hGV : G.V = evSet ∪ odSet := by
    ext v
    simp only [G, pp2dnfGadget, mkBipartiteGraph, List.mem_toFinset, List.mem_append,
      List.mem_flatMap, List.mem_map, List.mem_range, List.mem_zipIdx_iff_getElem?,
      Finset.mem_union, evSet, odSet, Finset.mem_image, Finset.mem_product, Finset.mem_range,
      Finset.mem_biUnion]
    constructor
    · rintro (⟨⟨e, a⟩, ha, t, ht, rfl⟩ | ⟨⟨w, b⟩, hb, t, ht, rfl⟩)
      · obtain ⟨ha', _⟩ := List.getElem?_eq_some_iff.mp ha
        exact Or.inl ⟨(a, t), ⟨ha', ht⟩, rfl⟩
      · obtain ⟨hb', hw⟩ := List.getElem?_eq_some_iff.mp hb
        rw [← hw] at ht
        exact Or.inr ⟨b, hb', t, by rwa [List.getD_eq_getElem _ _ hb'], rfl⟩
    · rintro (⟨⟨a, t⟩, ⟨ha, ht⟩, rfl⟩ | ⟨b, hb, t, ht, rfl⟩)
      · exact Or.inl ⟨(es[a], a), List.getElem?_eq_some_iff.mpr ⟨ha, rfl⟩, t, ht, rfl⟩
      · rw [List.getD_eq_getElem _ _ hb] at ht
        exact Or.inr ⟨(ws[b], b), List.getElem?_eq_some_iff.mpr ⟨hb, rfl⟩, t, ht, rfl⟩
  have hdisj_eo : Disjoint evSet odSet := by
    rw [Finset.disjoint_left]
    intro v hev hod
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hev
    obtain ⟨b, _, hv⟩ := Finset.mem_biUnion.mp hod
    obtain ⟨t, _, heq⟩ := Finset.mem_image.mp hv
    omega
  have hmul_inj {s a₁ t₁ a₂ t₂ : ℕ} (ht₁ : t₁ < s) (ht₂ : t₂ < s)
      (h : a₁ * s + t₁ = a₂ * s + t₂) : a₁ = a₂ ∧ t₁ = t₂ := by
    have ha : a₁ = a₂ := by
      rcases lt_trichotomy a₁ a₂ with hlt | heq | hgt
      · have : (a₁ + 1) * s ≤ a₂ * s := Nat.mul_le_mul_right s hlt
        nlinarith
      · exact heq
      · have : (a₂ + 1) * s ≤ a₁ * s := Nat.mul_le_mul_right s hgt
        nlinarith
    subst ha
    exact ⟨rfl, by omega⟩
  have hGE_ev : ∀ {a t u : ℕ} (ha : a < es.length) (ht : t < k),
      (u, 2 * (a * k + t)) ∈ G.E ↔ u = es[a].1 ∨ u = es[a].2 := by
    intro a t u ha ht
    have he_mem : es[a] ∈ H.F := (Finset.mem_sort prodNatLe).mp (List.getElem_mem ha)
    have h1W : es[a].1 ∈ ws := (Finset.mem_sort (· ≤ ·)).mpr (H.valid he_mem).1
    have h2W : es[a].2 ∈ ws := (Finset.mem_sort (· ≤ ·)).mpr (H.valid he_mem).2.1
    simp only [G, pp2dnfGadget, mkBipartiteGraph, List.mem_toFinset, List.mem_filter,
      decide_eq_true_eq, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range,
      List.mem_zipIdx_iff_getElem?]
    constructor
    · rintro ⟨⟨⟨e', a'⟩, ha', t', ht', hpair⟩ | ⟨⟨w', b'⟩, _, t', _, hpair⟩, _⟩
      · obtain ⟨ha'lt, he'⟩ := List.getElem?_eq_some_iff.mp ha'
        rw [← he'] at hpair
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hpair
        rcases hpair with ⟨rfl, hv⟩ | ⟨rfl, hv⟩
        · have heq' : a' * k + t' = a * k + t := Nat.mul_left_cancel two_pos hv.symm
          obtain ⟨rfl, _⟩ := hmul_inj ht' ht heq'; exact Or.inl rfl
        · have heq' : a' * k + t' = a * k + t := Nat.mul_left_cancel two_pos hv.symm
          obtain ⟨rfl, _⟩ := hmul_inj ht' ht heq'; exact Or.inr rfl
      · simp only [Prod.mk.injEq] at hpair; omega
    · rintro (rfl | rfl)
      · exact ⟨Or.inl ⟨(es[a], a), List.getElem?_eq_some_iff.mpr ⟨ha, rfl⟩, t, ht, by simp⟩,
          h1W, Or.inl ⟨(es[a], a), List.getElem?_eq_some_iff.mpr ⟨ha, rfl⟩, t, ht, rfl⟩⟩
      · exact ⟨Or.inl ⟨(es[a], a), List.getElem?_eq_some_iff.mpr ⟨ha, rfl⟩, t, ht, by simp⟩,
          h2W, Or.inl ⟨(es[a], a), List.getElem?_eq_some_iff.mpr ⟨ha, rfl⟩, t, ht, rfl⟩⟩
  have hGE_od : ∀ {b t u : ℕ} (hb : b < ws.length) (ht : t < (Δ - H.deg ws[b]) * k + l),
      (u, 2 * (b * stride + t) + 1) ∈ G.E ↔ u = ws[b] := by
    intro b t u hb ht
    have ht_s : t < stride := lt_of_lt_of_le ht (Nat.add_le_add_right
      (Nat.mul_le_mul_right k (Nat.sub_le Δ _)) l)
    simp only [G, pp2dnfGadget, mkBipartiteGraph, List.mem_toFinset, List.mem_filter,
      decide_eq_true_eq, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range,
      List.mem_zipIdx_iff_getElem?]
    constructor
    · rintro ⟨⟨⟨e', a'⟩, _, t', _, hpair⟩ | ⟨⟨w', b'⟩, hb', t', ht', hpair⟩, _⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hpair
        rcases hpair with ⟨_, hv⟩ | ⟨_, hv⟩ <;> omega
      · obtain ⟨hb'lt, hw'⟩ := List.getElem?_eq_some_iff.mp hb'
        rw [← hw'] at ht' hpair
        simp only [Prod.mk.injEq] at hpair
        have ht'_s : t' < stride := lt_of_lt_of_le ht' (Nat.add_le_add_right
          (Nat.mul_le_mul_right k (Nat.sub_le Δ _)) l)
        have heq' : b' * stride + t' = b * stride + t :=
          Nat.mul_left_cancel two_pos (Nat.succ.inj hpair.2)
        obtain ⟨rfl, _⟩ := hmul_inj ht'_s ht_s heq'
        exact hpair.1.symm
    · rintro rfl
      exact ⟨Or.inr ⟨(ws[b], b), List.getElem?_eq_some_iff.mpr ⟨hb, rfl⟩, t, ht, rfl⟩,
        List.getElem_mem hb,
        Or.inr ⟨(ws[b], b), List.getElem?_eq_some_iff.mpr ⟨hb, rfl⟩, t, ht, rfl⟩⟩
  rw [one_sub_pp2dnfProb, hGU]
  have hprod_eq : ∀ U' ∈ H.W.powerset,
      (∏ v ∈ G.V, (1 - nu + nu * (1 - mu) ^ (G.E.filter fun e ↦ e.1 ∈ U' ∧ e.2 = v).card)) =
      (α ^ (Δ * k)) ^ U'.card * (α ^ l) ^ U'.card * (γ ^ k) ^ (H.inducedEdges U').card := by
    intro U' hU'
    have hU'sub : U' ⊆ H.W := Finset.mem_powerset.mp hU'
    let fac (v : ℕ) : ℚ := 1 - nu + nu * (1 - mu) ^ (G.E.filter fun e ↦ e.1 ∈ U' ∧ e.2 = v).card
    change ∏ v ∈ G.V, fac v = _
    rw [hGV, Finset.prod_union hdisj_eo]
    have hev_prod : ∏ v ∈ evSet, fac v =
        α ^ (k * (2 * (H.inducedEdges U').card + (H.cutEdges U').card)) *
          γ ^ (k * (H.inducedEdges U').card) := by
      rw [Finset.prod_image fun ⟨a₁, t₁⟩ h₁ ⟨a₂, t₂⟩ h₂ heq ↦ by
        dsimp only at heq
        have ht₁ := Finset.mem_range.mp (Finset.mem_product.mp h₁).2
        have ht₂ := Finset.mem_range.mp (Finset.mem_product.mp h₂).2
        obtain ⟨rfl, rfl⟩ := hmul_inj ht₁ ht₂ (Nat.mul_left_cancel two_pos heq); rfl,
        Finset.prod_product]
      have hfac_ev : ∀ a ∈ Finset.range es.length,
          (∏ t ∈ Finset.range k, fac (2 * (a * k + t))) =
            (if es.getD a (0, 0) ∈ H.inducedEdges U' then (α ^ 2 * γ) ^ k
             else if es.getD a (0, 0) ∈ H.cutEdges U' then α ^ k else 1) := by
        intro a ha
        have ha' : a < es.length := Finset.mem_range.mp ha
        rw [List.getD_eq_getElem _ _ ha']
        set e := es[a]
        have heF : e ∈ H.F := (Finset.mem_sort prodNatLe).mp (List.getElem_mem ha')
        have hlt : e.1 < e.2 := (H.valid heF).2.2
        have hsingle : ∀ t ∈ Finset.range k, fac (2 * (a * k + t)) =
            if e ∈ H.inducedEdges U' then α ^ 2 * γ
            else if e ∈ H.cutEdges U' then α else 1 := by
          intro t ht
          have ht' : t < k := Finset.mem_range.mp ht
          set v := 2 * (a * k + t)
          have hfilt : (G.E.filter fun p ↦ p.1 ∈ U' ∧ p.2 = v) =
              (({e.1, e.2} : Finset ℕ).filter (· ∈ U')).image (·, v) := by
            ext ⟨u, v'⟩
            simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_insert,
              Finset.mem_singleton, Prod.mk.injEq]
            constructor
            · rintro ⟨hmem, hu, rfl⟩
              exact ⟨u, ⟨(hGE_ev ha' ht').mp hmem, hu⟩, rfl, rfl⟩
            · rintro ⟨u', ⟨h12, hu⟩, rfl, rfl⟩
              exact ⟨(hGE_ev ha' ht').mpr h12, hu, rfl⟩
          have hcard : (G.E.filter fun p ↦ p.1 ∈ U' ∧ p.2 = v).card =
              (({e.1, e.2} : Finset ℕ).filter (· ∈ U')).card := by
            rw [hfilt]
            exact Finset.card_image_of_injective _ fun _ _ h ↦ congrArg Prod.fst h
          dsimp only [fac]
          rw [hcard]
          by_cases h1 : e.1 ∈ U' <;> by_cases h2 : e.2 ∈ U'
          · have h2c : (({e.1, e.2} : Finset ℕ).filter (· ∈ U')).card = 2 := by
              rw [Finset.filter_true_of_mem fun x hx ↦ by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl <;> assumption]
              exact Finset.card_pair hlt.ne
            simp [FinSimpleGraph.mem_inducedEdges, heF, h1, h2, h2c, hβ_eq]
          · have h1c : (({e.1, e.2} : Finset ℕ).filter (· ∈ U')) = {e.1} := by
              ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨rfl | rfl, hx⟩ <;> [rfl; exact absurd hx h2]
              · rintro rfl; exact ⟨Or.inl rfl, h1⟩
            simp only [FinSimpleGraph.mem_inducedEdges, FinSimpleGraph.mem_cutEdges,
              heF, h1, h2, and_false, not_false_eq_true, and_self, true_or, ↓reduceIte, h1c,
              Finset.card_singleton, pow_one, α]
            ring
          · have h1c : (({e.1, e.2} : Finset ℕ).filter (· ∈ U')) = {e.2} := by
              ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨rfl | rfl, hx⟩ <;> [exact absurd hx h1; rfl]
              · rintro rfl; exact ⟨Or.inr rfl, h2⟩
            have hni : e ∉ H.inducedEdges U' := by simp [FinSimpleGraph.mem_inducedEdges, h1]
            have hc' : e ∈ H.cutEdges U' :=
              H.mem_cutEdges.mpr ⟨heF, Or.inr ⟨h1, h2⟩⟩
            simp only [hni, hc', ↓reduceIte, h1c, Finset.card_singleton, pow_one, α]
            ring
          · have h0c : (({e.1, e.2} : Finset ℕ).filter (· ∈ U')) = ∅ := by
              ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
                Finset.notMem_empty, iff_false]
              rintro ⟨rfl | rfl, hx⟩ <;> [exact h1 hx; exact h2 hx]
            simp [FinSimpleGraph.mem_inducedEdges, FinSimpleGraph.mem_cutEdges, heF, h1, h2, h0c]
        rw [Finset.prod_congr rfl hsingle, Finset.prod_const, Finset.card_range]
        split_ifs <;> simp
      rw [Finset.prod_congr rfl hfac_ev]
      have hreindex :
          ∏ a ∈ Finset.range es.length,
            (if es.getD a (0, 0) ∈ H.inducedEdges U' then (α ^ 2 * γ) ^ k
             else if es.getD a (0, 0) ∈ H.cutEdges U' then α ^ k else 1) =
          ∏ e ∈ H.F,
            (if e ∈ H.inducedEdges U' then (α ^ 2 * γ) ^ k
             else if e ∈ H.cutEdges U' then α ^ k else 1) := by
        refine Finset.prod_bij (fun a _ ↦ es.getD a (0, 0))
          (fun a ha ↦ by
            have ha' := Finset.mem_range.mp ha
            rw [List.getD_eq_getElem _ _ ha']
            exact (Finset.mem_sort prodNatLe).mp (List.getElem_mem ha'))
          (fun a₁ h₁ a₂ h₂ heq ↦ by
            have h₁' := Finset.mem_range.mp h₁
            have h₂' := Finset.mem_range.mp h₂
            rw [List.getD_eq_getElem _ _ h₁', List.getD_eq_getElem _ _ h₂'] at heq
            exact ((H.F.sort_nodup prodNatLe).getElem_inj_iff).mp heq)
          (fun e he ↦ by
            obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem ((Finset.mem_sort prodNatLe).mpr he)
            exact ⟨a, Finset.mem_range.mpr ha, List.getD_eq_getElem _ _ ha⟩)
          (fun _ _ ↦ rfl)
      rw [hreindex]
      have hsplit : ∀ e ∈ H.F,
          (if e ∈ H.inducedEdges U' then (α ^ 2 * γ) ^ k
           else if e ∈ H.cutEdges U' then α ^ k else 1) =
          (if e ∈ H.inducedEdges U' then (α ^ 2 * γ) ^ k else 1) *
          (if e ∈ H.cutEdges U' then α ^ k else 1) := by
        intro e _
        by_cases hi : e ∈ H.inducedEdges U'
        · have hnc : e ∉ H.cutEdges U' :=
            Finset.disjoint_left.mp (H.disjoint_inducedEdges_cutEdges U') hi
          simp [hi, hnc]
        · simp [hi]
      rw [Finset.prod_congr rfl hsplit, Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_ite,
        Finset.prod_const_one, Finset.prod_const_one, mul_one, mul_one,
        show H.F.filter (· ∈ H.inducedEdges U') = H.inducedEdges U' from
          Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr (H.inducedEdges_subset U')),
        show H.F.filter (· ∈ H.cutEdges U') = H.cutEdges U' from
          Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr (H.cutEdges_subset U')),
        Finset.prod_const, Finset.prod_const,
        show ((α ^ 2 * γ) ^ k) ^ (H.inducedEdges U').card * (α ^ k) ^ (H.cutEdges U').card =
          α ^ (k * (2 * (H.inducedEdges U').card + (H.cutEdges U').card)) *
            γ ^ (k * (H.inducedEdges U').card) by
          rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
            mul_right_comm, ← pow_add,
            show 2 * (k * (H.inducedEdges U').card) + k * (H.cutEdges U').card =
              k * (2 * (H.inducedEdges U').card + (H.cutEdges U').card) by ring]]
    have hod_prod : ∏ v ∈ odSet, fac v =
        α ^ (∑ w ∈ U', ((Δ - H.deg w) * k + l)) := by
      have hdisj_b : (Finset.range ws.length : Set ℕ).PairwiseDisjoint
          (fun b ↦ (Finset.range ((Δ - H.deg (ws.getD b 0)) * k + l)).image
            fun t ↦ 2 * (b * stride + t) + 1) := by
        intro b₁ _ b₂ _ hne
        refine Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ ?_
        obtain ⟨t₁, ht₁, rfl⟩ := Finset.mem_image.mp hv₁
        obtain ⟨t₂, ht₂, heq⟩ := Finset.mem_image.mp hv₂
        have ht₁' : t₁ < stride := lt_of_lt_of_le (Finset.mem_range.mp ht₁)
          (Nat.add_le_add_right (Nat.mul_le_mul_right k (Nat.sub_le Δ _)) l)
        have ht₂' : t₂ < stride := lt_of_lt_of_le (Finset.mem_range.mp ht₂)
          (Nat.add_le_add_right (Nat.mul_le_mul_right k (Nat.sub_le Δ _)) l)
        exact hne (hmul_inj ht₁' ht₂' (Nat.mul_left_cancel two_pos (Nat.succ.inj heq.symm))).1
      rw [Finset.prod_biUnion hdisj_b]
      have hfac_od : ∀ b ∈ Finset.range ws.length,
          (∏ v ∈ (Finset.range ((Δ - H.deg (ws.getD b 0)) * k + l)).image
            (fun t ↦ 2 * (b * stride + t) + 1), fac v) =
          if ws.getD b 0 ∈ U' then α ^ ((Δ - H.deg (ws.getD b 0)) * k + l) else 1 := by
        intro b hb
        have hb' : b < ws.length := Finset.mem_range.mp hb
        rw [List.getD_eq_getElem _ _ hb',
          Finset.prod_image fun t₁ _ t₂ _ h ↦ by omega]
        set w := ws[b]
        have hsingle : ∀ t ∈ Finset.range ((Δ - H.deg w) * k + l),
            fac (2 * (b * stride + t) + 1) = if w ∈ U' then α else 1 := by
          intro t ht
          have ht' := Finset.mem_range.mp ht
          set v := 2 * (b * stride + t) + 1
          by_cases hw : w ∈ U'
          · have hfilt : (G.E.filter fun e ↦ e.1 ∈ U' ∧ e.2 = v) = {(w, v)} := by
              ext ⟨u, v'⟩
              simp only [Finset.mem_filter, Finset.mem_singleton, Prod.mk.injEq]
              constructor
              · rintro ⟨hmem, _, rfl⟩; exact ⟨(hGE_od hb' ht').mp hmem, rfl⟩
              · rintro ⟨rfl, rfl⟩; exact ⟨(hGE_od hb' ht').mpr rfl, hw, rfl⟩
            simp only [fac, hfilt, Finset.card_singleton, pow_one, hw, ↓reduceIte, α]
            ring
          · have hfilt : (G.E.filter fun e ↦ e.1 ∈ U' ∧ e.2 = v) = ∅ := by
              ext ⟨u, v'⟩
              simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
              rintro ⟨hmem, hu, rfl⟩
              have huw : u = w := (hGE_od hb' ht').mp hmem
              exact hw (huw ▸ hu)
            simp [fac, hfilt, hw]
        rw [Finset.prod_congr rfl hsingle, Finset.prod_const, Finset.card_range]
        split_ifs <;> simp
      rw [Finset.prod_congr rfl hfac_od]
      have hreindex :
          ∏ b ∈ Finset.range ws.length,
            (if ws.getD b 0 ∈ U' then α ^ ((Δ - H.deg (ws.getD b 0)) * k + l) else 1) =
          ∏ w ∈ H.W, (if w ∈ U' then α ^ ((Δ - H.deg w) * k + l) else 1) := by
        refine Finset.prod_bij (fun b _ ↦ ws.getD b 0)
          (fun b hb ↦ by
            have hb' := Finset.mem_range.mp hb
            rw [List.getD_eq_getElem _ _ hb']
            exact (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hb'))
          (fun b₁ h₁ b₂ h₂ heq ↦ by
            have h₁' := Finset.mem_range.mp h₁
            have h₂' := Finset.mem_range.mp h₂
            rw [List.getD_eq_getElem _ _ h₁', List.getD_eq_getElem _ _ h₂'] at heq
            exact ((H.W.sort_nodup (· ≤ ·)).getElem_inj_iff).mp heq)
          (fun w hw ↦ by
            obtain ⟨b, hb, rfl⟩ := List.getElem_of_mem ((Finset.mem_sort (· ≤ ·)).mpr hw)
            exact ⟨b, Finset.mem_range.mpr hb, List.getD_eq_getElem _ _ hb⟩)
          (fun _ _ ↦ rfl)
      rw [hreindex, Finset.prod_ite, Finset.prod_const_one, mul_one,
        Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hU'sub, Finset.prod_pow_eq_pow_sum]
    rw [hev_prod, hod_prod, ← H.sum_deg_eq U']
    have hexp : k * (∑ w ∈ U', H.deg w) + (∑ w ∈ U', ((Δ - H.deg w) * k + l)) =
        Δ * k * U'.card + l * U'.card := by
      have hpoint : ∑ w ∈ U', (H.deg w * k + ((Δ - H.deg w) * k + l)) =
          ∑ _w ∈ U', (Δ * k + l) := by
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        have hle : H.deg w ≤ Δ := H.deg_le_card w
        rw [← Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le hle]
      rw [Finset.mul_sum]
      calc (∑ w ∈ U', k * H.deg w) + (∑ w ∈ U', ((Δ - H.deg w) * k + l))
          = ∑ w ∈ U', (H.deg w * k + ((Δ - H.deg w) * k + l)) := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun w _ ↦ by rw [Nat.mul_comm k]
        _ = U'.card * (Δ * k + l) := by rw [hpoint, Finset.sum_const, smul_eq_mul]
        _ = Δ * k * U'.card + l * U'.card := by ring
    rw [mul_right_comm, ← pow_add, hexp, pow_add,
      show α ^ (Δ * k * U'.card) = (α ^ (Δ * k)) ^ U'.card by rw [pow_mul],
      show α ^ (l * U'.card) = (α ^ l) ^ U'.card by rw [pow_mul],
      show γ ^ (k * (H.inducedEdges U').card) = (γ ^ k) ^ (H.inducedEdges U').card by rw [pow_mul]]
  have hrw : ∑ U' ∈ H.W.powerset,
      lam ^ U'.card * (1 - lam) ^ (H.W.card - U'.card) *
        (∏ v ∈ G.V, (1 - nu + nu * (1 - mu) ^ (G.E.filter fun e ↦ e.1 ∈ U' ∧ e.2 = v).card)) =
      ∑ U' ∈ H.W.powerset,
        lam ^ U'.card * (1 - lam) ^ (Δ - U'.card) * (α ^ (Δ * k)) ^ U'.card *
          (α ^ l) ^ U'.card * (γ ^ k) ^ (H.inducedEdges U').card := by
    refine Finset.sum_congr rfl fun U' hU' ↦ ?_
    rw [hprod_eq U' hU']
    ring
  rw [hrw, H.sum_powerset_by_card_inducedEdges
    (fun i j ↦ lam ^ i * (1 - lam) ^ (Δ - i) * (α ^ (Δ * k)) ^ i * (α ^ l) ^ i * (γ ^ k) ^ j)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma poly_of_coeffs_spec (cs : ℕ → ℚ) (d : ℕ) :
    let P : ℚ[X] := ∑ i ∈ Finset.range (d + 1), C (cs i) * X ^ i
    P.natDegree ≤ d ∧ (∀ c ≤ d, P.coeff c = cs c) ∧
      (∀ x : ℚ, P.eval x = ∑ i ∈ Finset.range (d + 1), cs i * x ^ i) := by
  intro P
  refine ⟨?_, fun c hc ↦ ?_, fun x ↦ ?_⟩
  · refine natDegree_sum_le_of_forall_le _ _ fun i hi ↦ ?_
    have hi' : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    exact (natDegree_C_mul_X_pow_le (cs i) i).trans hi'
  · have hcsum : ∀ (s : Finset ℕ),
        (∑ i ∈ s, C (cs i) * X ^ i : ℚ[X]).coeff c =
          ∑ i ∈ s, (C (cs i) * X ^ i : ℚ[X]).coeff c := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, coeff_add, ih]
    rw [hcsum, Finset.sum_eq_single c
      (fun i _ hi ↦ by
        rw [coeff_C_mul, coeff_X_pow]; split_ifs with h
        · exact absurd h.symm hi
        · exact mul_zero _)
      (fun hnot ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hc)) hnot),
      coeff_C_mul, coeff_X_pow]
    simp
  · have hesum : ∀ (s : Finset ℕ),
        (∑ i ∈ s, C (cs i) * X ^ i : ℚ[X]).eval x = ∑ i ∈ s, cs i * x ^ i := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, eval_add, ih]; simp
    exact hesum (Finset.range (d + 1))

/-- Non-adaptive polynomial-time batch reduction from `SharpTwoSAT` to `pp2dnfProb lam mu nu` for
all rational parameters `0 < lam < 1`, `0 < nu < 1`, and `0 < mu ≤ 1`. -/
theorem batchReducible_sharpTwoSAT_pp2dnfProb {lam mu nu : ℚ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (hnu0 : 0 < nu) (hnu1 : nu < 1)
    (hmu0 : 0 < mu) (hmu1 : mu ≤ 1) :
    PolyTimeBatchReducible encCNF encNat encBipartiteGraph encRat ratBitSize
      SharpTwoSAT (pp2dnfProb lam mu nu) := by
  let α : ℚ := 1 - nu * mu
  let γ : ℚ := (1 - nu + nu * (1 - mu) ^ 2) / α ^ 2
  have hα0 : 0 < α := by
    have : nu * mu ≤ nu * 1 := mul_le_mul_of_nonneg_left hmu1 hnu0.le
    dsimp [α]; linarith
  have hα1 : α < 1 := by
    have : 0 < nu * mu := mul_pos hnu0 hmu0
    dsimp [α]; linarith
  have hγ1 : 1 < γ := by
    have hdiff : (1 - nu + nu * (1 - mu) ^ 2) - α ^ 2 = nu * (1 - nu) * mu ^ 2 := by
      dsimp [α]; ring
    have hpos : 0 < nu * (1 - nu) * mu ^ 2 := by
      have : 0 < 1 - nu := by linarith
      positivity
    dsimp [γ]
    rw [one_lt_div (sq_pos_of_pos hα0)]
    linarith
  let queries (φ : CNF ℕ) : List BipartiteGraph :=
    if twoCNFGuard φ then
      let H := twoCNFGraph φ
      (List.range (H.F.card + 1)).flatMap fun s ↦
        (List.range (H.W.card + 1)).map fun t ↦ pp2dnfGadget H (s + 1) (t + 1)
    else []
  let Cden : ℕ := lam.den.size + mu.den.size + nu.den.size + 3
  let bound (φ : CNF ℕ) : ℕ :=
    let H := twoCNFGraph φ
    let K := H.F.card + 1
    let L := H.W.card + 1
    Cden * (H.W.card + 2 * H.F.card * K + H.W.card * (H.W.card * K + L) + 1)
  let combine (p : CNF ℕ × List ℚ) : ℕ :=
    let φ := p.1
    let ans := p.2
    if twoCNFGuard φ then
      let H := twoCNFGraph φ
      let Δ := H.W.card
      let m := H.F.card
      let n := φ.distinctVars.length
      let xsα := geomRatNodes α Δ
      let xsγ := geomRatNodes γ m
      let zs : List ℚ := (List.range (m + 1)).map fun s ↦
        let k := s + 1
        let row := (ans.drop (s * (Δ + 1))).take (Δ + 1)
        let ys := row.map fun r ↦ 1 - r
        let cn := (lagrangeInterpCoeffs xsα ys).getD n 0
        let scale := lam ^ n * (1 - lam) ^ (Δ - n) * α ^ (Δ * k * n)
        cn / scale
      ratRoundNat ((lagrangeInterpCoeffs xsγ zs).getD 0 0)
    else 0
  have hH_pt : ComputableInPolyTime twoCNFGraph encCNF encFinSimpleGraph :=
    computableInPolyTime_twoCNFGraph
  have hΔ_pt := computableInPolyTime_graphCardW.comp hH_pt
  have hm_pt := computableInPolyTime_graphCardF.comp hH_pt
  have hqueries : ComputableInPolyTime queries encCNF (encList encBipartiteGraph) := by
    let stepT (p : CNF ℕ × ℕ) (t : ℕ) : BipartiteGraph :=
      pp2dnfGadget (twoCNFGraph p.1) (p.2 + 1) (t + 1)
    have hstepT : ComputableInPolyTime (fun q : (CNF ℕ × ℕ) × ℕ ↦ stepT q.1 q.2)
        (encPair (encPair encCNF encUnary) encUnary) encBipartiteGraph := by
      have hps := ComputableInPolyTime.fst (encPair encCNF encUnary) encUnary
      have ht := ComputableInPolyTime.snd (encPair encCNF encUnary) encUnary
      have hφ := (ComputableInPolyTime.fst encCNF encUnary).comp hps
      have hs := (ComputableInPolyTime.snd encCNF encUnary).comp hps
      have hs1 := ComputableInPolyTime.unary_add' hs (ComputableInPolyTime.const 1)
      have ht1 := ComputableInPolyTime.unary_add' ht (ComputableInPolyTime.const 1)
      exact (computableInPolyTime_pp2dnfGadget.comp
        ((hH_pt.comp hφ).prod (hs1.prod ht1))).of_enc_eq fun _ ↦ rfl
    let rowFn (φ : CNF ℕ) (s : ℕ) : List BipartiteGraph :=
      (List.range ((twoCNFGraph φ).W.card + 1)).map (stepT (φ, s))
    have hrowFn : ComputableInPolyTime (fun p : CNF ℕ × ℕ ↦ rowFn p.1 p.2)
        (encPair encCNF encUnary) (encList encBipartiteGraph) := by
      have hrT : ComputableInPolyTime
          (fun p : CNF ℕ × ℕ ↦ List.range ((twoCNFGraph p.1).W.card + 1))
          (encPair encCNF encUnary) (encList encUnary) :=
        (ComputableInPolyTime.range.comp
          (ComputableInPolyTime.unary_add'
            (hΔ_pt.comp (ComputableInPolyTime.fst encCNF encUnary))
            (ComputableInPolyTime.const 1))).of_enc_eq fun _ ↦ rfl
      exact ComputableInPolyTime.mapWithInput (f := stepT) hrT hstepT
    have hrS : ComputableInPolyTime (fun φ : CNF ℕ ↦ List.range ((twoCNFGraph φ).F.card + 1))
        encCNF (encList encUnary) :=
      (ComputableInPolyTime.range.comp
        (ComputableInPolyTime.unary_add' hm_pt (ComputableInPolyTime.const 1))).of_enc_eq
        fun _ ↦ rfl
    have hthen : ComputableInPolyTime
        (fun φ : CNF ℕ ↦ (List.range ((twoCNFGraph φ).F.card + 1)).flatMap (rowFn φ))
        encCNF (encList encBipartiteGraph) :=
      ((ComputableInPolyTime.flatten encBipartiteGraph).comp
        (ComputableInPolyTime.mapWithInput (f := rowFn) hrS hrowFn)).of_enc_eq
        fun _ ↦ by simp [List.flatMap_def]
    exact (computableInPolyTime_twoCNFGuard.ite' hthen
      (ComputableInPolyTime.const [])).of_enc_eq fun _ ↦ rfl
  have hbound : ComputableInPolyTime bound encCNF encUnary := by
    have addU {f g : CNF ℕ → ℕ} (hf : ComputableInPolyTime f encCNF encUnary)
        (hg : ComputableInPolyTime g encCNF encUnary) :
        ComputableInPolyTime (fun x ↦ f x + g x) encCNF encUnary :=
      ComputableInPolyTime.unary_add.comp (hf.prod hg)
    have mulU {f g : CNF ℕ → ℕ} (hf : ComputableInPolyTime f encCNF encUnary)
        (hg : ComputableInPolyTime g encCNF encUnary) :
        ComputableInPolyTime (fun x ↦ f x * g x) encCNF encUnary :=
      ComputableInPolyTime.unary_mul.comp (hf.prod hg)
    have hK := addU hm_pt (ComputableInPolyTime.const 1)
    have hL := addU hΔ_pt (ComputableInPolyTime.const 1)
    exact mulU (ComputableInPolyTime.const Cden)
      (addU (addU (addU hΔ_pt (mulU (mulU (ComputableInPolyTime.const 2) hm_pt) hK))
        (mulU hΔ_pt (addU (mulU hΔ_pt hK) hL))) (ComputableInPolyTime.const 1))
  have hcombine : ComputableInPolyTime combine (encPair encCNF (encList encRat)) encNat := by
    have hφ := ComputableInPolyTime.fst encCNF (encList encRat)
    have hans := ComputableInPolyTime.snd encCNF (encList encRat)
    refine (computableInPolyTime_twoCNFGuard.comp hφ).ite' ?_ (ComputableInPolyTime.const 0)
    have hΔ := hΔ_pt.comp hφ
    have hm := hm_pt.comp hφ
    have hn : ComputableInPolyTime (fun p : CNF ℕ × List ℚ ↦ p.1.distinctVars.length)
        (encPair encCNF (encList encRat)) encUnary :=
      ((ComputableInPolyTime.length encNat).comp SAT.computableInPolyTime_distinctVars).comp hφ
    have hxsα := (computableInPolyTime_geomRatNodes α).comp hΔ
    have hxsγ := (computableInPolyTime_geomRatNodes γ).comp hm
    have hm1 := ComputableInPolyTime.unary_add.comp (hm.prod (ComputableInPolyTime.const 1))
    let zStep (p : CNF ℕ × List ℚ) (s : ℕ) : ℚ :=
      let Δ := (twoCNFGraph p.1).W.card
      let n := p.1.distinctVars.length
      let ys := ((p.2.drop (s * (Δ + 1))).take (Δ + 1)).map fun r ↦ 1 - r
      (lagrangeInterpCoeffs (geomRatNodes α Δ) ys).getD n 0 /
        (lam ^ n * (1 - lam) ^ (Δ - n) * α ^ (Δ * (s + 1) * n))
    have hzs : ComputableInPolyTime
        (fun p : CNF ℕ × List ℚ ↦ (List.range ((twoCNFGraph p.1).F.card + 1)).map (zStep p))
        (encPair encCNF (encList encRat)) (encList encRat) := by
      have hrM : ComputableInPolyTime
          (fun p : CNF ℕ × List ℚ ↦ List.range ((twoCNFGraph p.1).F.card + 1))
          (encPair encCNF (encList encRat)) (encList encUnary) :=
        (ComputableInPolyTime.range.comp hm1).of_enc_eq fun _ ↦ rfl
      refine ComputableInPolyTime.mapWithInput (f := zStep) hrM ?_
      have hp := ComputableInPolyTime.fst (encPair encCNF (encList encRat)) encUnary
      have hs := ComputableInPolyTime.snd (encPair encCNF (encList encRat)) encUnary
      have hΔp := hΔ.comp hp
      have hnp := hn.comp hp
      have hΔ1 := ComputableInPolyTime.unary_add' hΔp (ComputableInPolyTime.const 1)
      have hoff := ComputableInPolyTime.unary_mul' hs hΔ1
      have hrow := ComputableInPolyTime.listTakeWithInput
        (ComputableInPolyTime.listDropWithInput (hans.comp hp) hoff) hΔ1
      have hys := ComputableInPolyTime.mapWithInput (f := fun _ r ↦ (1 : ℚ) - r) hrow <|
        ComputableInPolyTime.rat_sub' (ComputableInPolyTime.const 1)
          (ComputableInPolyTime.snd (encPair (encPair encCNF (encList encRat)) encUnary) encRat)
      have hint := computableInPolyTime_lagrangeInterpCoeffs.comp ((hxsα.comp hp).prod hys)
      have hcn := ComputableInPolyTime.listGetDWithInput hint hnp (0 : ℚ)
      have hs1 := ComputableInPolyTime.unary_add' hs (ComputableInPolyTime.const 1)
      have hexp := ComputableInPolyTime.unary_mul' (ComputableInPolyTime.unary_mul' hΔp hs1) hnp
      have hsc1 := ComputableInPolyTime.rat_pow' (ComputableInPolyTime.const lam) hnp
      have hsc2 := ComputableInPolyTime.rat_pow' (ComputableInPolyTime.const (1 - lam))
        (ComputableInPolyTime.unary_sub' hΔp hnp)
      have hsc3 := ComputableInPolyTime.rat_pow' (ComputableInPolyTime.const α) hexp
      have hsc := ComputableInPolyTime.rat_mul' (ComputableInPolyTime.rat_mul' hsc1 hsc2) hsc3
      exact (ComputableInPolyTime.rat_div' hcn hsc).of_enc_eq fun _ ↦ rfl
    have houter := computableInPolyTime_lagrangeInterpCoeffs.comp (hxsγ.prod hzs)
    exact (computableInPolyTime_ratRoundNat.comp
      (ComputableInPolyTime.listGetDWithInput houter (ComputableInPolyTime.const 0)
        (0 : ℚ))).of_enc_eq fun _ ↦ rfl
  refine ⟨queries, bound, combine, hqueries, hbound, hcombine, fun φ G hG ↦ ?_, fun φ ↦ ?_⟩
  · dsimp only [queries] at hG
    split_ifs at hG with hg
    · set H := twoCNFGraph φ
      simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hG
      obtain ⟨s, hs, t, ht, rfl⟩ := hG
      obtain ⟨hcU, hcV, hcE⟩ := card_pp2dnfGadget_le H (s + 1) (t + 1)
      have hk_le : s + 1 ≤ H.F.card + 1 := hs
      have hl_le : t + 1 ≤ H.W.card + 1 := ht
      have hV_le : (pp2dnfGadget H (s + 1) (t + 1)).V.card ≤
          H.F.card * (H.F.card + 1) + H.W.card * (H.W.card * (H.F.card + 1) + (H.W.card + 1)) :=
        hcV.trans (Nat.add_le_add (Nat.mul_le_mul_left _ hk_le)
          (Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left _ hk_le) hl_le)))
      have hE_le : (pp2dnfGadget H (s + 1) (t + 1)).E.card ≤
          2 * H.F.card * (H.F.card + 1) +
            H.W.card * (H.W.card * (H.F.card + 1) + (H.W.card + 1)) :=
        hcE.trans (Nat.add_le_add (Nat.mul_le_mul_left _ hk_le)
          (Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left _ hk_le) hl_le)))
      have hbits := ratBitSize_pp2dnfProb_le hlam0.le hlam1.le hmu0.le hmu1 hnu0.le hnu1.le
        (pp2dnfGadget H (s + 1) (t + 1))
      dsimp only [bound, Cden]
      set M := H.W.card + 2 * H.F.card * (H.F.card + 1) +
        H.W.card * (H.W.card * (H.F.card + 1) + (H.W.card + 1)) + 1
      have hUM : (pp2dnfGadget H (s + 1) (t + 1)).U.card ≤ M := by rw [hcU]; dsimp [M]; omega
      have hVM : (pp2dnfGadget H (s + 1) (t + 1)).V.card ≤ M := hV_le.trans (by
        have h2F : H.F.card * (H.F.card + 1) ≤ 2 * H.F.card * (H.F.card + 1) := by
          rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ two_pos
        dsimp only [M]; omega)
      have hEM : (pp2dnfGadget H (s + 1) (t + 1)).E.card ≤ M :=
        hE_le.trans (by dsimp only [M]; omega)
      have h1M : 1 ≤ M := by dsimp only [M]; omega
      calc ratBitSize (pp2dnfProb lam mu nu (pp2dnfGadget H (s + 1) (t + 1)))
          ≤ lam.den.size * M + mu.den.size * M + nu.den.size * M + 3 * M :=
            hbits.trans (Nat.add_le_add
              (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ hUM)
                (Nat.mul_le_mul_left _ hEM)) (Nat.mul_le_mul_left _ hVM))
              (by simpa using Nat.mul_le_mul_left 3 h1M))
        _ = (lam.den.size + mu.den.size + nu.den.size + 3) * M := by ring
    · simp at hG
  · by_cases hg : twoCNFGuard φ = true
    · simp only [combine, queries, hg, ↓reduceIte]
      set H := twoCNFGraph φ
      set Δ := H.W.card
      set m := H.F.card
      set n := φ.numVars
      have hn_len : φ.distinctVars.length = n := CNF.length_distinctVars φ
      have hn_le : n ≤ Δ := numVars_le_card_twoCNFGraph hg
      rw [hn_len, sharpTwoSAT_eq_inducedEdgeCount hg]
      let Qn : ℚ[X] := ∑ j ∈ Finset.range (m + 1), C (H.inducedEdgeCount n j : ℚ) * X ^ j
      obtain ⟨hQdeg, hQcoeff, hQeval⟩ :=
        poly_of_coeffs_spec (fun j ↦ (H.inducedEdgeCount n j : ℚ)) m
      have hslice : ∀ (s : ℕ), s < m + 1 →
          ((((List.range (m + 1)).flatMap fun s' ↦
              (List.range (Δ + 1)).map fun t ↦ pp2dnfGadget H (s' + 1) (t + 1)).map
                (pp2dnfProb lam mu nu)).drop (s * (Δ + 1))).take (Δ + 1) =
          (List.range (Δ + 1)).map fun t ↦ pp2dnfProb lam mu nu (pp2dnfGadget H (s + 1) (t +
            1)) := by
        intro s hs
        rw [List.map_flatMap]
        have hfix : ∀ (xs : List ℕ) (f : ℕ → List ℚ),
            (∀ x ∈ xs, (f x).length = Δ + 1) → ∀ j (hj : j < xs.length),
            ((xs.flatMap f).drop (j * (Δ + 1))).take (Δ + 1) = f xs[j] := by
          intro xs
          induction xs with
          | nil => intro _ _ j hj; simp at hj
          | cons x xs ih =>
            intro f hf j hj
            cases j with
            | zero => simpa using List.take_left' (hf x List.mem_cons_self)
            | succ j =>
              rw [List.flatMap_cons, show (j + 1) * (Δ + 1) = (Δ + 1) + j * (Δ + 1) by ring,
                ← List.drop_drop, List.drop_left' (hf x List.mem_cons_self),
                List.getElem_cons_succ]
              exact ih f (fun y hy ↦ hf y (List.mem_cons_of_mem x hy)) j
                (Nat.lt_of_succ_lt_succ hj)
        have hstep := hfix (List.range (m + 1))
          (fun s' ↦ (List.range (Δ + 1)).map fun t ↦ pp2dnfProb lam mu nu (pp2dnfGadget H (s' +
            1) (t + 1)))
          (fun _ _ ↦ by rw [List.length_map, List.length_range])
          s (by rwa [List.length_range])
        simp only [List.map_map, List.getElem_range] at hstep ⊢
        exact hstep
      have hzs_eq :
          ((List.range (m + 1)).map fun s ↦
            let row := ((((List.range (m + 1)).flatMap fun s' ↦
              (List.range (Δ + 1)).map fun t ↦ pp2dnfGadget H (s' + 1) (t + 1)).map
                (pp2dnfProb lam mu nu)).drop (s * (Δ + 1))).take (Δ + 1)
            (lagrangeInterpCoeffs (geomRatNodes α Δ) (row.map fun r ↦ 1 - r)).getD n 0 /
              (lam ^ n * (1 - lam) ^ (Δ - n) * α ^ (Δ * (s + 1) * n))) =
          (geomRatNodes γ m).map Qn.eval := by
        rw [show geomRatNodes γ m = (List.range (m + 1)).map (fun k ↦ γ ^ (k + 1)) from rfl,
          List.map_map]
        refine List.map_congr_left fun s hs ↦ ?_
        have hs' : s < m + 1 := List.mem_range.mp hs
        set k := s + 1
        let c (i : ℕ) : ℚ := lam ^ i * (1 - lam) ^ (Δ - i) * (α ^ (Δ * k)) ^ i *
          ∑ j ∈ Finset.range (m + 1), (H.inducedEdgeCount i j : ℚ) * (γ ^ k) ^ j
        let Pk : ℚ[X] := ∑ i ∈ Finset.range (Δ + 1), C (c i) * X ^ i
        obtain ⟨hPdeg, hPcoeff, hPeval⟩ := poly_of_coeffs_spec c Δ
        rw [hslice s hs']; dsimp only; rw [List.map_map]
        have hys_eq : ((List.range (Δ + 1)).map
            ((fun r ↦ 1 - r) ∘ fun t ↦ pp2dnfProb lam mu nu (pp2dnfGadget H k (t + 1)))) =
            (geomRatNodes α Δ).map Pk.eval := by
          rw [show geomRatNodes α Δ = (List.range (Δ + 1)).map (fun k ↦ α ^ (k + 1)) from rfl,
            List.map_map]
          refine List.map_congr_left fun t _ ↦ ?_
          simp only [Function.comp_apply, Pk, hPeval, c]
          exact one_sub_pp2dnfProb_gadget hnu0 hnu1 hmu1 H k (t + 1)
        rw [hys_eq, getD_lagrangeInterpCoeffs_geomRatNodes hα0 hα1.ne Pk hPdeg hn_le,
          hPcoeff n hn_le]
        have hscale_ne : lam ^ n * (1 - lam) ^ (Δ - n) * α ^ (Δ * k * n) ≠ 0 := by
          have : 0 < 1 - lam := by linarith
          positivity
        simp only [c, ← pow_mul, Qn, hQeval, Function.comp_apply]
        exact mul_div_cancel_left₀ _ hscale_ne
      rw [hzs_eq, getD_lagrangeInterpCoeffs_geomRatNodes (by linarith) hγ1.ne' Qn hQdeg
        (Nat.zero_le m), hQcoeff 0 (Nat.zero_le m)]
      exact ratRoundNat_eq_of_abs_sub_lt_half (by dsimp only [H, n]; norm_num)
    · have hgf : twoCNFGuard φ = false := Bool.eq_false_iff.mpr hg
      simp [combine, hgf, sharpTwoSAT_eq_zero_of_guard_false hgf]

/-- **Proposition 2.2** (`\label{prp:2dnfhard}`, `prelim.tex:146–148`): `λ,μ,ν-#PP2DNF` is
`#P`-hard under polynomial-time rational counting Turing reductions for all rational parameters
`0 < λ < 1`, `0 < ν < 1`, and `0 < μ ≤ 1`. Proved under standard Lean axioms. -/
theorem pp2dnfProb_sharpPHard {lam mu nu : ℚ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (hnu0 : 0 < nu) (hnu1 : nu < 1)
    (hmu0 : 0 < mu) (hmu1 : mu ≤ 1) :
    RatCountingTuringHard encBipartiteGraph (pp2dnfProb lam mu nu) :=
  ratCountingTuringHard_of_batch_sharpTwoSAT
    (batchReducible_sharpTwoSAT_pp2dnfProb hlam0 hlam1 hnu0 hnu1 hmu0 hmu1)

end Papers.arxiv_2209_11177
