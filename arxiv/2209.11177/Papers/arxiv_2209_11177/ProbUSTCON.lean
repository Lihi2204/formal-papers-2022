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

public import Papers.arxiv_2209_11177.HardPP2DNF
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
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Vertex-Edge-Probabilistic `U-ST-CON` and `#P`-Hardness of `1,η-U-ST-CON`

Formalizes Definition 2.3 (`prelim.tex:190–195`) and Proposition 2.6 (`\label{prp:hard1q}`,
`ustcon.tex:18–25`, Provan–Ball 1983) of Antoine Amarilli, *"Uniform Reliability for Unbounded
Homomorphism-Closed Graph Queries"* (`arXiv:2209.11177`), proved from `SharpTwoSAT` under standard
Lean axioms with zero external axioms or megatheorems:

* **Definition 2.3** (`ProbUSTCONInput`, `encProbUSTCON`, `decoderProbUSTCON`, `graphAdj`,
  `graphConn`, `IsSimplePath`, `graphConn_iff_exists_simplePath`, `ustconProb`): finite undirected
  graphs `G = (V, E)` with distinct terminals `r, s ∈ V` and exact rational probability that `r`
  and `s` are connected in a random `(V', E') ⊆ (V, E)` with independent vertex probability `φ` and
  edge probability `η`.
* Series-parallel length-2 path subdivision (`subdivideMulti`, `ustconProb_subdivideMulti`),
  reused both for Proposition 2.6 (`1,η-U-ST-CON`) and for Proposition 2.5 (edge saturation).
* **Proposition 2.6** (`batchReducible_sharpTwoSAT_ustconProb_one`, `ustconProb_one_sharpPHard`):
  for every rational `0 < η < 1`, `1,η-U-ST-CON` is `#P`-hard under `RatCountingTuringHard`, proved
  via iterated univariate rational Lagrange interpolation in `(δ^a, δ^b, δ^k)` (`δ = 1 - η^2`).
-/

public section

namespace Papers.arxiv_2209_11177

open PaperLib PaperLib.Computability
open Cslib.Complexity Cslib.Logic.PL Polynomial Turing.MultiTapeTM

/-! ### Definition 2.3: `φ,η-U-ST-CON` (`prelim.tex:190–195`) -/

/-- Input `(G, r, s)` to `φ,η-U-ST-CON`: a finite simple undirected graph `G = (V, E)` together
with two distinct source and sink vertices `r, s ∈ V` (`prelim.tex:190–195`). -/
@[ext]
structure ProbUSTCONInput where
  /-- Underlying simple undirected graph `G = (V, E)`. -/
  G : FinSimpleGraph
  /-- Source vertex `r ∈ V`. -/
  r : ℕ
  /-- Sink vertex `s ∈ V`. -/
  s : ℕ
  /-- Source membership `r ∈ V`. -/
  r_mem : r ∈ G.W
  /-- Sink membership `s ∈ V`. -/
  s_mem : s ∈ G.W
  /-- Distinctness `r ≠ s`. -/
  rs_ne : r ≠ s
  deriving DecidableEq

/-- Canonical binary encoding of `ProbUSTCONInput` as `(G, (r, s))`. -/
@[expose]
def encProbUSTCON : ProbUSTCONInput ↪ List Bool where
  toFun X := encPair encFinSimpleGraph (encPair encNat encNat) (X.G, (X.r, X.s))
  inj' X₁ X₂ h := by
    have hp := (encPair encFinSimpleGraph (encPair encNat encNat)).injective h
    have hr := congrArg (Prod.fst ∘ Prod.snd) hp
    have hs := congrArg (Prod.snd ∘ Prod.snd) hp
    exact ProbUSTCONInput.ext (congrArg Prod.fst hp) hr hs

/-- Total constructor building a valid `ProbUSTCONInput` from `(H, r, s)` (falling back to the
edgeless two-vertex instance `({0, 1}, ∅, 0, 1)` on malformed inputs). -/
@[expose]
def mkProbUSTCON (H : FinSimpleGraph) (r s : ℕ) : ProbUSTCONInput :=
  if h : r ∈ H.W ∧ s ∈ H.W ∧ r ≠ s then
    ⟨H, r, s, h.1, h.2.1, h.2.2⟩
  else
    ⟨⟨{0, 1}, ∅, by simp⟩, 0, 1, by simp, by simp, by omega⟩

/-- `mkProbUSTCON` is computable in polynomial time. -/
theorem computableInPolyTime_mkProbUSTCON :
    ComputableInPolyTime (fun p : FinSimpleGraph × (ℕ × ℕ) ↦ mkProbUSTCON p.1 p.2.1 p.2.2)
      (encPair encFinSimpleGraph (encPair encNat encNat)) encProbUSTCON := by
  have hH := ComputableInPolyTime.fst encFinSimpleGraph (encPair encNat encNat)
  have hrs := ComputableInPolyTime.snd encFinSimpleGraph (encPair encNat encNat)
  have hr := (ComputableInPolyTime.fst encNat encNat).comp hrs
  have hs := (ComputableInPolyTime.snd encNat encNat).comp hrs
  have hws := computableInPolyTime_graphVertices.comp hH
  have hrm := computableInPolyTime_memNatList.comp (hr.prod hws)
  have hsm := computableInPolyTime_memNatList.comp (hs.prod hws)
  have hne := ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.decide_eq' hr hs)
  have hok := ComputableInPolyTime.bool_and' hrm (ComputableInPolyTime.bool_and' hsm hne)
  let defInst : ProbUSTCONInput := ⟨⟨{0, 1}, ∅, by simp⟩, 0, 1, by simp, by simp, by omega⟩
  refine (hok.ite' ComputableInPolyTime.id'
    (ComputableInPolyTime.const (defInst.G, (defInst.r, defInst.s)))).of_enc_eq fun ⟨H, r, s⟩ ↦ ?_
  by_cases h : r ∈ H.W ∧ s ∈ H.W ∧ r ≠ s
  · simp [mkProbUSTCON, h, encProbUSTCON]
  · have hok_f : (decide (r ∈ H.W.sort (· ≤ ·)) &&
        (decide (s ∈ H.W.sort (· ≤ ·)) && !decide (r = s))) = false := by
      simp only [Finset.mem_sort, Bool.and_eq_false_imp, Bool.not_eq_false', decide_eq_true_eq]
      tauto
    simp [mkProbUSTCON, h, encProbUSTCON, defInst]

/-- Polynomial-time decoder for `encProbUSTCON`. -/
private def decProbRaw : Decoder
    (encPair (encPair (encList encNat) (encList (encPair encNat encNat)))
      (encPair encNat encNat)) :=
  Decoder.pair (Decoder.pair (Decoder.list Decoder.nat)
    (Decoder.list (Decoder.pair Decoder.nat Decoder.nat)))
    (Decoder.pair Decoder.nat Decoder.nat)

private theorem computableInPolyTime_decProbUSTCON :
    ComputableInPolyTime
      (fun w ↦
        let p := decProbRaw.decode w
        mkProbUSTCON (mkFinSimpleGraph p.1.1 p.1.2) p.2.1 p.2.2)
      encBits encProbUSTCON := by
  let encP1 := encPair (encList encNat) (encList (encPair encNat encNat))
  let encP2 := encPair encNat encNat
  have hmk1 := computableInPolyTime_mkFinSimpleGraph.comp (ComputableInPolyTime.fst encP1 encP2)
  have hmk := computableInPolyTime_mkProbUSTCON.comp
    (hmk1.prod (ComputableInPolyTime.snd encP1 encP2))
  exact (hmk.comp decProbRaw.computableInPolyTime).of_enc_eq fun _ ↦ rfl

/-- Total polynomial-time decoder for `encProbUSTCON`. -/
def decoderProbUSTCON : Decoder encProbUSTCON where
  decode w := let p := decProbRaw.decode w; mkProbUSTCON (mkFinSimpleGraph p.1.1 p.1.2) p.2.1 p.2.2
  computable := computableInPolyTime_decProbUSTCON.exists_degree
  decode_enc X := by
    have hd := decProbRaw.decode_enc ((X.G.W.sort (· ≤ ·), X.G.F.sort prodNatLe), (X.r, X.s))
    have henc : encProbUSTCON X =
      encPair (encPair (encList encNat) (encList (encPair encNat encNat))) (encPair encNat encNat)
        ((X.G.W.sort (· ≤ ·), X.G.F.sort prodNatLe), (X.r, X.s)) := by
      simp [encProbUSTCON, encFinSimpleGraph_eq_pair]
    rw [henc, hd]
    dsimp only
    have hG : mkFinSimpleGraph (X.G.W.sort (· ≤ ·)) (X.G.F.sort prodNatLe) = X.G := by
      ext z
      · simp
      · simp only [mkFinSimpleGraph_F, List.mem_toFinset, List.mem_map, List.mem_filter,
          Finset.mem_sort, decide_eq_true_eq]
        constructor
        · rintro ⟨e, ⟨he, _⟩, rfl⟩; rw [ite_eq_left (X.G.valid he).2.2]; exact he
        · intro hz
          obtain ⟨h1, h2, hlt⟩ := X.G.valid hz
          exact ⟨z, ⟨hz, h1, h2, hlt.ne⟩, ite_eq_left hlt⟩
    rw [hG]; unfold mkProbUSTCON; exact dite_eq_left ⟨X.r_mem, X.s_mem, X.rs_ne⟩

/-- Undirected adjacency in an edge set `E' : Finset (ℕ × ℕ)`. -/
@[expose]
def graphAdj (E' : Finset (ℕ × ℕ)) (x y : ℕ) : Prop :=
  (x, y) ∈ E' ∨ (y, x) ∈ E'

instance instDecidableGraphAdj (E' : Finset (ℕ × ℕ)) (x y : ℕ) : Decidable (graphAdj E' x y) :=
  inferInstanceAs (Decidable ((x, y) ∈ E' ∨ (y, x) ∈ E'))

theorem graphAdj_symm {E' : Finset (ℕ × ℕ)} {x y : ℕ} (h : graphAdj E' x y) : graphAdj E' y x :=
  h.symm

/-- A list of vertices `p` is an undirected walk from `x` to `y` inside `(V', E')`
(`prelim.tex:190–194`). -/
@[expose]
def IsGraphWalk (V' : Finset ℕ) (E' : Finset (ℕ × ℕ)) (x y : ℕ) (p : List ℕ) : Prop :=
  p ≠ [] ∧ p.head? = some x ∧ p.getLast? = some y ∧
  (∀ v ∈ p, v ∈ V') ∧ p.IsChain (graphAdj E')

/-- A **simple** (duplicate-free) undirected path from `x` to `y` in `(V', E')`. -/
@[expose]
def IsSimplePath (V' : Finset ℕ) (E' : Finset (ℕ × ℕ)) (x y : ℕ) (p : List ℕ) : Prop :=
  IsGraphWalk V' E' x y p ∧ p.Nodup

/-- Undirected connectivity between `x` and `y` in `(V', E')`: existence of a walk whose vertices
all lie in `V'` and whose consecutive edges all lie in `E'` (`prelim.tex:190–194`). -/
@[expose]
def graphConn (V' : Finset ℕ) (E' : Finset (ℕ × ℕ)) (x y : ℕ) : Prop :=
  ∃ p : List ℕ, IsGraphWalk V' E' x y p

/-- Every walk between `x` and `y` in `(V', E')` shortens to a duplicate-free simple path. -/
theorem graphConn_iff_exists_simplePath {V' : Finset ℕ} {E' : Finset (ℕ × ℕ)} {x y : ℕ} :
    graphConn V' E' x y ↔ ∃ p : List ℕ, IsSimplePath V' E' x y p := by
  refine ⟨fun ⟨p, hp⟩ ↦ ?_, fun ⟨p, hp, _⟩ ↦ ⟨p, hp⟩⟩
  have hshort : ∀ (n : ℕ) (q : List ℕ), q.length ≤ n → IsGraphWalk V' E' x y q →
      ∃ r : List ℕ, IsSimplePath V' E' x y r := by
    intro n
    induction n with
    | zero =>
      intro q hq hw
      exact absurd (List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hq)) hw.1
    | succ n ih =>
      intro q hq hw
      by_cases hnd : q.Nodup
      · exact ⟨q, hw, hnd⟩
      · have hsplit : ∀ (l : List ℕ), ¬ l.Nodup →
            ∃ a u b c, l = a ++ u :: b ++ u :: c := by
          intro l
          induction l with
          | nil => intro h; exact absurd List.nodup_nil h
          | cons z zs ihl =>
            intro h
            rw [List.nodup_cons] at h
            by_cases hz : z ∈ zs
            · obtain ⟨b, c, rfl⟩ := List.append_of_mem hz
              exact ⟨[], z, b, c, rfl⟩
            · obtain ⟨a, u, b, c, rfl⟩ := ihl fun hzs ↦ h ⟨hz, hzs⟩
              exact ⟨z :: a, u, b, c, by simp [List.cons_append]⟩
        obtain ⟨a, u, b, c, rfl⟩ := hsplit q hnd
        let q' := a ++ u :: c
        have hlen : q'.length ≤ n := by
          simp only [q', List.length_append, List.length_cons] at hq ⊢; omega
        obtain ⟨_, hh, hl, hmem, hch⟩ := hw
        have hh' : q'.head? = some x := by
          cases a with
          | nil => simpa [q'] using hh
          | cons z zs => simpa [q'] using hh
        have hl' : q'.getLast? = some y := by
          have h1 : (a ++ u :: b ++ u :: c).getLast? = (u :: c).getLast? :=
            List.getLast?_append_of_ne_nil _ (List.cons_ne_nil u c)
          have h2 : (a ++ u :: c).getLast? = (u :: c).getLast? :=
            List.getLast?_append_of_ne_nil _ (List.cons_ne_nil u c)
          dsimp only [q']; rw [h2, ← h1, hl]
        have hmem' : ∀ v ∈ q', v ∈ V' := fun v hv ↦ by
          simp only [q', List.mem_append, List.mem_cons] at hv
          exact hmem v (by simp; tauto)
        have hch'' : (a ++ u :: c).IsChain (graphAdj E') := by
          rw [show a ++ u :: b ++ u :: c = a ++ (u :: (b ++ u :: c)) by simp] at hch
          have ha : a.IsChain (graphAdj E') := hch.left_of_append
          have huc : (u :: c).IsChain (graphAdj E') := by
            rw [show a ++ (u :: (b ++ u :: c)) = (a ++ u :: b) ++ (u :: c) by simp] at hch
            exact hch.right_of_append
          refine ha.append huc fun z hz w hw' ↦ ?_
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hw'
          subst hw'
          exact List.isChain_append.mp hch |>.2.2 z hz u (by simp)
        exact ih q' hlen ⟨by simp [q'], hh', hl', hmem', hch''⟩
  exact hshort p.length p le_rfl hp

theorem graphConn_refl {V' : Finset ℕ} {E' : Finset (ℕ × ℕ)} {x : ℕ} (hx : x ∈ V') :
    graphConn V' E' x x :=
  ⟨[x], by simp, rfl, rfl, by simpa using hx, List.isChain_singleton x⟩

theorem graphConn_of_adj {V' : Finset ℕ} {E' : Finset (ℕ × ℕ)} {x y : ℕ}
    (hx : x ∈ V') (hy : y ∈ V') (hadj : graphAdj E' x y) :
    graphConn V' E' x y :=
  ⟨[x, y], by simp, rfl, rfl,
    fun v hv ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl <;> assumption,
    List.isChain_cons_cons.mpr ⟨hadj, List.isChain_singleton y⟩⟩

theorem graphConn.trans {V' : Finset ℕ} {E' : Finset (ℕ × ℕ)} {x y z : ℕ}
    (h1 : graphConn V' E' x y) (h2 : graphConn V' E' y z) :
    graphConn V' E' x z := by
  obtain ⟨p, hpne, hph, hpl, hpm, hpc⟩ := h1
  obtain ⟨q, hqne, hqh, hql, hqm, hqc⟩ := h2
  cases q with
  | nil => exact absurd rfl hqne
  | cons y' qs =>
    simp only [List.head?_cons, Option.some.injEq] at hqh
    subst hqh
    refine ⟨p ++ qs, by simp [hpne], ?_, ?_, ?_, ?_⟩
    · rw [List.head?_append_of_ne_nil p hpne]; exact hph
    · cases qs with
      | nil => simpa using hpl.trans (by simpa using hql)
      | cons a as =>
        rw [List.getLast?_append_of_ne_nil p (List.cons_ne_nil a as)]
        simpa using hql
    · intro v hv
      rcases List.mem_append.mp hv with hv1 | hv2
      · exact hpm v hv1
      · exact hqm v (List.mem_cons_of_mem y' hv2)
    · cases qs with
      | nil => simpa using hpc
      | cons a as =>
        have hya : graphAdj E' y' a := (List.isChain_cons_cons.mp hqc).1
        have has : (a :: as).IsChain (graphAdj E') := (List.isChain_cons_cons.mp hqc).2
        refine hpc.append has fun u hu w hw ↦ ?_
        rw [Option.mem_def, hpl, Option.some.injEq] at hu
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hw
        subst hu; subst hw; exact hya

theorem graphConn.symm {V' : Finset ℕ} {E' : Finset (ℕ × ℕ)} {x y : ℕ}
    (h : graphConn V' E' x y) : graphConn V' E' y x := by
  obtain ⟨p, hpne, hph, hpl, hpm, hpc⟩ := h
  refine ⟨p.reverse, by simpa using hpne, by simpa using hpl, by simpa using hph,
    fun v hv ↦ hpm v (List.mem_reverse.mp hv), ?_⟩
  rw [List.isChain_reverse]
  exact hpc.imp fun _ _ hadj ↦ hadj.symm

theorem graphConn.mem_left {V' : Finset ℕ} {E' : Finset (ℕ × ℕ)} {x y : ℕ}
    (h : graphConn V' E' x y) : x ∈ V' := by
  obtain ⟨p, _, hph, _, hpm, _⟩ := h
  cases p with
  | nil => simp at hph
  | cons a _ =>
    simp only [List.head?_cons, Option.some.injEq] at hph
    subst hph; exact hpm a List.mem_cons_self

theorem graphConn.mem_right {V' : Finset ℕ} {E' : Finset (ℕ × ℕ)} {x y : ℕ}
    (h : graphConn V' E' x y) : y ∈ V' :=
  h.symm.mem_left

theorem graphConn.mono {V₁ V₂ : Finset ℕ} {E₁ E₂ : Finset (ℕ × ℕ)}
    (hV : V₁ ⊆ V₂) (hE : E₁ ⊆ E₂) {x y : ℕ} (h : graphConn V₁ E₁ x y) :
    graphConn V₂ E₂ x y := by
  obtain ⟨p, h1, h2, h3, h4, h5⟩ := h
  exact ⟨p, h1, h2, h3, fun v hv ↦ hV (h4 v hv),
    h5.imp fun _ _ hadj ↦ hadj.imp (fun he ↦ hE he) (fun he ↦ hE he)⟩

/-- Cut lemma: if `S ⊆ V'` contains `x`, does not contain `y`, and no edge in `E'` crosses between
`S` and `V' \ S`, then `¬ graphConn V' E' x y`. -/
theorem not_graphConn_of_cut {V' S : Finset ℕ} {E' : Finset (ℕ × ℕ)} {x y : ℕ}
    (hx : x ∈ S) (hy : y ∉ S)
    (hcut : ∀ u ∈ S, ∀ v ∈ V', v ∉ S → ¬ graphAdj E' u v) :
    ¬ graphConn V' E' x y := by
  rintro ⟨p, _, hph, hpl, hpm, hpc⟩
  have hall : ∀ (l : List ℕ), (∀ v ∈ l, v ∈ V') → l.IsChain (graphAdj E') →
      ∀ a ∈ l.head?, a ∈ S → ∀ v ∈ l, v ∈ S := by
    intro l
    induction l with
    | nil => intro _ _ _ ha; simp at ha
    | cons z tail ih =>
      cases tail with
      | nil =>
        intro _ _ a ha haS v hv
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq, List.mem_singleton] at ha hv
        subst ha; subst hv; exact haS
      | cons w rest =>
        intro hm hc a ha haS v hv
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at ha
        subst ha
        obtain ⟨hadj, hcrest⟩ := List.isChain_cons_cons.mp hc
        have hwS : w ∈ S := by
          by_contra hnw
          exact hcut z haS w (hm w (by simp)) hnw hadj
        rcases List.mem_cons.mp hv with rfl | hv'
        · exact haS
        · exact ih (fun u hu ↦ hm u (List.mem_cons_of_mem z hu))
            hcrest w (by simp) hwS v hv'
  have hy_mem : y ∈ p := List.mem_of_getLast? hpl
  exact hy (hall p hpm hpc x hph hx y hy_mem)

/-- Product Bernoulli weight of `(V', E') ⊆ (G.W, G.F)` in `φ,η-U-ST-CON`. -/
@[expose]
def ustconWeight (phi eta : ℚ) (G : FinSimpleGraph) (V' : Finset ℕ) (E' : Finset (ℕ × ℕ)) : ℚ :=
  phi ^ V'.card * (1 - phi) ^ (G.W.card - V'.card) *
  (eta ^ E'.card * (1 - eta) ^ (G.F.card - E'.card))

/-- **Definition 2.3** (`φ,η-U-ST-CON`, `prelim.tex:190–195`): exact rational probability that
independent random subsets `V' ⊆ V` (prob. `phi`) and `E' ⊆ E` (prob. `eta`) contain an undirected
path from `r` to `s` whose vertices all lie in `V'` and whose edges all lie in `E'`. -/
@[expose]
noncomputable def ustconProb (phi eta : ℚ) (X : ProbUSTCONInput) : ℚ := by
  classical
  exact ∑ V' ∈ X.G.W.powerset, ∑ E' ∈ X.G.F.powerset,
    if graphConn V' E' X.r X.s then ustconWeight phi eta X.G V' E' else 0

/-- Factored Bernoulli expansion of `ustconProb phi eta X` separating vertex and edge weights. -/
theorem ustconProb_eq_sum_bernoulli (phi eta : ℚ) (X : ProbUSTCONInput) :
    ustconProb phi eta X =
      by
        classical
        exact ∑ V' ∈ X.G.W.powerset,
          phi ^ V'.card * (1 - phi) ^ (X.G.W.card - V'.card) *
          ∑ E' ∈ X.G.F.powerset,
            eta ^ E'.card * (1 - eta) ^ (X.G.F.card - E'.card) *
            (if graphConn V' E' X.r X.s then 1 else 0) := by
  classical
  unfold ustconProb
  refine Finset.sum_congr rfl fun V' _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun E' _ ↦ ?_
  split_ifs <;> simp [ustconWeight, mul_assoc]

/-- Specialization of `ustconProb phi 1 X` when all edges are deterministically retained. -/
theorem ustconProb_edgeOne_eq_sum_vertices (phi : ℚ) (X : ProbUSTCONInput) :
    ustconProb phi 1 X =
      by
        classical
        exact ∑ V' ∈ X.G.W.powerset,
          if graphConn V' X.G.F X.r X.s then
            phi ^ V'.card * (1 - phi) ^ (X.G.W.card - V'.card)
          else 0 := by
  classical
  rw [ustconProb_eq_sum_bernoulli]
  refine Finset.sum_congr rfl fun V' _ ↦ ?_
  rw [Finset.sum_eq_single X.G.F (fun E' hE' hne ↦ by
    have hlt := Finset.card_lt_card
      (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.mem_powerset.mp hE', hne⟩)
    simp [zero_pow (show X.G.F.card - E'.card ≠ 0 by omega)]) (by simp)]
  simp

/-- Expansion of `ustconProb phi eta X` restricting `V'` to subsets containing `X.r` via
`V' = insert X.r V₀` for `V₀ ⊆ X.G.W.erase X.r`. -/
theorem ustconProb_eq_sum_erase_source (phi eta : ℚ) (X : ProbUSTCONInput) :
    ustconProb phi eta X =
      by
        classical
        exact ∑ V₀ ∈ (X.G.W.erase X.r).powerset, ∑ E' ∈ X.G.F.powerset,
          if graphConn (insert X.r V₀) E' X.r X.s then
            phi ^ (insert X.r V₀).card * (1 - phi) ^ (X.G.W.card - (insert X.r V₀).card) *
            (eta ^ E'.card * (1 - eta) ^ (X.G.F.card - E'.card))
          else 0 := by
  classical
  set Wr := X.G.W.erase X.r
  have hnot_conn {V' : Finset ℕ} {E' : Finset (ℕ × ℕ)} (hnr : X.r ∉ V') :
      ¬ graphConn V' E' X.r X.s := fun h ↦ hnr h.mem_left
  unfold ustconProb
  have hW_eq : X.G.W = insert X.r Wr := (Finset.insert_erase X.r_mem).symm
  have hnr_Wr : X.r ∉ Wr := Finset.notMem_erase X.r X.G.W
  conv_lhs => rw [hW_eq, Finset.powerset_insert, Finset.sum_union
    (Finset.disjoint_left.mpr fun V' h1 h2 ↦ by
      obtain ⟨V₀, _, rfl⟩ := Finset.mem_image.mp h2
      exact hnr_Wr (Finset.mem_powerset.mp h1 (Finset.mem_insert_self _ _)))]
  have hzero : (∑ V' ∈ Wr.powerset, ∑ E' ∈ X.G.F.powerset,
      if graphConn V' E' X.r X.s then ustconWeight phi eta X.G V' E' else 0) = 0 :=
    Finset.sum_eq_zero fun V' hV' ↦ Finset.sum_eq_zero fun E' _ ↦
      ite_eq_right (hnot_conn fun hr ↦ hnr_Wr (Finset.mem_powerset.mp hV' hr))
  rw [hzero, zero_add, Finset.sum_image fun V₁ h1 V₂ h2 heq ↦ by
    have n1 : X.r ∉ V₁ := fun h ↦ hnr_Wr (Finset.mem_powerset.mp h1 h)
    have n2 : X.r ∉ V₂ := fun h ↦ hnr_Wr (Finset.mem_powerset.mp h2 h)
    have := congrArg (·.erase X.r) heq
    simpa [Finset.erase_insert n1, Finset.erase_insert n2] using this]
  rfl

/-- Bounds `0 ≤ ustconProb phi eta X ≤ 1` for probabilities in `[0, 1]`. -/
theorem ustconProb_bounds {phi eta : ℚ}
    (hp0 : 0 ≤ phi) (hp1 : phi ≤ 1) (he0 : 0 ≤ eta) (he1 : eta ≤ 1) (X : ProbUSTCONInput) :
    0 ≤ ustconProb phi eta X ∧ ustconProb phi eta X ≤ 1 := by
  classical
  have hw0 : ∀ V' E', 0 ≤ ustconWeight phi eta X.G V' E' := fun _ _ ↦ by
    unfold ustconWeight; positivity
  have htot : ∑ V' ∈ X.G.W.powerset, ∑ E' ∈ X.G.F.powerset,
      ustconWeight phi eta X.G V' E' = 1 := by
    calc _ = (∑ V' ∈ X.G.W.powerset, phi ^ V'.card * (1 - phi) ^ (X.G.W.card - V'.card)) *
          (∑ E' ∈ X.G.F.powerset, eta ^ E'.card * (1 - eta) ^ (X.G.F.card - E'.card)) := by
          simp_rw [ustconWeight, Finset.sum_mul, Finset.mul_sum]
      _ = 1 := by simp [sum_powerset_bernoulli]
  rw [ustconProb]
  refine ⟨Finset.sum_nonneg fun V' _ ↦ Finset.sum_nonneg fun E' _ ↦
      by split_ifs <;> [exact hw0 _ _; exact le_rfl], ?_⟩
  rw [← htot]
  exact Finset.sum_le_sum fun V' _ ↦ Finset.sum_le_sum fun E' _ ↦
    by split_ifs <;> [exact le_rfl; exact hw0 _ _]

/-- `phi.den ^ |V| * eta.den ^ |E| * ustconProb phi eta X` is an integer, giving a clean bit-size
bound on `ustconProb phi eta X`. -/
theorem ustconProb_eq_int_div (phi eta : ℚ) (X : ProbUSTCONInput) :
    ∃ z : ℤ, ustconProb phi eta X =
      (z : ℚ) / ((phi.den ^ X.G.W.card * eta.den ^ X.G.F.card : ℕ) : ℚ) := by
  classical
  let D : ℕ := phi.den ^ X.G.W.card * eta.den ^ X.G.F.card
  have hbern (r : ℚ) (m s : ℕ) (hs : s ≤ m) :
      ∃ z : ℤ, r ^ s * (1 - r) ^ (m - s) = (z : ℚ) / ((r.den ^ m : ℕ) : ℚ) := by
    refine ⟨r.num ^ s * ((r.den : ℤ) - r.num) ^ (m - s), ?_⟩
    have hr : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_pos.ne'
    have h1r : 1 - r = (((r.den : ℤ) - r.num : ℤ) : ℚ) / (r.den : ℚ) := by
      conv_lhs => rw [← Rat.num_div_den r]
      rw [one_sub_div hr, Int.cast_sub, Int.cast_natCast]
    have h0r : r ^ s = ((r.num : ℚ) / (r.den : ℚ)) ^ s := by
      conv_lhs => rw [← Rat.num_div_den r]
    rw [h0r, h1r, div_pow, div_pow, div_mul_div_comm, ← pow_add, Nat.add_sub_cancel' hs]
    push_cast; rfl
  have hterm : ∀ V' ∈ X.G.W.powerset, ∀ E' ∈ X.G.F.powerset,
      ∃ z : ℤ, (if graphConn V' E' X.r X.s then ustconWeight phi eta X.G V' E' else 0) =
        (z : ℚ) / (D : ℚ) := by
    intro V' hV' E' hE'
    split_ifs
    · obtain ⟨z₁, hz₁⟩ := hbern phi X.G.W.card V'.card
        (Finset.card_le_card (Finset.mem_powerset.mp hV'))
      obtain ⟨z₂, hz₂⟩ := hbern eta X.G.F.card E'.card
        (Finset.card_le_card (Finset.mem_powerset.mp hE'))
      exact ⟨z₁ * z₂, by simp only [ustconWeight, hz₁, hz₂, D]; push_cast; ring⟩
    · exact ⟨0, by simp⟩
  let zOf (V' : Finset ℕ) (E' : Finset (ℕ × ℕ)) : ℤ :=
    if h : V' ∈ X.G.W.powerset ∧ E' ∈ X.G.F.powerset then (hterm V' h.1 E' h.2).choose else 0
  refine ⟨∑ V' ∈ X.G.W.powerset, ∑ E' ∈ X.G.F.powerset, zOf V' E', ?_⟩
  rw [ustconProb]
  change _ = (↑(∑ V' ∈ X.G.W.powerset, ∑ E' ∈ X.G.F.powerset, zOf V' E') : ℚ) / (D : ℚ)
  push_cast
  simp_rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun V' hV' ↦ Finset.sum_congr rfl fun E' hE' ↦ ?_
  have h : V' ∈ X.G.W.powerset ∧ E' ∈ X.G.F.powerset := ⟨hV', hE'⟩
  have hspec := (hterm V' hV' E' hE').choose_spec
  simp only [zOf, dite_eq_left h]
  exact hspec

theorem ratBitSize_ustconProb_le {phi eta : ℚ}
    (hp0 : 0 ≤ phi) (hp1 : phi ≤ 1) (he0 : 0 ≤ eta) (he1 : eta ≤ 1) (X : ProbUSTCONInput) :
    ratBitSize (ustconProb phi eta X) ≤
      phi.den.size * X.G.W.card + eta.den.size * X.G.F.card + 2 := by
  let D : ℕ := phi.den ^ X.G.W.card * eta.den ^ X.G.F.card
  have hD : 0 < D := by positivity
  obtain ⟨h0, h1⟩ := ustconProb_bounds hp0 hp1 he0 he1 X
  calc ratBitSize (ustconProb phi eta X)
      ≤ D.size := ratBitSize_of_nonneg_le_one_div hD h0 h1 (ustconProb_eq_int_div phi eta X)
    _ ≤ (phi.den ^ X.G.W.card).size + (eta.den ^ X.G.F.card).size := nat_size_mul_le _ _
    _ ≤ (phi.den.size * X.G.W.card + 1) + (eta.den.size * X.G.F.card + 1) :=
        Nat.add_le_add (nat_size_pow_le _ _) (nat_size_pow_le _ _)
    _ = phi.den.size * X.G.W.card + eta.den.size * X.G.F.card + 2 := by ring

/-! ### Series-parallel length-2 subdivision engine (shared by Propositions 2.5 and 2.6) -/

/-- Replace each edge `e_a = (u, v)` of a `ProbUSTCONInput` `X` by `mult e_a` parallel paths of
length `2` (`u - m_{a, t} - v`) through fresh degree-2 midpoint vertices. Core vertices are
preserved at their original labels; midpoints are placed above `base = X.G.W.sup id + 1` with stride
`S ≥ max_{e ∈ X.G.F} mult e`. -/
@[expose]
def subdivideGraph (X : ProbUSTCONInput) (S : ℕ) (mult : ℕ × ℕ → ℕ) : ProbUSTCONInput :=
  let ws := X.G.W.sort (· ≤ ·)
  let es := X.G.F.sort prodNatLe
  let base := (ws.foldl max 0) + 1
  let midVs : List ℕ :=
    es.zipIdx.flatMap fun p ↦ (List.range (min S (mult p.1))).map fun t ↦ base + p.2 * S + t
  let midEs : List (ℕ × ℕ) :=
    es.zipIdx.flatMap fun p ↦
      (List.range (min S (mult p.1))).flatMap fun t ↦
        let m := base + p.2 * S + t
        [(p.1.1, m), (p.1.2, m)]
  mkProbUSTCON (mkFinSimpleGraph (ws ++ midVs) midEs) X.r X.s

theorem mem_mkFinSimpleGraph_W {vs : List ℕ} {es : List (ℕ × ℕ)} {x : ℕ} (hx : x ∈ vs) :
    x ∈ (mkFinSimpleGraph vs es).W := by
  simp [hx]

theorem mkProbUSTCON_of_valid {G : FinSimpleGraph} {r s : ℕ}
    (hr : r ∈ G.W) (hs : s ∈ G.W) (hne : r ≠ s) :
    mkProbUSTCON G r s = ⟨G, r, s, hr, hs, hne⟩ := by
  have h : r ∈ G.W ∧ s ∈ G.W ∧ r ≠ s := ⟨hr, hs, hne⟩
  unfold mkProbUSTCON
  exact dite_eq_left h

private lemma foldl_max_mono : ∀ (zs : List ℕ) (a : ℕ), a ≤ zs.foldl max a
  | [], _ => le_rfl
  | z :: zs, a => (le_max_left a z).trans (foldl_max_mono zs (max a z))

private lemma foldl_max_ge_of_mem : ∀ {l : List ℕ} {x : ℕ} (acc : ℕ),
    x ∈ l → x ≤ l.foldl max acc
  | y :: ys, x, acc, hx => by
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hm
    · exact (le_max_right acc x).trans (foldl_max_mono ys (max acc x))
    · exact foldl_max_ge_of_mem (max acc y) hm

/-- Cardinality bounds on `subdivideGraph X S mult`. -/
theorem card_subdivideGraph_le (X : ProbUSTCONInput) (S : ℕ) (mult : ℕ × ℕ → ℕ) :
    (subdivideGraph X S mult).G.W.card ≤ X.G.W.card + X.G.F.card * S ∧
    (subdivideGraph X S mult).G.F.card ≤ 2 * X.G.F.card * S := by
  have hcond : ∀ midVs midEs,
      X.r ∈ (mkFinSimpleGraph (X.G.W.sort (· ≤ ·) ++ midVs) midEs).W ∧
      X.s ∈ (mkFinSimpleGraph (X.G.W.sort (· ≤ ·) ++ midVs) midEs).W ∧ X.r ≠ X.s :=
    fun _ _ ↦ ⟨mem_mkFinSimpleGraph_W (List.mem_append_left _ ((Finset.mem_sort _).mpr X.r_mem)),
      mem_mkFinSimpleGraph_W (List.mem_append_left _ ((Finset.mem_sort _).mpr X.s_mem)), X.rs_ne⟩
  have hflat {α β : Type} (xs : List α) (f : α → List β) (M : ℕ)
      (hM : ∀ x ∈ xs, (f x).length ≤ M) : (xs.flatMap f).length ≤ xs.length * M := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
      have := hM x List.mem_cons_self
      have := ih fun y hy ↦ hM y (List.mem_cons_of_mem x hy)
      omega
  have hsubG : (subdivideGraph X S mult).G = mkFinSimpleGraph
      (X.G.W.sort (· ≤ ·) ++ (X.G.F.sort prodNatLe).zipIdx.flatMap fun p ↦
        (List.range (min S (mult p.1))).map fun t ↦
          ((X.G.W.sort (· ≤ ·)).foldl max 0 + 1) + p.2 * S + t)
      ((X.G.F.sort prodNatLe).zipIdx.flatMap fun p ↦
        (List.range (min S (mult p.1))).flatMap fun t ↦
          let m := ((X.G.W.sort (· ≤ ·)).foldl max 0 + 1) + p.2 * S + t
          [(p.1.1, m), (p.1.2, m)]) := by
    have ⟨hr, hs, hne⟩ := hcond
      ((X.G.F.sort prodNatLe).zipIdx.flatMap fun p ↦
        (List.range (min S (mult p.1))).map fun t ↦
          ((X.G.W.sort (· ≤ ·)).foldl max 0 + 1) + p.2 * S + t)
      ((X.G.F.sort prodNatLe).zipIdx.flatMap fun p ↦
        (List.range (min S (mult p.1))).flatMap fun t ↦
          let m := ((X.G.W.sort (· ≤ ·)).foldl max 0 + 1) + p.2 * S + t
          [(p.1.1, m), (p.1.2, m)])
    exact congrArg ProbUSTCONInput.G (mkProbUSTCON_of_valid hr hs hne)
  rw [hsubG]
  refine ⟨(card_mkFinSimpleGraph_W_le _ _).trans ?_, (card_mkFinSimpleGraph_F_le _ _).trans ?_⟩
  · rw [List.length_append, Finset.length_sort]
    have h1 := hflat (X.G.F.sort prodNatLe).zipIdx
      (fun p ↦ (List.range (min S (mult p.1))).map fun t ↦
        ((X.G.W.sort (· ≤ ·)).foldl max 0 + 1) + p.2 * S + t) S
      (fun _ _ ↦ by rw [List.length_map, List.length_range]; exact Nat.min_le_left _ _)
    rw [List.length_zipIdx, Finset.length_sort] at h1
    exact Nat.add_le_add_left h1 _
  · have h2 := hflat (X.G.F.sort prodNatLe).zipIdx
      (fun p ↦ (List.range (min S (mult p.1))).flatMap fun t ↦
        let m := ((X.G.W.sort (· ≤ ·)).foldl max 0 + 1) + p.2 * S + t
        [(p.1.1, m), (p.1.2, m)]) (S * 2)
      (fun p _ ↦ (hflat (List.range (min S (mult p.1)))
        (fun t ↦ let m := ((X.G.W.sort (· ≤ ·)).foldl max 0 + 1) + p.2 * S + t
          [(p.1.1, m), (p.1.2, m)]) 2 (fun _ _ ↦ le_rfl)).trans
        (by rw [List.length_range]; exact Nat.mul_le_mul_right 2 (Nat.min_le_left _ _)))
    simp only [List.length_zipIdx, Finset.length_sort] at h2
    linarith

/-- **Exact reliability formula for `subdivideGraph`**: replacing each edge `e ∈ X.G.F` by
`mult e ≤ S` independent parallel length-2 paths converts `e` into an independent effective edge of
failure probability `(1 - phi * eta ^ 2) ^ (mult e)`. -/
theorem ustconProb_subdivideGraph (phi eta : ℚ) (X : ProbUSTCONInput) (S : ℕ)
    (mult : ℕ × ℕ → ℕ) (hS : ∀ e ∈ X.G.F, mult e ≤ S) :
    let fail (e : ℕ × ℕ) : ℚ := (1 - phi * eta ^ 2) ^ mult e
    ustconProb phi eta (subdivideGraph X S mult) =
      by
        classical
        exact ∑ V' ∈ X.G.W.powerset,
          phi ^ V'.card * (1 - phi) ^ (X.G.W.card - V'.card) *
          ∑ A ∈ X.G.F.powerset,
            (∏ e ∈ A, (1 - fail e)) * (∏ e ∈ X.G.F \ A, fail e) *
            (if graphConn V' A X.r X.s then 1 else 0) := by
  classical
  intro fail
  set ws := X.G.W.sort (· ≤ ·)
  set es := X.G.F.sort prodNatLe
  set base := ws.foldl max 0 + 1
  have hcore_lt : ∀ x ∈ X.G.W, x < base := fun x hx ↦
    Nat.lt_succ_of_le (foldl_max_ge_of_mem 0 ((Finset.mem_sort (· ≤ ·)).mpr hx))
  have hmul_inj {a₁ t₁ a₂ t₂ : ℕ} (ht₁ : t₁ < S) (ht₂ : t₂ < S)
      (h : base + a₁ * S + t₁ = base + a₂ * S + t₂) : a₁ = a₂ ∧ t₁ = t₂ := by
    have ha : a₁ = a₂ := by
      rcases lt_trichotomy a₁ a₂ with hlt | heq | hgt
      · have : (a₁ + 1) * S ≤ a₂ * S := Nat.mul_le_mul_right S hlt; nlinarith
      · exact heq
      · have : (a₂ + 1) * S ≤ a₁ * S := Nat.mul_le_mul_right S hgt; nlinarith
    subst ha; exact ⟨rfl, by omega⟩
  set Y := subdivideGraph X S mult
  have hsubcond : ∀ midVs midEs,
      X.r ∈ (mkFinSimpleGraph (ws ++ midVs) midEs).W ∧
      X.s ∈ (mkFinSimpleGraph (ws ++ midVs) midEs).W ∧ X.r ≠ X.s :=
    fun _ _ ↦ ⟨mem_mkFinSimpleGraph_W (List.mem_append_left _ ((Finset.mem_sort _).mpr X.r_mem)),
      mem_mkFinSimpleGraph_W (List.mem_append_left _ ((Finset.mem_sort _).mpr X.s_mem)), X.rs_ne⟩
  have hYeq : ∃ hr hs, Y = ⟨mkFinSimpleGraph
      (ws ++ es.zipIdx.flatMap fun p ↦
        (List.range (min S (mult p.1))).map fun t ↦ base + p.2 * S + t)
      (es.zipIdx.flatMap fun p ↦
        (List.range (min S (mult p.1))).flatMap fun t ↦
          let m := base + p.2 * S + t; [(p.1.1, m), (p.1.2, m)]),
      X.r, X.s, hr, hs, X.rs_ne⟩ := by
    obtain ⟨hr, hs, _⟩ := hsubcond
      (es.zipIdx.flatMap fun p ↦ (List.range (min S (mult p.1))).map fun t ↦ base + p.2 * S + t)
      (es.zipIdx.flatMap fun p ↦ (List.range (min S (mult p.1))).flatMap fun t ↦
        let m := base + p.2 * S + t; [(p.1.1, m), (p.1.2, m)])
    exact ⟨hr, hs, mkProbUSTCON_of_valid hr hs X.rs_ne⟩
  have hYr : Y.r = X.r ∧ Y.s = X.s := by
    obtain ⟨_, _, hY⟩ := hYeq; rw [hY]; exact ⟨rfl, rfl⟩
  let idxOf (e : ℕ × ℕ) : ℕ := es.idxOf e
  have hidx_lt : ∀ {e}, e ∈ X.G.F → idxOf e < es.length := fun he ↦
    List.idxOf_lt_length_iff.mpr ((Finset.mem_sort prodNatLe).mpr he)
  let midV (e : ℕ × ℕ) (t : ℕ) : ℕ := base + idxOf e * S + t
  let midsOf (e : ℕ × ℕ) : Finset ℕ := (Finset.range (mult e)).image (midV e)
  let edgesOf (e : ℕ × ℕ) : Finset (ℕ × ℕ) :=
    (Finset.range (mult e)).biUnion fun t ↦ {(e.1, midV e t), (e.2, midV e t)}
  have hmid_inj : ∀ {e₁ e₂ t₁ t₂}, e₁ ∈ X.G.F → e₂ ∈ X.G.F → t₁ < mult e₁ → t₂ < mult e₂ →
      midV e₁ t₁ = midV e₂ t₂ → e₁ = e₂ ∧ t₁ = t₂ := by
    intro e₁ e₂ t₁ t₂ he₁ he₂ ht₁ ht₂ heq
    obtain ⟨hidx, hteq⟩ := hmul_inj (lt_of_lt_of_le ht₁ (hS e₁ he₁))
      (lt_of_lt_of_le ht₂ (hS e₂ he₂)) heq
    have h1 : es[idxOf e₁]'(hidx_lt he₁) = e₁ := List.getElem_idxOf (hidx_lt he₁)
    have h2 : es[idxOf e₂]'(hidx_lt he₂) = e₂ := List.getElem_idxOf (hidx_lt he₂)
    exact ⟨by rw [← h1, ← h2]; simp [hidx], hteq⟩
  have hdisj_mids : (X.G.F : Set (ℕ × ℕ)).PairwiseDisjoint midsOf := by
    intro e₁ he₁ e₂ he₂ hne
    refine Finset.disjoint_left.mpr fun m hm₁ hm₂ ↦ ?_
    obtain ⟨t₁, ht₁, rfl⟩ := Finset.mem_image.mp hm₁
    obtain ⟨t₂, ht₂, heq⟩ := Finset.mem_image.mp hm₂
    exact hne (hmid_inj he₁ he₂ (Finset.mem_range.mp ht₁) (Finset.mem_range.mp ht₂) heq.symm).1
  have hdisj_edges : (X.G.F : Set (ℕ × ℕ)).PairwiseDisjoint edgesOf := by
    intro e₁ he₁ e₂ he₂ hne
    refine Finset.disjoint_left.mpr fun f hf₁ hf₂ ↦ ?_
    obtain ⟨t₁, ht₁, h1⟩ := Finset.mem_biUnion.mp hf₁
    obtain ⟨t₂, ht₂, h2⟩ := Finset.mem_biUnion.mp hf₂
    have hm1 : f.2 = midV e₁ t₁ := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1; rcases h1 with rfl | rfl <;> rfl
    have hm2 : f.2 = midV e₂ t₂ := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at h2; rcases h2 with rfl | rfl <;> rfl
    exact hne (hmid_inj he₁ he₂ (Finset.mem_range.mp ht₁) (Finset.mem_range.mp ht₂)
      (hm1.symm.trans hm2)).1
  have hdisj_core_mids : Disjoint X.G.W (X.G.F.biUnion midsOf) := by
    refine Finset.disjoint_left.mpr fun x hx hm ↦ ?_
    obtain ⟨e, _, hme⟩ := Finset.mem_biUnion.mp hm
    obtain ⟨t, _, heq⟩ := Finset.mem_image.mp hme
    have hlt := hcore_lt x hx; dsimp only [midV] at heq; omega
  have hYW : Y.G.W = X.G.W ∪ X.G.F.biUnion midsOf := by
    obtain ⟨_, _, hY⟩ := hYeq
    ext v
    rw [hY]
    simp only [mkFinSimpleGraph_W,
      List.mem_toFinset, List.mem_append, Finset.mem_sort, List.mem_flatMap, List.mem_map,
      List.mem_range, List.mem_zipIdx_iff_getElem?, Finset.mem_union, Finset.mem_biUnion,
      midsOf, Finset.mem_image, Finset.mem_range, ws]
    refine or_congr_right ⟨?_, ?_⟩
    · rintro ⟨⟨e, a⟩, ha, t, ht, rfl⟩
      dsimp only at ha ⊢
      obtain ⟨halt, heq⟩ := List.getElem?_eq_some_iff.mp ha
      subst heq
      have heF : es[a] ∈ X.G.F := (Finset.mem_sort prodNatLe).mp (List.getElem_mem halt)
      have hidx : idxOf es[a] = a := (X.G.F.sort_nodup prodNatLe).idxOf_getElem a halt
      rw [min_eq_right (hS _ heF)] at ht
      exact ⟨es[a], heF, t, ht, by simp [midV, hidx]⟩
    · rintro ⟨e, heF, t, ht, rfl⟩
      have halt := hidx_lt heF
      refine ⟨(e, idxOf e), List.getElem?_eq_some_iff.mpr ⟨halt, List.getElem_idxOf halt⟩, t,
        ?_, rfl⟩
      rw [min_eq_right (hS e heF)]; exact ht
  have hYF : Y.G.F = X.G.F.biUnion edgesOf := by
    ext f
    obtain ⟨_, _, hY⟩ := hYeq; rw [hY]
    simp only [mkFinSimpleGraph_F,
      List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq, List.mem_append,
      List.mem_flatMap, List.mem_range, List.mem_zipIdx_iff_getElem?, Finset.mem_biUnion,
      edgesOf, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨f₀, ⟨⟨⟨e, a⟩, ha, t, ht, hf₀⟩, _⟩, rfl⟩
      dsimp only at ha hf₀
      obtain ⟨halt, heq⟩ := List.getElem?_eq_some_iff.mp ha
      subst heq
      have heF : es[a] ∈ X.G.F := (Finset.mem_sort prodNatLe).mp (List.getElem_mem halt)
      have hidx : idxOf es[a] = a := (X.G.F.sort_nodup prodNatLe).idxOf_getElem a halt
      rw [min_eq_right (hS _ heF)] at ht
      have h1lt : es[a].1 < base + a * S + t := (hcore_lt _ (X.G.valid heF).1).trans_le (by omega)
      have h2lt : es[a].2 < base + a * S + t :=
        (hcore_lt _ (X.G.valid heF).2.1).trans_le (by omega)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf₀
      rcases hf₀ with rfl | rfl
      · exact ⟨es[a], heF, t, ht, Or.inl (by simp [h1lt, midV, hidx])⟩
      · exact ⟨es[a], heF, t, ht, Or.inr (by simp [h2lt, midV, hidx])⟩
    · rintro ⟨e, heF, t, ht, rfl | rfl⟩
      · have halt := hidx_lt heF; have hget := List.getElem_idxOf halt
        have hlt : e.1 < midV e t :=
          (hcore_lt _ (X.G.valid heF).1).trans_le (by dsimp [midV]; omega)
        have hmin : t < min S (mult e) := by rw [min_eq_right (hS e heF)]; exact ht
        refine ⟨(e.1, midV e t), ⟨⟨(e, idxOf e), List.getElem?_eq_some_iff.mpr ⟨halt, hget⟩,
          t, hmin, by simp [midV]⟩,
          Or.inl ((Finset.mem_sort (· ≤ ·)).mpr (X.G.valid heF).1),
          Or.inr ⟨(e, idxOf e), List.getElem?_eq_some_iff.mpr ⟨halt, hget⟩,
            t, hmin, rfl⟩, hlt.ne⟩, ite_eq_left hlt⟩
      · have halt := hidx_lt heF; have hget := List.getElem_idxOf halt
        have hlt : e.2 < midV e t :=
          (hcore_lt _ (X.G.valid heF).2.1).trans_le (by dsimp [midV]; omega)
        have hmin : t < min S (mult e) := by rw [min_eq_right (hS e heF)]; exact ht
        refine ⟨(e.2, midV e t), ⟨⟨(e, idxOf e), List.getElem?_eq_some_iff.mpr ⟨halt, hget⟩,
          t, hmin, by simp [midV]⟩,
          Or.inl ((Finset.mem_sort (· ≤ ·)).mpr (X.G.valid heF).2.1),
          Or.inr ⟨(e, idxOf e), List.getElem?_eq_some_iff.mpr ⟨halt, hget⟩,
            t, hmin, rfl⟩, hlt.ne⟩, ite_eq_left hlt⟩
  -- Define active core edges determined by midpoint vertices `M'` and subdivided edges `E'`
  let isActive (M' : Finset ℕ) (E' : Finset (ℕ × ℕ)) (e : ℕ × ℕ) : Prop :=
    ∃ t < mult e, midV e t ∈ M' ∧ (e.1, midV e t) ∈ E' ∧ (e.2, midV e t) ∈ E'
  let activeSet (M' : Finset ℕ) (E' : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
    X.G.F.filter (isActive M' E')
  -- Connectivity equivalence: `r ↔ s` in `(V' ∪ M', E')` iff `r ↔ s` in `(V', activeSet M' E')`
  have hconn_iff : ∀ {V' M' : Finset ℕ} {E' : Finset (ℕ × ℕ)},
      V' ⊆ X.G.W → M' ⊆ X.G.F.biUnion midsOf → E' ⊆ X.G.F.biUnion edgesOf →
      (graphConn (V' ∪ M') E' X.r X.s ↔ graphConn V' (activeSet M' E') X.r X.s) := by
    intro V' M' E' hV' hM' hE'
    have hadj_mid : ∀ {u m : ℕ}, m ∈ X.G.F.biUnion midsOf → graphAdj E' u m →
        ∃ e ∈ X.G.F, ∃ t < mult e, m = midV e t ∧
          ((u = e.1 ∧ (e.1, m) ∈ E') ∨ (u = e.2 ∧ (e.2, m) ∈ E')) := by
      intro u m hm hadj
      rcases hadj with h1 | h2
      · obtain ⟨e, heF, hf⟩ := Finset.mem_biUnion.mp (hE' h1)
        obtain ⟨t, ht, hpair⟩ := Finset.mem_biUnion.mp hf
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hpair
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨e, heF, t, Finset.mem_range.mp ht, rfl, Or.inl ⟨rfl, h1⟩⟩
        · exact ⟨e, heF, t, Finset.mem_range.mp ht, rfl, Or.inr ⟨rfl, h1⟩⟩
      · obtain ⟨e, heF, hf⟩ := Finset.mem_biUnion.mp (hE' h2)
        obtain ⟨t, ht, hpair⟩ := Finset.mem_biUnion.mp hf
        have := hcore_lt _ (X.G.valid heF).1
        have := hcore_lt _ (X.G.valid heF).2.1
        obtain ⟨e', _, hm'⟩ := Finset.mem_biUnion.mp hm
        obtain ⟨t', _, rfl⟩ := Finset.mem_image.mp hm'
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hpair
        rcases hpair with ⟨h, _⟩ | ⟨h, _⟩ <;> (dsimp [midV] at h; omega)
    have hno_core_core : ∀ {u v : ℕ}, u < base → v < base → ¬ graphAdj E' u v := by
      rintro u v hu hv (h1 | h2)
      · obtain ⟨e, _, hf⟩ := Finset.mem_biUnion.mp (hE' h1)
        obtain ⟨t, _, hp⟩ := Finset.mem_biUnion.mp hf
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hp
        rcases hp with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> (dsimp [midV] at hv; omega)
      · obtain ⟨e, _, hf⟩ := Finset.mem_biUnion.mp (hE' h2)
        obtain ⟨t, _, hp⟩ := Finset.mem_biUnion.mp hf
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hp
        rcases hp with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> (dsimp [midV] at hu; omega)
    constructor
    · intro hconn
      obtain ⟨p, hw, hnd⟩ := graphConn_iff_exists_simplePath.mp hconn
      have hwalk : ∀ (k : ℕ) (l : List ℕ) (a : ℕ), l.length ≤ k →
          a ∈ V' → (a :: l).Nodup → (∀ z ∈ a :: l, z ∈ V' ∪ M') →
          (a :: l).IsChain (graphAdj E') → (a :: l).getLast? = some X.s →
          graphConn V' (activeSet M' E') a X.s := by
        intro k
        induction k with
        | zero =>
          intro l a hk haV _ _ _ hlast
          have hl : l = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hk)
          subst hl; have heq : _ = _ := Option.some.inj hlast; subst heq; exact graphConn_refl haV
        | succ k ih =>
          intro l a hk haV hndl hmeml hchl hlast
          cases l with
          | nil => have heq : _ = _ := Option.some.inj hlast; subst heq; exact graphConn_refl haV
          | cons m rest =>
            have ham : graphAdj E' a m := (List.isChain_cons_cons.mp hchl).1
            have ha_lt : a < base := hcore_lt a (hV' haV)
            have hmM : m ∈ M' := by
              rcases Finset.mem_union.mp (hmeml m (by simp)) with hmV | hmM
              · exact absurd ham (hno_core_core ha_lt (hcore_lt m (hV' hmV)))
              · exact hmM
            obtain ⟨e, heF, t, ht, rfl, ha_end⟩ := hadj_mid (hM' hmM) ham
            cases rest with
            | nil =>
              simp only [List.getLast?_cons_cons, List.getLast?_singleton,
                Option.some.injEq] at hlast
              have := hcore_lt X.s X.s_mem
              rw [← hlast] at this; dsimp [midV] at this; omega
            | cons b rest' =>
              have hmb : graphAdj E' (midV e t) b :=
                (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hchl).2).1
              obtain ⟨e', he'F, t', ht', heqm, hb_end⟩ := hadj_mid (hM' hmM) hmb.symm
              obtain ⟨heq_e, heq_t⟩ := hmid_inj he'F heF ht' ht heqm.symm
              subst heq_e; subst heq_t
              have hab_ne : a ≠ b := fun hr ↦ by
                subst hr; exact (List.nodup_cons.mp hndl).1 (by simp)
              have hstep : graphAdj (activeSet M' E') a b := by
                rcases ha_end with ⟨rfl, h1⟩ | ⟨rfl, h2⟩ <;>
                  rcases hb_end with ⟨rfl, k1⟩ | ⟨rfl, k2⟩
                · exact absurd rfl hab_ne
                · exact Or.inl (Finset.mem_filter.mpr ⟨he'F, t', ht', hmM, h1, k2⟩)
                · exact Or.inr (Finset.mem_filter.mpr ⟨he'F, t', ht', hmM, k1, h2⟩)
                · exact absurd rfl hab_ne
              have hb_lt : b < base := by
                rcases hb_end with ⟨rfl, _⟩ | ⟨rfl, _⟩
                · exact hcore_lt _ (X.G.valid heF).1
                · exact hcore_lt _ (X.G.valid heF).2.1
              have hbV : b ∈ V' := by
                rcases Finset.mem_union.mp (hmeml b (by simp)) with hbV | hbM
                · exact hbV
                · obtain ⟨e₂, _, h2⟩ := Finset.mem_biUnion.mp (hM' hbM)
                  obtain ⟨t₂, _, rfl⟩ := Finset.mem_image.mp h2
                  dsimp [midV] at hb_lt; omega
              have hnd' : (b :: rest').Nodup :=
                (List.nodup_cons.mp (List.nodup_cons.mp hndl).2).2
              have hmem' : ∀ z ∈ b :: rest', z ∈ V' ∪ M' :=
                fun z hz ↦ hmeml z (by simp [hz])
              have hch' : (b :: rest').IsChain (graphAdj E') :=
                (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hchl).2).2
              have htail := ih rest' b (by simp at hk; omega) hbV hnd' hmem' hch'
                (by simpa using hlast)
              exact (graphConn_of_adj haV hbV hstep).trans htail
      cases p with
      | nil => exact absurd rfl hw.1
      | cons a l =>
        have ha : a = X.r := by simpa using hw.2.1
        subst ha
        have hrV : X.r ∈ V' := by
          rcases Finset.mem_union.mp (hw.2.2.2.1 X.r List.mem_cons_self) with h | h
          · exact h
          · exact absurd (Finset.disjoint_left.mp hdisj_core_mids X.r_mem (hM' h)) False.elim
        exact hwalk l.length l X.r le_rfl hrV hnd hw.2.2.2.1 hw.2.2.2.2 hw.2.2.1
    · rintro ⟨p, hpne, hph, hpl, hpm, hpc⟩
      have hlift : ∀ (l : List ℕ), (∀ z ∈ l, z ∈ V') → l.IsChain (graphAdj (activeSet M' E')) →
          ∀ a b, l.head? = some a → l.getLast? = some b → graphConn (V' ∪ M') E' a b := by
        intro l
        induction l with
        | nil => intro _ _ _ _ ha _; simp at ha
        | cons z tail ih =>
          cases tail with
          | nil =>
            intro hm _ a b ha hb
            simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at ha hb
            subst ha; subst hb
            exact graphConn_refl (Finset.mem_union_left _ (hm z List.mem_cons_self))
          | cons w rest =>
            intro hm hc a b ha hb
            simp only [List.head?_cons, Option.some.injEq] at ha
            subst ha
            obtain ⟨hadj, hcr⟩ := List.isChain_cons_cons.mp hc
            have hzw : graphConn (V' ∪ M') E' z w := by
              have hzV : z ∈ V' ∪ M' := Finset.mem_union_left _ (hm z (by simp))
              have hwV : w ∈ V' ∪ M' := Finset.mem_union_left _ (hm w (by simp))
              rcases hadj with h1 | h2
              · obtain ⟨_, t, _, hmM, he1, he2⟩ := Finset.mem_filter.mp h1
                have hmU : midV (z, w) t ∈ V' ∪ M' := Finset.mem_union_right _ hmM
                exact (graphConn_of_adj hzV hmU (Or.inl he1)).trans
                  (graphConn_of_adj hmU hwV (Or.inr he2))
              · obtain ⟨_, t, _, hmM, he1, he2⟩ := Finset.mem_filter.mp h2
                have hmU : midV (w, z) t ∈ V' ∪ M' := Finset.mem_union_right _ hmM
                exact (graphConn_of_adj hzV hmU (Or.inl he2)).trans
                  (graphConn_of_adj hmU hwV (Or.inr he1))
            exact hzw.trans (ih (fun u hu ↦ hm u (List.mem_cons_of_mem z hu))
              hcr w b rfl (by simpa using hb))
      exact hlift p hpm hpc X.r X.s hph hpl
  -- Factor the Bernoulli sum over `(V' ∪ M', E')` into `V' ⊆ X.G.W` and per-edge `(M'_e, E'_e)`
  have hsplit_pow {α : Type} [DecidableEq α]
      {B C : Finset α} (hd : Disjoint B C) (g : Finset α → Finset α → ℚ)
      {f : Finset α → ℚ} (hfg : ∀ U ⊆ B ∪ C, f U = g (U ∩ B) (U ∩ C)) :
      ∑ U ∈ (B ∪ C).powerset, f U = ∑ U₁ ∈ B.powerset, ∑ U₂ ∈ C.powerset, g U₁ U₂ := by
    rw [← Finset.sum_product']
    refine Finset.sum_bij (fun U _ ↦ (U ∩ B, U ∩ C))
      (fun U _ ↦ Finset.mem_product.mpr
        ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
         Finset.mem_powerset.mpr Finset.inter_subset_right⟩)
      (fun U₁ h₁ U₂ h₂ heq ↦ by
        obtain ⟨heq1, heq2⟩ := Prod.mk.inj heq
        have h1 : U₁ = U₁ ∩ B ∪ U₁ ∩ C := by
          rw [← Finset.inter_union_distrib_left,
            Finset.inter_eq_left.mpr (Finset.mem_powerset.mp h₁)]
        have h2 : U₂ = U₂ ∩ B ∪ U₂ ∩ C := by
          rw [← Finset.inter_union_distrib_left,
            Finset.inter_eq_left.mpr (Finset.mem_powerset.mp h₂)]
        rw [h1, h2, heq1, heq2])
      (fun ⟨U₁, U₂⟩ h ↦ by
        obtain ⟨h₁, h₂⟩ := Finset.mem_product.mp h
        have s1 := Finset.mem_powerset.mp h₁; have s2 := Finset.mem_powerset.mp h₂
        refine ⟨U₁ ∪ U₂, Finset.mem_powerset.mpr (Finset.union_subset_union s1 s2), ?_⟩
        have d1 : U₂ ∩ B = ∅ :=
          Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_of_subset_left s2 hd.symm)
        have d2 : U₁ ∩ C = ∅ :=
          Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_of_subset_left s1 hd)
        simp [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr s1,
          Finset.inter_eq_left.mpr s2, d1, d2])
      (fun U hU ↦ hfg U (Finset.mem_powerset.mp hU))
  -- Single-edge survival probability over `(M'_e ⊆ midsOf e, E'_e ⊆ edgesOf e)`
  have hedge_fail : ∀ e ∈ X.G.F,
      (∑ M' ∈ (midsOf e).powerset, ∑ E' ∈ (edgesOf e).powerset,
        phi ^ M'.card * (1 - phi) ^ ((midsOf e).card - M'.card) *
        (eta ^ E'.card * (1 - eta) ^ ((edgesOf e).card - E'.card)) *
        (if isActive M' E' e then 0 else 1)) = fail e := by
    intro e heF
    have he_ne : e.1 ≠ e.2 := (X.G.valid heF).2.2.ne
    have hind : ∀ (c : ℕ),
        let mSet := (Finset.range c).image (midV e)
        let eSet := (Finset.range c).biUnion fun t ↦ {(e.1, midV e t), (e.2, midV e t)}
        (∑ M' ∈ mSet.powerset, ∑ E' ∈ eSet.powerset,
          phi ^ M'.card * (1 - phi) ^ (mSet.card - M'.card) *
          (eta ^ E'.card * (1 - eta) ^ (eSet.card - E'.card)) *
          (if ∃ t < c, midV e t ∈ M' ∧ (e.1, midV e t) ∈ E' ∧ (e.2, midV e t) ∈ E'
           then 0 else 1)) = (1 - phi * eta ^ 2) ^ c := by
      intro c
      induction c with
      | zero => simp
      | succ c ih =>
        set m₀ := (Finset.range c).image (midV e)
        set e₀ := (Finset.range c).biUnion fun t ↦ {(e.1, midV e t), (e.2, midV e t)}
        set mc : Finset ℕ := {midV e c}
        set ec : Finset (ℕ × ℕ) := {(e.1, midV e c), (e.2, midV e c)}
        have hdm : Disjoint m₀ mc := by
          simp only [m₀, mc, Finset.disjoint_singleton_right, Finset.mem_image, Finset.mem_range,
            midV, not_exists, not_and]; omega
        have hde : Disjoint e₀ ec := by
          rw [Finset.disjoint_left]
          intro f hf1 hf2
          obtain ⟨t, ht, h1⟩ := Finset.mem_biUnion.mp hf1
          have ht' := Finset.mem_range.mp ht
          simp only [ec, Finset.mem_insert, Finset.mem_singleton] at h1 hf2
          have h12 : f.2 = midV e t := by rcases h1 with h1 | h1 <;> rw [h1]
          have h22 : f.2 = midV e c := by rcases hf2 with h2 | h2 <;> rw [h2]
          dsimp only [midV] at h12 h22; omega
        have hm_eq : (Finset.range (c + 1)).image (midV e) = m₀ ∪ mc := by
          rw [Finset.range_add_one, Finset.image_insert, Finset.union_comm]; rfl
        have he_eq : ((Finset.range (c + 1)).biUnion fun t ↦
            {(e.1, midV e t), (e.2, midV e t)}) = e₀ ∪ ec := by
          rw [Finset.range_add_one, Finset.biUnion_insert, Finset.union_comm]
        have hsingle : (∑ M₂ ∈ mc.powerset, ∑ E₂ ∈ ec.powerset,
            phi ^ M₂.card * (1 - phi) ^ (mc.card - M₂.card) *
            (eta ^ E₂.card * (1 - eta) ^ (ec.card - E₂.card)) *
            (if midV e c ∈ M₂ ∧ (e.1, midV e c) ∈ E₂ ∧ (e.2, midV e c) ∈ E₂ then 0 else 1)) =
            1 - phi * eta ^ 2 := by
          have htot : (∑ M₂ ∈ mc.powerset, ∑ E₂ ∈ ec.powerset,
              phi ^ M₂.card * (1 - phi) ^ (mc.card - M₂.card) *
              (eta ^ E₂.card * (1 - eta) ^ (ec.card - E₂.card))) = 1 := by
            calc _ = (∑ M₂ ∈ mc.powerset, phi ^ M₂.card * (1 - phi) ^ (mc.card - M₂.card)) *
                  (∑ E₂ ∈ ec.powerset, eta ^ E₂.card * (1 - eta) ^ (ec.card - E₂.card)) := by
                  simp_rw [Finset.sum_mul, Finset.mul_sum]
              _ = 1 := by simp [sum_powerset_bernoulli]
          have hcard_ec : ec.card = 2 := Finset.card_pair (by simp [he_ne])
          have hsub : (∑ M₂ ∈ mc.powerset, ∑ E₂ ∈ ec.powerset,
              phi ^ M₂.card * (1 - phi) ^ (mc.card - M₂.card) *
              (eta ^ E₂.card * (1 - eta) ^ (ec.card - E₂.card)) *
              (if midV e c ∈ M₂ ∧ (e.1, midV e c) ∈ E₂ ∧ (e.2, midV e c) ∈ E₂ then 1 else 0)) =
              phi * eta ^ 2 := by
            rw [Finset.sum_eq_single mc (fun M₂ hM₂ hne ↦ Finset.sum_eq_zero fun E₂ _ ↦ by
                have hnm : midV e c ∉ M₂ := fun hm ↦ hne (Finset.Subset.antisymm
                  (Finset.mem_powerset.mp hM₂) (Finset.singleton_subset_iff.mpr hm))
                simp [hnm]) (by simp),
              Finset.sum_eq_single ec (fun E₂ hE₂ hne ↦ by
                have hnb : ¬ ((e.1, midV e c) ∈ E₂ ∧ (e.2, midV e c) ∈ E₂) := fun ⟨h1, h2⟩ ↦
                  hne (Finset.Subset.antisymm (Finset.mem_powerset.mp hE₂) fun x hx ↦ by
                    rcases Finset.mem_insert.mp hx with rfl | hx'
                    · exact h1
                    · rw [Finset.mem_singleton.mp hx']; exact h2)
                simp [hnb]) (by simp)]
            simp [mc, ec, hcard_ec]
          linarith [show (∑ M₂ ∈ mc.powerset, ∑ E₂ ∈ ec.powerset,
              phi ^ M₂.card * (1 - phi) ^ (mc.card - M₂.card) *
              (eta ^ E₂.card * (1 - eta) ^ (ec.card - E₂.card)) *
              (if midV e c ∈ M₂ ∧ (e.1, midV e c) ∈ E₂ ∧ (e.2, midV e c) ∈ E₂ then 0 else 1)) +
            (∑ M₂ ∈ mc.powerset, ∑ E₂ ∈ ec.powerset,
              phi ^ M₂.card * (1 - phi) ^ (mc.card - M₂.card) *
              (eta ^ E₂.card * (1 - eta) ^ (ec.card - E₂.card)) *
              (if midV e c ∈ M₂ ∧ (e.1, midV e c) ∈ E₂ ∧ (e.2, midV e c) ∈ E₂ then 1 else 0)) =
            (∑ M₂ ∈ mc.powerset, ∑ E₂ ∈ ec.powerset,
              phi ^ M₂.card * (1 - phi) ^ (mc.card - M₂.card) *
              (eta ^ E₂.card * (1 - eta) ^ (ec.card - E₂.card))) by
            simp_rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
              split_ifs <;> ring]
        dsimp only
        rw [hm_eq, he_eq]
        let gM (M₁ M₂ : Finset ℕ) : ℚ :=
          ∑ E₁ ∈ e₀.powerset, ∑ E₂ ∈ ec.powerset,
            (phi ^ M₁.card * (1 - phi) ^ (m₀.card - M₁.card) *
              (eta ^ E₁.card * (1 - eta) ^ (e₀.card - E₁.card)) *
              (if ∃ t < c, midV e t ∈ M₁ ∧ (e.1, midV e t) ∈ E₁ ∧ (e.2, midV e t) ∈ E₁
               then 0 else 1)) *
            (phi ^ M₂.card * (1 - phi) ^ (mc.card - M₂.card) *
              (eta ^ E₂.card * (1 - eta) ^ (ec.card - E₂.card)) *
              (if midV e c ∈ M₂ ∧ (e.1, midV e c) ∈ E₂ ∧ (e.2, midV e c) ∈ E₂
               then 0 else 1))
        refine Eq.trans ?_ (show (∑ M₁ ∈ m₀.powerset, ∑ M₂ ∈ mc.powerset, gM M₁ M₂) =
            (1 - phi * eta ^ 2) ^ (c + 1) from ?_)
        swap
        · have hfac : (∑ M₁ ∈ m₀.powerset, ∑ M₂ ∈ mc.powerset, gM M₁ M₂) =
              (∑ M₁ ∈ m₀.powerset, ∑ E₁ ∈ e₀.powerset,
                phi ^ M₁.card * (1 - phi) ^ (m₀.card - M₁.card) *
                (eta ^ E₁.card * (1 - eta) ^ (e₀.card - E₁.card)) *
                (if ∃ t < c, midV e t ∈ M₁ ∧ (e.1, midV e t) ∈ E₁ ∧ (e.2, midV e t) ∈ E₁
                 then 0 else 1)) *
              (∑ M₂ ∈ mc.powerset, ∑ E₂ ∈ ec.powerset,
                phi ^ M₂.card * (1 - phi) ^ (mc.card - M₂.card) *
                (eta ^ E₂.card * (1 - eta) ^ (ec.card - E₂.card)) *
                (if midV e c ∈ M₂ ∧ (e.1, midV e c) ∈ E₂ ∧ (e.2, midV e c) ∈ E₂
                 then 0 else 1)) := by
            dsimp only [gM]
            simp_rw [Finset.sum_mul, Finset.mul_sum]
            exact Finset.sum_congr rfl fun M₁ _ ↦ Finset.sum_comm
          rw [hfac, ih, hsingle, ← pow_succ]
        · refine hsplit_pow hdm gM fun M hM ↦ ?_
          refine hsplit_pow hde _ fun E hE ↦ ?_
          set M₁ := M ∩ m₀; set M₂ := M ∩ mc
          set E₁ := E ∩ e₀; set E₂ := E ∩ ec
          have hM_u : M = M₁ ∪ M₂ := by
            rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hM]
          have hE_u : E = E₁ ∪ E₂ := by
            rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hE]
          have hMc : M.card = M₁.card + M₂.card := by
            rw [hM_u]; exact Finset.card_union_of_disjoint
              (hdm.mono Finset.inter_subset_right Finset.inter_subset_right)
          have hEc : E.card = E₁.card + E₂.card := by
            rw [hE_u]; exact Finset.card_union_of_disjoint
              (hde.mono Finset.inter_subset_right Finset.inter_subset_right)
          have hMs : (m₀ ∪ mc).card - M.card = (m₀.card - M₁.card) + (mc.card - M₂.card) := by
            rw [Finset.card_union_of_disjoint hdm, hMc]
            have h1 : M₁.card ≤ m₀.card := Finset.card_le_card Finset.inter_subset_right
            have h2 : M₂.card ≤ mc.card := Finset.card_le_card Finset.inter_subset_right
            omega
          have hEs : (e₀ ∪ ec).card - E.card = (e₀.card - E₁.card) + (ec.card - E₂.card) := by
            rw [Finset.card_union_of_disjoint hde, hEc]
            have h1 : E₁.card ≤ e₀.card := Finset.card_le_card Finset.inter_subset_right
            have h2 : E₂.card ≤ ec.card := Finset.card_le_card Finset.inter_subset_right
            omega
          have hiff : (∃ t < c + 1, midV e t ∈ M ∧ (e.1, midV e t) ∈ E ∧ (e.2, midV e t) ∈ E) ↔
              (∃ t < c, midV e t ∈ M₁ ∧ (e.1, midV e t) ∈ E₁ ∧ (e.2, midV e t) ∈ E₁) ∨
              (midV e c ∈ M₂ ∧ (e.1, midV e c) ∈ E₂ ∧ (e.2, midV e c) ∈ E₂) := by
            constructor
            · rintro ⟨t, ht, h1, h2, h3⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt | rfl
              · exact Or.inl ⟨t, hlt,
                  Finset.mem_inter.mpr ⟨h1, Finset.mem_image_of_mem _ (Finset.mem_range.mpr hlt)⟩,
                  Finset.mem_inter.mpr ⟨h2, Finset.mem_biUnion.mpr ⟨t, Finset.mem_range.mpr hlt,
                    by simp⟩⟩,
                  Finset.mem_inter.mpr ⟨h3, Finset.mem_biUnion.mpr ⟨t, Finset.mem_range.mpr hlt,
                    by simp⟩⟩⟩
              · exact Or.inr ⟨Finset.mem_inter.mpr ⟨h1, by simp [mc]⟩,
                  Finset.mem_inter.mpr ⟨h2, by simp [ec]⟩,
                  Finset.mem_inter.mpr ⟨h3, by simp [ec]⟩⟩
            · rintro (⟨t, hlt, h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
              · exact ⟨t, by omega, (Finset.mem_inter.mp h1).1, (Finset.mem_inter.mp h2).1,
                  (Finset.mem_inter.mp h3).1⟩
              · exact ⟨c, by omega, (Finset.mem_inter.mp h1).1, (Finset.mem_inter.mp h2).1,
                  (Finset.mem_inter.mp h3).1⟩
          have hite : (if ∃ t < c + 1, midV e t ∈ M ∧ (e.1, midV e t) ∈ E ∧ (e.2, midV e t) ∈ E
              then (0 : ℚ) else 1) =
              (if ∃ t < c, midV e t ∈ M₁ ∧ (e.1, midV e t) ∈ E₁ ∧ (e.2, midV e t) ∈ E₁
               then 0 else 1) *
              (if midV e c ∈ M₂ ∧ (e.1, midV e c) ∈ E₂ ∧ (e.2, midV e c) ∈ E₂
               then 0 else 1) := by
            simp only [hiff]
            by_cases p1 : ∃ t < c, midV e t ∈ M₁ ∧ (e.1, midV e t) ∈ E₁ ∧ (e.2, midV e t) ∈ E₁ <;>
              by_cases p2 : midV e c ∈ M₂ ∧ (e.1, midV e c) ∈ E₂ ∧ (e.2, midV e c) ∈ E₂ <;>
              simp [p1, p2]
          rw [hMs, hEs, hMc, hEc, hite, pow_add, pow_add, pow_add, pow_add]
          ring
    exact hind (mult e)
  have hedge_act : ∀ (e : ℕ × ℕ), e ∈ X.G.F → ∀ (b : Bool),
      (∑ M' ∈ (midsOf e).powerset, ∑ E' ∈ (edgesOf e).powerset,
        phi ^ M'.card * (1 - phi) ^ ((midsOf e).card - M'.card) *
        (eta ^ E'.card * (1 - eta) ^ ((edgesOf e).card - E'.card)) *
        (if decide (isActive M' E' e) = b then 1 else 0)) =
      if b then 1 - fail e else fail e := by
    intro e heF b
    cases b with
    | false =>
      simpa using hedge_fail e heF
    | true =>
      have htot : (∑ M' ∈ (midsOf e).powerset, ∑ E' ∈ (edgesOf e).powerset,
          phi ^ M'.card * (1 - phi) ^ ((midsOf e).card - M'.card) *
          (eta ^ E'.card * (1 - eta) ^ ((edgesOf e).card - E'.card))) = 1 := by
        calc _ = (∑ M' ∈ (midsOf e).powerset,
                phi ^ M'.card * (1 - phi) ^ ((midsOf e).card - M'.card)) *
              (∑ E' ∈ (edgesOf e).powerset,
                eta ^ E'.card * (1 - eta) ^ ((edgesOf e).card - E'.card)) := by
              simp_rw [Finset.sum_mul, Finset.mul_sum]
          _ = 1 := by simp [sum_powerset_bernoulli]
      have hf := hedge_fail e heF
      have hadd : (∑ M' ∈ (midsOf e).powerset, ∑ E' ∈ (edgesOf e).powerset,
          phi ^ M'.card * (1 - phi) ^ ((midsOf e).card - M'.card) *
          (eta ^ E'.card * (1 - eta) ^ ((edgesOf e).card - E'.card)) *
          (if decide (isActive M' E' e) = true then 1 else 0)) +
          (∑ M' ∈ (midsOf e).powerset, ∑ E' ∈ (edgesOf e).powerset,
          phi ^ M'.card * (1 - phi) ^ ((midsOf e).card - M'.card) *
          (eta ^ E'.card * (1 - eta) ^ ((edgesOf e).card - E'.card)) *
          (if isActive M' E' e then 0 else 1)) = 1 := by
        conv_rhs => rw [← htot]
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun M' _ ↦ by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun E' _ ↦ by
            by_cases h : isActive M' E' e <;> simp [h]
      simp only [↓reduceIte]; linarith
  -- Induct over `F₀ ⊆ X.G.F` to evaluate the joint distribution of `F₀.filter (isActive M' E')`
  have hjoint : ∀ (F₀ : Finset (ℕ × ℕ)), F₀ ⊆ X.G.F → ∀ A ∈ F₀.powerset,
      (∑ M' ∈ (F₀.biUnion midsOf).powerset, ∑ E' ∈ (F₀.biUnion edgesOf).powerset,
        phi ^ M'.card * (1 - phi) ^ ((F₀.biUnion midsOf).card - M'.card) *
        (eta ^ E'.card * (1 - eta) ^ ((F₀.biUnion edgesOf).card - E'.card)) *
        (if F₀.filter (isActive M' E') = A then 1 else 0)) =
      (∏ e ∈ A, (1 - fail e)) * (∏ e ∈ F₀ \ A, fail e) := by
    intro F₀
    induction F₀ using Finset.induction_on with
    | empty =>
      intro _ A hA
      rw [Finset.mem_powerset, Finset.subset_empty] at hA; subst hA; simp
    | @insert e F₀ he ih =>
      intro hsub A hA
      have heF : e ∈ X.G.F := hsub (Finset.mem_insert_self e F₀)
      have hF₀ : F₀ ⊆ X.G.F := (Finset.subset_insert e F₀).trans hsub
      have hAsub : A ⊆ insert e F₀ := Finset.mem_powerset.mp hA
      have hdm : Disjoint (midsOf e) (F₀.biUnion midsOf) := by
        rw [Finset.disjoint_biUnion_right]
        exact fun e' he' ↦ hdisj_mids heF (hF₀ he') (fun h ↦ he (h ▸ he'))
      have hde : Disjoint (edgesOf e) (F₀.biUnion edgesOf) := by
        rw [Finset.disjoint_biUnion_right]
        exact fun e' he' ↦ hdisj_edges heF (hF₀ he') (fun h ↦ he (h ▸ he'))
      have hact_loc : ∀ {e' M E}, e' ∈ X.G.F →
          (isActive M E e' ↔ isActive (M ∩ midsOf e') (E ∩ edgesOf e') e') := by
        intro e' M E _
        simp only [isActive, Finset.mem_inter]
        refine exists_congr fun t ↦ and_congr_right fun ht ↦ ?_
        have hm : midV e' t ∈ midsOf e' := Finset.mem_image_of_mem _ (Finset.mem_range.mpr ht)
        have h1 : (e'.1, midV e' t) ∈ edgesOf e' :=
          Finset.mem_biUnion.mpr ⟨t, Finset.mem_range.mpr ht, by simp⟩
        have h2 : (e'.2, midV e' t) ∈ edgesOf e' :=
          Finset.mem_biUnion.mpr ⟨t, Finset.mem_range.mpr ht, by simp⟩
        tauto
      set b : Bool := decide (e ∈ A)
      set A₀ : Finset (ℕ × ℕ) := A.erase e
      have hA₀ : A₀ ∈ F₀.powerset := Finset.mem_powerset.mpr fun x hx ↦ by
        obtain ⟨hne, hxA⟩ := Finset.mem_erase.mp hx
        exact (Finset.mem_insert.mp (hAsub hxA)).resolve_left hne
      rw [Finset.biUnion_insert, Finset.biUnion_insert,
        hsplit_pow hdm (fun M₁ M₂ ↦
          ∑ E₁ ∈ (edgesOf e).powerset, ∑ E₂ ∈ (F₀.biUnion edgesOf).powerset,
            (phi ^ M₁.card * (1 - phi) ^ ((midsOf e).card - M₁.card) *
              (eta ^ E₁.card * (1 - eta) ^ ((edgesOf e).card - E₁.card)) *
              (if decide (isActive M₁ E₁ e) = b then 1 else 0)) *
            (phi ^ M₂.card * (1 - phi) ^ ((F₀.biUnion midsOf).card - M₂.card) *
              (eta ^ E₂.card * (1 - eta) ^ ((F₀.biUnion edgesOf).card - E₂.card)) *
              (if F₀.filter (isActive M₂ E₂) = A₀ then 1 else 0)))]
      · refine Eq.trans (b := (if b then 1 - fail e else fail e) *
            ((∏ x ∈ A₀, (1 - fail x)) * (∏ x ∈ F₀ \ A₀, fail x)))
          (by
            rw [← hedge_act e heF b, ← ih hF₀ A₀ hA₀]
            simp_rw [Finset.sum_mul, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm) ?_
        by_cases heA : e ∈ A
        · have heA₀ : e ∉ A₀ := Finset.notMem_erase e A
          have hAeq : A = insert e A₀ := (Finset.insert_erase heA).symm
          have hsdiff : insert e F₀ \ A = F₀ \ A₀ := by
            ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, A₀]
            by_cases hxe : x = e <;> simp [hxe, heA, he]
          simp only [b, heA, decide_true, ↓reduceIte, hsdiff]
          conv_rhs => rw [hAeq, Finset.prod_insert heA₀]
          ring
        · have hA₀_eq : A₀ = A := Finset.erase_eq_of_notMem heA
          have hsdiff : insert e F₀ \ A = insert e (F₀ \ A) :=
            Finset.insert_sdiff_of_notMem F₀ heA
          have henot : e ∉ F₀ \ A := fun h ↦ he (Finset.mem_sdiff.mp h).1
          simp only [b, heA, decide_false, Bool.false_eq_true, ↓reduceIte, hA₀_eq, hsdiff,
            Finset.prod_insert henot]
          ring
      · intro M hM
        refine hsplit_pow hde _ fun E hE ↦ ?_
        set M₁ := M ∩ midsOf e; set M₂ := M ∩ F₀.biUnion midsOf
        set E₁ := E ∩ edgesOf e; set E₂ := E ∩ F₀.biUnion edgesOf
        have hMc : M.card = M₁.card + M₂.card := by
          have : M = M₁ ∪ M₂ := by
            rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hM]
          conv_lhs => rw [this]
          exact Finset.card_union_of_disjoint
            (hdm.mono Finset.inter_subset_right Finset.inter_subset_right)
        have hEc : E.card = E₁.card + E₂.card := by
          have : E = E₁ ∪ E₂ := by
            rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hE]
          conv_lhs => rw [this]
          exact Finset.card_union_of_disjoint
            (hde.mono Finset.inter_subset_right Finset.inter_subset_right)
        have hMs : (midsOf e ∪ F₀.biUnion midsOf).card - M.card =
            ((midsOf e).card - M₁.card) + ((F₀.biUnion midsOf).card - M₂.card) := by
          rw [Finset.card_union_of_disjoint hdm, hMc]
          have h1 : M₁.card ≤ (midsOf e).card := Finset.card_le_card Finset.inter_subset_right
          have h2 : M₂.card ≤ (F₀.biUnion midsOf).card :=
            Finset.card_le_card Finset.inter_subset_right
          omega
        have hEs : (edgesOf e ∪ F₀.biUnion edgesOf).card - E.card =
            ((edgesOf e).card - E₁.card) + ((F₀.biUnion edgesOf).card - E₂.card) := by
          rw [Finset.card_union_of_disjoint hde, hEc]
          have h1 : E₁.card ≤ (edgesOf e).card := Finset.card_le_card Finset.inter_subset_right
          have h2 : E₂.card ≤ (F₀.biUnion edgesOf).card :=
            Finset.card_le_card Finset.inter_subset_right
          omega
        have he_iff : isActive M E e ↔ isActive M₁ E₁ e := by
          rw [hact_loc heF, hact_loc (M := M₁) (E := E₁) heF]
        have hF_eq : F₀.filter (isActive M E) = F₀.filter (isActive M₂ E₂) := by
          refine Finset.filter_congr fun e' he' ↦ ?_
          rw [hact_loc (hF₀ he'), hact_loc (M := M₂) (hF₀ he')]
          have sm : midsOf e' ⊆ F₀.biUnion midsOf := fun x hx ↦ Finset.mem_biUnion.mpr ⟨e', he', hx⟩
          have se : edgesOf e' ⊆ F₀.biUnion edgesOf :=
            fun x hx ↦ Finset.mem_biUnion.mpr ⟨e', he', hx⟩
          simp [M₂, E₂, Finset.inter_assoc, Finset.inter_eq_right.mpr sm,
            Finset.inter_eq_right.mpr se]
        have hfilt_iff : ((insert e F₀).filter (isActive M E) = A) ↔
            (decide (isActive M₁ E₁ e) = b ∧ F₀.filter (isActive M₂ E₂) = A₀) := by
          rw [Finset.filter_insert, hF_eq]
          simp only [he_iff]
          constructor
          · intro hfilt
            have hbe : decide (isActive M₁ E₁ e) = b := by
              dsimp [b]; rw [← hfilt]; split_ifs with h <;> simp [h, he]
            refine ⟨hbe, ?_⟩
            dsimp [A₀]; rw [← hfilt]
            split_ifs with h
            · exact (Finset.erase_insert fun hm ↦ he (Finset.mem_filter.mp hm).1).symm
            · exact (Finset.erase_eq_of_notMem fun hm ↦ he (Finset.mem_filter.mp hm).1).symm
          · rintro ⟨hbe, hfe⟩
            rw [hfe]
            by_cases heA : e ∈ A
            · have ha : isActive M₁ E₁ e := by simpa [b, heA] using hbe
              rw [ite_eq_left ha]; exact Finset.insert_erase heA
            · have ha : ¬ isActive M₁ E₁ e := by simpa [b, heA] using hbe
              rw [ite_eq_right ha]; exact Finset.erase_eq_of_notMem heA
        have hite : (if (insert e F₀).filter (isActive M E) = A then (1 : ℚ) else 0) =
            (if decide (isActive M₁ E₁ e) = b then 1 else 0) *
            (if F₀.filter (isActive M₂ E₂) = A₀ then 1 else 0) := by
          simp only [hfilt_iff]
          by_cases p1 : decide (isActive M₁ E₁ e) = b <;>
            by_cases p2 : F₀.filter (isActive M₂ E₂) = A₀ <;>
            simp [p1, p2]
        rw [hMs, hEs, hMc, hEc, hite, pow_add, pow_add, pow_add, pow_add]
        ring
  -- Assemble the full sum
  rw [ustconProb, hYr.1, hYr.2]
  simp_rw [ustconWeight, hYW, hYF]
  rw [hsplit_pow hdisj_core_mids (fun V' M' ↦
    phi ^ V'.card * (1 - phi) ^ (X.G.W.card - V'.card) *
    ∑ E' ∈ (X.G.F.biUnion edgesOf).powerset,
      phi ^ M'.card * (1 - phi) ^ ((X.G.F.biUnion midsOf).card - M'.card) *
      (eta ^ E'.card * (1 - eta) ^ ((X.G.F.biUnion edgesOf).card - E'.card)) *
      (if graphConn V' (activeSet M' E') X.r X.s then 1 else 0))]
  · refine Finset.sum_congr rfl fun V' _ ↦ ?_
    rw [← Finset.mul_sum]
    congr 1
    have hpart : ∀ M' ∈ (X.G.F.biUnion midsOf).powerset,
        ∀ E' ∈ (X.G.F.biUnion edgesOf).powerset,
        (if graphConn V' (activeSet M' E') X.r X.s then (1 : ℚ) else 0) =
        ∑ A ∈ X.G.F.powerset,
          (if activeSet M' E' = A then 1 else 0) * (if graphConn V' A X.r X.s then 1 else 0) := by
      intro M' _ E' _
      rw [Finset.sum_eq_single (activeSet M' E')
        (fun A _ hne ↦ by simp [hne.symm])
        (fun h ↦ absurd (Finset.mem_powerset.mpr (Finset.filter_subset _ _)) h)]
      simp
    have hrw : (∑ M' ∈ (X.G.F.biUnion midsOf).powerset, ∑ E' ∈ (X.G.F.biUnion edgesOf).powerset,
        phi ^ M'.card * (1 - phi) ^ ((X.G.F.biUnion midsOf).card - M'.card) *
        (eta ^ E'.card * (1 - eta) ^ ((X.G.F.biUnion edgesOf).card - E'.card)) *
        (if graphConn V' (activeSet M' E') X.r X.s then 1 else 0)) =
        ∑ A ∈ X.G.F.powerset,
          (∑ M' ∈ (X.G.F.biUnion midsOf).powerset, ∑ E' ∈ (X.G.F.biUnion edgesOf).powerset,
            phi ^ M'.card * (1 - phi) ^ ((X.G.F.biUnion midsOf).card - M'.card) *
            (eta ^ E'.card * (1 - eta) ^ ((X.G.F.biUnion edgesOf).card - E'.card)) *
            (if activeSet M' E' = A then 1 else 0)) *
          (if graphConn V' A X.r X.s then 1 else 0) := by
      calc _ = ∑ M' ∈ (X.G.F.biUnion midsOf).powerset, ∑ E' ∈ (X.G.F.biUnion edgesOf).powerset,
            ∑ A ∈ X.G.F.powerset,
              phi ^ M'.card * (1 - phi) ^ ((X.G.F.biUnion midsOf).card - M'.card) *
              (eta ^ E'.card * (1 - eta) ^ ((X.G.F.biUnion edgesOf).card - E'.card)) *
              (if activeSet M' E' = A then 1 else 0) *
              (if graphConn V' A X.r X.s then 1 else 0) :=
            Finset.sum_congr rfl fun M' hM' ↦ Finset.sum_congr rfl fun E' hE' ↦ by
              rw [hpart M' hM' E' hE', Finset.mul_sum]
              exact Finset.sum_congr rfl fun A _ ↦ by ring
        _ = _ := by
            trans ∑ M' ∈ (X.G.F.biUnion midsOf).powerset, ∑ A ∈ X.G.F.powerset,
              ∑ E' ∈ (X.G.F.biUnion edgesOf).powerset,
                phi ^ M'.card * (1 - phi) ^ ((X.G.F.biUnion midsOf).card - M'.card) *
                (eta ^ E'.card * (1 - eta) ^ ((X.G.F.biUnion edgesOf).card - E'.card)) *
                (if activeSet M' E' = A then 1 else 0) *
                (if graphConn V' A X.r X.s then 1 else 0)
            · exact Finset.sum_congr rfl fun M' _ ↦ Finset.sum_comm
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun A _ ↦ ?_
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun M' _ ↦ (Finset.sum_mul _ _ _).symm
    rw [hrw]
    exact Finset.sum_congr rfl fun A hA ↦ by rw [hjoint X.G.F Finset.Subset.rfl A hA]
  · intro U hU
    set V' := U ∩ X.G.W; set M' := U ∩ X.G.F.biUnion midsOf
    have hUeq : U = V' ∪ M' := by
      rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hU]
    have hUc : U.card = V'.card + M'.card := by
      conv_lhs => rw [hUeq]
      exact Finset.card_union_of_disjoint
        (hdisj_core_mids.mono Finset.inter_subset_right Finset.inter_subset_right)
    have hUs : (X.G.W ∪ X.G.F.biUnion midsOf).card - U.card =
        (X.G.W.card - V'.card) + ((X.G.F.biUnion midsOf).card - M'.card) := by
      rw [Finset.card_union_of_disjoint hdisj_core_mids, hUc]
      have h1 : V'.card ≤ X.G.W.card := Finset.card_le_card Finset.inter_subset_right
      have h2 : M'.card ≤ (X.G.F.biUnion midsOf).card :=
        Finset.card_le_card Finset.inter_subset_right
      omega
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun E' hE' ↦ ?_
    have hc := hconn_iff (Finset.inter_subset_right : V' ⊆ _)
      (Finset.inter_subset_right : M' ⊆ _) (Finset.mem_powerset.mp hE')
    rw [hUs, hUc, pow_add, pow_add]
    conv_lhs => rw [hUeq]
    by_cases hg : graphConn V' (activeSet M' E') X.r X.s
    · have hg' : graphConn (V' ∪ M') E' X.r X.s := hc.mpr hg
      simp only [hg', hg, ↓reduceIte]; ring
    · have hg' : ¬ graphConn (V' ∪ M') E' X.r X.s := fun h ↦ hg (hc.mp h)
      simp [hg', hg]

/-- Polynomial-time computability of `subdivideGraph` given a polynomial-time stride `S` (in unary)
and multiplicity function `mult` (in unary). -/
theorem computableInPolyTime_subdivideGraph {α : Type} {encA : α ↪ List Bool}
    {X : α → ProbUSTCONInput} {S : α → ℕ} {mult : α × (ℕ × ℕ) → ℕ}
    (hX : ComputableInPolyTime X encA encProbUSTCON)
    (hS : ComputableInPolyTime S encA encUnary)
    (hmult : ComputableInPolyTime mult (encPair encA (encPair encNat encNat)) encUnary) :
    ComputableInPolyTime (fun a ↦ subdivideGraph (X a) (S a) (fun e ↦ mult (a, e)))
      encA encProbUSTCON := by
  have hG := (ComputableInPolyTime.fst encFinSimpleGraph (encPair encNat encNat)).comp hX
  have hrs := (ComputableInPolyTime.snd encFinSimpleGraph (encPair encNat encNat)).comp hX
  have hws := computableInPolyTime_graphVertices.comp hG
  have hes := computableInPolyTime_graphEdges.comp hG
  have hmax : ComputableInPolyTime (fun l : List ℕ ↦ l.foldl max 0) (encList encNat) encNat := by
    have hstep : ComputableInPolyTime (fun p : ℕ × ℕ ↦ max p.1 p.2)
        (encPair encNat encNat) encNat :=
      ((ComputableInPolyTime.binary_lt' (ComputableInPolyTime.fst _ _)
        (ComputableInPolyTime.snd _ _)).ite' (ComputableInPolyTime.snd _ _)
        (ComputableInPolyTime.fst _ _)).of_enc_eq fun ⟨x, y⟩ ↦ by
        congr 1; by_cases h : x < y <;> simp [h, max_def] <;> omega
    refine ComputableInPolyTime.foldl'
      (encA := encNat) (encL := encList encNat) (encB := encNat)
      ComputableInPolyTime.id' (ComputableInPolyTime.const 0) hstep
      (B := fun l ↦ (encList encNat l).length) .self fun l i _ ↦ ?_
    have hbd : ∀ (xs : List ℕ) (acc : ℕ), (encNat acc).length ≤ (encList encNat l).length →
        (∀ x ∈ xs, (encNat x).length ≤ (encList encNat l).length) →
        (encNat (xs.foldl max acc)).length ≤ (encList encNat l).length := by
      intro xs
      induction xs with
      | nil => intro acc hacc _; exact hacc
      | cons x xs ih =>
        intro acc hacc hxs
        exact ih (max acc x)
          (by rcases max_choice acc x with h | h <;> rw [h] <;>
            [exact hacc; exact hxs x List.mem_cons_self])
          fun y hy ↦ hxs y (List.mem_cons_of_mem x hy)
    exact hbd (l.take i) 0 (by simp) fun x hx ↦
      Turing.MultiTapeTM.length_le_encList_of_mem encNat (List.mem_of_mem_take hx)
  have hbase := ComputableInPolyTime.binary_add' (hmax.comp hws) (ComputableInPolyTime.const 1)
  let encEP := encPair (encPair encNat encNat) encUnary
  let encQ := encPair encA encEP
  have hcnt : ComputableInPolyTime
      (fun q : α × ((ℕ × ℕ) × ℕ) ↦ min (S q.1) (mult (q.1, q.2.1))) encQ encUnary := by
    have ha := ComputableInPolyTime.fst encA encEP
    have he := (ComputableInPolyTime.fst (encPair encNat encNat) encUnary).comp
      (ComputableInPolyTime.snd encA encEP)
    have hs := hS.comp ha
    have hm := hmult.comp (ha.prod he)
    exact ((ComputableInPolyTime.unary_le' hs hm).ite' hs hm).of_enc_eq fun _ ↦ by
      simp [min_def]
  have hmidId : ∀ {β : Type} {encB : β ↪ List Bool} {b p s t : β → ℕ},
      ComputableInPolyTime b encB encNat → ComputableInPolyTime p encB encUnary →
      ComputableInPolyTime s encB encUnary → ComputableInPolyTime t encB encUnary →
      ComputableInPolyTime (fun x ↦ b x + p x * s x + t x) encB encNat := fun hb hp hs ht ↦
    (ComputableInPolyTime.binary_add'
      (ComputableInPolyTime.binary_add' hb
        (ComputableInPolyTime.unary_to_binary.comp
          (ComputableInPolyTime.unary_mul.comp (hp.prod hs))))
      (ComputableInPolyTime.unary_to_binary.comp ht)).of_enc_eq fun _ ↦ rfl
  have hmidVs : ComputableInPolyTime
      (fun a : α ↦ ((X a).G.F.sort prodNatLe).zipIdx.flatMap fun p ↦
        (List.range (min (S a) (mult (a, p.1)))).map fun t ↦
          ((X a).G.W.sort (· ≤ ·)).foldl max 0 + 1 + p.2 * S a + t)
      encA (encList encNat) := by
    let stepV (a : α) (p : (ℕ × ℕ) × ℕ) : List ℕ :=
      (List.range (min (S a) (mult (a, p.1)))).map fun t ↦
        ((X a).G.W.sort (· ≤ ·)).foldl max 0 + 1 + p.2 * S a + t
    have hstepV : ComputableInPolyTime (fun q : α × ((ℕ × ℕ) × ℕ) ↦ stepV q.1 q.2)
        encQ (encList encNat) := by
      have hq1 := ComputableInPolyTime.fst encA encEP
      have hp2 := (ComputableInPolyTime.snd (encPair encNat encNat) encUnary).comp
        (ComputableInPolyTime.snd encA encEP)
      have hr1 := ComputableInPolyTime.fst encQ encUnary
      have ht := ComputableInPolyTime.snd encQ encUnary
      exact ComputableInPolyTime.mapWithInput
        (f := fun (q : α × ((ℕ × ℕ) × ℕ)) (t : ℕ) ↦
          ((X q.1).G.W.sort (· ≤ ·)).foldl max 0 + 1 + q.2.2 * S q.1 + t)
        (ComputableInPolyTime.range.comp hcnt)
        ((hmidId ((hbase.comp hq1).comp hr1) (hp2.comp hr1)
          ((hS.comp hq1).comp hr1) ht).of_enc_eq fun _ ↦ rfl)
    exact (((ComputableInPolyTime.flatten encNat).comp
      (ComputableInPolyTime.mapWithInput (f := stepV)
        ((ComputableInPolyTime.zipIdx (encPair encNat encNat)).comp hes) hstepV)).of_enc_eq
      fun _ ↦ rfl)
  have hmidEs : ComputableInPolyTime
      (fun a : α ↦ ((X a).G.F.sort prodNatLe).zipIdx.flatMap fun p ↦
        (List.range (min (S a) (mult (a, p.1)))).flatMap fun t ↦
          let m := ((X a).G.W.sort (· ≤ ·)).foldl max 0 + 1 + p.2 * S a + t
          [(p.1.1, m), (p.1.2, m)])
      encA (encList (encPair encNat encNat)) := by
    let stepE0 (q : α × ((ℕ × ℕ) × ℕ)) (t : ℕ) : List (ℕ × ℕ) :=
      let m := ((X q.1).G.W.sort (· ≤ ·)).foldl max 0 + 1 + q.2.2 * S q.1 + t
      [(q.2.1.1, m), (q.2.1.2, m)]
    let stepE (a : α) (p : (ℕ × ℕ) × ℕ) : List (ℕ × ℕ) :=
      (List.range (min (S a) (mult (a, p.1)))).flatMap (stepE0 (a, p))
    have hstepE : ComputableInPolyTime (fun q : α × ((ℕ × ℕ) × ℕ) ↦ stepE q.1 q.2)
        encQ (encList (encPair encNat encNat)) := by
      have hq1 := ComputableInPolyTime.fst encA encEP
      have hq2 := ComputableInPolyTime.snd encA encEP
      have he := (ComputableInPolyTime.fst (encPair encNat encNat) encUnary).comp hq2
      have hp2 := (ComputableInPolyTime.snd (encPair encNat encNat) encUnary).comp hq2
      have hr1 := ComputableInPolyTime.fst encQ encUnary
      have ht := ComputableInPolyTime.snd encQ encUnary
      have hm := hmidId ((hbase.comp hq1).comp hr1) (hp2.comp hr1) ((hS.comp hq1).comp hr1) ht
      have hx := ((ComputableInPolyTime.fst encNat encNat).comp he).comp hr1
      have hy := ((ComputableInPolyTime.snd encNat encNat).comp he).comp hr1
      have hc2 := (ComputableInPolyTime.cons (encPair encNat encNat)).comp
        ((hy.prod hm).prod (ComputableInPolyTime.const []))
      have hc1 := ((ComputableInPolyTime.cons (encPair encNat encNat)).comp
        ((hx.prod hm).prod hc2)).of_enc_eq fun _ ↦ rfl
      exact (((ComputableInPolyTime.flatten (encPair encNat encNat)).comp
        (ComputableInPolyTime.mapWithInput (f := stepE0)
          (ComputableInPolyTime.range.comp hcnt) hc1)).of_enc_eq fun _ ↦ rfl)
    exact (((ComputableInPolyTime.flatten (encPair encNat encNat)).comp
      (ComputableInPolyTime.mapWithInput (f := stepE)
        ((ComputableInPolyTime.zipIdx (encPair encNat encNat)).comp hes) hstepE)).of_enc_eq
      fun _ ↦ rfl)
  have hmkG := computableInPolyTime_mkFinSimpleGraph.comp
    (((ComputableInPolyTime.listAppend encNat).comp (hws.prod hmidVs)).prod hmidEs)
  exact (computableInPolyTime_mkProbUSTCON.comp (hmkG.prod hrs)).of_enc_eq fun _ ↦ rfl


end Papers.arxiv_2209_11177
