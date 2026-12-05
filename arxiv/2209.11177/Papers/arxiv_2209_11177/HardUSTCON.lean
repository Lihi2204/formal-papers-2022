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

public import Papers.arxiv_2209_11177.HardUSTCONEdge
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Foundations.Data.Nat.BinarySize
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# `#P`-Hardness of Vertex-Edge-Probabilistic `U-ST-CON` (Propositions 2.4, 2.5, 2.7 & Lemma 2.8)

Completes Section 2 (`prelim.tex:208–210`) and Appendix `apx:ustcon` (`ustcon.tex:1–382`) of Antoine
Amarilli, *"Uniform Reliability for Unbounded Homomorphism-Closed Graph Queries"*
(`arXiv:2209.11177`), proved solely under standard Lean axioms:

* **Proposition 2.7** (`\label{prp:hardp1}`, `ustcon.tex:33–169`):
  - `batchReducible_pp2dnf_ustconProb_edgeOne`, `batchReducible_sharpTwoSAT_ustconProb_edgeOne`,
    and `ustconProb_edgeOne_sharpPHard`: `#P`-hardness of `φ,1-U-ST-CON` for every rational
    `0 < φ < 1`;
  - `goodVertexSubsetCount` and `ustconProb_edgeOne_goodSubset_expansion`: Amarilli's
    internal-vertex subset expansion identity for `φ,1-U-ST-CON`.
* **Lemma 2.8** (`\label{lem:proba}`, `ustcon.tex:179–188`): rational union and denominator-power
  decay bounds `rat_prob_saturation_le` and `one_sub_rat_pow_den_mul_le`, reused in Section 5
  (Lemma 5.7); the real-logarithm form is proved in `Main.lean`.
* **Proposition 2.5** (`\label{prp:stconhard2}`, `ustcon.tex:7–12`): `ustconProb_sharpPHard_le` and
  `batchReducible_sharpTwoSAT_ustconProb`, establishing `#P`-hardness of `φ,η-U-ST-CON` for all
  rationals `0 < φ ≤ 1` and `0 < η ≤ 1` with `φ < 1 ∨ η < 1` via length-2 parallel-path edge
  saturation and nearest-integer rounding.
* **Proposition 2.4** (`\label{prp:stconhard}`, `prelim.tex:208–210`): `ustconProb_sharpPHard` for
  all rationals `0 < φ ≤ 1` and `0 < η < 1`.
-/

public section

namespace Papers.arxiv_2209_11177

open PaperLib PaperLib.Computability
open Cslib.Complexity Polynomial Turing.MultiTapeTM

/-! ### Proposition 2.7: `#P`-hardness of `φ,1-U-ST-CON` (`ustcon.tex:33–169`) -/

/-- Two-terminal undirected graph `Ĝ` built from a bipartite graph `G = (U, V, E)` by placing
`r = 0`, `s = 1`, left vertices `2 * u + 2` (`u ∈ U`), and right vertices `2 * v + 3` (`v ∈ V`),
with edges `{r, 2u+2}` (`u ∈ U`), `{2u+2, 2v+3}` (`(u, v) ∈ E`), and `{2v+3, s}` (`v ∈ V`). -/
def bipartiteToUSTCON (G : BipartiteGraph) : ProbUSTCONInput :=
  let us := (G.U.sort (· ≤ ·)).map fun u ↦ 2 * u + 2
  let vs := (G.V.sort (· ≤ ·)).map fun v ↦ 2 * v + 3
  let eL := us.map (0, ·)
  let eR := vs.map (1, ·)
  let eM := (G.E.sort prodNatLe).map fun e ↦ (2 * e.1 + 2, 2 * e.2 + 3)
  mkProbUSTCON (mkFinSimpleGraph (0 :: 1 :: (us ++ vs)) (eL ++ eR ++ eM)) 0 1

/-- Exact identity relating `φ,1-U-ST-CON` on `bipartiteToUSTCON G` to `(φ, 1, φ)-#PP2DNF`
on `G`. -/
theorem ustconProb_bipartiteToUSTCON (phi : ℚ) (G : BipartiteGraph) :
    ustconProb phi 1 (bipartiteToUSTCON G) = phi ^ 2 * pp2dnfProb phi 1 phi G := by
  classical
  set X := bipartiteToUSTCON G
  let Lset := G.U.image fun u ↦ 2 * u + 2
  let Rset := G.V.image fun v ↦ 2 * v + 3
  have hmk : X = ⟨mkFinSimpleGraph
      (0 :: 1 :: (((G.U.sort (· ≤ ·)).map fun u ↦ 2 * u + 2) ++
        ((G.V.sort (· ≤ ·)).map fun v ↦ 2 * v + 3)))
      ((((G.U.sort (· ≤ ·)).map fun u ↦ 2 * u + 2).map (0, ·)) ++
        (((G.V.sort (· ≤ ·)).map fun v ↦ 2 * v + 3).map (1, ·)) ++
        ((G.E.sort prodNatLe).map fun e ↦ (2 * e.1 + 2, 2 * e.2 + 3))),
      0, 1, mem_mkFinSimpleGraph_W (by simp), mem_mkFinSimpleGraph_W (by simp),
      Nat.zero_ne_one⟩ :=
    mkProbUSTCON_of_valid _ _ Nat.zero_ne_one
  have hXr : X.r = 0 ∧ X.s = 1 := by rw [hmk]; exact ⟨rfl, rfl⟩
  have hXW : X.G.W = ({0, 1} : Finset ℕ) ∪ Lset ∪ Rset := by
    ext x; rw [hmk]
    simp [Lset, Rset]
  have hadj_mid : ∀ e ∈ G.E, graphAdj X.G.F (2 * e.1 + 2) (2 * e.2 + 3) := fun e he ↦ by
    obtain ⟨heu, hev⟩ := G.valid he
    have hmem : (if 2 * e.1 + 2 < 2 * e.2 + 3 then (2 * e.1 + 2, 2 * e.2 + 3)
        else (2 * e.2 + 3, 2 * e.1 + 2)) ∈ X.G.F := by
      rw [hmk]
      simp only [mkFinSimpleGraph_F, List.mem_toFinset, List.mem_map, List.mem_filter,
        decide_eq_true_eq, List.mem_append, List.mem_cons, Finset.mem_sort]
      exact ⟨(2 * e.1 + 2, 2 * e.2 + 3), ⟨Or.inr ⟨e, he, rfl⟩,
        Or.inr (Or.inr (Or.inl ⟨e.1, heu, rfl⟩)),
        Or.inr (Or.inr (Or.inr ⟨e.2, hev, rfl⟩)), by omega⟩, rfl⟩
    by_cases hlt : 2 * e.1 + 2 < 2 * e.2 + 3
    · rw [ite_eq_left hlt] at hmem; exact Or.inl hmem
    · rw [ite_eq_right hlt] at hmem; exact Or.inr hmem
  have hadj_L : ∀ u ∈ G.U, graphAdj X.G.F 0 (2 * u + 2) := fun u hu ↦ Or.inl <| by
    rw [hmk]
    simp only [mkFinSimpleGraph_F, List.mem_toFinset, List.mem_map, List.mem_filter,
      decide_eq_true_eq, List.mem_append, List.mem_cons, Finset.mem_sort]
    exact ⟨(0, 2 * u + 2), ⟨Or.inl (Or.inl ⟨2 * u + 2, ⟨u, hu, rfl⟩, rfl⟩),
      by simp, Or.inr (Or.inr (Or.inl ⟨u, hu, rfl⟩)), by omega⟩, by simp⟩
  have hadj_R : ∀ v ∈ G.V, graphAdj X.G.F (2 * v + 3) 1 := fun v hv ↦ Or.inr <| by
    rw [hmk]
    simp only [mkFinSimpleGraph_F, List.mem_toFinset, List.mem_map, List.mem_filter,
      decide_eq_true_eq, List.mem_append, List.mem_cons, Finset.mem_sort]
    exact ⟨(1, 2 * v + 3), ⟨Or.inl (Or.inr ⟨2 * v + 3, ⟨v, hv, rfl⟩, rfl⟩),
      by simp, Or.inr (Or.inr (Or.inr ⟨v, hv, rfl⟩)), by omega⟩, by simp⟩
  have hconn_iff : ∀ W' ⊆ X.G.W,
      graphConn W' X.G.F 0 1 ↔
        0 ∈ W' ∧ 1 ∈ W' ∧ ∃ e ∈ G.E, 2 * e.1 + 2 ∈ W' ∧ 2 * e.2 + 3 ∈ W' := by
    intro W' _
    constructor
    · intro hc
      have h0W : 0 ∈ W' := hc.mem_left
      have h1W : 1 ∈ W' := hc.mem_right
      refine ⟨h0W, h1W, ?_⟩
      by_contra hno
      push Not at hno
      let S : Finset ℕ := W'.filter fun z ↦ z = 0 ∨ ∃ u ∈ G.U, z = 2 * u + 2
      refine not_graphConn_of_cut (S := S)
        (Finset.mem_filter.mpr ⟨h0W, Or.inl rfl⟩)
        (fun h1S ↦ by rcases (Finset.mem_filter.mp h1S).2 with h | ⟨_, _, h⟩ <;> omega)
        (fun a haS b hbW hnbS hadj ↦ ?_) hc
      obtain ⟨haW, ha_side⟩ := Finset.mem_filter.mp haS
      have hnb_side : b ≠ 0 ∧ ∀ u ∈ G.U, b ≠ 2 * u + 2 := by
        constructor
        · rintro rfl; exact hnbS (Finset.mem_filter.mpr ⟨hbW, Or.inl rfl⟩)
        · intro u hu hbu; exact hnbS (Finset.mem_filter.mpr ⟨hbW, Or.inr ⟨u, hu, hbu⟩⟩)
      have hcheck : ∀ {x y : ℕ}, (x, y) ∈ X.G.F →
          ((x = a ∧ y = b) ∨ (x = b ∧ y = a)) → False := by
        intro x y hxy hpair
        rw [hmk] at hxy
        simp only [mkFinSimpleGraph_F, List.mem_toFinset, List.mem_map, List.mem_filter,
          decide_eq_true_eq, List.mem_append, List.mem_cons, Finset.mem_sort] at hxy
        obtain ⟨f₀, ⟨(⟨_, ⟨u, hu, rfl⟩, rfl⟩ | ⟨_, ⟨v, hv, rfl⟩, rfl⟩) | ⟨e, he, rfl⟩, _⟩, heq⟩ :=
          hxy
        · simp only [Nat.zero_lt_succ, ↓reduceIte, Prod.mk.injEq] at heq
          rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hnb_side.2 u hu heq.2.symm
          · exact hnb_side.1 heq.1.symm
        · simp only [show 1 < 2 * v + 3 by omega, ↓reduceIte, Prod.mk.injEq] at heq
          rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            rcases ha_side with ha0 | ⟨u, _, hau⟩ <;> omega
        · have hmatch : (a = 2 * e.1 + 2 ∧ b = 2 * e.2 + 3) ∨
              (b = 2 * e.1 + 2 ∧ a = 2 * e.2 + 3) := by
            split_ifs at heq <;> simp only [Prod.mk.injEq] at heq <;>
              rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
          rcases hmatch with ⟨ha', hb'⟩ | ⟨hb', _⟩
          · exact hno e he (ha' ▸ haW) (hb' ▸ hbW)
          · exact hnb_side.2 e.1 (G.valid he).1 hb'
      rcases hadj with h | h
      · exact hcheck h (Or.inl ⟨rfl, rfl⟩)
      · exact hcheck h (Or.inr ⟨rfl, rfl⟩)
    · rintro ⟨h0W, h1W, e, he, huW, hvW⟩
      obtain ⟨hu, hv⟩ := G.valid he
      exact ((graphConn_of_adj h0W huW (hadj_L e.1 hu)).trans
        (graphConn_of_adj huW hvW (hadj_mid e he))).trans
        (graphConn_of_adj hvW h1W (hadj_R e.2 hv))
  -- Evaluate both sums over `(U' ⊆ G.U, V' ⊆ G.V)`
  rw [ustconProb_edgeOne_eq_sum_vertices, hXr.1, hXr.2, pp2dnfProb_edgeOne]
  -- Restrict `W' ∈ X.G.W.powerset` to `0 ∈ W' ∧ 1 ∈ W'` and biject with `G.U.powerset ×
  -- G.V.powerset`
  rw [← Finset.sum_filter, Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_product']
  have hd01L : Disjoint ({0, 1} : Finset ℕ) Lset := by
    rw [Finset.disjoint_left]; intro x hx hL
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hL
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx; omega
  have hd01LR : Disjoint (({0, 1} : Finset ℕ) ∪ Lset) Rset := by
    rw [Finset.disjoint_left]; intro x hx hR
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hR
    rcases Finset.mem_union.mp hx with h | h
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h; omega
    · obtain ⟨_, _, heq⟩ := Finset.mem_image.mp h; omega
  have hWcard : X.G.W.card = 2 + G.U.card + G.V.card := by
    rw [hXW, Finset.card_union_of_disjoint hd01LR, Finset.card_union_of_disjoint hd01L,
      Finset.card_pair Nat.zero_ne_one,
      Finset.card_image_of_injective _ (fun _ _ h ↦ by omega),
      Finset.card_image_of_injective _ (fun _ _ h ↦ by omega)]
  symm
  have hrw_ite : ∑ pr ∈ G.U.powerset ×ˢ G.V.powerset,
      phi ^ 2 * (if ((pr.1 ×ˢ pr.2) ∩ G.E).Nonempty then
        phi ^ pr.1.card * (1 - phi) ^ (G.U.card - pr.1.card) *
        (phi ^ pr.2.card * (1 - phi) ^ (G.V.card - pr.2.card)) else 0) =
      ∑ pr ∈ (G.U.powerset ×ˢ G.V.powerset).filter (fun pr ↦ ((pr.1 ×ˢ pr.2) ∩ G.E).Nonempty),
        phi ^ 2 * (phi ^ pr.1.card * (1 - phi) ^ (G.U.card - pr.1.card) *
          (phi ^ pr.2.card * (1 - phi) ^ (G.V.card - pr.2.card))) := by
    simp_rw [mul_ite, mul_zero, ← Finset.sum_filter]
  rw [hrw_ite]
  refine Finset.sum_bij
    (fun pr _ ↦ ({0, 1} : Finset ℕ) ∪ pr.1.image (2 * · + 2) ∪ pr.2.image (2 * · + 3))
    (fun ⟨U', V'⟩ h ↦ by
      dsimp only
      obtain ⟨hσ, hne⟩ := Finset.mem_filter.mp h
      obtain ⟨hU', hV'⟩ := Finset.mem_product.mp hσ
      have sU := Finset.mem_powerset.mp hU'; have sV := Finset.mem_powerset.mp hV'
      have hsub : ({0, 1} : Finset ℕ) ∪ U'.image (2 * · + 2) ∪ V'.image (2 * · + 3) ⊆ X.G.W := by
        rw [hXW]
        exact Finset.union_subset_union
          (Finset.union_subset_union Finset.Subset.rfl (Finset.image_subset_image sU))
          (Finset.image_subset_image sV)
      obtain ⟨e, he, hu, _, hv⟩ := (pp2dnf_event_iff G Finset.Subset.rfl).mp hne
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, (hconn_iff _ hsub).mpr
        ⟨by simp, by simp, e, he, ?_, ?_⟩⟩
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hu))
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hv))
    (fun ⟨U₁, V₁⟩ _ ⟨U₂, V₂⟩ _ heq ↦ by
      dsimp only at heq
      have hU : U₁ = U₂ := by
        ext u
        have := congrArg (2 * u + 2 ∈ ·) heq
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
          Finset.mem_image] at this
        constructor <;> intro hu
        · rcases this.mp (Or.inl (Or.inr ⟨u, hu, rfl⟩)) with
            ((h | h) | ⟨u', hu', h⟩) | ⟨_, _, h⟩ <;> (try omega)
          rwa [show u = u' by omega]
        · rcases this.mpr (Or.inl (Or.inr ⟨u, hu, rfl⟩)) with
            ((h | h) | ⟨u', hu', h⟩) | ⟨_, _, h⟩ <;> (try omega)
          rwa [show u = u' by omega]
      have hV : V₁ = V₂ := by
        ext v
        have := congrArg (2 * v + 3 ∈ ·) heq
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
          Finset.mem_image] at this
        constructor <;> intro hv
        · rcases this.mp (Or.inr ⟨v, hv, rfl⟩) with
            ((h | h) | ⟨_, _, h⟩) | ⟨v', hv', h⟩ <;> (try omega)
          rwa [show v = v' by omega]
        · rcases this.mpr (Or.inr ⟨v, hv, rfl⟩) with
            ((h | h) | ⟨_, _, h⟩) | ⟨v', hv', h⟩ <;> (try omega)
          rwa [show v = v' by omega]
      exact Prod.ext hU hV)
    (fun W' hW' ↦ by
      obtain ⟨hWp, hc⟩ := Finset.mem_filter.mp hW'
      have hWsub := Finset.mem_powerset.mp hWp
      obtain ⟨h0W, h1W, e, he, huW, hvW⟩ := (hconn_iff W' hWsub).mp hc
      let U' := G.U.filter fun u ↦ 2 * u + 2 ∈ W'
      let V' := G.V.filter fun v ↦ 2 * v + 3 ∈ W'
      refine ⟨(U', V'), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _),
          Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩,
         (pp2dnf_event_iff G Finset.Subset.rfl).mpr
          ⟨e, he, Finset.mem_filter.mpr ⟨(G.valid he).1, huW⟩, he,
           Finset.mem_filter.mpr ⟨(G.valid he).2, hvW⟩⟩⟩, ?_⟩
      dsimp only
      ext z
      simp only [U', V', Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro (((rfl | rfl) | ⟨u, ⟨_, hz⟩, rfl⟩) | ⟨v, ⟨_, hz⟩, rfl⟩) <;> assumption
      · intro hz
        have hzX := hWsub hz
        rw [hXW] at hzX
        simp only [Lset, Rset, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
          Finset.mem_image] at hzX
        rcases hzX with ((rfl | rfl) | ⟨u, hu, rfl⟩) | ⟨v, hv, rfl⟩
        · exact Or.inl (Or.inl (Or.inl rfl))
        · exact Or.inl (Or.inl (Or.inr rfl))
        · exact Or.inl (Or.inr ⟨u, ⟨hu, hz⟩, rfl⟩)
        · exact Or.inr ⟨v, ⟨hv, hz⟩, rfl⟩)
    (fun ⟨U', V'⟩ h ↦ by
      dsimp only
      obtain ⟨hσ, _⟩ := Finset.mem_filter.mp h
      obtain ⟨hU', hV'⟩ := Finset.mem_product.mp hσ
      have sU := Finset.mem_powerset.mp hU'; have sV := Finset.mem_powerset.mp hV'
      have hcW : (({0, 1} : Finset ℕ) ∪ U'.image (2 * · + 2) ∪ V'.image (2 * · + 3)).card =
          2 + U'.card + V'.card := by
        rw [Finset.card_union_of_disjoint (hd01LR.mono
            (Finset.union_subset_union Finset.Subset.rfl (Finset.image_subset_image sU))
            (Finset.image_subset_image sV)),
          Finset.card_union_of_disjoint (hd01L.mono Finset.Subset.rfl
            (Finset.image_subset_image sU)),
          Finset.card_pair Nat.zero_ne_one,
          Finset.card_image_of_injective _ (fun _ _ h ↦ by omega),
          Finset.card_image_of_injective _ (fun _ _ h ↦ by omega)]
      have hsub_card : X.G.W.card - (2 + U'.card + V'.card) =
          (G.U.card - U'.card) + (G.V.card - V'.card) := by
        have c1 : U'.card ≤ G.U.card := Finset.card_le_card sU
        have c2 : V'.card ≤ G.V.card := Finset.card_le_card sV
        omega
      rw [hcW, hsub_card, pow_add, pow_add, pow_add]
      ring)

/-- `bipartiteToUSTCON` is computable in polynomial time. -/
theorem computableInPolyTime_bipartiteToUSTCON :
    ComputableInPolyTime bipartiteToUSTCON encBipartiteGraph encProbUSTCON := by
  let encEL := encList (encPair encNat encNat)
  have hraw : ComputableInPolyTime
      (fun G : BipartiteGraph ↦ (G.U.sort (· ≤ ·), (G.V.sort (· ≤ ·), G.E.sort prodNatLe)))
      encBipartiteGraph (encPair (encList encNat) (encPair (encList encNat) encEL)) :=
    (ComputableInPolyTime.id' (encIn := encBipartiteGraph)).of_enc_eq fun _ ↦ rfl
  have hus0 := (ComputableInPolyTime.fst (encList encNat)
    (encPair (encList encNat) encEL)).comp hraw
  have hrest := (ComputableInPolyTime.snd (encList encNat)
    (encPair (encList encNat) encEL)).comp hraw
  have hvs0 := (ComputableInPolyTime.fst (encList encNat) encEL).comp hrest
  have hes0 := (ComputableInPolyTime.snd (encList encNat) encEL).comp hrest
  have mkEven {α : Type} {enc : α ↪ List Bool} {f : α → ℕ}
      (hf : ComputableInPolyTime f enc encNat) :
      ComputableInPolyTime (fun x ↦ 2 * f x + 2) enc encNat :=
    ComputableInPolyTime.binary_add'
      (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2) hf)
      (ComputableInPolyTime.const 2)
  have mkOdd {α : Type} {enc : α ↪ List Bool} {f : α → ℕ}
      (hf : ComputableInPolyTime f enc encNat) :
      ComputableInPolyTime (fun x ↦ 2 * f x + 3) enc encNat :=
    ComputableInPolyTime.binary_add'
      (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2) hf)
      (ComputableInPolyTime.const 3)
  have hus := ComputableInPolyTime.mapWithInput
    (f := fun (_ : BipartiteGraph) (u : ℕ) ↦ 2 * u + 2) hus0
    (mkEven (ComputableInPolyTime.snd encBipartiteGraph encNat))
  have hvs := ComputableInPolyTime.mapWithInput
    (f := fun (_ : BipartiteGraph) (v : ℕ) ↦ 2 * v + 3) hvs0
    (mkOdd (ComputableInPolyTime.snd encBipartiteGraph encNat))
  have heL := ComputableInPolyTime.mapWithInput
    (f := fun (_ : BipartiteGraph) (u : ℕ) ↦ (0, u)) hus
    ((ComputableInPolyTime.const (encOut := encNat) 0).prod
      (ComputableInPolyTime.snd encBipartiteGraph encNat))
  have heR := ComputableInPolyTime.mapWithInput
    (f := fun (_ : BipartiteGraph) (v : ℕ) ↦ (1, v)) hvs
    ((ComputableInPolyTime.const (encOut := encNat) 1).prod
      (ComputableInPolyTime.snd encBipartiteGraph encNat))
  have heM := ComputableInPolyTime.mapWithInput
      (f := fun (_ : BipartiteGraph) (e : ℕ × ℕ) ↦ (2 * e.1 + 2, 2 * e.2 + 3)) hes0 <| by
    have he := ComputableInPolyTime.snd encBipartiteGraph (encPair encNat encNat)
    exact (mkEven ((ComputableInPolyTime.fst encNat encNat).comp he)).prod
      (mkOdd ((ComputableInPolyTime.snd encNat encNat).comp he))
  have hallV := (ComputableInPolyTime.cons encNat).comp ((ComputableInPolyTime.const 0).prod
    ((ComputableInPolyTime.cons encNat).comp ((ComputableInPolyTime.const 1).prod
      ((ComputableInPolyTime.listAppend encNat).comp (hus.prod hvs)))))
  have hallE := (ComputableInPolyTime.listAppend (encPair encNat encNat)).comp
    (((ComputableInPolyTime.listAppend (encPair encNat encNat)).comp (heL.prod heR)).prod heM)
  exact (computableInPolyTime_mkProbUSTCON.comp
    ((computableInPolyTime_mkFinSimpleGraph.comp (hallV.prod hallE)).prod
      ((ComputableInPolyTime.const 0).prod (ComputableInPolyTime.const 1)))).of_enc_eq
    fun _ ↦ rfl

/-- Single-query batch reduction from `(phi, 1, phi)-#PP2DNF` to `phi,1-U-ST-CON`. -/
theorem batchReducible_pp2dnf_ustconProb_edgeOne {phi : ℚ} (hp0 : 0 < phi) (hp1 : phi < 1) :
    PolyTimeBatchReducible encBipartiteGraph encRat encProbUSTCON encRat ratBitSize
      (pp2dnfProb phi 1 phi) (ustconProb phi 1) := by
  let bound (G : BipartiteGraph) : ℕ :=
    phi.den.size * (2 + G.U.card + G.V.card) + (G.U.card + G.V.card + G.E.card) + 2
  let encEL := encList (encPair encNat encNat)
  have hraw : ComputableInPolyTime
      (fun G : BipartiteGraph ↦ (G.U.sort (· ≤ ·), (G.V.sort (· ≤ ·), G.E.sort prodNatLe)))
      encBipartiteGraph (encPair (encList encNat) (encPair (encList encNat) encEL)) :=
    (ComputableInPolyTime.id' (encIn := encBipartiteGraph)).of_enc_eq fun _ ↦ rfl
  have hus0 := (ComputableInPolyTime.fst (encList encNat)
    (encPair (encList encNat) encEL)).comp hraw
  have hrest := (ComputableInPolyTime.snd (encList encNat)
    (encPair (encList encNat) encEL)).comp hraw
  have hcU : ComputableInPolyTime (fun G : BipartiteGraph ↦ G.U.card) encBipartiteGraph encUnary :=
    ((ComputableInPolyTime.length encNat).comp hus0).of_enc_eq fun G ↦ by simp
  have hcV : ComputableInPolyTime (fun G : BipartiteGraph ↦ G.V.card) encBipartiteGraph encUnary :=
    ((ComputableInPolyTime.length encNat).comp
      ((ComputableInPolyTime.fst (encList encNat) encEL).comp hrest)).of_enc_eq fun G ↦ by simp
  have hcE : ComputableInPolyTime (fun G : BipartiteGraph ↦ G.E.card) encBipartiteGraph encUnary :=
    ((ComputableInPolyTime.length (encPair encNat encNat)).comp
      ((ComputableInPolyTime.snd (encList encNat) encEL).comp hrest)).of_enc_eq fun G ↦ by simp
  have addU {f g : BipartiteGraph → ℕ} (hf : ComputableInPolyTime f encBipartiteGraph encUnary)
      (hg : ComputableInPolyTime g encBipartiteGraph encUnary) :
      ComputableInPolyTime (fun x ↦ f x + g x) encBipartiteGraph encUnary :=
    ComputableInPolyTime.unary_add.comp (hf.prod hg)
  have hbound : ComputableInPolyTime bound encBipartiteGraph encUnary :=
    addU (addU (ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const phi.den.size).prod
      (addU (addU (ComputableInPolyTime.const 2) hcU) hcV)))
      (addU (addU hcU hcV) hcE)) (ComputableInPolyTime.const 2)
  refine PolyTimeBatchReducible.of_single 0 bipartiteToUSTCON bound
    (fun p ↦ p.2 / phi ^ 2)
    computableInPolyTime_bipartiteToUSTCON hbound
    ((ComputableInPolyTime.rat_div' (ComputableInPolyTime.snd encBipartiteGraph encRat)
      (ComputableInPolyTime.const (phi ^ 2))).of_enc_eq fun _ ↦ rfl)
    (fun G ↦ ?_)
    (fun G ↦ by
      rw [ustconProb_bipartiteToUSTCON, mul_div_cancel_left₀ _ (pow_ne_zero 2 hp0.ne')])
  have hbits := ratBitSize_ustconProb_le hp0.le hp1.le zero_le_one le_rfl (bipartiteToUSTCON G)
  have h1s : (1 : ℚ).den.size = 1 := by decide
  rw [h1s, one_mul] at hbits
  have hGeq : (bipartiteToUSTCON G).G = mkFinSimpleGraph
      (0 :: 1 :: (((G.U.sort (· ≤ ·)).map fun u ↦ 2 * u + 2) ++
        ((G.V.sort (· ≤ ·)).map fun v ↦ 2 * v + 3)))
      ((((G.U.sort (· ≤ ·)).map fun u ↦ 2 * u + 2).map (0, ·)) ++
        (((G.V.sort (· ≤ ·)).map fun v ↦ 2 * v + 3).map (1, ·)) ++
        ((G.E.sort prodNatLe).map fun e ↦ (2 * e.1 + 2, 2 * e.2 + 3))) :=
    congrArg ProbUSTCONInput.G (mkProbUSTCON_of_valid
      (mem_mkFinSimpleGraph_W (by simp)) (mem_mkFinSimpleGraph_W (by simp)) Nat.zero_ne_one)
  have hW : (bipartiteToUSTCON G).G.W.card ≤ 2 + G.U.card + G.V.card := by
    rw [hGeq]
    refine (card_mkFinSimpleGraph_W_le _ _).trans ?_
    simp only [List.length_cons, List.length_append, List.length_map, Finset.length_sort]; omega
  have hF : (bipartiteToUSTCON G).G.F.card ≤ G.U.card + G.V.card + G.E.card := by
    rw [hGeq]
    refine (card_mkFinSimpleGraph_F_le _ _).trans ?_
    simp only [List.length_append, List.length_map, Finset.length_sort]; omega
  exact hbits.trans (Nat.add_le_add_right
    (Nat.add_le_add (Nat.mul_le_mul_left _ hW) hF) 2)

/-- Batch reduction from `SharpTwoSAT` to `ustconProb phi 1` for every rational `0 < phi < 1`. -/
theorem batchReducible_sharpTwoSAT_ustconProb_edgeOne {phi : ℚ}
    (hp0 : 0 < phi) (hp1 : phi < 1) :
    PolyTimeBatchReducible encCNF encNat encProbUSTCON encRat ratBitSize
      SharpTwoSAT (ustconProb phi 1) :=
  (batchReducible_sharpTwoSAT_pp2dnfProb hp0 hp1 hp0 hp1 zero_lt_one le_rfl).trans
    (batchReducible_pp2dnf_ustconProb_edgeOne hp0 hp1)

/-- **Proposition 2.7** (`\label{prp:hardp1}`, `ustcon.tex:33–36`): for every fixed rational
probability `0 < φ < 1`, the problem `φ,1-U-ST-CON` is `#P`-hard under polynomial-time rational
counting Turing reductions. Proved under standard Lean axioms. -/
theorem ustconProb_edgeOne_sharpPHard {phi : ℚ} (hp0 : 0 < phi) (hp1 : phi < 1) :
    RatCountingTuringHard encProbUSTCON (ustconProb phi 1) :=
  ratCountingTuringHard_of_batch_sharpTwoSAT
    (batchReducible_sharpTwoSAT_ustconProb_edgeOne hp0 hp1)

/-! ### Amarilli's vertex-replication interpolation identity (`ustcon.tex:54–169`) -/

/-- Number `X_i` of internal vertex subsets `U ⊆ V \ {r, s}` of cardinality `i` such that `r` and
`s` are connected in the subgraph induced by `U ∪ {r, s}` (`ustcon.tex:56–63`). -/
noncomputable def goodVertexSubsetCount (X : ProbUSTCONInput) (i : ℕ) : ℕ := by
  classical
  exact (((X.G.W \ {X.r, X.s}).powerset.filter fun U ↦
    U.card = i ∧ graphConn (insert X.r (insert X.s U)) X.G.F X.r X.s)).card

/-- Expansion of `ustconProb phi 1 X` in terms of `goodVertexSubsetCount X i`
(`ustcon.tex:118–134`): for every `q ≥ 1`, setting `p_q = 1 - (1 - phi) ^ q` (the probability
that at least one of `q` independent `phi`-copies of an internal vertex is kept,
`ustcon.tex:102–104`), the replicated connection probability satisfies
`ustconProb p_q 1 X = p_q ^ 2 * (1 - phi) ^ (q * (|V| - 2)) * ∑ i, X_i * α_phi(q) ^ i`
with pairwise distinct Vandermonde nodes `α_phi(q) = ((1 - phi) ^ q)⁻¹ - 1`. -/
theorem ustconProb_edgeOne_goodSubset_expansion (phi : ℚ) (X : ProbUSTCONInput) :
    let m := (X.G.W \ {X.r, X.s}).card
    ustconProb phi 1 X =
      phi ^ 2 * ∑ i ∈ Finset.range (m + 1),
        (goodVertexSubsetCount X i : ℚ) * phi ^ i * (1 - phi) ^ (m - i) := by
  classical
  intro m
  set W₀ := X.G.W \ {X.r, X.s}
  have hrs_sub : ({X.r, X.s} : Finset ℕ) ⊆ X.G.W := fun x hx ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> [exact X.r_mem; exact X.s_mem]
  have hWcard : X.G.W.card = 2 + m := by
    have := Finset.card_sdiff_add_card_eq_card hrs_sub
    rw [Finset.card_pair X.rs_ne] at this; dsimp [m, W₀]; omega
  rw [ustconProb_edgeOne_eq_sum_vertices]
  rw [← Finset.sum_filter]
  have hbij : (∑ V' ∈ X.G.W.powerset.filter (fun V' ↦ graphConn V' X.G.F X.r X.s),
      phi ^ V'.card * (1 - phi) ^ (X.G.W.card - V'.card)) =
      phi ^ 2 * ∑ U ∈ W₀.powerset.filter
        (fun U ↦ graphConn (insert X.r (insert X.s U)) X.G.F X.r X.s),
        phi ^ U.card * (1 - phi) ^ (m - U.card) := by
    rw [Finset.mul_sum]
    symm
    refine Finset.sum_bij (fun U _ ↦ insert X.r (insert X.s U))
      (fun U hU ↦ by
        obtain ⟨hUp, hc⟩ := Finset.mem_filter.mp hU
        have hUs : U ⊆ X.G.W := (Finset.mem_powerset.mp hUp).trans Finset.sdiff_subset
        exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun x hx ↦ by
          simp only [Finset.mem_insert] at hx
          rcases hx with rfl | rfl | hxU <;> [exact X.r_mem; exact X.s_mem; exact hUs hxU], hc⟩)
      (fun U₁ h₁ U₂ h₂ heq ↦ by
        have s1 := Finset.mem_powerset.mp (Finset.mem_filter.mp h₁).1
        have s2 := Finset.mem_powerset.mp (Finset.mem_filter.mp h₂).1
        have := congrArg (· \ {X.r, X.s}) heq
        ext x
        have h1' := congrArg (x ∈ ·) this
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at h1'
        have n1 : x ∈ U₁ → x ≠ X.r ∧ x ≠ X.s := fun hx ↦ by
          simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using
            (Finset.mem_sdiff.mp (s1 hx)).2
        have n2 : x ∈ U₂ → x ≠ X.r ∧ x ≠ X.s := fun hx ↦ by
          simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using
            (Finset.mem_sdiff.mp (s2 hx)).2
        tauto)
      (fun V' hV' ↦ by
        obtain ⟨hVp, hc⟩ := Finset.mem_filter.mp hV'
        have heq : insert X.r (insert X.s (V' \ {X.r, X.s})) = V' := by
          have hr := hc.mem_left; have hs := hc.mem_right
          ext x; simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]
          constructor
          · rintro (rfl | rfl | ⟨hx, _⟩) <;> assumption
          · intro hx; tauto
        refine ⟨V' \ {X.r, X.s}, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
          (Finset.sdiff_subset_sdiff (Finset.mem_powerset.mp hVp) Finset.Subset.rfl),
          heq.symm ▸ hc⟩, heq⟩)
      (fun U hU ↦ by
        have sU := Finset.mem_powerset.mp (Finset.mem_filter.mp hU).1
        have hrU : X.r ∉ U := fun h ↦ (Finset.mem_sdiff.mp (sU h)).2 (by simp)
        have hsU : X.s ∉ U := fun h ↦ (Finset.mem_sdiff.mp (sU h)).2 (by simp)
        have hcard : (insert X.r (insert X.s U)).card = 2 + U.card := by
          rw [Finset.card_insert_of_notMem (by simp [X.rs_ne, hrU]),
            Finset.card_insert_of_notMem hsU]; omega
        rw [hcard, hWcard, Nat.add_sub_add_left, pow_add, mul_assoc])
  rw [hbij]
  congr 1
  have hpart : W₀.powerset.filter
      (fun U ↦ graphConn (insert X.r (insert X.s U)) X.G.F X.r X.s) =
      (Finset.range (m + 1)).biUnion fun i ↦ W₀.powerset.filter
        fun U ↦ U.card = i ∧ graphConn (insert X.r (insert X.s U)) X.G.F X.r X.s := by
    ext U
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range, Finset.mem_powerset]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨U.card, Nat.lt_succ_of_le (Finset.card_le_card h1), h1, rfl, h2⟩,
      fun ⟨_, _, h1, _, h2⟩ ↦ ⟨h1, h2⟩⟩
  rw [hpart, Finset.sum_biUnion fun i _ j _ hne ↦
    Finset.disjoint_left.mpr fun U h1 h2 ↦
      hne ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hc : ∀ U ∈ W₀.powerset.filter
      (fun U ↦ U.card = i ∧ graphConn (insert X.r (insert X.s U)) X.G.F X.r X.s),
      phi ^ U.card * (1 - phi) ^ (m - U.card) = phi ^ i * (1 - phi) ^ (m - i) :=
    fun _ hU ↦ by rw [(Finset.mem_filter.mp hU).2.1]
  rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
  rfl

/-! ### Rational saturation bounds (Lemma 2.8 counterpart, `ustcon.tex:179–188`) -/

/-- Rational union-bound counterpart of **Lemma 2.8** (whose real-logarithm form
`prob_saturation_lt` is proved in `Main.lean`): for `0 ≤ ζ ≤ 1`,
`1 - (1 - (1 - ζ) ^ q) ^ χ ≤ χ * (1 - ζ) ^ q`. -/
theorem rat_prob_saturation_le {ζ : ℚ} (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1) (χ q : ℕ) :
    1 - (1 - (1 - ζ) ^ q) ^ χ ≤ (χ : ℚ) * (1 - ζ) ^ q := by
  have hpow_le : (1 - ζ) ^ q ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have hbern : 1 + (χ : ℚ) * (-(1 - ζ) ^ q) ≤ (1 + -(1 - ζ) ^ q) ^ χ :=
    one_add_mul_le_pow (by linarith) χ
  simp only [← sub_eq_add_neg] at hbern
  linarith

/-- Explicit elementary decay bound for any rational `0 < ζ < 1`:
`(1 - ζ) ^ (ζ.den * t) ≤
  (1 / 2) ^ t` (no transcendental functions required by the Turing machine). -/
theorem one_sub_rat_pow_den_mul_le {ζ : ℚ} (hζ0 : 0 < ζ) (hζ1 : ζ < 1) (t : ℕ) :
    (1 - ζ) ^ (ζ.den * t) ≤ (1 / 2 : ℚ) ^ t := by
  rw [pow_mul]
  refine pow_le_pow_left₀ (pow_nonneg (by linarith) _) ?_ t
  set d : ℕ := ζ.den
  have hnum_ge : (1 : ℤ) ≤ ζ.num := Int.add_one_le_of_lt (Rat.num_pos.mpr hζ0)
  have hd_ge2 : 2 ≤ d := by
    have hlt : ζ.num < (d : ℤ) := by
      have hd_pos : (0 : ℚ) < d := Nat.cast_pos.mpr ζ.den_pos
      have hlt' : (ζ.num : ℚ) < (d : ℚ) := (div_lt_one hd_pos).mp (by rwa [Rat.num_div_den])
      exact_mod_cast hlt'
    omega
  have h1ζ_le : 1 - ζ ≤ ((d - 1 : ℕ) : ℚ) / (d : ℚ) := by
    have hd_pos : (0 : ℚ) < d := Nat.cast_pos.mpr ζ.den_pos
    have hζ_ge : (1 : ℚ) / d ≤ ζ := by
      rw [← Rat.num_div_den ζ]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hnum_ge) hd_pos.le
    have hsub : 1 - (1 : ℚ) / d = ((d - 1 : ℕ) : ℚ) / d := by
      rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one, one_sub_div hd_pos.ne']
    linarith
  have hdm1_pos : (0 : ℚ) < (d - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
  have hinv_ge : (2 : ℚ) ≤ ((d : ℚ) / ((d - 1 : ℕ) : ℚ)) ^ d := by
    have heq : (d : ℚ) / ((d - 1 : ℕ) : ℚ) = 1 + 1 / ((d - 1 : ℕ) : ℚ) := by
      rw [one_add_div hdm1_pos.ne', Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]; ring
    rw [heq]
    have hbern := one_add_mul_le_pow
      (show (-2 : ℚ) ≤ 1 / ((d - 1 : ℕ) : ℚ) by linarith [div_pos one_pos hdm1_pos]) d
    have hgt : (2 : ℚ) ≤ 1 + (d : ℚ) * (1 / ((d - 1 : ℕ) : ℚ)) := by
      have : (1 : ℚ) ≤ (d : ℚ) / ((d - 1 : ℕ) : ℚ) :=
        (one_le_div hdm1_pos).mpr (by exact_mod_cast Nat.sub_le d 1)
      linarith [mul_one_div (d : ℚ) ((d - 1 : ℕ) : ℚ)]
    exact hgt.trans hbern
  have hpow_le : (((d - 1 : ℕ) : ℚ) / (d : ℚ)) ^ d ≤ 1 / 2 := by
    have hinv : (((d - 1 : ℕ) : ℚ) / (d : ℚ)) ^ d = (((d : ℚ) / ((d - 1 : ℕ) : ℚ)) ^ d)⁻¹ := by
      rw [← inv_pow, inv_div]
    rw [hinv, one_div]
    exact inv_anti₀ (by norm_num) hinv_ge
  exact (pow_le_pow_left₀ (by linarith) h1ζ_le d).trans hpow_le

/-! ### Propositions 2.5 and 2.4: edge saturation and rounding (`ustcon.tex:7–12, 255–382`) -/

/-- Uniform edge saturation replacing every edge of `X` with `q` parallel paths of length `2`
(`ustcon.tex:283–288`). -/
def saturateEdges (X : ProbUSTCONInput) (q : ℕ) : ProbUSTCONInput :=
  subdivideGraph X q (fun _ ↦ q)

/-- Exact reliability of `saturateEdges X q`, equal to
`ustconProb phi (1 - (1 - phi * eta ^ 2) ^ q) X` (`ustcon.tex:303–315`). -/
theorem ustconProb_saturateEdges (phi eta : ℚ) (X : ProbUSTCONInput) (q : ℕ) :
    ustconProb phi eta (saturateEdges X q) =
      ustconProb phi (1 - (1 - phi * eta ^ 2) ^ q) X := by
  classical
  rw [saturateEdges, ustconProb_subdivideGraph phi eta X q (fun _ ↦ q) (fun _ _ ↦ le_rfl),
    ustconProb_eq_sum_bernoulli]
  dsimp only
  refine Finset.sum_congr rfl fun V' _ ↦ congrArg _ (Finset.sum_congr rfl fun A hA ↦ ?_)
  have hle := Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hA)
  simp only [Finset.prod_const, hle, sub_sub_cancel]

/-- Uniform approximation bound between `ustconProb phi 1 X` and `ustconProb phi pEff X` for
`0 ≤ phi ≤ 1` and `0 ≤ pEff ≤ 1` (`ustcon.tex:316–352`). -/
theorem abs_ustconProb_sub_edgeOne_le {phi pEff : ℚ}
    (hp0 : 0 ≤ phi) (hp1 : phi ≤ 1) (he0 : 0 ≤ pEff) (he1 : pEff ≤ 1) (X : ProbUSTCONInput) :
    |ustconProb phi pEff X - ustconProb phi 1 X| ≤ 1 - pEff ^ X.G.F.card := by
  classical
  have hle : ustconProb phi pEff X ≤ ustconProb phi 1 X := by
    rw [ustconProb_eq_sum_bernoulli, ustconProb_edgeOne_eq_sum_vertices]
    refine Finset.sum_le_sum fun V' _ ↦ ?_
    have hv0 : 0 ≤ phi ^ V'.card * (1 - phi) ^ (X.G.W.card - V'.card) :=
      mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (by linarith) _)
    by_cases hc : graphConn V' X.G.F X.r X.s
    · rw [ite_eq_left hc]
      calc phi ^ V'.card * (1 - phi) ^ (X.G.W.card - V'.card) *
            ∑ E' ∈ X.G.F.powerset, pEff ^ E'.card * (1 - pEff) ^ (X.G.F.card - E'.card) *
              (if graphConn V' E' X.r X.s then 1 else 0)
          ≤ phi ^ V'.card * (1 - phi) ^ (X.G.W.card - V'.card) *
            ∑ E' ∈ X.G.F.powerset, pEff ^ E'.card * (1 - pEff) ^ (X.G.F.card - E'.card) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun E' _ ↦ by
              have he_nn : 0 ≤ pEff ^ E'.card * (1 - pEff) ^ (X.G.F.card - E'.card) :=
                mul_nonneg (pow_nonneg he0 _) (pow_nonneg (by linarith) _)
              split_ifs <;> linarith) hv0
        _ = phi ^ V'.card * (1 - phi) ^ (X.G.W.card - V'.card) := by
            rw [sum_powerset_bernoulli, mul_one]
    · rw [ite_eq_right hc]
      have h0 : (∑ E' ∈ X.G.F.powerset, pEff ^ E'.card * (1 - pEff) ^ (X.G.F.card - E'.card) *
          (if graphConn V' E' X.r X.s then 1 else 0)) = 0 :=
        Finset.sum_eq_zero fun E' hE' ↦ by
          rw [ite_eq_right fun h ↦ hc (h.mono Finset.Subset.rfl (Finset.mem_powerset.mp hE')),
            mul_zero]
      rw [h0, mul_zero]
  have hge : pEff ^ X.G.F.card * ustconProb phi 1 X ≤ ustconProb phi pEff X := by
    rw [ustconProb_edgeOne_eq_sum_vertices, ustconProb_eq_sum_bernoulli]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun V' _ ↦ ?_
    have hv0 : 0 ≤ phi ^ V'.card * (1 - phi) ^ (X.G.W.card - V'.card) :=
      mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (by linarith) _)
    have hsingle : pEff ^ X.G.F.card * (if graphConn V' X.G.F X.r X.s then 1 else 0) ≤
        ∑ E' ∈ X.G.F.powerset, pEff ^ E'.card * (1 - pEff) ^ (X.G.F.card - E'.card) *
          (if graphConn V' E' X.r X.s then 1 else 0) := by
      have hs := Finset.single_le_sum
        (f := fun E' ↦ pEff ^ E'.card * (1 - pEff) ^ (X.G.F.card - E'.card) *
          (if graphConn V' E' X.r X.s then 1 else 0))
        (fun E' _ ↦ by
          have he_nn : 0 ≤ pEff ^ E'.card * (1 - pEff) ^ (X.G.F.card - E'.card) :=
            mul_nonneg (pow_nonneg he0 _) (pow_nonneg (by linarith) _)
          split_ifs <;> linarith)
        (Finset.mem_powerset_self X.G.F)
      simpa only [Nat.sub_self, pow_zero, mul_one] using hs
    have hmul := mul_le_mul_of_nonneg_left hsingle hv0
    split_ifs at hmul ⊢ <;> linarith
  have hdiff : ustconProb phi 1 X - ustconProb phi pEff X ≤ 1 - pEff ^ X.G.F.card := by
    have hu1 := (ustconProb_bounds hp0 hp1 zero_le_one le_rfl X).2
    have h1p : 0 ≤ 1 - pEff ^ X.G.F.card := sub_nonneg.mpr (pow_le_one₀ he0 he1)
    calc ustconProb phi 1 X - ustconProb phi pEff X
        ≤ (1 - pEff ^ X.G.F.card) * ustconProb phi 1 X := by linarith
      _ ≤ (1 - pEff ^ X.G.F.card) * 1 := mul_le_mul_of_nonneg_left hu1 h1p
      _ = 1 - pEff ^ X.G.F.card := mul_one _
  rw [abs_of_nonpos (by linarith)]
  linarith

/-- Single-query saturation-and-rounding reduction from `phi,1-U-ST-CON` to `phi,eta-U-ST-CON` for
any rationals `0 < phi < 1` and `0 < eta < 1` (`ustcon.tex:270–382`). -/
theorem batchReducible_ustconProb_edgeOne_to_general {phi eta : ℚ}
    (hp0 : 0 < phi) (hp1 : phi < 1) (he0 : 0 < eta) (he1 : eta < 1) :
    PolyTimeBatchReducible encProbUSTCON encRat encProbUSTCON encRat ratBitSize
      (ustconProb phi 1) (ustconProb phi eta) := by
  let ζ : ℚ := phi * eta ^ 2
  have hζ0 : 0 < ζ := by dsimp [ζ]; positivity
  have hζ1 : ζ < 1 := by
    have : eta ^ 2 < 1 := by nlinarith
    have : phi * eta ^ 2 < 1 * 1 := mul_lt_mul'' hp1 this hp0.le (sq_nonneg eta)
    dsimp [ζ]; linarith
  let qOf (X : ProbUSTCONInput) : ℕ :=
    ζ.den * (phi.den.size * X.G.W.card + X.G.F.card + 2)
  let query (X : ProbUSTCONInput) : ProbUSTCONInput := saturateEdges X (qOf X)
  let bound (X : ProbUSTCONInput) : ℕ :=
    phi.den.size * (X.G.W.card + X.G.F.card * qOf X) +
    eta.den.size * (2 * X.G.F.card * qOf X) + 2
  let recover (p : ProbUSTCONInput × ℚ) : ℚ :=
    let D : ℚ := (phi.den : ℚ) ^ p.1.G.W.card
    (ratRoundNat (D * p.2) : ℚ) / D
  have hraw : ComputableInPolyTime (fun X : ProbUSTCONInput ↦ (X.G, (X.r, X.s)))
      encProbUSTCON (encPair encFinSimpleGraph (encPair encNat encNat)) :=
    (ComputableInPolyTime.id' (encIn := encProbUSTCON)).of_enc_eq fun _ ↦ rfl
  have hG := (ComputableInPolyTime.fst encFinSimpleGraph (encPair encNat encNat)).comp hraw
  have hcW : ComputableInPolyTime (fun X : ProbUSTCONInput ↦ X.G.W.card) encProbUSTCON encUnary :=
    (computableInPolyTime_graphCardW.comp hG).of_enc_eq fun _ ↦ rfl
  have hcF : ComputableInPolyTime (fun X : ProbUSTCONInput ↦ X.G.F.card) encProbUSTCON encUnary :=
    (computableInPolyTime_graphCardF.comp hG).of_enc_eq fun _ ↦ rfl
  have addU {f g : ProbUSTCONInput → ℕ} (hf : ComputableInPolyTime f encProbUSTCON encUnary)
      (hg : ComputableInPolyTime g encProbUSTCON encUnary) :
      ComputableInPolyTime (fun x ↦ f x + g x) encProbUSTCON encUnary :=
    ComputableInPolyTime.unary_add.comp (hf.prod hg)
  have mulU {f g : ProbUSTCONInput → ℕ} (hf : ComputableInPolyTime f encProbUSTCON encUnary)
      (hg : ComputableInPolyTime g encProbUSTCON encUnary) :
      ComputableInPolyTime (fun x ↦ f x * g x) encProbUSTCON encUnary :=
    ComputableInPolyTime.unary_mul.comp (hf.prod hg)
  have hq : ComputableInPolyTime qOf encProbUSTCON encUnary :=
    mulU (ComputableInPolyTime.const ζ.den)
      (addU (addU (mulU (ComputableInPolyTime.const phi.den.size) hcW) hcF)
        (ComputableInPolyTime.const 2))
  have hquery : ComputableInPolyTime query encProbUSTCON encProbUSTCON :=
    (computableInPolyTime_subdivideGraph ComputableInPolyTime.id' hq
      (hq.comp (ComputableInPolyTime.fst encProbUSTCON (encPair encNat encNat)))).of_enc_eq
      fun _ ↦ rfl
  have hbound : ComputableInPolyTime bound encProbUSTCON encUnary :=
    addU (addU
      (mulU (ComputableInPolyTime.const phi.den.size) (addU hcW (mulU hcF hq)))
      (mulU (ComputableInPolyTime.const eta.den.size)
        (mulU (mulU (ComputableInPolyTime.const 2) hcF) hq)))
      (ComputableInPolyTime.const 2)
  have hrecover : ComputableInPolyTime recover (encPair encProbUSTCON encRat) encRat := by
    have hX := ComputableInPolyTime.fst encProbUSTCON encRat
    have hO := ComputableInPolyTime.snd encProbUSTCON encRat
    have hD := ComputableInPolyTime.rat_pow' (ComputableInPolyTime.const (phi.den : ℚ))
      (hcW.comp hX)
    have hZ := ComputableInPolyTime.rat_natCast.comp
      (computableInPolyTime_ratRoundNat.comp (ComputableInPolyTime.rat_mul' hD hO))
    exact (ComputableInPolyTime.rat_div' hZ hD).of_enc_eq fun _ ↦ rfl
  refine PolyTimeBatchReducible.of_single 0 query bound recover hquery hbound hrecover
    (fun X ↦ ?_) (fun X ↦ ?_)
  · obtain ⟨hW, hF⟩ := card_subdivideGraph_le X (qOf X) (fun _ ↦ qOf X)
    exact (ratBitSize_ustconProb_le hp0.le hp1.le he0.le he1.le (query X)).trans
      (Nat.add_le_add_right
        (Nat.add_le_add (Nat.mul_le_mul_left _ hW) (Nat.mul_le_mul_left _ hF)) 2)
  · set n := X.G.W.card
    set m := X.G.F.card
    set D : ℕ := phi.den ^ n
    have hD_pos : (0 : ℚ) < D := by positivity
    obtain ⟨z, hz⟩ := ustconProb_eq_int_div phi 1 X
    simp only [Rat.den_one, one_pow, mul_one] at hz
    have hz_nonneg : 0 ≤ z := by
      have h0 := (ustconProb_bounds hp0.le hp1.le zero_le_one le_rfl X).1
      rw [hz, div_nonneg_iff] at h0
      rcases h0 with ⟨h, _⟩ | ⟨_, h⟩
      · exact_mod_cast h
      · linarith
    set Z : ℕ := z.toNat
    have hzZ : (z : ℚ) = (Z : ℚ) := by exact_mod_cast (Int.toNat_of_nonneg hz_nonneg).symm
    rw [hzZ] at hz
    let pEff : ℚ := 1 - (1 - ζ) ^ qOf X
    have hpEff0 : 0 ≤ pEff := sub_nonneg.mpr (pow_le_one₀ (by linarith) (by linarith))
    have hpEff1 : pEff ≤ 1 := sub_le_self 1 (pow_nonneg (by linarith) _)
    have herr : |(D : ℚ) * ustconProb phi eta (query X) - (Z : ℚ)| < 1 / 2 := by
      have hZ_eq : (Z : ℚ) = (D : ℚ) * ustconProb phi 1 X := by
        rw [hz, mul_div_cancel₀ _ hD_pos.ne']
      rw [hZ_eq, ← mul_sub, abs_mul, abs_of_pos hD_pos,
        show ustconProb phi eta (query X) = ustconProb phi pEff X from
          ustconProb_saturateEdges phi eta X (qOf X)]
      have h1 := abs_ustconProb_sub_edgeOne_le hp0.le hp1.le hpEff0 hpEff1 X
      have h2 : 1 - pEff ^ m ≤ (m : ℚ) * (1 - ζ) ^ qOf X :=
        rat_prob_saturation_le hζ0.le hζ1.le m (qOf X)
      have h3 : (1 - ζ) ^ qOf X ≤ (1 / 2 : ℚ) ^ (phi.den.size * n + m + 2) :=
        one_sub_rat_pow_den_mul_le hζ0 hζ1 _
      have hD_le : (D : ℚ) ≤ (2 : ℚ) ^ (phi.den.size * n) := by
        rw [pow_mul]
        exact_mod_cast Nat.pow_le_pow_left (Nat.lt_size_self phi.den).le n
      have hm_le : (m : ℚ) ≤ (2 : ℚ) ^ m := by
        exact_mod_cast (Nat.lt_two_pow_self (n := m)).le
      calc (D : ℚ) * |ustconProb phi pEff X - ustconProb phi 1 X|
          ≤ (D : ℚ) * ((m : ℚ) * (1 - ζ) ^ qOf X) :=
            mul_le_mul_of_nonneg_left (h1.trans h2) hD_pos.le
        _ ≤ (2 : ℚ) ^ (phi.den.size * n) *
            ((2 : ℚ) ^ m * (1 / 2 : ℚ) ^ (phi.den.size * n + m + 2)) :=
            mul_le_mul hD_le (mul_le_mul hm_le h3 (pow_nonneg (by linarith) _) (by positivity))
              (by positivity) (by positivity)
        _ = 1 / 4 := by
            have hne2 : (2 : ℚ) ^ (phi.den.size * n + m) ≠ 0 := pow_ne_zero _ (by norm_num)
            rw [one_div, inv_pow, ← mul_assoc, ← pow_add,
              show phi.den.size * n + m + 2 = (phi.den.size * n + m) + 2 by ring,
              pow_add (2 : ℚ) (phi.den.size * n + m) 2, mul_inv_rev,
              mul_comm ((2 : ℚ) ^ 2)⁻¹, ← mul_assoc, mul_inv_cancel₀ hne2, one_mul]
            norm_num
        _ < 1 / 2 := by norm_num
    dsimp only [recover]
    have hDcast : ((phi.den : ℚ) ^ n) = (D : ℚ) := by simp [D]
    rw [hDcast, ratRoundNat_eq_of_abs_sub_lt_half herr, hz]

/-- Non-adaptive polynomial-time batch reduction from `SharpTwoSAT` to `ustconProb phi eta` for all
rational probabilities `0 < phi ≤ 1` and `0 < eta ≤ 1` with `phi < 1 ∨ eta < 1`
(**Proposition 2.5**, reused directly in Section 6). -/
theorem batchReducible_sharpTwoSAT_ustconProb {phi eta : ℚ}
    (hp0 : 0 < phi) (hp1 : phi ≤ 1) (he0 : 0 < eta) (he1 : eta ≤ 1)
    (hstrict : phi < 1 ∨ eta < 1) :
    PolyTimeBatchReducible encCNF encNat encProbUSTCON encRat ratBitSize
      SharpTwoSAT (ustconProb phi eta) := by
  rcases eq_or_lt_of_le hp1 with rfl | hp_lt
  · exact batchReducible_sharpTwoSAT_ustconProb_one he0 (hstrict.resolve_left (lt_irrefl 1))
  · rcases eq_or_lt_of_le he1 with rfl | he_lt
    · exact batchReducible_sharpTwoSAT_ustconProb_edgeOne hp0 hp_lt
    · exact (batchReducible_sharpTwoSAT_ustconProb_edgeOne hp0 hp_lt).trans
        (batchReducible_ustconProb_edgeOne_to_general hp0 hp_lt he0 he_lt)

/-- **Proposition 2.5** (`\label{prp:stconhard2}`, `ustcon.tex:7–12`): for any fixed rational
probabilities `0 < φ ≤ 1` and `0 < η ≤ 1` with `φ < 1` or `η < 1`, the problem `φ,η-U-ST-CON` is
`#P`-hard under polynomial-time rational counting Turing reductions. Proved under standard Lean
axioms. -/
theorem ustconProb_sharpPHard_le {phi eta : ℚ}
    (hp0 : 0 < phi) (hp1 : phi ≤ 1) (he0 : 0 < eta) (he1 : eta ≤ 1)
    (hstrict : phi < 1 ∨ eta < 1) :
    RatCountingTuringHard encProbUSTCON (ustconProb phi eta) :=
  ratCountingTuringHard_of_batch_sharpTwoSAT
    (batchReducible_sharpTwoSAT_ustconProb hp0 hp1 he0 he1 hstrict)

/-- **Proposition 2.4** (`\label{prp:stconhard}`, `prelim.tex:208–210`): for any fixed rational
probabilities `0 < φ ≤ 1` and `0 < η < 1`, the problem `φ,η-U-ST-CON` is `#P`-hard under
polynomial-time rational counting Turing reductions. Proved under standard Lean axioms. -/
theorem ustconProb_sharpPHard {phi eta : ℚ}
    (hp0 : 0 < phi) (hp1 : phi ≤ 1) (he0 : 0 < eta) (he1 : eta < 1) :
    RatCountingTuringHard encProbUSTCON (ustconProb phi eta) :=
  ustconProb_sharpPHard_le hp0 hp1 he0 he1.le (Or.inr he1)

end Papers.arxiv_2209_11177
