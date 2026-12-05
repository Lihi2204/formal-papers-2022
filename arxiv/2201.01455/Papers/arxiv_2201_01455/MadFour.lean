module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel W. Cranston, "Odd Colorings of
   Sparse Graphs", arXiv:2201.01455, https://arxiv.org/abs/2201.01455. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_01455.Basic

import Papers.arxiv_2201_01455.IntroResults
import Papers.arxiv_2201_01455.SubdivisionBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Odd Chromatic Number Bound for Graphs with $\mathrm{mad}(G) < 4$ and Sharpness Conjecture

Formalization of the general upper bound, sharpness, and sharpness conjecture from
`draft.tex` (`\label{mad4thm}` and `\label{conj1}`, together with
the $C_5$ counterexample refuting `\label{conj1}` on `4/3 < ε ≤ 8/5`, the repaired open
conjecture on `0 < ε ≤ 4/3`, and the $C_{3s+1}$ boundary check at $\varepsilon = 2$) on
canonical `SimpleGraph` carriers using standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `Papers.«arxiv-2201.01455».oddChromaticNumber_le_floor_eight_div_add_two`:
  for $0 < \varepsilon \le 8/5$ and $\mathrm{mad}(G) \le 4 - \varepsilon$,
  $\chi_o(G) \le \lfloor 8/\varepsilon \rfloor + 2$.
- `Papers.«arxiv-2201.01455».madFour_upper_and_sharpness`:
  combined upper bound and asymptotic sharpness sequence approaching $\mathrm{mad} = 4$.
- `Papers.«arxiv-2201.01455».cycleGraph_five_refutes_oddColoringMadBound`,
  `Papers.«arxiv-2201.01455».not_compiledOddColoringMadConjecture`,
  `Papers.«arxiv-2201.01455».not_oddColoringMadConjecture_gt_four_thirds`:
  $C_5$ refutation of the compiled `0 < ε ≤ 8/5` range of Conjecture 1 (`\label{conj1}`) and
  of every upper threshold above `4/3`.
- `Papers.«arxiv-2201.01455».OddColoringMadConjecture`,
  `Papers.«arxiv-2201.01455».oddColoringMadConjecture_def`,
  `Papers.«arxiv-2201.01455».oddColoringMadConjecture_iff`,
  `Papers.«arxiv-2201.01455».OddColoringMadConjecture.oddChromaticNumber_le`,
  `Papers.«arxiv-2201.01455».oddColoringMadConjecture_iff_forall`:
  the repaired sharp conjecture $\chi_o(G) \le \lfloor 8/\varepsilon \rfloor - 1$ for
  $0 < \varepsilon \le 4/3$ and $\mathrm{mad}(G) \le 4 - \varepsilon$.
- `Papers.«arxiv-2201.01455».not_oddColoringMadConjecture_extended_to_two`,
  `Papers.«arxiv-2201.01455».not_oddColoringMadConjecture_for_two`:
  refutation of extending the conjectured bound to $\varepsilon = 2$ via cycles $C_{3s+1}$.

## Source correspondence

Formalizes `draft.tex` (`arXiv:2201.01455v1`) lines 123-129,
312-381, and 413-421.

## Formalization notes

Conjecture 1 (`\label{conj1}`, `draft.tex:413-417`) fails for `4/3 < ε ≤ 8/5` on $C_5$ and is
repaired to `0 < ε ≤ 4/3`; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2201_01455

open scoped Finset

/-! ### 1. Degree-`3` Reduction and Discharging Helpers -/

section MadFourHelpers

private lemma oddColorable_of_induce_compl_singleton_deg_three {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hk : 7 ≤ k) {v : V}
    (hv : G.degree v = 3) (hsub : (G.induce ({v}ᶜ : Set V)).OddColorable k) :
    G.OddColorable k := by
  classical
  obtain ⟨φ, hφ⟩ := SimpleGraph.oddColorable_iff.mp hsub
  let A : Finset V := Finset.univ.erase v
  let c0 : V → Fin k := fun x ↦ if hx : x = v then ⟨0, by omega⟩ else φ ⟨x, hx⟩
  have hc0_A : ∀ x (hx : x ∈ A), c0 x = φ ⟨x, (Finset.mem_erase.mp hx).1⟩ := fun x hx ↦ by
    simp only [c0, (Finset.mem_erase.mp hx).1, ↓reduceDIte]
  let d₀ : Fin k := ⟨0, by omega⟩
  let forb : Finset (Fin k) :=
    (G.neighborFinset v).image c0 ∪
    (G.neighborFinset v).image
      (fun w ↦ SimpleGraph.oddColorWitness (G.neighborFinset w ∩ A) c0 d₀)
  have hforb : forb.card < k := by
    have hle : forb.card ≤
        ((G.neighborFinset v).image c0).card +
        ((G.neighborFinset v).image
          (fun w ↦ SimpleGraph.oddColorWitness (G.neighborFinset w ∩ A) c0 d₀)).card :=
      Finset.card_union_le _ _
    have hc1 : ((G.neighborFinset v).image c0).card ≤ (G.neighborFinset v).card :=
      Finset.card_image_le
    have hc2 :
        ((G.neighborFinset v).image
          (fun w ↦ SimpleGraph.oddColorWitness (G.neighborFinset w ∩ A) c0 d₀)).card ≤
          (G.neighborFinset v).card :=
      Finset.card_image_le
    rw [G.card_neighborFinset_eq_degree, hv] at hc1 hc2
    omega
  obtain ⟨α, hα_not⟩ := exists_color_notMem_finset forb hforb
  let c := Function.update c0 v α
  refine oddColorable_of_admitsOddColorOn_univ (c := c) ?_ ?_
  · intro a b hab
    by_cases ha : a = v
    · subst ha
      have hbv : b ≠ a := hab.ne.symm
      have hb_mem : c0 b ∈ forb :=
        Finset.mem_union_left _ (Finset.mem_image_of_mem c0 ((G.mem_neighborFinset a b).mpr hab))
      have hne : α ≠ c0 b := fun h ↦ hα_not (h ▸ hb_mem)
      dsimp only [c]
      rw [Function.update_self, Function.update_of_ne hbv]
      exact hne
    · by_cases hb : b = v
      · subst hb
        have ha_mem : c0 a ∈ forb :=
          Finset.mem_union_left _
            (Finset.mem_image_of_mem c0 ((G.mem_neighborFinset b a).mpr hab.symm))
        have hne : α ≠ c0 a := fun h ↦ hα_not (h ▸ ha_mem)
        dsimp only [c]
        rw [Function.update_of_ne ha, Function.update_self]
        exact hne.symm
      · dsimp only [c]
        rw [Function.update_of_ne ha, Function.update_of_ne hb]
        simp only [c0, ha, hb, ↓reduceDIte]
        exact hφ.isProperColoring (u := ⟨a, ha⟩) (v := ⟨b, hb⟩) hab
  · intro x
    by_cases hxv : x = v
    · subst hxv
      exact Or.inl (by rw [hv]; exact ⟨1, rfl⟩)
    · refine Or.inr ?_
      have hxA : x ∈ A := Finset.mem_erase.mpr ⟨hxv, Finset.mem_univ x⟩
      have hA_ins : insert v A = Finset.univ := Finset.insert_erase (Finset.mem_univ v)
      have hφ' : (G.induce (A : Set V)).IsOddColoring
          (fun y ↦ φ ⟨y.1, (Finset.mem_erase.mp y.2).1⟩) := by
        let e : (G.induce (A : Set V)) ≃g (G.induce ({v}ᶜ : Set V)) :=
          { toFun := fun y ↦ ⟨y.1, (Finset.mem_erase.mp y.2).1⟩
            invFun := fun y ↦ ⟨y.1, Finset.mem_erase.mpr ⟨y.2, Finset.mem_univ _⟩⟩
            left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
        exact (e.isOddColoring_iff φ).mpr hφ
      have hadmA : AdmitsOddColorOn G A c0 x :=
        admitsOddColorOn_of_induce hφ' (fun y hy ↦ hc0_A y hy) hxA
      rw [← hA_ins]
      by_cases hadj_xv : G.Adj x v
      · have hw_mem : SimpleGraph.oddColorWitness (G.neighborFinset x ∩ A) c0 d₀ ∈ forb :=
          Finset.mem_union_right _
            (Finset.mem_image_of_mem _ ((G.mem_neighborFinset v x).mpr hadj_xv.symm))
        have hne : α ≠ SimpleGraph.oddColorWitness (G.neighborFinset x ∩ A) c0 d₀ :=
          fun h ↦ hα_not (h ▸ hw_mem)
        exact admitsOddColorOn_insert_of_adj_ne_witness (Finset.notMem_erase v Finset.univ)
          hadj_xv hne
      · exact admitsOddColorOn_insert_of_not_adj (Finset.notMem_erase v Finset.univ) α
          hadj_xv hadmA

private lemma exists_deg_four_le_charge_le {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {ε : ℝ}
    (hmad : G.maxAverageDegree ≤ 4 - ε)
    (hdeg : ∀ v : V, G.degree v = 2 ∨ 4 ≤ G.degree v)
    (hnoadj2 : ∀ u v : V, G.Adj u v → G.degree u = 2 → G.degree v ≠ 2) :
    ∃ v : V, 4 ≤ G.degree v ∧
      (G.degree v : ℝ) - (1 - ε / 2) * (G.twoNeighborCount v : ℝ) ≤ 4 - ε := by
  classical
  let x : ℝ := 1 - ε / 2
  let V₂ : Finset V := Finset.univ.filter (fun v : V ↦ G.degree v = 2)
  let V₄ : Finset V := Finset.univ.filter (fun v : V ↦ 4 ≤ G.degree v)
  have hV₄_ne : V₄.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    let u : V := Classical.arbitrary V
    have hu_not : u ∉ V₄ := hemp ▸ Finset.notMem_empty u
    have hu2 : G.degree u = 2 := (hdeg u).resolve_right fun h4 ↦
      hu_not (Finset.mem_filter.mpr ⟨Finset.mem_univ u, h4⟩)
    have hne_nbr : (G.neighborFinset u).Nonempty :=
      Finset.card_pos.mp (by rw [G.card_neighborFinset_eq_degree, hu2]; omega)
    obtain ⟨w, hw⟩ := hne_nbr
    have hadj : G.Adj u w := (G.mem_neighborFinset u w).mp hw
    have hw_not : w ∉ V₄ := hemp ▸ Finset.notMem_empty w
    have hw2 : G.degree w = 2 := (hdeg w).resolve_right fun h4 ↦
      hw_not (Finset.mem_filter.mpr ⟨Finset.mem_univ w, h4⟩)
    exact hnoadj2 u w hadj hu2 hw2
  have hdbl : (∑ _u ∈ V₂, (2 : ℕ)) = ∑ v ∈ V₄, G.twoNeighborCount v := by
    have hL : (∑ _u ∈ V₂, (2 : ℕ)) = ∑ u ∈ V₂, ∑ v ∈ V₄, if G.Adj u v then 1 else 0 := by
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      have hdu : G.degree u = 2 := (Finset.mem_filter.mp hu).2
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one, ← hdu,
        ← G.card_neighborFinset_eq_degree]
      congr 1
      ext v
      simp only [V₄, Finset.mem_filter, Finset.mem_univ, true_and, G.mem_neighborFinset]
      exact ⟨fun huv ↦ ⟨(hdeg v).resolve_left (hnoadj2 u v huv hdu), huv⟩, fun h ↦ h.2⟩
    have hR : ∑ v ∈ V₄, G.twoNeighborCount v =
        ∑ v ∈ V₄, ∑ u ∈ V₂, if G.Adj u v then 1 else 0 := by
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [SimpleGraph.twoNeighborCount_def, ← Finset.sum_filter, Finset.sum_const,
        smul_eq_mul, mul_one]
      congr 1
      ext u
      simp only [V₂, Finset.mem_filter, Finset.mem_univ, true_and,
        SimpleGraph.mem_twoNeighborFinset_iff]
      exact ⟨fun ⟨hvu, hu2⟩ ↦ ⟨hu2, hvu.symm⟩, fun ⟨hu2, huv⟩ ↦ ⟨huv.symm, hu2⟩⟩
    rw [hL, hR, Finset.sum_comm]
  have hdblR : (∑ _u ∈ V₂, (2 : ℝ)) = ∑ v ∈ V₄, (G.twoNeighborCount v : ℝ) := by
    exact_mod_cast hdbl
  let f : V → ℝ := fun v ↦
    if G.degree v = 2 then 2 + 2 * x else (G.degree v : ℝ) - x * (G.twoNeighborCount v : ℝ)
  have hdisj : Disjoint V₂ V₄ := Finset.disjoint_filter.mpr fun _ _ h2 h4 ↦ by omega
  have hunion : V₂ ∪ V₄ = Finset.univ := by
    ext v
    simp only [V₂, V₄, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact hdeg v
  have hsum_eq : (∑ v : V, f v) = ∑ v : V, (G.degree v : ℝ) := by
    have hf_split : (∑ v : V, f v) = (∑ v ∈ V₂, f v) + ∑ v ∈ V₄, f v := by
      rw [← Finset.sum_union hdisj, hunion]
    have hd_split : (∑ v : V, (G.degree v : ℝ)) =
        (∑ v ∈ V₂, (G.degree v : ℝ)) + ∑ v ∈ V₄, (G.degree v : ℝ) := by
      rw [← Finset.sum_union hdisj, hunion]
    have hV₂ : (∑ v ∈ V₂, f v) = (∑ v ∈ V₂, (G.degree v : ℝ)) + x * ∑ _v ∈ V₂, (2 : ℝ) := by
      have hcongr : ∑ v ∈ V₂, f v = ∑ v ∈ V₂, ((G.degree v : ℝ) + x * 2) := by
        refine Finset.sum_congr rfl fun v hv ↦ ?_
        have hdv : G.degree v = 2 := (Finset.mem_filter.mp hv).2
        simp only [f, hdv, ↓reduceIte, Nat.cast_ofNat]
        ring
      rw [hcongr, Finset.sum_add_distrib, Finset.mul_sum]
    have hV₄ : (∑ v ∈ V₄, f v) =
        (∑ v ∈ V₄, (G.degree v : ℝ)) - x * ∑ v ∈ V₄, (G.twoNeighborCount v : ℝ) := by
      have hcongr : ∑ v ∈ V₄, f v =
          ∑ v ∈ V₄, ((G.degree v : ℝ) - x * (G.twoNeighborCount v : ℝ)) := by
        refine Finset.sum_congr rfl fun v hv ↦ ?_
        have hdv4 : 4 ≤ G.degree v := (Finset.mem_filter.mp hv).2
        have hdv2 : G.degree v ≠ 2 := by omega
        simp only [f, hdv2, ↓reduceIte]
      rw [hcongr, Finset.sum_sub_distrib, Finset.mul_sum]
    rw [hf_split, hV₂, hV₄, hdblR, hd_split]
    ring
  have hsum_le : (∑ v : V, f v) ≤ (4 - ε) * (Fintype.card V : ℝ) := by
    rw [hsum_eq]
    refine G.sum_degrees_le_maxAverageDegree_mul_card.trans ?_
    exact mul_le_mul_of_nonneg_right hmad (Nat.cast_nonneg _)
  by_contra hall
  push Not at hall
  have hle_all : ∀ v ∈ (Finset.univ : Finset V), 4 - ε ≤ f v := by
    intro v _
    rcases hdeg v with hv2 | hv4
    · have hfv : f v = 4 - ε := by
        simp only [f, hv2, ↓reduceIte, x]
        ring
      exact hfv.symm.le
    · have hvne : G.degree v ≠ 2 := by omega
      have hfv : f v = (G.degree v : ℝ) - x * (G.twoNeighborCount v : ℝ) := by
        simp only [f, hvne, ↓reduceIte]
      exact hfv.symm ▸ (hall v hv4).le
  obtain ⟨v₀, hv₀⟩ := hV₄_ne
  have hv₀4 : 4 ≤ G.degree v₀ := (Finset.mem_filter.mp hv₀).2
  have hv₀_ne : G.degree v₀ ≠ 2 := by omega
  have hlt_v₀ : 4 - ε < f v₀ := by
    have hfv₀ : f v₀ = (G.degree v₀ : ℝ) - x * (G.twoNeighborCount v₀ : ℝ) := by
      simp only [f, hv₀_ne, ↓reduceIte]
    exact hfv₀.symm ▸ hall v₀ hv₀4
  have hsum_lt : (4 - ε) * (Fintype.card V : ℝ) < ∑ v : V, f v := by
    calc (4 - ε) * (Fintype.card V : ℝ)
        = ∑ _v ∈ (Finset.univ : Finset V), (4 - ε) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
      _ < ∑ v ∈ (Finset.univ : Finset V), f v :=
            Finset.sum_lt_sum hle_all ⟨v₀, Finset.mem_univ v₀, hlt_v₀⟩
  linarith

private lemma oddColorable_of_discharging_vertex {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {ε : ℝ} (hε0 : 0 < ε) (hε8 : ε ≤ 8 / 5)
    (hnoadj2 : ∀ u w : V, G.Adj u w → G.degree u = 2 → G.degree w ≠ 2)
    {v : V} (hv4 : 4 ≤ G.degree v)
    (hfv : (G.degree v : ℝ) - (1 - ε / 2) * (G.twoNeighborCount v : ℝ) ≤ 4 - ε)
    (hsub : (G.induce ((insert v (G.twoNeighborFinset v) : Finset V) : Set V)ᶜ).OddColorable
      (⌊8 / ε⌋₊ + 2)) :
    G.OddColorable (⌊8 / ε⌋₊ + 2) := by
  let k : ℕ := ⌊8 / ε⌋₊ + 2
  have h5_div : (5 : ℝ) ≤ 8 / ε := by
    rw [le_div_iff₀ hε0]
    linarith
  have hk7 : 7 ≤ k := by
    have h5_fl : 5 ≤ ⌊8 / ε⌋₊ := Nat.le_floor h5_div
    omega
  have hk5 : 5 ≤ k := by omega
  let x : ℝ := 1 - ε / 2
  have hx0 : 0 < x := by dsimp only [x]; linarith
  have hx1 : x < 1 := by dsimp only [x]; linarith
  let d : ℕ := G.degree v
  let d₂ : ℕ := G.twoNeighborCount v
  have hfv' : (d : ℝ) - x * (d₂ : ℝ) ≤ 4 - ε := hfv
  have hd₂_le : d₂ ≤ d := G.twoNeighborCount_le_degree v
  have hd₂_pos : 1 ≤ d₂ := by
    by_contra h0
    have hd20 : d₂ = 0 := by omega
    have hle : (d : ℝ) ≤ 4 - ε := by
      simpa [d, d₂, hd20] using hfv
    have h4 : (4 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hv4
    linarith
  have h2d_le : 2 * d - d₂ + 1 ≤ d + 4 := by
    have hd₂_posR : (0 : ℝ) < (d₂ : ℝ) := Nat.cast_pos.mpr hd₂_pos
    have hxd₂ : x * (d₂ : ℝ) < (d₂ : ℝ) := mul_lt_of_lt_one_left hd₂_posR hx1
    have hsubR : ((2 * d - d₂ + 1 : ℕ) : ℝ) = 2 * (d : ℝ) - (d₂ : ℝ) + 1 := by
      have hle2d : d₂ ≤ 2 * d := by omega
      rw [Nat.cast_add, Nat.cast_sub hle2d, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    have hltR : ((2 * d - d₂ + 1 : ℕ) : ℝ) < ((d + 5 : ℕ) : ℝ) := by
      rw [hsubR, Nat.cast_add, Nat.cast_ofNat]
      linarith
    have hltN : 2 * d - d₂ + 1 < d + 5 := Nat.cast_lt.mp hltR
    omega
  have hd_bound : d + 2 ≤ ⌊8 / ε⌋₊ := by
    have hxd_le : x * (d₂ : ℝ) ≤ x * (d : ℝ) :=
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hd₂_le) hx0.le
    have hdx_le : (d : ℝ) * (ε / 2) ≤ 4 - ε := by
      have heq : (d : ℝ) * (ε / 2) = (d : ℝ) - x * (d : ℝ) := by
        dsimp only [x]; ring
      linarith
    have hmul : ((d + 2 : ℕ) : ℝ) * ε ≤ 8 := by
      rw [Nat.cast_add, Nat.cast_ofNat]
      linarith
    exact Nat.le_floor ((le_div_iff₀ hε0).mpr hmul)
  have h2d_lt : 2 * d - d₂ < k := by omega
  let N₂ : Finset V := G.twoNeighborFinset v
  let N₄ : Finset V := G.neighborFinset v \ N₂
  let S : Finset V := insert v N₂
  let A₀ : Finset V := Sᶜ
  let A₁ : Finset V := insert v A₀
  have hA₀_coe : (A₀ : Set V) = (S : Set V)ᶜ := by
    ext z; simp [A₀]
  have hA₀_iff : ∀ z : V, z ∈ A₀ ↔ z ≠ v ∧ z ∉ N₂ := fun z ↦ by
    simp [A₀, S]
  have hv_not_A₀ : v ∉ A₀ := fun h ↦ ((hA₀_iff v).mp h).1 rfl
  obtain ⟨φ, hφ⟩ := SimpleGraph.oddColorable_iff.mp hsub
  let c0 : V → Fin k := fun z ↦
    if hz : z ∈ A₀ then φ ⟨z, hA₀_coe ▸ hz⟩ else ⟨0, by omega⟩
  have hc0_A₀ : ∀ z (hz : z ∈ A₀), c0 z = φ ⟨z, hA₀_coe ▸ hz⟩ := fun z hz ↦ by
    simp only [c0, hz, ↓reduceDIte]
  let d₀ : Fin k := ⟨0, by omega⟩
  let forb : Finset (Fin k) :=
    N₄.image c0 ∪
    N₄.image (fun w ↦ SimpleGraph.oddColorWitness (G.neighborFinset w ∩ A₀) c0 d₀) ∪
    N₂.attach.image (fun w ↦
      let hw := SimpleGraph.mem_twoNeighborFinset_iff.mp w.2
      c0 (G.otherNeighbor hw.2 hw.1.symm))
  have hN₂_sub : N₂ ⊆ G.neighborFinset v := Finset.filter_subset _ _
  have hN₄_card : N₄.card + N₂.card = d := by
    have hdisj : Disjoint N₄ N₂ := disjoint_sdiff_self_left
    have hunion : N₄ ∪ N₂ = G.neighborFinset v := Finset.sdiff_union_of_subset hN₂_sub
    rw [← Finset.card_union_of_disjoint hdisj, hunion, G.card_neighborFinset_eq_degree]
  have hforb_lt : forb.card < k := by
    have h1 : forb.card ≤
        (N₄.image c0 ∪
          N₄.image (fun w ↦ SimpleGraph.oddColorWitness (G.neighborFinset w ∩ A₀) c0 d₀)).card +
        (N₂.attach.image (fun w ↦
          let hw := SimpleGraph.mem_twoNeighborFinset_iff.mp w.2
          c0 (G.otherNeighbor hw.2 hw.1.symm))).card :=
      Finset.card_union_le _ _
    have h2 :
        (N₄.image c0 ∪
          N₄.image (fun w ↦ SimpleGraph.oddColorWitness (G.neighborFinset w ∩ A₀) c0 d₀)).card ≤
        (N₄.image c0).card +
        (N₄.image (fun w ↦ SimpleGraph.oddColorWitness (G.neighborFinset w ∩ A₀) c0 d₀)).card :=
      Finset.card_union_le _ _
    have hc1 : (N₄.image c0).card ≤ N₄.card := Finset.card_image_le
    have hc2 :
        (N₄.image (fun w ↦ SimpleGraph.oddColorWitness (G.neighborFinset w ∩ A₀) c0 d₀)).card ≤
          N₄.card :=
      Finset.card_image_le
    have hc3 :
        (N₂.attach.image (fun w ↦
          let hw := SimpleGraph.mem_twoNeighborFinset_iff.mp w.2
          c0 (G.otherNeighbor hw.2 hw.1.symm))).card ≤ N₂.card := by
      calc _ ≤ N₂.attach.card := Finset.card_image_le
        _ = N₂.card := Finset.card_attach
    have hd₂_eq : d₂ = N₂.card := rfl
    omega
  obtain ⟨α, hα_not⟩ := exists_color_notMem_finset forb hforb_lt
  let c1 := Function.update c0 v α
  have hc1_v : c1 v = α := Function.update_self _ _ _
  have hc1_A₀ : ∀ z ∈ A₀, c1 z = c0 z := fun z hz ↦
    Function.update_of_ne ((hA₀_iff z).mp hz).1 α c0
  have hφ' : (G.induce (A₀ : Set V)).IsOddColoring
      (fun y ↦ φ ⟨y.1, hA₀_coe ▸ y.2⟩) := by
    let e : (G.induce (A₀ : Set V)) ≃g (G.induce (S : Set V)ᶜ) :=
      { toFun := fun y ↦ ⟨y.1, hA₀_coe ▸ y.2⟩
        invFun := fun y ↦ ⟨y.1, hA₀_coe.symm ▸ y.2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
    exact (e.isOddColoring_iff φ).mpr hφ
  have hprop_A₀ : ∀ x ∈ A₀, ∀ y ∈ A₀, G.Adj x y → c0 x ≠ c0 y := fun x hx y hy hxy ↦ by
    rw [hc0_A₀ x hx, hc0_A₀ y hy]
    exact hφ'.isProperColoring (u := ⟨x, hx⟩) (v := ⟨y, hy⟩) hxy
  refine oddColorable_of_extend_degTwo_list hk5 N₂.toList A₁ c1 N₂.nodup_toList ?_ ?_ ?_ ?_
    ?_ ?_ ?_
  · intro w hw
    have hwN₂ : w ∈ N₂ := Finset.mem_toList.mp hw
    have hvw : G.Adj v w := (SimpleGraph.mem_twoNeighborFinset_iff.mp hwN₂).1
    intro hwA₁
    rcases Finset.mem_insert.mp hwA₁ with rfl | hwA₀
    · exact hvw.ne rfl
    · exact ((hA₀_iff w).mp hwA₀).2 hwN₂
  · intro z
    by_cases hz : z ∈ A₀
    · exact Or.inl (Finset.mem_insert_of_mem hz)
    · have hzS : z ∈ S := by simpa [A₀] using hz
      rcases Finset.mem_insert.mp hzS with rfl | hzN₂
      · exact Or.inl (Finset.mem_insert_self _ _)
      · exact Or.inr (Finset.mem_toList.mpr hzN₂)
  · intro w hw
    exact (SimpleGraph.mem_twoNeighborFinset_iff.mp (Finset.mem_toList.mp hw)).2
  · intro w hw u hwu
    have hwN₂ : w ∈ N₂ := Finset.mem_toList.mp hw
    have hdw : G.degree w = 2 := (SimpleGraph.mem_twoNeighborFinset_iff.mp hwN₂).2
    by_cases huv : u = v
    · exact huv ▸ Finset.mem_insert_self _ _
    · refine Finset.mem_insert_of_mem ((hA₀_iff u).mpr ⟨huv, fun huN₂ ↦ ?_⟩)
      have hdu : G.degree u = 2 := (SimpleGraph.mem_twoNeighborFinset_iff.mp huN₂).2
      exact hnoadj2 w u hwu hdw hdu
  · intro a ha b hb hab
    rcases Finset.mem_insert.mp ha with rfl | haA₀ <;>
      rcases Finset.mem_insert.mp hb with rfl | hbA₀
    · exact absurd rfl hab.ne
    · have hbN₄ : b ∈ N₄ := Finset.mem_sdiff.mpr
        ⟨(G.mem_neighborFinset a b).mpr hab, ((hA₀_iff b).mp hbA₀).2⟩
      have hb_mem : c0 b ∈ forb :=
        Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem c0 hbN₄))
      rw [hc1_v, hc1_A₀ b hbA₀]
      exact fun h ↦ hα_not (h ▸ hb_mem)
    · have haN₄ : a ∈ N₄ := Finset.mem_sdiff.mpr
        ⟨(G.mem_neighborFinset b a).mpr hab.symm, ((hA₀_iff a).mp haA₀).2⟩
      have ha_mem : c0 a ∈ forb :=
        Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem c0 haN₄))
      rw [hc1_A₀ a haA₀, hc1_v]
      exact fun h ↦ hα_not (h.symm ▸ ha_mem)
    · rw [hc1_A₀ a haA₀, hc1_A₀ b hbA₀]
      exact hprop_A₀ a haA₀ b hbA₀ hab
  · intro w hw a b hwa hwb hab
    have hwN₂ : w ∈ N₂ := Finset.mem_toList.mp hw
    have hvw : G.Adj v w := (SimpleGraph.mem_twoNeighborFinset_iff.mp hwN₂).1
    have hdw : G.degree w = 2 := (SimpleGraph.mem_twoNeighborFinset_iff.mp hwN₂).2
    let y := G.otherNeighbor hdw hvw.symm
    have hwy : G.Adj w y := G.otherNeighbor_adj hdw hvw.symm
    have hyv : y ≠ v := G.otherNeighbor_ne hdw hvw.symm
    have hyA₀ : y ∈ A₀ := (hA₀_iff y).mpr ⟨hyv, fun hyN₂ ↦
      hnoadj2 w y hwy hdw (SimpleGraph.mem_twoNeighborFinset_iff.mp hyN₂).2⟩
    have hy_mem : c0 y ∈ forb := by
      refine Finset.mem_union_right _ ?_
      exact Finset.mem_image.mpr ⟨⟨w, hwN₂⟩, Finset.mem_attach _ _, rfl⟩
    have hvy_ne : c1 v ≠ c1 y := by
      rw [hc1_v, hc1_A₀ y hyA₀]
      exact fun h ↦ hα_not (h ▸ hy_mem)
    have hN_w : G.neighborFinset w = {v, y} := G.neighborFinset_eq_pair_otherNeighbor hdw hvw.symm
    have ha_mem : a ∈ ({v, y} : Finset V) := hN_w ▸ (G.mem_neighborFinset w a).mpr hwa
    have hb_mem : b ∈ ({v, y} : Finset V) := hN_w ▸ (G.mem_neighborFinset w b).mpr hwb
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha_mem hb_mem
    rcases ha_mem with rfl | rfl <;> rcases hb_mem with rfl | rfl
    · exact absurd rfl hab
    · exact hvy_ne
    · exact hvy_ne.symm
    · exact absurd rfl hab
  · intro z hz hno
    rcases Finset.mem_insert.mp hz with rfl | hzA₀
    · exfalso
      have hneN₂ : N₂.Nonempty := Finset.card_pos.mp hd₂_pos
      obtain ⟨w, hwN₂⟩ := hneN₂
      have hvw : G.Adj z w := (SimpleGraph.mem_twoNeighborFinset_iff.mp hwN₂).1
      exact hno w (Finset.mem_toList.mpr hwN₂) hvw
    · refine Or.inr ?_
      have hadmA₀ : AdmitsOddColorOn G A₀ c0 z :=
        admitsOddColorOn_of_induce hφ' (fun y hy ↦ hc0_A₀ y hy) hzA₀
      by_cases hzv : G.Adj z v
      · have hzN₄ : z ∈ N₄ := Finset.mem_sdiff.mpr
          ⟨(G.mem_neighborFinset v z).mpr hzv.symm, ((hA₀_iff z).mp hzA₀).2⟩
        have hw_mem : SimpleGraph.oddColorWitness (G.neighborFinset z ∩ A₀) c0 d₀ ∈ forb :=
          Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hzN₄))
        have hne : α ≠ SimpleGraph.oddColorWitness (G.neighborFinset z ∩ A₀) c0 d₀ :=
          fun h ↦ hα_not (h ▸ hw_mem)
        exact admitsOddColorOn_insert_of_adj_ne_witness hv_not_A₀ hzv hne
      · exact admitsOddColorOn_insert_of_not_adj hv_not_A₀ α hzv hadmA₀

private lemma oddColorable_of_maxAverageDegree_le_sub (ε : ℝ) (hε0 : 0 < ε) (hε8 : ε ≤ 8 / 5) :
    ∀ (n : ℕ) {V : Type*} [Fintype V] {G : SimpleGraph V},
      Fintype.card V = n → G.maxAverageDegree ≤ 4 - ε →
      G.OddColorable (⌊8 / ε⌋₊ + 2) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ G hcard hmad
    classical
    have hk7 : 7 ≤ ⌊8 / ε⌋₊ + 2 := by
      have h5 : (5 : ℝ) ≤ 8 / ε := by
        rw [le_div_iff₀ hε0]
        linarith
      have h5n : 5 ≤ ⌊8 / ε⌋₊ := Nat.le_floor h5
      omega
    by_cases hn : n ≤ 1
    · have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (hcard ▸ hn)
      have hbot : G = ⊥ :=
        SimpleGraph.eq_bot_iff_forall_not_adj.mpr fun u v huv ↦ huv.ne (Subsingleton.elim u v)
      subst hbot
      exact SimpleGraph.oddColorable_iff.mpr
        ⟨fun _ ↦ ⟨0, by omega⟩, SimpleGraph.isProperColoring_bot _, fun v hv ↦ by simp at hv⟩
    · have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
      by_cases h0 : ∃ v : V, G.degree v = 0
      · obtain ⟨v, hv⟩ := h0
        have hlt : Fintype.card ↥(({v} : Set V)ᶜ) < n := hcard ▸ card_compl_singleton_lt v
        have hmad' : (G.induce ({v}ᶜ : Set V)).maxAverageDegree ≤ 4 - ε :=
          (G.maxAverageDegree_induce_le _).trans hmad
        exact oddColorable_of_induce_compl_singleton_deg_zero (by omega) hv (ih _ hlt rfl hmad')
      · by_cases h1 : ∃ v : V, G.degree v = 1
        · obtain ⟨v, hv⟩ := h1
          have hlt : Fintype.card ↥(({v} : Set V)ᶜ) < n := hcard ▸ card_compl_singleton_lt v
          have hmad' : (G.induce ({v}ᶜ : Set V)).maxAverageDegree ≤ 4 - ε :=
            (G.maxAverageDegree_induce_le _).trans hmad
          exact oddColorable_of_induce_compl_singleton_deg_one (by omega) hv (ih _ hlt rfl hmad')
        · by_cases h3 : ∃ v : V, G.degree v = 3
          · obtain ⟨v, hv⟩ := h3
            have hlt : Fintype.card ↥(({v} : Set V)ᶜ) < n := hcard ▸ card_compl_singleton_lt v
            have hmad' : (G.induce ({v}ᶜ : Set V)).maxAverageDegree ≤ 4 - ε :=
              (G.maxAverageDegree_induce_le _).trans hmad
            exact oddColorable_of_induce_compl_singleton_deg_three hk7 hv (ih _ hlt rfl hmad')
          · by_cases h22 : ∃ v₁ v₂ : V, G.Adj v₁ v₂ ∧ G.degree v₁ = 2 ∧ G.degree v₂ = 2
            · obtain ⟨v₁, v₂, hadj12, hd1, hd2⟩ := h22
              have hS : ({v₁, v₂} : Finset V).Nonempty := ⟨v₁, Finset.mem_insert_self _ _⟩
              have hlt : Fintype.card ↥((({v₁, v₂} : Finset V) : Set V)ᶜ) < n :=
                hcard ▸ card_induce_compl_lt hS
              have hmad' :
                  (G.induce (({v₁, v₂} : Finset V) : Set V)ᶜ).maxAverageDegree ≤ 4 - ε :=
                (G.maxAverageDegree_induce_le _).trans hmad
              exact oddColorable_of_induce_compl_pair_adj_deg_two (by omega) hadj12 hd1 hd2
                (ih _ hlt rfl hmad')
            · push Not at h0 h1 h3 h22
              have hdeg : ∀ v : V, G.degree v = 2 ∨ 4 ≤ G.degree v := fun v ↦ by
                have hv0 := h0 v
                have hv1 := h1 v
                have hv3 := h3 v
                omega
              have hnoadj2 : ∀ u v : V, G.Adj u v → G.degree u = 2 → G.degree v ≠ 2 := h22
              obtain ⟨v, hv4, hfv⟩ := exists_deg_four_le_charge_le hmad hdeg hnoadj2
              have hS : (insert v (G.twoNeighborFinset v) : Finset V).Nonempty :=
                Finset.insert_nonempty _ _
              have hlt : Fintype.card ↥(((insert v (G.twoNeighborFinset v) : Finset V) : Set V)ᶜ) <
                  n :=
                hcard ▸ card_induce_compl_lt hS
              have hmad' :
                  (G.induce
                    ((insert v (G.twoNeighborFinset v) : Finset V) : Set V)ᶜ).maxAverageDegree ≤
                    4 - ε :=
                (G.maxAverageDegree_induce_le _).trans hmad
              exact oddColorable_of_discharging_vertex hε0 hε8 hnoadj2 hv4 hfv
                (ih _ hlt rfl hmad')

end MadFourHelpers

/-! ### 2. Main Upper Bound, Sharpness, and Conjecture -/

section MainResults

/-- Every finite simple graph `G` with `G.maxAverageDegree ≤ 4 - ε` (`0 < ε ≤ 8 / 5`) has odd
chromatic number at most `⌊8 / ε⌋₊ + 2`. -/
theorem oddChromaticNumber_le_floor_eight_div_add_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} {ε : ℝ} (hε0 : 0 < ε) (hε8 : ε ≤ 8 / 5)
    (hmad : G.maxAverageDegree ≤ 4 - ε) :
    G.oddChromaticNumber ≤ ⌊8 / ε⌋₊ + 2 :=
  SimpleGraph.oddChromaticNumber_le
    (oddColorable_of_maxAverageDegree_le_sub ε hε0 hε8 (Fintype.card V) rfl hmad)

/-- Combined upper bound `G.oddChromaticNumber ≤ ⌊8 / ε⌋₊ + 2` for `0 < ε ≤ 8 / 5` and
`G.maxAverageDegree ≤ 4 - ε`, together with arbitrarily small `ε > 0` witnessing graphs with
`G.maxAverageDegree = 4 - ε` and `G.oddChromaticNumber = ⌊8 / ε⌋₊ - 1`. -/
theorem madFour_upper_and_sharpness.{u} :
    (∀ (ε : ℝ), 0 < ε → ε ≤ 8 / 5 → ∀ (V : Type u) [Fintype V] (G : SimpleGraph V),
      G.maxAverageDegree ≤ 4 - ε → G.oddChromaticNumber ≤ ⌊8 / ε⌋₊ + 2) ∧
    ∀ δ : ℝ, 0 < δ → ∃ ε : ℝ, 0 < ε ∧ ε < δ ∧ ε ≤ 8 / 5 ∧
      ∃ (N : ℕ) (G : SimpleGraph (Fin N)),
        G.maxAverageDegree = 4 - ε ∧ G.oddChromaticNumber = ⌊8 / ε⌋₊ - 1 := by
  refine ⟨fun ε hε0 hε8 V _ G hmad ↦
    oddChromaticNumber_le_floor_eight_div_add_two hε0 hε8 hmad, fun δ hδ ↦ ?_⟩
  obtain ⟨εseq, hpos, htend, hgraph⟩ := exists_seq_mad_and_oddChromaticNumber_subdivided
  have hmin : (0 : ℝ) < min δ (8 / 5) := lt_min hδ (by norm_num)
  have hev : ∀ᶠ n in Filter.atTop, εseq n < min δ (8 / 5) :=
    htend.eventually (gt_mem_nhds hmin)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨M, hM⟩ := hev
  let n : ℕ := max M 1
  have hnM : M ≤ n := le_max_left M 1
  have hn1 : 1 ≤ n := le_max_right M 1
  have hεn_lt : εseq n < min δ (8 / 5) := hM n hnM
  obtain ⟨N, G, hmad, hchi⟩ := hgraph n hn1
  refine ⟨εseq n, hpos n hn1, lt_of_lt_of_le hεn_lt (min_le_left _ _),
    (lt_of_lt_of_le hεn_lt (min_le_right _ _)).le, N, G, hmad, ?_⟩
  have h8 : 8 / εseq n = ((G.oddChromaticNumber + 1 : ℕ) : ℝ) := by
    rw [Nat.cast_add, Nat.cast_one]
    linarith
  have hfl : ⌊8 / εseq n⌋₊ = G.oddChromaticNumber + 1 := by
    rw [h8, Nat.floor_natCast]
  omega

/-- For every `ε` with `4 / 3 < ε ≤ 2` (in particular `ε = 8 / 5`), the `5`-cycle $C_5$
satisfies `maxAverageDegree ≤ 4 - ε` while `oddChromaticNumber = 5 > 4 ≥ ⌊8 / ε⌋₊ - 1`,
refuting the compiled `0 < ε ≤ 8 / 5` range of `\label{conj1}`. -/
theorem cycleGraph_five_refutes_oddColoringMadBound {ε : ℝ}
    (hε43 : 4 / 3 < ε) (hε2 : ε ≤ 2) :
    (SimpleGraph.cycleGraph 5).maxAverageDegree ≤ 4 - ε ∧
      ¬ ((SimpleGraph.cycleGraph 5).oddChromaticNumber ≤ ⌊8 / ε⌋₊ - 1) := by
  have hn3 : 3 ≤ 5 := by decide
  have hε0 : 0 < ε := by linarith
  refine ⟨?_, ?_⟩
  · rw [SimpleGraph.maxAverageDegree_cycleGraph hn3]
    linarith
  · rw [oddChromaticNumber_cycleGraph_five]
    have hlt6 : 8 / ε < ((6 : ℕ) : ℝ) := by
      rw [div_lt_iff₀ hε0]
      norm_num
      linarith
    have hfl : ⌊8 / ε⌋₊ < 6 := (Nat.floor_lt (div_nonneg (by norm_num) hε0.le)).mpr hlt6
    omega

/-- The compiled statement of Conjecture 1 (`\label{conj1}`, `0 < ε ≤ 8 / 5`) is false at
`ε = 8 / 5` on `SimpleGraph.cycleGraph 5`. -/
theorem not_compiledOddColoringMadConjecture :
    ¬ (∀ (ε : ℝ), 0 < ε → ε ≤ 8 / 5 → ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      G.maxAverageDegree ≤ 4 - ε → G.oddChromaticNumber ≤ ⌊8 / ε⌋₊ - 1) := by
  intro h
  obtain ⟨hmad, hnot⟩ :=
    cycleGraph_five_refutes_oddColoringMadBound (ε := (8 : ℝ) / 5) (by norm_num) (by norm_num)
  exact hnot (h ((8 : ℝ) / 5) (by norm_num) (by norm_num) 5 (SimpleGraph.cycleGraph 5) hmad)

/-- No upper threshold `b > 4 / 3` can replace `4 / 3` in the repaired conjecture:
`ε = min b 2` refutes the bound on `SimpleGraph.cycleGraph 5`. -/
theorem not_oddColoringMadConjecture_gt_four_thirds {b : ℝ} (hb : 4 / 3 < b) :
    ¬ (∀ (ε : ℝ), 0 < ε → ε ≤ b → ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      G.maxAverageDegree ≤ 4 - ε → G.oddChromaticNumber ≤ ⌊8 / ε⌋₊ - 1) := by
  intro h
  let ε : ℝ := min b 2
  have hε43 : 4 / 3 < ε := lt_min hb (by norm_num)
  have hε2 : ε ≤ 2 := min_le_right b 2
  have hεb : ε ≤ b := min_le_left b 2
  have hε0 : 0 < ε := by linarith
  obtain ⟨hmad, hnot⟩ := cycleGraph_five_refutes_oddColoringMadBound hε43 hε2
  exact hnot (h ε hε0 hεb 5 (SimpleGraph.cycleGraph 5) hmad)

/-- Repaired sharp odd chromatic number conjecture (restricting `\label{conj1}` from
`ε ≤ 8 / 5` to `ε ≤ 4 / 3`, since $C_5$ refutes every `ε ∈ (4 / 3, 8 / 5]`): for every
`0 < ε ≤ 4 / 3` and every finite simple graph `G` with `G.maxAverageDegree ≤ 4 - ε`,
`G.oddChromaticNumber ≤ ⌊8 / ε⌋₊ - 1`. -/
def OddColoringMadConjecture : Prop :=
  ∀ (ε : ℝ), 0 < ε → ε ≤ 4 / 3 → ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    G.maxAverageDegree ≤ 4 - ε → G.oddChromaticNumber ≤ ⌊8 / ε⌋₊ - 1

/-- Definitional unfolding of `OddColoringMadConjecture`. -/
theorem oddColoringMadConjecture_def :
    OddColoringMadConjecture =
      (∀ (ε : ℝ), 0 < ε → ε ≤ 4 / 3 → ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
        G.maxAverageDegree ≤ 4 - ε → G.oddChromaticNumber ≤ ⌊8 / ε⌋₊ - 1) := by
  unfold OddColoringMadConjecture; rfl

/-- Characterization of `OddColoringMadConjecture`. -/
@[simp]
theorem oddColoringMadConjecture_iff :
    OddColoringMadConjecture ↔
      ∀ (ε : ℝ), 0 < ε → ε ≤ 4 / 3 → ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
        G.maxAverageDegree ≤ 4 - ε → G.oddChromaticNumber ≤ ⌊8 / ε⌋₊ - 1 := by
  rw [oddColoringMadConjecture_def]

/-- Transfer of `OddColoringMadConjecture` to finite graphs on an arbitrary vertex type `V`. -/
theorem OddColoringMadConjecture.oddChromaticNumber_le
    (h : OddColoringMadConjecture) {V : Type*} [Fintype V] {G : SimpleGraph V}
    {ε : ℝ} (hε0 : 0 < ε) (hε43 : ε ≤ 4 / 3) (hmad : G.maxAverageDegree ≤ 4 - ε) :
    G.oddChromaticNumber ≤ ⌊8 / ε⌋₊ - 1 := by
  rw [oddColoringMadConjecture_iff] at h
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let G' : SimpleGraph (Fin (Fintype.card V)) := G.map e.toEmbedding
  let φ : G ≃g G' := SimpleGraph.Iso.map e G
  rw [φ.oddChromaticNumber_eq]
  exact h ε hε0 hε43 (Fintype.card V) G' (φ.maxAverageDegree_eq ▸ hmad)

/-- Equivalence between `OddColoringMadConjecture` (stated over `Fin n`) and universal
quantification over finite simple graphs on vertex types in universe `u`. -/
theorem oddColoringMadConjecture_iff_forall.{u} :
    OddColoringMadConjecture ↔
      ∀ (ε : ℝ), 0 < ε → ε ≤ 4 / 3 → ∀ (V : Type u) [Fintype V] (G : SimpleGraph V),
        G.maxAverageDegree ≤ 4 - ε → G.oddChromaticNumber ≤ ⌊8 / ε⌋₊ - 1 := by
  refine ⟨fun h ε hε0 hε43 V _ G hmad ↦ h.oddChromaticNumber_le hε0 hε43 hmad, fun h ↦ ?_⟩
  rw [oddColoringMadConjecture_iff]
  intro ε hε0 hε43 n G hmad
  let e : Fin n ≃ ULift.{u} (Fin n) := Equiv.ulift.symm
  let G' : SimpleGraph (ULift.{u} (Fin n)) := G.map e.toEmbedding
  let φ : G ≃g G' := SimpleGraph.Iso.map e G
  rw [φ.oddChromaticNumber_eq]
  exact h ε hε0 hε43 (ULift.{u} (Fin n)) G' (φ.maxAverageDegree_eq ▸ hmad)

/-- At the repaired endpoint `ε = 4 / 3`, $C_5$ satisfies `maxAverageDegree ≤ 4 - 4 / 3` and
attains equality `oddChromaticNumber = ⌊8 / (4 / 3)⌋₊ - 1 = 5`. -/
theorem cycleGraph_five_at_four_thirds :
    (SimpleGraph.cycleGraph 5).maxAverageDegree ≤ 4 - (4 : ℝ) / 3 ∧
      (SimpleGraph.cycleGraph 5).oddChromaticNumber = ⌊(8 : ℝ) / (4 / 3)⌋₊ - 1 := by
  have hn3 : 3 ≤ 5 := by decide
  refine ⟨?_, ?_⟩
  · rw [SimpleGraph.maxAverageDegree_cycleGraph hn3]
    norm_num
  · rw [oddChromaticNumber_cycleGraph_five]
    have h6 : (8 : ℝ) / (4 / 3) = ((6 : ℕ) : ℝ) := by norm_num
    rw [h6, Nat.floor_natCast]

/-- For every `s ≥ 1`, the cycle $C_{3s+1}$ satisfies `maxAverageDegree = 4 - 2` while
`oddChromaticNumber = 4 > ⌊8 / 2⌋₊ - 1 = 3`, refuting the conjectured bound at `ε = 2`. -/
theorem not_oddColoringMadConjecture_extended_to_two (s : ℕ) (hs : 1 ≤ s) :
    (SimpleGraph.cycleGraph (3 * s + 1)).maxAverageDegree = 4 - 2 ∧
      ¬ ((SimpleGraph.cycleGraph (3 * s + 1)).oddChromaticNumber ≤ ⌊(8 : ℝ) / 2⌋₊ - 1) := by
  have hn3 : 3 ≤ 3 * s + 1 := by omega
  have hdvd : ¬ 3 ∣ (3 * s + 1) := by omega
  have hne5 : 3 * s + 1 ≠ 5 := by omega
  refine ⟨?_, ?_⟩
  · rw [SimpleGraph.maxAverageDegree_cycleGraph hn3]
    norm_num
  · rw [oddChromaticNumber_cycleGraph_of_not_dvd_of_ne_five hn3 hdvd hne5]
    have hfl : ⌊(8 : ℝ) / 2⌋₊ = 4 := by
      have h4 : (8 : ℝ) / 2 = ((4 : ℕ) : ℝ) := by norm_num
      rw [h4, Nat.floor_natCast]
    omega

/-- Extending `OddColoringMadConjecture` to `ε ≤ 2` is false. -/
theorem not_oddColoringMadConjecture_for_two :
    ¬ (∀ (ε : ℝ), 0 < ε → ε ≤ 2 → ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      G.maxAverageDegree ≤ 4 - ε → G.oddChromaticNumber ≤ ⌊8 / ε⌋₊ - 1) := by
  intro h
  obtain ⟨hmad, hnot⟩ := not_oddColoringMadConjecture_extended_to_two 1 (le_refl 1)
  exact hnot (h 2 (by norm_num) (by norm_num) (3 * 1 + 1) (SimpleGraph.cycleGraph (3 * 1 + 1))
    hmad.le)

end MainResults

end Papers.arxiv_2201_01455
