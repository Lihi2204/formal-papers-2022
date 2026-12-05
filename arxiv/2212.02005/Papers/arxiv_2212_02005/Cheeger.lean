module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ján Mináč, Lyle Muller, Tung T. Nguyen,
   Nguyễn Duy Tân, "On the Paley graph of a quadratic character", arXiv:2212.02005,
   https://arxiv.org/abs/2212.02005. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Isoperimetry
public import PaperLib.Combinatorics.SpectralGraph.NormalizedCheeger
public import PaperLib.NumberTheory.DirichletCharacter.HalfIntervalSum
public import Papers.arxiv_2212_02005.PaleyGraph

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Tactic.NormNum.LegendreSymbol
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Cheeger Number of Generalized Paley Graphs

Formalization of Section 5 of Ján Mináč, Lyle Muller, Tung T. Nguyen, and Nguyễn Duy Tân,
"On the Paley graph of a quadratic character" (`arXiv:2212.02005v2`,
`paley_graph_v2.tex`, lines 660–797).

## Mathematical scope

1. **Unnormalized Cheeger number (`SimpleGraph.edgeIsoperimetric`)**:
   bridge lemmas connecting `G.toDigraph.outCutArcCount F` with `G.edgeCutCount F`, upper and lower
   bound characterizations of `G.edgeIsoperimetric` in terms of `G.edgeCutCount`, and regularity
   scaling `G.edgeIsoperimetric = r * G.cheegerConstant`.
2. **Half-interval vertex cut of `P_Δ`**:
   exact cut cardinality `|∂F| = 2 * ∑_{1 ≤ a ≤ ⌊D/2⌋, χ_Δ(a) = 1} a` for
   `F = {0, 1, ..., ⌊D/2⌋ - 1} ⊆ ZMod D` (`D = |Δ|`) and the resulting sum upper bound on
   `(paleyGraph Δ hΔ hΔ1).edgeIsoperimetric`.
3. **Analytic `α`-bound (`cheegerAlphaBound`) and comparisons**:
   closed-form evaluation `h(P_Δ) ≤ α` via Berndt's `L(2, χ_Δ)` formula and half-interval coprime
   sums, parity specializations for even and odd `D`, the boundary identity and counterexample
   `α = φ(5) / 4 = 1` (`¬ (α < φ(5) / 4)`) at `Δ = 5`, and the strict inequality `α < φ(D) / 4`
   for every fundamental discriminant `Δ > 5`.
4. **Cycle-graph Cheeger numbers and sharpness**:
   exact Cheeger numbers `4 / n` (even `n ≥ 4`) and `4 / (n - 1)` (odd `n ≥ 3`) for `cycleGraph n`,
   concrete evaluations `h(P_5) = 1`, `h(P_8) = 1 / 2`, `h(P_{12}) = 1 / 3`, and attainment
   `h(P_Δ) = α` whenever `Δ ∈ {5, 8, 12}`.

## Main declarations

- `Papers.arxiv_2212_02005.outCutArcCount_toDigraph_eq_edgeCutCount`,
  `Papers.arxiv_2212_02005.edgeIsoperimetric_le_edgeCutCount_div`,
  `Papers.arxiv_2212_02005.le_edgeIsoperimetric_iff`,
  `Papers.arxiv_2212_02005.edgeIsoperimetric_eq_of_isRegularOfDegree`.
- `Papers.arxiv_2212_02005.halfIntervalVertices`,
  `Papers.arxiv_2212_02005.card_halfIntervalVertices`,
  `Papers.arxiv_2212_02005.edgeCutCount_halfIntervalVertices`,
  `Papers.arxiv_2212_02005.edgeIsoperimetric_paleyGraph_le_sum`.
- `Papers.arxiv_2212_02005.cheegerAlphaBound`,
  `Papers.arxiv_2212_02005.cheegerAlphaBound_def`,
  `Papers.arxiv_2212_02005.two_mul_sum_Icc_half_div_eq_cheegerAlphaBound`,
  `Papers.arxiv_2212_02005.edgeIsoperimetric_paleyGraph_le_alpha`,
  `Papers.arxiv_2212_02005.cheegerAlphaBound_of_even`,
  `Papers.arxiv_2212_02005.cheegerAlphaBound_of_odd`,
  `Papers.arxiv_2212_02005.cheegerAlphaBound_five_eq_totient_div_four`,
  `Papers.arxiv_2212_02005.not_cheegerAlphaBound_lt_totient_div_four_five`,
  `Papers.arxiv_2212_02005.cheegerAlphaBound_le_totient_div_four`,
  `Papers.arxiv_2212_02005.cheegerAlphaBound_lt_totient_div_four`.
- `Papers.arxiv_2212_02005.edgeIsoperimetric_cycleGraph`,
  `Papers.arxiv_2212_02005.edgeIsoperimetric_cycleGraph_even`,
  `Papers.arxiv_2212_02005.edgeIsoperimetric_cycleGraph_odd`,
  `Papers.arxiv_2212_02005.cheegerAlphaBound_five`,
  `Papers.arxiv_2212_02005.cheegerAlphaBound_eight`,
  `Papers.arxiv_2212_02005.cheegerAlphaBound_twelve`,
  `Papers.arxiv_2212_02005.edgeIsoperimetric_paleyGraph_five`,
  `Papers.arxiv_2212_02005.edgeIsoperimetric_paleyGraph_eight`,
  `Papers.arxiv_2212_02005.edgeIsoperimetric_paleyGraph_twelve`,
  `Papers.arxiv_2212_02005.edgeIsoperimetric_paleyGraph_eq_alpha_of_mem_five_eight_twelve`.

## Source correspondence

- `paley_graph_v2.tex` (Section 5, lines 660–797):
  - Unnormalized Cheeger number (lines 664–666): `SimpleGraph.edgeIsoperimetric` (canonical
    carrier from `PaperLib.Combinatorics.Digraph.Isoperimetry`), with bridge lemmas
    `outCutArcCount_toDigraph_eq_edgeCutCount`, `edgeIsoperimetric_le_edgeCutCount_div`,
    `le_edgeIsoperimetric_iff`, `edgeIsoperimetric_eq_of_isRegularOfDegree`.
  - Half-interval vertex cut (lines 675–697): `halfIntervalVertices`,
    `card_halfIntervalVertices`, `edgeCutCount_halfIntervalVertices`,
    `edgeIsoperimetric_paleyGraph_le_sum`.
  - Analytic `α`-bound (lines 704–739): `cheegerAlphaBound`, `cheegerAlphaBound_def`,
    `two_mul_sum_Icc_half_div_eq_cheegerAlphaBound`, `edgeIsoperimetric_paleyGraph_le_alpha`.
  - Parity formulas (lines 741–755): `cheegerAlphaBound_of_even`, `cheegerAlphaBound_of_odd`.
  - Comparison with `φ(D) / 4` (Corollary 5.4, lines 758–790):
    `cheegerAlphaBound_five`, `cheegerAlphaBound_five_eq_totient_div_four`,
    `not_cheegerAlphaBound_lt_totient_div_four_five`,
    `cheegerAlphaBound_le_totient_div_four`, `cheegerAlphaBound_lt_totient_div_four`.
  - Cycle-graph Cheeger number and equality at `Δ ∈ {5, 8, 12}` (lines 795–797):
    `edgeIsoperimetric_cycleGraph`, `edgeIsoperimetric_cycleGraph_even`,
    `edgeIsoperimetric_cycleGraph_odd`, `cheegerAlphaBound_eight`, `cheegerAlphaBound_twelve`,
    `edgeIsoperimetric_paleyGraph_five`, `edgeIsoperimetric_paleyGraph_eight`,
    `edgeIsoperimetric_paleyGraph_twelve`,
    `edgeIsoperimetric_paleyGraph_eq_alpha_of_mem_five_eight_twelve`.
-/

@[expose] public section

namespace Papers.arxiv_2212_02005

open Finset SimpleGraph TauCeti TauCeti.Multiquadratic
open scoped ArithmeticFunction.Moebius BigOperators LSeries.notation

section UnnormalizedCheeger

/-- For any finite simple graph `G`, the directed cut-arc count `G.toDigraph.outCutArcCount F`
coincides with the undirected edge-cut count `G.edgeCutCount F`. -/
theorem outCutArcCount_toDigraph_eq_edgeCutCount {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (F : Finset V) :
    G.toDigraph.outCutArcCount F = G.edgeCutCount F := by
  have hdec : DecidableRel G.toDigraph.Adj := inferInstanceAs (DecidableRel G.Adj)
  rw [G.toDigraph.outCutArcCount_eq_card_filter F, G.edgeCutCount_eq_card_filter F]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rfl

/-- Every admissible subset `F` (`0 < F.card` and `2 * F.card ≤ Fintype.card V`) bounds
`G.edgeIsoperimetric ≤ (G.edgeCutCount F : ℝ) / (F.card : ℝ)`. -/
theorem edgeIsoperimetric_le_edgeCutCount_div {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {F : Finset V} (hF_pos : 0 < F.card)
    (hF_half : 2 * F.card ≤ Fintype.card V) :
    G.edgeIsoperimetric ≤ (G.edgeCutCount F : ℝ) / (F.card : ℝ) := by
  rw [← outCutArcCount_toDigraph_eq_edgeCutCount G F]
  exact G.edgeIsoperimetric_le_div hF_pos hF_half

/-- Lower-bound characterization of `G.edgeIsoperimetric` in terms of `G.edgeCutCount` when
`2 ≤ Fintype.card V`. -/
theorem le_edgeIsoperimetric_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcard : 2 ≤ Fintype.card V) (c : ℝ) :
    c ≤ G.edgeIsoperimetric ↔
      ∀ F : Finset V, 0 < F.card → 2 * F.card ≤ Fintype.card V →
        c ≤ (G.edgeCutCount F : ℝ) / (F.card : ℝ) := by
  constructor
  · intro hc F hF_pos hF_half
    exact hc.trans (edgeIsoperimetric_le_edgeCutCount_div G hF_pos hF_half)
  · intro h
    obtain ⟨A, hA_pos, hA_half, hA_eq⟩ := G.exists_finset_edgeIsoperimetric_eq hcard
    rw [hA_eq, outCutArcCount_toDigraph_eq_edgeCutCount G A]
    exact h A hA_pos hA_half

private lemma edgeIsoperimetric_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V) :
    0 ≤ G.edgeIsoperimetric := by
  rw [G.edgeIsoperimetric_def]
  apply Real.sInf_nonneg
  rintro _ ⟨A, _, _, rfl⟩
  positivity

private lemma edgeIsoperimetric_eq_zero_of_lt_two {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hcard : ¬ 2 ≤ Fintype.card V) : G.edgeIsoperimetric = 0 := by
  rw [G.edgeIsoperimetric_def]
  have hempty :
      {r : ℝ | ∃ A : Finset V, 0 < A.card ∧ 2 * A.card ≤ Fintype.card V ∧
        r = (G.toDigraph.outCutArcCount A : ℝ) / A.card} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨_, _, _, _⟩ ↦ by omega
  rw [hempty, Real.sInf_empty]

/-- For an `r`-regular graph, the unnormalized Cheeger number `G.edgeIsoperimetric` equals `r`
times Fan Chung's normalized Cheeger constant `G.cheegerConstant`. -/
theorem edgeIsoperimetric_eq_of_isRegularOfDegree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r) :
    G.edgeIsoperimetric = (r : ℝ) * G.cheegerConstant := by
  have hvol : ∀ F : Finset V, G.vol F = r * F.card := fun F ↦ by
    rw [G.vol_def]
    calc ∑ u ∈ F, G.degree u = ∑ _u ∈ F, r := Finset.sum_congr rfl fun u _ ↦ hreg.degree_eq u
      _ = r * F.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  rcases eq_or_ne r 0 with rfl | hr0
  · have hcuts_empty : ¬ G.cheegerCuts.Nonempty := by
      rintro ⟨F, hF⟩
      obtain ⟨hv, _⟩ := (G.mem_cheegerCuts_iff F).mp hF
      simp [hvol] at hv
    rw [G.cheegerConstant_def, dite_eq_right hcuts_empty, Nat.cast_zero, zero_mul]
    by_cases hcard : 2 ≤ Fintype.card V
    · apply le_antisymm _ (edgeIsoperimetric_nonneg G)
      obtain ⟨F, hp, hh, _⟩ := G.exists_finset_edgeIsoperimetric_eq hcard
      have hcut0 : G.edgeCutCount F = 0 := by
        have hle := G.edgeCutCount_le_vol F
        rw [hvol] at hle
        omega
      calc G.edgeIsoperimetric
          ≤ (G.edgeCutCount F : ℝ) / (F.card : ℝ) :=
            edgeIsoperimetric_le_edgeCutCount_div G hp hh
        _ = 0 := by simp [hcut0]
    · exact edgeIsoperimetric_eq_zero_of_lt_two G hcard
  · have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr0)
    by_cases hcard : 2 ≤ Fintype.card V
    · have hne_cut : G.cheegerCuts.Nonempty :=
        G.cheegerCuts_nonempty_of_degree_pos hcard fun v ↦ by
          rw [hreg.degree_eq v]; exact Nat.pos_of_ne_zero hr0
      apply le_antisymm
      · obtain ⟨F, hF, hvol_le, heq⟩ := G.exists_edgeExpansion_eq_cheegerConstant hne_cut
        obtain ⟨hv1, _⟩ := (G.mem_cheegerCuts_iff F).mp hF
        rw [hvol] at hv1 hvol_le
        have hF_pos : 0 < F.card := Nat.pos_of_mul_pos_left hv1
        have hF_le_compl : F.card ≤ Fᶜ.card := by
          rw [hvol] at hvol_le
          exact Nat.le_of_mul_le_mul_left hvol_le (Nat.pos_of_ne_zero hr0)
        have hF_half : 2 * F.card ≤ Fintype.card V := by
          have hc := Finset.card_add_card_compl F
          omega
        calc G.edgeIsoperimetric
            ≤ (G.edgeCutCount F : ℝ) / (F.card : ℝ) :=
              edgeIsoperimetric_le_edgeCutCount_div G hF_pos hF_half
          _ = (r : ℝ) * ((G.edgeCutCount F : ℝ) / ((r : ℝ) * (F.card : ℝ))) := by
              field_simp [hr_pos.ne']
          _ = (r : ℝ) * G.edgeExpansion F := by
              rw [G.edgeExpansion_def, hvol F, hvol Fᶜ, Nat.cast_mul, Nat.cast_mul,
                min_eq_left (mul_le_mul_of_nonneg_left (by exact_mod_cast hF_le_compl) hr_pos.le)]
          _ = (r : ℝ) * G.cheegerConstant := by rw [heq]
      · rw [le_edgeIsoperimetric_iff G hcard]
        intro F hF_pos hF_half
        have hFc_pos : 0 < Fᶜ.card := by
          have hc := Finset.card_add_card_compl F; omega
        have hF_le_compl : F.card ≤ Fᶜ.card := by
          have hc := Finset.card_add_card_compl F; omega
        have hF_cut : F ∈ G.cheegerCuts := (G.mem_cheegerCuts_iff F).mpr
          ⟨by rw [hvol]; exact Nat.mul_pos (Nat.pos_of_ne_zero hr0) hF_pos,
           by rw [hvol]; exact Nat.mul_pos (Nat.pos_of_ne_zero hr0) hFc_pos⟩
        have hmin_eq :
            min (G.vol F : ℝ) (G.vol Fᶜ : ℝ) = (r : ℝ) * (F.card : ℝ) := by
          rw [hvol F, hvol Fᶜ, Nat.cast_mul, Nat.cast_mul,
            min_eq_left (mul_le_mul_of_nonneg_left (by exact_mod_cast hF_le_compl) hr_pos.le)]
        calc (r : ℝ) * G.cheegerConstant
            ≤ (r : ℝ) * G.edgeExpansion F :=
              mul_le_mul_of_nonneg_left (G.cheegerConstant_le_edgeExpansion hF_cut) hr_pos.le
          _ = (r : ℝ) * ((G.edgeCutCount F : ℝ) / ((r : ℝ) * (F.card : ℝ))) := by
              rw [G.edgeExpansion_def, hmin_eq]
          _ = (G.edgeCutCount F : ℝ) / (F.card : ℝ) := by
              field_simp [hr_pos.ne']
    · have hne_cut : ¬ G.cheegerCuts.Nonempty := by
        rintro ⟨F, hF⟩
        obtain ⟨hv1, hv2⟩ := (G.mem_cheegerCuts_iff F).mp hF
        rw [hvol] at hv1 hv2
        have h1 : 0 < F.card := Nat.pos_of_mul_pos_left hv1
        have h2 : 0 < Fᶜ.card := Nat.pos_of_mul_pos_left hv2
        have hc := Finset.card_add_card_compl F
        omega
      rw [edgeIsoperimetric_eq_zero_of_lt_two G hcard, G.cheegerConstant_def,
        dite_eq_right hne_cut, mul_zero]

end UnnormalizedCheeger

section HalfIntervalCut

/-- The half-interval vertex subset `{0, 1, ..., ⌊|Δ|/2⌋ - 1} ⊆ ZMod Δ.natAbs`. -/
def halfIntervalVertices (Δ : ℤ) : Finset (ZMod Δ.natAbs) :=
  (Finset.range (Δ.natAbs / 2)).image Nat.cast

/-- Definitional expansion of `halfIntervalVertices`. -/
theorem halfIntervalVertices_def (Δ : ℤ) :
    halfIntervalVertices Δ = (Finset.range (Δ.natAbs / 2)).image Nat.cast := rfl

/-- Cardinality of `halfIntervalVertices Δ` equals `Δ.natAbs / 2`. -/
theorem card_halfIntervalVertices (Δ : ℤ) :
    (halfIntervalVertices Δ).card = Δ.natAbs / 2 := by
  rcases Nat.lt_or_ge Δ.natAbs 2 with hlt | hge
  · have hm0 : Δ.natAbs / 2 = 0 := by omega
    simp [halfIntervalVertices_def, hm0]
  · have hlt_D : Δ.natAbs / 2 < Δ.natAbs := by omega
    rw [halfIntervalVertices_def, Finset.card_image_of_injOn, Finset.card_range]
    intro a ha b hb hab
    rw [Finset.coe_range, Set.mem_Iio] at ha hb
    have hv := congrArg ZMod.val hab
    have : NeZero Δ.natAbs := ⟨by omega⟩
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at hv
    exact hv

private lemma kroneckerSym_natAbs_sub_nat {Δ : ℤ} (hΔ : Δ.IsFundamentalDiscr) (hΔ1 : 1 < Δ)
    {a : ℕ} (ha : a ≤ Δ.natAbs) :
    kroneckerSym Δ ((Δ.natAbs - a : ℕ) : ℤ) = kroneckerSym Δ a := by
  have hD_eq : (Δ.natAbs : ℤ) = Δ := Int.natAbs_of_nonneg (by omega)
  have hcast : ((Δ.natAbs - a : ℕ) : ℤ) = Δ - (a : ℤ) := by omega
  have hmod : (Δ - (a : ℤ)) % Δ = (-(a : ℤ)) % Δ := by
    rw [sub_eq_add_neg, Int.add_emod, Int.emod_self, zero_add, Int.emod_emod]
  rw [hcast, kroneckerSym_mod_right' (hΔ.emod_four_eq_zero_or_one.imp
      (fun h ↦ Int.modEq_zero_iff_dvd.mpr (Int.dvd_of_emod_eq_zero h)) id) hmod,
    neg_eq_neg_one_mul, kroneckerSym_mul_right_of_ne_neg_one (by omega),
    kroneckerSym_neg_one_right, ite_eq_right (not_lt.mpr (by omega : (0 : ℤ) ≤ Δ)), one_mul]

/-- Exact cut cardinality of `halfIntervalVertices Δ` in `paleyGraph Δ hΔ hΔ1`:
`|∂F| = 2 * ∑_{1 ≤ a ≤ ⌊D/2⌋, χ_Δ(a) = 1} a`. -/
theorem edgeCutCount_halfIntervalVertices {Δ : ℤ} (hΔ : Δ.IsFundamentalDiscr) (hΔ1 : 1 < Δ) :
    have : NeZero Δ.natAbs := hΔ.neZero_natAbs
    (paleyGraph Δ hΔ hΔ1).edgeCutCount (halfIntervalVertices Δ) =
      2 * ∑ a ∈ (Finset.Icc 1 (Δ.natAbs / 2)).filter
        (fun a : ℕ ↦ kroneckerSym Δ a = 1), a := by
  intro _
  have h5 : 5 ≤ Δ := five_le_of_isFundamentalDiscr_of_one_lt hΔ hΔ1
  set D := Δ.natAbs
  set m := D / 2
  have hD_eq : (D : ℤ) = Δ := Int.natAbs_of_nonneg (by omega)
  have hD5 : 5 ≤ D := by omega
  have hm_pos : 0 < m := by omega
  have hm_lt : m < D := by omega
  let A : Finset ℕ := (Finset.Icc 1 m).filter (fun a ↦ kroneckerSym Δ a = 1)
  have hA_prop : ∀ a ∈ A, 1 ≤ a ∧ a ≤ m ∧ 2 * a < D ∧ kroneckerSym Δ a = 1 := by
    intro a ha
    rw [Finset.mem_filter, Finset.mem_Icc] at ha
    refine ⟨ha.1.1, ha.1.2, ?_, ha.2⟩
    by_contra hge
    have h2a : 2 * a = D := by omega
    have hadvd : a ∣ D := ⟨2, by omega⟩
    have hgcd : Int.gcd Δ a = a := by
      rw [← hD_eq, Int.gcd_eq_natAbs_gcd_natAbs, Int.natAbs_natCast, Int.natAbs_natCast,
        Nat.gcd_eq_right hadvd]
    have hk0 : kroneckerSym Δ a = 0 := kroneckerSym_eq_zero_iff.mpr (by omega)
    rw [ha.2] at hk0
    exact zero_ne_one hk0.symm
  have hmem_F : ∀ u : ZMod D, u ∈ halfIntervalVertices Δ ↔ u.val < m := by
    intro u
    rw [halfIntervalVertices_def, Finset.mem_image]
    constructor
    · rintro ⟨j, hj, rfl⟩
      rw [Finset.mem_range] at hj
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      exact hj
    · intro hu
      exact ⟨u.val, Finset.mem_range.mpr hu, ZMod.natCast_zmod_val u⟩
  let E : Finset (ZMod D × ZMod D) :=
    Finset.univ.filter fun p ↦
      p.1 ∈ halfIntervalVertices Δ ∧ p.2 ∉ halfIntervalVertices Δ ∧
        (paleyGraph Δ hΔ hΔ1).Adj p.1 p.2
  have hcut_E : (paleyGraph Δ hΔ hΔ1).edgeCutCount (halfIntervalVertices Δ) = E.card :=
    (paleyGraph Δ hΔ hΔ1).edgeCutCount_eq_card_filter (halfIntervalVertices Δ)
  let E_plus : Finset (ZMod D × ZMod D) :=
    E.filter fun p ↦ (p.2 - p.1).val ≤ m
  let E_minus : Finset (ZMod D × ZMod D) :=
    E.filter fun p ↦ m < (p.2 - p.1).val
  have hE_union : E = E_plus ∪ E_minus := by
    ext p
    simp only [E_plus, E_minus, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun hp ↦ (le_or_gt (p.2 - p.1).val m).imp (fun h ↦ ⟨hp, h⟩) (fun h ↦ ⟨hp, h⟩),
      by rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp⟩
  have hE_disj : Disjoint E_plus E_minus := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have h1 := (Finset.mem_filter.mp hp1).2
    have h2 := (Finset.mem_filter.mp hp2).2
    omega
  have hplus_card : E_plus.card = ∑ a ∈ A, a := by
    let phi : (a : A) × Fin a.1 → ZMod D × ZMod D := fun x ↦
      (((m - x.1.1 + x.2.1 : ℕ) : ZMod D), ((m + x.2.1 : ℕ) : ZMod D))
    refine (Finset.card_bij (s := (Finset.univ : Finset ((a : A) × Fin a.1))) (t := E_plus)
      (fun x _ ↦ phi x) (fun x _ ↦ ?_) (fun x _ y _ h ↦ ?_) (fun p hp ↦ ?_)).symm.trans ?_
    · obtain ⟨ha1, ham, _, hka⟩ := hA_prop x.1.1 x.1.2
      have ht := x.2.2
      have h1_lt : m - x.1.1 + x.2.1 < D := by omega
      have h2_lt : m + x.2.1 < D := by omega
      have hdiff : ((m + x.2.1 : ℕ) : ZMod D) - ((m - x.1.1 + x.2.1 : ℕ) : ZMod D) =
          (x.1.1 : ZMod D) := by
        have heq : (m + x.2.1 : ℕ) = (m - x.1.1 + x.2.1 : ℕ) + x.1.1 := by omega
        rw [heq, Nat.cast_add, add_sub_cancel_left]
      rw [Finset.mem_filter, Finset.mem_filter]
      refine ⟨⟨Finset.mem_univ _, ?_, ?_, ?_⟩, ?_⟩
      · rw [hmem_F, ZMod.val_natCast, Nat.mod_eq_of_lt h1_lt]; omega
      · rw [hmem_F, ZMod.val_natCast, Nat.mod_eq_of_lt h2_lt]; omega
      · dsimp only [phi]
        rw [paleyGraph_adj, hdiff, ← Int.cast_natCast, fundamentalDiscriminantChar_intCast, hka]
      · dsimp only [phi]
        rw [hdiff, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
        exact ham
    · obtain ⟨ha1, ham, _, _⟩ := hA_prop x.1.1 x.1.2
      obtain ⟨hb1, hbm, _, _⟩ := hA_prop y.1.1 y.1.2
      have hx2 := x.2.2
      have hy2 := y.2.2
      have h1 := congrArg (ZMod.val ∘ Prod.fst) h
      have h2 := congrArg (ZMod.val ∘ Prod.snd) h
      dsimp only [Function.comp_apply, phi] at h1 h2
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)] at h1
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)] at h2
      have ha_eq : x.1.1 = y.1.1 := by omega
      have ht_eq : x.2.1 = y.2.1 := by omega
      rcases x with ⟨⟨a, ha⟩, ⟨t, ht⟩⟩
      rcases y with ⟨⟨b, hb⟩, ⟨s, hs⟩⟩
      dsimp only at ha_eq ht_eq
      subst ha_eq ht_eq
      rfl
    · obtain ⟨hpE, hle_m⟩ := Finset.mem_filter.mp hp
      obtain ⟨_, hp1, hp2, hadj⟩ := Finset.mem_filter.mp hpE
      rw [hmem_F] at hp1 hp2
      push Not at hp2
      set a := (p.2 - p.1).val
      have hadj' : kroneckerSym Δ a = 1 := by
        rw [paleyGraph_adj, ← ZMod.natCast_zmod_val (p.2 - p.1), ← Int.cast_natCast,
          fundamentalDiscriminantChar_intCast] at hadj
        exact hadj
      have ha_pos : 0 < a := by
        by_contra ha0
        have ha0' : a = 0 := by omega
        rw [ha0', Nat.cast_zero, kroneckerSym_zero_right] at hadj'
        split_ifs at hadj' <;> omega
      have ha_mem : a ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ha_pos, hle_m⟩, hadj'⟩
      have hp2_eq : p.2 = p.1 + (a : ZMod D) := by
        rw [ZMod.natCast_zmod_val]; exact (add_sub_cancel p.1 p.2).symm
      have hp2_val : p.2.val = p.1.val + a := by
        have hlt : p.1.val + a < D := by omega
        rw [hp2_eq, ← ZMod.natCast_zmod_val p.1, ← Nat.cast_add, ZMod.val_natCast,
          Nat.mod_eq_of_lt hlt, ZMod.val_natCast, Nat.mod_eq_of_lt (ZMod.val_lt p.1)]
      let t := p.2.val - m
      have ht_lt : t < a := by omega
      refine ⟨⟨⟨a, ha_mem⟩, ⟨t, ht_lt⟩⟩, Finset.mem_univ _, Prod.ext ?_ ?_⟩
      · dsimp only [phi]
        rw [show m - a + t = p.1.val by omega, ZMod.natCast_zmod_val]
      · dsimp only [phi]
        rw [show m + t = p.2.val by omega, ZMod.natCast_zmod_val]
    · simp only [Finset.card_univ, Fintype.card_sigma, Fintype.card_fin]
      exact Finset.sum_coe_sort A id
  have hminus_card : E_minus.card = ∑ a ∈ A, a := by
    let psi : (a : A) × Fin a.1 → ZMod D × ZMod D := fun x ↦
      ((x.2.1 : ZMod D), ((D + x.2.1 - x.1.1 : ℕ) : ZMod D))
    refine (Finset.card_bij (s := (Finset.univ : Finset ((a : A) × Fin a.1))) (t := E_minus)
      (fun x _ ↦ psi x) (fun x _ ↦ ?_) (fun x _ y _ h ↦ ?_) (fun p hp ↦ ?_)).symm.trans ?_
    · obtain ⟨ha1, ham, h2a, hka⟩ := hA_prop x.1.1 x.1.2
      have ht := x.2.2
      have h1_lt : x.2.1 < D := by omega
      have h2_ge : m ≤ D + x.2.1 - x.1.1 := by omega
      have h2_lt : D + x.2.1 - x.1.1 < D := by omega
      have hdiff : ((D + x.2.1 - x.1.1 : ℕ) : ZMod D) - (x.2.1 : ZMod D) =
          ((D - x.1.1 : ℕ) : ZMod D) := by
        have heq : (D + x.2.1 - x.1.1 : ℕ) = x.2.1 + (D - x.1.1) := by omega
        rw [heq, Nat.cast_add, add_sub_cancel_left]
      rw [Finset.mem_filter, Finset.mem_filter]
      refine ⟨⟨Finset.mem_univ _, ?_, ?_, ?_⟩, ?_⟩
      · rw [hmem_F, ZMod.val_natCast, Nat.mod_eq_of_lt h1_lt]; omega
      · rw [hmem_F, ZMod.val_natCast, Nat.mod_eq_of_lt h2_lt]; omega
      · dsimp only [psi]
        rw [paleyGraph_adj, hdiff, ← Int.cast_natCast, fundamentalDiscriminantChar_intCast,
          kroneckerSym_natAbs_sub_nat hΔ hΔ1 (by omega), hka]
      · dsimp only [psi]
        rw [hdiff, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
        omega
    · obtain ⟨ha1, ham, _, _⟩ := hA_prop x.1.1 x.1.2
      obtain ⟨hb1, hbm, _, _⟩ := hA_prop y.1.1 y.1.2
      have hx2 := x.2.2
      have hy2 := y.2.2
      have h1 := congrArg (ZMod.val ∘ Prod.fst) h
      have h2 := congrArg (ZMod.val ∘ Prod.snd) h
      dsimp only [Function.comp_apply, psi] at h1 h2
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)] at h1
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)] at h2
      have ht_eq : x.2.1 = y.2.1 := h1
      have ha_eq : x.1.1 = y.1.1 := by omega
      rcases x with ⟨⟨a, ha⟩, ⟨t, ht⟩⟩
      rcases y with ⟨⟨b, hb⟩, ⟨s, hs⟩⟩
      dsimp only at ha_eq ht_eq
      subst ha_eq ht_eq
      rfl
    · obtain ⟨hpE, hgt_m⟩ := Finset.mem_filter.mp hp
      obtain ⟨_, hp1, hp2, hadj⟩ := Finset.mem_filter.mp hpE
      rw [hmem_F] at hp1 hp2
      push Not at hp2
      set d := (p.2 - p.1).val
      have hd_lt : d < D := ZMod.val_lt _
      set a := D - d
      have ha1 : 1 ≤ a := by omega
      have ham : a ≤ m := by omega
      have hadj' : kroneckerSym Δ d = 1 := by
        rw [paleyGraph_adj, ← ZMod.natCast_zmod_val (p.2 - p.1), ← Int.cast_natCast,
          fundamentalDiscriminantChar_intCast] at hadj
        exact hadj
      have hka : kroneckerSym Δ a = 1 := by
        rw [← kroneckerSym_natAbs_sub_nat hΔ hΔ1 (by omega : d ≤ D)] at hadj'
        exact hadj'
      have ha_mem : a ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ha1, ham⟩, hka⟩
      have hp2_eq : p.2 = p.1 + (d : ZMod D) := by
        rw [ZMod.natCast_zmod_val]; exact (add_sub_cancel p.1 p.2).symm
      have hp1_lt_a : p.1.val < a := by
        by_contra hge
        have hlt : p.1.val + d - D < m := by omega
        have hcast_eq : p.1 + (d : ZMod D) = ((p.1.val + d - D : ℕ) : ZMod D) := by
          have heq : p.1.val + d = (p.1.val + d - D) + D := by omega
          rw [← ZMod.natCast_zmod_val p.1, ← Nat.cast_add, heq, ZMod.val_natCast,
            Nat.mod_eq_of_lt (ZMod.val_lt p.1), Nat.cast_add, ZMod.natCast_self, add_zero]
        rw [hp2_eq, hcast_eq, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)] at hp2
        omega
      refine ⟨⟨⟨a, ha_mem⟩, ⟨p.1.val, hp1_lt_a⟩⟩, Finset.mem_univ _, Prod.ext ?_ ?_⟩
      · dsimp only [psi]
        exact ZMod.natCast_zmod_val p.1
      · dsimp only [psi]
        have heq : D + p.1.val - a = p.1.val + d := by omega
        rw [heq, Nat.cast_add, ZMod.natCast_zmod_val, ← hp2_eq]
    · simp only [Finset.card_univ, Fintype.card_sigma, Fintype.card_fin]
      exact Finset.sum_coe_sort A id
  rw [hcut_E, hE_union, Finset.card_union_of_disjoint hE_disj, hplus_card, hminus_card, two_mul]

/-- Half-interval sum upper bound on `(paleyGraph Δ hΔ hΔ1).edgeIsoperimetric`:
`h(P_Δ) ≤ (2 / ⌊D/2⌋) * ∑_{1 ≤ a ≤ ⌊D/2⌋, χ_Δ(a) = 1} a`. -/
theorem edgeIsoperimetric_paleyGraph_le_sum {Δ : ℤ} (hΔ : Δ.IsFundamentalDiscr) (hΔ1 : 1 < Δ) :
    have : NeZero Δ.natAbs := hΔ.neZero_natAbs
    (paleyGraph Δ hΔ hΔ1).edgeIsoperimetric ≤
      (2 * (∑ a ∈ (Finset.Icc 1 (Δ.natAbs / 2)).filter
            (fun a : ℕ ↦ kroneckerSym Δ a = 1), a : ℝ)) /
        (Δ.natAbs / 2 : ℕ) := by
  intro _
  have h5 : 5 ≤ Δ := five_le_of_isFundamentalDiscr_of_one_lt hΔ hΔ1
  have hcard : (halfIntervalVertices Δ).card = Δ.natAbs / 2 := card_halfIntervalVertices Δ
  have hpos : 0 < (halfIntervalVertices Δ).card := by rw [hcard]; omega
  have hhalf : 2 * (halfIntervalVertices Δ).card ≤ Fintype.card (ZMod Δ.natAbs) := by
    rw [hcard, ZMod.card]; omega
  calc (paleyGraph Δ hΔ hΔ1).edgeIsoperimetric
      ≤ ((paleyGraph Δ hΔ hΔ1).edgeCutCount (halfIntervalVertices Δ) : ℝ) /
          ((halfIntervalVertices Δ).card : ℝ) :=
        edgeIsoperimetric_le_edgeCutCount_div (paleyGraph Δ hΔ hΔ1) hpos hhalf
    _ = (2 * (∑ a ∈ (Finset.Icc 1 (Δ.natAbs / 2)).filter
          (fun a : ℕ ↦ kroneckerSym Δ a = 1), a : ℝ)) / (Δ.natAbs / 2 : ℕ) := by
        rw [edgeCutCount_halfIntervalVertices hΔ hΔ1, hcard]
        push_cast
        rfl

end HalfIntervalCut

section CheegerAlphaBound

/-- The analytic upper bound `α` on the Cheeger number of `P_Δ` for a positive fundamental
discriminant `Δ > 1`:
`α = (1 / (8 * ⌊D / 2⌋)) * (D * φ(D) - μ(D) * φ(D) - (8D√D / π^2) * (1 - χ_Δ(2) / 4) * L(2, χ_Δ))`,
where `D = Δ.natAbs`. -/
noncomputable def cheegerAlphaBound (Δ : ℤ) (hΔ : Δ.IsFundamentalDiscr) : ℝ :=
  have : NeZero Δ.natAbs := hΔ.neZero_natAbs
  let D : ℝ := Δ.natAbs
  let phi : ℝ := Δ.natAbs.totient
  let mu : ℝ := (μ Δ.natAbs : ℤ)
  let chi2 : ℝ := kroneckerSym Δ 2
  let L2 : ℝ :=
    ((TauCeti.Multiquadratic.fundamentalDiscriminantCharCast ℂ Δ hΔ).LFunction 2).re
  (1 / (8 * ((Δ.natAbs / 2 : ℕ) : ℝ))) *
    (D * phi - mu * phi - (8 * D * Real.sqrt D / Real.pi ^ 2) * (1 - chi2 / 4) * L2)

/-- Definitional expansion of `cheegerAlphaBound`. -/
theorem cheegerAlphaBound_def (Δ : ℤ) (hΔ : Δ.IsFundamentalDiscr) :
    have : NeZero Δ.natAbs := hΔ.neZero_natAbs
    cheegerAlphaBound Δ hΔ =
      (1 / (8 * ((Δ.natAbs / 2 : ℕ) : ℝ))) *
        ((Δ.natAbs : ℝ) * (Δ.natAbs.totient : ℝ) -
          ((μ Δ.natAbs : ℤ) : ℝ) * (Δ.natAbs.totient : ℝ) -
          (8 * (Δ.natAbs : ℝ) * Real.sqrt Δ.natAbs / Real.pi ^ 2) *
            (1 - (kroneckerSym Δ 2 : ℝ) / 4) *
            ((TauCeti.Multiquadratic.fundamentalDiscriminantCharCast ℂ Δ hΔ).LFunction 2).re) :=
  rfl

private lemma kroneckerSym_cases {Δ : ℤ} (hΔ : Δ.IsFundamentalDiscr) (a : ℤ) :
    kroneckerSym Δ a = 0 ∨ kroneckerSym Δ a = 1 ∨ kroneckerSym Δ a = -1 := by
  have : NeZero Δ.natAbs := hΔ.neZero_natAbs
  have h := fundamentalDiscriminantChar_isQuadratic hΔ (a : ZMod Δ.natAbs)
  rw [fundamentalDiscriminantChar_intCast] at h
  exact h

/-- Closed-form evaluation of the half-interval character sum ratio as `cheegerAlphaBound Δ hΔ`. -/
theorem two_mul_sum_Icc_half_div_eq_cheegerAlphaBound {Δ : ℤ} (hΔ : Δ.IsFundamentalDiscr)
    (hΔ1 : 1 < Δ) :
    (2 * (∑ a ∈ (Finset.Icc 1 (Δ.natAbs / 2)).filter
          (fun a : ℕ ↦ kroneckerSym Δ a = 1), a : ℝ)) /
        (Δ.natAbs / 2 : ℕ) =
      cheegerAlphaBound Δ hΔ := by
  have : NeZero Δ.natAbs := hΔ.neZero_natAbs
  have h5 : 5 ≤ Δ := five_le_of_isFundamentalDiscr_of_one_lt hΔ hΔ1
  have hD_eq : (Δ.natAbs : ℤ) = Δ := Int.natAbs_of_nonneg (by omega)
  have hm_ne : ((Δ.natAbs / 2 : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (by omega : Δ.natAbs / 2 ≠ 0)
  have hterm : ∀ a ∈ Finset.Icc 1 (Δ.natAbs / 2),
      2 * (if kroneckerSym Δ a = 1 then (a : ℝ) else 0) =
        (if Nat.Coprime a Δ.natAbs then (a : ℝ) else 0) +
          (kroneckerSym Δ a : ℝ) * (a : ℝ) := by
    intro a _
    by_cases hcop : Nat.Coprime a Δ.natAbs
    · have hne0 : kroneckerSym Δ a ≠ 0 := by
        intro hk0
        have hg := kroneckerSym_eq_zero_iff.mp hk0
        rw [← hD_eq, Int.gcd_eq_natAbs_gcd_natAbs, Int.natAbs_natCast, Int.natAbs_natCast,
          Nat.gcd_comm] at hg
        exact hg hcop
      rcases kroneckerSym_cases hΔ a with h0 | h1 | hm1
      · exact absurd h0 hne0
      · rw [ite_eq_left h1, ite_eq_left hcop, h1]; push_cast; ring
      · rw [ite_eq_right (by rw [hm1]; decide), ite_eq_left hcop, hm1]; push_cast; ring
    · have hk0 : kroneckerSym Δ a = 0 := by
        apply kroneckerSym_eq_zero_iff.mpr
        rw [← hD_eq, Int.gcd_eq_natAbs_gcd_natAbs, Int.natAbs_natCast, Int.natAbs_natCast,
          Nat.gcd_comm]
        exact hcop
      rw [ite_eq_right (by rw [hk0]; decide), ite_eq_right hcop, hk0]; push_cast; ring
  have hsum_split :
      2 * (∑ a ∈ (Finset.Icc 1 (Δ.natAbs / 2)).filter
            (fun a : ℕ ↦ kroneckerSym Δ a = 1), (a : ℝ)) =
        (Nat.halfIntervalCoprimeSum Δ.natAbs : ℝ) +
          ∑ a ∈ Finset.Icc 1 (Δ.natAbs / 2), (kroneckerSym Δ a : ℝ) * (a : ℝ) := by
    have h1 :
        2 * (∑ a ∈ (Finset.Icc 1 (Δ.natAbs / 2)).filter
              (fun a : ℕ ↦ kroneckerSym Δ a = 1), (a : ℝ)) =
          ∑ a ∈ Finset.Icc 1 (Δ.natAbs / 2),
            2 * (if kroneckerSym Δ (a : ℤ) = 1 then (a : ℝ) else 0) := by
      rw [Finset.mul_sum, Finset.sum_filter (p := fun a : ℕ ↦ kroneckerSym Δ (a : ℤ) = 1)]
      exact Finset.sum_congr rfl fun a _ ↦ by split_ifs <;> ring
    have h2 :
        (Nat.halfIntervalCoprimeSum Δ.natAbs : ℝ) =
          ∑ a ∈ Finset.Icc 1 (Δ.natAbs / 2),
            if Nat.Coprime a Δ.natAbs then (a : ℝ) else 0 := by
      rw [Nat.halfIntervalCoprimeSum_def, Nat.cast_sum,
        Finset.sum_filter (p := fun a : ℕ ↦ Nat.Coprime a Δ.natAbs)]
    rw [h1, h2, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a ha ↦ hterm a ha
  have hcop_val :
      (Nat.halfIntervalCoprimeSum Δ.natAbs : ℝ) =
        (1 / 8 : ℝ) *
          ((Δ.natAbs : ℝ) * (Δ.natAbs.totient : ℝ) -
            ((μ Δ.natAbs : ℤ) : ℝ) * (Δ.natAbs.totient : ℝ)) := by
    have h8 := congrArg (Int.cast : ℤ → ℝ)
      (Nat.eight_mul_halfIntervalCoprimeSum_of_isFundamentalDiscr hΔ hΔ1.ne')
    simp only [Int.cast_mul, Int.cast_sub, Int.cast_natCast, Int.cast_ofNat] at h8
    linarith
  have hberndt := DirichletCharacter.sum_Icc_half_kroneckerSym_mul_re hΔ hΔ1
  rw [hsum_split, hcop_val, hberndt, cheegerAlphaBound_def]
  field_simp [hm_ne]
  ring

/-- Analytic `α`-bound on the Cheeger number of `paleyGraph Δ hΔ hΔ1`:
`h(P_Δ) ≤ α`. -/
theorem edgeIsoperimetric_paleyGraph_le_alpha {Δ : ℤ} (hΔ : Δ.IsFundamentalDiscr) (hΔ1 : 1 < Δ) :
    have : NeZero Δ.natAbs := hΔ.neZero_natAbs
    (paleyGraph Δ hΔ hΔ1).edgeIsoperimetric ≤ cheegerAlphaBound Δ hΔ := by
  intro _
  exact (edgeIsoperimetric_paleyGraph_le_sum hΔ hΔ1).trans
    (two_mul_sum_Icc_half_div_eq_cheegerAlphaBound hΔ hΔ1).le

/-- Simplified formula for `cheegerAlphaBound Δ hΔ` when `Δ.natAbs` is even:
`α = φ(D) / 4 - (2 √D / π^2) * (1 - χ_Δ(2) / 4) * L(2, χ_Δ)`. -/
theorem cheegerAlphaBound_of_even {Δ : ℤ} (hΔ : Δ.IsFundamentalDiscr) (hΔ1 : 1 < Δ)
    (heven : Even Δ.natAbs) :
    have : NeZero Δ.natAbs := hΔ.neZero_natAbs
    cheegerAlphaBound Δ hΔ =
      (Δ.natAbs.totient : ℝ) / 4 -
        (2 * Real.sqrt Δ.natAbs / Real.pi ^ 2) * (1 - (kroneckerSym Δ 2 : ℝ) / 4) *
          ((TauCeti.Multiquadratic.fundamentalDiscriminantCharCast ℂ Δ hΔ).LFunction 2).re := by
  intro _
  have h5 : 5 ≤ Δ := five_le_of_isFundamentalDiscr_of_one_lt hΔ hΔ1
  have hD_eq : (Δ.natAbs : ℤ) = Δ := Int.natAbs_of_nonneg (by omega)
  have h4 : 4 ∣ Δ.natAbs := by
    rcases Int.isFundamentalDiscr_iff_squarefree.mp hΔ with ⟨hmod, _⟩ | ⟨h4, _, _⟩
    · obtain ⟨k, hk⟩ := heven; omega
    · exact Int.natAbs_dvd_natAbs.mpr (Int.dvd_of_emod_eq_zero h4)
  have hnsq : ¬ Squarefree Δ.natAbs := fun hsq ↦
    (by decide : ¬ IsUnit (2 : ℕ)) (hsq 2 (dvd_trans (by decide : 2 * 2 ∣ 4) h4))
  have hμ0 : (μ Δ.natAbs : ℤ) = 0 := by
    exact_mod_cast ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq
  have hm_eq : ((Δ.natAbs / 2 : ℕ) : ℝ) = (Δ.natAbs : ℝ) / 2 := by
    obtain ⟨k, hk⟩ := heven
    rw [hk, show (k + k) / 2 = k by omega]
    push_cast
    ring
  have hD_ne : (Δ.natAbs : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [cheegerAlphaBound_def, hm_eq, hμ0]
  push_cast
  field_simp [hD_ne]
  ring

/-- Simplified formula for `cheegerAlphaBound Δ hΔ` when `Δ.natAbs` is odd:
`α = φ(D) / 4 - (1 / (4 (D - 1))) ((8 D √D / π^2) (1 - χ_Δ(2) / 4) L(2, χ_Δ) - (1 - μ(D)) φ(D))`.
-/
theorem cheegerAlphaBound_of_odd {Δ : ℤ} (hΔ : Δ.IsFundamentalDiscr) (hΔ1 : 1 < Δ)
    (hodd : Odd Δ.natAbs) :
    have : NeZero Δ.natAbs := hΔ.neZero_natAbs
    cheegerAlphaBound Δ hΔ =
      (Δ.natAbs.totient : ℝ) / 4 -
        (1 / (4 * ((Δ.natAbs : ℝ) - 1))) *
          ((8 * (Δ.natAbs : ℝ) * Real.sqrt Δ.natAbs / Real.pi ^ 2) *
              (1 - (kroneckerSym Δ 2 : ℝ) / 4) *
              ((TauCeti.Multiquadratic.fundamentalDiscriminantCharCast ℂ Δ hΔ).LFunction 2).re -
            (1 - ((μ Δ.natAbs : ℤ) : ℝ)) * (Δ.natAbs.totient : ℝ)) := by
  intro _
  have h5 : 5 ≤ Δ := five_le_of_isFundamentalDiscr_of_one_lt hΔ hΔ1
  have hm_eq : ((Δ.natAbs / 2 : ℕ) : ℝ) = ((Δ.natAbs : ℝ) - 1) / 2 := by
    obtain ⟨k, hk⟩ := hodd
    rw [hk, show (2 * k + 1) / 2 = k by omega]
    push_cast
    ring
  have hD1_ne : (Δ.natAbs : ℝ) - 1 ≠ 0 := by
    have : (5 : ℝ) ≤ (Δ.natAbs : ℝ) := by exact_mod_cast (by omega : 5 ≤ Δ.natAbs)
    linarith
  rw [cheegerAlphaBound_def, hm_eq]
  field_simp [hD1_ne]
  ring

private lemma sum_Icc_succ_filter (m : ℕ) (p : ℕ → Prop) [DecidablePred p] :
    ∑ a ∈ (Finset.Icc 1 (m + 1)).filter p, a =
      (∑ a ∈ (Finset.Icc 1 m).filter p, a) + if p (m + 1) then m + 1 else 0 := by
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_Icc_succ_top (Nat.le_add_left 1 m)]

/-- Concrete evaluation at `Δ = 5`: `cheegerAlphaBound 5 h5 = 1`. -/
theorem cheegerAlphaBound_five (h5 : Int.IsFundamentalDiscr 5) :
    cheegerAlphaBound 5 h5 = 1 := by
  rw [← two_mul_sum_Icc_half_div_eq_cheegerAlphaBound h5 (by norm_num)]
  have hsum :
      ∑ a ∈ (Finset.Icc 1 ((5 : ℤ).natAbs / 2)).filter
        (fun a : ℕ ↦ kroneckerSym 5 a = 1), a = 1 := by
    have hval : ∀ a : ℕ, kroneckerSym 5 a = jacobiSym a 5 := fun a ↦ by
      rw [kroneckerSym_eq_jacobiSym_natAbs (by decide)]; rfl
    simp only [show (5 : ℤ).natAbs / 2 = 2 by decide, sum_Icc_succ_filter,
      Finset.Icc_self, Finset.filter_singleton, hval]
    norm_num
  have hsumR :
      (∑ a ∈ (Finset.Icc 1 ((5 : ℤ).natAbs / 2)).filter
        (fun a : ℕ ↦ kroneckerSym 5 a = 1), (a : ℝ)) = 1 := by
    rw [← Nat.cast_sum, hsum]; norm_cast
  rw [hsumR, show (5 : ℤ).natAbs / 2 = 2 by decide]; norm_num

/-- Concrete evaluation at `Δ = 8`: `cheegerAlphaBound 8 h8 = 1 / 2`. -/
theorem cheegerAlphaBound_eight (h8 : Int.IsFundamentalDiscr 8) :
    cheegerAlphaBound 8 h8 = 1 / 2 := by
  rw [← two_mul_sum_Icc_half_div_eq_cheegerAlphaBound h8 (by norm_num)]
  have hsum :
      ∑ a ∈ (Finset.Icc 1 ((8 : ℤ).natAbs / 2)).filter
        (fun a : ℕ ↦ kroneckerSym 8 a = 1), a = 1 := by
    have hk1 : kroneckerSym 8 (1 : ℕ) = 1 := kroneckerSym_one_right 8
    have hk2 : kroneckerSym 8 (2 : ℕ) = 0 := by rw [Nat.cast_ofNat, kroneckerSym_two_right]; decide
    have hk3 : kroneckerSym 8 (3 : ℕ) = -1 := by
      rw [kroneckerSym_eq_jacobiSym _ (by decide)]; norm_num
    have hk4 : kroneckerSym 8 (4 : ℕ) = 0 := by rw [kroneckerSym_eq_zero_iff]; decide
    simp only [show (8 : ℤ).natAbs / 2 = 4 by decide, sum_Icc_succ_filter,
      Finset.Icc_self, Finset.filter_singleton, hk1, hk2, hk3, hk4]
    norm_num
  have hsumR :
      (∑ a ∈ (Finset.Icc 1 ((8 : ℤ).natAbs / 2)).filter
        (fun a : ℕ ↦ kroneckerSym 8 a = 1), (a : ℝ)) = 1 := by
    rw [← Nat.cast_sum, hsum]; norm_cast
  rw [hsumR, show (8 : ℤ).natAbs / 2 = 4 by decide]; norm_num

/-- Concrete evaluation at `Δ = 12`: `cheegerAlphaBound 12 h12 = 1 / 3`. -/
theorem cheegerAlphaBound_twelve (h12 : Int.IsFundamentalDiscr 12) :
    cheegerAlphaBound 12 h12 = 1 / 3 := by
  rw [← two_mul_sum_Icc_half_div_eq_cheegerAlphaBound h12 (by norm_num)]
  have hsum :
      ∑ a ∈ (Finset.Icc 1 ((12 : ℤ).natAbs / 2)).filter
        (fun a : ℕ ↦ kroneckerSym 12 a = 1), a = 1 := by
    have hval : ∀ a : ℕ, kroneckerSym 12 a = if Even a then 0 else jacobiSym 12 a := fun a ↦ by
      by_cases hev : Even a
      · rw [ite_eq_left hev, kroneckerSym_eq_zero_iff]
        obtain ⟨k, rfl⟩ := hev
        intro hg
        have h2 : 2 ∣ Int.gcd 12 ((k + k : ℕ) : ℤ) :=
          Int.dvd_gcd (by decide) ⟨k, by push_cast; ring⟩
        rw [hg] at h2
        exact absurd h2 (by decide)
      · rw [ite_eq_right hev, kroneckerSym_eq_jacobiSym 12 (Nat.not_even_iff_odd.mp hev)]
    simp only [show (12 : ℤ).natAbs / 2 = 6 by decide, sum_Icc_succ_filter,
      Finset.Icc_self, Finset.filter_singleton, hval]
    norm_num
    decide
  have hsumR :
      (∑ a ∈ (Finset.Icc 1 ((12 : ℤ).natAbs / 2)).filter
        (fun a : ℕ ↦ kroneckerSym 12 a = 1), (a : ℝ)) = 1 := by
    rw [← Nat.cast_sum, hsum]; norm_cast
  rw [hsumR, show (12 : ℤ).natAbs / 2 = 6 by decide]; norm_num

private lemma LFunction_two_re_hasSum {Δ : ℤ} [NeZero Δ.natAbs] (hΔ : Δ.IsFundamentalDiscr) :
    HasSum (fun n : ℕ ↦ if n = 0 then (0 : ℝ) else (kroneckerSym Δ n : ℝ) / (n : ℝ) ^ 2)
      (((TauCeti.Multiquadratic.fundamentalDiscriminantCharCast ℂ Δ hΔ).LFunction 2).re) := by
  let χ := TauCeti.Multiquadratic.fundamentalDiscriminantCharCast ℂ Δ hΔ
  have hhas :=
    (DirichletCharacter.LSeriesSummable_of_one_lt_re χ (s := 2) (by norm_num)).LSeriesHasSum
  rw [← DirichletCharacter.LFunction_two_eq_LSeries hΔ] at hhas
  have hre := Complex.hasSum_re hhas
  refine hre.congr_fun fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · dsimp only [χ]
    rw [LSeries.term_of_ne_zero hn, ite_eq_right hn,
      show ((n : ℕ) : ZMod Δ.natAbs) = ((n : ℤ) : ZMod Δ.natAbs) by simp,
      fundamentalDiscriminantCharCast_intCast, Complex.cpow_ofNat]
    have hcast :
        ((kroneckerSym Δ n : ℂ) / (n : ℂ) ^ 2) =
          (((kroneckerSym Δ n : ℝ) / (n : ℝ) ^ 2 : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcast, Complex.ofReal_re]

private lemma five_div_six_lt_LFunction_two_re {Δ : ℤ} [NeZero Δ.natAbs]
    (hΔ : Δ.IsFundamentalDiscr) (hk2 : kroneckerSym Δ 2 = 1) :
    (5 / 6 : ℝ) <
      ((TauCeti.Multiquadratic.fundamentalDiscriminantCharCast ℂ Δ hΔ).LFunction 2).re := by
  let g : ℕ → ℝ := fun n ↦
    if n = 0 then 0 else if n = 1 then 1 else if n = 2 then 1 / 4 else -((1 : ℝ) / (n : ℝ) ^ 2)
  have htail :
      HasSum (fun k : ℕ ↦ (1 : ℝ) / ((k + 3 : ℕ) : ℝ) ^ 2) (Real.pi ^ 2 / 6 - 5 / 4) := by
    have h := (hasSum_nat_add_iff' 3).mpr hasSum_zeta_two
    have hsum3 : ∑ i ∈ Finset.range 3, (1 : ℝ) / (i : ℝ) ^ 2 = 5 / 4 := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]; norm_num
    rwa [hsum3] at h
  have hg_shift : HasSum (fun k : ℕ ↦ g (k + 3)) (-(Real.pi ^ 2 / 6 - 5 / 4)) :=
    htail.neg.congr_fun fun k ↦ by simp [g]
  have hg_has : HasSum g (5 / 2 - Real.pi ^ 2 / 6) := by
    have hback :=
      (hasSum_nat_add_iff' (G := ℝ) (f := g) (g := 5 / 2 - Real.pi ^ 2 / 6) 3).mp (by
        convert hg_shift using 1
        have hsum3 : ∑ i ∈ Finset.range 3, g i = 5 / 4 := by
          rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
          simp [g]; norm_num
        rw [hsum3]; ring)
    exact hback
  have hle : 5 / 2 - Real.pi ^ 2 / 6 ≤
      ((TauCeti.Multiquadratic.fundamentalDiscriminantCharCast ℂ Δ hΔ).LFunction 2).re := by
    refine hasSum_le (fun n ↦ ?_) hg_has (LFunction_two_re_hasSum hΔ)
    rcases n with _ | _ | _ | n
    · simp [g]
    · simp [g, kroneckerSym_one_right]
    · simp [g, hk2]; norm_num
    · simp only [g, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.reduceEqDiff]
      have hge : (-1 : ℝ) ≤ (kroneckerSym Δ ((n + 3 : ℕ) : ℤ) : ℝ) := by
        rcases kroneckerSym_cases hΔ ((n + 3 : ℕ) : ℤ) with h | h | h <;> rw [h] <;> norm_num
      have hden : (0 : ℝ) < ((n + 3 : ℕ) : ℝ) ^ 2 := by positivity
      rw [show -(1 / (((n + 3 : ℕ) : ℝ) ^ 2)) = (-1) / (((n + 3 : ℕ) : ℝ) ^ 2) by ring]
      exact div_le_div_of_nonneg_right hge hden.le
  have hpi : Real.pi ^ 2 < 10 := by
    have := Real.pi_pos; have := Real.pi_lt_d2; nlinarith
  linarith

private lemma one_div_three_lt_LFunction_two_re {Δ : ℤ} [NeZero Δ.natAbs]
    (hΔ : Δ.IsFundamentalDiscr) :
    (1 / 3 : ℝ) <
      ((TauCeti.Multiquadratic.fundamentalDiscriminantCharCast ℂ Δ hΔ).LFunction 2).re := by
  let g : ℕ → ℝ := fun n ↦
    if n = 0 then 0 else if n = 1 then 1 else -((1 : ℝ) / (n : ℝ) ^ 2)
  have htail :
      HasSum (fun k : ℕ ↦ (1 : ℝ) / ((k + 2 : ℕ) : ℝ) ^ 2) (Real.pi ^ 2 / 6 - 1) := by
    have h := (hasSum_nat_add_iff' 2).mpr hasSum_zeta_two
    have hsum2 : ∑ i ∈ Finset.range 2, (1 : ℝ) / (i : ℝ) ^ 2 = 1 := by
      rw [Finset.sum_range_succ, Finset.sum_range_one]; norm_num
    rwa [hsum2] at h
  have hg_shift : HasSum (fun k : ℕ ↦ g (k + 2)) (-(Real.pi ^ 2 / 6 - 1)) :=
    htail.neg.congr_fun fun k ↦ by simp [g]
  have hg_has : HasSum g (2 - Real.pi ^ 2 / 6) := by
    have hback :=
      (hasSum_nat_add_iff' (G := ℝ) (f := g) (g := 2 - Real.pi ^ 2 / 6) 2).mp (by
        convert hg_shift using 1
        have hsum2 : ∑ i ∈ Finset.range 2, g i = 1 := by
          rw [Finset.sum_range_succ, Finset.sum_range_one]; simp [g]
        rw [hsum2]; ring)
    exact hback
  have hle : 2 - Real.pi ^ 2 / 6 ≤
      ((TauCeti.Multiquadratic.fundamentalDiscriminantCharCast ℂ Δ hΔ).LFunction 2).re := by
    refine hasSum_le (fun n ↦ ?_) hg_has (LFunction_two_re_hasSum hΔ)
    rcases n with _ | _ | n
    · simp [g]
    · simp [g, kroneckerSym_one_right]
    · simp only [g, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.reduceEqDiff]
      have hge : (-1 : ℝ) ≤ (kroneckerSym Δ ((n + 2 : ℕ) : ℤ) : ℝ) := by
        rcases kroneckerSym_cases hΔ ((n + 2 : ℕ) : ℤ) with h | h | h <;> rw [h] <;> norm_num
      have hden : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) ^ 2 := by positivity
      rw [show -(1 / (((n + 2 : ℕ) : ℝ) ^ 2)) = (-1) / (((n + 2 : ℕ) : ℝ) ^ 2) by ring]
      exact div_le_div_of_nonneg_right hge hden.le
  have hpi : Real.pi ^ 2 < 10 := by
    have := Real.pi_pos; have := Real.pi_lt_d2; nlinarith
  linarith

private lemma not_isFundamentalDiscr_nine : ¬ Int.IsFundamentalDiscr 9 := fun h ↦
  absurd ((Int.isFundamentalDiscr_iff_squarefree.mp h).resolve_right (by norm_num)).2
    fun hsq ↦ (by norm_num [Int.isUnit_iff] : ¬ IsUnit (3 : ℤ)) (hsq 3 (by norm_num))

private lemma not_isFundamentalDiscr_twentyFive : ¬ Int.IsFundamentalDiscr 25 := fun h ↦
  absurd ((Int.isFundamentalDiscr_iff_squarefree.mp h).resolve_right (by norm_num)).2
    fun hsq ↦ (by norm_num [Int.isUnit_iff] : ¬ IsUnit (5 : ℤ)) (hsq 5 (by norm_num))

/-- Strict upper bound `cheegerAlphaBound Δ hΔ < φ(|Δ|) / 4` for every fundamental discriminant
`Δ > 5` (sharp at `Δ = 5`, where `cheegerAlphaBound 5 h5 = φ(5) / 4 = 1`). -/
theorem cheegerAlphaBound_lt_totient_div_four {Δ : ℤ} (hΔ : Δ.IsFundamentalDiscr) (hΔ5 : 5 < Δ) :
    cheegerAlphaBound Δ hΔ < (Δ.natAbs.totient : ℝ) / 4 := by
  have : NeZero Δ.natAbs := hΔ.neZero_natAbs
  have hΔ1 : 1 < Δ := by omega
  have hD_eq : (Δ.natAbs : ℤ) = Δ := Int.natAbs_of_nonneg (by omega)
  have hD_pos : (0 : ℝ) < (Δ.natAbs : ℝ) := Nat.cast_pos.mpr (by omega)
  rcases Nat.even_or_odd Δ.natAbs with heven | hodd
  · rw [cheegerAlphaBound_of_even hΔ hΔ1 heven]
    have hL := DirichletCharacter.LFunction_two_re_pos hΔ
    have hchi2 : (kroneckerSym Δ 2 : ℝ) ≤ 1 := by
      rcases kroneckerSym_cases hΔ 2 with h | h | h <;> rw [h] <;> norm_num
    have hterm :
        0 < (2 * Real.sqrt Δ.natAbs / Real.pi ^ 2) * (1 - (kroneckerSym Δ 2 : ℝ) / 4) *
          ((TauCeti.Multiquadratic.fundamentalDiscriminantCharCast ℂ Δ hΔ).LFunction 2).re := by
      have h1 : 0 < 2 * Real.sqrt Δ.natAbs / Real.pi ^ 2 := by positivity
      have h2 : 0 < 1 - (kroneckerSym Δ 2 : ℝ) / 4 := by linarith
      exact mul_pos (mul_pos h1 h2) hL
    linarith
  · have hodd_mod : Δ.natAbs % 2 = 1 := Nat.odd_iff.mp hodd
    have hmod_D : Δ.natAbs % 4 = 1 := by
      have := hΔ.emod_four_eq_zero_or_one; omega
    have hmu_phi : (1 - ((μ Δ.natAbs : ℤ) : ℝ)) * (Δ.natAbs.totient : ℝ) ≤ 2 * (Δ.natAbs : ℝ) := by
      have hmu_ge : (-1 : ℝ) ≤ ((μ Δ.natAbs : ℤ) : ℝ) := by
        have habs : |(μ Δ.natAbs : ℤ)| ≤ 1 := ArithmeticFunction.abs_moebius_le_one
        exact_mod_cast (abs_le.mp habs).1
      have hphi_le : (Δ.natAbs.totient : ℝ) ≤ (Δ.natAbs : ℝ) :=
        Nat.cast_le.mpr (Nat.totient_le Δ.natAbs)
      have hphi_nn : (0 : ℝ) ≤ (Δ.natAbs.totient : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hpi : Real.pi ^ 2 < 10 := by
      have := Real.pi_pos; have := Real.pi_lt_d2; nlinarith
    have hpi_pos : (0 : ℝ) < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
    have hne0 : kroneckerSym Δ 2 ≠ 0 := by
      intro hk0
      have hg := kroneckerSym_eq_zero_iff.mp hk0
      rw [← hD_eq, Int.gcd_eq_natAbs_gcd_natAbs, Int.natAbs_natCast] at hg
      change Nat.gcd Δ.natAbs 2 ≠ 1 at hg
      rw [Nat.gcd_comm, Nat.coprime_two_left.mpr hodd] at hg
      exact hg rfl
    rcases kroneckerSym_cases hΔ 2 with h0 | hk2 | hk2
    · exact absurd h0 hne0
    · have hD17 : 17 ≤ Δ.natAbs := by
        by_contra hlt
        interval_cases hD : Δ.natAbs
        all_goals try omega
        · have hΔ9 : Δ = 9 := by omega
          subst hΔ9; exact not_isFundamentalDiscr_nine hΔ
        · have hΔ13 : Δ = 13 := by omega
          subst hΔ13; rw [kroneckerSym_two_right] at hk2; norm_num at hk2
      have hsqrt4 : (4 : ℝ) < Real.sqrt Δ.natAbs := by
        rw [show (4 : ℝ) = Real.sqrt 16 by
          rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_lt_sqrt (by norm_num) (by exact_mod_cast (by omega : 16 < Δ.natAbs))
      have hL := five_div_six_lt_LFunction_two_re hΔ hk2
      have hbig :
          2 * (Δ.natAbs : ℝ) <
            (8 * (Δ.natAbs : ℝ) * Real.sqrt Δ.natAbs / Real.pi ^ 2) *
              (1 - (kroneckerSym Δ 2 : ℝ) / 4) *
              ((TauCeti.Multiquadratic.fundamentalDiscriminantCharCast ℂ Δ hΔ).LFunction 2).re := by
        rw [hk2, Int.cast_one]
        have h1 : 8 * (Δ.natAbs : ℝ) * 4 / 10 <
            8 * (Δ.natAbs : ℝ) * Real.sqrt Δ.natAbs / Real.pi ^ 2 := by
          rw [div_lt_div_iff₀ (by norm_num) hpi_pos]; nlinarith
        nlinarith
      rw [cheegerAlphaBound_of_odd hΔ hΔ1 hodd]
      have hden : 0 < 4 * ((Δ.natAbs : ℝ) - 1) := by
        have : (5 : ℝ) ≤ (Δ.natAbs : ℝ) := by exact_mod_cast (by omega : 5 ≤ Δ.natAbs)
        linarith
      have hpos_diff :
          0 < (1 / (4 * ((Δ.natAbs : ℝ) - 1))) *
            ((8 * (Δ.natAbs : ℝ) * Real.sqrt Δ.natAbs / Real.pi ^ 2) *
                (1 - (kroneckerSym Δ 2 : ℝ) / 4) *
                ((TauCeti.Multiquadratic.fundamentalDiscriminantCharCast ℂ Δ hΔ).LFunction 2).re -
              (1 - ((μ Δ.natAbs : ℤ) : ℝ)) * (Δ.natAbs.totient : ℝ)) :=
        mul_pos (one_div_pos.mpr hden) (by linarith)
      linarith
    · by_cases hD37 : 37 ≤ Δ.natAbs
      · have hsqrt6 : (6 : ℝ) < Real.sqrt Δ.natAbs := by
          rw [show (6 : ℝ) = Real.sqrt 36 by
            rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
          exact Real.sqrt_lt_sqrt (by norm_num) (by exact_mod_cast (by omega : 36 < Δ.natAbs))
        have hL := one_div_three_lt_LFunction_two_re hΔ
        have hbig :
            2 * (Δ.natAbs : ℝ) <
              (8 * (Δ.natAbs : ℝ) * Real.sqrt Δ.natAbs / Real.pi ^ 2) *
                (1 - (kroneckerSym Δ 2 : ℝ) / 4) *
                ((TauCeti.Multiquadratic.fundamentalDiscriminantCharCast ℂ Δ hΔ).LFunction 2).re :=
          by
          rw [hk2, Int.cast_neg, Int.cast_one]
          have h1 : 8 * (Δ.natAbs : ℝ) * 6 / 10 <
              8 * (Δ.natAbs : ℝ) * Real.sqrt Δ.natAbs / Real.pi ^ 2 := by
            rw [div_lt_div_iff₀ (by norm_num) hpi_pos]; nlinarith
          nlinarith
        rw [cheegerAlphaBound_of_odd hΔ hΔ1 hodd]
        have hden : 0 < 4 * ((Δ.natAbs : ℝ) - 1) := by
          have : (5 : ℝ) ≤ (Δ.natAbs : ℝ) := by exact_mod_cast (by omega : 5 ≤ Δ.natAbs)
          linarith
        have hpos_diff :
            0 < (1 / (4 * ((Δ.natAbs : ℝ) - 1))) *
              ((8 * (Δ.natAbs : ℝ) * Real.sqrt Δ.natAbs / Real.pi ^ 2) *
                  (1 - (kroneckerSym Δ 2 : ℝ) / 4) *
                  ((TauCeti.Multiquadratic.fundamentalDiscriminantCharCast ℂ Δ hΔ).LFunction 2).re -
                (1 - ((μ Δ.natAbs : ℤ) : ℝ)) * (Δ.natAbs.totient : ℝ)) :=
          mul_pos (one_div_pos.mpr hden) (by linarith)
        linarith
      · rw [← two_mul_sum_Icc_half_div_eq_cheegerAlphaBound hΔ hΔ1]
        interval_cases hD : Δ.natAbs
        all_goals try omega
        · have hΔ9 : Δ = 9 := by omega
          subst hΔ9; exact False.elim (not_isFundamentalDiscr_nine hΔ)
        · have hΔ13 : Δ = 13 := by omega
          subst hΔ13
          have hsum :
              ∑ a ∈ (Finset.Icc 1 (13 / 2)).filter
                (fun a : ℕ ↦ kroneckerSym 13 a = 1), a = 8 := by
            have hval : ∀ a : ℕ, kroneckerSym 13 a = jacobiSym a 13 := fun a ↦ by
              rw [kroneckerSym_eq_jacobiSym_natAbs (by decide)]; rfl
            simp only [show 13 / 2 = 6 by decide, sum_Icc_succ_filter,
              Finset.Icc_self, Finset.filter_singleton, hval]
            norm_num
          have hsumR :
              (∑ a ∈ (Finset.Icc 1 (13 / 2)).filter
                (fun a : ℕ ↦ kroneckerSym 13 a = 1), (a : ℝ)) = 8 := by
            rw [← Nat.cast_sum, hsum]; norm_cast
          rw [hsumR, show 13 / 2 = 6 by decide,
            show Nat.totient 13 = 12 by decide]; norm_num
        · have hΔ17 : Δ = 17 := by omega
          subst hΔ17; rw [kroneckerSym_two_right] at hk2; norm_num at hk2
        · have hΔ21 : Δ = 21 := by omega
          subst hΔ21
          have hsum :
              ∑ a ∈ (Finset.Icc 1 (21 / 2)).filter
                (fun a : ℕ ↦ kroneckerSym 21 a = 1), a = 10 := by
            have hval : ∀ a : ℕ, kroneckerSym 21 a = jacobiSym a 21 := fun a ↦ by
              rw [kroneckerSym_eq_jacobiSym_natAbs (by decide)]; rfl
            simp only [show 21 / 2 = 10 by decide, sum_Icc_succ_filter,
              Finset.Icc_self, Finset.filter_singleton, hval]
            norm_num
          have hsumR :
              (∑ a ∈ (Finset.Icc 1 (21 / 2)).filter
                (fun a : ℕ ↦ kroneckerSym 21 a = 1), (a : ℝ)) = 10 := by
            rw [← Nat.cast_sum, hsum]; norm_cast
          rw [hsumR, show 21 / 2 = 10 by decide,
            show Nat.totient 21 = 12 by decide]; norm_num
        · have hΔ25 : Δ = 25 := by omega
          subst hΔ25; exact False.elim (not_isFundamentalDiscr_twentyFive hΔ)
        · have hΔ29 : Δ = 29 := by omega
          subst hΔ29
          have hsum :
              ∑ a ∈ (Finset.Icc 1 (29 / 2)).filter
                (fun a : ℕ ↦ kroneckerSym 29 a = 1), a = 45 := by
            have hval : ∀ a : ℕ, kroneckerSym 29 a = jacobiSym a 29 := fun a ↦ by
              rw [kroneckerSym_eq_jacobiSym_natAbs (by decide)]; rfl
            simp only [show 29 / 2 = 14 by decide, sum_Icc_succ_filter,
              Finset.Icc_self, Finset.filter_singleton, hval]
            norm_num
          have hsumR :
              (∑ a ∈ (Finset.Icc 1 (29 / 2)).filter
                (fun a : ℕ ↦ kroneckerSym 29 a = 1), (a : ℝ)) = 45 := by
            rw [← Nat.cast_sum, hsum]; norm_cast
          rw [hsumR, show 29 / 2 = 14 by decide,
            show Nat.totient 29 = 28 by decide]; norm_num
        · have hΔ33 : Δ = 33 := by omega
          subst hΔ33; rw [kroneckerSym_two_right] at hk2; norm_num at hk2

/-- Equality at the boundary discriminant `Δ = 5`: `cheegerAlphaBound 5 h5 = φ(5) / 4`. -/
theorem cheegerAlphaBound_five_eq_totient_div_four (h5 : Int.IsFundamentalDiscr 5) :
    cheegerAlphaBound 5 h5 = ((5 : ℤ).natAbs.totient : ℝ) / 4 := by
  rw [cheegerAlphaBound_five h5, show (5 : ℤ).natAbs.totient = 4 by decide]
  norm_num

/-- Counterexample at `Δ = 5` showing that the strict inequality
`cheegerAlphaBound Δ hΔ < φ(|Δ|) / 4` fails for `Δ = 5`. -/
theorem not_cheegerAlphaBound_lt_totient_div_four_five (h5 : Int.IsFundamentalDiscr 5) :
    ¬ (cheegerAlphaBound 5 h5 < ((5 : ℤ).natAbs.totient : ℝ) / 4) := by
  rw [cheegerAlphaBound_five_eq_totient_div_four h5]
  exact lt_irrefl _

/-- Non-strict upper bound `cheegerAlphaBound Δ hΔ ≤ φ(|Δ|) / 4` valid for all fundamental
discriminants `Δ > 1`, including `Δ = 5`. -/
theorem cheegerAlphaBound_le_totient_div_four {Δ : ℤ} (hΔ : Δ.IsFundamentalDiscr) (hΔ1 : 1 < Δ) :
    cheegerAlphaBound Δ hΔ ≤ (Δ.natAbs.totient : ℝ) / 4 := by
  have h5 : 5 ≤ Δ := five_le_of_isFundamentalDiscr_of_one_lt hΔ hΔ1
  rcases eq_or_lt_of_le h5 with rfl | hgt5
  · exact (cheegerAlphaBound_five_eq_totient_div_four hΔ).le
  · exact (cheegerAlphaBound_lt_totient_div_four hΔ hgt5).le

end CheegerAlphaBound

section CycleGraphCheegerAndEquality

/-- Unnormalized Cheeger number of `cycleGraph n` for `n ≥ 3`:
`h(C_n) = 4 / (2 * ⌊n / 2⌋)`. -/
theorem edgeIsoperimetric_cycleGraph {n : ℕ} (hn3 : 3 ≤ n) :
    (cycleGraph n).edgeIsoperimetric = 4 / ((2 * (n / 2) : ℕ) : ℝ) := by
  have : NeZero n := ⟨by omega⟩
  apply le_antisymm
  · let F : Finset (Fin n) := Finset.univ.filter fun u : Fin n ↦ u.val < n / 2
    have hF_mem : ∀ u : Fin n, u ∈ F ↔ u.val < n / 2 := fun u ↦ by simp [F]
    have hF_card : F.card = n / 2 :=
      (Finset.card_bij (fun u _ ↦ u.val)
        (fun u hu ↦ Finset.mem_range.mpr ((hF_mem u).mp hu))
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun j hj ↦ ⟨⟨j, by have := Finset.mem_range.mp hj; omega⟩,
          (hF_mem _).mpr (Finset.mem_range.mp hj), rfl⟩)).trans (Finset.card_range (n / 2))
    have hF_pos : 0 < F.card := by rw [hF_card]; omega
    have hF_half : 2 * F.card ≤ Fintype.card (Fin n) := by rw [hF_card, Fintype.card_fin]; omega
    let p₁ : Fin n × Fin n := (⟨n / 2 - 1, by omega⟩, ⟨n / 2, by omega⟩)
    let p₂ : Fin n × Fin n := (⟨0, by omega⟩, ⟨n - 1, by omega⟩)
    have hp12_ne : p₁ ≠ p₂ := by
      intro h
      have h1 := congrArg (Fin.val ∘ Prod.fst) h
      have h2 := congrArg (Fin.val ∘ Prod.snd) h
      dsimp only [Function.comp_apply, p₁, p₂] at h1 h2
      omega
    have hcut_eq : (cycleGraph n).edgeCutCount F = 2 := by
      rw [(cycleGraph n).edgeCutCount_eq_card_filter,
        show (Finset.univ.filter fun p : Fin n × Fin n ↦
          p.1 ∈ F ∧ p.2 ∉ F ∧ (cycleGraph n).Adj p.1 p.2) = {p₁, p₂} from ?_,
        Finset.card_pair hp12_ne]
      ext ⟨u, v⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hF_mem, not_lt,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hu, hv, hadj⟩
        rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with hvu | huv
        · have hv_val : v.val = (u.val + 1) % n := by rw [hvu, Fin.val_add]; simp
          rw [Nat.mod_eq_of_lt (by omega : u.val + 1 < n)] at hv_val
          left
          ext <;> dsimp only [p₁] <;> omega
        · have hu_val : u.val = (v.val + 1) % n := by rw [huv, Fin.val_add]; simp
          by_cases hv_top : v.val + 1 < n
          · rw [Nat.mod_eq_of_lt hv_top] at hu_val; omega
          · have hv_eq : v.val = n - 1 := by omega
            have hu_eq : u.val = 0 := by rw [hu_val, show v.val + 1 = n by omega, Nat.mod_self]
            right
            ext <;> dsimp only [p₂] <;> omega
      · rintro (hp | hp)
        · have hu' : u = p₁.1 := congrArg Prod.fst hp
          have hv' : v = p₁.2 := congrArg Prod.snd hp
          rw [hu', hv']
          refine ⟨by dsimp only [p₁]; omega, by dsimp only [p₁]; omega, ?_⟩
          have hstep : p₁.2 = p₁.1 + 1 := by
            ext; dsimp only [p₁]; rw [Fin.val_add]
            simp only [Fin.coe_ofNat_eq_mod, Nat.add_mod_mod]
            rw [show n / 2 - 1 + 1 = n / 2 by omega, Nat.mod_eq_of_lt (by omega)]
          rw [hstep]
          exact TauCeti.cycleGraph_adj_add_one hn3 p₁.1
        · have hu' : u = p₂.1 := congrArg Prod.fst hp
          have hv' : v = p₂.2 := congrArg Prod.snd hp
          rw [hu', hv']
          refine ⟨by dsimp only [p₂]; omega, by dsimp only [p₂]; omega, ?_⟩
          have hstep : p₂.1 = p₂.2 + 1 := by
            ext; dsimp only [p₂]; rw [Fin.val_add]; simp [show n - 1 + 1 = n by omega]
          rw [hstep]
          exact (TauCeti.cycleGraph_adj_add_one hn3 p₂.2).symm
    calc (cycleGraph n).edgeIsoperimetric
        ≤ ((cycleGraph n).edgeCutCount F : ℝ) / (F.card : ℝ) :=
          edgeIsoperimetric_le_edgeCutCount_div (cycleGraph n) hF_pos hF_half
      _ = 4 / ((2 * (n / 2) : ℕ) : ℝ) := by
          rw [hcut_eq, hF_card]; push_cast; ring
  · rw [le_edgeIsoperimetric_iff (cycleGraph n) (by simp; omega)]
    intro F hF_pos hF_half
    rw [Fintype.card_fin] at hF_half
    let S₁ : Finset (Fin n) := Finset.univ.filter fun u : Fin n ↦ u ∈ F ∧ u + 1 ∉ F
    let S₂ : Finset (Fin n) := Finset.univ.filter fun u : Fin n ↦ u ∉ F ∧ u + 1 ∈ F
    have hS1_eq_S2 : S₁.card = S₂.card := by
      let ind : Fin n → ℤ := fun u ↦ if u ∈ F then 1 else 0
      have hshift : ∑ u : Fin n, ind (u + 1) = ∑ u : Fin n, ind u :=
        Equiv.sum_comp (Equiv.addRight (1 : Fin n)) ind
      have htel : ∑ u : Fin n, (ind (u + 1) - ind u) = 0 := by
        rw [Finset.sum_sub_distrib, hshift, sub_self]
      have hpt : ∀ u : Fin n,
          ind (u + 1) - ind u = (if u ∈ S₂ then (1 : ℤ) else 0) - (if u ∈ S₁ then 1 else 0) := by
        intro u
        by_cases hu : u ∈ F <;> by_cases hu1 : u + 1 ∈ F <;> simp [ind, S₁, S₂, hu, hu1]
      simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_boole, Finset.filter_mem_eq_inter,
        Finset.univ_inter] at htel
      omega
    have hS1_pos : 1 ≤ S₁.card := by
      obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp hF_pos
      let sh : ℕ → Fin n := fun k ↦ u₀ + ⟨k % n, Nat.mod_lt _ (by omega)⟩
      have hex_out : ∃ k : ℕ, sh k ∉ F := by
        by_contra hall
        push Not at hall
        have huniv : Finset.univ ⊆ F := fun w _ ↦ by
          have hw : w = sh (w - u₀).val := by
            have hmod : (w - u₀).val % n = (w - u₀).val := Nat.mod_eq_of_lt (w - u₀).isLt
            have hfin : (⟨(w - u₀).val % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = w - u₀ :=
              Fin.ext hmod
            dsimp only [sh]
            rw [hfin, add_sub_cancel]
          rw [hw]
          exact hall (w - u₀).val
        have hle := Finset.card_le_card huniv
        rw [Finset.card_univ, Fintype.card_fin] at hle
        omega
      let k := Nat.find hex_out
      have hk_spec : sh k ∉ F := Nat.find_spec hex_out
      have hk_pos : 1 ≤ k := by
        by_contra hk0
        have hk0' : k = 0 := by omega
        have hsh0 : sh k = u₀ := by
          ext; dsimp only [sh]; rw [Fin.val_add]; simp [hk0', Nat.mod_eq_of_lt u₀.isLt]
        rw [hsh0] at hk_spec
        exact hk_spec hu₀
      have hprev : sh (k - 1) ∈ F := by
        by_contra hnot
        exact Nat.find_min hex_out (by omega : k - 1 < k) hnot
      have hstep : sh (k - 1) + 1 = sh k := by
        have h1val : (1 : Fin n).val = 1 := by simp [Nat.mod_eq_of_lt (show 1 < n by omega)]
        ext
        dsimp only [sh]
        rw [Fin.val_add, Fin.val_add, h1val]
        calc ((u₀.val + (k - 1) % n) % n + 1) % n
            = ((u₀.val + (k - 1) % n) % n + 1 % n) % n := by
              rw [Nat.mod_eq_of_lt (show 1 < n by omega)]
          _ = ((u₀.val + (k - 1) % n) + 1) % n := (Nat.add_mod _ _ _).symm
          _ = (u₀.val + ((k - 1) % n + 1)) % n := by rw [add_assoc]
          _ = (u₀.val % n + ((k - 1) % n + 1) % n) % n := Nat.add_mod _ _ _
          _ = (u₀.val % n + ((k - 1) % n + 1 % n) % n) % n := by
              rw [Nat.mod_eq_of_lt (show 1 < n by omega)]
          _ = (u₀.val % n + (k - 1 + 1) % n) % n := by rw [← Nat.add_mod (k - 1) 1 n]
          _ = (u₀.val % n + k % n) % n := by rw [show k - 1 + 1 = k by omega]
          _ = (u₀.val + k % n) % n := by rw [Nat.mod_eq_of_lt u₀.isLt]
      exact Finset.card_pos.mpr ⟨sh (k - 1),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hprev, by rwa [hstep]⟩⟩
    let E₁ : Finset (Fin n × Fin n) := S₁.image fun u ↦ (u, u + 1)
    let E₂ : Finset (Fin n × Fin n) := S₂.image fun u ↦ (u + 1, u)
    have hdisj_E : Disjoint E₁ E₂ := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hp1
      obtain ⟨v, _, hv⟩ := Finset.mem_image.mp hp2
      have h1 : v + 1 = u := (Prod.mk.inj hv).1
      have h2 : v = u + 1 := (Prod.mk.inj hv).2
      have h2_eq : (2 : Fin n) = 1 + 1 := by
        ext
        rw [Fin.val_add]
        simp [Nat.mod_eq_of_lt (show 1 < n by omega), Nat.mod_eq_of_lt (show 2 < n by omega)]
      have h20 : (2 : Fin n) = 0 := by
        have h3 : u + 2 = u := by
          calc u + 2 = u + (1 + 1) := by rw [h2_eq]
            _ = (u + 1) + 1 := by rw [← add_assoc]
            _ = v + 1 := by rw [← h2]
            _ = u := h1
        exact add_left_cancel (h3.trans (add_zero u).symm)
      have hv2 := congrArg Fin.val h20
      have h2val : (2 : Fin n).val = 2 := by
        rw [show (2 : Fin n).val = 2 % n from rfl, Nat.mod_eq_of_lt (show 2 < n by omega)]
      rw [h2val, Fin.val_zero] at hv2
      omega
    have hsub_E : E₁ ∪ E₂ ⊆
        Finset.univ.filter fun p : Fin n × Fin n ↦
          p.1 ∈ F ∧ p.2 ∉ F ∧ (cycleGraph n).Adj p.1 p.2 := by
      intro p hp
      rcases Finset.mem_union.mp hp with hp1 | hp2
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hp1
        obtain ⟨huF, hu1F⟩ := (Finset.mem_filter.mp hu).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, huF, hu1F,
          TauCeti.cycleGraph_adj_add_one hn3 u⟩
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hp2
        obtain ⟨huF, hu1F⟩ := (Finset.mem_filter.mp hu).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu1F, huF,
          (TauCeti.cycleGraph_adj_add_one hn3 u).symm⟩
    have hcut_ge2 : 2 ≤ (cycleGraph n).edgeCutCount F := by
      rw [(cycleGraph n).edgeCutCount_eq_card_filter]
      have hle := Finset.card_le_card hsub_E
      rw [Finset.card_union_of_disjoint hdisj_E,
        Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1),
        Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2)] at hle
      omega
    have hF_le : (F.card : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
    have hF_posR : (0 : ℝ) < (F.card : ℝ) := Nat.cast_pos.mpr hF_pos
    have h2_le : (2 : ℝ) ≤ ((cycleGraph n).edgeCutCount F : ℝ) := Nat.cast_le.mpr hcut_ge2
    calc 4 / ((2 * (n / 2) : ℕ) : ℝ)
        = 2 / ((n / 2 : ℕ) : ℝ) := by push_cast; ring
      _ ≤ 2 / (F.card : ℝ) := div_le_div_of_nonneg_left (by norm_num) hF_posR hF_le
      _ ≤ ((cycleGraph n).edgeCutCount F : ℝ) / (F.card : ℝ) :=
          div_le_div_of_nonneg_right h2_le hF_posR.le

/-- Unnormalized Cheeger number of an even cycle graph `cycleGraph n` (`n ≥ 4`): `4 / n`. -/
theorem edgeIsoperimetric_cycleGraph_even {n : ℕ} (hn4 : 4 ≤ n) (heven : Even n) :
    (cycleGraph n).edgeIsoperimetric = 4 / (n : ℝ) := by
  rw [edgeIsoperimetric_cycleGraph (by omega)]
  obtain ⟨k, rfl⟩ := heven
  rw [show (k + k) / 2 = k by omega, show 2 * k = k + k by ring]

/-- Unnormalized Cheeger number of an odd cycle graph `cycleGraph n` (`n ≥ 3`): `4 / (n - 1)`. -/
theorem edgeIsoperimetric_cycleGraph_odd {n : ℕ} (hn3 : 3 ≤ n) (hodd : Odd n) :
    (cycleGraph n).edgeIsoperimetric = 4 / ((n : ℝ) - 1) := by
  rw [edgeIsoperimetric_cycleGraph hn3]
  obtain ⟨k, rfl⟩ := hodd
  rw [show (2 * k + 1) / 2 = k by omega]
  push_cast
  ring

/-- `5` is a fundamental discriminant. -/
theorem isFundamentalDiscr_five : Int.IsFundamentalDiscr 5 := by
  refine Int.isFundamentalDiscr_iff_squarefree.mpr (Or.inl ⟨by norm_num, ?_⟩)
  exact Int.squarefree_natAbs.mp Nat.prime_five.squarefree

/-- `8` is a fundamental discriminant. -/
theorem isFundamentalDiscr_eight : Int.IsFundamentalDiscr 8 := by
  rw [show (8 : ℤ) = 4 * 2 by norm_num, Int.isFundamentalDiscr_four_mul]
  exact ⟨Int.squarefree_natAbs.mp Nat.prime_two.squarefree, Or.inl (by norm_num)⟩

/-- Concrete Cheeger number of `P_5`: `(paleyGraph 5 ...).edgeIsoperimetric = 1`. -/
theorem edgeIsoperimetric_paleyGraph_five (h5 : Int.IsFundamentalDiscr 5) :
    have : NeZero (5 : ℤ).natAbs := h5.neZero_natAbs
    (paleyGraph 5 h5 (by norm_num)).edgeIsoperimetric = 1 := by
  intro _
  obtain ⟨φ⟩ := (paleyGraph_iso_cycleGraph_iff h5 (by norm_num)).mpr (Or.inl rfl)
  rw [← φ.edgeIsoperimetric_eq, edgeIsoperimetric_cycleGraph_odd (by decide) (by decide)]
  norm_num

/-- Concrete Cheeger number of `P_8`: `(paleyGraph 8 ...).edgeIsoperimetric = 1 / 2`. -/
theorem edgeIsoperimetric_paleyGraph_eight (h8 : Int.IsFundamentalDiscr 8) :
    have : NeZero (8 : ℤ).natAbs := h8.neZero_natAbs
    (paleyGraph 8 h8 (by norm_num)).edgeIsoperimetric = 1 / 2 := by
  intro _
  obtain ⟨φ⟩ := (paleyGraph_iso_cycleGraph_iff h8 (by norm_num)).mpr (Or.inr (Or.inl rfl))
  rw [← φ.edgeIsoperimetric_eq, edgeIsoperimetric_cycleGraph_even (by decide) (by decide)]
  norm_num

/-- Concrete Cheeger number of `P_{12}`: `(paleyGraph 12 ...).edgeIsoperimetric = 1 / 3`. -/
theorem edgeIsoperimetric_paleyGraph_twelve (h12 : Int.IsFundamentalDiscr 12) :
    have : NeZero (12 : ℤ).natAbs := h12.neZero_natAbs
    (paleyGraph 12 h12 (by norm_num)).edgeIsoperimetric = 1 / 3 := by
  intro _
  obtain ⟨φ⟩ := (paleyGraph_iso_cycleGraph_iff h12 (by norm_num)).mpr (Or.inr (Or.inr rfl))
  rw [← φ.edgeIsoperimetric_eq, edgeIsoperimetric_cycleGraph_even (by decide) (by decide)]
  norm_num

/-- Sharpness of the `α`-bound when `Δ ∈ {5, 8, 12}` (i.e., when `P_Δ` is a cycle graph):
`(paleyGraph Δ hΔ hΔ1).edgeIsoperimetric = cheegerAlphaBound Δ hΔ`. -/
theorem edgeIsoperimetric_paleyGraph_eq_alpha_of_mem_five_eight_twelve {Δ : ℤ}
    (hΔ : Δ.IsFundamentalDiscr) (hΔ1 : 1 < Δ) (hmem : Δ = 5 ∨ Δ = 8 ∨ Δ = 12) :
    have : NeZero Δ.natAbs := hΔ.neZero_natAbs
    (paleyGraph Δ hΔ hΔ1).edgeIsoperimetric = cheegerAlphaBound Δ hΔ := by
  intro _
  rcases hmem with rfl | rfl | rfl
  · rw [edgeIsoperimetric_paleyGraph_five hΔ, cheegerAlphaBound_five hΔ]
  · rw [edgeIsoperimetric_paleyGraph_eight hΔ, cheegerAlphaBound_eight hΔ]
  · rw [edgeIsoperimetric_paleyGraph_twelve hΔ, cheegerAlphaBound_twelve hΔ]

end CycleGraphCheegerAndEquality

end Papers.arxiv_2212_02005
