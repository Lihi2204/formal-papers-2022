module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sean English, Alexandr Kostochka, Dara
   Zirlin, "Saturation for the 3-uniform loose 3-cycle", arXiv:2202.07149,
   https://arxiv.org/abs/2202.07149, DOI: https://doi.org/10.1016/j.disc.2023.113504. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_07149.UpperBound
public import Papers.arxiv_2202_07149.DischargingRules
public import Papers.arxiv_2202_07149.HalfHelpfulVertices

/-!
# Section 7 Discharging Synthesis, Lower Bound, and Main Theorem 1.1

Completes the Section 7 discharging proof (`four_le_finalCharge_of_notMem_bfRFinal`), derives the
asymptotic lower bound `sat_3(n, C_3^{(3)}) ≥ 4n / 3 - o(n)` (Section 7 Theorem), combines it with
Theorem 2.2 to obtain the main result Theorem 1.1 (,
`saturationNumber_looseCycle_three_three_bounds`), and records an explicit intended-domain
non-vacuity witness on `upperBoundGraph 14`.

## Main declarations

- `Papers.arxiv_2202_07149.four_le_finalCharge_of_notMem_bfRFinal`
- `Papers.arxiv_2202_07149.exists_isLittleO_card_edges_isSaturated_ge`
- `Papers.arxiv_2202_07149.exists_isLittleO_le_saturationNumber_looseCycle_three_three`
- `Papers.arxiv_2202_07149.saturationNumber_looseCycle_three_three_bounds`
- `Papers.arxiv_2202_07149.nonvacuity_upperBoundGraph_fourteen`

## Source correspondence

All references below are to
`saturation_for_3uniform_loose_3cycle.tex` (`arXiv:2202.07149`):

- Section 7, Cases 1–4 & Lower Bound Theorem (lines 1495–1525):
  `four_le_finalCharge_of_notMem_bfRFinal`,
  `exists_isLittleO_card_edges_isSaturated_ge`,
  `exists_isLittleO_le_saturationNumber_looseCycle_three_three`.
- Section 1, Theorem 1.1 (, lines 110–116):
  `saturationNumber_looseCycle_three_three_bounds`.

## Formalization Notes

In Section 7 Case 2 (line 1511), when `v` is a `1`-flat `2`-vertex, applying Lemma 6.15 to the
degree-`4` or `5` neighbor `u` in `v`'s low
edge requires `u ∉ bfR G l`, which holds for every `v ∈ lowVertices G l \ bfRFinal G l`
(`bfRFinal G l = expandGarbage G l (bfR G l)`), preserving `#(bfRFinal G (ell n)) = o(n)`.
-/

public section

namespace Papers.arxiv_2202_07149

open Finset TauCeti TauCeti.UniformHypergraph Asymptotics

/-! ### 1. Final Charge Lower Bound Outside `bfRFinal` (Section 7, Cases 1–4) -/

section AllCasesFinalCharge

variable {V : Type*}

private lemma notMem_bfR8'_of_notMem_bfRFinal [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} {v : V} (hv : v ∉ bfRFinal G l) :
    v ∉ bfR8' G l := fun hm ↦
  hv ((bfR8'_subset_bfR9' G l).trans ((bfR9'_subset_bfR G l).trans (bfR_subset_bfRFinal G l)) hm)

private lemma notMem_bfR4'_of_notMem_bfRFinal [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} {v : V} (hv : v ∉ bfRFinal G l) :
    v ∉ bfR4' G l := fun hm ↦
  notMem_bfR8'_of_notMem_bfRFinal hv
    (((bfR4'_subset_bfR5' G l).trans (bfR5'_subset_bfR6' G l)).trans
      ((bfR6'_subset_bfR7' G l).trans (bfR7'_subset_bfR8' G l)) hm)

/-- In any `C_3^{(3)}`-saturated `3`-uniform hypergraph `G` with good hub set `hubSet G l`,
`9 ≤ l`, and `l ^ 3 ≤ |V|`, every vertex `v ∈ lowVertices G l \ bfRFinal G l` ends up with
`4 ≤ finalCharge G l v`. -/
theorem four_le_finalCharge_of_notMem_bfRFinal [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} (hsat : G.IsSaturated (looseCycle 3 3))
    (hhub : IsGoodHubSet G l (hubSet G l)) (hl : 9 ≤ l) (hn : l ^ 3 ≤ Fintype.card V)
    {v : V} (hvL : v ∈ lowVertices G l) (hvR : v ∉ bfRFinal G l) :
    4 ≤ finalCharge G l v := by
  have hvR_bfR : v ∉ bfR G l := fun hm ↦ hvR (bfR_subset_bfRFinal G l hm)
  have hvR8 : v ∉ bfR8' G l := notMem_bfR8'_of_notMem_bfRFinal hvR
  have hvR4 : v ∉ bfR4' G l := notMem_bfR4'_of_notMem_bfRFinal hvR
  -- Case 1: `G.degree v ≤ 1` is impossible outside `bfR4'`
  have hdv_ge2 : 2 ≤ G.degree v := by
    by_contra hlt
    exact hvR4 (mem_bfR4'_of_degree_le_one hl hn (by omega))
  rcases (by omega : G.degree v = 2 ∨ G.degree v = 3 ∨ 4 ≤ G.degree v) with hd2 | hd3 | hd4
  · -- Case 2: `G.degree v = 2`
    by_cases hf1 : IsKFlat G l 1 v
    · rcases hf1.exists_unique_nonLow_of_one with
        ⟨h, _, _, _, _, _, e₀, he₀_inc, _, _, _, hother_low⟩
      have hcard_erase : #((G.incEdges v).erase e₀) = 1 := by
        rw [card_erase_of_mem he₀_inc, ← degree_def, hd2]
      rcases card_eq_one.mp hcard_erase with ⟨eL, heL_eq⟩
      have heL_mem : eL ∈ (G.incEdges v).erase e₀ := heL_eq ▸ mem_singleton_self eL
      rcases mem_erase.mp heL_mem with ⟨heL_ne, heL_inc⟩
      have heL_sub : eL ⊆ lowVertices G l := hother_low eL heL_inc heL_ne
      rcases mem_incEdges_iff.mp heL_inc with ⟨heLG, hveL⟩
      have hcard_ev : #(eL.erase v) = 2 := by
        rw [card_erase_of_mem hveL, G.edge_card eL heLG]
      rcases card_eq_two.mp hcard_ev with ⟨a, b, hab, hab_eq⟩
      have ha_er : a ∈ eL.erase v := hab_eq ▸ mem_insert_self a {b}
      have hb_er : b ∈ eL.erase v := hab_eq ▸ mem_insert_of_mem (mem_singleton_self b)
      have hav : a ≠ v := (mem_erase.mp ha_er).1
      have hbv : b ≠ v := (mem_erase.mp hb_er).1
      have hae : a ∈ eL := (mem_erase.mp ha_er).2
      have hbe : b ∈ eL := (mem_erase.mp hb_er).2
      have heL_triple : ({a, b, v} : Finset V) = eL := by
        calc ({a, b, v} : Finset V)
            = insert v {a, b} := by ext x; simp; tauto
          _ = insert v (eL.erase v) := by rw [hab_eq]
          _ = eL := insert_erase hveL
      have haL : a ∈ lowVertices G l := heL_sub hae
      have hbL : b ∈ lowVertices G l := heL_sub hbe
      have hfour_ab : 4 ≤ G.degree a ∨ 4 ≤ G.degree b := by
        by_contra hboth
        push Not at hboth
        exact hvR8 (subset_bfR8'_of_low_edge_oneFlat_two_le_three hsat hl hn hab hav hbv
          (heL_triple ▸ heLG) haL hbL hd2 hf1 (by omega) (by omega) (by simp))
      have hex_u : ∃ u ∈ eL, u ≠ v ∧ u ∈ lowVertices G l ∧ 4 ≤ G.degree u := by
        rcases hfour_ab with ha4 | hb4
        · exact ⟨a, hae, hav, haL, ha4⟩
        · exact ⟨b, hbe, hbv, hbL, hb4⟩
      rcases hex_u with ⟨u, hue, huv, huL, hdu4⟩
      have hu_hh : IsHelpful G l u ∨ IsHalfHelpful G l u := by
        by_cases hdu8 : 8 ≤ G.degree u
        · exact Or.inl (degree_ge_eight_isHelpful huL hdu8)
        · have hadj_uv : u ∈ openNhbd G {v} :=
            mem_openNhbd_singleton_iff.mpr ⟨huv, eL, heLG, hue, hveL⟩
          have hu_not_bfR : u ∉ bfR G l :=
            notMem_of_adj_notMem_expandGarbage hvL (bfRFinal_def G l ▸ hvR) (by omega) hadj_uv
          exact isHelpful_or_isHalfHelpful_of_four_le_degree hsat hhub hl hn huL hu_not_bfR hdu4
      exact four_le_finalCharge_of_oneFlat_two_of_low_partner hsat hl hn hd2 hf1 hvR_bfR
        heLG heL_sub hveL hue huv hu_hh
    · exact four_le_finalCharge_of_degree_two_not_oneFlat_notMem_bfRFinal hsat hl hn hvL hvR hd2
        hf1
  · -- Case 3: `G.degree v = 3`
    exact four_le_finalCharge_of_degree_three_notMem_bfRFinal hsat hl hn hvL hvR hd3
  · -- Case 4: `4 ≤ G.degree v`
    rcases isHelpful_or_isHalfHelpful_of_four_le_degree hsat hhub hl hn hvL hvR_bfR hd4 with
      hH | hHH
    · exact (four_le_finalCharge_of_isHelpful hsat hl hn hvL hvR8 hH).2
    · by_cases hH' : IsHelpful G l v
      · exact (four_le_finalCharge_of_isHelpful hsat hl hn hvL hvR8 hH').2
      · exact four_le_finalCharge_of_isHalfHelpful_notMem_bfRFinal hsat hl hn hvL hvR hH' hHH

end AllCasesFinalCharge

/-! ### 2. Asymptotic Lower Bound (Section 7 Theorem) and Main Theorem 1.1 -/

section MainTheorems

private noncomputable def nonLowEnvelope (n : ℕ) : ℝ :=
  if ell n < 21 then (n : ℝ) else 6 * (n : ℝ) / (ell n : ℝ)

private lemma nonLowEnvelope_nonneg (n : ℕ) : 0 ≤ nonLowEnvelope n := by
  dsimp only [nonLowEnvelope]
  split_ifs
  · exact Nat.cast_nonneg n
  · positivity

private lemma isLittleO_nonLowEnvelope :
    nonLowEnvelope =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) := by
  rw [isLittleO_iff]
  intro c hc
  rcases exists_nat_gt (6 / c) with ⟨M, hM⟩
  rcases Filter.eventually_atTop.mp (tendsto_ell_atTop.eventually_ge_atTop (max 21 M)) with
    ⟨N₁, hN₁⟩
  refine Filter.eventually_atTop.mpr ⟨N₁, fun n hn ↦ ?_⟩
  have hell_ge : max 21 M ≤ ell n := hN₁ n hn
  have h21 : 21 ≤ ell n := (le_max_left 21 M).trans hell_ge
  have hnot_lt : ¬ ell n < 21 := not_lt.mpr h21
  have hell_pos : (0 : ℝ) < (ell n : ℝ) := by exact_mod_cast (by omega : 0 < ell n)
  have hM_le : (M : ℝ) ≤ (ell n : ℝ) := by exact_mod_cast ((le_max_right 21 M).trans hell_ge)
  have h6_le : 6 ≤ (ell n : ℝ) * c := ((div_lt_iff₀ hc).mp (hM.trans_le hM_le)).le
  have hdiv_le : 6 / (ell n : ℝ) ≤ c := (div_le_iff₀ hell_pos).mpr (by linarith)
  have hval : nonLowEnvelope n = 6 * (n : ℝ) / (ell n : ℝ) := by simp [nonLowEnvelope, hnot_lt]
  have hnn : 0 ≤ 6 * (n : ℝ) / (ell n : ℝ) := by positivity
  rw [hval, Real.norm_of_nonneg hnn, Real.norm_of_nonneg (Nat.cast_nonneg n)]
  calc 6 * (n : ℝ) / (ell n : ℝ)
      = (6 / (ell n : ℝ)) * (n : ℝ) := by ring
    _ ≤ c * (n : ℝ) := mul_le_mul_of_nonneg_right hdiv_le (Nat.cast_nonneg n)

private lemma ell_cube_le_of_twentyOne_le {n : ℕ} (h21 : 21 ≤ ell n) :
    (ell n) ^ 3 ≤ n := by
  have hm_sq : (ell n) ^ 2 ≤ Nat.log 2 n := by
    rw [ell_def]
    simpa [sq] using Nat.sqrt_le (Nat.log 2 n)
  set m := ell n
  have hn_pos : n ≠ 0 := by
    intro h0; subst h0; simp at hm_sq; omega
  have hpow_le_n : 2 ^ (m ^ 2) ≤ n :=
    (Nat.pow_le_pow_right (by omega) hm_sq).trans (Nat.pow_log_le_self 2 hn_pos)
  have hm_lt_pow : m ≤ 2 ^ m := (Nat.lt_pow_self (by omega : 1 < 2)).le
  have hcube_le : m ^ 3 ≤ 2 ^ (m ^ 2) := by
    calc m ^ 3
        ≤ (2 ^ m) ^ 3 := Nat.pow_le_pow_left hm_lt_pow 3
      _ = 2 ^ (3 * m) := (Nat.pow_mul 2 m 3).symm.trans (by rw [Nat.mul_comm])
      _ ≤ 2 ^ (m ^ 2) := Nat.pow_le_pow_right (by omega) (by rw [sq]; nlinarith)
  exact hcube_le.trans hpow_le_n

/-- Uniform edge lower bound across all `C_3^{(3)}`-saturated `3`-uniform hypergraphs: there exists
`f : ℕ → ℝ` with `f =o[Filter.atTop] id` such that every `C_3^{(3)}`-saturated `3`-uniform
hypergraph `G` on a finite vertex type `V` satisfies
`4 * |V| / 3 - f |V| ≤ #G.edges`. -/
theorem exists_isLittleO_card_edges_isSaturated_ge :
    ∃ f : ℕ → ℝ, f =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) ∧
      ∀ (V : Type*) [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V),
        G.IsSaturated (looseCycle 3 3) →
          4 * (Fintype.card V : ℝ) / 3 - f (Fintype.card V) ≤ (#G.edges : ℝ) := by
  rcases isLittleO_card_bfRFinal with ⟨gR, hgR_o, hgR_bound⟩
  let gR' : ℕ → ℝ := fun n ↦ max 0 (gR n)
  have hgR'_o : gR' =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) := by
    rw [isLittleO_iff] at hgR_o ⊢
    intro c hc
    refine (hgR_o hc).mono fun n hn ↦ ?_
    dsimp only [gR']
    by_cases h0 : gR n ≤ 0
    · rw [max_eq_left h0, norm_zero]
      exact mul_nonneg hc.le (norm_nonneg _)
    · rw [max_eq_right (le_of_not_ge h0)]
      exact hn
  let f : ℕ → ℝ := fun n ↦ (4 / 3 : ℝ) * (nonLowEnvelope n + gR' n)
  have hf_o : f =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) :=
    (isLittleO_nonLowEnvelope.add hgR'_o).const_mul_left (4 / 3 : ℝ)
  refine ⟨f, hf_o, fun V _ _ G hsat ↦ ?_⟩
  classical
  set n := Fintype.card V
  set l := ell n
  have hgR'_nn : 0 ≤ gR' n := le_max_left 0 (gR n)
  have hnM_nn : 0 ≤ nonLowEnvelope n := nonLowEnvelope_nonneg n
  by_cases hE : #G.edges ≤ 2 * n
  · by_cases h21 : l < 21
    · have hval : nonLowEnvelope n = (n : ℝ) := by simp [nonLowEnvelope, l, h21]
      have hE_nn : (0 : ℝ) ≤ (#G.edges : ℝ) := Nat.cast_nonneg _
      dsimp only [f]
      rw [hval]
      linarith
    · have hl21 : 21 ≤ l := not_lt.mp h21
      have hn3 : l ^ 3 ≤ n := ell_cube_le_of_twentyOne_le hl21
      have hhub : IsGoodHubSet G l (hubSet G l) := isGoodHubSet_hubSet hsat hE hl21 hn3
      have hR_le : (#(bfRFinal G l) : ℝ) ≤ gR' n :=
        (hgR_bound V G hsat hE).trans (le_max_right 0 (gR n))
      have hM_le : (#(nonLowVertices G l) : ℝ) ≤ nonLowEnvelope n := by
        have hval : nonLowEnvelope n = 6 * (n : ℝ) / (l : ℝ) := by simp [nonLowEnvelope, l, h21]
        rw [hval]
        exact card_nonLowVertices_le_real hE (by omega : 1 ≤ l)
      have hpart : #(lowVertices G l) + #(nonLowVertices G l) = n := by
        have hdisj := disjoint_lowVertices_nonLowVertices G l
        rw [← card_union_of_disjoint hdisj, nonLowVertices_def,
          union_sdiff_of_subset (subset_univ _), card_univ]
      have hsdiff_ge :
          #(lowVertices G l) ≤ #(lowVertices G l \ bfRFinal G l) + #(bfRFinal G l) := by
        calc #(lowVertices G l)
            ≤ #(lowVertices G l \ bfRFinal G l ∪ bfRFinal G l) :=
              card_le_card (by intro x hx; by_cases h : x ∈ bfRFinal G l <;> simp [hx, h])
          _ ≤ #(lowVertices G l \ bfRFinal G l) + #(bfRFinal G l) := card_union_le _ _
      have hgood_card :
          (n : ℝ) - nonLowEnvelope n - gR' n ≤ (#(lowVertices G l \ bfRFinal G l) : ℝ) := by
        have hpR : (#(lowVertices G l) : ℝ) + (#(nonLowVertices G l) : ℝ) = (n : ℝ) := by
          exact_mod_cast hpart
        have hsR : (#(lowVertices G l) : ℝ) ≤
            (#(lowVertices G l \ bfRFinal G l) : ℝ) + (#(bfRFinal G l) : ℝ) := by
          exact_mod_cast hsdiff_ge
        linarith
      have hsum_ge :
          4 * (#(lowVertices G l \ bfRFinal G l) : ℝ) ≤ 3 * (#G.edges : ℝ) := by
        rw [← sum_finalCharge_eq G l]
        calc 4 * (#(lowVertices G l \ bfRFinal G l) : ℝ)
            = ∑ _v ∈ lowVertices G l \ bfRFinal G l, (4 : ℝ) := by
                rw [sum_const, nsmul_eq_mul, mul_comm]
          _ ≤ ∑ v ∈ lowVertices G l \ bfRFinal G l, finalCharge G l v :=
                sum_le_sum fun v hv ↦ four_le_finalCharge_of_notMem_bfRFinal hsat hhub
                  (by omega) hn3 (mem_sdiff.mp hv).1 (mem_sdiff.mp hv).2
          _ ≤ ∑ v ∈ univ, finalCharge G l v :=
                sum_le_univ_sum_of_nonneg fun v ↦ finalCharge_nonneg G l v
      dsimp only [f]
      linarith
  · have hgt : 2 * (n : ℝ) < (#G.edges : ℝ) := by
      have : 2 * n < #G.edges := not_le.mp hE
      exact_mod_cast this
    dsimp only [f]
    linarith

/-- Lower bound for the `3`-uniform loose `3`-cycle saturation number:
`sat_3(n, C_3^{(3)}) ≥ 4n / 3 - o(n)`. -/
theorem exists_isLittleO_le_saturationNumber_looseCycle_three_three :
    ∃ f : ℕ → ℝ, f =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) ∧
      ∀ n : ℕ, 4 * (n : ℝ) / 3 - f n ≤ ((looseCycle 3 3).saturationNumber n : ℝ) := by
  rcases exists_isLittleO_card_edges_isSaturated_ge with ⟨f, hf_o, hf_ge⟩
  refine ⟨f, hf_o, fun n ↦ ?_⟩
  rcases exists_isSaturated_card_edges_eq_saturationNumber edges_looseCycle_three_three_nonempty n
    with ⟨G, hsat, hcard⟩
  have h := hf_ge (Fin n) G hsat
  simpa [Fintype.card_fin, hcard] using h

/-- Asymptotic bounds for the `3`-uniform loose `3`-cycle saturation number:
`(4 / 3 - o(1)) n ≤ sat_3(n, C_3^{(3)}) ≤ (3 / 2) n + O(1)` as `n → ∞`. -/
theorem saturationNumber_looseCycle_three_three_bounds :
    (∃ f : ℕ → ℝ, f =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) ∧
      ∀ n : ℕ, 4 * (n : ℝ) / 3 - f n ≤ ((looseCycle 3 3).saturationNumber n : ℝ)) ∧
    (∃ g : ℕ → ℝ, g =O[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ)) ∧
      ∀ n : ℕ, ((looseCycle 3 3).saturationNumber n : ℝ) ≤ 3 * (n : ℝ) / 2 + g n) := by
  refine ⟨exists_isLittleO_le_saturationNumber_looseCycle_three_three, ?_⟩
  rcases exists_isBigO_saturationNumber_looseCycle_three_three_le with ⟨g, hg_O, hg_le⟩
  refine ⟨g, hg_O, fun n ↦ ?_⟩
  have h := hg_le n
  linarith

/-- Concrete intended-domain non-vacuity witness: `upperBoundGraph 14` on `Fin 14` is a genuine
`C_3^{(3)}`-saturated `3`-uniform hypergraph with `18` edges (`≤ 2 * 14 = 28`), witnessing
simultaneous satisfiability of the saturation and linear-edge hypotheses. -/
theorem nonvacuity_upperBoundGraph_fourteen :
    (upperBoundGraph 14).IsSaturated (looseCycle 3 3) ∧
      #(upperBoundGraph 14).edges = 18 ∧
      #(upperBoundGraph 14).edges ≤ 2 * Fintype.card (Fin 14) := by
  have hsat := upperBoundGraph_isSaturated (by decide : 14 ≤ 14)
  have hcard : #(upperBoundGraph 14).edges = 3 * 14 / 2 - 3 :=
    (card_edges_upperBoundGraph_mod_two (by decide : 14 ≤ 14) (by decide : 14 % 4 = 2)).2
  refine ⟨hsat, by omega, ?_⟩
  rw [Fintype.card_fin]
  omega

end MainTheorems

end Papers.arxiv_2202_07149
