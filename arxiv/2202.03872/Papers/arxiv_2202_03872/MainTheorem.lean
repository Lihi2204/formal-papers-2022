module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingli Ran, Yaoyao Zhang, Zhao Zhang, "A
   parallel algorithm for minimum weight set cover with small neighborhood property",
   arXiv:2202.03872, https://arxiv.org/abs/2202.03872. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_03872.DeletionPhase
public import Papers.arxiv_2202_03872.Line9Counterexample
import CslibFrontier.Probability.PMF.Event
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algorithm 3 (`Modified-ParaMinSC-SNC`), Theorem 3.4 (`thm2`), and Joint Non-Vacuity Witnesses

Formalizes Algorithm 3 (`Modified-ParaMinSC-SNC`, `main.tex:544-560`), the weight-truncation
reduction (`eq0003-01`, `eq0003-02`, `eq1117`), and **Theorem 3.4 (`thm2`, `main.tex:563-591`)**:
with high probability (`≥ 1 - 1 / n`), Algorithm 3 produces a feasible set cover of total weight
at most `(1 + 3 ε) τ · OPT` in `O(L log_{1+ε}(n³ / ε²) + 4 τ³ 2^τ L² log n)` parallel rounds on
`O(n m^τ)` machines for `0 < ε < 1/2`.

Both the canonical-MIS version (`modifiedParaMinSC`, `theorem_thm2_approx_ratio`) and the fully
self-contained parallel Luby-MIS instantiation (`modifiedParaMinSCLuby`,
`theorem_thm2_end_to_end_luby`) are proved under standard Lean axioms alone.

## Main definitions

* `Papers.arxiv_2202_03872.thresholdBeta`, `lightSets`, `mediumSets`, `lightElements`,
  `heavyElements`, `lightCover`, `reducedSystem`: Algorithm 3 Lines 1–6 (`main.tex:551-556`).
* `Papers.arxiv_2202_03872.modifiedParaMinSC`, `modifiedParaMinSCLuby`: Algorithm 3
  (`main.tex:544-560`) using canonical layered MIS or parallel Luby MIS.
* `Papers.arxiv_2202_03872.algo3TotalRoundsLuby`, `algo3MachineWidth`: explicit synchronous
  parallel round count and machine count.

## Main results

* `Papers.arxiv_2202_03872.reducedSystem_coverable_and_opt_le`: Equation `eq0003-01`
  (`w(B*_2) ≤ w(B*)`, `main.tex:570-572`).
* `Papers.arxiv_2202_03872.lightCover_weight_le`: Equation `eq0003-02`
  (`w(B_1) ≤ ε w(B*)`, `main.tex:574-576`).
* `Papers.arxiv_2202_03872.theorem_thm2_approx_ratio`: Theorem 3.4 approximation ratio and
  feasibility for `modifiedParaMinSC` (`main.tex:563-588`).
* `Papers.arxiv_2202_03872.theorem_thm2_end_to_end_luby`: Theorem 3.4 end-to-end with
  `Cslib.Algorithms.Lean.LubyMIS` (`main.tex:563-591`).
* `Papers.arxiv_2202_03872.theorem_thm2_rounds_and_machines`: Theorem 3.4 explicit round and
  machine complexity bounds (`main.tex:564, 590`).
* `Papers.arxiv_2202_03872.nonvacuity_fig1_witness`, `nonvacuity_tau2_witness`: unconditional
  non-degenerate joint-hypothesis witnesses for `τ = 1` (Figure 1, 10 elements, 16 sets) and
  `τ = 2` (5 elements, 4 sets).
-/

public section

namespace Papers.arxiv_2202_03872

open scoped BigOperators ENNReal

section Algorithm3Defs

variable {α : Type*} [DecidableEq α]

/-- Minimum weight of a set covering element `e` (`min_{S ∈ N_S(e)} w(S)`, or `0` if uncovered). -/
noncomputable def elemMinWeight (G : WeightedSetSystem α) (e : α) : ℝ :=
  if h : (neighborhood G.sets e).Nonempty then
    (neighborhood G.sets e).inf' h G.weight
  else 0

/-- Threshold `β = max_{e ∈ X} min_{S ∈ N_S(e)} w(S)` (Algorithm 3 Line 1, `main.tex:551`). -/
noncomputable def thresholdBeta (G : WeightedSetSystem α) : ℝ :=
  if h : G.ground.Nonempty then
    G.ground.sup' h (elemMinWeight G)
  else 0

/-- Light sets `S^{(1)} = {S ∈ S : 0 ≤ w(S) < β ε / n}` (Algorithm 3 Line 2, `main.tex:552`). -/
noncomputable def lightSets (G : WeightedSetSystem α) (ε : ℝ) : Finset (Finset α) := by
  classical
  exact G.sets.filter fun S =>
    0 ≤ G.weight S ∧ G.weight S < thresholdBeta G * ε / (G.ground.card : ℝ)

/-- Medium sets `S^{(2)} = {S ∈ S : β ε / n ≤ w(S) ≤ n β}` (Algorithm 3 Line 2, `main.tex:552`). -/
noncomputable def mediumSets (G : WeightedSetSystem α) (ε : ℝ) : Finset (Finset α) := by
  classical
  exact G.sets.filter fun S =>
    thresholdBeta G * ε / (G.ground.card : ℝ) ≤ G.weight S ∧
      G.weight S ≤ (G.ground.card : ℝ) * thresholdBeta G

/-- Elements covered by light sets `X^{(1)} = U(S^{(1)}) ∩ X` (Algorithm 3 Line 3,
`main.tex:553`). -/
noncomputable def lightElements (G : WeightedSetSystem α) (ε : ℝ) : Finset α :=
  coverUnion (lightSets G ε) ∩ G.ground

/-- Remaining elements `X^{(2)} = X \ X^{(1)}` (Algorithm 3 Line 3, `main.tex:553`). -/
noncomputable def heavyElements (G : WeightedSetSystem α) (ε : ℝ) : Finset α :=
  G.ground \ lightElements G ε

/-- Selection of one light set per `e ∈ X^{(1)}`, forming `B_1` (Algorithm 3 Lines 4–6,
`main.tex:554-556`). -/
noncomputable def lightCover (G : WeightedSetSystem α) (ε : ℝ) : Finset (Finset α) := by
  classical
  exact (lightElements G ε).image fun e =>
    if h : (neighborhood (lightSets G ε) e).Nonempty then h.choose else ∅

/-- Reduced weighted set system `G' = (X^{(2)}, S^{(2)}, w)` (Algorithm 3 Line 7,
`main.tex:557`). -/
noncomputable def reducedSystem (G : WeightedSetSystem α) (ε : ℝ) : WeightedSetSystem α where
  ground := heavyElements G ε
  sets := mediumSets G ε
  weight := G.weight

/-- Full **Algorithm 3 (`Modified-ParaMinSC-SNC`, `main.tex:544-560`)** with canonical layered
MIS (`paraMinSC`), returning `B = B_1 ∪ B_2`. -/
noncomputable def modifiedParaMinSC (G : WeightedSetSystem α) (τ : ℕ) (ε : ℝ) :
    PMF (Finset (Finset α)) :=
  (paraMinSC (reducedSystem G ε) τ ε G.ground.card).map fun B₂ => lightCover G ε ∪ B₂

/-- Full **Algorithm 3 (`Modified-ParaMinSC-SNC`, `main.tex:544-560`)** instantiated end-to-end
with parallel Luby MIS (`paraMinSCLuby`), returning `B = B_1 ∪ B_2`. -/
noncomputable def modifiedParaMinSCLuby (G : WeightedSetSystem α) (τ : ℕ) (ε : ℝ) :
    PMF (Finset (Finset α)) :=
  (paraMinSCLuby (reducedSystem G ε) τ ε G.ground.card).map fun B₂ => lightCover G ε ∪ B₂

/-- Total synchronous parallel round count of Algorithm 3 instantiated with parallel Luby MIS
(`main.tex:590`): `3` rounds for preprocessing/union, forward-phase rounds on `G'`, and for each
deletion epoch `k ∈ {0, ..., L' - 1}`, `(L' - k) * lubyMISRounds 4 n` rounds for layered MIS, `1`
round for base-group selection, and `deleteRounds τ n` rounds for the deletion loop. -/
noncomputable def algo3TotalRoundsLuby (G : WeightedSetSystem α) (τ : ℕ) (ε : ℝ) : ℕ :=
  let G' := reducedSystem G ε
  let L' := layerDepth G'.toSetSystem τ
  let n := G.ground.card
  3 + (runForward G' τ ε).totalRounds +
    ∑ k ∈ Finset.range L', ((L' - k) * lubyMISRounds 4 n + 1 + deleteRounds τ n)

/-- Maximum parallel machine count across all phases of Algorithm 3 (`main.tex:590`):
`max (m + n) (n * (m + 1) ^ τ)`, matching `O(n m^τ)` machines. -/
def algo3MachineWidth (G : WeightedSetSystem α) (τ : ℕ) : ℕ :=
  max (G.sets.card + G.ground.card) (G.ground.card * (G.sets.card + 1) ^ τ)

end Algorithm3Defs

section ReductionLemmas

variable {α : Type*} [DecidableEq α]

/-- Nonnegativity of `elemMinWeight` under nonnegative weights. -/
theorem elemMinWeight_nonneg {G : WeightedSetSystem α}
    (hw : ∀ S ∈ G.sets, 0 ≤ G.weight S) (e : α) :
    0 ≤ elemMinWeight G e := by
  unfold elemMinWeight
  split_ifs with h
  · rw [Finset.le_inf'_iff]
    intro S hS
    exact hw S (neighborhood_subset G.sets e hS)
  · exact le_rfl

/-- Nonnegativity of `thresholdBeta` under nonnegative weights. -/
theorem thresholdBeta_nonneg {G : WeightedSetSystem α}
    (hw : ∀ S ∈ G.sets, 0 ≤ G.weight S) :
    0 ≤ thresholdBeta G := by
  unfold thresholdBeta
  split_ifs with h
  · obtain ⟨e, he⟩ := h
    exact (elemMinWeight_nonneg hw e).trans (Finset.le_sup' (elemMinWeight G) he)
  · exact le_rfl

/-- `β ≤ G.optCoverWeight` (`main.tex:575`). -/
theorem thresholdBeta_le_optCoverWeight {G : WeightedSetSystem α}
    (hcov : G.Coverable) (hw : ∀ S ∈ G.sets, 0 ≤ G.weight S) :
    thresholdBeta G ≤ G.optCoverWeight := by
  obtain ⟨Bopt, hBoptCov, hBoptEq⟩ := G.exists_optimal_cover hcov
  rw [← hBoptEq]
  unfold thresholdBeta
  split_ifs with hne
  · rw [Finset.sup'_le_iff]
    intro e he
    obtain ⟨S, hSBopt, heS⟩ := (G.toSetSystem.isCover_iff Bopt).mp hBoptCov |>.2 e he
    have hSG : S ∈ G.sets := hBoptCov.subset hSBopt
    have hSN : S ∈ neighborhood G.sets e := mem_neighborhood_iff.mpr ⟨hSG, heS⟩
    have hneN : (neighborhood G.sets e).Nonempty := ⟨S, hSN⟩
    unfold elemMinWeight
    simp only [hneN, ↓reduceDIte]
    calc (neighborhood G.sets e).inf' hneN G.weight
        ≤ G.weight S := Finset.inf'_le G.weight hSN
      _ ≤ G.coverWeight Bopt := by
          rw [G.coverWeight_eq_sum]
          exact Finset.single_le_sum (fun T hT => hw T (hBoptCov.subset hT)) hSBopt
  · exact G.coverWeight_nonneg fun S hS => hw S (hBoptCov.subset hS)

/-- `G.optCoverWeight ≤ n * β` (`main.tex:567`). -/
theorem optCoverWeight_le_card_mul_beta {G : WeightedSetSystem α}
    (hcov : G.Coverable) (hw : ∀ S ∈ G.sets, 0 ≤ G.weight S) :
    G.optCoverWeight ≤ (G.ground.card : ℝ) * thresholdBeta G := by
  classical
  have hpick : ∀ e : G.ground, ∃ S ∈ neighborhood G.sets e.1, G.weight S = elemMinWeight G e.1 := by
    intro e
    obtain ⟨S₀, hS₀G, heS₀⟩ := mem_coverUnion_iff.mp (G.toSetSystem.coverable_iff.mp hcov e.2)
    have hne : (neighborhood G.sets e.1).Nonempty := ⟨S₀, mem_neighborhood_iff.mpr ⟨hS₀G, heS₀⟩⟩
    obtain ⟨S, hSN, hSeq⟩ := Finset.exists_mem_eq_inf' hne G.weight
    refine ⟨S, hSN, ?_⟩
    unfold elemMinWeight
    simp only [hne, ↓reduceDIte]
    exact hSeq.symm
  choose f hf using hpick
  let C : Finset (Finset α) := Finset.univ.image f
  have hCcov : G.IsCover C := by
    refine G.toSetSystem.isCover_of_subset_coverUnion ?_ ?_
    · intro S hS
      obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hS
      exact neighborhood_subset G.sets e.1 (hf e).1
    · intro e he
      exact mem_coverUnion_iff.mpr ⟨f ⟨e, he⟩,
        Finset.mem_image_of_mem f (Finset.mem_univ _), (mem_neighborhood_iff.mp (hf ⟨e, he⟩).1).2⟩
  have hsum : G.coverWeight C ≤ ∑ e : G.ground, G.weight (f e) := by
    rw [G.coverWeight_eq_sum]
    exact Finset.sum_image_le_of_nonneg fun S hS => by
      obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hS
      exact hw (f e) (neighborhood_subset G.sets e.1 (hf e).1)
  have hleBeta : ∀ e : G.ground, G.weight (f e) ≤ thresholdBeta G := by
    intro e
    rw [(hf e).2]
    have hne : G.ground.Nonempty := ⟨e.1, e.2⟩
    unfold thresholdBeta
    simp only [hne, ↓reduceDIte]
    exact Finset.le_sup' (elemMinWeight G) e.2
  calc G.optCoverWeight
      ≤ G.coverWeight C := G.optCoverWeight_le hCcov
    _ ≤ ∑ e : G.ground, G.weight (f e) := hsum
    _ ≤ ∑ _e : G.ground, thresholdBeta G := Finset.sum_le_sum fun e _ => hleBeta e
    _ = (G.ground.card : ℝ) * thresholdBeta G := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]

/-- Light sets are a subset of `G.sets`. -/
theorem lightSets_subset (G : WeightedSetSystem α) (ε : ℝ) : lightSets G ε ⊆ G.sets :=
  Finset.filter_subset _ _

/-- Medium sets are a subset of `G.sets`. -/
theorem mediumSets_subset (G : WeightedSetSystem α) (ε : ℝ) : mediumSets G ε ⊆ G.sets :=
  Finset.filter_subset _ _

/-- Heavy elements are a subset of `G.ground`. -/
theorem heavyElements_subset (G : WeightedSetSystem α) (ε : ℝ) : heavyElements G ε ⊆ G.ground :=
  Finset.sdiff_subset

/-- Every set in `lightCover G ε` belongs to `lightSets G ε` (and hence to `G.sets`). -/
theorem lightCover_subset_lightSets (G : WeightedSetSystem α) (ε : ℝ) :
    lightCover G ε ⊆ lightSets G ε := by
  classical
  intro S hS
  unfold lightCover at hS
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hS
  have heU : e ∈ coverUnion (lightSets G ε) := (Finset.mem_inter.mp he).1
  obtain ⟨T, hTL, heT⟩ := mem_coverUnion_iff.mp heU
  have hne : (neighborhood (lightSets G ε) e).Nonempty := ⟨T, mem_neighborhood_iff.mpr ⟨hTL, heT⟩⟩
  simp only [hne, ↓reduceDIte]
  exact neighborhood_subset (lightSets G ε) e hne.choose_spec

/-- `lightCover G ε` covers all elements of `lightElements G ε`. -/
theorem lightElements_subset_coverUnion_lightCover (G : WeightedSetSystem α) (ε : ℝ) :
    lightElements G ε ⊆ coverUnion (lightCover G ε) := by
  classical
  intro e he
  have heU : e ∈ coverUnion (lightSets G ε) := (Finset.mem_inter.mp he).1
  obtain ⟨T, hTL, heT⟩ := mem_coverUnion_iff.mp heU
  have hne : (neighborhood (lightSets G ε) e).Nonempty := ⟨T, mem_neighborhood_iff.mpr ⟨hTL, heT⟩⟩
  refine mem_coverUnion_iff.mpr ⟨hne.choose, ?_, (mem_neighborhood_iff.mp hne.choose_spec).2⟩
  unfold lightCover
  refine Finset.mem_image.mpr ⟨e, he, ?_⟩
  simp only [hne, ↓reduceDIte]

/-- **Equation (`eq0003-02`, `main.tex:574-576`)**: `w(B_1) ≤ ε * G.optCoverWeight`. -/
theorem lightCover_weight_le {G : WeightedSetSystem α} {ε : ℝ}
    (hcov : G.Coverable) (hε0 : 0 < ε) (hw : ∀ S ∈ G.sets, 0 ≤ G.weight S) :
    G.coverWeight (lightCover G ε) ≤ ε * G.optCoverWeight := by
  have hβ0 : 0 ≤ thresholdBeta G := thresholdBeta_nonneg hw
  have hβopt : thresholdBeta G ≤ G.optCoverWeight := thresholdBeta_le_optCoverWeight hcov hw
  by_cases hGne : G.ground.Nonempty
  · have hnPos : (0 : ℝ) < (G.ground.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr hGne
    have hcardLe : ((lightCover G ε).card : ℝ) ≤ (G.ground.card : ℝ) := by
      have h1 : (lightCover G ε).card ≤ (lightElements G ε).card := Finset.card_image_le
      have h2 : (lightElements G ε).card ≤ G.ground.card :=
        Finset.card_le_card Finset.inter_subset_right
      exact_mod_cast h1.trans h2
    have hwtBound : ∀ S ∈ lightCover G ε,
        G.weight S ≤ thresholdBeta G * ε / (G.ground.card : ℝ) := by
      intro S hS
      have hSL := lightCover_subset_lightSets G ε hS
      unfold lightSets at hSL
      exact (Finset.mem_filter.mp hSL).2.2.le
    calc G.coverWeight (lightCover G ε)
        = ∑ S ∈ lightCover G ε, G.weight S := G.coverWeight_eq_sum _
      _ ≤ ∑ _S ∈ lightCover G ε, thresholdBeta G * ε / (G.ground.card : ℝ) :=
          Finset.sum_le_sum hwtBound
      _ = ((lightCover G ε).card : ℝ) * (thresholdBeta G * ε / (G.ground.card : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (G.ground.card : ℝ) * (thresholdBeta G * ε / (G.ground.card : ℝ)) :=
          mul_le_mul_of_nonneg_right hcardLe (by positivity)
      _ = ε * thresholdBeta G := by field_simp
      _ ≤ ε * G.optCoverWeight := mul_le_mul_of_nonneg_left hβopt hε0.le
  · rw [Finset.not_nonempty_iff_eq_empty] at hGne
    have hLE : lightElements G ε = ∅ := by simp [lightElements, hGne]
    have hLC : lightCover G ε = ∅ := by simp [lightCover, hLE]
    rw [hLC, G.coverWeight_empty]
    exact mul_nonneg hε0.le (hβ0.trans hβopt)

/-- **Equation (`eq0003-01`, `main.tex:569-572`)**: `B* ∩ S^{(2)}` is a feasible cover of
`reducedSystem G ε`, so `reducedSystem G ε` is coverable and
`(reducedSystem G ε).optCoverWeight ≤ G.optCoverWeight`. -/
theorem reducedSystem_coverable_and_opt_le {G : WeightedSetSystem α} {ε : ℝ}
    (hcov : G.Coverable) (hw : ∀ S ∈ G.sets, 0 ≤ G.weight S) :
    (reducedSystem G ε).Coverable ∧ (reducedSystem G ε).optCoverWeight ≤ G.optCoverWeight := by
  classical
  obtain ⟨Bopt, hBoptCov, hBoptEq⟩ := G.exists_optimal_cover hcov
  have hoptLe : G.optCoverWeight ≤ (G.ground.card : ℝ) * thresholdBeta G :=
    optCoverWeight_le_card_mul_beta hcov hw
  let B₂opt := Bopt ∩ mediumSets G ε
  have hB₂cov : (reducedSystem G ε).IsCover B₂opt := by
    refine (reducedSystem G ε).toSetSystem.isCover_of_subset_coverUnion
      Finset.inter_subset_right ?_
    intro e he
    obtain ⟨heG, heNotL⟩ := Finset.mem_sdiff.mp he
    obtain ⟨S, hSBopt, heS⟩ := (G.toSetSystem.isCover_iff Bopt).mp hBoptCov |>.2 e heG
    have hSG : S ∈ G.sets := hBoptCov.subset hSBopt
    have hwS0 : 0 ≤ G.weight S := hw S hSG
    have hwSlo : thresholdBeta G * ε / (G.ground.card : ℝ) ≤ G.weight S := by
      by_contra hlt
      push Not at hlt
      have hSL : S ∈ lightSets G ε := by
        unfold lightSets
        exact Finset.mem_filter.mpr ⟨hSG, hwS0, hlt⟩
      exact heNotL (Finset.mem_inter.mpr ⟨mem_coverUnion_iff.mpr ⟨S, hSL, heS⟩, heG⟩)
    have hwShi : G.weight S ≤ (G.ground.card : ℝ) * thresholdBeta G := by
      have h1 : G.weight S ≤ G.coverWeight Bopt := by
        rw [G.coverWeight_eq_sum]
        exact Finset.single_le_sum (fun T hT => hw T (hBoptCov.subset hT)) hSBopt
      linarith [hBoptEq, hoptLe]
    have hSM : S ∈ mediumSets G ε := by
      unfold mediumSets
      exact Finset.mem_filter.mpr ⟨hSG, hwSlo, hwShi⟩
    exact mem_coverUnion_iff.mpr ⟨S, Finset.mem_inter.mpr ⟨hSBopt, hSM⟩, heS⟩
  refine ⟨(reducedSystem G ε).toSetSystem.coverable_iff_exists_isCover.mpr ⟨B₂opt, hB₂cov⟩, ?_⟩
  calc (reducedSystem G ε).optCoverWeight
      ≤ (reducedSystem G ε).coverWeight B₂opt := (reducedSystem G ε).optCoverWeight_le hB₂cov
    _ = G.coverWeight B₂opt := by
        rw [(reducedSystem G ε).coverWeight_eq_sum, G.coverWeight_eq_sum]
        rfl
    _ ≤ G.coverWeight Bopt :=
        G.coverWeight_mono Finset.inter_subset_left fun S hS => hw S (hBoptCov.subset hS)
    _ = G.optCoverWeight := hBoptEq

/-- `reducedSystem G ε` inherits the `τ`-SNC property from `G`. -/
theorem reducedSystem_hasTauSNC {G : WeightedSetSystem α} {τ : ℕ} {ε : ℝ}
    (hsnc : G.HasTauSNC τ) : (reducedSystem G ε).HasTauSNC τ :=
  hsnc.subinstance (heavyElements_subset G ε) (mediumSets_subset G ε)

/-- `reducedSystem G ε` has layer depth at most that of `G`. -/
theorem reducedSystem_layerDepth_le {G : WeightedSetSystem α} {τ : ℕ} {ε : ℝ}
    (hsnc : G.HasTauSNC τ) :
    layerDepth (reducedSystem G ε).toSetSystem τ ≤ layerDepth G.toSetSystem τ :=
  layerDepth_subinstance_le (heavyElements_subset G ε) (mediumSets_subset G ε) hsnc

/-- Every set in `reducedSystem G ε` has either strictly positive weight (when `β > 0`) or zero
weight (when `β = 0`), matching the weight precondition of `paraMinSC` / `paraMinSCLuby`. -/
theorem reducedSystem_weights_pos_or_zero {G : WeightedSetSystem α} {ε : ℝ}
    (hε0 : 0 < ε) (hw : ∀ S ∈ G.sets, 0 ≤ G.weight S) :
    (∀ S ∈ (reducedSystem G ε).sets, 0 < (reducedSystem G ε).weight S) ∨
      (∀ S ∈ (reducedSystem G ε).sets, (reducedSystem G ε).weight S = 0) := by
  have hβ0 : 0 ≤ thresholdBeta G := thresholdBeta_nonneg hw
  by_cases hβpos : 0 < thresholdBeta G
  · left
    have hGne : G.ground.Nonempty := by
      by_contra hempty
      unfold thresholdBeta at hβpos
      simp only [hempty, ↓reduceDIte] at hβpos
      exact lt_irrefl 0 hβpos
    have hnPos : (0 : ℝ) < (G.ground.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hGne
    intro S hS
    change S ∈ mediumSets G ε at hS
    unfold mediumSets at hS
    have hlo := (Finset.mem_filter.mp hS).2.1
    have hpos : 0 < thresholdBeta G * ε / (G.ground.card : ℝ) := by positivity
    exact lt_of_lt_of_le hpos hlo
  · right
    have hβeq : thresholdBeta G = 0 := le_antisymm (not_lt.mp hβpos) hβ0
    intro S hS
    change S ∈ mediumSets G ε at hS
    unfold mediumSets at hS
    have hmem := Finset.mem_filter.mp hS
    have hw0 : 0 ≤ G.weight S := hw S hmem.1
    have hhi : G.weight S ≤ 0 := by simpa [hβeq] using hmem.2.2
    exact le_antisymm hhi hw0

/-- Combining a feasible cover `B₂` of `reducedSystem G ε` with `lightCover G ε` yields a feasible
cover of `G`. -/
theorem isCover_lightCover_union {G : WeightedSetSystem α} {ε : ℝ} {B₂ : Finset (Finset α)}
    (hB₂ : (reducedSystem G ε).IsCover B₂) :
    G.IsCover (lightCover G ε ∪ B₂) := by
  refine G.toSetSystem.isCover_of_subset_coverUnion
    (Finset.union_subset ((lightCover_subset_lightSets G ε).trans (lightSets_subset G ε))
      (hB₂.subset.trans (mediumSets_subset G ε))) ?_
  intro e he
  rw [coverUnion_union, Finset.mem_union]
  by_cases heL : e ∈ lightElements G ε
  · exact Or.inl (lightElements_subset_coverUnion_lightCover G ε heL)
  · exact Or.inr (hB₂.ground_subset (Finset.mem_sdiff.mpr ⟨he, heL⟩))

/-- Primal-dual approximation algebra (`eq1117`, `main.tex:578-587`): if `B₂` is a subcollection
of the forward cover of `G' = reducedSystem G ε` covering every frontier element `e ∈ F^k` at
most `τ` times, then `w(B₁ ∪ B₂) ≤ (1 + 3 ε) τ · OPT`. -/
theorem weight_bound_of_good_B2 {G : WeightedSetSystem α} {τ : ℕ} {ε : ℝ}
    (hcov : G.Coverable) (hsnc : G.HasTauSNC τ) (hε0 : 0 < ε) (hεhalf : ε < 1 / 2)
    (hw : ∀ S ∈ G.sets, 0 ≤ G.weight S) {B₂ : Finset (Finset α)}
    (hB₂pick : B₂ ⊆ (runForward (reducedSystem G ε) τ ε).finalState.picked)
    (hB₂freq : ∀ k : Fin (runForward (reducedSystem G ε) τ ε).frontiers.length,
      ∀ e ∈ (runForward (reducedSystem G ε) τ ε).frontiers[k], (neighborhood B₂ e).card ≤ τ) :
    G.coverWeight (lightCover G ε ∪ B₂) ≤ (1 + 3 * ε) * (τ : ℝ) * G.optCoverWeight := by
  set G' := reducedSystem G ε
  set tr := runForward G' τ ε
  set y := tr.finalState.dual
  have hε1 : ε < 1 := by linarith
  obtain ⟨hcov', hopt'⟩ := reducedSystem_coverable_and_opt_le (ε := ε) hcov hw
  have hsnc' : G'.HasTauSNC τ := reducedSystem_hasTauSNC hsnc
  have hw' := reducedSystem_weights_pos_or_zero hε0 hw
  have hfs := forward_spec hcov' hsnc' hε0 hε1 hw'
  obtain ⟨hfinInv, _, hlenF, _, _, _, hdualFeas, hpickedBounds, _, hdualSupp, _⟩ := hfs
  have h1mε : 0 < 1 - ε := by linarith
  -- Double-counting identity: `∑_{S ∈ B₂} ∑_{e ∈ S ∩ X'} y(e) = ∑_{e ∈ X'} |N_{B₂}(e)| y(e)`
  have hdouble : ∑ S ∈ B₂, ∑ e ∈ S ∩ G'.ground, y e =
      ∑ e ∈ G'.ground, ((neighborhood B₂ e).card : ℝ) * y e := by
    classical
    have h1 : ∀ S ∈ B₂, ∑ e ∈ S ∩ G'.ground, y e =
        ∑ e ∈ G'.ground, if e ∈ S then y e else 0 := by
      intro S _
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext e
      simp [Finset.mem_inter, Finset.mem_filter, and_comm]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    congr 2
    apply congrArg Finset.card
    ext S
    simp [mem_neighborhood_iff]
  have hB₂sum : (1 - ε) * G.coverWeight B₂ ≤ (τ : ℝ) * G.optCoverWeight := by
    have hstep1 : (1 - ε) * G.coverWeight B₂ ≤ ∑ S ∈ B₂, ∑ e ∈ S ∩ G'.ground, y e := by
      rw [G.coverWeight_eq_sum, Finset.mul_sum]
      exact Finset.sum_le_sum fun S hS => (hpickedBounds S (hB₂pick hS)).1
    have hstep2 : ∑ e ∈ G'.ground, ((neighborhood B₂ e).card : ℝ) * y e ≤
        (τ : ℝ) * ∑ e ∈ G'.ground, y e := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun e he => ?_
      have hy0 : 0 ≤ y e := (G'.isDualFeasible_iff y).mp hdualFeas |>.1 e he
      rcases eq_or_lt_of_le hy0 with hyEq | hyPos
      · rw [← hyEq, mul_zero, mul_zero]
      · obtain ⟨k, heFk⟩ := hdualSupp e he hyPos
        have hkF : k.1 < tr.frontiers.length := hlenF.symm ▸ k.2
        have hfreq : (neighborhood B₂ e).card ≤ τ := hB₂freq ⟨k.1, hkF⟩ e heFk
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hfreq) hyPos.le
    have hweak : ∑ e ∈ G'.ground, y e ≤ G'.optCoverWeight :=
      G'.dual_sum_le_optCoverWeight hcov' hdualFeas
    have hstep3 : (τ : ℝ) * ∑ e ∈ G'.ground, y e ≤ (τ : ℝ) * G.optCoverWeight :=
      mul_le_mul_of_nonneg_left (hweak.trans hopt') (Nat.cast_nonneg τ)
    linarith [hstep1, hdouble, hstep2, hstep3]
  have hB₂wt : G.coverWeight B₂ ≤ (τ : ℝ) / (1 - ε) * G.optCoverWeight := by
    rw [div_mul_eq_mul_div, le_div_iff₀ h1mε]
    linarith
  have hB₁wt : G.coverWeight (lightCover G ε) ≤ ε * G.optCoverWeight :=
    lightCover_weight_le hcov hε0 hw
  have hB₂subG : B₂ ⊆ G.sets :=
    hB₂pick.trans (hfinInv.picked_subset.trans (mediumSets_subset G ε))
  have hunionWt : G.coverWeight (lightCover G ε ∪ B₂) ≤
      G.coverWeight (lightCover G ε) + G.coverWeight B₂ :=
    G.coverWeight_union_le fun S hS => by
      rcases Finset.mem_union.mp hS with h1 | h2
      · exact hw S (lightSets_subset G ε (lightCover_subset_lightSets G ε h1))
      · exact hw S (hB₂subG h2)
  -- Handle `G.ground = ∅` separately so `1 ≤ τ` follows automatically when `G.ground.Nonempty`
  by_cases hGne : G.ground.Nonempty
  · have hτpos : 1 ≤ τ := hsnc.pos_of_coverable hcov hGne
    have hτr : (1 : ℝ) ≤ (τ : ℝ) := by exact_mod_cast hτpos
    have hopt0 : 0 ≤ G.optCoverWeight :=
      (thresholdBeta_nonneg hw).trans (thresholdBeta_le_optCoverWeight hcov hw)
    have hfactor : ε + (τ : ℝ) / (1 - ε) ≤ (1 + 3 * ε) * (τ : ℝ) := by
      have h1 : (ε + (τ : ℝ) / (1 - ε)) * (1 - ε) = ε * (1 - ε) + (τ : ℝ) := by
        field_simp
      have h2 : ε * (1 - ε) + (τ : ℝ) ≤ (1 + 3 * ε) * (τ : ℝ) * (1 - ε) := by
        have hdiff : (1 + 3 * ε) * (τ : ℝ) * (1 - ε) - (ε * (1 - ε) + (τ : ℝ)) =
            ((τ : ℝ) - 1) * ε * (2 - 3 * ε) + ε * (1 - 2 * ε) := by ring
        have ht1 : 0 ≤ ((τ : ℝ) - 1) * ε * (2 - 3 * ε) := by
          have : 0 ≤ (τ : ℝ) - 1 := by linarith
          have : 0 ≤ 2 - 3 * ε := by linarith
          positivity
        have ht2 : 0 ≤ ε * (1 - 2 * ε) := by
          have : 0 ≤ 1 - 2 * ε := by linarith
          positivity
        linarith
      exact (le_div_iff₀ h1mε).mpr (h1.symm ▸ h2) |>.trans_eq (by field_simp)
    have hsum : G.coverWeight (lightCover G ε) + G.coverWeight B₂ ≤
        (ε + (τ : ℝ) / (1 - ε)) * G.optCoverWeight := by
      linarith
    exact hunionWt.trans (hsum.trans (mul_le_mul_of_nonneg_right hfactor hopt0))
  · rw [Finset.not_nonempty_iff_eq_empty] at hGne
    have hopt0 : G.optCoverWeight = 0 := by
      have hle : G.optCoverWeight ≤ 0 := by
        have hcovEmpty : G.IsCover ∅ :=
          G.toSetSystem.isCover_of_subset_coverUnion (Finset.empty_subset _) (by simp [hGne])
        exact (G.optCoverWeight_le hcovEmpty).trans_eq G.coverWeight_empty
      exact le_antisymm hle
        ((thresholdBeta_nonneg hw).trans (thresholdBeta_le_optCoverWeight hcov hw))
    have hB₁0 : G.coverWeight (lightCover G ε) ≤ 0 := by simpa [hopt0] using hB₁wt
    have hB₂0 : G.coverWeight B₂ ≤ 0 := by simpa [hopt0] using hB₂wt
    rw [hopt0, mul_zero]
    linarith

end ReductionLemmas

section MainTheorem

variable {α : Type*} [DecidableEq α]

/-- **Theorem 3.4 (`thm2`, `main.tex:563-588`, canonical-MIS version)**: for any coverable `τ`-SNC
weighted set system with nonnegative weights, `1 ≤ |G.ground|`, and `0 < ε < 1/2`, every output
`B` in the support of `modifiedParaMinSC G τ ε` is a feasible set cover of `G`, and
`Pr(w(B) ≤ (1 + 3 ε) τ · OPT) ≥ 1 - 1 / n`. -/
theorem theorem_thm2_approx_ratio {G : WeightedSetSystem α} {τ : ℕ} {ε : ℝ}
    (hcov : G.Coverable) (hsnc : G.HasTauSNC τ) (hε0 : 0 < ε) (hεhalf : ε < 1 / 2)
    (hw : ∀ S ∈ G.sets, 0 ≤ G.weight S) (hn : 1 ≤ G.ground.card) :
    (∀ B ∈ (modifiedParaMinSC G τ ε).support, G.IsCover B) ∧
    1 - 1 / (G.ground.card : ℝ) ≤
      ((modifiedParaMinSC G τ ε).toOuterMeasure
        {B | G.IsCover B ∧ G.coverWeight B ≤ (1 + 3 * ε) * (τ : ℝ) * G.optCoverWeight}).toReal := by
  set G' := reducedSystem G ε
  have hε1 : ε < 1 := by linarith
  obtain ⟨hcov', _⟩ := reducedSystem_coverable_and_opt_le (ε := ε) hcov hw
  have hsnc' : G'.HasTauSNC τ := reducedSystem_hasTauSNC hsnc
  have hw' := reducedSystem_weights_pos_or_zero hε0 hw
  have hG'card : G'.ground.card ≤ G.ground.card := Finset.card_le_card (heavyElements_subset G ε)
  refine ⟨?_, ?_⟩
  · intro B hB
    unfold modifiedParaMinSC at hB
    rw [PMF.mem_support_map_iff] at hB
    obtain ⟨B₂, hB₂supp, rfl⟩ := hB
    exact isCover_lightCover_union (lemma_lem1105_isCover hcov' hsnc' hε0 hε1 hw' hB₂supp).1
  · have hprimal := lemma_lem11_primal_slackness hcov' hsnc' hε0 hε1 hw' hn hG'card
    refine hprimal.trans ?_
    unfold modifiedParaMinSC
    rw [PMF.toOuterMeasure_map_apply]
    refine ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) ?_
    rw [Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator,
      Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator]
    refine tsum_le_tsum fun B₂ => ?_
    by_cases hsupp : B₂ ∈ (paraMinSC G' τ ε G.ground.card).support
    · by_cases hfreq : ∀ k : Fin (runForward G' τ ε).frontiers.length,
          ∀ e ∈ (runForward G' τ ε).frontiers[k], (neighborhood B₂ e).card ≤ τ
      · obtain ⟨hB₂cov, hB₂pick⟩ := lemma_lem1105_isCover hcov' hsnc' hε0 hε1 hw' hsupp
        have hgood : G.IsCover (lightCover G ε ∪ B₂) ∧
            G.coverWeight (lightCover G ε ∪ B₂) ≤ (1 + 3 * ε) * (τ : ℝ) * G.optCoverWeight :=
          ⟨isCover_lightCover_union hB₂cov,
            weight_bound_of_good_B2 hcov hsnc hε0 hεhalf hw hB₂pick hfreq⟩
        have hm1 : B₂ ∈ {A' | ∀ k : Fin (runForward G' τ ε).frontiers.length,
            ∀ e ∈ (runForward G' τ ε).frontiers[k], (neighborhood A' e).card ≤ τ} := hfreq
        have hm2 : B₂ ∈ (fun B₂ => lightCover G ε ∪ B₂) ⁻¹'
            {B | G.IsCover B ∧ G.coverWeight B ≤ (1 + 3 * ε) * (τ : ℝ) * G.optCoverWeight} := hgood
        rw [Set.indicator_of_mem hm1, Set.indicator_of_mem hm2]
      · have hm1 : B₂ ∉ {A' | ∀ k : Fin (runForward G' τ ε).frontiers.length,
            ∀ e ∈ (runForward G' τ ε).frontiers[k], (neighborhood A' e).card ≤ τ} := hfreq
        rw [Set.indicator_of_notMem hm1, mul_zero]
        exact zero_le
    · rw [PMF.mem_support_iff, not_not] at hsupp
      have h0 : paraMinSC (reducedSystem G ε) τ ε G.ground.card B₂ = 0 := hsupp
      rw [h0, zero_mul, zero_mul]

/-- **Theorem 3.4 (`thm2`, `main.tex:563-591`, end-to-end parallel Luby MIS)**: with
`Cslib.Algorithms.Lean.LubyMIS` instantiating the parallel MIS subroutine (`0` external axioms),
`modifiedParaMinSCLuby G τ ε` returns a feasible set cover `B` of weight at most
`(1 + 3 ε) τ · OPT` with probability at least `1 - 1 / n`. -/
theorem theorem_thm2_end_to_end_luby {G : WeightedSetSystem α} {τ : ℕ} {ε : ℝ}
    (hcov : G.Coverable) (hsnc : G.HasTauSNC τ) (hε0 : 0 < ε) (hεhalf : ε < 1 / 2)
    (hw : ∀ S ∈ G.sets, 0 ≤ G.weight S) (hn : 1 ≤ G.ground.card) :
    1 - 1 / (G.ground.card : ℝ) ≤
      ((modifiedParaMinSCLuby G τ ε).toOuterMeasure
        {B | G.IsCover B ∧ G.coverWeight B ≤ (1 + 3 * ε) * (τ : ℝ) * G.optCoverWeight}).toReal := by
  set G' := reducedSystem G ε
  have hε1 : ε < 1 := by linarith
  obtain ⟨hcov', _⟩ := reducedSystem_coverable_and_opt_le (ε := ε) hcov hw
  have hsnc' : G'.HasTauSNC τ := reducedSystem_hasTauSNC hsnc
  have hw' := reducedSystem_weights_pos_or_zero hε0 hw
  have hG'card : G'.ground.card ≤ G.ground.card := Finset.card_le_card (heavyElements_subset G ε)
  have hspec := paraMinSCLuby_spec hcov' hsnc' hε0 hε1 hw' hn hG'card
  refine hspec.trans ?_
  unfold modifiedParaMinSCLuby
  rw [PMF.toOuterMeasure_map_apply]
  refine ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) ?_
  refine MeasureTheory.OuterMeasure.mono _ fun B₂ ⟨hB₂cov, hB₂pick, hB₂freq⟩ => ?_
  exact ⟨isCover_lightCover_union hB₂cov,
    weight_bound_of_good_B2 hcov hsnc hε0 hεhalf hw hB₂pick hB₂freq⟩

/-- **Theorem 3.4 (`thm2`, `main.tex:564, 590`, parallel round & machine complexity)**:
* Forward phase on `G'` takes at most `L * (log_{1+ε}(n³ / ε²) + 1)` rounds on `m + n` machines.
* End-to-end Algorithm 3 with Luby MIS takes at most
  `3 + L * (log_{1+ε}(n³ / ε²) + 1) + L² * (6 ⌈log₂ n⌉ + 1) + L * (4 τ³ 2^τ log₂ n + 2)` rounds
  (`O(L log_{1+ε}(n³ / ε²) + 4 τ³ 2^τ L² log n)`).
* Parallel machine width `algo3MachineWidth G τ` satisfies `≤ 2^τ * n * m^τ` for `1 ≤ τ, m, n`
  (and `≤ max (m + n) (n * (m + 1)^τ)` unconditionally), matching `O(n m^τ)` machines. -/
theorem theorem_thm2_rounds_and_machines {G : WeightedSetSystem α} {τ : ℕ} {ε : ℝ}
    (hcov : G.Coverable) (hsnc : G.HasTauSNC τ) (hε0 : 0 < ε) (hεhalf : ε < 1 / 2)
    (hw : ∀ S ∈ G.sets, 0 ≤ G.weight S) (hn : 1 ≤ G.ground.card) :
    let L := layerDepth G.toSetSystem τ
    let n := G.ground.card
    let m := G.sets.card
    (((runForward (reducedSystem G ε) τ ε).totalRounds : ℝ) ≤
      (L : ℝ) * (Real.logb (1 + ε) ((n : ℝ) ^ 3 / ε ^ 2) + 1)) ∧
    ((algo3TotalRoundsLuby G τ ε : ℝ) ≤
      3 + (L : ℝ) * (Real.logb (1 + ε) ((n : ℝ) ^ 3 / ε ^ 2) + 1) +
        (L : ℝ) ^ 2 * (6 * (Nat.clog 2 n : ℝ) + 1) +
        (L : ℝ) * (4 * (τ : ℝ) ^ 3 * (2 : ℝ) ^ τ * Real.logb 2 n + 2)) ∧
    (1 ≤ m → algo3MachineWidth G τ ≤ 2 ^ (τ + 1) * n * m ^ τ) := by
  set G' := reducedSystem G ε
  set L := layerDepth G.toSetSystem τ
  set L' := layerDepth G'.toSetSystem τ
  set n := G.ground.card
  set m := G.sets.card
  have hε1 : ε < 1 := by linarith
  obtain ⟨hcov', _⟩ := reducedSystem_coverable_and_opt_le (ε := ε) hcov hw
  have hsnc' : G'.HasTauSNC τ := reducedSystem_hasTauSNC hsnc
  have hL'leL : L' ≤ L := reducedSystem_layerDepth_le hsnc
  have hG'card : G'.ground.card ≤ n := Finset.card_le_card (heavyElements_subset G ε)
  have hlogPos : 0 ≤ Real.logb (1 + ε) ((n : ℝ) ^ 3 / ε ^ 2) := by
    refine Real.logb_nonneg (by linarith) ?_
    rw [one_le_div (by positivity)]
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hεsq : ε ^ 2 ≤ 1 := by nlinarith
    have hn3 : (1 : ℝ) ≤ (n : ℝ) ^ 3 := one_le_pow₀ hn1
    linarith
  have hfwd : ((runForward G' τ ε).totalRounds : ℝ) ≤
      (L : ℝ) * (Real.logb (1 + ε) ((n : ℝ) ^ 3 / ε ^ 2) + 1) := by
    by_cases hβpos : 0 < thresholdBeta G
    · have hwMinPos : 0 < thresholdBeta G * ε / (n : ℝ) := by positivity
      have hwLo : ∀ S ∈ G'.sets, thresholdBeta G * ε / (n : ℝ) ≤ G'.weight S := fun S hS => by
        change S ∈ mediumSets G ε at hS
        unfold mediumSets at hS
        exact (Finset.mem_filter.mp hS).2.1
      have hwHi : ∀ S ∈ G'.sets, G'.weight S ≤ (n : ℝ) * thresholdBeta G := fun S hS => by
        change S ∈ mediumSets G ε at hS
        unfold mediumSets at hS
        exact (Finset.mem_filter.mp hS).2.2
      have htot := forward_totalRounds_le (τ := τ) hcov' hsnc' hε0 hε1 hwMinPos hwLo hwHi
      have hargLe : (G'.ground.card : ℝ) * ((n : ℝ) * thresholdBeta G) /
          (ε * (thresholdBeta G * ε / (n : ℝ))) ≤ (n : ℝ) ^ 3 / ε ^ 2 := by
        have hnPos : (0 : ℝ) < (n : ℝ) := by positivity
        have hG'r : (G'.ground.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hG'card
        have hsimp : (G'.ground.card : ℝ) * ((n : ℝ) * thresholdBeta G) /
            (ε * (thresholdBeta G * ε / (n : ℝ))) =
            (G'.ground.card : ℝ) * (n : ℝ) ^ 2 / ε ^ 2 := by field_simp
        rw [hsimp]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        nlinarith [sq_nonneg (n : ℝ)]
      have hlogLe : Real.logb (1 + ε) ((G'.ground.card : ℝ) * ((n : ℝ) * thresholdBeta G) /
          (ε * (thresholdBeta G * ε / (n : ℝ)))) ≤
          Real.logb (1 + ε) ((n : ℝ) ^ 3 / ε ^ 2) := by
        by_cases hG'0 : G'.ground.card = 0
        · simp only [hG'0, Nat.cast_zero, zero_mul, zero_div, Real.logb_zero]
          exact hlogPos
        · have hG'pos : (0 : ℝ) < (G'.ground.card : ℝ) := by
            exact_mod_cast Nat.pos_of_ne_zero hG'0
          exact Real.logb_le_logb_of_le (by linarith) (by positivity) hargLe
      calc ((runForward G' τ ε).totalRounds : ℝ)
          ≤ (L' : ℝ) * (Real.logb (1 + ε) ((G'.ground.card : ℝ) * ((n : ℝ) * thresholdBeta G) /
              (ε * (thresholdBeta G * ε / (n : ℝ)))) + 1) := htot
        _ ≤ (L' : ℝ) * (Real.logb (1 + ε) ((n : ℝ) ^ 3 / ε ^ 2) + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg L')
        _ ≤ (L : ℝ) * (Real.logb (1 + ε) ((n : ℝ) ^ 3 / ε ^ 2) + 1) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hL'leL) (by linarith)
    · have hβ0 : thresholdBeta G = 0 :=
        le_antisymm (not_lt.mp hβpos) (thresholdBeta_nonneg hw)
      have hw0 : ∀ S ∈ G'.sets, G'.weight S = 0 := by
        intro S hS
        change S ∈ mediumSets G ε at hS
        unfold mediumSets at hS
        have hmem := Finset.mem_filter.mp hS
        change G.weight S = 0
        exact le_antisymm (by simpa [hβ0] using hmem.2.2) (hw S hmem.1)
      have htot0 : (runForward G' τ ε).totalRounds ≤ L' :=
        forward_totalRounds_le_zero_weights hcov' hsnc' hε0 hε1 hw0
      have h1 : ((runForward G' τ ε).totalRounds : ℝ) ≤ (L : ℝ) := by
        exact_mod_cast htot0.trans hL'leL
      nlinarith [Nat.cast_nonneg (α := ℝ) L]
  refine ⟨hfwd, ?_, ?_⟩
  · -- Total rounds with Luby MIS
    have hdelSum : (∑ k ∈ Finset.range L',
          ((L' - k) * lubyMISRounds 4 n + 1 + deleteRounds τ n : ℕ) : ℝ) ≤
        (L : ℝ) ^ 2 * (6 * (Nat.clog 2 n : ℝ) + 1) +
          (L : ℝ) * (4 * (τ : ℝ) ^ 3 * (2 : ℝ) ^ τ * Real.logb 2 n + 2) := by
      have hterm : ∀ k ∈ Finset.range L',
          (((L' - k) * lubyMISRounds 4 n + 1 + deleteRounds τ n : ℕ) : ℝ) ≤
            (L : ℝ) * (6 * (Nat.clog 2 n : ℝ) + 1) +
              (4 * (τ : ℝ) ^ 3 * (2 : ℝ) ^ τ * Real.logb 2 n + 2) := by
        intro k _
        have hL'k : ((L' - k : ℕ) : ℝ) ≤ (L : ℝ) := by
          exact_mod_cast (Nat.sub_le L' k).trans hL'leL
        have hluby : (lubyMISRounds 4 n : ℝ) = 6 * (Nat.clog 2 n : ℝ) + 1 := by
          rw [lubyMISRounds_eq]
          push_cast
          ring
        have hdel := deleteRounds_le τ hn
        push_cast
        rw [hluby]
        nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.clog 2 n)]
      calc (∑ k ∈ Finset.range L',
              (((L' - k) * lubyMISRounds 4 n + 1 + deleteRounds τ n : ℕ) : ℝ))
          ≤ ∑ _k ∈ Finset.range L',
              ((L : ℝ) * (6 * (Nat.clog 2 n : ℝ) + 1) +
                (4 * (τ : ℝ) ^ 3 * (2 : ℝ) ^ τ * Real.logb 2 n + 2)) :=
            Finset.sum_le_sum hterm
        _ = (L' : ℝ) * ((L : ℝ) * (6 * (Nat.clog 2 n : ℝ) + 1) +
              (4 * (τ : ℝ) ^ 3 * (2 : ℝ) ^ τ * Real.logb 2 n + 2)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ (L : ℝ) * ((L : ℝ) * (6 * (Nat.clog 2 n : ℝ) + 1) +
              (4 * (τ : ℝ) ^ 3 * (2 : ℝ) ^ τ * Real.logb 2 n + 2)) := by
            have hlog2 : 0 ≤ Real.logb 2 n := Real.logb_nonneg one_lt_two (by exact_mod_cast hn)
            refine mul_le_mul_of_nonneg_right (by exact_mod_cast hL'leL) (by positivity)
        _ = (L : ℝ) ^ 2 * (6 * (Nat.clog 2 n : ℝ) + 1) +
              (L : ℝ) * (4 * (τ : ℝ) ^ 3 * (2 : ℝ) ^ τ * Real.logb 2 n + 2) := by ring
    unfold algo3TotalRoundsLuby
    dsimp only
    push_cast at hdelSum ⊢
    linarith [hfwd, hdelSum]
  · -- Machine width `≤ 2^(τ + 1) * n * m^τ` for `1 ≤ m`
    intro hm
    unfold algo3MachineWidth
    have hτpos : 1 ≤ τ := hsnc.pos_of_coverable hcov (Finset.card_pos.mp hn)
    have h1 : m + n ≤ 2 ^ (τ + 1) * n * m ^ τ := by
      have hmPow : m ≤ m ^ τ := Nat.le_self_pow (by omega) m
      have h2pow : 2 ≤ 2 ^ (τ + 1) := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (τ + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hmn1 : m ≤ n * m ^ τ := by
        calc m ≤ 1 * m ^ τ := by simpa using hmPow
          _ ≤ n * m ^ τ := Nat.mul_le_mul_right _ hn
      have hmn2 : n ≤ n * m ^ τ := Nat.le_mul_of_pos_right n (Nat.pow_pos hm)
      calc m + n ≤ n * m ^ τ + n * m ^ τ := Nat.add_le_add hmn1 hmn2
        _ = 2 * (n * m ^ τ) := by ring
        _ ≤ 2 ^ (τ + 1) * (n * m ^ τ) := Nat.mul_le_mul_right _ h2pow
        _ = 2 ^ (τ + 1) * n * m ^ τ := by ring
    have h2 : n * (m + 1) ^ τ ≤ 2 ^ (τ + 1) * n * m ^ τ := by
      have hm1 : m + 1 ≤ 2 * m := by omega
      have hpow : (m + 1) ^ τ ≤ 2 ^ τ * m ^ τ := by
        calc (m + 1) ^ τ ≤ (2 * m) ^ τ := Nat.pow_le_pow_left hm1 τ
          _ = 2 ^ τ * m ^ τ := Nat.mul_pow 2 m τ
      have h2le : 2 ^ τ ≤ 2 ^ (τ + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ τ)
      calc n * (m + 1) ^ τ ≤ n * (2 ^ τ * m ^ τ) := Nat.mul_le_mul_left n hpow
        _ = 2 ^ τ * (n * m ^ τ) := by ring
        _ ≤ 2 ^ (τ + 1) * (n * m ^ τ) := Nat.mul_le_mul_right _ h2le
        _ = 2 ^ (τ + 1) * n * m ^ τ := by ring
    exact max_le h1 h2

end MainTheorem

section JointNonVacuityWitnesses

/-- Unit-weight Figure 1 weighted set system (`10` ground points, `16` intervals, `τ = 1`). -/
def fig1WeightedSystem : WeightedSetSystem ℕ where
  ground := fig1System.ground
  sets := fig1System.sets
  weight _ := 1

/-- **Unconditional non-degenerate joint-hypothesis witness (`τ = 1`)**: `fig1WeightedSystem`
(10 elements, 16 sets, unit weights, `ε = 1 / 4`) jointly satisfies ALL hypotheses of Lemma 2.7
(`lemma_lem1_layerDecompAlg`), Lemma 3.1 (`lemma_lem1105_isCover`), Lemma 3.2
(`lemma_lem11_primal_slackness`, `lemma_lem11_dual_bounds`), Lemma 3.3
(`lemma_lem2_epochRounds_le`), and Theorem 3.4 (`theorem_thm2_end_to_end_luby`,
`theorem_thm2_rounds_and_machines`), with non-trivial cardinality (`n = 10`, `m = 16`) and
strictly positive optimum (`0 < opt`). -/
theorem nonvacuity_fig1_witness :
    fig1WeightedSystem.Coverable ∧
    fig1WeightedSystem.HasTauSNC 1 ∧
    (0 : ℝ) < 1 / 4 ∧ (1 / 4 : ℝ) < 1 / 2 ∧
    (∀ S ∈ fig1WeightedSystem.sets, (0 : ℝ) < fig1WeightedSystem.weight S) ∧
    fig1WeightedSystem.ground.card = 10 ∧
    2 ≤ fig1WeightedSystem.sets.card ∧
    0 < fig1WeightedSystem.optCoverWeight := by
  have hcov : fig1WeightedSystem.Coverable := fig1System_coverable
  have hsnc : fig1WeightedSystem.HasTauSNC 1 := fig1System_hasOneSNC
  have hwPos : ∀ S ∈ fig1WeightedSystem.sets, (0 : ℝ) < fig1WeightedSystem.weight S := by
    intro _ _; norm_num [fig1WeightedSystem]
  have hcardG : fig1WeightedSystem.ground.card = 10 := fig1System_ground_card
  have hcardS : 2 ≤ fig1WeightedSystem.sets.card := fig1System_sets_card_ge_two
  have hoptPos : 0 < fig1WeightedSystem.optCoverWeight := by
    have hβ : thresholdBeta fig1WeightedSystem = 1 := by
      have hne : fig1WeightedSystem.ground.Nonempty := Finset.card_pos.mp (by omega)
      unfold thresholdBeta
      simp only [hne, ↓reduceDIte]
      apply le_antisymm
      · rw [Finset.sup'_le_iff]
        intro e he
        obtain ⟨S, hSG, heS⟩ :=
          mem_coverUnion_iff.mp (fig1WeightedSystem.toSetSystem.coverable_iff.mp hcov he)
        have hneN : (neighborhood fig1WeightedSystem.sets e).Nonempty :=
          ⟨S, mem_neighborhood_iff.mpr ⟨hSG, heS⟩⟩
        unfold elemMinWeight
        simp only [hneN, ↓reduceDIte]
        exact (Finset.inf'_le _ (mem_neighborhood_iff.mpr ⟨hSG, heS⟩)).trans_eq rfl
      · obtain ⟨e, he⟩ := hne
        obtain ⟨S, hSG, heS⟩ :=
          mem_coverUnion_iff.mp (fig1WeightedSystem.toSetSystem.coverable_iff.mp hcov he)
        have hneN : (neighborhood fig1WeightedSystem.sets e).Nonempty :=
          ⟨S, mem_neighborhood_iff.mpr ⟨hSG, heS⟩⟩
        refine le_trans ?_ (Finset.le_sup' (elemMinWeight fig1WeightedSystem) he)
        unfold elemMinWeight
        simp only [hneN, ↓reduceDIte]
        rw [Finset.le_inf'_iff]
        intro _ _; exact le_rfl
    have hle := thresholdBeta_le_optCoverWeight hcov fun S hS => (hwPos S hS).le
    linarith
  exact ⟨hcov, hsnc, by norm_num, by norm_num, hwPos, hcardG, hcardS, hoptPos⟩

/-- **Unconditional non-degenerate joint-hypothesis witness (`τ = 2`)**: `line9Counterexample`
(5 elements, 4 sets, weights `(4, 1, 1, 1)`, `ε = 1 / 4`) jointly satisfies ALL hypotheses of
Theorem 3.4 (`theorem_thm2_approx_ratio`, `theorem_thm2_end_to_end_luby`,
`theorem_thm2_rounds_and_machines`) in the non-trivial `τ > 1` regime with `n = 5`, `m = 4`,
`L = 2`, and `0 < opt`. -/
theorem nonvacuity_tau2_witness :
    line9Counterexample.Coverable ∧
    line9Counterexample.HasTauSNC 2 ∧
    (0 : ℝ) < 1 / 4 ∧ (1 / 4 : ℝ) < 1 / 2 ∧
    (∀ S ∈ line9Counterexample.sets, (0 : ℝ) < line9Counterexample.weight S) ∧
    line9Counterexample.ground.card = 5 ∧
    line9Counterexample.sets.card = 4 ∧
    layerDepth line9Counterexample.toSetSystem 2 = 2 ∧
    0 < line9Counterexample.optCoverWeight := by
  obtain ⟨hcov, hwPos, hsnc, hlayers⟩ := line9Counterexample_valid
  have hcardG : line9Counterexample.ground.card = 5 := line9Counterexample_ground_card
  have hcardS : line9Counterexample.sets.card = 4 := line9Counterexample_sets_card
  have hdepth : layerDepth line9Counterexample.toSetSystem 2 = 2 := by
    rw [layerDepth_eq_length, hlayers]
    rfl
  have hoptPos : 0 < line9Counterexample.optCoverWeight := by
    obtain ⟨Bopt, hBoptCov, hBoptEq⟩ := line9Counterexample.exists_optimal_cover hcov
    rw [← hBoptEq]
    obtain ⟨S, hSBopt, _⟩ := (line9Counterexample.toSetSystem.isCover_iff Bopt).mp hBoptCov |>.2
      (0 : Fin 5) (mem_line9Counterexample_ground 0)
    have h1 : 0 < line9Counterexample.weight S := hwPos S (hBoptCov.subset hSBopt)
    have h2 : line9Counterexample.weight S ≤ line9Counterexample.coverWeight Bopt := by
      rw [line9Counterexample.coverWeight_eq_sum]
      exact Finset.single_le_sum (fun T hT => (hwPos T (hBoptCov.subset hT)).le) hSBopt
    linarith
  exact ⟨hcov, hsnc, by norm_num, by norm_num, hwPos, hcardG, hcardS, hdepth, hoptPos⟩

end JointNonVacuityWitnesses

end Papers.arxiv_2202_03872
