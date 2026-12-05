module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josep Fàbrega, Jaume Martí-Farré, Xavier
   Munoz, "Distance-layer structure of the De Bruijn and Kautz digraphs: analysis and
   application to deflection routing (with examples and remarks)", arXiv:2203.09918,
   https://arxiv.org/abs/2203.09918. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_09918.TransitionProbability

import Mathlib.Data.Fintype.BigOperators

/-!
# Exact Bayes-Normalized Deflection Probabilities and Source Normalization Errata

This module complements `TransitionProbability.lean` by formalizing the exact joint-law
Bayes-normalized transition probability `trueTransProb` (`P_t^{true}(i, j)`) alongside compiling
counterexamples witnessing the exact normalization discrepancy between `transProb` (the paper's
`(1 - q)` factorization in `Theorem p_ij` / `Theorem p_iD`) and the paper's normalization claims in
`main.tex` lines 471 and 580–588 (`Corollary 1(2)`).

## Main declarations

- `trueVertexTransProb`, `trueTransProb`, `trueVertexTransProb_eq_sum`,
  `trueVertexTransProb_eq_candidate`: exact Bayes-normalized deflection transition probabilities
  `P_t^{true}(i, j | v) = (1 / (d - 1)) ∑_{w ∈ S_1(v)} |S_i^⋆(v) ∩ S_j^⋆(w)| / |S_i^⋆(v)|`
  (equivalently summing `P(w | v, z) P(z | v)` over `z ∈ S_i^⋆(v) ∩ S_j^⋆(w)`, where `w ≠ w'_{v,z}`
  holds automatically whenever `j ≥ i`).
- `sum_trueVertexTransProb_eq_one`, `sum_trueTransProb_eq_one`, `trueTransProb_dim_self`,
  `trueTransProb_dim_eq_one_sub_sum`: exact stochasticity `∑_{j=i}^D P_t^{true}(i, j) = 1`,
  `P_t^{true}(D, D) = 1`, and `P_t^{true}(i, D) = 1 - ∑_{j=i}^{D-1} P_t^{true}(i, j)`.
- `trueTransProb_eq_of_equiv`, `trueTransProb_eq_of_card_eq`: alphabet-bijection invariance.
- `transProb_dim_self_ne_one_kautz2`, `transProb_complement_ne_dim_kautz4`,
  `trueTransProb_gt_inv_deg_deBruijn2`: compiling counterexamples documenting the normalization
  errata in `main.tex` (lines 471, 569, 583, and 1317).

## Source correspondence

- `main.tex` line 471 (`P_t(i, D) = 1 - ∑_{j=i}^{D-1} P_t(i, j)` and `P_t(D, D) = 1`): holds
  identically for `trueTransProb` (`trueTransProb_dim_eq_one_sub_sum`, `trueTransProb_dim_self`)
  and fails for `transProb` (`transProb_dim_self_ne_one_kautz2`,
  `transProb_complement_ne_dim_kautz4`).
- `main.tex` lines 582–584 (`Corollary 1(2)`, `P_t(i, j) ≤ 1/d` for `1 ≤ i ≤ j < D`): fails for
  `trueTransProb` on `B(d, 2)` at `i = j = 1` (`trueTransProb_gt_inv_deg_deBruijn2`), where
  `trueTransProb .deBruijn α 2 1 1 = (d^2 - d + 1) / (d^2 (d - 1)) > 1 / d` for every `d ≥ 2`.
-/

public section

namespace Papers.arxiv_2203_09918

open Finset

section TrueTransProb

variable {kind : NetworkKind} {α : Type*} {D : ℕ}

/-- Exact Bayes-normalized conditional transition probability at vertex `v`,
`P_t^{true}(i, j | v) = ∑_{w ∈ S_1(v)} ∑_{z ∈ S_i^⋆(v) ∩ S_j^⋆(w)} P(w | v, z) P(z | v)`. -/
noncomputable def trueVertexTransProb (kind : NetworkKind) {α : Type*} [Fintype α] (D : ℕ)
    (v : NetworkVertex kind α D) (i j : ℕ) : ℝ := by
  classical
  exact ∑ w ∈ walkLayerFinset kind D v 1,
    ∑ z ∈ distLayerFinset kind D v i ∩ distLayerFinset kind D w j,
      condDeflectStepProb kind D v z w * condDestProb kind D v i z

lemma trueVertexTransProb_def [Fintype α] [DecidableEq α]
    (v : NetworkVertex kind α D) (i j : ℕ) :
    trueVertexTransProb kind D v i j =
      ∑ w ∈ walkLayerFinset kind D v 1,
        ∑ z ∈ distLayerFinset kind D v i ∩ distLayerFinset kind D w j,
          condDeflectStepProb kind D v z w * condDestProb kind D v i z := by
  classical
  simp only [trueVertexTransProb]
  congr 1; ext w; congr 1; ext z; simp

/-- Network-wide exact Bayes-normalized transition probability
`P_t^{true}(i, j) = (1 / |V|) ∑_{v ∈ V} P_t^{true}(i, j | v)`. -/
noncomputable def trueTransProb (kind : NetworkKind) (α : Type*) [Fintype α] (D i j : ℕ) : ℝ :=
  ((Fintype.card (NetworkVertex kind α D) : ℝ))⁻¹ *
    ∑ v : NetworkVertex kind α D, trueVertexTransProb kind D v i j

lemma trueTransProb_def (kind : NetworkKind) (α : Type*) [Fintype α] (D i j : ℕ) :
    trueTransProb kind α D i j =
      ((Fintype.card (NetworkVertex kind α D) : ℝ))⁻¹ *
        ∑ v : NetworkVertex kind α D, trueVertexTransProb kind D v i j := by
  rw [trueTransProb]

lemma trueVertexTransProb_nonneg [Fintype α] (v : NetworkVertex kind α D) (i j : ℕ) :
    0 ≤ trueVertexTransProb kind D v i j := by
  classical
  rw [trueVertexTransProb_def]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (by rw [condDeflectStepProb_def]; exact ENNReal.toReal_nonneg)
      (by rw [condDestProb_def]; exact ENNReal.toReal_nonneg)

lemma trueTransProb_nonneg (kind : NetworkKind) (α : Type*) [Fintype α] (D i j : ℕ) :
    0 ≤ trueTransProb kind α D i j :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ trueVertexTransProb_nonneg _ _ _)

/-- For `1 ≤ i ≤ j` and `2 ≤ d`, any `z ∈ S_i^⋆(v) ∩ S_j^⋆(w)` satisfies `z ∉ S_{i-1}^⋆(w)`,
so `P(w | v, z) = 1 / (d - 1)` uniformly on the intersection, giving
`P_t^{true}(i, j | v) = (1 / (d - 1)) ∑_{w ∈ S_1(v)} |S_i^⋆(v) ∩ S_j^⋆(w)| / |S_i^⋆(v)|`. -/
theorem trueVertexTransProb_eq_sum [Fintype α] [DecidableEq α] {d : ℕ} (hd : 2 ≤ d)
    (hcard : Fintype.card α = alphabetCard kind d) (hD : 1 ≤ D)
    (v : NetworkVertex kind α D) {i j : ℕ} (hi1 : 1 ≤ i) (hij : i ≤ j) :
    trueVertexTransProb kind D v i j =
      ((d : ℝ) - 1)⁻¹ *
        ∑ w ∈ walkLayerFinset kind D v 1,
          ((distLayerFinset kind D v i ∩ distLayerFinset kind D w j).card : ℝ) /
            ((distLayerFinset kind D v i).card : ℝ) := by
  rw [trueVertexTransProb_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  have hw1 : w ∈ walkLayer kind D v 1 := mem_walkLayerFinset.mp hw
  have hterm : ∀ z ∈ distLayerFinset kind D v i ∩ distLayerFinset kind D w j,
      condDeflectStepProb kind D v z w * condDestProb kind D v i z =
        ((d : ℝ) - 1)⁻¹ * ((distLayerFinset kind D v i).card : ℝ)⁻¹ := by
    intro z hz
    rw [Finset.mem_inter, mem_distLayerFinset, mem_distLayerFinset] at hz
    have hnot_pred : z ∉ (networkDigraph kind α D).distLayer w (i - 1) := by
      intro hbad
      have hsc := isStronglyConnected_networkDigraph kind α D
      have h1 := (hsc.mem_distLayer_iff_dist).mp hz.2
      have h2 := (hsc.mem_distLayer_iff_dist).mp hbad
      omega
    rw [(condDeflectStepProb_eval hd hcard hD hi1 hw1 hz.1).2 hnot_pred, condDestProb_of_mem hz.1]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  ring

/-- For `1 ≤ i ≤ j < D`, `trueVertexTransProb` collapses to the unique candidate out-neighbor
`w_v = deflectionCandidate kind D v i j` when `Γ_{i,j}^⋆(v) ≠ ∅`, and `0` otherwise. -/
theorem trueVertexTransProb_eq_candidate [Fintype α] [DecidableEq α] {d : ℕ} (hd : 2 ≤ d)
    (hcard : Fintype.card α = alphabetCard kind d) (hD : 1 ≤ D)
    (v : NetworkVertex kind α D) {i j : ℕ} (hi1 : 1 ≤ i) (hij : i ≤ j) (hj : j < D) :
    ((interDistNeighbors kind D v i j).Nonempty →
        trueVertexTransProb kind D v i j =
          ((d : ℝ) - 1)⁻¹ *
            ((distLayerFinset kind D v i ∩
                distLayerFinset kind D (deflectionCandidate kind D v i j) j).card : ℝ) /
              ((distLayerFinset kind D v i).card : ℝ)) ∧
      (¬ (interDistNeighbors kind D v i j).Nonempty →
        trueVertexTransProb kind D v i j = 0) := by
  have hsum := trueVertexTransProb_eq_sum hd hcard hD v hi1 hij
  have hzero : ∀ w ∈ walkLayerFinset kind D v 1, w ∉ interDistNeighbors kind D v i j →
      ((distLayerFinset kind D v i ∩ distLayerFinset kind D w j).card : ℝ) /
        ((distLayerFinset kind D v i).card : ℝ) = 0 := by
    intro w hw hnot
    have hempty : distLayerFinset kind D v i ∩ distLayerFinset kind D w j = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro z hz
      rw [Finset.mem_inter, mem_distLayerFinset, mem_distLayerFinset] at hz
      exact hnot (mem_interDistNeighbors.mpr ⟨mem_walkLayerFinset.mp hw, ⟨z, hz⟩⟩)
    simp [hempty]
  refine ⟨fun hne ↦ ?_, fun hnot ↦ ?_⟩
  · have hne_w : (interWalkNeighbors kind D v i j).Nonempty :=
      let ⟨w, hw⟩ := hne; ⟨w, interDistNeighbors_subset_interWalkNeighbors hw⟩
    have hsing : interDistNeighbors kind D v i j = {deflectionCandidate kind D v i j} := by
      obtain ⟨_, heq1, _⟩ := (interDistNeighbors_nonempty_iff hd hcard hD v hij hj).2.mp hne
      rw [heq1, interWalkNeighbors_eq_singleton_deflectionCandidate hd hcard hD hij hj hne_w]
    have hw_mem : deflectionCandidate kind D v i j ∈ walkLayerFinset kind D v 1 :=
      mem_walkLayerFinset.mpr (deflectionCandidate_mem_of_nonempty hne_w).1
    rw [hsum, Finset.sum_eq_single (deflectionCandidate kind D v i j)]
    · ring
    · intro w hw hne'
      apply hzero w hw
      rw [hsing, Set.mem_singleton_iff]
      exact hne'
    · intro hbad; exact absurd hw_mem hbad
  · rw [hsum, Finset.sum_eq_zero, mul_zero]
    intro w hw
    exact hzero w hw fun hm ↦ hnot ⟨w, hm⟩

/-- Exact stochasticity at each vertex `v`: `∑_{j=i}^D P_t^{true}(i, j | v) = 1` for
`1 ≤ i ≤ D` and `2 ≤ d`. -/
theorem sum_trueVertexTransProb_eq_one [Fintype α] {d : ℕ} (hd : 2 ≤ d)
    (hcard : Fintype.card α = alphabetCard kind d) (hD : 1 ≤ D)
    (v : NetworkVertex kind α D) {i : ℕ} (hi1 : 1 ≤ i) (hiD : i ≤ D) :
    ∑ j ∈ Finset.Icc i D, trueVertexTransProb kind D v i j = 1 := by
  classical
  have hrew : ∀ j ∈ Finset.Icc i D,
      trueVertexTransProb kind D v i j =
        ((d : ℝ) - 1)⁻¹ *
          ∑ w ∈ walkLayerFinset kind D v 1,
            ((distLayerFinset kind D v i ∩ distLayerFinset kind D w j).card : ℝ) /
              ((distLayerFinset kind D v i).card : ℝ) :=
    fun j hj ↦ trueVertexTransProb_eq_sum hd hcard hD v hi1 (Finset.mem_Icc.mp hj).1
  rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum, Finset.sum_comm]
  have hinner : ∀ w ∈ walkLayerFinset kind D v 1,
      (∑ j ∈ Finset.Icc i D,
        ((distLayerFinset kind D v i ∩ distLayerFinset kind D w j).card : ℝ) /
          ((distLayerFinset kind D v i).card : ℝ)) =
        1 - ((distLayerFinset kind D v i ∩ distLayerFinset kind D w (i - 1)).card : ℝ) /
          ((distLayerFinset kind D v i).card : ℝ) := by
    intro w hw
    have hw1 : w ∈ walkLayer kind D v 1 := mem_walkLayerFinset.mp hw
    have hdisj : Set.PairwiseDisjoint (Finset.Icc i D : Set ℕ)
        (fun j ↦ distLayerFinset kind D v i ∩ distLayerFinset kind D w j) := by
      intro j₁ _ j₂ _ hne
      exact (disjoint_distLayerFinset w hne).mono Finset.inter_subset_right
        Finset.inter_subset_right
    have hbiU : (Finset.Icc i D).biUnion
        (fun j ↦ distLayerFinset kind D v i ∩ distLayerFinset kind D w j) =
        distLayerFinset kind D v i \ distLayerFinset kind D w (i - 1) := by
      ext z
      simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_inter, Finset.mem_sdiff,
        mem_distLayerFinset]
      have hsc := isStronglyConnected_networkDigraph kind α D
      have hdiam := diam_networkDigraph kind (D := D) hd hcard
      constructor
      · rintro ⟨j, ⟨hij, _⟩, hzv, hzw⟩
        refine ⟨hzv, fun hpred ↦ ?_⟩
        have h1 := (hsc.mem_distLayer_iff_dist).mp hzw
        have h2 := (hsc.mem_distLayer_iff_dist).mp hpred
        omega
      · rintro ⟨hzv, hnot⟩
        refine ⟨(networkDigraph kind α D).dist w z, ⟨?_, ?_⟩, hzv,
          (hsc.mem_distLayer_iff_dist).mpr rfl⟩
        · have hdist_vz : (networkDigraph kind α D).dist v z = i :=
            (hsc.mem_distLayer_iff_dist).mp hzv
          have hadj : (networkDigraph kind α D).Adj v w := by
            simpa [walkLayer_one, Digraph.mem_outNeighborSet_iff] using hw1
          have htri := hsc.dist_triangle v w z
          have hle1 : (networkDigraph kind α D).dist v w ≤ 1 := hsc.dist_le_of_adj hadj
          have hne_pred : (networkDigraph kind α D).dist w z ≠ i - 1 := fun heq ↦
            hnot ((hsc.mem_distLayer_iff_dist).mpr heq)
          omega
        · exact (hsc.dist_le_diam w z).trans_eq hdiam
    have hsum_card : ∑ j ∈ Finset.Icc i D,
        (distLayerFinset kind D v i ∩ distLayerFinset kind D w j).card =
        (distLayerFinset kind D v i \ distLayerFinset kind D w (i - 1)).card := by
      rw [← Finset.card_biUnion hdisj, hbiU]
    have hnat := Finset.card_sdiff_add_card_inter
      (distLayerFinset kind D v i) (distLayerFinset kind D w (i - 1))
    have hcard_pos : 0 < (distLayerFinset kind D v i).card :=
      distLayerFinset_card_pos hd hcard hD v hiD
    have hne : ((distLayerFinset kind D v i).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hcard_pos.ne'
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, ← Nat.cast_sum, hsum_card]
    have hcast := congrArg (Nat.cast : ℕ → ℝ) hnat
    push_cast at hcast
    have hsdiff : ((distLayerFinset kind D v i \ distLayerFinset kind D w (i - 1)).card : ℝ) =
        ((distLayerFinset kind D v i).card : ℝ) -
          ((distLayerFinset kind D v i ∩ distLayerFinset kind D w (i - 1)).card : ℝ) := by
      linarith
    rw [hsdiff]
    field_simp [hne]
  rw [Finset.sum_congr rfl hinner, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
    card_walkLayerFinset hcard v hD, pow_one]
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul]
  have hpred_disj : Set.PairwiseDisjoint (walkLayerFinset kind D v 1 : Set (NetworkVertex kind α D))
      (fun w ↦ distLayerFinset kind D v i ∩ distLayerFinset kind D w (i - 1)) := by
    intro w₁ hw₁ w₂ hw₂ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    rw [Finset.mem_inter, mem_distLayerFinset, mem_distLayerFinset] at hz₁ hz₂
    have h1 := (eq_nextHop_iff_mem_distLayer_pred hD hi1 (mem_walkLayerFinset.mp hw₁) hz₁.1).mpr
      hz₁.2
    have h2 := (eq_nextHop_iff_mem_distLayer_pred hD hi1 (mem_walkLayerFinset.mp hw₂) hz₂.1).mpr
      hz₂.2
    exact hne (h1.trans h2.symm)
  have hpred_biU : (walkLayerFinset kind D v 1).biUnion
      (fun w ↦ distLayerFinset kind D v i ∩ distLayerFinset kind D w (i - 1)) =
      distLayerFinset kind D v i := by
    ext z
    simp only [Finset.mem_biUnion, Finset.mem_inter, mem_walkLayerFinset, mem_distLayerFinset]
    constructor
    · rintro ⟨_, _, hzv, _⟩; exact hzv
    · intro hzv
      obtain ⟨hw1, hzw⟩ := nextHop_mem_walkLayer_one_and_distLayer_pred hD hi1 hzv
      exact ⟨nextHop kind D v z, hw1, hzv, hzw⟩
  have hpred_sum : ∑ w ∈ walkLayerFinset kind D v 1,
      (distLayerFinset kind D v i ∩ distLayerFinset kind D w (i - 1)).card =
      (distLayerFinset kind D v i).card := by
    rw [← Finset.card_biUnion hpred_disj, hpred_biU]
  have hcard_pos : 0 < (distLayerFinset kind D v i).card :=
    distLayerFinset_card_pos hd hcard hD v hiD
  have hne : ((distLayerFinset kind D v i).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hcard_pos.ne'
  have hd1 : ((d : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  rw [← Nat.cast_sum, hpred_sum, mul_inv_cancel₀ hne, inv_mul_cancel₀ hd1]

/-- Exact network-wide stochasticity: `∑_{j=i}^D P_t^{true}(i, j) = 1` for `1 ≤ i ≤ D` and
`2 ≤ d`. -/
theorem sum_trueTransProb_eq_one [Fintype α] {d : ℕ} (hd : 2 ≤ d)
    (hcard : Fintype.card α = alphabetCard kind d) (hD : 1 ≤ D)
    {i : ℕ} (hi1 : 1 ≤ i) (hiD : i ≤ D) :
    ∑ j ∈ Finset.Icc i D, trueTransProb kind α D i j = 1 := by
  have hpos : 0 < Fintype.card (NetworkVertex kind α D) := by
    rw [card_networkVertex kind hD hcard]
    cases kind with
    | deBruijn => exact pow_pos (by omega) D
    | kautz => exact Nat.add_pos_left (pow_pos (by omega) D) _
  have hne : (Fintype.card (NetworkVertex kind α D) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  simp_rw [trueTransProb_def]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hinner : ∀ v : NetworkVertex kind α D,
      (∑ j ∈ Finset.Icc i D, trueVertexTransProb kind D v i j) = 1 :=
    fun v ↦ sum_trueVertexTransProb_eq_one hd hcard hD v hi1 hiD
  rw [Finset.sum_congr rfl (fun v _ ↦ hinner v), Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one, inv_mul_cancel₀ hne]

/-- **Exact boundary identity (`main.tex` line 471)**: `P_t^{true}(D, D) = 1` for `2 ≤ d` and
`1 ≤ D`. -/
theorem trueTransProb_dim_self [Fintype α] {d : ℕ} (hd : 2 ≤ d)
    (hcard : Fintype.card α = alphabetCard kind d) (hD : 1 ≤ D) :
    trueTransProb kind α D D D = 1 := by
  have h := sum_trueTransProb_eq_one hd hcard hD hD (le_refl D)
  simpa using h

/-- **Exact complement identity (`main.tex` line 471)**: For `2 ≤ d` and `1 ≤ i ≤ D`,
`P_t^{true}(i, D) = 1 - ∑_{j ∈ [i, D)} P_t^{true}(i, j)`. -/
theorem trueTransProb_dim_eq_one_sub_sum [Fintype α] {d : ℕ} (hd : 2 ≤ d)
    (hcard : Fintype.card α = alphabetCard kind d) (hD : 1 ≤ D)
    {i : ℕ} (hi1 : 1 ≤ i) (hiD : i ≤ D) :
    trueTransProb kind α D i D =
      1 - ∑ j ∈ Finset.Ico i D, trueTransProb kind α D i j := by
  have hsum := sum_trueTransProb_eq_one hd hcard hD hi1 hiD
  have hsplit : Finset.Icc i D = insert D (Finset.Ico i D) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hsplit, Finset.sum_insert (by simp)] at hsum
  linarith

/-- Alphabet bijections preserve `trueVertexTransProb`. -/
lemma trueVertexTransProb_mapEquiv_gen [Fintype α] {β : Type*} [Fintype β] (e : α ≃ β)
    (v : NetworkVertex kind α D) (i j : ℕ) :
    trueVertexTransProb kind D (NetworkVertex.mapEquiv e kind D v) i j =
      trueVertexTransProb kind D v i j := by
  classical
  rw [trueVertexTransProb_def, trueVertexTransProb_def]
  refine Finset.sum_bij (fun w _ ↦ NetworkVertex.mapEquiv e.symm kind D w) ?_ ?_ ?_ ?_
  · intro w hw
    rw [mem_walkLayerFinset] at hw ⊢
    have heq : NetworkVertex.mapEquiv e kind D (NetworkVertex.mapEquiv e.symm kind D w) = w := by
      apply NetworkVertex.ext; simp
    rw [← mem_walkLayer_one_mapEquiv_gen e, heq]; exact hw
  · intro w₁ _ w₂ _ h; exact (NetworkVertex.mapEquiv e.symm kind D).injective h
  · intro w hw
    refine ⟨NetworkVertex.mapEquiv e kind D w, ?_, by apply NetworkVertex.ext; simp⟩
    rw [mem_walkLayerFinset] at hw ⊢
    exact (mem_walkLayer_one_mapEquiv_gen e v w).mpr hw
  · intro w _
    have hw_eq : w = NetworkVertex.mapEquiv e kind D (NetworkVertex.mapEquiv e.symm kind D w) := by
      apply NetworkVertex.ext; simp
    refine Finset.sum_bij (fun z _ ↦ NetworkVertex.mapEquiv e.symm kind D z) ?_ ?_ ?_ ?_
    · intro z hz
      simp only [Finset.mem_inter, mem_distLayerFinset] at hz ⊢
      have hz_eq : z = NetworkVertex.mapEquiv e kind D
          (NetworkVertex.mapEquiv e.symm kind D z) := by
        apply NetworkVertex.ext; simp
      rw [hz_eq] at hz
      rw [hw_eq] at hz
      exact ⟨(mem_distLayer_mapEquiv_gen e v _ i).mp hz.1,
        (mem_distLayer_mapEquiv_gen e _ _ j).mp hz.2⟩
    · intro z₁ _ z₂ _ h; exact (NetworkVertex.mapEquiv e.symm kind D).injective h
    · intro z hz
      simp only [Finset.mem_inter, mem_distLayerFinset] at hz ⊢
      refine ⟨NetworkVertex.mapEquiv e kind D z, ?_, by apply NetworkVertex.ext; simp⟩
      rw [hw_eq]
      exact ⟨(mem_distLayer_mapEquiv_gen e v z i).mpr hz.1,
        (mem_distLayer_mapEquiv_gen e _ z j).mpr hz.2⟩
    · intro z hz
      have hz_eq : z = NetworkVertex.mapEquiv e kind D
          (NetworkVertex.mapEquiv e.symm kind D z) := by
        apply NetworkVertex.ext; simp
      have hz_v : z ∈ (networkDigraph kind β D).distLayer
          (NetworkVertex.mapEquiv e kind D v) i :=
        mem_distLayerFinset.mp (Finset.mem_inter.mp hz).1
      have hz_orig : NetworkVertex.mapEquiv e.symm kind D z ∈
          (networkDigraph kind α D).distLayer v i := by
        rw [← mem_distLayer_mapEquiv_gen e, ← hz_eq]
        exact hz_v
      congr 1
      · conv_lhs => rw [hz_eq, hw_eq]
        exact condDeflectStepProb_mapEquiv_gen e v (NetworkVertex.mapEquiv e.symm kind D z)
          (NetworkVertex.mapEquiv e.symm kind D w)
      · rw [condDestProb_of_mem hz_v, condDestProb_of_mem hz_orig,
          card_distLayerFinset_mapEquiv_gen]

/-- Alphabet bijections preserve `trueTransProb`. -/
theorem trueTransProb_eq_of_equiv (kind : NetworkKind) {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (D i j : ℕ) : trueTransProb kind α D i j = trueTransProb kind β D i j := by
  rw [trueTransProb_def, trueTransProb_def, Fintype.card_congr (NetworkVertex.mapEquiv e kind D)]
  congr 1
  rw [← (NetworkVertex.mapEquiv e kind D).sum_comp (fun u ↦ trueVertexTransProb kind D u i j)]
  exact Finset.sum_congr rfl fun v _ ↦ (trueVertexTransProb_mapEquiv_gen e v i j).symm

/-- Two finite alphabets of the same cardinality have identical `trueTransProb`. -/
theorem trueTransProb_eq_of_card_eq (kind : NetworkKind) {α β : Type*} [Fintype α] [Fintype β]
    (h : Fintype.card α = Fintype.card β) (D i j : ℕ) :
    trueTransProb kind α D i j = trueTransProb kind β D i j :=
  trueTransProb_eq_of_equiv kind (Fintype.equivOfCardEq h) D i j

end TrueTransProb

section NormalizationErrata

private lemma kautz_seq_adj_ne {α : Type*} {D : ℕ} (v : NetworkVertex .kautz α D)
    {k : ℕ} (hk : k + 1 < D) :
    v.seq[k]'(by rw [v.length_seq]; omega) ≠ v.seq[k + 1]'(by rw [v.length_seq]; omega) := by
  have hc := List.isChain_iff_getElem.mp v.isChain_seq_of_kautz
  exact hc k (by rw [v.length_seq]; exact hk)

private lemma kautz2_vertexTransProb_2_2 (v : NetworkVertex .kautz (Fin 3) 2) :
    vertexTransProb .kautz 2 v 2 2 = 5 / 9 := by
  have hD : (1 : ℕ) ≤ 2 := by omega
  have hd : (2 : ℕ) ≤ 2 := le_refl 2
  have hcard : Fintype.card (Fin 3) = alphabetCard .kautz 2 := by decide
  have hsc := isStronglyConnected_networkDigraph .kautz (Fin 3) 2
  have hdiam := diam_networkDigraph .kautz (α := Fin 3) (D := 2) hd hcard
  rw [vertexTransProb_def]
  have hterm : ∀ w ∈ walkLayerFinset .kautz 2 v 1,
      condEdgeTransProb .kautz 2 v w 2 2 * deflectStepProb .kautz 2 v 2 w =
        if w.seq[1]'(by rw [w.length_seq]; omega) = v.seq[0]'(by rw [v.length_seq]; omega) then
          4 / 9
        else 1 / 9 := by
    intro w hw
    have hw1 : w ∈ walkLayer .kautz 2 v 1 := mem_walkLayerFinset.mp hw
    rw [condEdgeTransProb_eq_card_div,
      deflectStepProb_eq_one_sub hd hcard hD (by omega : 1 ≤ 2) (le_refl 2) hw1]
    have hcard_v2 : (distLayerFinset .kautz 2 v 2).card = 3 := by
      have hadd := card_distLayerFinset_add_sum hcard hD v (le_refl 2)
      rw [Finset.sum_range_succ, Finset.sum_range_one] at hadd
      have h1 : distLayerCoeff .kautz 2 v 2 1 = 0 := by
        rcases distLayerCoeff_mem_zero_one v 2 1 with h0 | h1
        · exact h0
        · exfalso
          exact absurd ((distLayerCoeff_pred_eq_one_iff hd hcard hD v (by omega : 1 ≤ 2)
            (le_refl 2)).mp h1).1 (by decide)
      have h0 : distLayerCoeff .kautz 2 v 2 0 = 1 := by
        rw [distLayerCoeff_eq_one_iff]
        have hsub : walkLayer .kautz 2 v 0 ⊆ walkLayer .kautz 2 v 2 := by
          rw [walkLayer_subset_iff_seq_of_lt_dim hd hcard hD v v (by omega : 0 < 2)]
          exact kautz_seq_adj_ne v (by omega : 0 + 1 < 2)
        refine ⟨v, by omega, le_refl 2, by rw [walkLayer_zero]; exact Set.mem_singleton v,
          hsub, fun m hm1 hm2 hsub_m ↦ ?_⟩
        have hm_eq : m = 1 := by omega
        subst hm_eq
        rw [walkLayer_subset_iff_seq_of_lt_dim hd hcard hD v v (by omega : 1 < 2)] at hsub_m
        exact absurd rfl hsub_m
      rw [h0, h1] at hadd
      omega
    have hw_seq : w.seq[0]'(by rw [w.length_seq]; omega) =
        v.seq[1]'(by rw [v.length_seq]; omega) := by
      have h := ((mem_walkLayer_iff_of_le hD (by omega : 1 ≤ 2) v w).mp hw1).1
      have heq := (List.ext_getElem_iff.mp h).2 0 (by simp [v.length_seq]) (by simp [w.length_seq])
      simpa using heq.symm
    have hpred_card : (distLayerFinset .kautz 2 v 2 ∩ distLayerFinset .kautz 2 w 1).card =
        if w.seq[1]'(by rw [w.length_seq]; omega) = v.seq[0]'(by rw [v.length_seq]; omega) then 1
        else 2 := by
      have hcard_w1 : (distLayerFinset .kautz 2 w 1).card = 2 := by
        have hadd := card_distLayerFinset_add_sum hcard hD w (by omega : 1 ≤ 2)
        rw [Finset.sum_range_one] at hadd
        have h0 : distLayerCoeff .kautz 2 w 1 0 = 0 := by
          rcases distLayerCoeff_mem_zero_one w 1 0 with h0 | h1
          · exact h0
          · exfalso
            exact absurd ((distLayerCoeff_pred_eq_one_iff hd hcard hD w (le_refl 1)
              (by omega : 1 ≤ 2)).mp h1).1 (by decide)
        rw [h0] at hadd
        omega
      have hv_in_w1 : v ∈ distLayerFinset .kautz 2 w 1 ↔
          w.seq[1]'(by rw [w.length_seq]; omega) = v.seq[0]'(by rw [v.length_seq]; omega) := by
        rw [mem_distLayerFinset]
        have hne_wv : w ≠ v := fun h ↦ by
          subst h
          exact kautz_seq_adj_ne w (by omega : 0 + 1 < 2) hw_seq
        constructor
        · intro hv1
          have hwl : v ∈ walkLayer .kautz 2 w 1 :=
            (distLayer_eq_walkLayer_sdiff .kautz (Fin 3) 2 w 1 ▸ hv1).1
          have h := ((mem_walkLayer_iff_of_le hD (by omega : 1 ≤ 2) w v).mp hwl).1
          have heq := (List.ext_getElem_iff.mp h).2 0 (by simp [w.length_seq])
            (by simp [v.length_seq])
          simpa using heq
        · intro heq_cyc
          have hwl : v ∈ walkLayer .kautz 2 w 1 := by
            rw [mem_walkLayer_iff_of_le hD (by omega : 1 ≤ 2)]
            refine ⟨?_, fun _ h12 ↦ by omega⟩
            apply List.ext_getElem (by simp [w.length_seq, v.length_seq])
            intro idx hidx _
            have hidx0 : idx = 0 := by simp [w.length_seq] at hidx; omega
            subst hidx0
            simpa using heq_cyc
          have hadj : (networkDigraph .kautz (Fin 3) 2).Adj w v := by
            simpa [walkLayer_one, Digraph.mem_outNeighborSet_iff] using hwl
          have hle := hsc.dist_le_of_adj hadj
          have hpos : 0 < (networkDigraph .kautz (Fin 3) 2).dist w v :=
            Nat.pos_of_ne_zero fun h0 ↦ hne_wv (hsc.dist_eq_zero_iff.mp h0)
          exact (hsc.mem_distLayer_iff_dist).mpr (by omega)
      have hsub_sdiff : ∀ z ∈ distLayerFinset .kautz 2 w 1,
          z ∈ distLayerFinset .kautz 2 v 2 ↔ z ≠ v := by
        intro z hz
        rw [mem_distLayerFinset] at hz ⊢
        have hnot1 : (networkDigraph .kautz (Fin 3) 2).dist v z ≠ 1 := by
          intro h1
          have hzv1 : z ∈ walkLayer .kautz 2 v 1 :=
            (distLayer_eq_walkLayer_sdiff .kautz (Fin 3) 2 v 1 ▸
              (hsc.mem_distLayer_iff_dist).mpr h1).1
          have hzw1 : z ∈ walkLayer .kautz 2 w 1 :=
            (distLayer_eq_walkLayer_sdiff .kautz (Fin 3) 2 w 1 ▸ hz).1
          have hz_v := ((mem_walkLayer_iff_of_le hD (by omega : 1 ≤ 2) v z).mp hzv1).1
          have hz_w := ((mem_walkLayer_iff_of_le hD (by omega : 1 ≤ 2) w z).mp hzw1).1
          have hz0_v := (List.ext_getElem_iff.mp hz_v).2 0 (by simp [v.length_seq])
            (by simp [z.length_seq])
          have hz0_w := (List.ext_getElem_iff.mp hz_w).2 0 (by simp [w.length_seq])
            (by simp [z.length_seq])
          simp only [List.getElem_drop, List.getElem_take] at hz0_v hz0_w
          exact kautz_seq_adj_ne w (by omega : 0 + 1 < 2) (hw_seq.trans (hz0_v.trans hz0_w.symm))
        have hle2 : (networkDigraph .kautz (Fin 3) 2).dist v z ≤ 2 :=
          (hsc.dist_le_diam v z).trans_eq hdiam
        rw [hsc.mem_distLayer_iff_dist]
        constructor
        · intro h2 rfl; rw [Digraph.dist_self] at h2; omega
        · intro hne
          have hpos : 0 < (networkDigraph .kautz (Fin 3) 2).dist v z :=
            Nat.pos_of_ne_zero fun h0 ↦ hne (hsc.dist_eq_zero_iff.mp h0).symm
          omega
      have hinter_eq : distLayerFinset .kautz 2 v 2 ∩ distLayerFinset .kautz 2 w 1 =
          (distLayerFinset .kautz 2 w 1).erase v := by
        ext z
        simp only [Finset.mem_inter, Finset.mem_erase]
        exact ⟨fun ⟨hzv, hzw⟩ ↦ ⟨(hsub_sdiff z hzw).mp hzv, hzw⟩,
          fun ⟨hne, hzw⟩ ↦ ⟨(hsub_sdiff z hzw).mpr hne, hzw⟩⟩
      rw [hinter_eq]
      split_ifs with hcyc
      · rw [Finset.card_erase_of_mem (hv_in_w1.mpr hcyc), hcard_w1]
      · rw [Finset.erase_eq_of_notMem (mt hv_in_w1.mp hcyc), hcard_w1]
    have h22_card : (distLayerFinset .kautz 2 v 2 ∩ distLayerFinset .kautz 2 w 2).card =
        3 - (distLayerFinset .kautz 2 v 2 ∩ distLayerFinset .kautz 2 w 1).card := by
      have hdisj : Disjoint (distLayerFinset .kautz 2 v 2 ∩ distLayerFinset .kautz 2 w 1)
          (distLayerFinset .kautz 2 v 2 ∩ distLayerFinset .kautz 2 w 2) :=
        (disjoint_distLayerFinset w (by omega : 1 ≠ 2)).mono Finset.inter_subset_right
          Finset.inter_subset_right
      have hunion : (distLayerFinset .kautz 2 v 2 ∩ distLayerFinset .kautz 2 w 1) ∪
          (distLayerFinset .kautz 2 v 2 ∩ distLayerFinset .kautz 2 w 2) =
          distLayerFinset .kautz 2 v 2 := by
        ext z
        simp only [Finset.mem_union, Finset.mem_inter, mem_distLayerFinset]
        constructor
        · rintro (⟨hzv, _⟩ | ⟨hzv, _⟩) <;> exact hzv
        · intro hzv
          have hdz_le : (networkDigraph .kautz (Fin 3) 2).dist w z ≤ 2 :=
            (hsc.dist_le_diam w z).trans_eq hdiam
          have hdz_ne0 : (networkDigraph .kautz (Fin 3) 2).dist w z ≠ 0 := by
            intro h0
            have hzw : z = w := (hsc.dist_eq_zero_iff.mp h0).symm
            subst hzw
            have hadj : (networkDigraph .kautz (Fin 3) 2).Adj v z := by
              simpa [walkLayer_one, Digraph.mem_outNeighborSet_iff] using hw1
            have hle1 := hsc.dist_le_of_adj hadj
            have h2 := (hsc.mem_distLayer_iff_dist).mp hzv
            omega
          have h12 : (networkDigraph .kautz (Fin 3) 2).dist w z = 1 ∨
              (networkDigraph .kautz (Fin 3) 2).dist w z = 2 := by omega
          rcases h12 with h1 | h2
          · exact Or.inl ⟨hzv, (hsc.mem_distLayer_iff_dist).mpr h1⟩
          · exact Or.inr ⟨hzv, (hsc.mem_distLayer_iff_dist).mpr h2⟩
      have hcard_u := Finset.card_union_of_disjoint hdisj
      rw [hunion, hcard_v2] at hcard_u
      omega
    rw [h22_card, hpred_card, hcard_v2]
    split_ifs <;> norm_num
  rw [Finset.sum_congr rfl hterm]
  have hcard_w1 : (walkLayerFinset .kautz 2 v 1).card = 2 := by
    rw [card_walkLayerFinset hcard v hD, pow_one]
  have hv_ne : v.seq[0]'(by rw [v.length_seq]; omega) ≠ v.seq[1]'(by rw [v.length_seq]; omega) :=
    kautz_seq_adj_ne v (by omega : 0 + 1 < 2)
  have hcyc_ex : ∃! w ∈ walkLayerFinset .kautz 2 v 1,
      w.seq[1]'(by rw [w.length_seq]; omega) = v.seq[0]'(by rw [v.length_seq]; omega) := by
    let w₀ : NetworkVertex .kautz (Fin 3) 2 :=
      ⟨[v.seq[1]'(by rw [v.length_seq]; omega), v.seq[0]'(by rw [v.length_seq]; omega)],
        by simp, by simp [hv_ne.symm]⟩
    have hw₀_seq : w₀.seq = [v.seq[1]'(by rw [v.length_seq]; omega),
        v.seq[0]'(by rw [v.length_seq]; omega)] := rfl
    have hw₀_mem : w₀ ∈ walkLayerFinset .kautz 2 v 1 := by
      rw [mem_walkLayerFinset, mem_walkLayer_iff_of_le hD (by omega : 1 ≤ 2)]
      refine ⟨?_, fun _ h12 ↦ by omega⟩
      apply List.ext_getElem (by simp [hw₀_seq, v.length_seq])
      intro idx hidx _
      have hidx0 : idx = 0 := by simp [v.length_seq] at hidx; omega
      subst hidx0; simp [hw₀_seq]
    refine ⟨w₀, ⟨hw₀_mem, by simp [hw₀_seq]⟩, fun w ⟨hw, h1⟩ ↦ ?_⟩
    have h0 : w.seq[0]'(by rw [w.length_seq]; omega) =
        v.seq[1]'(by rw [v.length_seq]; omega) := by
      have h := ((mem_walkLayer_iff_of_le hD (by omega : 1 ≤ 2) v w).mp
        (mem_walkLayerFinset.mp hw)).1
      have heq := (List.ext_getElem_iff.mp h).2 0 (by simp [v.length_seq]) (by simp [w.length_seq])
      simpa using heq.symm
    apply NetworkVertex.ext
    apply List.ext_getElem (by rw [w.length_seq, w₀.length_seq])
    intro idx hidx _
    have hidx2 : idx = 0 ∨ idx = 1 := by rw [w.length_seq] at hidx; omega
    rcases hidx2 with rfl | rfl
    · simpa [hw₀_seq] using h0
    · simpa [hw₀_seq] using h1
  obtain ⟨w₀, ⟨hw₀_mem, hw₀_eq⟩, hw₀_uniq⟩ := hcyc_ex
  have herase_card : ((walkLayerFinset .kautz 2 v 1).erase w₀).card = 1 := by
    rw [Finset.card_erase_of_mem hw₀_mem, hcard_w1]
  rw [← Finset.add_sum_erase _ _ hw₀_mem, ite_eq_left_iff.mpr (fun h ↦ absurd hw₀_eq h)]
  have hrest : ∀ w ∈ (walkLayerFinset .kautz 2 v 1).erase w₀,
      (if w.seq[1]'(by rw [w.length_seq]; omega) = v.seq[0]'(by rw [v.length_seq]; omega) then
        (4 : ℝ) / 9 else 1 / 9) = 1 / 9 := by
    intro w hw
    rw [Finset.mem_erase] at hw
    exact ite_eq_right_iff.mpr fun h ↦ absurd (hw₀_uniq w ⟨hw.2, h⟩) hw.1
  rw [Finset.sum_congr rfl hrest, Finset.sum_const, herase_card, nsmul_eq_mul]
  norm_num

/-- **Erratum witness (`main.tex` line 471)**: Under the paper's `(1 - q)` transition formula
`transProb`, `P_t(D, D) = 1` fails already on `K(2, 2)`, where
`transProb .kautz (Fin 3) 2 2 2 = 5/9`. By contrast, `trueTransProb .kautz (Fin 3) 2 2 2 = 1`
(`trueTransProb_dim_self`). -/
theorem transProb_dim_self_ne_one_kautz2 :
    transProb .kautz (Fin 3) 2 2 2 = 5 / 9 ∧ transProb .kautz (Fin 3) 2 2 2 ≠ 1 := by
  have hval : transProb .kautz (Fin 3) 2 2 2 = 5 / 9 := by
    rw [transProb_def,
      Finset.sum_congr rfl (fun v _ ↦ kautz2_vertexTransProb_2_2 v),
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcard : Fintype.card (NetworkVertex .kautz (Fin 3) 2) = 6 := by
      have h := card_networkVertex .kautz (α := Fin 3) (d := 2) (D := 2) (by omega) (by decide)
      simpa using h
    rw [hcard]
    norm_num
  exact ⟨hval, by rw [hval]; norm_num⟩

/-- **Erratum witness (`main.tex` lines 471 and 560)**: On `K(d, 4)` (`2 ≤ d`) at `i = 1`, the
paper's `Theorem p_iD` formula gives `transProb .kautz α 4 1 4 = (d - 1)^2 / d^2`, whereas the
complement identity `1 - ∑_{j=1}^3 transProb .kautz α 4 1 j` evaluates to `(d^2 - d + 1) / d^2`
(the formula printed in `main.tex` line 560). Thus `Theorem p_iD` and `main.tex` line 471 disagree
for every `d ≥ 2`. -/
theorem transProb_complement_ne_dim_kautz4 {α : Type*} [Fintype α] {d : ℕ} (hd : 2 ≤ d)
    (hcard : Fintype.card α = alphabetCard .kautz d) :
    transProb .kautz α 4 1 4 = ((d : ℝ) - 1) ^ 2 / (d : ℝ) ^ 2 ∧
      (1 - ∑ j ∈ Finset.Ico 1 4, transProb .kautz α 4 1 j) =
        ((d : ℝ) ^ 2 - d + 1) / (d : ℝ) ^ 2 ∧
      transProb .kautz α 4 1 4 ≠
        1 - ∑ j ∈ Finset.Ico 1 4, transProb .kautz α 4 1 j := by
  classical
  have hD : (1 : ℕ) ≤ 4 := by omega
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hsc := isStronglyConnected_networkDigraph .kautz α 4
  have hdiam := diam_networkDigraph .kautz (α := α) (D := 4) hd hcard
  have hcard_s1 : ∀ v : NetworkVertex .kautz α 4, (distLayerFinset .kautz 4 v 1).card = d := by
    intro v
    have hadd := card_distLayerFinset_add_sum hcard hD v (by omega : 1 ≤ 4)
    rw [Finset.sum_range_one] at hadd
    have h0 : distLayerCoeff .kautz 4 v 1 0 = 0 := by
      rcases distLayerCoeff_mem_zero_one v 1 0 with h0 | h1
      · exact h0
      · exfalso
        exact absurd ((distLayerCoeff_pred_eq_one_iff hd hcard hD v (le_refl 1)
          (by omega : 1 ≤ 4)).mp h1).1 (by decide)
    rw [h0, zero_mul, add_zero, pow_one] at hadd
    exact hadd
  have hclassify : ∀ (v : NetworkVertex .kautz α 4),
      ∃! wBad ∈ walkLayerFinset .kautz 4 v 1,
        (∀ z ∈ distLayerFinset .kautz 4 v 1, z ≠ wBad →
          (networkDigraph .kautz α 4).dist wBad z < 4) ∧
        (∀ w ∈ walkLayerFinset .kautz 4 v 1, w ≠ wBad →
          ∀ z ∈ distLayerFinset .kautz 4 v 1, z ≠ w →
            (networkDigraph .kautz α 4).dist w z = 4) := by
    intro v
    have hstep_seq : ∀ u ∈ walkLayerFinset .kautz 4 v 1,
        u.seq[0]'(by rw [u.length_seq]; omega) = v.seq[1]'(by rw [v.length_seq]; omega) ∧
        u.seq[1]'(by rw [u.length_seq]; omega) = v.seq[2]'(by rw [v.length_seq]; omega) ∧
        u.seq[2]'(by rw [u.length_seq]; omega) = v.seq[3]'(by rw [v.length_seq]; omega) := by
      intro u hu
      have h := ((mem_walkLayer_iff_of_le hD (by omega : 1 ≤ 4) v u).mp
        (mem_walkLayerFinset.mp hu)).1
      have heq := (List.ext_getElem_iff.mp h).2
      refine ⟨?_, ?_, ?_⟩
      · simpa using (heq 0 (by simp [v.length_seq]) (by simp [u.length_seq])).symm
      · simpa using (heq 1 (by simp [v.length_seq]) (by simp [u.length_seq])).symm
      · simpa using (heq 2 (by simp [v.length_seq]) (by simp [u.length_seq])).symm
    have hmem_s1 : ∀ u, u ∈ distLayerFinset .kautz 4 v 1 → u ∈ walkLayerFinset .kautz 4 v 1 := by
      intro u hu
      rw [mem_distLayerFinset, distLayer_eq_walkLayer_sdiff] at hu
      exact mem_walkLayerFinset.mpr hu.1
    have hdist_lt4_iff : ∀ w ∈ walkLayerFinset .kautz 4 v 1,
        ∀ z ∈ distLayerFinset .kautz 4 v 1, z ≠ w →
          ((networkDigraph .kautz α 4).dist w z < 4 ↔
            (v.seq[3]'(by rw [v.length_seq]; omega) = v.seq[1]'(by rw [v.length_seq]; omega) ∧
              w.seq[3]'(by rw [w.length_seq]; omega) = v.seq[2]'(by rw [v.length_seq]; omega)) ∨
            (v.seq[3]'(by rw [v.length_seq]; omega) ≠ v.seq[1]'(by rw [v.length_seq]; omega) ∧
              w.seq[3]'(by rw [w.length_seq]; omega) =
                v.seq[1]'(by rw [v.length_seq]; omega))) := by
      intro w hw z hz hne_zw
      have hzw := hmem_s1 z hz
      obtain ⟨hw0, hw1, hw2⟩ := hstep_seq w hw
      obtain ⟨hz0, hz1, hz2⟩ := hstep_seq z hzw
      have hv12 := kautz_seq_adj_ne v (by omega : 1 + 1 < 4)
      have hw23 := kautz_seq_adj_ne w (by omega : 2 + 1 < 4)
      have hnot0 : (networkDigraph .kautz α 4).dist w z ≠ 0 := fun h0 ↦
        hne_zw (hsc.dist_eq_zero_iff.mp h0).symm
      have hnot1 : (networkDigraph .kautz α 4).dist w z ≠ 1 := by
        intro h1
        have hwl := ((dist_eq_iff_min_drop_eq_take hD).mp h1).1
        have heq := (List.ext_getElem_iff.mp hwl).2 0 (by simp [w.length_seq])
          (by simp [z.length_seq])
        simp only [List.getElem_drop, List.getElem_take] at heq
        exact hv12 (hz0.symm.trans (heq.symm.trans hw1))
      have h2_iff : w.seq.drop 2 = z.seq.take (4 - 2) ↔
          v.seq[3]'(by rw [v.length_seq]; omega) = v.seq[1]'(by rw [v.length_seq]; omega) ∧
            w.seq[3]'(by rw [w.length_seq]; omega) = v.seq[2]'(by rw [v.length_seq]; omega) := by
        rw [List.ext_getElem_iff]
        constructor
        · intro ⟨_, h⟩
          have h0 := h 0 (by simp [w.length_seq]) (by simp [z.length_seq])
          have h1 := h 1 (by simp [w.length_seq]) (by simp [z.length_seq])
          simp only [List.getElem_drop, List.getElem_take] at h0 h1
          exact ⟨hw2.symm.trans (h0.trans hz0), h1.trans hz1⟩
        · rintro ⟨h31, hw3⟩
          refine ⟨by simp [w.length_seq, z.length_seq], fun k hk _ ↦ ?_⟩
          have hk2 : k = 0 ∨ k = 1 := by simp [w.length_seq] at hk; omega
          rcases hk2 with rfl | rfl
          · simp only [List.getElem_drop, List.getElem_take]; exact hw2.trans (h31.trans hz0.symm)
          · simp only [List.getElem_drop, List.getElem_take]; exact hw3.trans hz1.symm
      have h3_iff : w.seq.drop 3 = z.seq.take (4 - 3) ↔
          w.seq[3]'(by rw [w.length_seq]; omega) = v.seq[1]'(by rw [v.length_seq]; omega) := by
        rw [List.ext_getElem_iff]
        constructor
        · intro ⟨_, h⟩
          have h0 := h 0 (by simp [w.length_seq]) (by simp [z.length_seq])
          simp only [List.getElem_drop, List.getElem_take] at h0
          exact h0.trans hz0
        · intro hw3
          refine ⟨by simp [w.length_seq, z.length_seq], fun k hk _ ↦ ?_⟩
          have hk0 : k = 0 := by simp [w.length_seq] at hk; omega
          subst hk0
          simp only [List.getElem_drop, List.getElem_take]; exact hw3.trans hz0.symm
      constructor
      · intro hlt
        have h23 : (networkDigraph .kautz α 4).dist w z = 2 ∨
            (networkDigraph .kautz α 4).dist w z = 3 := by omega
        rcases h23 with h2 | h3
        · exact Or.inl (h2_iff.mp ((dist_eq_iff_min_drop_eq_take hD).mp h2).1)
        · have hw3 := h3_iff.mp ((dist_eq_iff_min_drop_eq_take hD).mp h3).1
          have hne31 : v.seq[3]'(by rw [v.length_seq]; omega) ≠
              v.seq[1]'(by rw [v.length_seq]; omega) := fun h31 ↦
            hw23 (hw2.trans (h31.trans hw3.symm))
          exact Or.inr ⟨hne31, hw3⟩
      · rintro (h2 | ⟨_, hw3⟩)
        · have hwl : z ∈ walkLayer .kautz 4 w 2 :=
            (mem_walkLayer_iff_of_le hD (by omega : 2 ≤ 4) w z).mpr
              ⟨h2_iff.mpr h2, fun _ h24 ↦ by omega⟩
          obtain ⟨p, hp⟩ := hwl
          have hle : (networkDigraph .kautz α 4).dist w z ≤ 2 := hp ▸ hsc.dist_le_length p
          omega
        · have hwl : z ∈ walkLayer .kautz 4 w 3 :=
            (mem_walkLayer_iff_of_le hD (by omega : 3 ≤ 4) w z).mpr
              ⟨h3_iff.mpr hw3, fun _ h34 ↦ by omega⟩
          obtain ⟨p, hp⟩ := hwl
          have hle : (networkDigraph .kautz α 4).dist w z ≤ 3 := hp ▸ hsc.dist_le_length p
          omega
    let xBad : α :=
      if v.seq[3]'(by rw [v.length_seq]; omega) = v.seq[1]'(by rw [v.length_seq]; omega) then
        v.seq[2]'(by rw [v.length_seq]; omega)
      else v.seq[1]'(by rw [v.length_seq]; omega)
    have hxBad_ne : v.seq[3]'(by rw [v.length_seq]; omega) ≠ xBad := by
      dsimp only [xBad]
      split_ifs with h
      · exact (kautz_seq_adj_ne v (by omega : 2 + 1 < 4)).symm
      · exact h
    let wBad : NetworkVertex .kautz α 4 :=
      ⟨[v.seq[1]'(by rw [v.length_seq]; omega), v.seq[2]'(by rw [v.length_seq]; omega),
        v.seq[3]'(by rw [v.length_seq]; omega), xBad],
        by simp, by
          simp [kautz_seq_adj_ne v (by omega : 1 + 1 < 4),
            kautz_seq_adj_ne v (by omega : 2 + 1 < 4), hxBad_ne]⟩
    have hwBad_seq : wBad.seq =
        [v.seq[1]'(by rw [v.length_seq]; omega), v.seq[2]'(by rw [v.length_seq]; omega),
          v.seq[3]'(by rw [v.length_seq]; omega), xBad] := rfl
    have hwBad_mem : wBad ∈ walkLayerFinset .kautz 4 v 1 := by
      rw [mem_walkLayerFinset, mem_walkLayer_iff_of_le hD (by omega : 1 ≤ 4)]
      refine ⟨?_, fun _ h14 ↦ by omega⟩
      apply List.ext_getElem (by simp [hwBad_seq, v.length_seq])
      intro idx hidx _
      have hidx3 : idx = 0 ∨ idx = 1 ∨ idx = 2 := by simp [v.length_seq] at hidx; omega
      rcases hidx3 with rfl | rfl | rfl <;> simp [hwBad_seq]
    have hwBad_prop : (∀ z ∈ distLayerFinset .kautz 4 v 1, z ≠ wBad →
          (networkDigraph .kautz α 4).dist wBad z < 4) ∧
        (∀ w ∈ walkLayerFinset .kautz 4 v 1, w ≠ wBad →
          ∀ z ∈ distLayerFinset .kautz 4 v 1, z ≠ w →
            (networkDigraph .kautz α 4).dist w z = 4) := by
      refine ⟨fun z hz hne ↦ (hdist_lt4_iff wBad hwBad_mem z hz hne).mpr ?_,
        fun w hw hne_w z hz hne_z ↦ ?_⟩
      · by_cases h31 : v.seq[3]'(by rw [v.length_seq]; omega) =
            v.seq[1]'(by rw [v.length_seq]; omega)
        · exact Or.inl ⟨h31, by simp [hwBad_seq, xBad, h31]⟩
        · exact Or.inr ⟨h31, by simp [hwBad_seq, xBad, h31]⟩
      · have hle4 : (networkDigraph .kautz α 4).dist w z ≤ 4 :=
          (hsc.dist_le_diam w z).trans_eq hdiam
        have hnot_lt : ¬ (networkDigraph .kautz α 4).dist w z < 4 := by
          intro hlt
          have hdisj := (hdist_lt4_iff w hw z hz hne_z).mp hlt
          have hw3 : w.seq[3]'(by rw [w.length_seq]; omega) = xBad := by
            rcases hdisj with ⟨h31, hw3⟩ | ⟨h31, hw3⟩
            · simp [xBad, h31, hw3]
            · simp [xBad, h31, hw3]
          apply hne_w
          obtain ⟨hw0, hw1, hw2⟩ := hstep_seq w hw
          apply NetworkVertex.ext
          apply List.ext_getElem (by rw [w.length_seq, wBad.length_seq])
          intro idx hidx _
          have hidx4 : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 := by
            rw [w.length_seq] at hidx; omega
          rcases hidx4 with rfl | rfl | rfl | rfl
          · simpa [hwBad_seq] using hw0
          · simpa [hwBad_seq] using hw1
          · simpa [hwBad_seq] using hw2
          · simpa [hwBad_seq] using hw3
        omega
    refine ⟨wBad, ⟨hwBad_mem, hwBad_prop⟩, fun w ⟨hw, hw_p1, _⟩ ↦ ?_⟩
    by_contra hne_w
    have hcard_gt1 : 1 < (distLayerFinset .kautz 4 v 1).card := by rw [hcard_s1 v]; omega
    obtain ⟨z, hz, hzw⟩ : ∃ z ∈ distLayerFinset .kautz 4 v 1, z ≠ w := by
      by_cases hmw : w ∈ distLayerFinset .kautz 4 v 1
      · have hpos : 0 < ((distLayerFinset .kautz 4 v 1).erase w).card := by
          rw [Finset.card_erase_of_mem hmw]; omega
        obtain ⟨z, hz⟩ := Finset.card_pos.mp hpos
        exact ⟨z, (Finset.mem_erase.mp hz).2, (Finset.mem_erase.mp hz).1⟩
      · obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < (distLayerFinset .kautz 4 v 1).card)
        exact ⟨z, hz, fun heq ↦ hmw (heq ▸ hz)⟩
    have h4 := hwBad_prop.2 w hw hne_w z hz hzw
    have hlt := hw_p1 z hz hzw
    omega
  have hvertex_eval : ∀ v : NetworkVertex .kautz α 4,
      vertexTransProb .kautz 4 v 1 4 = ((d : ℝ) - 1) ^ 2 / (d : ℝ) ^ 2 ∧
      (∑ j ∈ Finset.Ico 1 4, vertexTransProb .kautz 4 v 1 j) = ((d : ℝ) - 1) / (d : ℝ) ^ 2 := by
    intro v
    obtain ⟨wBad, ⟨hwBad_mem, hwBad_lt, hwBad_eq4⟩, _⟩ := hclassify v
    have hw_in_s1 : ∀ w ∈ walkLayerFinset .kautz 4 v 1, w ∈ distLayerFinset .kautz 4 v 1 := by
      intro w hw
      have hw1 : w ∈ walkLayer .kautz 4 v 1 := mem_walkLayerFinset.mp hw
      rw [mem_distLayerFinset, distLayer_eq_walkLayer_sdiff]
      refine ⟨hw1, fun hv0 ↦ ?_⟩
      simp only [Set.mem_iUnion, Finset.mem_range, exists_prop] at hv0
      obtain ⟨k, hk, hvk⟩ := hv0
      have hk0 : k = 0 := by omega
      subst hk0
      rw [walkLayer_zero, Set.mem_singleton_iff] at hvk
      subst hvk
      have h := ((mem_walkLayer_iff_of_le hD (by omega : 1 ≤ 4) w w).mp hw1).1
      have h0 := (List.ext_getElem_iff.mp h).2 0 (by simp [w.length_seq]) (by simp [w.length_seq])
      simp only [List.getElem_drop, List.getElem_take] at h0
      exact kautz_seq_adj_ne w (by omega : 0 + 1 < 4) h0.symm
    have hdeflect_w : ∀ w ∈ walkLayerFinset .kautz 4 v 1,
        deflectStepProb .kautz 4 v 1 w = ((d : ℝ) - 1)⁻¹ * (1 - 1 / (d : ℝ)) := by
      intro w hw
      have hw1 : w ∈ walkLayer .kautz 4 v 1 := mem_walkLayerFinset.mp hw
      rw [deflectStepProb_eq_one_sub hd hcard hD (le_refl 1) (by omega : 1 ≤ 4) hw1, hcard_s1 v]
      have hinter : distLayerFinset .kautz 4 v 1 ∩ distLayerFinset .kautz 4 w 0 = {w} := by
        ext z
        simp only [Finset.mem_inter, Finset.mem_singleton, mem_distLayerFinset]
        constructor
        · rintro ⟨_, h0⟩
          exact (hsc.dist_eq_zero_iff.mp ((hsc.mem_distLayer_iff_dist).mp h0)).symm
        · intro heq
          subst heq
          exact ⟨mem_distLayerFinset.mp (hw_in_s1 z hw),
            (hsc.mem_distLayer_iff_dist).mpr (Digraph.dist_self _ _)⟩
      rw [hinter, Finset.card_singleton, Nat.cast_one]
    have hcard_s1_erase : ∀ w ∈ walkLayerFinset .kautz 4 v 1,
        ((distLayerFinset .kautz 4 v 1).erase w).card = d - 1 := by
      intro w hw
      rw [Finset.card_erase_of_mem (hw_in_s1 w hw), hcard_s1 v]
    have hcard_inter_4 : ∀ w ∈ walkLayerFinset .kautz 4 v 1,
        (distLayerFinset .kautz 4 v 1 ∩ distLayerFinset .kautz 4 w 4).card =
          if w = wBad then 0 else d - 1 := by
      intro w hw
      split_ifs with hwb
      · subst hwb
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro z hz
        rw [Finset.mem_inter, mem_distLayerFinset, mem_distLayerFinset] at hz
        have hd4 := (hsc.mem_distLayer_iff_dist).mp hz.2
        by_cases hzw : z = w
        · subst hzw; rw [Digraph.dist_self] at hd4; omega
        · have hlt := hwBad_lt z (mem_distLayerFinset.mpr hz.1) hzw; omega
      · have heq : distLayerFinset .kautz 4 v 1 ∩ distLayerFinset .kautz 4 w 4 =
            (distLayerFinset .kautz 4 v 1).erase w := by
          ext z
          simp only [Finset.mem_inter, Finset.mem_erase, mem_distLayerFinset]
          constructor
          · rintro ⟨hzv, hzw⟩
            refine ⟨fun heq ↦ ?_, hzv⟩
            subst heq
            have hd4 := (hsc.mem_distLayer_iff_dist).mp hzw
            rw [Digraph.dist_self] at hd4; omega
          · rintro ⟨hne, hzv⟩
            exact ⟨hzv, (hsc.mem_distLayer_iff_dist).mpr
              (hwBad_eq4 w hw hwb z (mem_distLayerFinset.mpr hzv) hne)⟩
        rw [heq, hcard_s1_erase w hw]
    have hsum_ico : ∀ w ∈ walkLayerFinset .kautz 4 v 1,
        (∑ j ∈ Finset.Ico 1 4,
          (distLayerFinset .kautz 4 v 1 ∩ distLayerFinset .kautz 4 w j).card) =
          if w = wBad then d - 1 else 0 := by
      intro w hw
      have hdisj : Set.PairwiseDisjoint (Finset.Ico 1 4 : Set ℕ)
          (fun j ↦ distLayerFinset .kautz 4 v 1 ∩ distLayerFinset .kautz 4 w j) := by
        intro j₁ _ j₂ _ hne
        exact (disjoint_distLayerFinset w hne).mono Finset.inter_subset_right
          Finset.inter_subset_right
      rw [← Finset.card_biUnion hdisj]
      split_ifs with hwb
      · subst hwb
        have heq : (Finset.Ico 1 4).biUnion
            (fun j ↦ distLayerFinset .kautz 4 v 1 ∩ distLayerFinset .kautz 4 w j) =
            (distLayerFinset .kautz 4 v 1).erase w := by
          ext z
          simp only [Finset.mem_biUnion, Finset.mem_Ico, Finset.mem_inter, Finset.mem_erase,
            mem_distLayerFinset]
          constructor
          · rintro ⟨j, ⟨hj1, _⟩, hzv, hzw⟩
            refine ⟨fun heq ↦ ?_, hzv⟩
            subst heq
            have := (hsc.mem_distLayer_iff_dist).mp hzw
            rw [Digraph.dist_self] at this; omega
          · rintro ⟨hne, hzv⟩
            have hlt := hwBad_lt z (mem_distLayerFinset.mpr hzv) hne
            have hpos : 0 < (networkDigraph .kautz α 4).dist w z :=
              Nat.pos_of_ne_zero fun h0 ↦ hne (hsc.dist_eq_zero_iff.mp h0).symm
            exact ⟨(networkDigraph .kautz α 4).dist w z, ⟨hpos, hlt⟩, hzv,
              (hsc.mem_distLayer_iff_dist).mpr rfl⟩
        rw [heq, hcard_s1_erase w hw]
      · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro z hz
        simp only [Finset.mem_biUnion, Finset.mem_Ico, Finset.mem_inter, mem_distLayerFinset] at hz
        obtain ⟨j, ⟨hj1, hj4⟩, hzv, hzw⟩ := hz
        have hdj := (hsc.mem_distLayer_iff_dist).mp hzw
        by_cases hzw_eq : z = w
        · subst hzw_eq; rw [Digraph.dist_self] at hdj; omega
        · have hd4 := hwBad_eq4 w hw hwb z (mem_distLayerFinset.mpr hzv) hzw_eq; omega
    have hcard_w1 : (walkLayerFinset .kautz 4 v 1).card = d := by
      rw [card_walkLayerFinset hcard v hD, pow_one]
    constructor
    · rw [vertexTransProb_def]
      have hrew : ∀ w ∈ walkLayerFinset .kautz 4 v 1,
          condEdgeTransProb .kautz 4 v w 1 4 * deflectStepProb .kautz 4 v 1 w =
            (if w = wBad then 0 else ((d : ℝ) - 1) / (d : ℝ)) *
              (((d : ℝ) - 1)⁻¹ * (1 - 1 / (d : ℝ))) := by
        intro w hw
        rw [condEdgeTransProb_eq_card_div, hdeflect_w w hw, hcard_inter_4 w hw, hcard_s1 v]
        congr 1
        split_ifs
        · simp
        · rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
      rw [Finset.sum_congr rfl hrew, ← Finset.sum_mul, ← Finset.add_sum_erase _ _ hwBad_mem,
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), zero_add]
      have hrest : ∀ w ∈ (walkLayerFinset .kautz 4 v 1).erase wBad,
          (if w = wBad then (0 : ℝ) else ((d : ℝ) - 1) / (d : ℝ)) = ((d : ℝ) - 1) / (d : ℝ) := by
        intro w hw; exact ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_erase.mp hw).1
      rw [Finset.sum_congr rfl hrest, Finset.sum_const, Finset.card_erase_of_mem hwBad_mem,
        hcard_w1, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
      field_simp [hd_pos.ne', hd1_pos.ne']
    · simp_rw [vertexTransProb_def]
      rw [Finset.sum_comm]
      have hrew : ∀ w ∈ walkLayerFinset .kautz 4 v 1,
          (∑ j ∈ Finset.Ico 1 4,
            condEdgeTransProb .kautz 4 v w 1 j * deflectStepProb .kautz 4 v 1 w) =
            (if w = wBad then ((d : ℝ) - 1) / (d : ℝ) else 0) *
              (((d : ℝ) - 1)⁻¹ * (1 - 1 / (d : ℝ))) := by
        intro w hw
        rw [← Finset.sum_mul, hdeflect_w w hw]
        congr 1
        simp_rw [condEdgeTransProb_eq_card_div, hcard_s1 v, div_eq_mul_inv]
        rw [← Finset.sum_mul, ← Nat.cast_sum, hsum_ico w hw]
        split_ifs
        · rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
        · simp
      rw [Finset.sum_congr rfl hrew, ← Finset.sum_mul, ← Finset.add_sum_erase _ _ hwBad_mem,
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      have hrest : ∀ w ∈ (walkLayerFinset .kautz 4 v 1).erase wBad,
          (if w = wBad then ((d : ℝ) - 1) / (d : ℝ) else 0) = 0 := by
        intro w hw; exact ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_erase.mp hw).1
      rw [Finset.sum_congr rfl hrest, Finset.sum_const_zero, add_zero]
      field_simp [hd_pos.ne', hd1_pos.ne']
  have hpos_V : 0 < Fintype.card (NetworkVertex .kautz α 4) := by
    rw [card_networkVertex .kautz hD hcard]
    exact Nat.add_pos_left (pow_pos (by omega : 0 < d) 4) _
  have hne_V : (Fintype.card (NetworkVertex .kautz α 4) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpos_V.ne'
  have hpt14 : transProb .kautz α 4 1 4 = ((d : ℝ) - 1) ^ 2 / (d : ℝ) ^ 2 := by
    rw [transProb_def, Finset.sum_congr rfl (fun v _ ↦ (hvertex_eval v).1),
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hne_V, one_mul]
  have hcomp : (1 - ∑ j ∈ Finset.Ico 1 4, transProb .kautz α 4 1 j) =
      ((d : ℝ) ^ 2 - d + 1) / (d : ℝ) ^ 2 := by
    simp_rw [transProb_def]
    rw [← Finset.mul_sum, Finset.sum_comm,
      Finset.sum_congr rfl (fun v _ ↦ (hvertex_eval v).2),
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hne_V, one_mul]
    field_simp [hd_pos.ne']
    ring
  refine ⟨hpt14, hcomp, ?_⟩
  rw [hpt14, hcomp]
  intro heq
  have hmul := congrArg (fun x : ℝ ↦ x * (d : ℝ) ^ 2) heq
  field_simp [hd_pos.ne'] at hmul
  linarith

/-- **Erratum witness (`main.tex` lines 582–584, Corollary 1(2))**: Under the exact Bayes-normalized
transition probability `trueTransProb`, the inequality `P_t(i, j) ≤ 1 / d` for `1 ≤ i ≤ j < D`
fails on `B(d, 2)` at `i = j = 1` for every `d ≥ 2`:
`trueTransProb .deBruijn α 2 1 1 = (d^2 - d + 1) / (d^2 (d - 1)) > 1 / d`. -/
theorem trueTransProb_gt_inv_deg_deBruijn2 {α : Type*} [Fintype α] {d : ℕ} (hd : 2 ≤ d)
    (hcard : Fintype.card α = alphabetCard .deBruijn d) :
    trueTransProb .deBruijn α 2 1 1 =
        ((d : ℝ) ^ 2 - d + 1) / ((d : ℝ) ^ 2 * ((d : ℝ) - 1)) ∧
      ((d : ℝ))⁻¹ < trueTransProb .deBruijn α 2 1 1 := by
  classical
  have hD : (1 : ℕ) ≤ 2 := by omega
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hcard_V : Fintype.card (NetworkVertex .deBruijn α 2) = d ^ 2 := by
    simpa using card_networkVertex .deBruijn (α := α) (D := 2) hD hcard
  have hvertex_eval : ∀ v : NetworkVertex .deBruijn α 2,
      trueVertexTransProb .deBruijn 2 v 1 1 =
        if v.seq[0]'(by rw [v.length_seq]; omega) = v.seq[1]'(by rw [v.length_seq]; omega) then
          ((d : ℝ) - 1)⁻¹
        else ((d : ℝ) - 1)⁻¹ * (((d : ℝ) - 1) / (d : ℝ)) := by
    intro v
    rw [trueVertexTransProb_eq_sum hd hcard hD v (le_refl 1) (le_refl 1)]
    have hw_seq : ∀ w ∈ walkLayerFinset .deBruijn 2 v 1,
        w.seq[0]'(by rw [w.length_seq]; omega) = v.seq[1]'(by rw [v.length_seq]; omega) := by
      intro w hw
      have h := ((mem_walkLayer_iff_of_le hD (by omega : 1 ≤ 2) v w).mp
        (mem_walkLayerFinset.mp hw)).1
      have h0 := (List.ext_getElem_iff.mp h).2 0 (by simp [v.length_seq]) (by simp [w.length_seq])
      simpa using h0.symm
    let wLoop : NetworkVertex .deBruijn α 2 :=
      ⟨[v.seq[1]'(by rw [v.length_seq]; omega), v.seq[1]'(by rw [v.length_seq]; omega)], by simp⟩
    have hwLoop_seq : wLoop.seq = [v.seq[1]'(by rw [v.length_seq]; omega),
        v.seq[1]'(by rw [v.length_seq]; omega)] := rfl
    have hwLoop_mem : wLoop ∈ walkLayerFinset .deBruijn 2 v 1 := by
      rw [mem_walkLayerFinset, mem_walkLayer_iff_of_le hD (by omega : 1 ≤ 2)]
      refine ⟨?_, fun h ↦ by cases h⟩
      apply List.ext_getElem (by simp [hwLoop_seq, v.length_seq])
      intro idx hidx _
      have hidx0 : idx = 0 := by simp [v.length_seq] at hidx; omega
      subst hidx0; simp [hwLoop_seq]
    have hsum_single : ∑ w ∈ walkLayerFinset .deBruijn 2 v 1,
        ((distLayerFinset .deBruijn 2 v 1 ∩ distLayerFinset .deBruijn 2 w 1).card : ℝ) /
          ((distLayerFinset .deBruijn 2 v 1).card : ℝ) =
        ((distLayerFinset .deBruijn 2 v 1 ∩ distLayerFinset .deBruijn 2 wLoop 1).card : ℝ) /
          ((distLayerFinset .deBruijn 2 v 1).card : ℝ) := by
      refine Finset.sum_eq_single wLoop (fun w hw hne ↦ ?_) (fun h ↦ absurd hwLoop_mem h)
      have hempty : distLayerFinset .deBruijn 2 v 1 ∩ distLayerFinset .deBruijn 2 w 1 = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro z hz
        rw [Finset.mem_inter, mem_distLayerFinset, mem_distLayerFinset] at hz
        have hzv1 : z ∈ walkLayer .deBruijn 2 v 1 :=
          (distLayer_eq_walkLayer_sdiff .deBruijn α 2 v 1 ▸ hz.1).1
        have hzw1 : z ∈ walkLayer .deBruijn 2 w 1 :=
          (distLayer_eq_walkLayer_sdiff .deBruijn α 2 w 1 ▸ hz.2).1
        have hz0_v := (List.ext_getElem_iff.mp
          ((mem_walkLayer_iff_of_le hD (by omega : 1 ≤ 2) v z).mp hzv1).1).2
          0 (by simp [v.length_seq]) (by simp [z.length_seq])
        have hz0_w := (List.ext_getElem_iff.mp
          ((mem_walkLayer_iff_of_le hD (by omega : 1 ≤ 2) w z).mp hzw1).1).2
          0 (by simp [w.length_seq]) (by simp [z.length_seq])
        simp only [List.getElem_drop, List.getElem_take] at hz0_v hz0_w
        apply hne
        apply NetworkVertex.ext
        apply List.ext_getElem (by rw [w.length_seq, wLoop.length_seq])
        intro idx hidx _
        have hidx2 : idx = 0 ∨ idx = 1 := by rw [w.length_seq] at hidx; omega
        rcases hidx2 with rfl | rfl
        · simpa [hwLoop_seq] using hw_seq w hw
        · simpa [hwLoop_seq] using (hz0_w.trans hz0_v.symm)
      simp [hempty]
    rw [hsum_single]
    have hs1_eq : ∀ u : NetworkVertex .deBruijn α 2,
        distLayerFinset .deBruijn 2 u 1 = (walkLayerFinset .deBruijn 2 u 1).erase u := by
      intro u
      ext z
      simp only [mem_distLayerFinset, Finset.mem_erase, mem_walkLayerFinset,
        distLayer_eq_walkLayer_sdiff, Set.mem_sdiff, Set.mem_iUnion, Finset.mem_range, exists_prop]
      constructor
      · rintro ⟨hz1, hnot⟩
        refine ⟨fun heq ↦ hnot ⟨0, by omega, ?_⟩, hz1⟩
        subst heq; rw [walkLayer_zero]; exact Set.mem_singleton z
      · rintro ⟨hne, hz1⟩
        refine ⟨hz1, fun ⟨k, hk, hvk⟩ ↦ ?_⟩
        have hk0 : k = 0 := by omega
        subst hk0
        rw [walkLayer_zero, Set.mem_singleton_iff] at hvk
        exact hne hvk
    have hwl_eq : walkLayerFinset .deBruijn 2 wLoop 1 = walkLayerFinset .deBruijn 2 v 1 := by
      ext z
      rw [mem_walkLayerFinset, mem_walkLayerFinset,
        mem_walkLayer_iff_of_le hD (by omega : 1 ≤ 2),
        mem_walkLayer_iff_of_le hD (by omega : 1 ≤ 2)]
      have h1 : wLoop.seq.drop 1 = v.seq.drop 1 := by
        apply List.ext_getElem (by simp [hwLoop_seq, v.length_seq])
        intro idx hidx _
        have hidx0 : idx = 0 := by simp [hwLoop_seq] at hidx; omega
        subst hidx0; simp [hwLoop_seq]
      rw [h1]
      simp
    have hcard_wl : (walkLayerFinset .deBruijn 2 v 1).card = d := by
      rw [card_walkLayerFinset hcard v hD, pow_one]
    have hv_eq_wLoop : v = wLoop ↔
        v.seq[0]'(by rw [v.length_seq]; omega) = v.seq[1]'(by rw [v.length_seq]; omega) := by
      constructor
      · intro h
        have h0 := congrArg (fun u : NetworkVertex .deBruijn α 2 ↦
          u.seq[0]'(by rw [u.length_seq]; omega)) h
        simpa [hwLoop_seq] using h0
      · intro h
        apply NetworkVertex.ext
        apply List.ext_getElem (by rw [v.length_seq, wLoop.length_seq])
        intro idx hidx _
        have hidx2 : idx = 0 ∨ idx = 1 := by rw [v.length_seq] at hidx; omega
        rcases hidx2 with rfl | rfl
        · simpa [hwLoop_seq] using h
        · simp [hwLoop_seq]
    split_ifs with heq01
    · have hvw : v = wLoop := hv_eq_wLoop.mpr heq01
      have hpos : 0 < (distLayerFinset .deBruijn 2 v 1).card :=
        distLayerFinset_card_pos hd hcard hD v (by omega : 1 ≤ 2)
      have hne0 : ((distLayerFinset .deBruijn 2 v 1).card : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr hpos.ne'
      rw [← hvw, Finset.inter_self, div_self hne0, mul_one]
    · have hv_not_wl : v ∉ walkLayerFinset .deBruijn 2 v 1 := fun hv_mem ↦ heq01 (hw_seq v hv_mem)
      have hs1_v : distLayerFinset .deBruijn 2 v 1 = walkLayerFinset .deBruijn 2 v 1 := by
        rw [hs1_eq v, Finset.erase_eq_of_notMem hv_not_wl]
      have hs1_w : distLayerFinset .deBruijn 2 wLoop 1 =
          (walkLayerFinset .deBruijn 2 v 1).erase wLoop := by
        rw [hs1_eq wLoop, hwl_eq]
      have hinter : distLayerFinset .deBruijn 2 v 1 ∩ distLayerFinset .deBruijn 2 wLoop 1 =
          (walkLayerFinset .deBruijn 2 v 1).erase wLoop := by
        rw [hs1_v, hs1_w, Finset.inter_eq_right.mpr (Finset.erase_subset _ _)]
      rw [hinter, hs1_v, Finset.card_erase_of_mem hwLoop_mem, hcard_wl,
        Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
  let diag : Finset (NetworkVertex .deBruijn α 2) :=
    Finset.univ.filter fun v ↦
      v.seq[0]'(by rw [v.length_seq]; omega) = v.seq[1]'(by rw [v.length_seq]; omega)
  have hdiag_card : diag.card = d := by
    have hbij : diag.card = (Finset.univ : Finset α).card := by
      refine Finset.card_bij (fun v _ ↦ v.seq[0]'(by rw [v.length_seq]; omega))
        (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
      · intro v₁ hv₁ v₂ hv₂ h0
        have heq1 := (Finset.mem_filter.mp hv₁).2
        have heq2 := (Finset.mem_filter.mp hv₂).2
        apply NetworkVertex.ext
        apply List.ext_getElem (by rw [v₁.length_seq, v₂.length_seq])
        intro idx hidx _
        have hidx2 : idx = 0 ∨ idx = 1 := by rw [v₁.length_seq] at hidx; omega
        rcases hidx2 with rfl | rfl
        · exact h0
        · exact heq1.symm.trans (h0.trans heq2)
      · intro a _
        let v : NetworkVertex .deBruijn α 2 := ⟨[a, a], by simp⟩
        have hv_seq : v.seq = [a, a] := rfl
        exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hv_seq]⟩, by simp [hv_seq]⟩
    rw [hbij, Finset.card_univ, hcard]; rfl
  have hval : trueTransProb .deBruijn α 2 1 1 =
      ((d : ℝ) ^ 2 - d + 1) / ((d : ℝ) ^ 2 * ((d : ℝ) - 1)) := by
    rw [trueTransProb_def, hcard_V, Finset.sum_congr rfl (fun v _ ↦ hvertex_eval v),
      ← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun v : NetworkVertex .deBruijn α 2 ↦
          v.seq[0]'(by rw [v.length_seq]; omega) = v.seq[1]'(by rw [v.length_seq]; omega))]
    have h1 : (∑ v ∈ diag,
        if v.seq[0]'(by rw [v.length_seq]; omega) = v.seq[1]'(by rw [v.length_seq]; omega) then
          ((d : ℝ) - 1)⁻¹ else ((d : ℝ) - 1)⁻¹ * (((d : ℝ) - 1) / (d : ℝ))) =
        (d : ℝ) * ((d : ℝ) - 1)⁻¹ := by
      rw [Finset.sum_congr rfl
          (fun v hv ↦ ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_filter.mp hv).2 h),
        Finset.sum_const, hdiag_card, nsmul_eq_mul]
    have hnot_card : (Finset.univ.filter fun v : NetworkVertex .deBruijn α 2 ↦
        ¬ v.seq[0]'(by rw [v.length_seq]; omega) = v.seq[1]'(by rw [v.length_seq]; omega)).card =
        d ^ 2 - d := by
      have htot := Finset.card_filter_add_card_filter_not (s := Finset.univ)
        (p := fun v : NetworkVertex .deBruijn α 2 ↦
          v.seq[0]'(by rw [v.length_seq]; omega) = v.seq[1]'(by rw [v.length_seq]; omega))
      rw [Finset.card_univ, hcard_V] at htot
      change diag.card + _ = d ^ 2 at htot
      omega
    have h2 : (∑ v ∈ Finset.univ.filter (fun v : NetworkVertex .deBruijn α 2 ↦
          ¬ v.seq[0]'(by rw [v.length_seq]; omega) = v.seq[1]'(by rw [v.length_seq]; omega)),
        if v.seq[0]'(by rw [v.length_seq]; omega) = v.seq[1]'(by rw [v.length_seq]; omega) then
          ((d : ℝ) - 1)⁻¹ else ((d : ℝ) - 1)⁻¹ * (((d : ℝ) - 1) / (d : ℝ))) =
        (((d : ℝ) ^ 2 - d) * (((d : ℝ) - 1)⁻¹ * (((d : ℝ) - 1) / (d : ℝ)))) := by
      rw [Finset.sum_congr rfl
          (fun v hv ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_filter.mp hv).2),
        Finset.sum_const, hnot_card, nsmul_eq_mul,
        Nat.cast_sub (by nlinarith : d ≤ d ^ 2), Nat.cast_pow]
    change (((d ^ 2 : ℕ) : ℝ))⁻¹ * ((∑ v ∈ diag, _) + _) = _
    rw [h1, h2, Nat.cast_pow]
    field_simp [hd_pos.ne', hd1_pos.ne']
    ring
  refine ⟨hval, ?_⟩
  rw [hval, inv_eq_one_div, div_lt_div_iff₀ hd_pos (mul_pos (sq_pos_of_pos hd_pos) hd1_pos)]
  nlinarith

end NormalizationErrata

end Papers.arxiv_2203_09918
