module

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kristóf Bérczi, Tamás Király, Tamás Schwarcz, Yutaro Yamaguchi, and Yu Yokoi,
"Hypergraph characterization of split matroids", arXiv:2202.04371,
https://arxiv.org/abs/2202.04371 (DOI: 10.1016/j.jcta.2022.105697).
Original paper copyright (c) 2022–2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_04371.FlacetStructure

import Mathlib.Tactic.TautoSet

/-!
# Flacet Inequalities and Equivalence of Connected Split and Elementary Split Matroids

This module formalizes the flacet-inequality characterization of the matroid base polytope and the
equivalence between split matroids and elementary split matroids on finite connected matroids in
Theorem 11 ( ) from Bérczi, Király, Schwarcz, Yamaguchi, and
Yokoi, *"Hypergraph characterization of split matroids"* (`arXiv:2202.04371`):

- `mem_basePolytope_iff_forall_isFlacet`: on a finite connected matroid `M`, a vector `x : M.E → ℝ`
  lies in `(M.restrictSubtype M.E).basePolytope` if and only if `x ∈ baseHullCube M` and
  `flatCoordLM M F x ≤ (M.rk F : ℝ)` for every flacet `F` of `M`.
- `exists_isFlacet_rk_lt_of_not_indep`: every dependent subset `I ⊆ M.E` of cardinality `M.rank`
  in a finite connected matroid `M` exceeds the rank of at least one flacet `F`.
- `isSplitMatroid_iff_isElementarySplit_of_connected`: on a finite connected matroid `M`,
  `IsSplitMatroid M ↔ IsElementarySplit M`.

## Main declarations

- `mem_basePolytope_iff_forall_isFlacet`: flacet-inequality description of the base polytope of a
  finite connected matroid inside `baseHullCube M`.
- `exists_isFlacet_rk_lt_of_not_indep`: flacet rank-violation certificate for dependent subsets of
  cardinality `M.rank` in a finite connected matroid.
- `isSplitMatroid_iff_isElementarySplit_of_connected`: equivalence between split matroids and
  elementary split matroids on finite connected matroids.

## Source correspondence

In `split.tex`:

- Section 4 ( , flacet inequalities of $P(M)$ on connected
  matroids): `mem_basePolytope_iff_forall_isFlacet`, `exists_isFlacet_rk_lt_of_not_indep`.
-   (connected case):
  `isSplitMatroid_iff_isElementarySplit_of_connected`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2202_04371

open Set Function Topology Convex Matroid

/-! ### Flacet Inequalities and Connected Split = Elementary Split ( `(iv)`) -/

section ConnectedEquivalence

variable {α : Type*}

private lemma basePolytopeDim_restrict_add_contract_lt_of_not_isSeparator {K : Matroid α}
    [K.Finite] {S : Set α} (hSE : S ⊆ K.E) (hnot : ¬ K.IsSeparator S) :
    ((K ↾ S).restrictSubtype S).basePolytopeDim +
      ((K ／ S).restrictSubtype (K.E \ S)).basePolytopeDim <
      (K.restrictSubtype K.E).basePolytopeDim := by
  have hfinE : Fintype K.E := K.ground_finite.fintype
  have hle : affineDim (flatFace K S) ≤ affineDim (K.restrictSubtype K.E).basePolytope :=
    affineDim_mono (isFace_flatFace K S).1.subset
  rw [affineDim_flatFace_eq K hSE, affineDim_def, ← basePolytopeDim_def] at hle
  refine lt_of_le_of_ne hle fun heq ↦ hnot ?_
  have hdim_eq : affineDim (flatFace K S) = affineDim (K.restrictSubtype K.E).basePolytope := by
    rw [affineDim_flatFace_eq K hSE, affineDim_def, ← basePolytopeDim_def, heq]
  have hdir_le : (affineSpan ℝ (flatFace K S)).direction ≤
      (affineSpan ℝ (K.restrictSubtype K.E).basePolytope).direction :=
    AffineSubspace.direction_le (affineSpan_mono ℝ (isFace_flatFace K S).1.subset)
  rw [affineDim_eq_finrank_direction_affineSpan,
    affineDim_eq_finrank_direction_affineSpan] at hdim_eq
  obtain ⟨y₀, hy₀⟩ := (isFace_flatFace K S).2
  have hspan_eq : affineSpan ℝ (flatFace K S) =
      affineSpan ℝ (K.restrictSubtype K.E).basePolytope :=
    AffineSubspace.ext_of_direction_eq (Submodule.eq_of_le_of_finrank_eq hdir_le hdim_eq)
      ⟨y₀, subset_affineSpan ℝ _ hy₀, subset_affineSpan ℝ _ ((isFace_flatFace K S).1.subset hy₀)⟩
  obtain ⟨I, hI⟩ := K.exists_isBasis (K.E \ S) sdiff_subset
  obtain ⟨B, hB, hIB⟩ := hI.indep.exists_isBase_superset
  have hB_inter_C : B ∩ (K.E \ S) = I := Subset.antisymm
    (fun e ⟨heB, heC⟩ ↦ hI.mem_of_insert_indep heC (hB.indep.subset (insert_subset heB hIB)))
    (subset_inter hIB hI.subset)
  have hB_split : (B ∩ S).ncard + (B ∩ (K.E \ S)).ncard = B.ncard := by
    have hunion : (B ∩ S) ∪ (B ∩ (K.E \ S)) = B := by
      ext e; simp only [mem_union, mem_inter_iff, mem_sdiff]
      exact ⟨fun h ↦ h.elim And.left And.left, fun he ↦ (em (e ∈ S)).elim
        (fun hs ↦ Or.inl ⟨he, hs⟩) (fun hs ↦ Or.inr ⟨he, hB.subset_ground he, hs⟩)⟩
    have hdj : Disjoint (B ∩ S) (B ∩ (K.E \ S)) := disjoint_left.mpr fun _ h₁ h₂ ↦ by
      simp only [mem_inter_iff, mem_sdiff] at h₁ h₂; exact h₂.2.2 h₁.2
    rw [← ncard_union_eq hdj (K.set_finite _ (inter_subset_left.trans hB.subset_ground))
      (K.set_finite _ (inter_subset_left.trans hB.subset_ground)), hunion]
  let B₀ : Set K.E := (↑) ⁻¹' B
  have hB₀_img : ((↑) '' B₀ : Set α) = B :=
    image_preimage_eq_iff.mpr (by simpa using hB.subset_ground)
  have hB₀ : (K.restrictSubtype K.E).IsBase B₀ :=
    restrictSubtype_ground_isBase_iff.mpr (hB₀_img ▸ hB)
  have hmem : baseIndicator B₀ ∈ affineSpan ℝ (flatFace K S) := by
    rw [hspan_eq]; exact subset_affineSpan ℝ _ (baseIndicator_mem_basePolytope hB₀)
  have hB_hyp := mem_flatHyperplane_iff.mp
    ((affineSpan_le.mpr fun _ hz ↦ mem_flatHyperplane_iff.mpr (mem_flatFace_iff.mp hz).2) hmem)
  rw [sum_baseIndicator_finset, ncard_inter_groundFinset_eq, hB₀_img] at hB_hyp
  have hBS_card : (B ∩ S).ncard = K.rk S := by exact_mod_cast hB_hyp
  rw [hBS_card, hB_inter_C, ← hI.rk_eq_ncard, hB.ncard_eq_rank] at hB_split
  exact isSeparator_iff_rk_add_rk_compl_eq_rank.mpr ⟨hSE, hB_split⟩

private lemma basePolytopeDim_of_isSeparator_restrictSubtype {K : Matroid α} [K.Finite]
    {S : Set α} (hS : K.IsSeparator S) :
    (K.restrictSubtype K.E).basePolytopeDim =
      ((K ↾ S).restrictSubtype S).basePolytopeDim +
        ((K ↾ (K.E \ S)).restrictSubtype (K.E \ S)).basePolytopeDim := by
  have hfinE : Fintype K.E := K.ground_finite.fintype
  have hSE : S ⊆ K.E := hS.subset_ground
  have _ : (K ↾ S).Finite := ⟨K.set_finite S hSE⟩
  have _ : (K ↾ (K.E \ S)).Finite := ⟨K.ground_finite.sdiff⟩
  have hf1 := affineDim_flatFace_eq K hSE
  have hface_eq : flatFace K S = (K.restrictSubtype K.E).basePolytope := by
    ext z; rw [mem_flatFace_iff]; refine and_iff_left_of_imp fun hz ↦ ?_
    rw [← flatCoordLM_apply]
    refine basePolytope_linear_eq (flatCoordLM K S) (K.rk S : ℝ) (fun B₀ hB₀ ↦ ?_) hz
    rw [flatCoordLM_apply, sum_indicator_eq_ncard_inter, ncard_inter_groundFinset_eq]; norm_cast
    have hBM : K.IsBase ((↑) '' B₀) := restrictSubtype_ground_isBase_iff.mp hB₀
    have hBM' : ((K ↾ S).disjointSum (K ↾ (K.E \ S)) disjoint_sdiff_right).IsBase
        ((↑) '' B₀) := hS.eq_disjointSum ▸ hBM
    have hBS := (disjointSum_isBase_iff.mp hBM').1
    rw [restrict_ground_eq] at hBS
    rw [hBS.ncard_eq_rank, ← rk_ground, restrict_ground_eq, restrict_rk_eq', inter_self]
  rwa [hface_eq, affineDim_def, ← basePolytopeDim_def, ← hS.delete_eq_contract,
    delete_eq_restrict] at hf1

private lemma basePolytopeDim_restrictSubtype_congr {N₁ N₂ : Matroid α} {X₁ X₂ : Set α}
    (hN : N₁ = N₂) (hX : X₁ = X₂) :
    (N₁.restrictSubtype X₁).basePolytopeDim = (N₂.restrictSubtype X₂).basePolytopeDim := by
  subst hN; subst hX; rfl

private lemma basePolytopeDim_restrict_restrict_eq (M : Matroid α) {F Y : Set α} (hYF : Y ⊆ F) :
    (((M ↾ F) ↾ Y).restrictSubtype Y).basePolytopeDim =
      ((M ↾ Y).restrictSubtype Y).basePolytopeDim :=
  basePolytopeDim_restrictSubtype_congr (restrict_restrict_eq M hYF) rfl

private lemma basePolytopeDim_contract_contract_eq (M : Matroid α) (F W : Set α) :
    (((M ／ F) ／ W).restrictSubtype ((M ／ F).E \ W)).basePolytopeDim =
      ((M ／ (F ∪ W)).restrictSubtype (M.E \ (F ∪ W))).basePolytopeDim :=
  basePolytopeDim_restrictSubtype_congr (M.contract_contract F W)
    (by rw [contract_ground]; ext a; simp only [mem_sdiff, mem_union]; tauto)

private lemma flatFace_subset_flatFace_closure {M : Matroid α} [M.Finite] {Y : Set α}
    (hYE : Y ⊆ M.E) : flatFace M Y ⊆ flatFace M (M.closure Y) := by
  intro z hz; obtain ⟨hzP, hzy⟩ := mem_flatFace_iff.mp hz
  refine mem_flatFace_iff.mpr ⟨hzP, ?_⟩
  have hle_gf := sum_subset_le_rk_of_mem_basePolytope (groundFinset M (M.closure Y)) hzP
  rw [restrictSubtype_rk_groundFinset, rk_closure_eq] at hle_gf
  have hle_sum : ∑ e ∈ groundFinset M Y, z e ≤ ∑ e ∈ groundFinset M (M.closure Y), z e :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (fun e he ↦ mem_groundFinset_iff.mpr (M.subset_closure Y hYE (mem_groundFinset_iff.mp he)))
      (fun e _ _ ↦ (mem_basePolytope_bounds hzP).1 e |>.1)
  rw [rk_closure_eq]
  linarith

private noncomputable def restrictUnionContractIsoContractRestrict (M : Matroid α) (F W : Set α)
    (hdj : Disjoint F W) :
    (((M ↾ (F ∪ W)) ／ F).restrictSubtype ((M ↾ (F ∪ W)).E \ F)).Iso
      (((M ／ F) ↾ W).restrictSubtype W) := by
  have hEqW : (M ↾ (F ∪ W)).E \ F = W := by
    rw [restrict_ground_eq, union_sdiff_left, hdj.sdiff_eq_right]
  have hxW : ∀ x : (((M ↾ (F ∪ W)) ／ F).restrictSubtype ((M ↾ (F ∪ W)).E \ F)).E,
      x.1.1 ∈ W := fun x ↦ (Set.ext_iff.mp hEqW x.1.1).mp x.2
  have hyW : ∀ y : (((M ／ F) ↾ W).restrictSubtype W).E,
      y.1.1 ∈ (M ↾ (F ∪ W)).E \ F := fun y ↦ (Set.ext_iff.mp hEqW y.1.1).mpr y.2
  let eW : (((M ↾ (F ∪ W)) ／ F).restrictSubtype ((M ↾ (F ∪ W)).E \ F)).E ≃
      (((M ／ F) ↾ W).restrictSubtype W).E :=
    { toFun := fun x ↦ ⟨⟨x.1.1, hxW x⟩, hxW x⟩
      invFun := fun y ↦ ⟨⟨y.1.1, hyW y⟩, hyW y⟩
      left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl) }
  refine Iso.ofForallIndep eW fun I ↦ ?_
  have himg : (Subtype.val '' (Subtype.val '' (eW '' I)) : Set α) =
      Subtype.val '' (Subtype.val '' I) := by
    ext a
    simp only [mem_image]
    exact ⟨by rintro ⟨_, ⟨_, ⟨x, hxI, rfl⟩, rfl⟩, rfl⟩; exact ⟨_, ⟨x, hxI, rfl⟩, rfl⟩,
      by rintro ⟨_, ⟨x, hxI, rfl⟩, rfl⟩; exact ⟨_, ⟨eW x, ⟨x, hxI, rfl⟩, rfl⟩, rfl⟩⟩
  rw [restrictSubtype_indep_iff, restrictSubtype_indep_iff, himg, restrict_indep_iff]
  have hsubW : (Subtype.val '' (Subtype.val '' I) : Set α) ⊆ W := by
    rintro a ⟨_, ⟨x, _, rfl⟩, rfl⟩; exact hxW x
  obtain ⟨B, hB⟩ := M.exists_isBasis' F
  have hB_res : (M ↾ (F ∪ W)).IsBasis' B F := by
    rw [isBasis'_iff_isBasis_inter_ground, restrict_ground_eq, inter_eq_left.mpr subset_union_left]
    exact isBasis_restrict_iff'.mpr ⟨isBasis'_iff_isBasis_inter_ground.mp hB, subset_union_left⟩
  rw [hB_res.contract_indep_iff, hB.contract_indep_iff, restrict_indep_iff]
  have hsub := union_subset (hsubW.trans subset_union_right) (hB.subset.trans subset_union_left)
  tauto

private lemma exists_boundary_tight_violating_set {M : Matroid α} [Fintype M.E]
    {x : M.E → ℝ} (hx0 : ∀ e, 0 ≤ x e) (hxsum : ∑ e : M.E, x e = (M.rank : ℝ))
    (hxnot : x ∉ (M.restrictSubtype M.E).basePolytope) :
    ∃ y ∈ (M.restrictSubtype M.E).basePolytope, ∃ S : Finset M.E,
      ∑ e ∈ S, y e = ((M.restrictSubtype M.E).rk (S : Set M.E) : ℝ) ∧
        ((M.restrictSubtype M.E).rk (S : Set M.E) : ℝ) < ∑ e ∈ S, x e := by
  classical
  let P : Set (M.E → ℝ) := (M.restrictSubtype M.E).basePolytope
  obtain ⟨p₀, hp₀⟩ := basePolytope_nonempty (M.restrictSubtype M.E)
  let γ : ℝ → (M.E → ℝ) := fun t ↦ (1 - t) • p₀ + t • x
  have hγ_cont : Continuous γ := continuous_pi fun e ↦ by
    dsimp only [γ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; continuity
  let T : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | γ t ∈ P}
  have h0T : (0 : ℝ) ∈ T := ⟨⟨le_rfl, zero_le_one⟩, by simpa [γ] using hp₀⟩
  have hT_bdd : BddAbove T := ⟨1, fun _ ht ↦ ht.1.2⟩
  let tStar : ℝ := sSup T
  have htStar_le : tStar ≤ 1 := csSup_le ⟨0, h0T⟩ fun _ ht ↦ ht.1.2
  have htStar_nonneg : 0 ≤ tStar := le_csSup hT_bdd h0T
  have htStar_mem : tStar ∈ T :=
    (isClosed_Icc.inter ((isCompact_basePolytope _).isClosed.preimage hγ_cont)).csSup_mem
      ⟨0, h0T⟩ hT_bdd
  have htStar_lt : tStar < 1 := lt_of_le_of_ne htStar_le fun h1 ↦ hxnot (by
    have := htStar_mem.2; simpa [γ, h1] using this)
  let y : M.E → ℝ := γ tStar
  have hyP : y ∈ P := htStar_mem.2
  have h1mt_pos : 0 < 1 - tStar := sub_pos.mpr htStar_lt
  let seq : ℕ → ℝ := fun n ↦ tStar + (1 - tStar) / ((n : ℝ) + 2)
  have hseq_gt : ∀ n : ℕ, tStar < seq n := fun n ↦ by
    dsimp only [seq]
    have : 0 < (1 - tStar) / ((n : ℝ) + 2) := div_pos h1mt_pos (by positivity)
    linarith
  have hseq_le : ∀ n : ℕ, seq n ≤ 1 := fun n ↦ by
    dsimp only [seq]
    have := div_le_self h1mt_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) n] : (1 : ℝ) ≤ n + 2)
    linarith
  have hseq_not : ∀ n : ℕ, γ (seq n) ∉ P := fun n hmem ↦ (hseq_gt n).not_ge
    (le_csSup hT_bdd ⟨⟨le_trans htStar_nonneg (hseq_gt n).le, hseq_le n⟩, hmem⟩)
  have hseq_viol : ∀ n : ℕ, ∃ S : Finset M.E,
      ((M.restrictSubtype M.E).rk (S : Set M.E) : ℝ) < ∑ e ∈ S, γ (seq n) e := by
    intro n; by_contra hall; push Not at hall; apply hseq_not n
    rw [mem_basePolytope_iff]
    refine ⟨fun e ↦ ?_, ?_, hall⟩
    · dsimp only [γ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hp0_0 : 0 ≤ p₀ e := (mem_basePolytope_bounds hp₀).1 e |>.1
      have hsn_0 : 0 ≤ seq n := le_trans htStar_nonneg (hseq_gt n).le
      have hsn_1 : 0 ≤ 1 - seq n := sub_nonneg.mpr (hseq_le n)
      nlinarith [hx0 e]
    · rw [restrictSubtype_rank_eq]
      have hp0_sum : ∑ i : M.E, p₀ i = (M.rank : ℝ) := by
        simpa [restrictSubtype_rank_eq] using sum_eq_rank_of_mem_basePolytope hp₀
      calc ∑ i : M.E, γ (seq n) i
          = (1 - seq n) * ∑ i : M.E, p₀ i + seq n * ∑ i : M.E, x i := by
            simp [γ, Finset.sum_add_distrib, ← Finset.mul_sum]
        _ = (M.rank : ℝ) := by rw [hp0_sum, hxsum]; ring
  choose S_seq hS_seq using hseq_viol
  obtain ⟨S, hS_inf⟩ := Finite.exists_infinite_fiber S_seq
  have hS_freq : ∃ᶠ n in Filter.atTop, S_seq n = S := by
    rw [Filter.frequently_atTop]; intro N
    obtain ⟨n, hn_mem, hn_gt⟩ :=
      ((Set.infinite_coe_iff.mp hS_inf).sdiff (Set.finite_Iic N)).nonempty
    exact ⟨n, (not_le.mp hn_gt).le, hn_mem⟩
  have htend_seq : Filter.Tendsto seq Filter.atTop (𝓝 tStar) := by
    have h0 : Filter.Tendsto (fun n : ℕ ↦ (1 - tStar) / ((n : ℝ) + 2)) Filter.atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [seq] using (tendsto_const_nhds (x := tStar)).add h0
  have htend_sum : ∀ U : Finset M.E,
      Filter.Tendsto (fun n : ℕ ↦ ∑ e ∈ U, γ (seq n) e) Filter.atTop (𝓝 (∑ e ∈ U, y e)) :=
    fun U ↦ by
      have hcomp : Continuous (fun t ↦ ∑ e ∈ U, γ t e) := by dsimp only [γ]; continuity
      exact (hcomp.continuousAt (x := tStar)).tendsto.comp htend_seq
  have hyS_eq : ∑ e ∈ S, y e = ((M.restrictSubtype M.E).rk (S : Set M.E) : ℝ) :=
    le_antisymm (sum_subset_le_rk_of_mem_basePolytope S hyP)
      (ge_of_tendsto_of_frequently (htend_sum S) (hS_freq.mono fun n hn ↦ by
        have hlt := hS_seq n; rw [hn] at hlt; exact hlt.le))
  obtain ⟨n₀, hn₀⟩ := hS_freq.exists
  have hsn₀_lt : ((M.restrictSubtype M.E).rk (S : Set M.E) : ℝ) < ∑ e ∈ S, γ (seq n₀) e := by
    have hlt := hS_seq n₀; rwa [hn₀] at hlt
  have hp₀S_le : ∑ e ∈ S, p₀ e ≤ ((M.restrictSubtype M.E).rk (S : Set M.E) : ℝ) :=
    sum_subset_le_rk_of_mem_basePolytope S hp₀
  have hxS_gt : ((M.restrictSubtype M.E).rk (S : Set M.E) : ℝ) < ∑ e ∈ S, x e := by
    have hy_expand : ∑ e ∈ S, y e = (1 - tStar) * ∑ e ∈ S, p₀ e + tStar * ∑ e ∈ S, x e := by
      simp [y, γ, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hsn₀_expand : ∑ e ∈ S, γ (seq n₀) e =
        (1 - seq n₀) * ∑ e ∈ S, p₀ e + seq n₀ * ∑ e ∈ S, x e := by
      simp [γ, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hdiff : 0 < (seq n₀ - tStar) * (∑ e ∈ S, x e - ∑ e ∈ S, p₀ e) := by linarith
    have hgt_p₀ : ∑ e ∈ S, p₀ e < ∑ e ∈ S, x e := by nlinarith [hseq_gt n₀]
    nlinarith
  exact ⟨y, hyP, S, hyS_eq, hxS_gt⟩

private lemma exists_isFlacet_rk_lt_of_not_mem_basePolytope (M : Matroid α)
    [M.Finite] [Fintype M.E] [M.Connected] {x : M.E → ℝ}
    (hx0 : ∀ e, 0 ≤ x e) (hxsum : ∑ e : M.E, x e = (M.rank : ℝ))
    (hxnot : x ∉ (M.restrictSubtype M.E).basePolytope) :
    ∃ F, IsFlacet M F ∧ (M.rk F : ℝ) < flatCoordLM M F x := by
  classical
  obtain ⟨y, hyP, S, hyS_eq, hxS_gt⟩ := exists_boundary_tight_violating_set hx0 hxsum hxnot
  have hclosure_prop : ∀ {Y : Set α}, Y ⊆ M.E → flatCoordLM M Y y = (M.rk Y : ℝ) →
      (M.rk Y : ℝ) < flatCoordLM M Y x →
      IsProperFlat M (M.closure Y) ∧ flatCoordLM M (M.closure Y) y = (M.rk (M.closure Y) : ℝ) ∧
        (M.rk (M.closure Y) : ℝ) < flatCoordLM M (M.closure Y) x := by
    intro Y hYE hyY hxY
    let F' : Set α := M.closure Y
    have hF'flat : M.IsFlat F' := M.isFlat_closure Y
    have hF'E : F' ⊆ M.E := hF'flat.subset_ground
    have hrkF' : M.rk F' = M.rk Y := rk_closure_eq M Y
    have hgf_sub : groundFinset M Y ⊆ groundFinset M F' := fun e he ↦
      mem_groundFinset_iff.mpr (M.subset_closure Y hYE (mem_groundFinset_iff.mp he))
    have hyF' : flatCoordLM M F' y = (M.rk F' : ℝ) := by
      have hle_gf := sum_subset_le_rk_of_mem_basePolytope (groundFinset M F') hyP
      rw [restrictSubtype_rk_groundFinset] at hle_gf
      refine le_antisymm (by rw [flatCoordLM_apply]; exact hle_gf) ?_
      rw [flatCoordLM_apply, hrkF', ← hyY, flatCoordLM_apply]
      exact Finset.sum_le_sum_of_subset_of_nonneg hgf_sub fun e _ _ ↦
        (mem_basePolytope_bounds hyP).1 e |>.1
    have hxF' : (M.rk F' : ℝ) < flatCoordLM M F' x := by
      rw [flatCoordLM_apply, hrkF']
      have hle : flatCoordLM M Y x ≤ ∑ e ∈ groundFinset M F', x e := by
        rw [flatCoordLM_apply]
        exact Finset.sum_le_sum_of_subset_of_nonneg hgf_sub fun e _ _ ↦ hx0 e
      linarith
    have hF'neE : F' ≠ M.E := fun hEq ↦ by
      have hgfE : groundFinset M M.E = Finset.univ := by ext e; simp [e.2]
      rw [flatCoordLM_apply, hEq, hgfE, rk_ground] at hxF'; linarith
    have hrkF'_pos : 0 < M.rk F' := by
      by_contra h0; have hrk0 : M.rk F' = 0 := Nat.eq_zero_of_not_pos h0
      have hF'0 : F' = ∅ := by
        by_contra hne0; have hne : F'.Nonempty := nonempty_iff_ne_empty.mpr hne0
        have hcard2 : 2 ≤ M.E.ncard := by
          obtain ⟨z, hz⟩ := hne
          obtain ⟨w, hw⟩ := sdiff_nonempty.mpr fun hsub ↦ hF'neE (Subset.antisymm hF'E hsub)
          have hzw : z ≠ w := fun h ↦ by have hwF' : w ∈ F' := h ▸ hz; exact hw.2 hwF'
          have hle := ncard_le_ncard (pair_subset (hF'E hz) hw.1) M.ground_finite
          rw [ncard_pair hzw] at hle; omega
        have := rk_pos_of_nonempty_of_connected hcard2 hF'E hne; omega
      have hgf0 : groundFinset M F' = ∅ := by ext e; simp [hF'0]
      rw [flatCoordLM_apply, hgf0, Finset.sum_empty, hrk0, Nat.cast_zero] at hxF'
      exact lt_irrefl 0 hxF'
    exact ⟨⟨hF'flat, hrkF'_pos, hF'neE⟩, hyF', hxF'⟩
  let X : Set α := (↑) '' (S : Set M.E)
  have hXE : X ⊆ M.E := by rintro _ ⟨e, _, rfl⟩; exact e.2
  have hgfX : groundFinset M X = S := by
    ext e; simp only [mem_groundFinset_iff, X, mem_image, Finset.mem_coe, Subtype.exists,
      exists_and_right, exists_eq_right]
    exact ⟨fun ⟨_, heS⟩ ↦ heS, fun heS ↦ ⟨e.2, heS⟩⟩
  have hrkX : M.rk X = (M.restrictSubtype M.E).rk (S : Set M.E) := by
    rw [← hgfX, restrictSubtype_rk_groundFinset]
  let 𝒱 : Set (Set α) := {F : Set α | IsProperFlat M F ∧
    flatCoordLM M F y = (M.rk F : ℝ) ∧ (M.rk F : ℝ) < flatCoordLM M F x}
  have h𝒱_fin : 𝒱.Finite := M.ground_finite.powerset.subset fun _ h ↦ h.1.subset_ground
  let ℱ : Finset (Set α) := h𝒱_fin.toFinset
  have hF₀_mem : M.closure X ∈ ℱ := h𝒱_fin.mem_toFinset.mpr
    (hclosure_prop hXE (by rw [flatCoordLM_apply, hgfX, hrkX, hyS_eq])
      (by rw [flatCoordLM_apply, hgfX, hrkX]; exact hxS_gt))
  obtain ⟨F, hF_mem, hF_max⟩ := Finset.exists_max_image ℱ (fun G ↦ affineDim (flatFace M G))
    ⟨M.closure X, hF₀_mem⟩
  obtain ⟨⟨hFflat, hrF_pos, hFneE⟩, hyF, hxF⟩ := h𝒱_fin.mem_toFinset.mp hF_mem
  have hFE : F ⊆ M.E := hFflat.subset_ground
  have hconnF : (M ↾ F).Connected := by
    by_contra hnot_conn
    have hnot := (connected_iff (M ↾ F)).not.mp hnot_conn; push Not at hnot
    obtain ⟨A, hAsep, hAne, hAneF⟩ := hnot
    rw [restrict_ground_eq] at hAneF
    have hAF : A ⊆ F := by have := hAsep.subset_ground; rwa [restrict_ground_eq] at this
    have hBne : (F \ A).Nonempty := sdiff_nonempty.mpr fun hsub ↦ hAneF (Subset.antisymm hAF hsub)
    have hrk_AB : M.rk A + M.rk (F \ A) = M.rk F := by
      have h1 := (isSeparator_iff_rk_add_rk_compl_eq_rank.mp hAsep).2
      rw [restrict_ground_eq, restrict_rk_eq', restrict_rk_eq', ← rk_ground, restrict_ground_eq,
        restrict_rk_eq', inter_self, inter_eq_self_of_subset_left hAF,
        inter_eq_self_of_subset_left sdiff_subset] at h1; exact h1
    have hstep : ∀ {Y₁ Y₂ : Set α}, Y₁.Nonempty → Y₂.Nonempty → Y₁ ∪ Y₂ = F →
        Disjoint Y₁ Y₂ → M.rk Y₁ + M.rk Y₂ = M.rk F →
        (M.rk Y₁ : ℝ) < flatCoordLM M Y₁ x → False := by
      intro Y₁ Y₂ hY₁ne hY₂ne hun hdj hrk_sum hxY₁
      have hY₁F : Y₁ ⊆ F := hun ▸ subset_union_left
      have hY₂F : Y₂ ⊆ F := hun ▸ subset_union_right
      have hY₁E : Y₁ ⊆ M.E := hY₁F.trans hFE
      have hY₂E : Y₂ ⊆ M.E := hY₂F.trans hFE
      have hY₂_eq : F \ Y₁ = Y₂ := by rw [← hun, union_sdiff_left, hdj.sdiff_eq_right]
      have hyY₁ : flatCoordLM M Y₁ y = (M.rk Y₁ : ℝ) := by
        have hle₁ := sum_subset_le_rk_of_mem_basePolytope (groundFinset M Y₁) hyP
        have hle₂ := sum_subset_le_rk_of_mem_basePolytope (groundFinset M Y₂) hyP
        rw [restrictSubtype_rk_groundFinset] at hle₁ hle₂
        have hsum_y : flatCoordLM M Y₁ y + flatCoordLM M Y₂ y = flatCoordLM M F y := by
          simp only [flatCoordLM_apply]
          have hgf_un : groundFinset M F = groundFinset M Y₁ ∪ groundFinset M Y₂ := by
            ext e; simp [← hun]
          rw [hgf_un, Finset.sum_union (Finset.disjoint_left.mpr fun e h1 h2 ↦
            disjoint_left.mp hdj (mem_groundFinset_iff.mp h1) (mem_groundFinset_iff.mp h2))]
        simp only [flatCoordLM_apply] at hyF hsum_y ⊢
        have : (M.rk Y₁ : ℝ) + (M.rk Y₂ : ℝ) = (M.rk F : ℝ) := by exact_mod_cast hrk_sum
        linarith
      have hF'_mem : M.closure Y₁ ∈ ℱ := h𝒱_fin.mem_toFinset.mpr (hclosure_prop hY₁E hyY₁ hxY₁)
      have hY₂_subC : Y₂ ⊆ (M ／ Y₁).E := by
        rw [contract_ground]; exact fun e he ↦ ⟨hY₂E he, fun h1 ↦ disjoint_left.mp hdj h1 he⟩
      have hnot_sepY₂ : ¬ (M ／ Y₁).IsSeparator Y₂ := by
        intro hsep
        have h1 := (isSeparator_iff_rk_add_rk_compl_eq_rank.mp hsep).2
        have hcompl : (M ／ Y₁).E \ Y₂ = M.E \ F := by
          rw [contract_ground, ← hY₂_eq]; ext a; simp only [mem_sdiff]; tauto
        rw [hcompl] at h1
        have hc1 := M.contract_rk_add_rk_eq Y₁ Y₂; rw [union_comm Y₂ Y₁, hun] at hc1
        have hc2 := M.contract_rk_add_rk_eq Y₁ (M.E \ F)
        have hu2 : Y₁ ∪ (M.E \ F) = M.E \ Y₂ := by
          rw [← hY₂_eq]; ext a; simp only [mem_sdiff, mem_union]; tauto
        rw [union_comm (M.E \ F) Y₁, hu2] at hc2
        have hc3 := M.contract_rk_add_rk_eq Y₁ (M ／ Y₁).E
        rw [rk_ground, contract_ground, union_comm (M.E \ Y₁) Y₁, union_sdiff_cancel hY₁E,
          rk_ground] at hc3
        have hsepM : M.IsSeparator Y₂ :=
          isSeparator_iff_rk_add_rk_compl_eq_rank.mpr ⟨hY₂E, by omega⟩
        exact hsepM.eq_empty_or_eq_ground.elim (fun h0 ↦ hY₂ne.ne_empty h0)
          (fun hE ↦ hFneE (Subset.antisymm hFE (hE ▸ hY₂F)))
      have _ : (M ↾ F).Finite := ⟨M.set_finite F hFE⟩
      have _ : (M ／ Y₁).Finite := ⟨M.ground_finite.sdiff⟩
      have _ : Finite (((M ↾ (Y₁ ∪ Y₂)).E \ Y₁ : Set α)) :=
        ((M.set_finite (Y₁ ∪ Y₂) (hun ▸ hFE)).sdiff).to_subtype
      have hsep_Y₁F : (M ↾ F).IsSeparator Y₁ :=
        isSeparator_iff_rk_add_rk_compl_eq_rank.mpr ⟨by rw [restrict_ground_eq]; exact hY₁F, by
          rw [restrict_ground_eq, restrict_rk_eq', hY₂_eq, restrict_rk_eq', ← rk_ground,
            restrict_ground_eq, restrict_rk_eq', inter_self,
            inter_eq_self_of_subset_left hY₁F, inter_eq_self_of_subset_left hY₂F]; exact hrk_sum⟩
      have hdim_F : ((M ↾ F).restrictSubtype F).basePolytopeDim =
          ((M ↾ Y₁).restrictSubtype Y₁).basePolytopeDim +
            ((M ↾ Y₂).restrictSubtype Y₂).basePolytopeDim := by
        have hd := basePolytopeDim_of_isSeparator_restrictSubtype hsep_Y₁F
        rw [restrict_ground_eq, hY₂_eq] at hd
        rw [hd, basePolytopeDim_restrict_restrict_eq M hY₁F,
          basePolytopeDim_restrict_restrict_eq M hY₂F]
      have hcon_dim_eq :
          (((M ↾ F) ／ Y₁).restrictSubtype ((M ↾ F).E \ Y₁)).basePolytopeDim =
            ((M ↾ Y₂).restrictSubtype Y₂).basePolytopeDim :=
        basePolytopeDim_restrictSubtype_congr
          (by rw [← hsep_Y₁F.delete_eq_contract, delete_eq_restrict, restrict_ground_eq, hY₂_eq,
            restrict_restrict_eq M hY₂F])
          (by rw [restrict_ground_eq, hY₂_eq])
      have hlt_C := basePolytopeDim_restrict_add_contract_lt_of_not_isSeparator hY₂_subC hnot_sepY₂
      rw [← (restrictUnionContractIsoContractRestrict M Y₁ Y₂ hdj).basePolytopeDim_eq,
        basePolytopeDim_contract_contract_eq M Y₁ Y₂, hun, hcon_dim_eq,
        basePolytopeDim_restrictSubtype_congr rfl (contract_ground M Y₁)] at hlt_C
      have hdim_lt : affineDim (flatFace M F) < affineDim (flatFace M (M.closure Y₁)) := by
        have hle_F' := affineDim_mono (flatFace_subset_flatFace_closure hY₁E)
        rw [affineDim_flatFace_eq M hFE, hdim_F] at *
        rw [affineDim_flatFace_eq M hY₁E] at hle_F'; omega
      exact hdim_lt.not_ge (hF_max (M.closure Y₁) hF'_mem)
    have hsum_x : flatCoordLM M A x + flatCoordLM M (F \ A) x = flatCoordLM M F x := by
      simp only [flatCoordLM_apply]
      have hgf_un : groundFinset M F = groundFinset M A ∪ groundFinset M (F \ A) := by
        ext e; simp only [mem_groundFinset_iff, Finset.mem_union]
        exact ⟨fun hf ↦ (em (e.1 ∈ A)).elim Or.inl fun hna ↦ Or.inr ⟨hf, hna⟩,
          fun h ↦ h.elim (fun ha ↦ hAF ha) And.left⟩
      rw [hgf_un, Finset.sum_union (Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
        simp only [mem_groundFinset_iff] at h1 h2; exact h2.2 h1)]
    have hrk_ABR : (M.rk A : ℝ) + (M.rk (F \ A) : ℝ) = (M.rk F : ℝ) := by exact_mod_cast hrk_AB
    by_cases hltA : (M.rk A : ℝ) < flatCoordLM M A x
    · exact hstep hAne hBne (union_sdiff_cancel hAF) disjoint_sdiff_right hrk_AB hltA
    · exact hstep hBne hAne (by rw [union_comm]; exact union_sdiff_cancel hAF)
        disjoint_sdiff_left (by omega) (by linarith)
  have hconnC : (M ／ F).Connected := by
    by_contra hnot_conn
    have hnot := (connected_iff (M ／ F)).not.mp hnot_conn; push Not at hnot
    obtain ⟨B, hBsep, hBne, hBneC⟩ := hnot
    rw [contract_ground] at hBneC
    have hBC : B ⊆ M.E \ F := by have := hBsep.subset_ground; rwa [contract_ground] at this
    have hCne : ((M.E \ F) \ B).Nonempty :=
      sdiff_nonempty.mpr fun hsub ↦ hBneC (Subset.antisymm hBC hsub)
    have hrk_BC : (M ／ F).rk B + (M ／ F).rk ((M.E \ F) \ B) = (M ／ F).rank := by
      have h1 := (isSeparator_iff_rk_add_rk_compl_eq_rank.mp hBsep).2
      rw [contract_ground] at h1; exact h1
    have hstep : ∀ {W₁ W₂ : Set α}, W₁.Nonempty → W₂.Nonempty → W₁ ∪ W₂ = M.E \ F →
        Disjoint W₁ W₂ → (M ／ F).IsSeparator W₁ →
        (M ／ F).rk W₁ + (M ／ F).rk W₂ = (M ／ F).rank →
        (M.rk (F ∪ W₁) : ℝ) < flatCoordLM M (F ∪ W₁) x → False := by
      intro W₁ W₂ hW₁ne hW₂ne hun hdj hsepW₁ hrkW_sum hxW₁
      have hW₁C : W₁ ⊆ M.E \ F := hun ▸ subset_union_left
      have hW₂C : W₂ ⊆ M.E \ F := hun ▸ subset_union_right
      have hW₁E : W₁ ⊆ M.E := hW₁C.trans sdiff_subset
      have hW₂E : W₂ ⊆ M.E := hW₂C.trans sdiff_subset
      have hW₂_eq : (M.E \ F) \ W₁ = W₂ := by rw [← hun, union_sdiff_left, hdj.sdiff_eq_right]
      have hFW₁E : F ∪ W₁ ⊆ M.E := union_subset hFE hW₁E
      have hrk_FW : M.rk (F ∪ W₁) + M.rk (F ∪ W₂) = M.rk F + M.rank := by
        have hc1 := M.contract_rk_add_rk_eq F W₁; rw [union_comm W₁ F] at hc1
        have hc2 := M.contract_rk_add_rk_eq F W₂; rw [union_comm W₂ F] at hc2
        have hc3 := M.contract_rk_add_rk_eq F (M ／ F).E
        rw [rk_ground, contract_ground, sdiff_union_of_subset hFE, rk_ground] at hc3; omega
      have hyFW₁ : flatCoordLM M (F ∪ W₁) y = (M.rk (F ∪ W₁) : ℝ) := by
        have hle₁ := sum_subset_le_rk_of_mem_basePolytope (groundFinset M (F ∪ W₁)) hyP
        have hle₂ := sum_subset_le_rk_of_mem_basePolytope (groundFinset M (F ∪ W₂)) hyP
        rw [restrictSubtype_rk_groundFinset] at hle₁ hle₂
        have hsum_y : flatCoordLM M (F ∪ W₁) y + flatCoordLM M (F ∪ W₂) y =
            flatCoordLM M F y + (M.rank : ℝ) := by
          simp only [flatCoordLM_apply]
          have hgf_un : groundFinset M (F ∪ W₁) ∪ groundFinset M (F ∪ W₂) = Finset.univ := by
            ext e; simp only [Finset.mem_union, mem_groundFinset_iff, Finset.mem_univ, iff_true]
            by_cases heF : e.1 ∈ F
            · exact Or.inl (Or.inl heF)
            · have : e.1 ∈ M.E \ F := ⟨e.2, heF⟩; rw [← hun] at this
              exact this.elim (fun h ↦ Or.inl (Or.inr h)) (fun h ↦ Or.inr (Or.inr h))
          have hgf_in : groundFinset M (F ∪ W₁) ∩ groundFinset M (F ∪ W₂) = groundFinset M F := by
            ext e; simp only [Finset.mem_inter, mem_groundFinset_iff, mem_union]
            refine ⟨fun ⟨h1, h2⟩ ↦ h1.elim id fun hw1 ↦ h2.elim id fun hw2 ↦
              False.elim (disjoint_left.mp hdj hw1 hw2), fun hf ↦ ⟨Or.inl hf, Or.inl hf⟩⟩
          rw [← Finset.sum_union_inter, hgf_un, hgf_in,
            show ∑ e : M.E, y e = (M.rank : ℝ) by
              simpa [restrictSubtype_rank_eq] using sum_eq_rank_of_mem_basePolytope hyP]; ring
        simp only [flatCoordLM_apply] at hyF hsum_y ⊢
        have : (M.rk (F ∪ W₁) : ℝ) + (M.rk (F ∪ W₂) : ℝ) = (M.rk F : ℝ) + (M.rank : ℝ) := by
          exact_mod_cast hrk_FW
        linarith
      have hF'_mem : M.closure (F ∪ W₁) ∈ ℱ :=
        h𝒱_fin.mem_toFinset.mpr (hclosure_prop hFW₁E hyFW₁ hxW₁)
      have hdj_FW₁ : Disjoint F W₁ := disjoint_left.mpr fun _ haF haW ↦ (hW₁C haW).2 haF
      have hEqW₁ : (M ↾ (F ∪ W₁)).E \ F = W₁ := by
        rw [restrict_ground_eq, union_sdiff_left, hdj_FW₁.sdiff_eq_right]
      have hnot_sepF : ¬ (M ↾ (F ∪ W₁)).IsSeparator F := by
        intro hsep
        have h1 := (isSeparator_iff_rk_add_rk_compl_eq_rank.mp hsep).2
        rw [hEqW₁, restrict_rk_eq' M (F ∪ W₁) F, restrict_rk_eq' M (F ∪ W₁) W₁, ← rk_ground,
          restrict_ground_eq, restrict_rk_eq' M (F ∪ W₁) (F ∪ W₁), inter_self (F ∪ W₁),
          inter_eq_self_of_subset_left (subset_union_left : F ⊆ F ∪ W₁),
          inter_eq_self_of_subset_left (subset_union_right : W₁ ⊆ F ∪ W₁)] at h1
        have hc1 := M.contract_rk_add_rk_eq F W₁
        have hcomplW₁ : M.E \ W₁ = F ∪ W₂ := by
          ext a; simp only [mem_sdiff, mem_union]
          refine ⟨fun ⟨haE, hnW₁⟩ ↦ (em (a ∈ F)).elim Or.inl fun hnF ↦ ?_,
            fun h ↦ h.elim (fun haF ↦ ⟨hFE haF, fun h1 ↦ (hW₁C h1).2 haF⟩)
              (fun haW₂ ↦ ⟨hW₂E haW₂, fun h1 ↦ disjoint_left.mp hdj h1 haW₂⟩)⟩
          have : a ∈ M.E \ F := ⟨haE, hnF⟩; rw [← hun] at this
          exact Or.inr (this.resolve_left hnW₁)
        have hsepM : M.IsSeparator W₁ :=
          isSeparator_iff_rk_add_rk_compl_eq_rank.mpr ⟨hW₁E, by rw [hcomplW₁]; omega⟩
        exact hsepM.eq_empty_or_eq_ground.elim (fun h0 ↦ hW₁ne.ne_empty h0) fun hE ↦ by
          have hFne : F.Nonempty := nonempty_iff_ne_empty.mpr fun h0 ↦ by
            rw [h0, rk_empty] at hrF_pos; omega
          obtain ⟨f, hfF⟩ := hFne
          exact (hW₁C (hE.symm ▸ hFE hfF)).2 hfF
      have _ : (M ↾ (F ∪ W₁)).Finite := ⟨M.set_finite (F ∪ W₁) hFW₁E⟩
      have _ : (M ／ F).Finite := ⟨M.ground_finite.sdiff⟩
      have _ : Finite (((M ↾ (F ∪ W₁)).E \ F : Set α)) :=
        ((M.set_finite (F ∪ W₁) hFW₁E).sdiff).to_subtype
      have hlt_F := basePolytopeDim_restrict_add_contract_lt_of_not_isSeparator
        (by rw [restrict_ground_eq]; exact subset_union_left : F ⊆ (M ↾ (F ∪ W₁)).E) hnot_sepF
      rw [basePolytopeDim_restrict_restrict_eq M subset_union_left,
        (restrictUnionContractIsoContractRestrict M F W₁ hdj_FW₁).basePolytopeDim_eq] at hlt_F
      have hresW₂_dim :
          (((M ／ F) ↾ W₂).restrictSubtype W₂).basePolytopeDim =
            ((M ／ (F ∪ W₁)).restrictSubtype (M.E \ (F ∪ W₁))).basePolytopeDim :=
        (basePolytopeDim_restrictSubtype_congr
          (by rw [← hW₂_eq, ← contract_ground, ← delete_eq_restrict, hsepW₁.delete_eq_contract])
          (by rw [← hW₂_eq, ← contract_ground])).trans
          (basePolytopeDim_contract_contract_eq M F W₁)
      have hdim_C := basePolytopeDim_of_isSeparator_restrictSubtype hsepW₁
      rw [contract_ground, hW₂_eq, hresW₂_dim] at hdim_C
      have hle_F' := affineDim_mono (flatFace_subset_flatFace_closure hFW₁E)
      have hdim_lt : affineDim (flatFace M F) < affineDim (flatFace M (F ∪ W₁)) := by
        rw [restrict_ground_eq] at hlt_F
        rw [affineDim_flatFace_eq M hFE, affineDim_flatFace_eq M hFW₁E, hdim_C]; omega
      exact (hdim_lt.trans_le hle_F').not_ge (hF_max (M.closure (F ∪ W₁)) hF'_mem)
    have hsum_x : flatCoordLM M (F ∪ B) x + flatCoordLM M (F ∪ ((M.E \ F) \ B)) x =
        flatCoordLM M F x + (M.rank : ℝ) := by
      simp only [flatCoordLM_apply]
      have hgf_un : groundFinset M (F ∪ B) ∪ groundFinset M (F ∪ ((M.E \ F) \ B)) =
          Finset.univ := by
        ext e; simp only [Finset.mem_union, mem_groundFinset_iff, Finset.mem_univ, iff_true]
        by_cases heF : e.1 ∈ F
        · exact Or.inl (Or.inl heF)
        · by_cases heB : e.1 ∈ B
          · exact Or.inl (Or.inr heB)
          · exact Or.inr (Or.inr ⟨⟨e.2, heF⟩, heB⟩)
      have hgf_in : groundFinset M (F ∪ B) ∩ groundFinset M (F ∪ ((M.E \ F) \ B)) =
          groundFinset M F := by
        ext e; simp only [Finset.mem_inter, mem_groundFinset_iff, mem_union, mem_sdiff]; tauto
      rw [← Finset.sum_union_inter, hgf_un, hgf_in]; linarith
    have hrk_BC_tot : (M.rk (F ∪ B) : ℝ) + (M.rk (F ∪ ((M.E \ F) \ B)) : ℝ) =
        (M.rk F : ℝ) + (M.rank : ℝ) := by
      have hc1 := M.contract_rk_add_rk_eq F B; rw [union_comm B F] at hc1
      have hc2 := M.contract_rk_add_rk_eq F ((M.E \ F) \ B)
      rw [union_comm ((M.E \ F) \ B) F] at hc2
      have hc3 := M.contract_rk_add_rk_eq F (M ／ F).E
      rw [rk_ground, contract_ground, sdiff_union_of_subset hFE, rk_ground] at hc3
      exact_mod_cast (by omega : M.rk (F ∪ B) + M.rk (F ∪ ((M.E \ F) \ B)) = M.rk F + M.rank)
    by_cases hltB : (M.rk (F ∪ B) : ℝ) < flatCoordLM M (F ∪ B) x
    · exact hstep hBne hCne (union_sdiff_cancel hBC) disjoint_sdiff_right hBsep hrk_BC hltB
    · have hun_CB : ((M.E \ F) \ B) ∪ B = M.E \ F := by
        rw [union_comm]; exact union_sdiff_cancel hBC
      have hsepC : (M ／ F).IsSeparator ((M.E \ F) \ B) := by
        have := hBsep.compl; rwa [contract_ground] at this
      exact hstep hCne hBne hun_CB disjoint_sdiff_left hsepC (by omega) (by linarith)
  exact ⟨F, (isFlacet_iff_isProperFlat_connected M F).mpr
    ⟨⟨hFflat, hrF_pos, hFneE⟩, hconnF, hconnC⟩, hxF⟩

/-- **Flacet-Inequality Characterization of the Base Polytope**: on a finite connected matroid `M`,
a point `x : M.E → ℝ` belongs to `(M.restrictSubtype M.E).basePolytope` if and only if
`x ∈ baseHullCube M` and `flatCoordLM M F x ≤ (M.rk F : ℝ)` for every flacet `F` of `M`. -/
theorem mem_basePolytope_iff_forall_isFlacet (M : Matroid α) [M.Finite] [M.Connected]
    (x : M.E → ℝ) :
    x ∈ (M.restrictSubtype M.E).basePolytope ↔
      x ∈ baseHullCube M ∧ ∀ F, IsFlacet M F → flatCoordLM M F x ≤ (M.rk F : ℝ) := by
  have hfinE : Fintype M.E := M.ground_finite.fintype
  refine ⟨fun hx ↦ ⟨basePolytope_subset_baseHullCube M hx, fun F _ ↦ ?_⟩, fun ⟨hcube, hfl⟩ ↦ ?_⟩
  · rw [flatCoordLM_apply, ← restrictSubtype_rk_groundFinset]
    exact sum_subset_le_rk_of_mem_basePolytope (groundFinset M F) hx
  · by_contra hxnot
    have hxsum : ∑ e : M.E, x e = (M.rank : ℝ) := by
      have h1 := (mem_baseHullCube_iff_forall_connectedComponents.mp hcube).2
      rcases M.E.eq_empty_or_nonempty with hE0 | hEne
      · have : IsEmpty M.E := ⟨fun ⟨a, ha⟩ ↦ by simp [hE0] at ha⟩
        have hrank0 : (M.rank : ℝ) = 0 := by rw [← rk_ground, hE0, rk_empty, Nat.cast_zero]
        simp [hrank0]
      · rw [connectedComponents_of_connected (K := M) hEne] at h1
        have hE := h1 M.E (mem_singleton M.E)
        rwa [show groundFinset M M.E = Finset.univ by ext e; simp [e.2], rk_ground] at hE
    obtain ⟨F, hF, hlt⟩ := exists_isFlacet_rk_lt_of_not_mem_basePolytope M
      (fun e ↦ (mem_baseHullCube_iff.mp hcube).2 e |>.1) hxsum hxnot
    exact hlt.not_ge (hfl F hF)

/-- Every dependent subset `I ⊆ M.E` of cardinality `M.rank` in a finite connected matroid `M`
exceeds the rank of at least one flacet `F` (`M.rk F < (I ∩ F).ncard`). -/
theorem exists_isFlacet_rk_lt_of_not_indep (M : Matroid α) [M.Finite] [M.Connected]
    {I : Set α} (hIE : I ⊆ M.E) (hIcard : I.ncard = M.rank) (hnot : ¬ M.Indep I) :
    ∃ F, IsFlacet M F ∧ M.rk F < (I ∩ F).ncard := by
  have hfinE : Fintype M.E := M.ground_finite.fintype
  let I₀ : Set M.E := (↑) ⁻¹' I
  have hI₀_img : ((↑) '' I₀ : Set α) = I := image_preimage_eq_iff.mpr (by simpa using hIE)
  let x₀ : M.E → ℝ := baseIndicator I₀
  have hxnot : x₀ ∉ (M.restrictSubtype M.E).basePolytope := by
    intro hxP
    have hx_ext : x₀ ∈ (M.restrictSubtype M.E).basePolytope.extremePoints ℝ :=
      mem_extremePoints_of_zero_one (fun _ hz ↦ (mem_basePolytope_bounds hz).1) hxP
        fun e ↦ by by_cases he : e ∈ I₀ <;> simp [x₀, he]
    rw [extremePoints_basePolytope_eq] at hx_ext
    obtain ⟨B₀, hB₀, hEq⟩ := hx_ext
    have hI₀B₀ : I₀ = B₀ := by
      ext e; have hce := congr_fun hEq e
      by_cases heB : e ∈ B₀ <;> by_cases heI : e ∈ I₀ <;> simp [x₀, heB, heI] at hce ⊢
    exact hnot ((hI₀_img ▸ restrictSubtype_ground_isBase_iff.mp (hI₀B₀ ▸ hB₀)).indep)
  have hxsum : ∑ e : M.E, x₀ e = (M.rank : ℝ) := by
    rw [sum_baseIndicator, ← Set.ncard_image_of_injective I₀ Subtype.val_injective, hI₀_img]
    exact_mod_cast hIcard
  obtain ⟨F, hF, hlt⟩ := exists_isFlacet_rk_lt_of_not_mem_basePolytope M
    (fun e ↦ baseIndicator_nonneg I₀ e) hxsum hxnot
  rw [flatCoordLM_apply, sum_baseIndicator_finset, ncard_inter_groundFinset_eq, hI₀_img] at hlt
  exact ⟨F, hF, by exact_mod_cast hlt⟩

/-- **Theorem 11 ( , connected case)**: a finite connected
matroid `M` is a split matroid if and only if it is an elementary split matroid. -/
theorem isSplitMatroid_iff_isElementarySplit_of_connected (M : Matroid α)
    [M.Finite] [M.Connected] :
    IsSplitMatroid M ↔ IsElementarySplit M := by
  have hfinE : Fintype M.E := M.ground_finite.fintype
  constructor
  · intro hM; rw [isSplitMatroid_iff] at hM
    let 𝒮 : Set (Set α) := {F : Set α | IsSplitFlacet M F}
    have h𝒮_fin : 𝒮.Finite := M.ground_finite.powerset.subset fun _ h ↦ h.isFlacet.subset_ground
    have : Finite 𝒮 := h𝒮_fin.to_subtype
    let e : Fin 𝒮.ncard ≃ 𝒮 := (Finite.equivFinOfCardEq (by simp)).symm
    let H : Fin 𝒮.ncard → Set α := fun i ↦ (e i).1
    let rH : Fin 𝒮.ncard → ℕ := fun i ↦ M.rk (H i)
    have h1 : HypergraphSplitH1 M.E H M.rank rH := by
      refine ⟨fun i ↦ (e i).2.isFlacet.subset_ground, ?_, fun i j hij ↦ ?_⟩
      · rw [← rk_ground]; exact rk_le_ncard M.ground_finite
      · have hne : H i ≠ H j := fun h ↦ hij (e.injective (Subtype.ext h))
        have hcomp := hM (H i) (H j) (e i).2 (e j).2 hne
        rw [areCompatibleSplitHyperplanes_iff,
          coe_affineSpan_baseHullCube_inter_flatHyperplane_eq M (e i).2,
          coe_affineSpan_baseHullCube_inter_flatHyperplane_eq M (e j).2] at hcomp
        have hcomp' : AreCompatibleSplitHyperplanes (baseHullCube M)
            (flatHyperplane M (H i)) (flatHyperplane M (H j)) := by
          rw [areCompatibleSplitHyperplanes_iff, disjoint_left]
          intro x ⟨hx₁, hx₂⟩ hxint
          have hx_aff : x ∈ (affineSpan ℝ (baseHullCube M) : Set (M.E → ℝ)) :=
            subset_affineSpan ℝ _ (intrinsicInterior_subset hxint)
          exact disjoint_left.mp hcomp ⟨⟨hx_aff, hx₁⟩, ⟨hx_aff, hx₂⟩⟩ hxint
        exact (areCompatibleSplitHyperplanes_iff_ncard_inter_le M (e i).2 (e j).2 hne).mp hcomp'
    have h2 : HypergraphSplitH2 M.E H M.rank rH := fun i ↦ by
      have := M.rank_le_rk_add_rk_compl (H i)
      have := rk_le_ncard (M := M) (X := M.E \ H i) M.ground_finite.sdiff
      dsimp only [rH]; omega
    let N := elementarySplitOfHypergraph M.ground_finite H M.rank rH h1
    have hN_rank : N.rank = M.rank :=
      elementarySplitOfHypergraph_rank_eq_of_h2 M.ground_finite H M.rank rH h1 h2
    refine ⟨inferInstance, 𝒮.ncard, H, M.rank, rH, h1, ext_indep rfl fun I hIE ↦ ?_⟩
    refine ⟨fun hI ↦ (elementarySplitOfHypergraph_indep_iff M.ground_finite H M.rank rH h1).mpr
      ⟨hIE, ?_, fun i ↦ ?_⟩, fun hI_N ↦ ?_⟩
    · rw [← hI.rk_eq_ncard]; exact M.rk_le_rank I
    · rw [← (hI.subset inter_subset_left).rk_eq_ncard]; exact M.rk_mono inter_subset_right
    · obtain ⟨B, hB, hIB⟩ := hI_N.exists_isBase_superset
      obtain ⟨hBE, _, hBH⟩ :=
        (elementarySplitOfHypergraph_indep_iff M.ground_finite H M.rank rH h1).mp hB.indep
      have hB_ind : M.Indep B := by
        by_contra hnot
        obtain ⟨F, hF, hlt⟩ := exists_isFlacet_rk_lt_of_not_indep M hBE
          (hB.ncard_eq_rank.trans hN_rank) hnot
        have hFcard : 2 ≤ F.ncard := by
          obtain ⟨⟨_, hrF_pos, _⟩, _, _⟩ := (isFlacet_iff_isProperFlat_connected M F).mp hF
          have hle : (B ∩ F).ncard ≤ F.ncard :=
            ncard_le_ncard inter_subset_right (M.set_finite F hF.subset_ground)
          omega
        have hFsplit : IsSplitFlacet M F := (isSplitFlacet_iff_two_le_ncard M hF).mpr hFcard
        let i : Fin 𝒮.ncard := e.symm ⟨F, hFsplit⟩
        have hHi : H i = F := congr_arg Subtype.val (e.apply_symm_apply ⟨F, hFsplit⟩)
        have hi : (B ∩ H i).ncard ≤ M.rk (H i) := hBH i
        rw [hHi] at hi; omega
      exact hB_ind.subset hIB
  · intro hM; rw [isSplitMatroid_iff]
    obtain ⟨q, H, rH, hnr, hEq⟩ := hM.exists_nonRedundantSplitRep
    intro F G hF hG hFG
    have h_eq_Hi : ∀ {Z : Set α}, IsSplitFlacet M Z → ∃ i : Fin q, Z = H i ∧ M.rk Z = rH i := by
      intro Z hZ
      obtain ⟨⟨hZflat, hrZ_pos, hZneE⟩, _, _⟩ :=
        (isFlacet_iff_isProperFlat_connected M Z).mp hZ.1
      have hZE : Z ⊆ M.E := hZflat.subset_ground
      have hZfin : Z.Finite := M.set_finite Z hZE
      have hZcyc : M.IsCyclic Z := (isSplitFlacet_iff_isCyclic M hZ.1).mp hZ
      have hZne : Z.Nonempty := nonempty_iff_ne_empty.mpr fun h0 ↦ by
        rw [h0, rk_empty] at hrZ_pos; omega
      have hrZ_lt_Z : M.rk Z < Z.ncard := isCyclic_rk_lt_ncard_of_nonempty hZcyc hZne
      have hrZ_lt_r : M.rk Z < M.rank := by
        refine lt_of_le_of_ne (M.rk_le_rank Z) fun hrEq ↦ hZneE ?_
        obtain ⟨B, hB⟩ := M.exists_isBasis Z hZE
        have hBbase : M.IsBase B := hB.indep.isBase_of_forall_insert fun e ⟨heE, heB⟩ hI ↦ by
          have hle := M.rk_mono (insert_subset heE (hB.subset.trans hZE))
          rw [hI.rk_eq_ncard, ncard_insert_of_notMem heB (M.set_finite B (hB.subset.trans hZE)),
            ← hB.rk_eq_ncard, hrEq, ← rk_ground] at hle
          omega
        exact Subset.antisymm hZE
          (hBbase.closure_eq ▸ hZflat.closure ▸ M.closure_subset_closure hB.subset)
      have hrk_Z_eq : (elementarySplitOfHypergraph M.ground_finite H M.rank rH hnr.1).rk Z =
          M.rk Z := by rw [← hEq]
      obtain ⟨_, _, _, hcases⟩ :=
        elementarySplitOfHypergraph_rk_le_and_eq M.ground_finite H M.rank rH hnr.1 hZE
      rw [hrk_Z_eq] at hcases
      rcases hcases with hmin | ⟨i, hi⟩
      · omega
      · have hZ_sub_Hi : Z ⊆ H i := fun e heZ ↦ by_contra fun heHi ↦ by
          have hrk_del : M.rk (Z \ {e}) = M.rk Z := by
            obtain ⟨C, hC, hCZ, heC⟩ := mem_cyclicCore_iff.mp (hZcyc.cyclicCore_eq.symm ▸ heZ)
            have hecl : e ∈ M.closure (Z \ {e}) :=
              M.closure_mono (sdiff_subset_sdiff_left hCZ)
                (hC.mem_closure_sdiff_singleton_of_mem heC)
            have h1 := (mem_closure_iff_rk_insert_eq (M.isRkFinite_set _) (hZE heZ)).mp hecl
            rw [insert_sdiff_singleton, insert_eq_of_mem heZ] at h1; exact h1.symm
          obtain ⟨_, _, hle_all, _⟩ := elementarySplitOfHypergraph_rk_le_and_eq M.ground_finite H
            M.rank rH hnr.1 (sdiff_subset.trans hZE : Z \ {e} ⊆ M.E)
          rw [← hEq] at hle_all
          have hle_i : M.rk (Z \ {e}) ≤ ((Z \ {e}) \ H i).ncard + rH i := hle_all i
          have hcard_sdiff : ((Z \ {e}) \ H i).ncard + 1 = (Z \ H i).ncard := by
            rw [Set.sdiff_sdiff_comm]
            exact ncard_sdiff_singleton_add_one ⟨heZ, heHi⟩ hZfin.sdiff
          omega
        have hrZ_rH : M.rk Z = rH i := by
          rw [hi, sdiff_eq_empty.mpr hZ_sub_Hi, ncard_empty, zero_add]
        have hrk_Hi : M.rk (H i) = rH i := by
          have h1 : (elementarySplitOfHypergraph M.ground_finite H M.rank rH hnr.1).rk (H i) =
              M.rk (H i) := by rw [← hEq]
          obtain ⟨_, _, hle_all, hcases_i⟩ := elementarySplitOfHypergraph_rk_le_and_eq
            M.ground_finite H M.rank rH hnr.1 (hnr.1.1 i)
          rw [h1] at hle_all hcases_i
          have hup : M.rk (H i) ≤ rH i := by
            have := hle_all i; rw [Set.sdiff_self, ncard_empty, zero_add] at this; exact this
          have hlo : rH i ≤ M.rk (H i) := by
            rcases hcases_i with hm | ⟨j, hj⟩
            · have := hnr.2.2.1 i; have := hnr.2.2.2 i; omega
            · by_cases hji : j = i
              · subst hji; rw [Set.sdiff_self, ncard_empty, zero_add] at hj; omega
              · have := hnr.1.2.2 i j (Ne.symm hji)
                have := ncard_inter_add_ncard_sdiff_eq_ncard (H i) (H j)
                  (M.set_finite (H i) (hnr.1.1 i))
                have := hnr.2.2.1 j; have := hnr.2.2.2 i; omega
          exact le_antisymm hup hlo
        refine ⟨i, Subset.antisymm hZ_sub_Hi fun e heHi ↦ ?_, hrZ_rH⟩
        have hecl : e ∈ M.closure Z := by
          rw [mem_closure_iff_rk_insert_eq (M.isRkFinite_set _) (hnr.1.1 i heHi)]
          have h1 := M.rk_mono (subset_insert e Z)
          have h2 : M.rk (insert e Z) ≤ rH i :=
            hrk_Hi ▸ M.rk_mono (insert_subset heHi hZ_sub_Hi)
          omega
        rwa [hZflat.closure] at hecl
    obtain ⟨i, rfl, hrF⟩ := h_eq_Hi hF
    obtain ⟨j, rfl, hrG⟩ := h_eq_Hi hG
    have hij : i ≠ j := fun h ↦ hFG (h ▸ rfl)
    have hcomp := (areCompatibleSplitHyperplanes_iff_ncard_inter_le M hF hG hFG).mpr
      (by rw [hrF, hrG]; exact hnr.1.2.2 i j hij)
    rw [areCompatibleSplitHyperplanes_iff,
      coe_affineSpan_baseHullCube_inter_flatHyperplane_eq M hF,
      coe_affineSpan_baseHullCube_inter_flatHyperplane_eq M hG, disjoint_left]
    intro x ⟨⟨_, hx₁⟩, ⟨_, hx₂⟩⟩ hxint
    exact disjoint_left.mp hcomp ⟨hx₁, hx₂⟩ hxint

end ConnectedEquivalence

end Papers.arxiv_2202_04371
