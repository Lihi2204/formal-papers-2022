module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Paul Doignon, Kota Saito, "Adjacencies
   on random ordering polytopes and flow polytopes", arXiv:2207.06925v1,
   https://arxiv.org/abs/2207.06925. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_06925.Facets

/-!
# Facet Characterization and Minimum Affine Descriptions on Flow Polytopes

Formalization of Section 6 (`lem_degree_1`, `lem_AequalB`, `PROP_FDI`, `COR_number_facets`,
`EQ_minimum`) of Jean-Paul Doignon and Kota Saito, *Adjacencies on random ordering polytopes and
flow polytopes* (`arXiv:2207.06925v1`), together with repaired statements for unique-path and
bad-corridor edge cases.

## Main declarations

- `Papers.«arxiv-2207.06925».exists_arcZeroFace_superset_of_isFace_ne`,
  `Papers.«arxiv-2207.06925».exists_arc_eq_of_isPaperFacet_flowPolytope`:
  every proper face and every facet of `flowPolytope D s t` arises from `x(a) ≥ 0` on a reduced
  arc `a ∈ redArcs D s t`.
- `Papers.«arxiv-2207.06925».lem_degree_1`, `Papers.«arxiv-2207.06925».lem_AequalB`:
  non-facet criterion for reduced degree-`1` endpoints (assuming `≥ 2` distinct `s`–`t` paths)
  and facet equality iff shared corridor.
- `Papers.«arxiv-2207.06925».prop_FDI`, `Papers.«arxiv-2207.06925».cor_number_facets_of_two_paths`,
  `Papers.«arxiv-2207.06925».cor_number_facets`:
  exact characterization of facet-defining nonnegativity inequalities and bijection between facets
  and good corridors (with explicit unique-path case).
- `Papers.«arxiv-2207.06925».corridorDescription`, `Papers.«arxiv-2207.06925».eq_minimum`,
  `Papers.«arxiv-2207.06925».eq_minimum_good`, `Papers.«arxiv-2207.06925».eq_minimum_good_iff`:
  affine descriptions over a corridor transversal and minimum-size affine descriptions over a
  good-corridor transversal.

## Source correspondence

- `se_Facets`: `lem_degree_1`, `lem_AequalB`, `prop_FDI`, `cor_number_facets_of_two_paths`,
  `cor_number_facets`, `corridorDescription`, `eq_minimum`, `eq_minimum_good`,
  `eq_minimum_good_iff`.
-/

@[expose] public section

open Set Finset Function Relation TauCeti

namespace Papers.arxiv_2207_06925

section FacetTheory

variable {N : Type*}

/-- Every proper face of `flowPolytope D s t` is contained in `arcZeroFace D s t a` for some
reduced arc `a ∈ redArcs D s t`. -/
theorem exists_arcZeroFace_superset_of_isFace_ne [Fintype N] {D : Digraph N} (hD : D.IsAcyclic)
    {s t : N} {F : Set (Arc D → ℝ)} (hF : Convex.IsFace (flowPolytope D s t) F)
    (hFP : F ≠ flowPolytope D s t) :
    ∃ a ∈ redArcs D s t, F ⊆ arcZeroFace D s t a := by
  classical
  by_cases hFne : F.Nonempty
  · have hex_not : ∃ P, IsSTPath D s t P ∧ charVec P ∉ F := by
      by_contra hall; push Not at hall
      exact hFP (Subset.antisymm hF.subset (by
        rw [flowPolytope_eq_convexHull hD]
        exact convexHull_min (fun _ ⟨P, hP, hPx⟩ ↦ hPx ▸ hall P hP)
          (hF.convex (isPolytope_flowPolytope hD s t).convex)))
    have hex_arc : ∃ a ∈ redArcs D s t, ∀ P, IsSTPath D s t P → charVec P ∈ F → a ∉ P := by
      by_contra hall; push Not at hall
      let S : Set (Set (Arc D)) := {P : Set (Arc D) | IsSTPath D s t P ∧ charVec P ∈ F}
      let _ : Fintype S := Fintype.ofFinite S
      have hSne : Nonempty S := by
        have hFpoly := (isPolytope_flowPolytope hD s t).of_isFace hF
        have hFext : (F.extremePoints ℝ).Nonempty := by
          by_contra he; rw [Set.not_nonempty_iff_eq_empty] at he
          have heq := hFpoly.convexHull_extremePoints
          rw [he, convexHull_empty] at heq; exact hFne.ne_empty heq
        obtain ⟨x, hx⟩ := hFext
        have hxP : x ∈ (flowPolytope D s t).extremePoints ℝ := by
          rw [hF.extremePoints_eq] at hx; exact hx.1
        rw [thm_geometric_reformulation hD] at hxP
        obtain ⟨P, hP, rfl⟩ := hxP
        exact ⟨⟨P, hP, by rw [hF.extremePoints_eq] at hx; exact hx.2⟩⟩
      have hP_for_arc : ∀ a ∈ redArcs D s t, ∃ P : S, a ∈ P.1 := fun a ha ↦ by
        obtain ⟨P, hP, hPF, haP⟩ := hall a ha; exact ⟨⟨P, hP, hPF⟩, haP⟩
      let m : Arc D → ℝ := ((Fintype.card S : ℝ)⁻¹) • ∑ P : S, charVec P.1
      have hm_pos_card : (0 : ℝ) < Fintype.card S := Nat.cast_pos.mpr Fintype.card_pos
      have hm_in_F : m ∈ F := by
        have hsum1 : ∑ _P : S, ((Fintype.card S : ℝ)⁻¹) = 1 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hm_pos_card.ne']
        rw [show m = ∑ P : S, ((Fintype.card S : ℝ)⁻¹) • charVec P.1 by simp [m, Finset.smul_sum]]
        exact (hF.convex (isPolytope_flowPolytope hD s t).convex).sum_mem
          (fun _ _ ↦ inv_nonneg.mpr hm_pos_card.le) hsum1 fun P _ ↦ P.2.2
      obtain ⟨Q, hQ, hQnF⟩ := hex_not
      let _ : Fintype (Arc D) := Fintype.ofFinite _
      let ε : ℝ := (2 * (Fintype.card S : ℝ))⁻¹
      have hε_pos : 0 < ε := by positivity
      have hε_lt1 : ε < 1 := by
        dsimp [ε]; rw [inv_lt_one_iff₀]; right
        linarith [show (1 : ℝ) ≤ Fintype.card S by exact_mod_cast Fintype.card_pos (α := S)]
      let z : Arc D → ℝ := (1 - ε)⁻¹ • (m - ε • charVec Q)
      have hzP : z ∈ flowPolytope D s t := by
        refine ⟨fun a ↦ ?_, fun v hvs hvt ↦ ?_, ?_⟩
        · simp only [z, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
          refine mul_nonneg (inv_nonneg.mpr (by linarith)) ?_
          by_cases haQ : a ∈ Q
          · obtain ⟨P, haP⟩ := hP_for_arc a ⟨Q, hQ, haQ⟩
            have hma : ((Fintype.card S : ℝ)⁻¹) ≤ m a := by
              simp only [m, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
              have hle : (1 : ℝ) ≤ ∑ R : S, charVec R.1 a := by
                simpa [charVec_apply, haP] using
                  Finset.single_le_sum (fun R _ ↦ charVec_nonneg R.1 a) (Finset.mem_univ P)
              calc ((Fintype.card S : ℝ)⁻¹) = ((Fintype.card S : ℝ)⁻¹) * 1 := (mul_one _).symm
                _ ≤ ((Fintype.card S : ℝ)⁻¹) * ∑ R : S, charVec R.1 a :=
                  mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hm_pos_card.le)
            have hε_le : ε ≤ (Fintype.card S : ℝ)⁻¹ := by
              dsimp [ε]; rw [inv_le_inv₀ (by positivity) hm_pos_card]; linarith
            simp only [charVec_apply, haQ, ↓reduceIte, mul_one]; linarith
          · simp only [charVec_apply, haQ, ↓reduceIte, mul_zero, sub_zero]
            exact (hF.subset hm_in_F).1 a
        · simp only [z, netOutflow_smul, netOutflow_sub, (hF.subset hm_in_F).2.1 v hvs hvt,
            (charVec_mem_flowPolytope hQ).2.1 v hvs hvt, mul_zero, sub_self]
        · simp only [z, netOutflow_smul, netOutflow_sub, (hF.subset hm_in_F).2.2,
            (charVec_mem_flowPolytope hQ).2.2]
          have h1e : 1 - ε ≠ 0 := by linarith
          field_simp
      have hm_comb : m = (1 - ε) • z + ε • charVec Q := by
        ext a; simp only [z, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have h1e : 1 - ε ≠ 0 := by linarith
        change m a = (1 - ε) * ((1 - ε)⁻¹ * (m a - ε * charVec Q a)) + ε * charVec Q a
        field_simp; ring
      exact hQnF (hF.isExtreme.right_mem_of_mem_openSegment hzP (charVec_mem_flowPolytope hQ)
        hm_in_F ⟨1 - ε, ε, by linarith, hε_pos, by ring, hm_comb.symm⟩)
    obtain ⟨a, ha_red, ha_not⟩ := hex_arc
    refine ⟨a, ha_red, ?_⟩
    have hFpoly := (isPolytope_flowPolytope hD s t).of_isFace hF
    rw [hFpoly.convexHull_extremePoints]
    refine convexHull_min ?_ (isFace_arcZeroFace D s t a |>.convex
      (isPolytope_flowPolytope hD s t).convex)
    intro x hx
    have hxP : x ∈ (flowPolytope D s t).extremePoints ℝ := by
      rw [hF.extremePoints_eq] at hx; exact hx.1
    rw [thm_geometric_reformulation hD] at hxP
    obtain ⟨P, hP, rfl⟩ := hxP
    exact ⟨charVec_mem_flowPolytope hP, by
      simp [charVec_apply, ha_not P hP (by rw [hF.extremePoints_eq] at hx; exact hx.2)]⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hFne; subst hFne
    have hPne : (flowPolytope D s t).Nonempty := by
      by_contra hPe; rw [Set.not_nonempty_iff_eq_empty] at hPe; exact hFP hPe.symm
    obtain ⟨x, hx⟩ := hPne
    obtain ⟨P, hP⟩ : ∃ P, IsSTPath D s t P := by
      by_contra hno; push Not at hno
      have hx_conv := thm_flow_decomposition hD hx
      have hemp : {charVec P | (P : Set (Arc D)) (_ : IsSTPath D s t P)} = ∅ := by
        ext y; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨P, hP, _⟩; exact hno P hP
      rw [hemp, convexHull_empty] at hx_conv; exact hx_conv
    have hst := isSTPath_ne hP
    obtain ⟨p, hp_pos, hp_path, _⟩ := hP
    obtain ⟨u, v, e, ha, _, _⟩ :=
      ArrowWalk.exists_mem_arrows_source_mem_target_notMem p (Set.mem_singleton s)
        (by simpa [Set.mem_singleton_iff] using hst.symm)
    exact ⟨⟨(u, v), e.down⟩, ⟨arcSetOfWalk p, ⟨p, hp_pos, hp_path, rfl⟩,
      (mem_arcSetOfWalk_iff p _).mpr ha⟩, empty_subset _⟩

/-- Every facet of `flowPolytope D s t` equals `arcZeroFace D s t a` for some `a ∈ redArcs D s t`.
-/
theorem exists_arc_eq_of_isPaperFacet_flowPolytope [Fintype N] {D : Digraph N} (hD : D.IsAcyclic)
    {s t : N} {F : Set (Arc D → ℝ)} (hF : IsPaperFacet (flowPolytope D s t) F) :
    ∃ a ∈ redArcs D s t, F = arcZeroFace D s t a := by
  obtain ⟨a, ha_red, hsub⟩ := exists_arcZeroFace_superset_of_isFace_ne hD hF.1 hF.2.1
  have hne : arcZeroFace D s t a ≠ flowPolytope D s t :=
    fun heq ↦ ((arcZeroFace_eq_flowPolytope_iff hD).mp heq) ha_red
  exact ⟨a, ha_red, (hF.eq_of_subset (isFace_arcZeroFace D s t a) hne hsub).symm⟩

/-- On a reduced arc, `arcZeroFace D s t a` is a facet of `flowPolytope D s t` iff no other
reduced arc `b` gives a strictly larger proper `arcZeroFace`. -/
lemma isPaperFacet_arcZeroFace_iff_maximal [Fintype N] {D : Digraph N} (hD : D.IsAcyclic)
    {s t : N} {a : Arc D} (ha : a ∈ redArcs D s t) :
    IsPaperFacet (flowPolytope D s t) (arcZeroFace D s t a) ↔
      ∀ b ∈ redArcs D s t, arcZeroFace D s t a ⊆ arcZeroFace D s t b →
        arcZeroFace D s t b = arcZeroFace D s t a := by
  refine ⟨fun hF b hb hsub ↦ hF.eq_of_subset (isFace_arcZeroFace D s t b)
    (fun heq ↦ (arcZeroFace_eq_flowPolytope_iff hD).mp heq hb) hsub, fun hmax ↦ ?_⟩
  refine ⟨isFace_arcZeroFace D s t a,
    fun heq ↦ (arcZeroFace_eq_flowPolytope_iff hD).mp heq ha, fun G hG hGP hFG ↦ ?_⟩
  obtain ⟨b, hb, hGb⟩ := exists_arcZeroFace_superset_of_isFace_ne hD hG hGP
  have hba := hmax b hb (hFG.trans hGb)
  rw [← hba]
  exact Set.Subset.antisymm hGb fun x hx ↦ hFG (by rw [← hba]; exact hx)

/-- If `D` has at least two distinct `s`–`t` paths and `(u, v) ∈ redArcs D s t` satisfies either
`(i)` `redInDeg D s t u ≠ 1 ∧ redOutDeg D s t u = 1`, or
`(ii)` `redInDeg D s t v = 1 ∧ redOutDeg D s t v ≠ 1`,
then `arcZeroFace D s t a` is not a facet of `flowPolytope D s t`. -/
theorem lem_degree_1 [Fintype N] {D : Digraph N} (hD : D.IsAcyclic) {s t : N}
    (h2 : ∃ P Q : Set (Arc D), IsSTPath D s t P ∧ IsSTPath D s t Q ∧ P ≠ Q)
    {a : Arc D} (ha : a ∈ redArcs D s t)
    (hdeg : (redInDeg D s t a.1.1 ≠ 1 ∧ redOutDeg D s t a.1.1 = 1) ∨
      (redInDeg D s t a.1.2 = 1 ∧ redOutDeg D s t a.1.2 ≠ 1)) :
    ¬ IsPaperFacet (flowPolytope D s t) (arcZeroFace D s t a) := by
  classical
  let _ : Fintype (Arc D) := Fintype.ofFinite _
  intro hF
  obtain ⟨P₂, Q₂, hP₂, hQ₂, hPQ₂⟩ := h2
  have hst : s ≠ t := isSTPath_ne hP₂
  have hne_char : ∀ P Q : Set (Arc D), IsSTPath D s t P → IsSTPath D s t Q → P ≠ Q →
      charVec P ≠ charVec Q := fun P Q _ _ hPQ h ↦ hPQ (charVec_injective h)
  have hdim1 : 1 ≤ Convex.affineDim (flowPolytope D s t) := by
    have hsub : {charVec P₂, charVec Q₂} ⊆ flowPolytope D s t := by
      rintro _ (rfl | rfl) <;> exact charVec_mem_flowPolytope (by assumption)
    have h1 := Convex.affineDim_mono hsub
    have hpair : Convex.affineDim ({charVec P₂, charVec Q₂} : Set (Arc D → ℝ)) = 1 := by
      rw [Convex.affineDim_def, vectorSpan_pair]
      exact finrank_span_singleton (sub_ne_zero.mpr (hne_char P₂ Q₂ hP₂ hQ₂ hPQ₂))
    omega
  have hFne : (arcZeroFace D s t a).Nonempty :=
    hF.nonempty_of_dim_pos (isPolytope_flowPolytope hD s t) hdim1
  rcases hdeg with ⟨hu_in, hu_out⟩ | ⟨hv_in, hv_out⟩
  · by_cases hus : a.1.1 = s
    · have hsum : ∀ x ∈ flowPolytope D s t, x a = 1 := fun x hx ↦ by
        have hnet := hx.2.2
        rw [netOutflow_eq_redSum (fun _ he ↦ flowPolytope_eq_zero_of_notMem_redArcs hD hx he) s]
          at hnet
        have hin_sum : (∑ b : Arc D,
            @ite ℝ (b ∈ redArcs D s t ∧ b.1.2 = s) (Classical.propDecidable _) (x b) 0) = 0 :=
          Finset.sum_eq_zero fun b _ ↦ by
            by_cases hb : b ∈ redArcs D s t ∧ b.1.2 = s
            · exfalso; have h0 := redInDeg_source_eq_zero hD s t
              have hpos := (redArcs_deg_pos hb.1).1
              change 1 ≤ redInDeg D s t b.1.2 at hpos; rw [hb.2, h0] at hpos; omega
            · exact @ite_eq_right_iff ℝ _ (Classical.propDecidable _) _ _ |>.mpr fun h ↦ absurd h hb
        have hout_sum : (∑ b : Arc D,
            @ite ℝ (b ∈ redArcs D s t ∧ b.1.1 = s) (Classical.propDecidable _) (x b) 0) = x a := by
          rw [Finset.sum_eq_single a]
          · exact @ite_eq_left_iff ℝ _ (Classical.propDecidable _) _ _ |>.mpr fun h ↦
              absurd ⟨ha, hus⟩ h
          · intro b _ hba; by_cases hb : b ∈ redArcs D s t ∧ b.1.1 = s
            · exact absurd (eq_of_redOutDeg_eq_one (hus ▸ hu_out) hb.1 hb.2 ha hus) hba
            · exact @ite_eq_right_iff ℝ _ (Classical.propDecidable _) _ _ |>.mpr fun h ↦ absurd h hb
          · intro h; exact (h (Finset.mem_univ _)).elim
        rw [hout_sum, hin_sum, sub_zero] at hnet; exact hnet
      obtain ⟨x₀, hx₀F⟩ := hFne; linarith [hsum x₀ hx₀F.1, hx₀F.2]
    · have hut : a.1.1 ≠ t := fun h ↦ by
        have h0 := redOutDeg_sink_eq_zero hD s t; rw [h, h0] at hu_out; omega
      have hu_in_ge2 : 2 ≤ redInDeg D s t a.1.1 := by
        have h1 := one_le_redInDeg_of_mem_redNodes ⟨a, ha, Or.inl rfl⟩ hus; omega
      have hcons_eq : ∀ x ∈ flowPolytope D s t,
          x a = ∑ b : Arc D, @ite ℝ (b ∈ redArcs D s t ∧ b.1.2 = a.1.1)
            (Classical.propDecidable _) (x b) 0 := fun x hx ↦ by
        have hnet := hx.2.1 a.1.1 hus hut
        rw [netOutflow_eq_redSum (fun _ he ↦ flowPolytope_eq_zero_of_notMem_redArcs hD hx he)
          a.1.1] at hnet
        have hout_sum : (∑ b : Arc D,
            @ite ℝ (b ∈ redArcs D s t ∧ b.1.1 = a.1.1) (Classical.propDecidable _) (x b) 0) =
            x a := by
          rw [Finset.sum_eq_single a]
          · exact @ite_eq_left_iff ℝ _ (Classical.propDecidable _) _ _ |>.mpr fun h ↦
              absurd ⟨ha, rfl⟩ h
          · intro b _ hba; by_cases hb : b ∈ redArcs D s t ∧ b.1.1 = a.1.1
            · exact absurd (eq_of_redOutDeg_eq_one hu_out hb.1 hb.2 ha rfl) hba
            · exact @ite_eq_right_iff ℝ _ (Classical.propDecidable _) _ _ |>.mpr fun h ↦ absurd h hb
          · intro h; exact (h (Finset.mem_univ _)).elim
        rw [hout_sum] at hnet; linarith
      obtain ⟨b₀, hb₀_red, hb₀_h, _⟩ := exists_ne_redIn_of_two_le hu_in_ge2 a
      have hsub_b₀ : arcZeroFace D s t a ⊆ arcZeroFace D s t b₀ := fun x hx ↦ ⟨hx.1, by
        have hsum0 : (∑ b : Arc D, @ite ℝ (b ∈ redArcs D s t ∧ b.1.2 = a.1.1)
            (Classical.propDecidable _) (x b) 0) = 0 := by rw [← hcons_eq x hx.1, hx.2]
        have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ by
          by_cases hb : b ∈ redArcs D s t ∧ b.1.2 = a.1.1
          · rw [@ite_eq_left_iff ℝ _ (Classical.propDecidable _) _ _ |>.mpr fun h ↦ absurd hb h]
            exact hx.1.1 b
          · rw [@ite_eq_right_iff ℝ _ (Classical.propDecidable _) _ _ |>.mpr fun h ↦
              absurd h hb]).mp hsum0 b₀ (Finset.mem_univ b₀)
        rwa [@ite_eq_left_iff ℝ _ (Classical.propDecidable _) _ _ |>.mpr fun h ↦
          absurd ⟨hb₀_red, hb₀_h⟩ h] at h0⟩
      have heq := hF.eq_of_subset (isFace_arcZeroFace D s t b₀)
        (fun heq ↦ (arcZeroFace_eq_flowPolytope_iff hD).mp heq hb₀_red) hsub_b₀
      obtain ⟨b₁, hb₁_red, hb₁_h, hb₁_ne⟩ := exists_ne_redIn_of_two_le hu_in_ge2 b₀
      obtain ⟨Q, hQ, hb₁Q⟩ := hb₁_red; obtain ⟨q, hpq, hpq2, hQ_eq⟩ := hQ
      have hQ' : IsSTPath D s t (arcSetOfWalk q) := ⟨q, hpq, hpq2, rfl⟩
      have hb₁Q' : b₁ ∈ arcSetOfWalk q := hQ_eq ▸ hb₁Q
      obtain ⟨q₁, _, _, hsq⟩ := walk_split_at_vertex q (hb₁_h ▸ (endpoints_mem_walk hb₁Q').2)
      obtain ⟨P, hP, haP⟩ := ha; obtain ⟨p, _, _, hP_eq⟩ := hP
      have haP' : a ∈ arcSetOfWalk p := hP_eq ▸ haP
      obtain ⟨p₁, p₂, _, hsp⟩ := walk_split_at_vertex p (endpoints_mem_walk haP').1
      let R : Set (Arc D) := arcSetOfWalk q₁ ∪ arcSetOfWalk p₂
      have hR := isSTPath_comp hD hst q₁ p₂
      have ha_p₂ : a ∈ arcSetOfWalk p₂ := by
        rw [hsp, Set.mem_union] at haP'
        refine haP'.resolve_left fun h ↦ ?_
        obtain ⟨_, r₂, _, _⟩ := walk_split_at_arc p₁ h
        exact false_of_cycle_mid hD a.2 (Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨r₂⟩)
      have hb₀_not_R : b₀ ∉ R := fun hb₀R ↦ by
        rcases hb₀R with hb₀q₁ | hb₀p₂
        · exact hb₁_ne.symm ((isSTPath_arc_at_vertex hD hQ').2.1 b₀
            (by rw [hsq]; exact Or.inl hb₀q₁) b₁ hb₁Q' (hb₀_h.trans hb₁_h.symm))
        · obtain ⟨r₁, _, _, _⟩ := walk_split_at_arc p₂ hb₀p₂
          exact false_of_cycle_mid hD b₀.2
            (hb₀_h ▸ Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨r₁⟩)
      have hR_in_b₀ : charVec R ∈ arcZeroFace D s t b₀ :=
        ⟨charVec_mem_flowPolytope hR, by simp [charVec_apply, hb₀_not_R]⟩
      have hR_in_a : charVec R ∈ arcZeroFace D s t a := by rw [← heq]; exact hR_in_b₀
      have hmem := hR_in_a.2
      have haR : a ∈ R := Or.inr ha_p₂
      simp [charVec_apply, haR] at hmem
  · by_cases hvt : a.1.2 = t
    · have hsum : ∀ x ∈ flowPolytope D s t, x a = 1 := fun x hx ↦ by
        have hnet := flowPolytope_netOutflow_sink hx
        rw [netOutflow_eq_redSum (fun _ he ↦ flowPolytope_eq_zero_of_notMem_redArcs hD hx he) t]
          at hnet
        have hout_sum : (∑ b : Arc D,
            @ite ℝ (b ∈ redArcs D s t ∧ b.1.1 = t) (Classical.propDecidable _) (x b) 0) = 0 :=
          Finset.sum_eq_zero fun b _ ↦ by
            by_cases hb : b ∈ redArcs D s t ∧ b.1.1 = t
            · exfalso; have h0 := redOutDeg_sink_eq_zero hD s t
              have hpos := (redArcs_deg_pos hb.1).2
              change 1 ≤ redOutDeg D s t b.1.1 at hpos; rw [hb.2, h0] at hpos; omega
            · exact @ite_eq_right_iff ℝ _ (Classical.propDecidable _) _ _ |>.mpr fun h ↦ absurd h hb
        have hin_sum : (∑ b : Arc D,
            @ite ℝ (b ∈ redArcs D s t ∧ b.1.2 = t) (Classical.propDecidable _) (x b) 0) = x a := by
          rw [Finset.sum_eq_single a]
          · exact @ite_eq_left_iff ℝ _ (Classical.propDecidable _) _ _ |>.mpr fun h ↦
              absurd ⟨ha, hvt⟩ h
          · intro b _ hba; by_cases hb : b ∈ redArcs D s t ∧ b.1.2 = t
            · exact absurd (eq_of_redInDeg_eq_one (hvt ▸ hv_in) hb.1 hb.2 ha hvt) hba
            · exact @ite_eq_right_iff ℝ _ (Classical.propDecidable _) _ _ |>.mpr fun h ↦ absurd h hb
          · intro h; exact (h (Finset.mem_univ _)).elim
        rw [hout_sum, hin_sum, zero_sub] at hnet; linarith
      obtain ⟨x₀, hx₀F⟩ := hFne; linarith [hsum x₀ hx₀F.1, hx₀F.2]
    · have hvs : a.1.2 ≠ s := fun h ↦ by
        have h0 := redInDeg_source_eq_zero hD s t; rw [h, h0] at hv_in; omega
      have hv_out_ge2 : 2 ≤ redOutDeg D s t a.1.2 := by
        have h1 := one_le_redOutDeg_of_mem_redNodes ⟨a, ha, Or.inr rfl⟩ hvt; omega
      have hcons_eq : ∀ x ∈ flowPolytope D s t,
          x a = ∑ b : Arc D, @ite ℝ (b ∈ redArcs D s t ∧ b.1.1 = a.1.2)
            (Classical.propDecidable _) (x b) 0 := fun x hx ↦ by
        have hnet := hx.2.1 a.1.2 hvs hvt
        rw [netOutflow_eq_redSum (fun _ he ↦ flowPolytope_eq_zero_of_notMem_redArcs hD hx he)
          a.1.2] at hnet
        have hin_sum : (∑ b : Arc D,
            @ite ℝ (b ∈ redArcs D s t ∧ b.1.2 = a.1.2) (Classical.propDecidable _) (x b) 0) =
            x a := by
          rw [Finset.sum_eq_single a]
          · exact @ite_eq_left_iff ℝ _ (Classical.propDecidable _) _ _ |>.mpr fun h ↦
              absurd ⟨ha, rfl⟩ h
          · intro b _ hba; by_cases hb : b ∈ redArcs D s t ∧ b.1.2 = a.1.2
            · exact absurd (eq_of_redInDeg_eq_one hv_in hb.1 hb.2 ha rfl) hba
            · exact @ite_eq_right_iff ℝ _ (Classical.propDecidable _) _ _ |>.mpr fun h ↦ absurd h hb
          · intro h; exact (h (Finset.mem_univ _)).elim
        rw [hin_sum] at hnet; linarith
      obtain ⟨b₀, hb₀_red, hb₀_t, _⟩ := exists_ne_redOut_of_two_le hv_out_ge2 a
      have hsub_b₀ : arcZeroFace D s t a ⊆ arcZeroFace D s t b₀ := fun x hx ↦ ⟨hx.1, by
        have hsum0 : (∑ b : Arc D, @ite ℝ (b ∈ redArcs D s t ∧ b.1.1 = a.1.2)
            (Classical.propDecidable _) (x b) 0) = 0 := by rw [← hcons_eq x hx.1, hx.2]
        have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ by
          by_cases hb : b ∈ redArcs D s t ∧ b.1.1 = a.1.2
          · rw [@ite_eq_left_iff ℝ _ (Classical.propDecidable _) _ _ |>.mpr fun h ↦ absurd hb h]
            exact hx.1.1 b
          · rw [@ite_eq_right_iff ℝ _ (Classical.propDecidable _) _ _ |>.mpr fun h ↦
              absurd h hb]).mp hsum0 b₀ (Finset.mem_univ b₀)
        rwa [@ite_eq_left_iff ℝ _ (Classical.propDecidable _) _ _ |>.mpr fun h ↦
          absurd ⟨hb₀_red, hb₀_t⟩ h] at h0⟩
      have heq := hF.eq_of_subset (isFace_arcZeroFace D s t b₀)
        (fun heq ↦ (arcZeroFace_eq_flowPolytope_iff hD).mp heq hb₀_red) hsub_b₀
      obtain ⟨b₁, hb₁_red, hb₁_t, hb₁_ne⟩ := exists_ne_redOut_of_two_le hv_out_ge2 b₀
      obtain ⟨Q, hQ, hb₁Q⟩ := hb₁_red; obtain ⟨q, hpq, hpq2, hQ_eq⟩ := hQ
      have hQ' : IsSTPath D s t (arcSetOfWalk q) := ⟨q, hpq, hpq2, rfl⟩
      have hb₁Q' : b₁ ∈ arcSetOfWalk q := hQ_eq ▸ hb₁Q
      obtain ⟨_, q₂, _, hsq⟩ := walk_split_at_vertex q (hb₁_t ▸ (endpoints_mem_walk hb₁Q').1)
      obtain ⟨P, hP, haP⟩ := ha; obtain ⟨p, _, _, hP_eq⟩ := hP
      have haP' : a ∈ arcSetOfWalk p := hP_eq ▸ haP
      obtain ⟨p₁, p₂, _, hsp⟩ := walk_split_at_vertex p (endpoints_mem_walk haP').2
      let R : Set (Arc D) := arcSetOfWalk p₁ ∪ arcSetOfWalk q₂
      have hR := isSTPath_comp hD hst p₁ q₂
      have ha_p₁ : a ∈ arcSetOfWalk p₁ := by
        rw [hsp, Set.mem_union] at haP'
        refine haP'.resolve_right fun h ↦ ?_
        obtain ⟨r₁, _, _, _⟩ := walk_split_at_arc p₂ h
        exact false_of_cycle_mid hD a.2 (Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨r₁⟩)
      have hb₀_not_R : b₀ ∉ R := fun hb₀R ↦ by
        rcases hb₀R with hb₀p₁ | hb₀q₂
        · obtain ⟨_, r₂, _, _⟩ := walk_split_at_arc p₁ hb₀p₁
          exact false_of_cycle_mid hD b₀.2
            (hb₀_t ▸ Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨r₂⟩)
        · exact hb₁_ne.symm ((isSTPath_arc_at_vertex hD hQ').1 b₀
            (by rw [hsq]; exact Or.inr hb₀q₂) b₁ hb₁Q' (hb₀_t.trans hb₁_t.symm))
      have hR_in_b₀ : charVec R ∈ arcZeroFace D s t b₀ :=
        ⟨charVec_mem_flowPolytope hR, by simp [charVec_apply, hb₀_not_R]⟩
      have hR_in_a : charVec R ∈ arcZeroFace D s t a := by rw [← heq]; exact hR_in_b₀
      have hmem := hR_in_a.2
      have haR : a ∈ R := Or.inl ha_p₁
      simp [charVec_apply, haR] at hmem

/-- For two reduced arcs `a, b ∈ redArcs D s t` whose nonnegativity inequalities define facets of
`flowPolytope D s t`, the resulting facets agree iff `a` and `b` lie in the same corridor. -/
theorem lem_AequalB [Fintype N] {D : Digraph N} (hD : D.IsAcyclic) {s t : N}
    {a b : Arc D} (ha : a ∈ redArcs D s t) (hb : b ∈ redArcs D s t)
    (hFa : IsPaperFacet (flowPolytope D s t) (arcZeroFace D s t a))
    (hFb : IsPaperFacet (flowPolytope D s t) (arcZeroFace D s t b)) :
    arcZeroFace D s t a = arcZeroFace D s t b ↔ corridorOf D s t a = corridorOf D s t b := by
  constructor
  · intro heq
    by_cases h2 : ∃ P Q : Set (Arc D), IsSTPath D s t P ∧ IsSTPath D s t Q ∧ P ≠ Q
    · obtain ⟨P, hP, haP⟩ := ha
      have hbP : b ∈ P := by
        by_contra hbP
        have hmem_Fb : charVec P ∈ arcZeroFace D s t b :=
          ⟨charVec_mem_flowPolytope hP, by simp [charVec_apply, hbP]⟩
        have hmem_Fa : charVec P ∈ arcZeroFace D s t a := by rw [heq]; exact hmem_Fb
        have := hmem_Fa.2; simp [charVec_apply, haP] at this
      obtain ⟨p, hp_pos, hp_path, hP_eq⟩ := hP
      have hP' : IsSTPath D s t (arcSetOfWalk p) := ⟨p, hp_pos, hp_path, rfl⟩
      have haP' : a ∈ arcSetOfWalk p := hP_eq ▸ haP
      have hbP' : b ∈ arcSetOfWalk p := hP_eq ▸ hbP
      have ha_red : a ∈ redArcs D s t := ⟨arcSetOfWalk p, hP', haP'⟩
      have hb_red : b ∈ redArcs D s t := hb
      by_contra hne_corr
      have ha_sub := isSTPath_subset_of_inter_isCorridorBetween hD (corridorOf_spec hD ha_red).1 hP'
        ⟨a, haP', (corridorOf_spec hD ha_red).2⟩
      have hb_sub := isSTPath_subset_of_inter_isCorridorBetween hD (corridorOf_spec hD hb_red).1 hP'
        ⟨b, hbP', (corridorOf_spec hD hb_red).2⟩
      have hdisj : Disjoint (corridorOf D s t a) (corridorOf D s t b) :=
        Set.disjoint_left.mpr fun c hc1 hc2 ↦ hne_corr
          (corridor_eq_of_mem hD ⟨_, _, (corridorOf_spec hD ha_red).1⟩
            ⟨_, _, (corridorOf_spec hD hb_red).1⟩ hc1 hc2)
      have horder : ∀ (x y : Arc D) (hx : x ∈ redArcs D s t) (hy : y ∈ redArcs D s t),
          x ∈ arcSetOfWalk p → y ∈ arcSetOfWalk p →
          IsPaperFacet (flowPolytope D s t) (arcZeroFace D s t x) →
          arcZeroFace D s t x = arcZeroFace D s t y →
          Disjoint (corridorOf D s t x) (corridorOf D s t y) →
          Relation.ReflTransGen D.Adj (corridorTerm D s t x) (corridorInit D s t y) → False := by
        intro x y hx hy hxP hyP hFx heqxy hdisjxy hreach
        have hCx := corridorOf_spec hD hx; have hCy := corridorOf_spec hD hy
        have hx_sub := isSTPath_subset_of_inter_isCorridorBetween hD hCx.1 hP' ⟨x, hxP, hCx.2⟩
        let v := corridorTerm D s t x
        have hv_ne1 : redInDeg D s t v ≠ 1 ∨ redOutDeg D s t v ≠ 1 := by
          obtain ⟨_, _, _, _, _, _, _, hmax⟩ := hCx.1; exact hmax
        by_cases hv_in2 : 2 ≤ redInDeg D s t v
        · obtain ⟨aₘ, haₘC, haₘh, haₘ_uniq⟩ := (isCorridorBetween_endpoints hD hCx.1).2.1
          obtain ⟨e, he_red, he_h, he_ne⟩ := exists_ne_redIn_of_two_le hv_in2 aₘ
          obtain ⟨p₁, p₂, _, hv_p, hsplit_p, hpre_p, hpost_p⟩ :=
            isSTPath_split_at_corridor hD hCx.1 p hP' hx_sub
          obtain ⟨p₂', R, hR, _, _, hp₂'_R, hdisjR, hpost_R, _⟩ :=
            exists_path_avoiding_corridor_after hD hCx.1 p hP' hv_p he_red he_h
              (fun heC ↦ he_ne (haₘ_uniq e heC he_h))
          have hy_in_p₂ : y ∈ arcSetOfWalk p₂ := by
            have hy_mem := hyP; rw [hsplit_p, Set.mem_union, Set.mem_union] at hy_mem
            rcases hy_mem with (hy_p₁ | hy_Cx) | hy_p₂
            · exfalso; obtain ⟨pCy, _, _, hCy_eq, _⟩ := hCy.1
              have hCy' := hCy.2; rw [hCy_eq] at hCy'
              have h1 := (reach_of_mem_vertices pCy (endpoints_mem_walk hCy').1).1
              have h2' := (hpre_p y hy_p₁).trans (Digraph.nonempty_arrowWalk_iff_reflTransGen.mp
                ⟨hCx.1.choose⟩)
              exact false_of_cycle_mid hD y.2 ((h2'.trans hreach).trans h1)
            · exact ((Set.disjoint_left.mp hdisjxy) hy_Cx hCy.2).elim
            · exact hy_p₂
          have hx_notR : x ∉ R := fun hxR ↦ (Set.disjoint_left.mp hdisjR) hxR hCx.2
          have hR_in_x : charVec R ∈ arcZeroFace D s t x :=
            ⟨charVec_mem_flowPolytope hR, by simp [charVec_apply, hx_notR]⟩
          have hR_in_y : charVec R ∈ arcZeroFace D s t y := by rw [← heqxy]; exact hR_in_x
          have hmem := hR_in_y.2
          simp [charVec_apply, hp₂'_R (hpost_R y hyP (hpost_p y hy_in_p₂))] at hmem
        · obtain ⟨aₘ, haₘC, haₘh, _⟩ := (isCorridorBetween_endpoints hD hCx.1).2.1
          have hv_in_pos : 1 ≤ redInDeg D s t v := by
            have := (redArcs_deg_pos (hCx.1.subset_redArcs haₘC)).1
            rwa [haₘh] at this
          have hv_in1 : redInDeg D s t v = 1 := by omega
          have heq_am : arcZeroFace D s t aₘ = arcZeroFace D s t x := by
            ext z; refine ⟨fun ⟨hzP, hzm⟩ ↦ ⟨hzP, ?_⟩, fun ⟨hzP, hzx⟩ ↦ ⟨hzP, ?_⟩⟩
            · rw [← eq_equalities_flowPolytope hD ⟨_, _, hCx.1⟩ hzP haₘC hCx.2]; exact hzm
            · rw [eq_equalities_flowPolytope hD ⟨_, _, hCx.1⟩ hzP haₘC hCx.2]; exact hzx
          exact lem_degree_1 hD h2 (hCx.1.subset_redArcs haₘC)
            (Or.inr ⟨haₘh.symm ▸ hv_in1, haₘh.symm ▸ (hv_ne1.resolve_left (by simp [hv_in1]))⟩)
            (heq_am ▸ hFx)
      obtain ⟨p₁, p₂, _, _, hsplit_a, _, hpost_a⟩ :=
        isSTPath_split_at_corridor hD (corridorOf_spec hD ha_red).1 p hP' ha_sub
      have hb_not_ca : b ∉ corridorOf D s t a := fun hbC ↦
        (Set.disjoint_left.mp hdisj) hbC (corridorOf_spec hD hb_red).2
      have hb_in_parts := hbP'; rw [hsplit_a, Set.mem_union, Set.mem_union] at hb_in_parts
      rcases hb_in_parts with (hb_p₁ | hb_ca) | hb_p₂
      · obtain ⟨_, q₂, _, _⟩ := walk_split_at_arc p₁ hb_p₁
        have h1 := Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨q₂⟩
        obtain ⟨qCb, _, _, hCb_eq, _⟩ := (corridorOf_spec hD hb_red).1
        have hb_cb := (corridorOf_spec hD hb_red).2; rw [hCb_eq] at hb_cb
        have hreach_ba :
            Relation.ReflTransGen D.Adj (corridorTerm D s t b) (corridorInit D s t a) := by
          have htb_in_p₁ : corridorTerm D s t b ∈ p₁.vertices ∨
              corridorTerm D s t b = corridorInit D s t a := by
            obtain ⟨_, ⟨bₘ, hbₘC, hbₘh, _⟩, _⟩ :=
              isCorridorBetween_endpoints hD (corridorOf_spec hD hb_red).1
            have hbₘp := hb_sub hbₘC; rw [hsplit_a, Set.mem_union, Set.mem_union] at hbₘp
            rcases hbₘp with (h | h) | h
            · exact Or.inl (hbₘh ▸ (endpoints_mem_walk h).2)
            · exact ((Set.disjoint_left.mp hdisj) h hbₘC).elim
            · exfalso
              obtain ⟨q₁b, q₂b, _, _, hsplit_b, hpre_b, hpost_b⟩ :=
                isSTPath_split_at_corridor hD (corridorOf_spec hD hb_red).1 p hP' hb_sub
              obtain ⟨qCa, _, _, hCa_eq, _⟩ := (corridorOf_spec hD ha_red).1
              have ha_ca := (corridorOf_spec hD ha_red).2; rw [hCa_eq] at ha_ca
              have ha_mem := haP'; rw [hsplit_b, Set.mem_union, Set.mem_union] at ha_mem
              have ha_q₁b : a ∉ arcSetOfWalk q₁b := fun hq1 ↦ false_of_cycle_mid hD a.2
                ((((hpre_b a hq1).trans (reach_of_mem_vertices qCb
                  (endpoints_mem_walk hb_cb).1).1).trans
                  (Relation.ReflTransGen.head b.2 h1)).trans
                  (reach_of_mem_vertices qCa (endpoints_mem_walk ha_ca).1).1)
              have ha_q₂b : a ∈ arcSetOfWalk q₂b := ha_mem.resolve_left (Or.rec ha_q₁b fun hqC ↦
                (Set.disjoint_left.mp hdisj) (corridorOf_spec hD ha_red).2 hqC)
              exact false_of_cycle_mid hD bₘ.2 (hbₘh.symm ▸ (((hpost_b a ha_q₂b).trans
                (Relation.ReflTransGen.head a.2 (reach_of_mem_vertices qCa
                  (endpoints_mem_walk ha_ca).2).2)).trans (hpost_a bₘ h)))
          rcases htb_in_p₁ with htb_p₁ | heq_end
          · exact (reach_of_mem_vertices p₁ htb_p₁).2
          · rw [heq_end]
        exact horder b a hb_red ha_red hbP' haP' hFb heq.symm hdisj.symm hreach_ba
      · exact (hb_not_ca hb_ca).elim
      · have hreach_ab :
            Relation.ReflTransGen D.Adj (corridorTerm D s t a) (corridorInit D s t b) := by
          obtain ⟨qCb, _, _, hCb_eq, _⟩ := (corridorOf_spec hD hb_red).1
          have hb_cb := (corridorOf_spec hD hb_red).2; rw [hCb_eq] at hb_cb
          have h1 := hpost_a b hb_p₂
          have hub_in_p₂ : corridorInit D s t b ∈ p₂.vertices := by
            obtain ⟨⟨b₁, hb₁C, hb₁t, _⟩, _⟩ :=
              isCorridorBetween_endpoints hD (corridorOf_spec hD hb_red).1
            have hb₁p := hb_sub hb₁C; rw [hsplit_a, Set.mem_union, Set.mem_union] at hb₁p
            rcases hb₁p with (hb₁_p₁ | hb₁_ca) | hb₁_p₂
            · exfalso
              obtain ⟨q₁b, q₂b, _, _, hsplit_b, hpre_b, _⟩ :=
                isSTPath_split_at_corridor hD (corridorOf_spec hD hb_red).1 p hP' hb_sub
              have ha_mem := haP'; rw [hsplit_b, Set.mem_union, Set.mem_union] at ha_mem
              have ha_q₁b : a ∉ arcSetOfWalk q₁b := fun h ↦ by
                obtain ⟨qCa, _, _, hCa_eq, _⟩ := (corridorOf_spec hD ha_red).1
                have ha_ca := (corridorOf_spec hD ha_red).2; rw [hCa_eq] at ha_ca
                obtain ⟨_, r₂', _, _⟩ := walk_split_at_arc p₁ hb₁_p₁
                exact false_of_cycle_mid hD a.2 (((hpre_b a h).trans (hb₁t ▸
                  Relation.ReflTransGen.head b₁.2 (Digraph.nonempty_arrowWalk_iff_reflTransGen.mp
                    ⟨r₂'⟩))).trans (reach_of_mem_vertices qCa (endpoints_mem_walk ha_ca).1).1)
              have ha_q₂b : a ∈ arcSetOfWalk q₂b := ha_mem.resolve_left (Or.rec ha_q₁b fun h ↦
                (Set.disjoint_left.mp hdisj) (corridorOf_spec hD ha_red).2 h)
              obtain ⟨r₁'', _, _, _⟩ := walk_split_at_arc q₂b ha_q₂b
              obtain ⟨qCa, _, _, hCa_eq, _⟩ := (corridorOf_spec hD ha_red).1
              have ha_ca := (corridorOf_spec hD ha_red).2; rw [hCa_eq] at ha_ca
              exact false_of_cycle_mid hD b.2 ((((reach_of_mem_vertices qCb
                (endpoints_mem_walk hb_cb).2).2.trans
                (Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨r₁''⟩)).trans
                (Relation.ReflTransGen.head a.2 (reach_of_mem_vertices qCa
                  (endpoints_mem_walk ha_ca).2).2)).trans h1)
            · exact ((Set.disjoint_left.mp hdisj) hb₁_ca hb₁C).elim
            · exact hb₁t ▸ (endpoints_mem_walk hb₁_p₂).1
          exact (reach_of_mem_vertices p₂ hub_in_p₂).1
        exact horder a b ha_red hb_red haP' hbP' hFa heq hdisj hreach_ab
    · push Not at h2
      obtain ⟨P, hP, haP⟩ := ha; obtain ⟨Q, hQ, hbQ⟩ := hb
      have hPQ : P = Q := h2 P Q hP hQ
      subst hPQ
      obtain ⟨p, hp_pos, hp_path, hP_eq⟩ := hP
      have hP' : IsSTPath D s t (arcSetOfWalk p) := ⟨p, hp_pos, hp_path, rfl⟩
      have haP' : a ∈ arcSetOfWalk p := hP_eq ▸ haP
      have hbQ' : b ∈ arcSetOfWalk p := hP_eq ▸ hbQ
      have hred_eq : redArcs D s t = arcSetOfWalk p := Subset.antisymm
        (fun c ⟨R, hR, hcR⟩ ↦ by
          have hReq := h2 R (arcSetOfWalk p) hR hP'; rw [hReq] at hcR; exact hcR)
        (fun c hc ↦ ⟨arcSetOfWalk p, hP', hc⟩)
      have hdeg_p : ∀ w ∈ p.vertices, w ≠ s → w ≠ t →
          redInDeg D s t w = 1 ∧ redOutDeg D s t w = 1 := by
        intro w hw hws hwt
        have hw_node : ∃ a ∈ arcSetOfWalk p, a.1.1 = w ∨ a.1.2 = w := by
          obtain ⟨p₁, _, _, hsp⟩ := walk_split_at_vertex p hw
          cases p₁ with
          | nil => exact absurd rfl hws
          | @cons u _ _ e => exact ⟨⟨(u, w), e.down⟩,
              by rw [hsp]; exact Or.inl (by rw [arcSetOfWalk_cons]; exact Set.mem_insert _ _),
              Or.inr rfl⟩
        have hin1 := one_le_redInDeg_of_mem_redNodes
          ⟨hw_node.choose, by rw [hred_eq]; exact hw_node.choose_spec.1,
            hw_node.choose_spec.2⟩ hws
        have hout1 := one_le_redOutDeg_of_mem_redNodes
          ⟨hw_node.choose, by rw [hred_eq]; exact hw_node.choose_spec.1,
            hw_node.choose_spec.2⟩ hwt
        have hin_le : redInDeg D s t w ≤ 1 := by
          rw [redInDeg_def, hred_eq]
          obtain ⟨a₀, ha₀, ha₀h⟩ := (isSTPath_arc_at_vertex hD hP').2.2.2 w hw_node hws
          calc ({c : Arc D | c ∈ arcSetOfWalk p ∧ c.1.2 = w}).ncard
              ≤ ({a₀} : Set (Arc D)).ncard := Set.ncard_le_ncard
                (fun c ⟨hcP, hch⟩ ↦ (isSTPath_arc_at_vertex hD hP').2.1 c hcP a₀ ha₀
                  (hch.trans ha₀h.symm)) (Set.finite_singleton a₀)
            _ = 1 := Set.ncard_singleton a₀
        have hout_le : redOutDeg D s t w ≤ 1 := by
          rw [redOutDeg_def, hred_eq]
          obtain ⟨a₀, ha₀, ha₀t⟩ := (isSTPath_arc_at_vertex hD hP').2.2.1 w hw_node hwt
          calc ({c : Arc D | c ∈ arcSetOfWalk p ∧ c.1.1 = w}).ncard
              ≤ ({a₀} : Set (Arc D)).ncard := Set.ncard_le_ncard
                (fun c ⟨hcP, hct⟩ ↦ (isSTPath_arc_at_vertex hD hP').1 c hcP a₀ ha₀
                  (hct.trans ha₀t.symm)) (Set.finite_singleton a₀)
            _ = 1 := Set.ncard_singleton a₀
        exact ⟨by omega, by omega⟩
      have hcorr_p : IsCorridor D s t (arcSetOfWalk p) :=
        ⟨s, t, p, hp_pos, hp_path, rfl, fun c hc ↦ hred_eq ▸ hc, hdeg_p,
          Or.inl (by rw [redInDeg_source_eq_zero hD s t]; decide),
          Or.inr (by rw [redOutDeg_sink_eq_zero hD s t]; decide)⟩
      rw [corridorOf_eq_of_mem hD hcorr_p haP', corridorOf_eq_of_mem hD hcorr_p hbQ']
  · intro heq_corr
    have hc_a := corridorOf_spec hD ha; have hc_b := corridorOf_spec hD hb
    have hb_in_ca : b ∈ corridorOf D s t a := heq_corr ▸ hc_b.2
    ext x; refine ⟨fun ⟨hxP, hxa⟩ ↦ ⟨hxP, ?_⟩, fun ⟨hxP, hxb⟩ ↦ ⟨hxP, ?_⟩⟩
    · rw [← eq_equalities_flowPolytope hD ⟨_, _, hc_a.1⟩ hxP hc_a.2 hb_in_ca]; exact hxa
    · rw [eq_equalities_flowPolytope hD ⟨_, _, hc_a.1⟩ hxP hc_a.2 hb_in_ca]; exact hxb

/-- Helper for `prop_FDI`: if `D` has a unique `s`–`t` path, then `flowPolytope D s t` is a
singleton and every `a ∈ redArcs D s t` defines the empty facet `∅`. -/
lemma isPaperFacet_of_unique_stPath [Fintype N] {D : Digraph N} (hD : D.IsAcyclic) {s t : N}
    (h1 : ∃ P : Set (Arc D), IsSTPath D s t P ∧ ∀ Q, IsSTPath D s t Q → Q = P)
    {a : Arc D} (ha : a ∈ redArcs D s t) :
    IsPaperFacet (flowPolytope D s t) (arcZeroFace D s t a) := by
  classical
  obtain ⟨P, hP, huniq⟩ := h1
  have haP : a ∈ P := by obtain ⟨Q, hQ, haQ⟩ := ha; exact huniq Q hQ ▸ haQ
  have hpoly_eq : flowPolytope D s t = {charVec P} := by
    rw [flowPolytope_eq_convexHull hD]
    have hset : {charVec Q | (Q : Set (Arc D)) (_ : IsSTPath D s t Q)} = {charVec P} := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact ⟨fun ⟨Q, hQ, hQx⟩ ↦ hQx ▸ congrArg charVec (huniq Q hQ),
        fun h ↦ ⟨P, hP, h.symm⟩⟩
    rw [hset, convexHull_singleton]
  have hface_emp : arcZeroFace D s t a = ∅ := by
    ext x; simp only [mem_arcZeroFace_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hx; rw [hpoly_eq, Set.mem_singleton_iff] at hx
    rw [hx, charVec_apply, ite_eq_left_iff.mpr fun h ↦ absurd haP h]; norm_num
  rw [hpoly_eq, hface_emp, isPaperFacet_singleton_iff]

/-- A convex barycenter of all `s`–`t` path vertices is a flow strictly positive on every
reduced arc of `(D, s, t)`. -/
lemma exists_strictlyPositive_redArcs_flow [Fintype N] {D : Digraph N}
    {s t : N} (hp : ∃ P, IsSTPath D s t P) :
    ∃ x₀ ∈ flowPolytope D s t, ∀ c ∈ redArcs D s t, 0 < x₀ c := by
  classical
  obtain ⟨P₀, hP₀⟩ := hp
  let S_paths : Set (Set (Arc D)) := {P : Set (Arc D) | IsSTPath D s t P}
  let _ : Fintype S_paths := Fintype.ofFinite S_paths
  have hSne : Nonempty S_paths := ⟨⟨P₀, hP₀⟩⟩
  let x₀ : Arc D → ℝ := ((Fintype.card S_paths : ℝ)⁻¹) • ∑ P : S_paths, charVec P.1
  have hx₀_card : (0 : ℝ) < Fintype.card S_paths := Nat.cast_pos.mpr Fintype.card_pos
  have hx₀_P : x₀ ∈ flowPolytope D s t := by
    have hconv : Convex ℝ (flowPolytope D s t) := fun x' hx' y' hy' c d hc hd _ ↦
      ⟨fun e ↦ add_nonneg (mul_nonneg hc (hx'.1 e)) (mul_nonneg hd (hy'.1 e)),
       fun v hvs hvt ↦ by simp only [netOutflow_add, netOutflow_smul, hx'.2.1 v hvs hvt,
         hy'.2.1 v hvs hvt, mul_zero, add_zero],
       by simp only [netOutflow_add, netOutflow_smul, hx'.2.2, hy'.2.2]; linarith⟩
    have hsum1 : ∑ _P : S_paths, ((Fintype.card S_paths : ℝ)⁻¹) = 1 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hx₀_card.ne']
    rw [show x₀ = ∑ P : S_paths, ((Fintype.card S_paths : ℝ)⁻¹) • charVec P.1 by
      simp [x₀, Finset.smul_sum]]
    exact hconv.sum_mem (fun _ _ ↦ inv_nonneg.mpr hx₀_card.le) hsum1
      fun P _ ↦ charVec_mem_flowPolytope P.2
  refine ⟨x₀, hx₀_P, fun c ⟨P, hP, hcP⟩ ↦ ?_⟩
  simp only [x₀, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  have hle : (1 : ℝ) ≤ ∑ Q : S_paths, charVec Q.1 c := by
    simpa [charVec_apply, hcP] using
      Finset.single_le_sum (fun Q _ ↦ charVec_nonneg Q.1 c)
        (Finset.mem_univ (⟨P, hP⟩ : S_paths))
  exact mul_pos (inv_pos.mpr hx₀_card) (by linarith)

/-- Given a good corridor `C`, constructs a vector `y` vanishing outside `redArcs D s t`,
nonnegative outside `C`, equal to `-1` on `C`, and with unit `s`-to-`t` net outflow. -/
private lemma exists_goodCorridor_perturbation [Fintype N] {D : Digraph N} (hD : D.IsAcyclic)
    {s t : N} {C : Set (Arc D)} (hC : IsGoodCorridor D s t C) :
    ∃ y : Arc D → ℝ,
      (∀ c, c ∉ redArcs D s t → y c = 0) ∧
      (∀ c, c ∉ C → 0 ≤ y c) ∧
      (∀ c ∈ C, y c = -1) ∧
      (∀ v : N, v ≠ s → v ≠ t → netOutflow y v = 0) ∧
      netOutflow y s = 1 := by
  classical
  obtain ⟨u₁, uₘ, hCb, hu1_deg, huₘ_deg⟩ := hC
  have hCb_red : C ⊆ redArcs D s t := hCb.subset_redArcs
  have hCb_ne : u₁ ≠ uₘ := hCb.ne_endpoints hD
  obtain ⟨⟨a₁, ha₁C, ha₁t, ha₁_uniq⟩, ⟨aₘ, haₘC, haₘh, haₘ_uniq⟩, _⟩ :=
    isCorridorBetween_endpoints hD hCb
  obtain ⟨eₘ, heₘ_red, heₘ_h, heₘ_ne⟩ := exists_ne_redIn_of_two_le huₘ_deg aₘ
  obtain ⟨e₁, he₁_red, he₁_t, he₁_ne⟩ := exists_ne_redOut_of_two_le hu1_deg a₁
  obtain ⟨Qₘ, hQₘ, heₘ_Qₘ⟩ := heₘ_red; obtain ⟨qₘ, hpqₘ, hpqₘ2, hQₘ_eq⟩ := hQₘ
  have hQₘ' : IsSTPath D s t (arcSetOfWalk qₘ) := ⟨qₘ, hpqₘ, hpqₘ2, rfl⟩
  have heₘ_Qₘ' : eₘ ∈ arcSetOfWalk qₘ := hQₘ_eq ▸ heₘ_Qₘ
  obtain ⟨qₘ₁, _, _, hsqₘ⟩ :=
    walk_split_at_vertex qₘ (heₘ_h ▸ (endpoints_mem_walk heₘ_Qₘ').2)
  obtain ⟨Q₁, hQ₁, he₁_Q₁⟩ := he₁_red; obtain ⟨q₁, hpq₁, hpq₁2, hQ₁_eq⟩ := hQ₁
  have hQ₁' : IsSTPath D s t (arcSetOfWalk q₁) := ⟨q₁, hpq₁, hpq₁2, rfl⟩
  have he₁_Q₁' : e₁ ∈ arcSetOfWalk q₁ := hQ₁_eq ▸ he₁_Q₁
  obtain ⟨_, q₁₂, _, hsq₁⟩ :=
    walk_split_at_vertex q₁ (he₁_t ▸ (endpoints_mem_walk he₁_Q₁').1)
  let M : Set (Arc D) := arcSetOfWalk qₘ₁
  let P' : Set (Arc D) := arcSetOfWalk q₁₂
  let y : Arc D → ℝ := charVec M + charVec P' - charVec C
  have hM_sub : M ⊆ redArcs D s t := fun _ hcM ↦
    ⟨arcSetOfWalk qₘ, hQₘ', by rw [hsqₘ]; exact Or.inl hcM⟩
  have hP'_sub : P' ⊆ redArcs D s t := fun _ hcP ↦
    ⟨arcSetOfWalk q₁, hQ₁', by rw [hsq₁]; exact Or.inr hcP⟩
  have hMC_disj : Disjoint M C := Set.disjoint_left.mpr fun c hcM hcC ↦ by
    have hsub : C ⊆ arcSetOfWalk qₘ := isSTPath_subset_of_inter_isCorridorBetween hD hCb hQₘ'
      ⟨c, by rw [hsqₘ]; exact Or.inl hcM, hcC⟩
    have haₘ_eq : aₘ = eₘ := (isSTPath_arc_at_vertex hD hQₘ').2.1 aₘ (hsub haₘC) eₘ heₘ_Qₘ'
      (haₘh.trans heₘ_h.symm)
    exact heₘ_ne (haₘ_uniq eₘ (haₘ_eq ▸ haₘC) heₘ_h)
  have hPC_disj : Disjoint P' C := Set.disjoint_left.mpr fun c hcP hcC ↦ by
    have hsub : C ⊆ arcSetOfWalk q₁ := isSTPath_subset_of_inter_isCorridorBetween hD hCb hQ₁'
      ⟨c, by rw [hsq₁]; exact Or.inr hcP, hcC⟩
    have ha₁_eq : a₁ = e₁ := (isSTPath_arc_at_vertex hD hQ₁').1 a₁ (hsub ha₁C) e₁ he₁_Q₁'
      (ha₁t.trans he₁_t.symm)
    exact he₁_ne (ha₁_uniq e₁ (ha₁_eq ▸ ha₁C) he₁_t)
  have hst : s ≠ t := isSTPath_ne hQₘ'
  have hc_net : ∀ v : N, netOutflow y v = if v = s then 1 else if v = t then -1 else 0 := by
    intro v
    obtain ⟨pC, _, hpC_path, hCeq, _⟩ := hCb
    have hqm1_nodup : qₘ₁.arrows.Nodup := (hD.isPath_arrowWalk qₘ₁).nodup_arrows
    have hq12_nodup : q₁₂.arrows.Nodup := (hD.isPath_arrowWalk q₁₂).nodup_arrows
    have hpC_nodup : pC.arrows.Nodup := hpC_path.nodup_arrows
    have hy_def : y = charVec M + charVec P' - charVec C := rfl
    rw [hy_def, netOutflow_sub, netOutflow_add, netOutflow_charVec_arrowWalk qₘ₁ hqm1_nodup v,
      netOutflow_charVec_arrowWalk q₁₂ hq12_nodup v, hCeq,
      netOutflow_charVec_arrowWalk pC hpC_nodup v]
    have hu₁_ne_t : u₁ ≠ t := fun h ↦ by
      have := redOutDeg_sink_eq_zero hD s t
      have hpos := (redArcs_deg_pos (hCb_red ha₁C)).2
      change 1 ≤ redOutDeg D s t a₁.1.1 at hpos; rw [ha₁t, h, this] at hpos; omega
    have huₘ_ne_s : uₘ ≠ s := fun h ↦ by
      have := redInDeg_source_eq_zero hD s t
      have hpos := (redArcs_deg_pos (hCb_red haₘC)).1
      change 1 ≤ redInDeg D s t aₘ.1.2 at hpos; rw [haₘh, h, this] at hpos; omega
    rw [show (v = s) ↔ (s = v) from eq_comm, show (v = t) ↔ (t = v) from eq_comm]
    by_cases hvs : s = v
    · subst hvs; simp only [ite_true, hst.symm, ite_false]
      rcases ne_or_eq u₁ s with h1 | h1 <;> simp [h1, huₘ_ne_s]
    · by_cases hvt : t = v
      · subst hvt; simp only [hvs, ite_false, ite_true]
        rcases ne_or_eq uₘ t with h2' | h2' <;> simp [h2', hu₁_ne_t]
      · simp only [hvs, hvt, ite_false]
        by_cases hvu1 : u₁ = v
        · subst hvu1; simp [hCb_ne.symm]
        · by_cases hvum : uₘ = v
          · subst hvum; simp [hvu1]
          · simp [hvu1, hvum]
  refine ⟨y, fun c hc_not ↦ ?_, fun c hcC ↦ ?_, fun c hcC ↦ ?_,
    fun v hvs hvt ↦ by simp [hc_net v, hvs, hvt], by simp [hc_net s]⟩
  · have hcM : c ∉ M := fun h ↦ hc_not (hM_sub h)
    have hcP' : c ∉ P' := fun h ↦ hc_not (hP'_sub h)
    have hcC : c ∉ C := fun h ↦ hc_not (hCb_red h)
    simp [y, charVec_apply, hcM, hcP', hcC]
  · simp only [y, Pi.sub_apply, Pi.add_apply, charVec_apply, hcC, ↓reduceIte, sub_zero]
    exact add_nonneg (charVec_nonneg M c) (charVec_nonneg P' c)
  · have hcM : c ∉ M := fun h ↦ (Set.disjoint_left.mp hMC_disj) h hcC
    have hcP' : c ∉ P' := fun h ↦ (Set.disjoint_left.mp hPC_disj) h hcC
    simp [y, charVec_apply, hcM, hcP', hcC]

/-- For an arc `a` in an acyclic network `(D, s, t)`, the inequality `x(a) ≥ 0` defines a facet of
`flowPolytope D s t` if and only if `a ∈ redArcs D s t` and either `D` has a single `s`–`t` path
or `a` is good (`IsGoodArc D s t a`). -/
theorem prop_FDI [Fintype N] {D : Digraph N} (hD : D.IsAcyclic) {s t : N} (a : Arc D) :
    IsPaperFacet (flowPolytope D s t) (arcZeroFace D s t a) ↔
      a ∈ redArcs D s t ∧
        ((∃! P : Set (Arc D), IsSTPath D s t P) ∨ IsGoodArc D s t a) := by
  classical
  let _ : Fintype (Arc D) := Fintype.ofFinite _
  constructor
  · intro hF
    have ha : a ∈ redArcs D s t := by
      by_contra hnot
      exact hF.ne_self ((arcZeroFace_eq_flowPolytope_iff hD).mpr hnot)
    refine ⟨ha, ?_⟩
    by_cases h2 : ∃ P Q : Set (Arc D), IsSTPath D s t P ∧ IsSTPath D s t Q ∧ P ≠ Q
    · right
      have hc := corridorOf_spec hD ha
      rw [isGoodArc_iff hD ha]
      obtain ⟨⟨a₁, ha₁C, ha₁t, _⟩, ⟨aₘ, haₘC, haₘh, _⟩, _⟩ := isCorridorBetween_endpoints hD hc.1
      have ha₁_red := hc.1.subset_redArcs ha₁C
      have haₘ_red := hc.1.subset_redArcs haₘC
      have heq_a₁ : arcZeroFace D s t a₁ = arcZeroFace D s t a := by
        ext x; refine ⟨fun ⟨hxP, h1⟩ ↦ ⟨hxP, ?_⟩, fun ⟨hxP, h2'⟩ ↦ ⟨hxP, ?_⟩⟩
        · rw [← eq_equalities_flowPolytope hD ⟨_, _, hc.1⟩ hxP ha₁C hc.2]; exact h1
        · rw [eq_equalities_flowPolytope hD ⟨_, _, hc.1⟩ hxP ha₁C hc.2]; exact h2'
      have heq_aₘ : arcZeroFace D s t aₘ = arcZeroFace D s t a := by
        ext x; refine ⟨fun ⟨hxP, h1⟩ ↦ ⟨hxP, ?_⟩, fun ⟨hxP, h2'⟩ ↦ ⟨hxP, ?_⟩⟩
        · rw [← eq_equalities_flowPolytope hD ⟨_, _, hc.1⟩ hxP haₘC hc.2]; exact h1
        · rw [eq_equalities_flowPolytope hD ⟨_, _, hc.1⟩ hxP haₘC hc.2]; exact h2'
      obtain ⟨_, _, _, _, _, _, hmax₁, hmaxₘ⟩ := hc.1
      have hout1 : 1 ≤ redOutDeg D s t (corridorInit D s t a) :=
        ha₁t ▸ (redArcs_deg_pos ha₁_red).2
      have hinₘ : 1 ≤ redInDeg D s t (corridorTerm D s t a) :=
        haₘh ▸ (redArcs_deg_pos haₘ_red).1
      have hout_ge2 : 2 ≤ redOutDeg D s t (corridorInit D s t a) := by
        by_contra hlt; have hout_eq1 : redOutDeg D s t (corridorInit D s t a) = 1 := by omega
        exact lem_degree_1 hD h2 ha₁_red (Or.inl ⟨ha₁t.symm ▸ hmax₁.resolve_right
          (by simp [hout_eq1]), ha₁t.symm ▸ hout_eq1⟩) (heq_a₁ ▸ hF)
      have hin_ge2 : 2 ≤ redInDeg D s t (corridorTerm D s t a) := by
        by_contra hlt; have hin_eq1 : redInDeg D s t (corridorTerm D s t a) = 1 := by omega
        exact lem_degree_1 hD h2 haₘ_red (Or.inr ⟨haₘh.symm ▸ hin_eq1,
          haₘh.symm ▸ hmaxₘ.resolve_left (by simp [hin_eq1])⟩) (heq_aₘ ▸ hF)
      exact ⟨hout_ge2, hin_ge2⟩
    · left; push Not at h2
      obtain ⟨P, hP, _⟩ := ha; exact ⟨P, hP, fun Q hQ ↦ h2 Q P hQ hP⟩
  · rintro ⟨ha, ⟨P, hP, huniq⟩ | hgood⟩
    · exact isPaperFacet_of_unique_stPath hD ⟨P, hP, huniq⟩ ha
    · rw [isGoodArc_iff hD ha] at hgood
      have hc := corridorOf_spec hD ha
      set C := corridorOf D s t a
      have hC_good : IsGoodCorridor D s t C := ⟨_, _, hc.1, hgood.1, hgood.2⟩
      obtain ⟨y, _, hy_nn, hy_neg1, hy_cons, hy_s⟩ := exists_goodCorridor_perturbation hD hC_good
      rw [isPaperFacet_arcZeroFace_iff_maximal hD ha]
      intro b hb_red hsub_ab
      have hb_in_C : b ∈ C := by
        by_contra hb_notC
        have ⟨P₀, hP₀, _⟩ := ha
        obtain ⟨x₀, hx₀_P, hx₀_pos⟩ := exists_strictlyPositive_redArcs_flow ⟨P₀, hP₀⟩
        let t0 : ℝ := x₀ a
        have ht0_pos : 0 < t0 := hx₀_pos a ha
        let z : Arc D → ℝ := (1 + t0)⁻¹ • (x₀ + t0 • y)
        have hz_P : z ∈ flowPolytope D s t := by
          refine ⟨fun c ↦ ?_, fun v hvs hvt ↦ ?_, ?_⟩
          · simp only [z, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
            refine mul_nonneg (inv_nonneg.mpr (by linarith)) ?_
            by_cases hcC : c ∈ C
            · have heq_xa := eq_equalities_flowPolytope hD ⟨_, _, hc.1⟩ hx₀_P hcC hc.2
              rw [hy_neg1 c hcC, heq_xa]; linarith
            · exact add_nonneg (hx₀_P.1 c) (mul_nonneg ht0_pos.le (hy_nn c hcC))
          · simp only [z, netOutflow_smul, netOutflow_add, hx₀_P.2.1 v hvs hvt,
              hy_cons v hvs hvt, mul_zero, add_zero]
          · simp only [z, netOutflow_smul, netOutflow_add, hx₀_P.2.2, hy_s, mul_one]
            have h1t : 1 + t0 ≠ 0 := by linarith
            field_simp
        have hz_Fa : z ∈ arcZeroFace D s t a := by
          refine ⟨hz_P, ?_⟩
          simp [z, hy_neg1 a hc.2, t0]
        have hz_Fb : z ∈ arcZeroFace D s t b := hsub_ab hz_Fa
        have hz_b : z b = 0 := hz_Fb.2
        have hy_b_nn : 0 ≤ y b := hy_nn b hb_notC
        have hpos_b : 0 < z b := by
          simp only [z, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
          exact mul_pos (inv_pos.mpr (by linarith))
            (add_pos_of_pos_of_nonneg (hx₀_pos b hb_red) (mul_nonneg ht0_pos.le hy_b_nn))
        linarith
      exact Subset.antisymm (fun x ⟨hxP, hxb⟩ ↦ ⟨hxP, by
        rw [eq_equalities_flowPolytope hD ⟨_, _, hc.1⟩ hxP hc.2 hb_in_C]; exact hxb⟩)
        hsub_ab

/-- In a network with a unique `s`–`t` path, `flowPolytope D s t` is a singleton with `1` empty
facet and `0` good corridors. -/
theorem cor_number_facets_single_path [Fintype N] {D : Digraph N} (hD : D.IsAcyclic) {s t : N} :
    (∃! P : Set (Arc D), IsSTPath D s t P) →
      {F : Set (Arc D → ℝ) | IsPaperFacet (flowPolytope D s t) F}.ncard = 1 ∧
      ({C : Set (Arc D) | IsGoodCorridor D s t C}.ncard = 0) := by
  rintro ⟨P, hP, huniq⟩
  have hpoly_eq : flowPolytope D s t = {charVec P} := by
    rw [flowPolytope_eq_convexHull hD]
    have hset : {charVec Q | (Q : Set (Arc D)) (_ : IsSTPath D s t Q)} = {charVec P} := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact ⟨fun ⟨Q, hQ, hQx⟩ ↦ hQx ▸ congrArg charVec (huniq Q hQ),
        fun h ↦ ⟨P, hP, h.symm⟩⟩
    rw [hset, convexHull_singleton]
  constructor
  · have hset : {F : Set (Arc D → ℝ) | IsPaperFacet (flowPolytope D s t) F} = {∅} := by
      ext F; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, hpoly_eq,
        isPaperFacet_singleton_iff]
    rw [hset, Set.ncard_singleton]
  · rw [Set.ncard_eq_zero (hs := Set.toFinite _)]
    ext C; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨u₁, uₘ, hC, hu1, _⟩
    obtain ⟨a₁, ha₁C, ha₁t, _⟩ := (isCorridorBetween_endpoints hD hC).1
    obtain ⟨b₁, hb₁_red, hb₁_t, hb₁_ne⟩ := exists_ne_redOut_of_two_le hu1 a₁
    obtain ⟨Q₁, hQ₁, ha₁Q₁⟩ := hC.subset_redArcs ha₁C
    obtain ⟨Q₂, hQ₂, hb₁Q₂⟩ := hb₁_red
    have h1 : Q₁ = P := huniq Q₁ hQ₁
    have h2 : Q₂ = P := huniq Q₂ hQ₂
    rw [h1] at ha₁Q₁; rw [h2] at hb₁Q₂
    exact hb₁_ne ((isSTPath_arc_at_vertex hD hP).1 b₁ hb₁Q₂ a₁ ha₁Q₁
      (hb₁_t.trans ha₁t.symm))

/-- When `(D, s, t)` has at least two distinct `s`–`t` paths, the number of facets of
`flowPolytope D s t` equals the number of good corridors of `D`. -/
theorem cor_number_facets_of_two_paths [Fintype N] {D : Digraph N} (hD : D.IsAcyclic) {s t : N}
    (h2 : ∃ P Q : Set (Arc D), IsSTPath D s t P ∧ IsSTPath D s t Q ∧ P ≠ Q) :
    {F : Set (Arc D → ℝ) | IsPaperFacet (flowPolytope D s t) F}.ncard =
      {C : Set (Arc D) | IsGoodCorridor D s t C}.ncard := by
  classical
  let _ : Fintype (Arc D) := Fintype.ofFinite _
  have hnot1 : ¬ ∃! P : Set (Arc D), IsSTPath D s t P := by
    rintro ⟨R, _, hR⟩; obtain ⟨P, Q, hP, hQ, hPQ⟩ := h2
    exact hPQ ((hR P hP).trans (hR Q hQ).symm)
  have hF_bij : ∃ f : {C : Set (Arc D) | IsGoodCorridor D s t C} →
      {F : Set (Arc D → ℝ) | IsPaperFacet (flowPolytope D s t) F}, Bijective f := by
    have haC : ∀ C ∈ {C : Set (Arc D) | IsGoodCorridor D s t C},
        ∃ a ∈ C, a ∈ redArcs D s t := fun C hC ↦ by
      obtain ⟨u₁, uₘ, hCb, _⟩ := hC
      obtain ⟨a, ha⟩ := hCb.nonempty
      exact ⟨a, ha, hCb.subset_redArcs ha⟩
    let pick : {C : Set (Arc D) | IsGoodCorridor D s t C} → Arc D := fun C ↦
      Classical.choose (haC C.1 C.2)
    have hpick_mem (C : {C : Set (Arc D) | IsGoodCorridor D s t C}) : pick C ∈ C.1 :=
      (Classical.choose_spec (haC C.1 C.2)).1
    have hpick_red (C : {C : Set (Arc D) | IsGoodCorridor D s t C}) :
        pick C ∈ redArcs D s t := (Classical.choose_spec (haC C.1 C.2)).2
    have hpick_corr (C : {C : Set (Arc D) | IsGoodCorridor D s t C}) :
        corridorOf D s t (pick C) = C.1 :=
      corridorOf_eq_of_mem hD C.2.isCorridor (hpick_mem C)
    have hpick_good (C : {C : Set (Arc D) | IsGoodCorridor D s t C}) :
        IsGoodArc D s t (pick C) := ⟨C.1, C.2.isCorridor, hpick_mem C, C.2⟩
    refine ⟨fun C ↦ ⟨arcZeroFace D s t (pick C),
      (prop_FDI hD (pick C)).mpr ⟨hpick_red C, Or.inr (hpick_good C)⟩⟩, ?_, ?_⟩
    · intro C₁ C₂ heq
      have heqF : arcZeroFace D s t (pick C₁) = arcZeroFace D s t (pick C₂) :=
        congrArg Subtype.val heq
      have hcorr := (lem_AequalB hD (hpick_red C₁) (hpick_red C₂)
        ((prop_FDI hD (pick C₁)).mpr ⟨hpick_red C₁, Or.inr (hpick_good C₁)⟩)
        ((prop_FDI hD (pick C₂)).mpr ⟨hpick_red C₂, Or.inr (hpick_good C₂)⟩)).mp heqF
      exact Subtype.ext (by rw [← hpick_corr C₁, ← hpick_corr C₂, hcorr])
    · rintro ⟨F, hF⟩
      obtain ⟨a, ha_red, rfl⟩ := exists_arc_eq_of_isPaperFacet_flowPolytope hD hF
      have hgood : IsGoodArc D s t a := ((prop_FDI hD a).mp hF).2.resolve_left hnot1
      have hC_good : IsGoodCorridor D s t (corridorOf D s t a) := by
        obtain ⟨C', hC', haC', hC'g⟩ := hgood
        rwa [corridorOf_eq_of_mem hD hC' haC']
      refine ⟨⟨corridorOf D s t a, hC_good⟩, Subtype.ext ?_⟩
      exact ((lem_AequalB hD (hpick_red ⟨corridorOf D s t a, hC_good⟩) ha_red
        ((prop_FDI hD _).mpr ⟨hpick_red _, Or.inr (hpick_good _)⟩) hF).mpr (by
          rw [hpick_corr ⟨corridorOf D s t a, hC_good⟩]))
  obtain ⟨f, hf_bij⟩ := hF_bij
  exact (Set.ncard_congr' (Equiv.ofBijective f hf_bij)).symm

/-- Either `D` has a unique `s`–`t` path (in which case `flowPolytope D s t` is a singleton with
`1` empty facet and `0` good corridors), or the number of facets of `flowPolytope D s t` equals
the number of good corridors of `D`. -/
theorem cor_number_facets [Fintype N] {D : Digraph N} (hD : D.IsAcyclic) {s t : N} :
    (∃! P : Set (Arc D), IsSTPath D s t P) ∧
        {F : Set (Arc D → ℝ) | IsPaperFacet (flowPolytope D s t) F}.ncard = 1 ∧
        {C : Set (Arc D) | IsGoodCorridor D s t C}.ncard = 0 ∨
      {F : Set (Arc D → ℝ) | IsPaperFacet (flowPolytope D s t) F}.ncard =
        {C : Set (Arc D) | IsGoodCorridor D s t C}.ncard := by
  by_cases h2 : ∃ P Q : Set (Arc D), IsSTPath D s t P ∧ IsSTPath D s t Q ∧ P ≠ Q
  · exact Or.inr (cor_number_facets_of_two_paths hD h2)
  · by_cases h1 : ∃ P : Set (Arc D), IsSTPath D s t P
    · obtain ⟨P, hP⟩ := h1
      push Not at h2
      have huniq : ∃! P : Set (Arc D), IsSTPath D s t P := ⟨P, hP, fun Q hQ ↦ h2 Q P hQ hP⟩
      exact Or.inl ⟨huniq, cor_number_facets_single_path hD huniq⟩
    · right
      have hpoly : flowPolytope D s t = ∅ := by
        rw [flowPolytope_eq_convexHull hD]
        have : {charVec P | (P : Set (Arc D)) (_ : IsSTPath D s t P)} = ∅ := by
          ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          rintro ⟨P, hP, _⟩; exact h1 ⟨P, hP⟩
        rw [this, convexHull_empty]
      have hF0 : {F : Set (Arc D → ℝ) | IsPaperFacet (flowPolytope D s t) F} = ∅ := by
        ext F; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro hF; rw [hpoly] at hF
        exact hF.ne_self (subset_empty_iff.mp hF.1.subset)
      have hC0 : {C : Set (Arc D) | IsGoodCorridor D s t C} = ∅ := by
        ext C; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro hC
        obtain ⟨a, ha⟩ := (let ⟨_, _, hCb⟩ := hC.isCorridor; hCb.nonempty)
        obtain ⟨P, hP, _⟩ := hC.isCorridor.subset_redArcs ha
        exact h1 ⟨P, hP⟩
      simp only [hF0, hC0, Set.ncard_empty]

/-! ### Minimum-size affine descriptions -/

/-- The reduced affine system determined by a subset `B ⊆ Arc D` of nonnegativity constraints
together with the reduced conservation equations and zeroing of non-reduced arcs. -/
def corridorDescription [Fintype N] (D : Digraph N) (s t : N) (B : Set (Arc D)) :
    Set (Arc D → ℝ) :=
  {x : Arc D → ℝ | (∀ a, a ∉ redArcs D s t → x a = 0) ∧
    (∀ v ∈ redNodes D s t, v ≠ s → v ≠ t → netOutflow x v = 0) ∧
    (s ∈ redNodes D s t → netOutflow x s = 1) ∧
    (∀ b ∈ B, 0 ≤ x b)}

lemma mem_corridorDescription_iff [Fintype N] (D : Digraph N) (s t : N) (B : Set (Arc D))
    (x : Arc D → ℝ) :
    x ∈ corridorDescription D s t B ↔
      (∀ a, a ∉ redArcs D s t → x a = 0) ∧
      (∀ v ∈ redNodes D s t, v ≠ s → v ≠ t → netOutflow x v = 0) ∧
      (s ∈ redNodes D s t → netOutflow x s = 1) ∧
      (∀ b ∈ B, 0 ≤ x b) := Iff.rfl

private lemma mem_redNodes_of_isSTPath {D : Digraph N} {s t : N} {P : Set (Arc D)}
    (hP : IsSTPath D s t P) : s ∈ redNodes D s t := by
  have hst := isSTPath_ne hP
  obtain ⟨p, hp_pos, hp_path, _⟩ := hP
  obtain ⟨u, v, e, ha, hsu, _⟩ :=
    ArrowWalk.exists_mem_arrows_source_mem_target_notMem p (Set.mem_singleton s)
      (by simpa [Set.mem_singleton_iff] using hst.symm)
  rw [Set.mem_singleton_iff] at hsu
  exact ⟨⟨(u, v), e.down⟩, ⟨arcSetOfWalk p, ⟨p, hp_pos, hp_path, rfl⟩,
    (mem_arcSetOfWalk_iff p _).mpr ha⟩, Or.inl hsu⟩

private lemma netOutflow_eq_zero_of_notMem_redNodes [Fintype N] {D : Digraph N} {s t : N}
    {x : Arc D → ℝ} (hx_off : ∀ a, a ∉ redArcs D s t → x a = 0)
    {v : N} (hv : v ∉ redNodes D s t) : netOutflow x v = 0 := by
  classical
  let _ : Fintype (Arc D) := Fintype.ofFinite _
  rw [netOutflow_eq_redSum hx_off v]
  have hsum0 : ∀ P : Arc D → Prop, (∀ a, P a → a ∈ redArcs D s t ∧ (a.1.1 = v ∨ a.1.2 = v)) →
      (∑ a : Arc D, @ite ℝ (P a) (Classical.propDecidable _) (x a) 0) = 0 := fun P hP ↦
    Finset.sum_eq_zero fun a _ ↦ by
      by_cases haP : P a
      · obtain ⟨ha_red, hor⟩ := hP a haP
        exact absurd ⟨a, ha_red, hor⟩ hv
      · exact @ite_eq_right_iff ℝ _ (Classical.propDecidable _) _ _ |>.mpr fun h ↦ absurd h haP
  rw [hsum0 _ fun _ h ↦ ⟨h.1, Or.inl h.2⟩, hsum0 _ fun _ h ↦ ⟨h.1, Or.inr h.2⟩, sub_zero]

/-- If `B` meets every corridor of `D` and `D` has at least one `s`–`t` path, then
`corridorDescription D s t B = flowPolytope D s t`. -/
theorem eq_minimum [Fintype N] {D : Digraph N} (hD : D.IsAcyclic) {s t : N}
    (hp : ∃ P, IsSTPath D s t P) {B : Set (Arc D)}
    (hB : ∀ C, IsCorridor D s t C → ∃ b ∈ B, b ∈ C) :
    corridorDescription D s t B = flowPolytope D s t := by
  classical
  obtain ⟨P₀, hP₀⟩ := hp
  have hs_red : s ∈ redNodes D s t := mem_redNodes_of_isSTPath hP₀
  ext x
  constructor
  · rintro ⟨hx_off, hx_cons, hx_s, hx_B⟩
    refine ⟨fun a ↦ ?_, fun v hvs hvt ↦ ?_, hx_s hs_red⟩
    · by_cases ha : a ∈ redArcs D s t
      · obtain ⟨b, hbB, hbC⟩ := hB (corridorOf D s t a) ⟨_, _, (corridorOf_spec hD ha).1⟩
        rw [eq_equalities hD ⟨_, _, (corridorOf_spec hD ha).1⟩ hx_off hx_cons
          (corridorOf_spec hD ha).2 hbC]
        exact hx_B b hbB
      · rw [hx_off a ha]
    · by_cases hv : v ∈ redNodes D s t
      · exact hx_cons v hv hvs hvt
      · exact netOutflow_eq_zero_of_notMem_redNodes hx_off hv
  · intro hxP
    refine ⟨fun _ ha ↦ flowPolytope_eq_zero_of_notMem_redArcs hD hxP ha,
      fun v _ hvs hvt ↦ hxP.2.1 v hvs hvt, fun _ ↦ hxP.2.2, fun b _ ↦ hxP.1 b⟩

/-- If `D` has at least two distinct `s`–`t` paths and `B` meets every good corridor of `D`,
then `corridorDescription D s t B = flowPolytope D s t`. -/
theorem eq_minimum_good [Fintype N] {D : Digraph N} (hD : D.IsAcyclic) {s t : N}
    (h2 : ∃ P Q : Set (Arc D), IsSTPath D s t P ∧ IsSTPath D s t Q ∧ P ≠ Q)
    {B : Set (Arc D)} (hB : ∀ C, IsGoodCorridor D s t C → ∃ b ∈ B, b ∈ C) :
    corridorDescription D s t B = flowPolytope D s t := by
  classical
  let _ : Fintype (Arc D) := Fintype.ofFinite _
  obtain ⟨P₀, Q₀, hP₀, hQ₀, hPQ₀⟩ := h2
  have hs_red : s ∈ redNodes D s t := mem_redNodes_of_isSTPath hP₀
  have hnot1 : ¬ ∃! P : Set (Arc D), IsSTPath D s t P := by
    rintro ⟨R, _, hR⟩
    exact hPQ₀ ((hR P₀ hP₀).trans (hR Q₀ hQ₀).symm)
  ext x
  constructor
  · rintro ⟨hx_off, hx_cons, hx_s, hx_B⟩
    refine ⟨fun a ↦ ?_, fun v hvs hvt ↦ ?_, hx_s hs_red⟩
    · by_contra hneg
      push Not at hneg
      have ha_red : a ∈ redArcs D s t := by
        by_contra hnot; rw [hx_off a hnot] at hneg; linarith
      obtain ⟨x₀, hx₀_P, hx₀_pos⟩ := exists_strictlyPositive_redArcs_flow ⟨P₀, hP₀⟩
      let Neg : Finset (Arc D) := Finset.univ.filter fun c : Arc D ↦ x c < 0
      have ha_Neg : a ∈ Neg := Finset.mem_filter.mpr ⟨Finset.mem_univ a, hneg⟩
      have hNeg_ne : Neg.Nonempty := ⟨a, ha_Neg⟩
      let r : Arc D → ℝ := fun c ↦ x₀ c / (x₀ c - x c)
      obtain ⟨c₀, hc₀_Neg, hc₀_min⟩ := Neg.exists_min_image r hNeg_ne
      have hc₀_lt : x c₀ < 0 := (Finset.mem_filter.mp hc₀_Neg).2
      have hc₀_red : c₀ ∈ redArcs D s t := by
        by_contra hnot; rw [hx_off c₀ hnot] at hc₀_lt; linarith
      have hc₀_pos : 0 < x₀ c₀ := hx₀_pos c₀ hc₀_red
      let t₀ : ℝ := r c₀
      have ht₀_pos : 0 < t₀ := div_pos hc₀_pos (by linarith)
      have ht₀_lt1 : t₀ < 1 := by
        dsimp [t₀, r]; rw [div_lt_one (by linarith)]; linarith
      let y : Arc D → ℝ := (1 - t₀) • x₀ + t₀ • x
      have hy_nonneg : ∀ c : Arc D, 0 ≤ y c := fun c ↦ by
        simp only [y, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        by_cases hc : x c < 0
        · have hc_Neg : c ∈ Neg := Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc⟩
          have hc_red : c ∈ redArcs D s t := by
            by_contra hnot; rw [hx_off c hnot] at hc; linarith
          have hle_t : t₀ ≤ r c := hc₀_min c hc_Neg
          have hden : 0 < x₀ c - x c := by linarith [hx₀_pos c hc_red]
          have hmul := (le_div_iff₀ hden).mp hle_t
          linarith
        · push Not at hc
          exact add_nonneg (mul_nonneg (by linarith) (hx₀_P.1 c)) (mul_nonneg ht₀_pos.le hc)
      have hy_cons : ∀ v, v ≠ s → v ≠ t → netOutflow y v = 0 := fun v hvs hvt ↦ by
        have hxv : netOutflow x v = 0 := by
          by_cases hv : v ∈ redNodes D s t
          · exact hx_cons v hv hvs hvt
          · exact netOutflow_eq_zero_of_notMem_redNodes hx_off hv
        simp only [y, netOutflow_add, netOutflow_smul, hx₀_P.2.1 v hvs hvt, hxv, mul_zero,
          add_zero]
      have hy_s : netOutflow y s = 1 := by
        simp only [y, netOutflow_add, netOutflow_smul, hx₀_P.2.2, hx_s hs_red, mul_one]; ring
      have hy_P : y ∈ flowPolytope D s t := ⟨hy_nonneg, hy_cons, hy_s⟩
      have hy_c₀ : y c₀ = 0 := by
        simp only [y, Pi.add_apply, Pi.smul_apply, smul_eq_mul, t₀, r]
        have hden : x₀ c₀ - x c₀ ≠ 0 := by linarith
        field_simp; ring
      have hpoly := isPolytope_flowPolytope hD s t
      have hdim_pos : 1 ≤ Convex.affineDim (flowPolytope D s t) := by
        have hsub : {charVec P₀, charVec Q₀} ⊆ flowPolytope D s t := by
          rintro z (rfl | rfl)
          · exact charVec_mem_flowPolytope hP₀
          · exact charVec_mem_flowPolytope hQ₀
        have h1 := Convex.affineDim_mono hsub
        have hpair : Convex.affineDim ({charVec P₀, charVec Q₀} : Set (Arc D → ℝ)) = 1 := by
          rw [Convex.affineDim_def, vectorSpan_pair]
          exact finrank_span_singleton (sub_ne_zero.mpr fun h ↦ hPQ₀ (charVec_injective h))
        omega
      have hmin_sub : Convex.minimalFace (flowPolytope D s t) y ⊆ arcZeroFace D s t c₀ :=
        Convex.minimalFace_subset (isFace_arcZeroFace D s t c₀) ⟨hy_P, hy_c₀⟩
      have hmin_ne : Convex.minimalFace (flowPolytope D s t) y ≠ flowPolytope D s t := fun heq ↦ by
        have hx₀_min : x₀ ∈ Convex.minimalFace (flowPolytope D s t) y := by
          rw [heq]; exact hx₀_P
        have hx₀_face : x₀ ∈ arcZeroFace D s t c₀ := hmin_sub hx₀_min
        linarith [hx₀_face.2]
      obtain ⟨F, hF_facet, hmin_F⟩ := Convex.exists_isFacet_superset hpoly
        (Convex.isFace_minimalFace hpoly hy_P) (Convex.minimalFace_nonempty _ y) hmin_ne
      have hF_paper : IsPaperFacet (flowPolytope D s t) F :=
        (isPaperFacet_iff_isFacet hpoly hdim_pos).mpr hF_facet
      obtain ⟨d, hd_red, rfl⟩ := exists_arc_eq_of_isPaperFacet_flowPolytope hD hF_paper
      have hd_good : IsGoodArc D s t d := ((prop_FDI hD d).mp hF_paper).2.resolve_left hnot1
      have hC_good : IsGoodCorridor D s t (corridorOf D s t d) := by
        obtain ⟨C', hC', hdC', hC'g⟩ := hd_good
        rwa [corridorOf_eq_of_mem hD hC' hdC']
      obtain ⟨b, hbB, hbC⟩ := hB (corridorOf D s t d) hC_good
      have hb_red : b ∈ redArcs D s t := hC_good.isCorridor.subset_redArcs hbC
      have hy_F : y ∈ arcZeroFace D s t d := hmin_F (Convex.mem_minimalFace _ y)
      have hy_b : y b = 0 := by
        have heq_db := eq_equalities_flowPolytope hD hC_good.isCorridor hy_P
          (corridorOf_spec hD hd_red).2 hbC
        rw [← heq_db]; exact hy_F.2
      have hxb : 0 ≤ x b := hx_B b hbB
      have hpos_yb : 0 < y b := by
        simp only [y, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) (hx₀_pos b hb_red))
          (mul_nonneg ht₀_pos.le hxb)
      linarith
    · by_cases hv : v ∈ redNodes D s t
      · exact hx_cons v hv hvs hvt
      · exact netOutflow_eq_zero_of_notMem_redNodes hx_off hv
  · intro hxP
    refine ⟨fun _ ha ↦ flowPolytope_eq_zero_of_notMem_redArcs hD hxP ha,
      fun v _ hvs hvt ↦ hxP.2.1 v hvs hvt, fun _ ↦ hxP.2.2, fun b _ ↦ hxP.1 b⟩

/-- When `(D, s, t)` has at least two distinct `s`–`t` paths, `corridorDescription D s t B`
coincides with `flowPolytope D s t` if and only if `B` meets every good corridor of `D`. -/
theorem eq_minimum_good_iff [Fintype N] {D : Digraph N} (hD : D.IsAcyclic) {s t : N}
    (h2 : ∃ P Q : Set (Arc D), IsSTPath D s t P ∧ IsSTPath D s t Q ∧ P ≠ Q)
    (B : Set (Arc D)) :
    corridorDescription D s t B = flowPolytope D s t ↔
      ∀ C, IsGoodCorridor D s t C → ∃ b ∈ B, b ∈ C := by
  classical
  refine ⟨fun heq C hC_good ↦ ?_, fun hB ↦ eq_minimum_good hD h2 hB⟩
  by_contra hno
  push Not at hno
  obtain ⟨a, haC⟩ := (let ⟨_, _, hCb⟩ := hC_good.isCorridor; hCb.nonempty)
  have ha_red : a ∈ redArcs D s t := hC_good.isCorridor.subset_redArcs haC
  obtain ⟨y, hy_off, hy_nn, hy_neg1, hy_cons, hy_s⟩ := exists_goodCorridor_perturbation hD hC_good
  have ⟨P₀, hP₀, _⟩ := ha_red
  obtain ⟨x₀, hx₀_P, hx₀_pos⟩ := exists_strictlyPositive_redArcs_flow ⟨P₀, hP₀⟩
  let t0 : ℝ := 2 * x₀ a
  have ht0_pos : 0 < t0 := by positivity [hx₀_pos a ha_red]
  let z' : Arc D → ℝ := (1 + t0)⁻¹ • (x₀ + t0 • y)
  have hz'_desc : z' ∈ corridorDescription D s t B := by
    refine ⟨fun c hc_not ↦ ?_, fun v _ hvs hvt ↦ ?_, fun _ ↦ ?_, fun b hbB ↦ ?_⟩
    · have hx₀c : x₀ c = 0 := flowPolytope_eq_zero_of_notMem_redArcs hD hx₀_P hc_not
      simp [z', hx₀c, hy_off c hc_not]
    · simp only [z', netOutflow_smul, netOutflow_add, hx₀_P.2.1 v hvs hvt,
        hy_cons v hvs hvt, mul_zero, add_zero]
    · simp only [z', netOutflow_smul, netOutflow_add, hx₀_P.2.2, hy_s, mul_one]
      have h1t : 1 + t0 ≠ 0 := by linarith
      field_simp
    · simp only [z', Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.mpr (by linarith))
        (add_nonneg (hx₀_P.1 b) (mul_nonneg ht0_pos.le (hy_nn b (hno b hbB))))
  have hz'_P : z' ∈ flowPolytope D s t := heq ▸ hz'_desc
  have hz'_neg : z' a < 0 := by
    simp only [z', Pi.smul_apply, Pi.add_apply, smul_eq_mul, hy_neg1 a haC, t0]
    have hxa : 0 < x₀ a := hx₀_pos a ha_red
    have h1t : 0 < 1 + 2 * x₀ a := by linarith
    exact mul_neg_of_pos_of_neg (inv_pos.mpr h1t) (by nlinarith)
  linarith [hz'_P.1 a]

end FacetTheory

end Papers.arxiv_2207_06925

