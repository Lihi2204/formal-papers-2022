module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gábor Somlai, "A new proof of Rédei's
   theorem on the number of directions", arXiv:2212.12823v1,
   https://arxiv.org/abs/2212.12823. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_12823.KissSomlai

import PaperLib.FieldTheory.FiniteDirection.Defs

/-!
# Projection-Size Direction Bound

This module formalizes the Section 2 projection-size direction bound (Theorem 2.3) from Gábor
Somlai,
*A new proof of Rédei's theorem on the number of directions*
(`main.tex`, `arXiv:2212.12823v1`), bounding the number of
projective directions determined by a non-collinear `p`-element subset `H ⊆ ZMod p × ZMod p`
in terms of the cardinalities of its coordinate projections, together with counterexamples and
negation when non-collinearity is omitted.

## Main declarations

* `Papers.arxiv_2212_12823.card_projDirs_ge_sub_min_proj`: if `H ⊆ ZMod p × ZMod p` is a
  non-collinear set of cardinality `p`, then
  `p - min (Prod.fst '' H).ncard (Prod.snd '' H).ncard + 2 ≤ (projDirs (ZMod p) H).ncard`.
* `Papers.arxiv_2212_12823.card_projDirs_ge_sub_min_proj_eq`: named-projection form with
  explicit projection sizes `a = (Prod.fst '' H).ncard` and `b = (Prod.snd '' H).ncard`.
* `Papers.arxiv_2212_12823.proj_dirs_min_unrepaired_counterexample`: proves for every prime `p`
  that both the horizontal line `{(i, 0) | i : ZMod p}` (`a = p`, `b = 1`) and the diagonal
  `{(i, i) | i : ZMod p}` (`a = p`, `b = p`) determine only `1 < p - min a b + 2` direction.
* `Papers.arxiv_2212_12823.not_proj_dirs_min_unrepaired`: negation of the un-repaired universal
  statement without non-collinearity.
* `Papers.arxiv_2212_12823.witness_card_projDirs_ge_sub_min_proj_five`: positive non-degenerate
  witness on `ZMod 5` for the parabola `H = {(x, x ^ 2) | x : ZMod 5}`.

## Source correspondence

* `main.tex` (`arXiv:2212.12823v1`), Section 2 (Theorem 2.3,
  lines 309–314): `Papers.arxiv_2212_12823.card_projDirs_ge_sub_min_proj`,
  `Papers.arxiv_2212_12823.card_projDirs_ge_sub_min_proj_eq`.

## Formalization notes

In `main.tex` (`arXiv:2212.12823v1`), Section 2 (Theorem 2.3, lines 309–314)
states the lower bound `p - min a b + 2` without assuming that `H` is non-collinear; any line of
cardinality `p` determines only `1` direction, violating the bound for every prime `p`
(`Papers.arxiv_2212_12823.proj_dirs_min_unrepaired_counterexample`,
`Papers.arxiv_2212_12823.not_proj_dirs_min_unrepaired`). In addition, the proof sketch
attributes `p - a` to the multiplicity of `0` as a root of the reduced projection polynomial rather
than the `p - a` distinct roots outside `Prod.fst '' H`, and for the horizontal line `(0, 0)`-fiber
size `p ≡ 0 (mod p)` causes the reduced horizontal projection polynomial to vanish identically.
-/

@[expose] public section

namespace Papers.arxiv_2212_12823

open Finset Polynomial FiniteField

section ProjBound

private lemma card_projDirs_ge_sub_fst_proj {p : ℕ} [hp : Fact p.Prime]
    {K : Set (ZMod p × ZMod p)} (hK : K.ncard = p) (hnc : ¬ Collinear (ZMod p) K) :
    p - (Prod.fst '' K).ncard + 2 ≤ (projDirs (ZMod p) K).ncard := by
  classical
  by_cases hfull : (Prod.fst '' K).ncard = p
  · rw [hfull, Nat.sub_self, zero_add]
    exact two_le_ncard_projDirs_of_not_collinear hnc
  · have huniv : (Set.univ : Set (ZMod p)).ncard = p := by
      rw [Set.ncard_univ, Nat.card_zmod]
    have hle_p : (Prod.fst '' K).ncard ≤ p :=
      (Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)).trans_eq huniv
    have hlt_p : (Prod.fst '' K).ncard < p := lt_of_le_of_ne hle_p hfull
    have hv_lt : ∀ i : ZMod p, verticalProjCount K i < p := by
      intro i
      by_contra! hge
      have hveq : verticalProjCount K i = p :=
        le_antisymm (by simpa [Nat.card_zmod] using verticalProjCount_le_card K i) hge
      have hfib_eq : {j : ZMod p | (i, j) ∈ K} = Set.univ := by
        apply Set.eq_of_subset_of_ncard_le (Set.subset_univ _) _ (Set.toFinite _)
        rw [← verticalProjCount_def, hveq, huniv]
      have hsub : K ⊆ (AffineSubspace.mk' (i, (0 : ZMod p))
          (verticalDir (ZMod p)).submodule : Set (ZMod p × ZMod p)) := by
        have hK_eq : ((fun j : ZMod p ↦ (i, j)) '' Set.univ) = K := by
          apply Set.eq_of_subset_of_ncard_le
          · rintro _ ⟨j, _, rfl⟩
            have hj : j ∈ {y : ZMod p | (i, y) ∈ K} := by rw [hfib_eq]; trivial
            exact hj
          · rw [Set.ncard_image_of_injective _ (fun _ _ h ↦ congrArg Prod.snd h), huniv, hK]
          · exact Set.toFinite _
        rw [← hK_eq]
        rintro _ ⟨j, _, rfl⟩
        simp [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, mem_submodule_verticalDir_iff]
      apply hnc
      rw [collinear_iff_exists_affineSubspace_finrank_eq_one]
      refine ⟨AffineSubspace.mk' (i, (0 : ZMod p)) (verticalDir (ZMod p)).submodule, ?_, hsub⟩
      rw [AffineSubspace.direction_mk', Projectivization.finrank_submodule]
    have hr_ne : reducedProjPoly K ≠ 0 := by
      intro h0
      have hv0 : ∀ i : ZMod p, verticalProjCount K i = 0 := fun i ↦ by
        have hcast : (verticalProjCount K i : ZMod p) = 0 := by
          rw [← eval_reducedProjPoly K i, h0, Polynomial.eval_zero]
        exact Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff _ _).mp hcast) (hv_lt i)
      have hsum0 : K.ncard = 0 := by
        rw [← sum_verticalProjCount K]
        exact Finset.sum_eq_zero fun i _ ↦ hv0 i
      have hpos : 0 < p := hp.out.pos
      omega
    let F_fst : Finset (ZMod p) := Finset.univ.filter (· ∈ Prod.fst '' K)
    let Z_roots : Finset (ZMod p) := Finset.univ.filter (· ∉ Prod.fst '' K)
    have hF_card : F_fst.card = (Prod.fst '' K).ncard := by
      rw [← Set.ncard_coe_finset]
      congr 1
      ext i
      simp [F_fst]
    have hZ_eq : Z_roots = F_fstᶜ := by
      ext i
      simp [Z_roots, F_fst]
    have hZ_card : Z_roots.card = p - (Prod.fst '' K).ncard := by
      have hc : F_fst.card + F_fstᶜ.card = p := by
        rw [Finset.card_add_card_compl, ZMod.card p]
      rw [hZ_eq, ← hF_card]
      omega
    have hroots : ∀ i ∈ Z_roots, (reducedProjPoly K).eval i = 0 := by
      intro i hi
      have hni : i ∉ Prod.fst '' K := (Finset.mem_filter.mp hi).2
      have hfib0 : {j : ZMod p | (i, j) ∈ K} = ∅ := by
        ext j
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro hij
        exact hni ⟨(i, j), hij, rfl⟩
      rw [eval_reducedProjPoly, verticalProjCount_def, hfib0, Set.ncard_empty, Nat.cast_zero]
    have hdeg_ge : p - (Prod.fst '' K).ncard ≤ (reducedProjPoly K).natDegree := by
      rw [← hZ_card]
      refine Polynomial.card_le_degree_of_subset_roots (p := reducedProjPoly K) ?_
      intro i hi
      rw [Finset.mem_val] at hi
      rw [Polynomial.mem_roots hr_ne, Polynomial.IsRoot]
      exact hroots i hi
    have hdeg1 : 1 ≤ (reducedProjPoly K).natDegree := by omega
    have hK_natCard : K.ncard = Nat.card (ZMod p) := by rw [hK, Nat.card_zmod]
    rw [← specialDirs_one_eq_projDirs hK_natCard]
    exact (Nat.add_le_add_right hdeg_ge 2).trans
      (kiss_somlai_lemma (by simpa [one_mul] using hK) hdeg1)

/-- **Projection-size direction bound**: if `H ⊆ ZMod p × ZMod p` is a non-collinear set of
cardinality `p`, then
`p - min (Prod.fst '' H).ncard (Prod.snd '' H).ncard + 2 ≤ (projDirs (ZMod p) H).ncard`. -/
theorem card_projDirs_ge_sub_min_proj {p : ℕ} [Fact p.Prime] {H : Set (ZMod p × ZMod p)}
    (hH : H.ncard = p) (hnc : ¬ Collinear (ZMod p) H) :
    p - min (Prod.fst '' H).ncard (Prod.snd '' H).ncard + 2 ≤ (projDirs (ZMod p) H).ncard := by
  by_cases hle : (Prod.fst '' H).ncard ≤ (Prod.snd '' H).ncard
  · rw [min_eq_left hle]
    exact card_projDirs_ge_sub_fst_proj hH hnc
  · rw [min_eq_right (le_of_not_ge hle)]
    let K : Set (ZMod p × ZMod p) := swapCoordAffineEquiv (ZMod p) '' H
    have hK_card : K.ncard = p := by
      dsimp only [K]
      rw [Set.ncard_image_of_injective _ (swapCoordAffineEquiv (ZMod p)).injective, hH]
    have hK_nc : ¬ Collinear (ZMod p) K := by
      intro hcol
      apply hnc
      rw [← ncard_projDirs_le_one_iff_collinear,
        ← ncard_projDirs_image_affineEquiv (swapCoordAffineEquiv (ZMod p)) H]
      exact (ncard_projDirs_le_one_iff_collinear K).mpr hcol
    have hK_fst : Prod.fst '' K = Prod.snd '' H := by
      ext y
      simp only [Set.mem_image, K]
      constructor
      · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
        rw [swapCoordAffineEquiv_apply]
        exact ⟨q, hq, rfl⟩
      · rintro ⟨q, hq, rfl⟩
        refine ⟨swapCoordAffineEquiv (ZMod p) q, ⟨q, hq, rfl⟩, ?_⟩
        rw [swapCoordAffineEquiv_apply]
    have hbound := card_projDirs_ge_sub_fst_proj hK_card hK_nc
    rw [hK_fst, ncard_projDirs_image_affineEquiv] at hbound
    exact hbound

/-- **Projection-size direction bound (named projection sizes)**: if `H ⊆ ZMod p × ZMod p` is
non-collinear of cardinality `p` with `(Prod.fst '' H).ncard = a` and
`(Prod.snd '' H).ncard = b`, then `p - min a b + 2 ≤ (projDirs (ZMod p) H).ncard`. -/
theorem card_projDirs_ge_sub_min_proj_eq {p : ℕ} [Fact p.Prime] {H : Set (ZMod p × ZMod p)}
    {a b : ℕ} (hH : H.ncard = p) (ha : (Prod.fst '' H).ncard = a)
    (hb : (Prod.snd '' H).ncard = b) (hnc : ¬ Collinear (ZMod p) H) :
    p - min a b + 2 ≤ (projDirs (ZMod p) H).ncard := by
  rw [← ha, ← hb]
  exact card_projDirs_ge_sub_min_proj hH hnc

/-- Counterexamples showing that the non-collinearity hypothesis in
`Papers.arxiv_2212_12823.card_projDirs_ge_sub_min_proj` is necessary for every prime `p`: both
the horizontal line `{(i, 0) | i : ZMod p}` (with projection sizes `p, 1`) and the diagonal
`{(i, i) | i : ZMod p}` (with projection sizes `p, p`) determine only `1 < p - min a b + 2`
direction. -/
theorem proj_dirs_min_unrepaired_counterexample {p : ℕ} [hp : Fact p.Prime] :
    ((Set.range fun i : ZMod p ↦ (i, (0 : ZMod p))).ncard = p ∧
      (Prod.fst '' Set.range fun i : ZMod p ↦ (i, (0 : ZMod p))).ncard = p ∧
      (Prod.snd '' Set.range fun i : ZMod p ↦ (i, (0 : ZMod p))).ncard = 1 ∧
      (projDirs (ZMod p) (Set.range fun i : ZMod p ↦ (i, (0 : ZMod p)))).ncard = 1 ∧
      (projDirs (ZMod p) (Set.range fun i : ZMod p ↦ (i, (0 : ZMod p)))).ncard <
        p - min (Prod.fst '' Set.range fun i : ZMod p ↦ (i, (0 : ZMod p))).ncard
          (Prod.snd '' Set.range fun i : ZMod p ↦ (i, (0 : ZMod p))).ncard + 2) ∧
    ((Set.range fun i : ZMod p ↦ (i, i)).ncard = p ∧
      (Prod.fst '' Set.range fun i : ZMod p ↦ (i, i)).ncard = p ∧
      (Prod.snd '' Set.range fun i : ZMod p ↦ (i, i)).ncard = p ∧
      (projDirs (ZMod p) (Set.range fun i : ZMod p ↦ (i, i))).ncard = 1 ∧
      (projDirs (ZMod p) (Set.range fun i : ZMod p ↦ (i, i))).ncard <
        p - min (Prod.fst '' Set.range fun i : ZMod p ↦ (i, i)).ncard
          (Prod.snd '' Set.range fun i : ZMod p ↦ (i, i)).ncard + 2) := by
  have hp2 : 2 ≤ p := hp.out.two_le
  have h1_card : (Set.range fun i : ZMod p ↦ (i, (0 : ZMod p))).ncard = p :=
    ncard_range_zmod fun _ _ h ↦ congrArg Prod.fst h
  have h1_fst : (Prod.fst '' Set.range fun i : ZMod p ↦ (i, (0 : ZMod p))).ncard = p := by
    have himg : (Prod.fst '' Set.range fun i : ZMod p ↦ (i, (0 : ZMod p))) = Set.univ := by
      ext x
      simp
    rw [himg, Set.ncard_univ, Nat.card_zmod]
  have h1_snd : (Prod.snd '' Set.range fun i : ZMod p ↦ (i, (0 : ZMod p))).ncard = 1 := by
    have himg : (Prod.snd '' Set.range fun i : ZMod p ↦ (i, (0 : ZMod p))) = {0} := by
      ext y
      simp only [Set.mem_image, Set.mem_range, Set.mem_singleton_iff]
      constructor
      · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
        rfl
      · rintro rfl
        exact ⟨(0, 0), ⟨0, rfl⟩, rfl⟩
    rw [himg, Set.ncard_singleton]
  have h1_dirs : (projDirs (ZMod p) (Set.range fun i : ZMod p ↦ (i, (0 : ZMod p)))).ncard = 1 := by
    rw [projDirs_graph_eq (fun _ : ZMod p ↦ (0 : ZMod p)), directionSet_const,
      Set.image_singleton, Set.ncard_singleton]
  have h1_lt : (projDirs (ZMod p) (Set.range fun i : ZMod p ↦ (i, (0 : ZMod p)))).ncard <
      p - min (Prod.fst '' Set.range fun i : ZMod p ↦ (i, (0 : ZMod p))).ncard
        (Prod.snd '' Set.range fun i : ZMod p ↦ (i, (0 : ZMod p))).ncard + 2 := by
    rw [h1_dirs, h1_fst, h1_snd]
    omega
  have h2_card : (Set.range fun i : ZMod p ↦ (i, i)).ncard = p :=
    ncard_range_zmod fun _ _ h ↦ congrArg Prod.fst h
  have h2_fst : (Prod.fst '' Set.range fun i : ZMod p ↦ (i, i)).ncard = p := by
    have himg : (Prod.fst '' Set.range fun i : ZMod p ↦ (i, i)) = Set.univ := by
      ext x
      simp
    rw [himg, Set.ncard_univ, Nat.card_zmod]
  have h2_snd : (Prod.snd '' Set.range fun i : ZMod p ↦ (i, i)).ncard = p := by
    have himg : (Prod.snd '' Set.range fun i : ZMod p ↦ (i, i)) = Set.univ := by
      ext y
      simp
    rw [himg, Set.ncard_univ, Nat.card_zmod]
  have h2_dirs : (projDirs (ZMod p) (Set.range fun i : ZMod p ↦ (i, i))).ncard = 1 := by
    have hgraph : (Set.range fun i : ZMod p ↦ (i, i)) =
        Set.range fun i : ZMod p ↦ (i, (1 : ZMod p) * i + 0) := by
      ext q
      simp
    rw [hgraph, projDirs_graph_eq (fun i : ZMod p ↦ (1 : ZMod p) * i + 0),
      directionSet_affine_linear (1 : ZMod p) 0, Set.image_singleton, Set.ncard_singleton]
  have h2_lt : (projDirs (ZMod p) (Set.range fun i : ZMod p ↦ (i, i))).ncard <
      p - min (Prod.fst '' Set.range fun i : ZMod p ↦ (i, i)).ncard
        (Prod.snd '' Set.range fun i : ZMod p ↦ (i, i)).ncard + 2 := by
    rw [h2_dirs, h2_fst, h2_snd]
    omega
  exact ⟨⟨h1_card, h1_fst, h1_snd, h1_dirs, h1_lt⟩, ⟨h2_card, h2_fst, h2_snd, h2_dirs, h2_lt⟩⟩

/-- Negation of the un-repaired literal statement of Theorem 2.3 (the Section 2 projection-size
bound): without non-collinearity of `H`, the lower bound fails. -/
theorem not_proj_dirs_min_unrepaired :
    ¬ ∀ (p : ℕ) [Fact p.Prime] (H : Set (ZMod p × ZMod p)),
      H.ncard = p →
      p - min (Prod.fst '' H).ncard (Prod.snd '' H).ncard + 2 ≤
        (projDirs (ZMod p) H).ncard := by
  intro h
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  obtain ⟨⟨hcard, _, _, _, hlt⟩, _⟩ := proj_dirs_min_unrepaired_counterexample (p := 2)
  have hle := h 2 (Set.range fun i : ZMod 2 ↦ (i, (0 : ZMod 2))) hcard
  omega

end ProjBound

section Witnesses

/-- Local primality witness `Nat.Prime 5` for concrete `ZMod 5` witnesses in this section. -/
@[local instance] private lemma fact_prime_five_proj : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Positive non-degenerate witness on `ZMod 5` for
`Papers.arxiv_2212_12823.card_projDirs_ge_sub_min_proj`: the parabola
`H = {(x, x ^ 2) | x : ZMod 5}` is non-collinear of cardinality `5`, has projection sizes `5` and
`3`, determines `5` directions, and satisfies `5 - min 5 3 + 2 ≤ 5`. -/
theorem witness_card_projDirs_ge_sub_min_proj_five :
    (Set.range fun x : ZMod 5 ↦ (x, x ^ 2)).ncard = 5 ∧
      ¬ @Collinear (ZMod 5) _ _ (@ZMod.instField 5 ⟨Nat.prime_five⟩).toDivisionRing _ _ _
          (Set.range fun x : ZMod 5 ↦ (x, x ^ 2)) ∧
      (Prod.fst '' Set.range fun x : ZMod 5 ↦ (x, x ^ 2)).ncard = 5 ∧
      (Prod.snd '' Set.range fun x : ZMod 5 ↦ (x, x ^ 2)).ncard = 3 ∧
      (@projDirs (ZMod 5) (@ZMod.instField 5 ⟨Nat.prime_five⟩)
        (Set.range fun x : ZMod 5 ↦ (x, x ^ 2))).ncard = 5 ∧
      5 - min 5 3 + 2 ≤ 5 := by
  have hH_card : (Set.range fun x : ZMod 5 ↦ (x, x ^ 2)).ncard = 5 :=
    ncard_range_zmod fun _ _ h ↦ congrArg Prod.fst h
  have hfst : (Prod.fst '' Set.range fun x : ZMod 5 ↦ (x, x ^ 2)).ncard = 5 := by
    have himg : (Prod.fst '' Set.range fun x : ZMod 5 ↦ (x, x ^ 2)) = Set.univ := by
      ext x
      simp
    rw [himg, Set.ncard_univ, Nat.card_zmod]
  have hsnd : (Prod.snd '' Set.range fun x : ZMod 5 ↦ (x, x ^ 2)).ncard = 3 := by
    have hmem : ∀ y : ZMod 5,
        y ∈ (Prod.snd '' Set.range fun x : ZMod 5 ↦ (x, x ^ 2)) ↔
          y ∈ ({0, 1, 4} : Finset (ZMod 5)) := by
      intro y
      simp only [Set.mem_image, Set.mem_range, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
        fin_cases x <;> decide
      · rintro (rfl | rfl | rfl)
        · exact ⟨(0, 0), ⟨0, rfl⟩, rfl⟩
        · exact ⟨(1, 1), ⟨1, rfl⟩, rfl⟩
        · exact ⟨(2, 4), ⟨2, by decide⟩, rfl⟩
    rw [ncard_eq_finset_card hmem]
    decide
  obtain ⟨hnc, hdirs, _⟩ := witness_parabola_zmod_five
  have hbound := card_projDirs_ge_sub_min_proj hH_card hnc
  rw [hfst, hsnd, hdirs] at hbound
  exact ⟨hH_card, hnc, hfst, hsnd, hdirs, hbound⟩

end Witnesses

end Papers.arxiv_2212_12823
