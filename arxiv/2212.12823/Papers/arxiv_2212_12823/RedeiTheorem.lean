module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabor Somlai, "A new proof of R\'edei's
   theorem on the number of directions", arXiv:2212.12823v1, https://arxiv.org/abs/2212.12823.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_12823.KissSomlai
public import Papers.arxiv_2212_12823.PolyValueSumMain

import PaperLib.FieldTheory.FiniteDirection.Defs

/-!
# The Rédei–Megyesi Theorem on Directions over Prime Fields

This module formalizes the Rédei–Megyesi theorem on the number of projective directions
determined by a `p`-element subset of `ZMod p × ZMod p`, following Section 3 of Gábor Somlai,
*A new proof of Rédei's theorem on the number of directions*
(`main.tex`, `arXiv:2212.12823v1`).

## Main declarations

* `Papers.arxiv_2212_12823.redei_megyesi_two_mul_ncard_ge`: if `H ⊆ ZMod p × ZMod p` is a
  non-collinear set of cardinality `p`, then `p + 3 ≤ 2 * (projDirs (ZMod p) H).ncard`.
* `Papers.arxiv_2212_12823.redei_megyesi_theorem`: division form
  `(p + 3) / 2 ≤ (projDirs (ZMod p) H).ncard`.
* `Papers.arxiv_2212_12823.redei_megyesi_of_not_affineLine`: affine-line formulation assuming `H`
  does not equal any 1-dimensional affine subspace of `ZMod p × ZMod p`.
* `Papers.arxiv_2212_12823.redei_megyesi_dichotomy`: for every `p`-element subset
  `H ⊆ ZMod p × ZMod p`, either `(projDirs (ZMod p) H).ncard = 1` or
  `(p + 3) / 2 ≤ (projDirs (ZMod p) H).ncard`.
* `Papers.arxiv_2212_12823.exists_noncollinear_card_eq_prime`: general odd-prime non-vacuity
  witness constructing a non-collinear `p`-element subset of `ZMod p × ZMod p` for every `p > 2`.
* `Papers.arxiv_2212_12823.witness_redei_cubic_five`,
  `Papers.arxiv_2212_12823.witness_redei_parabola_five`,
  `Papers.arxiv_2212_12823.witness_redei_line_five`,
  `Papers.arxiv_2212_12823.witness_redei_line_two`: concrete witnesses over `ZMod 5` and
  `ZMod 2`, including the sharp Lovász–Schrijver cubic graph `y = x ^ 3` over `ZMod 5` attaining
  `(5 + 3) / 2 = 4` directions.

## Source correspondence

* `main.tex` (`arXiv:2212.12823v1`):
  * Abstract (line 242): `Papers.arxiv_2212_12823.redei_megyesi_dichotomy`.
  * Section 1 (`\label{thm:redei}`, lines 250–253):
    `Papers.arxiv_2212_12823.redei_megyesi_of_not_affineLine`,
    `Papers.arxiv_2212_12823.redei_megyesi_theorem`.
  * Section 3 (lines 353–355): `Papers.arxiv_2212_12823.redei_megyesi_two_mul_ncard_ge`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2212_12823

open FiniteField

section MainTheorem

/-- **Rédei–Megyesi theorem (two-times inequality)**: if `H ⊆ ZMod p × ZMod p` is a non-collinear
subset of cardinality `p` for a prime `p`, then `p + 3 ≤ 2 * (projDirs (ZMod p) H).ncard`. -/
theorem redei_megyesi_two_mul_ncard_ge {p : ℕ} [hp : Fact p.Prime] {H : Set (ZMod p × ZMod p)}
    (hH : H.ncard = p) (hnc : ¬ Collinear (ZMod p) H) :
    p + 3 ≤ 2 * (projDirs (ZMod p) H).ncard := by
  have hp2 : 2 < p := by
    by_contra hle
    have h2le : 2 ≤ p := hp.out.two_le
    have hp_eq : p = 2 := by omega
    exact hnc (collinear_of_ncard_eq_two (hH.trans hp_eq))
  have hdirs_ge2 : 2 ≤ (projDirs (ZMod p) H).ncard :=
    two_le_ncard_projDirs_of_not_collinear hnc
  have hdirs_ne0 : (projDirs (ZMod p) H).ncard ≠ 0 := by omega
  obtain ⟨d₀, hd₀⟩ := Set.nonempty_of_ncard_ne_zero hdirs_ne0
  obtain ⟨e, he⟩ := exists_affineEquiv_map_eq_verticalDir d₀
  let A : Set (ZMod p × ZMod p) := e '' H
  have hA_card : A.ncard = p := by
    rw [Set.ncard_image_of_injective _ e.injective, hH]
  have hA_dirs : (projDirs (ZMod p) A).ncard = (projDirs (ZMod p) H).ncard :=
    ncard_projDirs_image_affineEquiv e H
  have hA_nc : ¬ Collinear (ZMod p) A := by
    intro hcol
    have hle := (ncard_projDirs_le_one_iff_collinear A).mpr hcol
    omega
  have hv_mem : verticalDir (ZMod p) ∈ projDirs (ZMod p) A := by
    rw [← he, projDirs_image_affineEquiv]
    exact Set.mem_image_of_mem _ hd₀
  obtain ⟨u, hu, v, hv, huv1, huv2⟩ := verticalDir_mem_projDirs_iff.mp hv_mem
  have hv_ge2 : 2 ≤ verticalProjCount A u.1 := by
    rw [verticalProjCount_def, ← Set.ncard_pair huv2]
    refine Set.ncard_le_ncard (fun j hj ↦ ?_) (Set.toFinite _)
    rcases hj with rfl | rfl
    · exact hu
    · change (u.1, v.2) ∈ A
      rwa [huv1]
  have hv_lt : ∀ i : ZMod p, verticalProjCount A i < p := by
    intro i
    by_contra! hge
    have hveq : verticalProjCount A i = p :=
      le_antisymm (by simpa [Nat.card_zmod] using verticalProjCount_le_card A i) hge
    let L : AffineSubspace (ZMod p) (ZMod p × ZMod p) :=
      AffineSubspace.mk' (i, (0 : ZMod p)) (verticalDir (ZMod p)).submodule
    have hL_card : (A ∩ (L : Set (ZMod p × ZMod p))).ncard = A.ncard := by
      rw [← verticalProjCount_eq_line_ncard, hveq, hA_card]
    have hAL : A ∩ (L : Set (ZMod p × ZMod p)) = A :=
      Set.eq_of_subset_of_ncard_le Set.inter_subset_left hL_card.ge (Set.toFinite A)
    have hsub : A ⊆ (L : Set (ZMod p × ZMod p)) := by
      rw [← hAL]
      exact Set.inter_subset_right
    apply hA_nc
    rw [collinear_iff_exists_affineSubspace_finrank_eq_one]
    refine ⟨L, ?_, hsub⟩
    rw [AffineSubspace.direction_mk', Projectivization.finrank_submodule]
  have hsum : polyValueSum p (reducedProjPoly A) = p := by
    rw [polyValueSum_reducedProjPoly hv_lt, hA_card]
  have hnc_poly : ¬ IsConstPolyFun (reducedProjPoly A) := by
    rintro ⟨c, hc⟩
    have hconst_cnt : ∀ i : ZMod p, verticalProjCount A i = verticalProjCount A u.1 := by
      intro i
      have hcast : (verticalProjCount A i : ZMod p) = (verticalProjCount A u.1 : ZMod p) := by
        rw [← eval_reducedProjPoly A i, ← eval_reducedProjPoly A u.1, hc i, hc u.1]
      have hval := congrArg ZMod.val hcast
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (hv_lt i),
        Nat.mod_eq_of_lt (hv_lt u.1)] at hval
      exact hval
    have hsum_ge : 2 * p ≤ A.ncard := by
      calc 2 * p = ∑ _i : ZMod p, 2 := by
            rw [Finset.sum_const, Finset.card_univ, ZMod.card p, smul_eq_mul, mul_comm]
        _ ≤ ∑ i : ZMod p, verticalProjCount A i := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [hconst_cnt i]
            exact hv_ge2
        _ = A.ncard := sum_verticalProjCount A
    omega
  have hdeg_bound : p - 1 ≤ 2 * (reducedProjPoly A).natDegree := by
    rcases main_polyValueSum_two_mul_natDegree_ge hp2 hsum with hdeg | hconst
    · exact hdeg
    · exact absurd hconst hnc_poly
  have hdeg1 : 1 ≤ (reducedProjPoly A).natDegree :=
    one_le_natDegree_reducedProjPoly_iff.mpr hnc_poly
  have hks := kiss_somlai_lemma (k := 1) (by simpa [one_mul] using hA_card) hdeg1
  have hA_natCard : A.ncard = Nat.card (ZMod p) := by rw [hA_card, Nat.card_zmod]
  rw [specialDirs_one_eq_projDirs hA_natCard, hA_dirs] at hks
  omega

/-- **Rédei–Megyesi theorem**: any non-collinear `p`-element subset `H ⊆ ZMod p × ZMod p` for a
prime `p` determines at least `(p + 3) / 2` projective directions. -/
theorem redei_megyesi_theorem {p : ℕ} [Fact p.Prime] {H : Set (ZMod p × ZMod p)}
    (hH : H.ncard = p) (hnc : ¬ Collinear (ZMod p) H) :
    (p + 3) / 2 ≤ (projDirs (ZMod p) H).ncard :=
  Nat.div_le_of_le_mul (redei_megyesi_two_mul_ncard_ge hH hnc)

/-- **Rédei–Megyesi theorem (affine-line form)**: if a `p`-element subset `H ⊆ ZMod p × ZMod p`
for a prime `p` is not an affine line, then it determines at least `(p + 3) / 2` projective
directions. -/
theorem redei_megyesi_of_not_affineLine {p : ℕ} [Fact p.Prime] {H : Set (ZMod p × ZMod p)}
    (hH : H.ncard = p)
    (hnot : ¬ ∃ L : AffineSubspace (ZMod p) (ZMod p × ZMod p),
        Module.finrank (ZMod p) L.direction = 1 ∧ H = (L : Set (ZMod p × ZMod p))) :
    (p + 3) / 2 ≤ (projDirs (ZMod p) H).ncard := by
  have hH_nat : H.ncard = Nat.card (ZMod p) := by rw [hH, Nat.card_zmod]
  have hnc : ¬ Collinear (ZMod p) H := by
    rw [← eq_affineLine_iff_collinear hH_nat]
    exact hnot
  exact redei_megyesi_theorem hH hnc

/-- **Rédei–Megyesi dichotomy**: every `p`-element subset `H ⊆ ZMod p × ZMod p` for a prime `p`
determines either `1` projective direction or at least `(p + 3) / 2` projective directions. -/
theorem redei_megyesi_dichotomy {p : ℕ} [hp : Fact p.Prime] {H : Set (ZMod p × ZMod p)}
    (hH : H.ncard = p) :
    (projDirs (ZMod p) H).ncard = 1 ∨ (p + 3) / 2 ≤ (projDirs (ZMod p) H).ncard := by
  by_cases hcol : Collinear (ZMod p) H
  · left
    have hle1 : (projDirs (ZMod p) H).ncard ≤ 1 :=
      (ncard_projDirs_le_one_iff_collinear H).mpr hcol
    have h2le : 2 ≤ p := hp.out.two_le
    have h1lt : 1 < H.ncard := by omega
    obtain ⟨u, hu, v, hv, huv⟩ := (Set.one_lt_ncard (Set.toFinite H)).mp h1lt
    have hd_mem : Projectivization.mk (ZMod p) (u - v) (sub_ne_zero.mpr huv) ∈
        projDirs (ZMod p) H := by
      rw [mem_projDirs_iff]
      exact ⟨u, hu, v, hv, huv, rfl⟩
    have hfin : (projDirs (ZMod p) H).Finite := by
      refine ((Set.finite_range (slopeDir (ZMod p))).insert (verticalDir (ZMod p))).subset ?_
      intro d _
      rcases eq_verticalDir_or_exists_slopeDir d with rfl | ⟨m, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨m, rfl⟩
    have hpos : 0 < (projDirs (ZMod p) H).ncard := (Set.ncard_pos hfin).mpr ⟨_, hd_mem⟩
    omega
  · exact Or.inr (redei_megyesi_theorem hH hcol)

end MainTheorem

section Witnesses

/-- Local primality fact `Nat.Prime 5` for the concrete `ZMod 5` witnesses in this section. -/
@[local instance]
private lemma fact_prime_five_redei : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Local primality fact `Nat.Prime 2` for the concrete `ZMod 2` witness in this section. -/
@[local instance]
private lemma fact_prime_two_redei : Fact (Nat.Prime 2) := ⟨by decide⟩

private lemma ncard_range_fst_zmod {p : ℕ} (f : ZMod p → ZMod p) :
    (Set.range fun x : ZMod p ↦ (x, f x)).ncard = p := by
  have hinj : Function.Injective (fun x : ZMod p ↦ (x, f x)) :=
    fun _ _ h ↦ congrArg Prod.fst h
  rw [← Set.image_univ, Set.ncard_image_of_injective _ hinj, Set.ncard_univ, Nat.card_zmod]

private lemma directionSet_cubic_five :
    directionSet (fun x : ZMod 5 ↦ x ^ 3) =
      (({1, 2, 3, 4} : Finset (ZMod 5)) : Set (ZMod 5)) := by
  ext d
  simp only [mem_directionSet_iff_exists_eq, Finset.mem_coe, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro ⟨x, y, hxy, heq⟩
    fin_cases d
    · exfalso
      fin_cases x <;> fin_cases y <;>
        first | exact absurd rfl hxy | exact absurd heq (by decide)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨1, 0, by decide, by decide⟩
    · exact ⟨2, 1, by decide, by decide⟩
    · exact ⟨3, 1, by decide, by decide⟩
    · exact ⟨3, 2, by decide, by decide⟩

/-- Sharp Lovász–Schrijver extremal witness on `ZMod 5`: the cubic graph `{(x, x ^ 3) | x : ZMod 5}`
has cardinality `5`, is non-collinear, determines `{slopeDir (ZMod 5) m | m ∈ {1, 2, 3, 4}}`, and
attains exact equality `(5 + 3) / 2 = 4`. -/
theorem witness_redei_cubic_five :
    (Set.range fun x : ZMod 5 ↦ (x, x ^ 3)).ncard = 5 ∧
      ¬ @Collinear (ZMod 5) _ _ (@ZMod.instField 5 ⟨Nat.prime_five⟩).toDivisionRing _ _ _
          (Set.range fun x : ZMod 5 ↦ (x, x ^ 3)) ∧
      @projDirs (ZMod 5) (@ZMod.instField 5 ⟨Nat.prime_five⟩)
          (Set.range fun x : ZMod 5 ↦ (x, x ^ 3)) =
        {@slopeDir (ZMod 5) (@ZMod.instField 5 ⟨Nat.prime_five⟩) 1,
          @slopeDir (ZMod 5) (@ZMod.instField 5 ⟨Nat.prime_five⟩) 2,
          @slopeDir (ZMod 5) (@ZMod.instField 5 ⟨Nat.prime_five⟩) 3,
          @slopeDir (ZMod 5) (@ZMod.instField 5 ⟨Nat.prime_five⟩) 4} ∧
      (@projDirs (ZMod 5) (@ZMod.instField 5 ⟨Nat.prime_five⟩)
        (Set.range fun x : ZMod 5 ↦ (x, x ^ 3))).ncard = (5 + 3) / 2 := by
  let H : Set (ZMod 5 × ZMod 5) := Set.range fun x : ZMod 5 ↦ (x, x ^ 3)
  have hH : H.ncard = 5 := ncard_range_fst_zmod (fun x : ZMod 5 ↦ x ^ 3)
  have hproj : projDirs (ZMod 5) H =
      {slopeDir (ZMod 5) 1, slopeDir (ZMod 5) 2, slopeDir (ZMod 5) 3, slopeDir (ZMod 5) 4} := by
    rw [projDirs_graph_eq (fun x : ZMod 5 ↦ x ^ 3), directionSet_cubic_five]
    ext d
    simp
  have hcard_dirs : (projDirs (ZMod 5) H).ncard = (5 + 3) / 2 := by
    rw [projDirs_graph_eq (fun x : ZMod 5 ↦ x ^ 3), directionSet_cubic_five,
      Set.ncard_image_of_injective _ (slopeDir_injective (ZMod 5)), Set.ncard_coe_finset]
    decide
  have hnc : ¬ Collinear (ZMod 5) H := by
    intro hcol
    have hle := (ncard_projDirs_le_one_iff_collinear H).mpr hcol
    omega
  exact ⟨hH, hnc, hproj, hcard_dirs⟩

/-- Non-degenerate witness on `ZMod 5`: the parabola `{(x, x ^ 2) | x : ZMod 5}` has
cardinality `5`, is non-collinear, and determines all `5` non-vertical directions, strictly
exceeding `(5 + 3) / 2 = 4`. -/
theorem witness_redei_parabola_five :
    (Set.range fun x : ZMod 5 ↦ (x, x ^ 2)).ncard = 5 ∧
      ¬ @Collinear (ZMod 5) _ _ (@ZMod.instField 5 ⟨Nat.prime_five⟩).toDivisionRing _ _ _
          (Set.range fun x : ZMod 5 ↦ (x, x ^ 2)) ∧
      (@projDirs (ZMod 5) (@ZMod.instField 5 ⟨Nat.prime_five⟩)
        (Set.range fun x : ZMod 5 ↦ (x, x ^ 2))).ncard = 5 ∧
      (5 + 3) / 2 ≤ (@projDirs (ZMod 5) (@ZMod.instField 5 ⟨Nat.prime_five⟩)
        (Set.range fun x : ZMod 5 ↦ (x, x ^ 2))).ncard := by
  have hcard : (Set.range fun x : ZMod 5 ↦ (x, x ^ 2)).ncard = 5 :=
    ncard_range_fst_zmod (fun x : ZMod 5 ↦ x ^ 2)
  obtain ⟨hnc, hdirs, _⟩ := witness_parabola_zmod_five
  have hbound : (5 + 3) / 2 ≤
      (projDirs (ZMod 5) (Set.range fun x : ZMod 5 ↦ (x, x ^ 2))).ncard :=
    redei_megyesi_theorem hcard hnc
  exact ⟨hcard, hnc, hdirs, hbound⟩

/-- Collinear witness on `ZMod 5`: the horizontal line `{(x, 0) | x : ZMod 5}` has cardinality
`5`, is collinear, and determines `1` projective direction. -/
theorem witness_redei_line_five :
    (Set.range fun x : ZMod 5 ↦ (x, (0 : ZMod 5))).ncard = 5 ∧
      @Collinear (ZMod 5) _ _ (@ZMod.instField 5 ⟨Nat.prime_five⟩).toDivisionRing _ _ _
          (Set.range fun x : ZMod 5 ↦ (x, (0 : ZMod 5))) ∧
      (@projDirs (ZMod 5) (@ZMod.instField 5 ⟨Nat.prime_five⟩)
        (Set.range fun x : ZMod 5 ↦ (x, (0 : ZMod 5)))).ncard = 1 := by
  have hcard : (Set.range fun x : ZMod 5 ↦ (x, (0 : ZMod 5))).ncard = 5 :=
    ncard_range_fst_zmod (fun _ : ZMod 5 ↦ (0 : ZMod 5))
  obtain ⟨hdirs, hcol, _⟩ := witness_line_zmod_five
  exact ⟨hcard, hcol, hdirs⟩

/-- Base-prime witness on `ZMod 2`: the horizontal line `{(x, 0) | x : ZMod 2}` has cardinality
`2`, is collinear, and determines `1` projective direction. -/
theorem witness_redei_line_two :
    (Set.range fun x : ZMod 2 ↦ (x, (0 : ZMod 2))).ncard = 2 ∧
      @Collinear (ZMod 2) _ _ (@ZMod.instField 2 ⟨Nat.prime_two⟩).toDivisionRing _ _ _
          (Set.range fun x : ZMod 2 ↦ (x, (0 : ZMod 2))) ∧
      (@projDirs (ZMod 2) (@ZMod.instField 2 ⟨Nat.prime_two⟩)
        (Set.range fun x : ZMod 2 ↦ (x, (0 : ZMod 2)))).ncard = 1 := by
  have hcard : (Set.range fun x : ZMod 2 ↦ (x, (0 : ZMod 2))).ncard = 2 :=
    ncard_range_fst_zmod (fun _ : ZMod 2 ↦ (0 : ZMod 2))
  have hcol : Collinear (ZMod 2) (Set.range fun x : ZMod 2 ↦ (x, (0 : ZMod 2))) :=
    collinear_of_ncard_eq_two hcard
  have hdirs : (projDirs (ZMod 2) (Set.range fun x : ZMod 2 ↦ (x, (0 : ZMod 2)))).ncard = 1 := by
    rw [projDirs_graph_eq (fun _ : ZMod 2 ↦ (0 : ZMod 2)), directionSet_const,
      Set.image_singleton, Set.ncard_singleton]
  exact ⟨hcard, hcol, hdirs⟩

/-- For every odd prime `p`, there exists a non-collinear subset `H ⊆ ZMod p × ZMod p` of
cardinality `p`, witnessing non-vacuity of `redei_megyesi_theorem`. -/
theorem exists_noncollinear_card_eq_prime {p : ℕ} [Fact p.Prime] (hp2 : 2 < p) :
    ∃ H : Set (ZMod p × ZMod p), H.ncard = p ∧ ¬ Collinear (ZMod p) H := by
  let f : ZMod p → ZMod p × ZMod p := fun i ↦ (i, (0 : ZMod p))
  let S : Set (ZMod p) := {i : ZMod p | i ≠ 0}
  let H : Set (ZMod p × ZMod p) := insert ((0 : ZMod p), (1 : ZMod p)) (f '' S)
  refine ⟨H, ?_, ?_⟩
  · have hnot_mem : ((0 : ZMod p), (1 : ZMod p)) ∉ f '' S := by
      rintro ⟨i, _, hi⟩
      have h01 : (0 : ZMod p) = 1 := congrArg Prod.snd hi
      exact zero_ne_one h01
    have h0S : (0 : ZMod p) ∉ S := fun h ↦ h rfl
    have huniv : insert (0 : ZMod p) S = Set.univ := by
      ext i
      by_cases hi : i = 0 <;> simp [S, hi]
    have hS_card : S.ncard = p - 1 := by
      have hins : (insert (0 : ZMod p) S).ncard = S.ncard + 1 :=
        Set.ncard_insert_of_notMem h0S (Set.toFinite S)
      rw [huniv, Set.ncard_univ, Nat.card_zmod] at hins
      omega
    have hf_inj : Function.Injective f := fun _ _ h ↦ congrArg Prod.fst h
    rw [Set.ncard_insert_of_notMem hnot_mem (Set.toFinite _),
      Set.ncard_image_of_injective S hf_inj, hS_card]
    omega
  · have h01_mem : ((0 : ZMod p), (1 : ZMod p)) ∈ H := Set.mem_insert _ _
    have h1_ne0 : (1 : ZMod p) ≠ 0 := one_ne_zero
    have h10_mem : ((1 : ZMod p), (0 : ZMod p)) ∈ H :=
      Set.mem_insert_of_mem _ ⟨1, h1_ne0, rfl⟩
    have h2_ne0 : (2 : ZMod p) ≠ 0 := by
      intro h0
      have hv := congrArg ZMod.val h0
      rw [ZMod.val_ofNat_of_lt hp2, ZMod.val_zero] at hv
      exact absurd hv (by decide)
    have h20_mem : ((2 : ZMod p), (0 : ZMod p)) ∈ H :=
      Set.mem_insert_of_mem _ ⟨2, h2_ne0, rfl⟩
    have hd0 : slopeDir (ZMod p) 0 ∈ projDirs (ZMod p) H := by
      rw [slopeDir_mem_projDirs_iff_exists_eq]
      refine ⟨(2, 0), h20_mem, (1, 0), h10_mem, ?_, ?_⟩
      · intro h
        have h21 : (2 : ZMod p) = 1 := congrArg Prod.fst h
        have h10 : (1 : ZMod p) = 0 := by linear_combination h21
        exact h1_ne0 h10
      · simp
    have hd1 : slopeDir (ZMod p) (-1) ∈ projDirs (ZMod p) H := by
      rw [slopeDir_mem_projDirs_iff_exists_eq]
      refine ⟨(1, 0), h10_mem, (0, 1), h01_mem, ?_, ?_⟩
      · intro h
        exact h1_ne0 (congrArg Prod.fst h)
      · ring
    have hd_ne : slopeDir (ZMod p) 0 ≠ slopeDir (ZMod p) (-1) := by
      intro h
      rw [slopeDir_inj] at h
      exact h1_ne0 (neg_eq_zero.mp h.symm)
    have hsub : ({slopeDir (ZMod p) 0, slopeDir (ZMod p) (-1)} : Set _) ⊆
        projDirs (ZMod p) H := by
      intro d hd
      rcases hd with rfl | rfl
      · exact hd0
      · exact hd1
    have hge2 : 2 ≤ (projDirs (ZMod p) H).ncard := by
      rw [← Set.ncard_pair hd_ne]
      exact Set.ncard_le_ncard hsub (Set.toFinite _)
    intro hcol
    have hle1 := (ncard_projDirs_le_one_iff_collinear H).mpr hcol
    omega

end Witnesses

end Papers.arxiv_2212_12823
