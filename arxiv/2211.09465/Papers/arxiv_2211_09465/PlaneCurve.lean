module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Audie Warren, "Incidences of Cubic Curves
   in Finite Fields", arXiv:2211.09465, https://arxiv.org/abs/2211.09465. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_09465.Defs

import PaperLib.AlgebraicGeometry.LangWeilHypersurface.PlaneIntersection
import PaperLib.Combinatorics.ExtremalGraphTheory.ZarankiewiczBound
import PaperLib.Combinatorics.PlanarIncidence.SzemerediTrotter
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import TauCeti.Algebra.MvPolynomial.Units

/-!
# Affine Bézout Bounds, Kővári–Sós–Turán Incidence Bounds, and Rich-Curve Counting

This module establishes the geometric intersection bounds and combinatorial incidence reductions on
`AffinePlaneCurve F` (`Defs.lean`) for Audie Warren's *Incidences of Cubic Curves in Finite Fields*
(`arxiv-2211.09465`):

1. **Affine Bézout intersection bounds**: bivariate Bézout bounds on finite point sets, specialized
   to at most `9` common points for an irreducible cubic and any distinct curve of degree `≤ 3`.
2. **Point–curve incidences, Szemerédi–Trotter, Kővári–Sós–Turán bounds, and reducible sharpness**:
   `curveIncidences`, the real point–line Szemerédi–Trotter bound, Kővári–Sós–Turán bounds for lines
   and irreducible cubics over arbitrary fields, and the prime-field reducible cubic construction
   achieving full incidence `|P| |C|`.
3. **Rich-curve decomposition and local `7`-tuple counting**: `richCurves`, `preciseRichCurves`,
   `richCurvesThrough`, the fiber decomposition of `curveIncidences`, and the `7`-element subset
   double-counting inequality bounding `#(richCurves P C k)`.

## Main declarations

- `AffinePlaneCurve.card_commonZeros_le_mul_totalDegree`,
  `AffinePlaneCurve.card_inter_le_mul_degree_of_not_dvd`,
  `AffinePlaneCurve.card_inter_le_mul_degree_of_degree_lt`,
  `AffinePlaneCurve.card_inter_le_nine_of_isCubic`.
- `AffinePlaneCurve.curveIncidences`,
  `AffinePlaneCurve.exists_const_curveIncidences_real_lines_le_szemerediTrotter`,
  `AffinePlaneCurve.curveIncidences_lines_le_kst`,
  `AffinePlaneCurve.curveIncidences_cubics_le_kst_nine_tenths`,
  `AffinePlaneCurve.curveIncidences_cubics_le_kst_half`,
  `AffinePlaneCurve.exists_const_curveIncidences_cubics_le_kst`,
  `AffinePlaneCurve.exists_reducible_cubics_full_incidences`.
- `AffinePlaneCurve.richCurves`, `AffinePlaneCurve.preciseRichCurves`,
  `AffinePlaneCurve.richCurvesThrough`, `AffinePlaneCurve.curveIncidences_eq_sum_preciseRichCurves`,
  `AffinePlaneCurve.preciseRichCurves_subset_richCurves`,
  `AffinePlaneCurve.card_richCurves_le_sum_powersetCard_seven`,
  `AffinePlaneCurve.exists_const_card_richCurves_le_sum_powersetCard_seven`.

## Source correspondence

All references below correspond to `cubicpaper.tex`:
- Section 1, line 47 (`I(P, C)`): `AffinePlaneCurve.curveIncidences`.
-  (line 49):
  `AffinePlaneCurve.exists_const_curveIncidences_real_lines_le_szemerediTrotter`.
- Section 1, line 60 (KST bound for lines): `AffinePlaneCurve.curveIncidences_lines_le_kst`.
- Section 1, line 79 (KST bounds for irreducible cubics via Bézout's `≤ 9` bound):
  `AffinePlaneCurve.card_inter_le_nine_of_isCubic`,
  `AffinePlaneCurve.curveIncidences_cubics_le_kst_nine_tenths`,
  `AffinePlaneCurve.curveIncidences_cubics_le_kst_half`,
  `AffinePlaneCurve.exists_const_curveIncidences_cubics_le_kst`.
- Section 1, line 84 (reducible cubic sharpness):
  `AffinePlaneCurve.exists_reducible_cubics_full_incidences`.
- Section 2.1, lines 89–96 and  (line 95): `AffinePlaneCurve.richCurves`,
  `AffinePlaneCurve.preciseRichCurves`, `AffinePlaneCurve.richCurvesThrough`,
  `AffinePlaneCurve.curveIncidences_eq_sum_preciseRichCurves`,
  `AffinePlaneCurve.card_richCurves_le_sum_powersetCard_seven`,
  `AffinePlaneCurve.exists_const_card_richCurves_le_sum_powersetCard_seven`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2211_09465

namespace AffinePlaneCurve

/-! ### 1. Affine Bézout Intersection Bounds -/

section Bezout

variable {F : Type*} [Field F]

/-- **Affine Bézout bound on finite point sets.** For relatively prime bivariate polynomials
`f, g ∈ F[X_0, X_1]`, any finite subset `P ⊆ F × F` contains at most
`f.totalDegree * g.totalDegree` common zeros of `f` and `g`. -/
theorem card_commonZeros_le_mul_totalDegree {f g : MvPolynomial (Fin 2) F}
    (hfg : IsRelPrime f g) (P : Finset (F × F))
    [DecidablePred fun p : F × F ↦
      MvPolynomial.eval ![p.1, p.2] f = 0 ∧ MvPolynomial.eval ![p.1, p.2] g = 0] :
    (P.filter fun p ↦
      MvPolynomial.eval ![p.1, p.2] f = 0 ∧ MvPolynomial.eval ![p.1, p.2] g = 0).card ≤
      f.totalDegree * g.totalDegree := by
  let Z := {x : Fin 2 → F | MvPolynomial.aeval x f = 0 ∧ MvPolynomial.aeval x g = 0}
  have _ : Finite ↥Z := (MvPolynomial.IsRelPrime.finite_commonAffineZeros F hfg).to_subtype
  let ι : ↥(P.filter fun p ↦
      MvPolynomial.eval ![p.1, p.2] f = 0 ∧ MvPolynomial.eval ![p.1, p.2] g = 0) → ↥Z :=
    fun p ↦ ⟨![p.1.1, p.1.2], by simpa [Z, MvPolynomial.aeval_eq_eval] using
      (Finset.mem_filter.mp p.2).2⟩
  have hι : Function.Injective ι := fun _ _ h ↦ Subtype.ext <| Prod.ext
    (congrFun (congrArg Subtype.val h) 0) (congrFun (congrArg Subtype.val h) 1)
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  exact (Nat.card_le_card_of_injective ι hι).trans
    (MvPolynomial.IsRelPrime.natCard_commonAffineZeros_le F hfg)

/-- If `γ₁` is irreducible and its defining polynomial does not divide that of `γ₂`, then `γ₁` and
`γ₂` share at most `γ₁.degree * γ₂.degree` points in any finite set `P ⊆ F × F`. -/
theorem card_inter_le_mul_degree_of_not_dvd {γ₁ γ₂ : AffinePlaneCurve F}
    (hirr : γ₁.IsIrreducible) (hndvd : ¬ (γ₁.projPoly.rep ∣ γ₂.projPoly.rep))
    (P : Finset (F × F)) [DecidablePred fun p : F × F ↦ p ∈ γ₁ ∧ p ∈ γ₂] :
    (P.filter fun p ↦ p ∈ γ₁ ∧ p ∈ γ₂).card ≤ γ₁.degree * γ₂.degree := by
  classical
  have hrel : IsRelPrime γ₁.projPoly.rep γ₂.projPoly.rep := fun d hd₁ hd₂ ↦ by
    obtain ⟨q, hq⟩ := hd₁
    rcases hirr.isUnit_or_isUnit hq with hu | ⟨v, hv⟩
    · exact hu
    · exact (hndvd (dvd_trans ⟨(v⁻¹ : (MvPolynomial (Fin 2) F)ˣ), by
        rw [hq, ← hv, mul_assoc, Units.mul_inv, mul_one]⟩ hd₂)).elim
  have hfilt : (P.filter fun p ↦ p ∈ γ₁ ∧ p ∈ γ₂) =
      P.filter (fun p ↦ MvPolynomial.eval ![p.1, p.2] γ₁.projPoly.rep = 0 ∧
        MvPolynomial.eval ![p.1, p.2] γ₂.projPoly.rep = 0) := by ext p; simp [mem_def]
  rw [hfilt]; exact card_commonZeros_le_mul_totalDegree hrel P

private lemma not_dvd_rep_of_ne_of_degree_le {γ₁ γ₂ : AffinePlaneCurve F}
    (hne : γ₁ ≠ γ₂) (hdeg : γ₂.degree ≤ γ₁.degree) :
    ¬ (γ₁.projPoly.rep ∣ γ₂.projPoly.rep) := by
  rintro ⟨q, hq⟩
  have hq0 : q ≠ 0 := right_ne_zero_of_mul (hq ▸ γ₂.projPoly.rep_ne_zero)
  have htot : γ₂.degree = γ₁.degree + q.totalDegree := by
    rw [degree_def, degree_def, hq,
      MvPolynomial.totalDegree_mul_of_isDomain γ₁.projPoly.rep_ne_zero hq0]
  have hq_unit : IsUnit q := (MvPolynomial.isUnit_iff_totalDegree_eq_zero hq0).mpr (by omega)
  exact hne (span_rep_eq_iff.mp (Ideal.span_singleton_eq_span_singleton.mpr
    ⟨hq_unit.unit, by rw [IsUnit.unit_spec, ← hq]⟩))

/-- If `γ₁` is irreducible and `γ₂.degree < γ₁.degree`, then `γ₁` and `γ₂` share at most
`γ₁.degree * γ₂.degree` points in any finite set `P ⊆ F × F`. -/
theorem card_inter_le_mul_degree_of_degree_lt {γ₁ γ₂ : AffinePlaneCurve F}
    (hirr : γ₁.IsIrreducible) (hdeg : γ₂.degree < γ₁.degree)
    (P : Finset (F × F)) [DecidablePred fun p : F × F ↦ p ∈ γ₁ ∧ p ∈ γ₂] :
    (P.filter fun p ↦ p ∈ γ₁ ∧ p ∈ γ₂).card ≤ γ₁.degree * γ₂.degree :=
  card_inter_le_mul_degree_of_not_dvd hirr
    (not_dvd_rep_of_ne_of_degree_le (fun h ↦ by subst h; omega) hdeg.le) P

/-- **Cubic Bézout intersection bound.** Any irreducible cubic curve `γ₁` and any distinct affine
plane curve `γ₂ ≠ γ₁` of degree at most `3` intersect in at most `9` points in any finite set
`P ⊆ F × F`. -/
theorem card_inter_le_nine_of_isCubic {γ₁ γ₂ : AffinePlaneCurve F}
    (hne : γ₁ ≠ γ₂) (hirr : γ₁.IsIrreducible) (hc₁ : γ₁.IsCubic) (hdeg₂ : γ₂.degree ≤ 3)
    (P : Finset (F × F)) [DecidablePred fun p : F × F ↦ p ∈ γ₁ ∧ p ∈ γ₂] :
    (P.filter fun p ↦ p ∈ γ₁ ∧ p ∈ γ₂).card ≤ 9 := by
  have hc₁' : γ₁.degree = 3 := isCubic_iff.mp hc₁
  refine (card_inter_le_mul_degree_of_not_dvd hirr
    (not_dvd_rep_of_ne_of_degree_le hne (hc₁' ▸ hdeg₂)) P).trans ?_
  rw [hc₁']; omega

end Bezout

/-! ### 2. Point–Curve Incidences, Szemerédi–Trotter, KST Bounds, and Reducible Sharpness -/

section IncidenceAPI

variable {F : Type*} [Field F]

/-- Number of incidences between a finite point set `P ⊆ F × F` and a finite curve family `C`,
counting `{(p, γ) ∈ P ×ˢ C | p ∈ γ}`. -/
noncomputable def curveIncidences (P : Finset (F × F)) (C : Finset (AffinePlaneCurve F)) : ℕ := by
  classical exact ((P ×ˢ C).filter fun pγ ↦ pγ.1 ∈ pγ.2).card

/-- Definitional expansion of `AffinePlaneCurve.curveIncidences`. -/
theorem curveIncidences_def [DecidablePred fun pγ : (F × F) × AffinePlaneCurve F ↦ pγ.1 ∈ pγ.2]
    (P : Finset (F × F)) (C : Finset (AffinePlaneCurve F)) :
    curveIncidences P C = ((P ×ˢ C).filter fun pγ ↦ pγ.1 ∈ pγ.2).card := by
  unfold curveIncidences; congr 1; ext pγ; simp only [Finset.mem_filter]

@[simp, grind =] theorem curveIncidences_empty_left (C : Finset (AffinePlaneCurve F)) :
    curveIncidences (∅ : Finset (F × F)) C = 0 := by classical simp [curveIncidences_def]

@[simp, grind =] theorem curveIncidences_empty_right (P : Finset (F × F)) :
    curveIncidences P (∅ : Finset (AffinePlaneCurve F)) = 0 := by
  classical simp [curveIncidences_def]

/-- Fiber-sum expansion of `curveIncidences` summing point counts over curves `γ ∈ C`. -/
theorem curveIncidences_eq_sum_curves (P : Finset (F × F)) (C : Finset (AffinePlaneCurve F))
    [∀ γ : AffinePlaneCurve F, DecidablePred fun p : F × F ↦ p ∈ γ] :
    curveIncidences P C = ∑ γ ∈ C, (P.filter fun p ↦ p ∈ γ).card := by
  classical
  rw [curveIncidences_def, Finset.card_filter, Finset.sum_product_right]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.card_filter]

/-- Fiber-sum expansion of `curveIncidences` summing curve counts over points `p ∈ P`. -/
theorem curveIncidences_eq_sum_points (P : Finset (F × F)) (C : Finset (AffinePlaneCurve F))
    [∀ p : F × F, DecidablePred fun γ : AffinePlaneCurve F ↦ p ∈ γ] :
    curveIncidences P C = ∑ p ∈ P, (C.filter fun γ ↦ p ∈ γ).card := by
  classical
  rw [curveIncidences_def, Finset.card_filter, Finset.sum_product]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.card_filter]

/-- Monotonicity of `curveIncidences` in both the point set and the curve family. -/
theorem curveIncidences_mono {P₁ P₂ : Finset (F × F)} {C₁ C₂ : Finset (AffinePlaneCurve F)}
    (hP : P₁ ⊆ P₂) (hC : C₁ ⊆ C₂) : curveIncidences P₁ C₁ ≤ curveIncidences P₂ C₂ := by
  classical
  rw [curveIncidences_def, curveIncidences_def]
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.product_subset_product hP hC))

/-- Subadditivity of `curveIncidences` under finite unions of curve families. -/
theorem curveIncidences_union_right_le [DecidableEq (AffinePlaneCurve F)]
    (P : Finset (F × F)) (C₁ C₂ : Finset (AffinePlaneCurve F)) :
    curveIncidences P (C₁ ∪ C₂) ≤ curveIncidences P C₁ + curveIncidences P C₂ := by
  classical
  rw [curveIncidences_eq_sum_points, curveIncidences_eq_sum_points,
    curveIncidences_eq_sum_points, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ _ ↦ by rw [Finset.filter_union]; exact Finset.card_union_le _ _

/-- Trivial product upper bound `curveIncidences P C ≤ P.card * C.card`. -/
theorem curveIncidences_le_card_mul_card (P : Finset (F × F)) (C : Finset (AffinePlaneCurve F)) :
    curveIncidences P C ≤ P.card * C.card := by
  classical rw [curveIncidences_def, ← Finset.card_product]; exact Finset.card_filter_le _ _

/-- Embedding a finite family of parameterized affine lines via `ofAffineLine` preserves exact
point–line incidence counts. -/
theorem curveIncidences_image_ofAffineLine_eq [Fintype F] [DecidableEq F]
    [DecidableEq (AffinePlaneCurve F)] (P : Finset (F × F))
    (L : Finset (FiniteFieldIncidence.AffineLine F)) :
    curveIncidences P (L.image ofAffineLine) = FiniteFieldIncidence.pointLineIncidences P L := by
  classical
  rw [curveIncidences_def, FiniteFieldIncidence.pointLineIncidences_eq_card_filter]
  refine (Finset.card_bij (fun pℓ _ ↦ (pℓ.1, ofAffineLine pℓ.2)) ?_ ?_ ?_).symm
  · intro ⟨p, ℓ⟩ hpℓ; simp only [Finset.mem_filter, Finset.mem_product] at hpℓ ⊢
    exact ⟨⟨hpℓ.1.1, Finset.mem_image_of_mem _ hpℓ.1.2⟩, mem_ofAffineLine_iff.mpr hpℓ.2⟩
  · intro ⟨p₁, ℓ₁⟩ _ ⟨p₂, ℓ₂⟩ _ h; dsimp only at h
    exact Prod.ext (Prod.mk.inj h).1 (ofAffineLine_injective (Prod.mk.inj h).2)
  · intro ⟨p, γ⟩ hpγ
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image] at hpγ
    obtain ⟨⟨hp, ℓ, hℓ, rfl⟩, hmem⟩ := hpγ
    exact ⟨(p, ℓ), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hp, hℓ⟩, mem_ofAffineLine_iff.mp hmem⟩, rfl⟩

end IncidenceAPI

section RealSzemerediTrotter

private noncomputable def realProdToEuclidean (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![p.1, p.2]

private lemma realProdToEuclidean_injective : Function.Injective realProdToEuclidean :=
  fun _ _ h ↦ Prod.ext (congrFun (congrArg WithLp.ofLp h) 0) (congrFun (congrArg WithLp.ofLp h) 1)

private noncomputable def realLineToSubspace :
    FiniteFieldIncidence.AffineLine ℝ → AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))
  | .vertical x₀ => AffineSubspace.innerEqLine (realProdToEuclidean (1, 0)) x₀
  | .nonVertical m b => AffineSubspace.innerEqLine (realProdToEuclidean (-m, 1)) b

private lemma mem_realLineToSubspace_iff (p : ℝ × ℝ) (ℓ : FiniteFieldIncidence.AffineLine ℝ) :
    realProdToEuclidean p ∈ realLineToSubspace ℓ ↔ ℓ.mem p := by
  cases ℓ with
  | vertical x₀ =>
    simp [realLineToSubspace, realProdToEuclidean, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, Fin.sum_univ_two]
  | nonVertical m b =>
    simp only [realLineToSubspace, AffineSubspace.mem_innerEqLine_iff, realProdToEuclidean,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, star_trivial,
      FiniteFieldIncidence.AffineLine.mem_nonVertical]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma finrank_direction_realLineToSubspace (ℓ : FiniteFieldIncidence.AffineLine ℝ) :
    Module.finrank ℝ (realLineToSubspace ℓ).direction = 1 := by
  cases ℓ with
  | vertical x₀ =>
    refine AffineSubspace.finrank_direction_innerEqLine (fun h ↦ ?_) x₀
    simpa [realProdToEuclidean] using congrFun (congrArg WithLp.ofLp h) 0
  | nonVertical m b =>
    refine AffineSubspace.finrank_direction_innerEqLine (fun h ↦ ?_) b
    simpa [realProdToEuclidean] using congrFun (congrArg WithLp.ofLp h) 1

private lemma realLineToSubspace_injective : Function.Injective realLineToSubspace := by
  intro ℓ₁ ℓ₂ heq
  have hmem : ∀ p : ℝ × ℝ, ℓ₁.mem p ↔ ℓ₂.mem p := fun p ↦ by
    rw [← mem_realLineToSubspace_iff, ← mem_realLineToSubspace_iff, heq]
  cases ℓ₁ with
  | vertical x₀ =>
    exact FiniteFieldIncidence.eq_of_mem_of_mem_of_ne
      (show ((x₀, (0 : ℝ)) : ℝ × ℝ) ≠ (x₀, 1) from fun h ↦ zero_ne_one (Prod.mk.inj h).2)
      rfl rfl ((hmem _).mp rfl) ((hmem _).mp rfl)
  | nonVertical m b =>
    have hx₁ : (FiniteFieldIncidence.AffineLine.nonVertical m b).mem (0, b) := by simp
    exact FiniteFieldIncidence.eq_of_mem_of_mem_of_ne
      (show (((0 : ℝ), b) : ℝ × ℝ) ≠ (1, m * 1 + b) from fun h ↦ zero_ne_one (Prod.mk.inj h).1)
      hx₁ rfl ((hmem _).mp hx₁) ((hmem _).mp rfl)

/-- **Szemerédi–Trotter Theorem for real affine plane lines**: there exists an absolute constant
`c > 0` such that for any finite point set `P ⊆ ℝ × ℝ` and finite family `L` of lines in
`AffinePlaneCurve ℝ`, `curveIncidences P L ≤ c * ((|P| * |L|) ^ (2 / 3) + |P| + |L|)`. -/
theorem exists_const_curveIncidences_real_lines_le_szemerediTrotter :
    ∃ c : ℝ, 0 < c ∧ ∀ (P : Finset (ℝ × ℝ)) (L : Finset (AffinePlaneCurve ℝ)),
      (∀ ℓ ∈ L, ℓ.IsLine) →
        (curveIncidences P L : ℝ) ≤
          c * (((P.card : ℝ) * (L.card : ℝ)) ^ (2 / 3 : ℝ) + (P.card : ℝ) + (L.card : ℝ)) := by
  refine ⟨4, by norm_num, fun P L hL ↦ ?_⟩
  classical
  let P' : Finset (EuclideanSpace ℝ (Fin 2)) := P.image realProdToEuclidean
  let φ : ↥L → AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) :=
    fun ℓ ↦ realLineToSubspace ((affineLineEquiv ℝ).symm ⟨ℓ.1, hL ℓ.1 ℓ.2⟩)
  have hφ_inj : Function.Injective φ := fun a b h ↦ by
    have heq : (⟨a.1, hL a.1 a.2⟩ : {γ : AffinePlaneCurve ℝ // γ.IsLine}) = ⟨b.1, hL b.1 b.2⟩ :=
      (affineLineEquiv ℝ).symm.injective (realLineToSubspace_injective h)
    exact Subtype.ext (Subtype.mk.inj heq)
  let L' : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) := L.attach.image φ
  have hP_card : P'.card = P.card := Finset.card_image_of_injective _ realProdToEuclidean_injective
  have hL_card : L'.card = L.card :=
    (Finset.card_image_of_injective _ hφ_inj).trans Finset.card_attach
  have hL_dim : ∀ s ∈ L', Module.finrank ℝ s.direction = 1 := fun s hs ↦ by
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hs; exact finrank_direction_realLineToSubspace _
  have hinc_eq : curveIncidences P L = AffineSubspace.pointLineIncidences P' L' := by
    rw [curveIncidences_def, AffineSubspace.pointLineIncidences_def]
    refine Finset.card_bij (fun pℓ hpℓ ↦ (realProdToEuclidean pℓ.1,
      φ ⟨pℓ.2, (Finset.mem_product.mp (Finset.mem_filter.mp hpℓ).1).2⟩)) ?_ ?_ ?_
    · intro ⟨p, ℓ⟩ hpℓ; simp only [Finset.mem_filter, Finset.mem_product] at hpℓ ⊢
      refine ⟨⟨Finset.mem_image_of_mem _ hpℓ.1.1,
        Finset.mem_image_of_mem _ (Finset.mem_attach _ _)⟩, ?_⟩
      rw [mem_realLineToSubspace_iff, mem_affineLineEquiv_symm_iff]; exact hpℓ.2
    · intro ⟨p₁, ℓ₁⟩ _ ⟨p₂, ℓ₂⟩ _ heq; dsimp only at heq
      exact Prod.ext (realProdToEuclidean_injective (Prod.mk.inj heq).1)
        (congrArg Subtype.val (hφ_inj (Prod.mk.inj heq).2))
    · intro ⟨q, s⟩ hqs
      simp only [Finset.mem_filter, Finset.mem_product, P', L', Finset.mem_image,
        Finset.mem_attach, true_and] at hqs
      obtain ⟨⟨⟨p, hp, rfl⟩, ⟨⟨ℓ, hℓ⟩, rfl⟩⟩, hmem⟩ := hqs
      rw [mem_realLineToSubspace_iff, mem_affineLineEquiv_symm_iff] at hmem
      exact ⟨(p, ℓ), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hℓ⟩, hmem⟩, rfl⟩
  have hst := AffineSubspace.pointLineIncidences_le_szemerediTrotter P' L' hL_dim
  rw [← hinc_eq, hP_card, hL_card] at hst
  rw [Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
  linarith [show (0 : ℝ) ≤ (L.card : ℝ) from Nat.cast_nonneg _]

end RealSzemerediTrotter

section FieldKST

variable {F : Type*} [Field F]

/-- **Kővári–Sós–Turán point–line incidence bound** over an arbitrary field `F`: for any finite
point set `P ⊆ F × F` and finite line family `L`,
`curveIncidences P L ≤ min (|P| |L|^(1/2) + |L|) (|P|^(1/2) |L| + |P|)`. -/
theorem curveIncidences_lines_le_kst (P : Finset (F × F)) (L : Finset (AffinePlaneCurve F))
    (hL : ∀ ℓ ∈ L, ℓ.IsLine) :
    (curveIncidences P L : ℝ) ≤
      min ((P.card : ℝ) * (L.card : ℝ) ^ (1 / 2 : ℝ) + (L.card : ℝ))
        ((P.card : ℝ) ^ (1 / 2 : ℝ) * (L.card : ℝ) + (P.card : ℝ)) := by
  classical
  let E := (P ×ˢ L).filter fun pℓ ↦ pℓ.1 ∈ pℓ.2
  have hsub : E ⊆ P ×ˢ L := Finset.filter_subset _ _
  have hrect : E.IsRectFree := by
    intro p₁ p₂ ℓ₁ ℓ₂ hp hℓ h11 h12 h21 h22
    have hℓ₁_line : ℓ₁.IsLine := hL ℓ₁ (Finset.mem_product.mp (hsub h11)).2
    have hℓ₂_line : ℓ₂.IsLine := hL ℓ₂ (Finset.mem_product.mp (hsub h12)).2
    have hndvd := not_dvd_rep_of_ne_of_degree_le hℓ
      (by rw [isLine_iff.mp hℓ₁_line, isLine_iff.mp hℓ₂_line])
    have hpair_sub : ({p₁, p₂} : Finset (F × F)) ⊆ P.filter (fun p ↦ p ∈ ℓ₁ ∧ p ∈ ℓ₂) := by
      intro p hp_mem
      rcases Finset.mem_insert.mp hp_mem with rfl | hp₂
      · exact Finset.mem_filter.mpr ⟨(Finset.mem_product.mp (hsub h11)).1,
          (Finset.mem_filter.mp h11).2, (Finset.mem_filter.mp h12).2⟩
      · rw [Finset.mem_singleton.mp hp₂]
        exact Finset.mem_filter.mpr ⟨(Finset.mem_product.mp (hsub h21)).1,
          (Finset.mem_filter.mp h21).2, (Finset.mem_filter.mp h22).2⟩
    have hcard_le := (Finset.card_le_card hpair_sub).trans
      (card_inter_le_mul_degree_of_not_dvd hℓ₁_line.isIrreducible hndvd P)
    rw [Finset.card_pair hp, isLine_iff.mp hℓ₁_line, isLine_iff.mp hℓ₂_line] at hcard_le; omega
  rw [curveIncidences_def]
  refine le_min (by simpa [Real.sqrt_eq_rpow] using hrect.card_le_mul_sqrt_add hsub) ?_
  have hswap := hrect.card_le_mul_sqrt_add_swap hsub
  rwa [Real.sqrt_eq_rpow, mul_comm (L.card : ℝ)] at hswap

private lemma exists_parts_of_isCompleteBetween_inl {P : Finset (F × F)}
    {C : Finset (AffinePlaneCurve F)} {E : Finset ((F × F) × AffinePlaneCurve F)}
    {S T : Finset (↥P ⊕ ↥C)} (hScard : S.card = 10) (hTcard : T.card = 10)
    (hcomp : (E.bipartiteGraph P C).IsCompleteBetween S T) {p₀ : ↥P} (hp₀ : Sum.inl p₀ ∈ S) :
    ∃ (A : Finset ↥P) (B : Finset ↥C),
      A.card = 10 ∧ B.card = 10 ∧ ∀ p ∈ A, ∀ γ ∈ B, (p.1, γ.1) ∈ E := by
  classical
  obtain ⟨y₀, hy₀⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
  have hT_inr : ∀ y ∈ T, ∃ γ : ↥C, y = Sum.inr γ := fun y hy ↦ by
    have hadj := hcomp hp₀ hy; cases y with | inl _ => simp at hadj | inr γ => exact ⟨γ, rfl⟩
  obtain ⟨γ₀, hγ₀⟩ := hT_inr y₀ hy₀
  have hS_inl : ∀ x ∈ S, ∃ p : ↥P, x = Sum.inl p := fun x hx ↦ by
    have hadj := hcomp hx hy₀; rw [hγ₀] at hadj
    cases x with | inl p => exact ⟨p, rfl⟩ | inr _ => simp at hadj
  let A := Finset.univ.filter fun p : ↥P ↦ Sum.inl p ∈ S
  let B := Finset.univ.filter fun γ : ↥C ↦ Sum.inr γ ∈ T
  have hAS : A.map ⟨Sum.inl, Sum.inl_injective⟩ = S := by
    ext x; cases x with
    | inl _ => simp [A]
    | inr _ =>
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk, reduceCtorEq, and_false,
        exists_false, false_iff]
      intro h; obtain ⟨_, hp⟩ := hS_inl _ h; cases hp
  have hBT : B.map ⟨Sum.inr, Sum.inr_injective⟩ = T := by
    ext y; cases y with
    | inl _ =>
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk, reduceCtorEq, and_false,
        exists_false, false_iff]
      intro h; obtain ⟨_, hγ⟩ := hT_inr _ h; cases hγ
    | inr _ => simp [B]
  exact ⟨A, B, by rw [← Finset.card_map ⟨Sum.inl, Sum.inl_injective⟩, hAS, hScard],
    by rw [← Finset.card_map ⟨Sum.inr, Sum.inr_injective⟩, hBT, hTcard],
    fun _ hp _ hγ ↦ hcomp (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hγ).2⟩

private lemma free_completeBipartiteGraph_ten_ten_of_cubics (P : Finset (F × F))
    (C : Finset (AffinePlaneCurve F)) (hC : ∀ γ ∈ C, γ.IsIrreducible ∧ γ.IsCubic)
    [DecidablePred fun pγ : (F × F) × AffinePlaneCurve F ↦ pγ.1 ∈ pγ.2] :
    (completeBipartiteGraph (Fin 10) (Fin 10)).Free
      (((P ×ˢ C).filter fun pγ ↦ pγ.1 ∈ pγ.2).bipartiteGraph P C) := by
  classical
  set E := (P ×ˢ C).filter fun pγ ↦ pγ.1 ∈ pγ.2
  intro hcont
  rcases SimpleGraph.completeBipartiteGraph_isContained_iff.mp hcont with
    ⟨S, T, hScard, hTcard, hcomp⟩
  simp only [Fintype.card_fin] at hScard hTcard
  obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  obtain ⟨y₀, hy₀⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
  have hex : ∃ (A : Finset ↥P) (B : Finset ↥C),
      A.card = 10 ∧ B.card = 10 ∧ ∀ p ∈ A, ∀ γ ∈ B, (p.1, γ.1) ∈ E := by
    cases hx₀_eq : x₀ with
    | inl _ => exact exists_parts_of_isCompleteBetween_inl hScard hTcard hcomp (hx₀_eq ▸ hx₀)
    | inr _ =>
      have hadj := hcomp hx₀ hy₀; rw [hx₀_eq] at hadj
      cases hy₀_eq : y₀ with
      | inl _ =>
        exact exists_parts_of_isCompleteBetween_inl hTcard hScard
          (fun _ h₁ _ h₂ ↦ (hcomp h₂ h₁).symm) (hy₀_eq ▸ hy₀)
      | inr _ => rw [hy₀_eq] at hadj; simp at hadj
  obtain ⟨A, B, hAcard, hBcard, hAB⟩ := hex
  obtain ⟨γ₁, hγ₁, γ₂, hγ₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < B.card)
  have hsub : A.map ⟨Subtype.val, Subtype.val_injective⟩ ⊆
      P.filter (fun p ↦ p ∈ γ₁.1 ∧ p ∈ γ₂.1) := fun p hp ↦ by
    obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hp
    exact Finset.mem_filter.mpr ⟨q.2, (Finset.mem_filter.mp (hAB q hq γ₁ hγ₁)).2,
      (Finset.mem_filter.mp (hAB q hq γ₂ hγ₂)).2⟩
  have hle9 := (Finset.card_le_card hsub).trans (card_inter_le_nine_of_isCubic
    (fun h ↦ hne (Subtype.ext h)) (hC γ₁.1 γ₁.2).1 (hC γ₁.1 γ₁.2).2
    (by rw [isCubic_iff.mp (hC γ₂.1 γ₂.2).2]) P)
  rw [Finset.card_map, hAcard] at hle9; omega

/-- **Kővári–Sós–Turán `9 / 10`-exponent bound for irreducible cubics** over an arbitrary field
`F`: for any finite point set `P ⊆ F × F` and finite family `C` of irreducible cubic curves,
`curveIncidences P C ≤ 9^(1/10) * |P| * |C|^(9/10) + 9 * |C|`. -/
theorem curveIncidences_cubics_le_kst_nine_tenths (P : Finset (F × F))
    (C : Finset (AffinePlaneCurve F)) (hC : ∀ γ ∈ C, γ.IsIrreducible ∧ γ.IsCubic) :
    (curveIncidences P C : ℝ) ≤
      (9 : ℝ) ^ (1 / 10 : ℝ) * (P.card : ℝ) * (C.card : ℝ) ^ (9 / 10 : ℝ) + 9 * (C.card : ℝ) := by
  classical
  let E := (P ×ˢ C).filter fun pγ ↦ pγ.1 ∈ pγ.2
  have hsub : E ⊆ P ×ˢ C := Finset.filter_subset _ _
  have hkst := SimpleGraph.card_edgeFinset_le_of_free_completeBipartiteGraph
    (s := 10) (t := 10) (by decide) (by decide)
    (Finset.bipartiteGraph_le_completeBipartiteGraph E P C)
    (free_completeBipartiteGraph_ten_ten_of_cubics P C hC)
  rw [Finset.card_edgeFinset_bipartiteGraph hsub, Fintype.card_coe, Fintype.card_coe,
    ← curveIncidences_def] at hkst
  norm_num at hkst; exact hkst

/-- **Kővári–Sós–Turán `1 / 2`-exponent bound for irreducible cubics** over an arbitrary field
`F`: for any finite point set `P ⊆ F × F` and finite family `C` of irreducible cubic curves,
`curveIncidences P C ≤ 3 * |P|^(1/2) * |C| + |P|`. -/
theorem curveIncidences_cubics_le_kst_half (P : Finset (F × F)) (C : Finset (AffinePlaneCurve F))
    (hC : ∀ γ ∈ C, γ.IsIrreducible ∧ γ.IsCubic) :
    (curveIncidences P C : ℝ) ≤
      3 * (P.card : ℝ) ^ (1 / 2 : ℝ) * (C.card : ℝ) + (P.card : ℝ) := by
  classical
  set e := curveIncidences P C
  let d : (F × F) → ℕ := fun p ↦ (C.filter fun γ ↦ p ∈ γ).card
  have he_sum : e = ∑ p ∈ P, d p := curveIncidences_eq_sum_points P C
  have hcs : e ^ 2 ≤ P.card * ∑ p ∈ P, d p ^ 2 := by
    rw [he_sum]
    have hcs_int : (∑ p ∈ P, (d p : ℤ)) ^ 2 ≤ (P.card : ℤ) * ∑ p ∈ P, (d p : ℤ) ^ 2 := by
      simpa using Finset.sum_mul_sq_le_sq_mul_sq P (fun _ ↦ (1 : ℤ)) (fun p ↦ (d p : ℤ))
    exact_mod_cast hcs_int
  have hsq_p : ∀ p : F × F, d p ^ 2 =
      d p + (C.offDiag.filter fun γ₁₂ ↦ p ∈ γ₁₂.1 ∧ p ∈ γ₁₂.2).card := fun p ↦ by
    have hoff : (C.offDiag.filter fun γ₁₂ ↦ p ∈ γ₁₂.1 ∧ p ∈ γ₁₂.2) =
        (C.filter fun γ ↦ p ∈ γ).offDiag := by
      ext ⟨γ₁, γ₂⟩; simp only [Finset.mem_filter, Finset.mem_offDiag]; tauto
    rw [hoff, Finset.offDiag_card, sq]; change d p * d p = d p + (d p * d p - d p)
    have := Nat.le_mul_self (d p); omega
  have hsum_sq : ∑ p ∈ P, d p ^ 2 ≤ e + 9 * C.card ^ 2 := by
    have hexpand : ∑ p ∈ P, d p ^ 2 =
        e + ∑ γ₁₂ ∈ C.offDiag, (P.filter fun p ↦ p ∈ γ₁₂.1 ∧ p ∈ γ₁₂.2).card := by
      simp_rw [hsq_p, Finset.sum_add_distrib, ← he_sum]
      congr 1; simp_rw [Finset.card_filter]; exact Finset.sum_comm
    have hterm : ∑ γ₁₂ ∈ C.offDiag, (P.filter fun p ↦ p ∈ γ₁₂.1 ∧ p ∈ γ₁₂.2).card ≤
        C.offDiag.card • 9 := Finset.sum_le_card_nsmul C.offDiag _ 9 fun ⟨γ₁, γ₂⟩ hγ₁₂ ↦ by
      obtain ⟨h₁, h₂, hne⟩ := Finset.mem_offDiag.mp hγ₁₂
      exact card_inter_le_nine_of_isCubic hne (hC γ₁ h₁).1 (hC γ₁ h₁).2
        (by rw [isCubic_iff.mp (hC γ₂ h₂).2]) P
    rw [smul_eq_mul] at hterm
    have hoff_le : C.offDiag.card ≤ C.card ^ 2 := by
      rw [Finset.offDiag_card, sq]; exact Nat.sub_le _ _
    rw [hexpand]; linarith
  have hquad_real : (e : ℝ) ^ 2 ≤
      (P.card : ℝ) * (e : ℝ) + 9 * (P.card : ℝ) * (C.card : ℝ) ^ 2 := by
    exact_mod_cast hcs.trans ((Nat.mul_le_mul_left P.card hsum_sq).trans_eq (by ring))
  rw [← Real.sqrt_eq_rpow]
  set Pr : ℝ := (P.card : ℝ); set Cr : ℝ := (C.card : ℝ)
  have hPr : 0 ≤ Pr := Nat.cast_nonneg _; have hCr : 0 ≤ Cr := Nat.cast_nonneg _
  have h9 : 9 * Pr * Cr ^ 2 = 9 * Real.sqrt Pr ^ 2 * Cr ^ 2 := by rw [Real.sq_sqrt hPr]
  have hdiff_sq : ((e : ℝ) - Pr / 2) ^ 2 ≤ (3 * Real.sqrt Pr * Cr + Pr / 2) ^ 2 := by
    have hmid : 0 ≤ 3 * Pr * Real.sqrt Pr * Cr := by positivity
    calc
      ((e : ℝ) - Pr / 2) ^ 2 = (e : ℝ) ^ 2 - Pr * (e : ℝ) + Pr ^ 2 / 4 := by ring
      _ ≤ 9 * Pr * Cr ^ 2 + 3 * Pr * Real.sqrt Pr * Cr + Pr ^ 2 / 4 := by linarith
      _ = (3 * Real.sqrt Pr * Cr + Pr / 2) ^ 2 := by rw [h9]; ring
  have hrhs_nonneg : 0 ≤ 3 * Real.sqrt Pr * Cr + Pr / 2 := by positivity
  nlinarith [sq_abs ((e : ℝ) - Pr / 2), sq_abs (3 * Real.sqrt Pr * Cr + Pr / 2),
    le_abs_self ((e : ℝ) - Pr / 2), abs_of_nonneg hrhs_nonneg]

end FieldKST

/-- **Combined Kővári–Sós–Turán upper bound for irreducible cubics**: over any field `F`, there
exists an absolute constant `c > 0` such that for all finite `P ⊆ F × F` and finite families `C`
of irreducible cubics,
`curveIncidences P C ≤ c * min (|P| |C|^(9/10) + |C|) (|P|^(1/2) |C| + |P|)`. -/
theorem exists_const_curveIncidences_cubics_le_kst (F : Type*) [Field F] :
    ∃ c : ℝ, 0 < c ∧ ∀ (P : Finset (F × F)) (C : Finset (AffinePlaneCurve F)),
      (∀ γ ∈ C, γ.IsIrreducible ∧ γ.IsCubic) →
        (curveIncidences P C : ℝ) ≤
          c * min ((P.card : ℝ) * (C.card : ℝ) ^ (9 / 10 : ℝ) + (C.card : ℝ))
            ((P.card : ℝ) ^ (1 / 2 : ℝ) * (C.card : ℝ) + (P.card : ℝ)) := by
  refine ⟨9, by norm_num, fun P C hC ↦ ?_⟩
  rw [mul_min_of_nonneg _ _ (by norm_num)]
  refine le_min ?_ ?_
  · have h1 := curveIncidences_cubics_le_kst_nine_tenths P C hC
    have h9 : (9 : ℝ) ^ (1 / 10 : ℝ) ≤ 9 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 9)
        (by norm_num : (1 / 10 : ℝ) ≤ 1)
    linarith [mul_le_mul_of_nonneg_right h9
      (show 0 ≤ (P.card : ℝ) * (C.card : ℝ) ^ (9 / 10 : ℝ) by positivity)]
  · linarith [curveIncidences_cubics_le_kst_half P C hC,
      show (0 : ℝ) ≤ (P.card : ℝ) from Nat.cast_nonneg _,
      show 0 ≤ (P.card : ℝ) ^ (1 / 2 : ℝ) * (C.card : ℝ) by positivity]

section ReducibleSharpness

private noncomputable def reducibleConicPoly {p : ℕ} [Fact p.Prime] (c : ZMod p) :
    MvPolynomial (Fin 2) (ZMod p) :=
  MvPolynomial.X 1 ^ 2 + (MvPolynomial.X 0 + MvPolynomial.C c)

private lemma totalDegree_reducibleConicPoly {p : ℕ} [Fact p.Prime] (c : ZMod p) :
    (reducibleConicPoly c).totalDegree = 2 := by
  have hlin : (MvPolynomial.X 0 + MvPolynomial.C c :
      MvPolynomial (Fin 2) (ZMod p)).totalDegree = 1 := by
    rw [MvPolynomial.totalDegree_add_eq_left_of_totalDegree_lt]
    · exact MvPolynomial.totalDegree_X 0
    · simp
  unfold reducibleConicPoly
  rw [MvPolynomial.totalDegree_add_eq_left_of_totalDegree_lt]
  · exact MvPolynomial.totalDegree_X_pow 1 2
  · rw [hlin, MvPolynomial.totalDegree_X_pow]; omega

private lemma reducibleConicPoly_ne_zero {p : ℕ} [Fact p.Prime] (c : ZMod p) :
    reducibleConicPoly c ≠ 0 := fun h0 ↦ by
  have h := totalDegree_reducibleConicPoly c; rw [h0, MvPolynomial.totalDegree_zero] at h; omega

/-- **Hypothesis-sharpness witness for irreducibility.** Over every prime field `ZMod p`, taking all
`p` points of the vertical line `x = 0` and the `p` distinct reducible cubic curves
`X_0 (X_1^2 + X_0 + c) = 0` (`c ∈ ZMod p`) yields `#P = p`, `#C = p`, every curve in `C` is a
reducible cubic, and `curveIncidences P C = P.card * C.card`. -/
theorem exists_reducible_cubics_full_incidences (p : ℕ) [Fact p.Prime] :
    ∃ (P : Finset (ZMod p × ZMod p)) (C : Finset (AffinePlaneCurve (ZMod p))),
      P.card = p ∧ C.card = p ∧ (∀ γ ∈ C, γ.IsCubic ∧ ¬ γ.IsIrreducible) ∧
        curveIncidences P C = P.card * C.card := by
  classical
  let P : Finset (ZMod p × ZMod p) := FiniteFieldIncidence.lineFinset (.vertical 0)
  have hX0_ne : (MvPolynomial.X 0 : MvPolynomial (Fin 2) (ZMod p)) ≠ 0 := MvPolynomial.X_ne_zero 0
  have hf_ne : ∀ c : ZMod p, MvPolynomial.X 0 * reducibleConicPoly c ≠ 0 :=
    fun c ↦ mul_ne_zero hX0_ne (reducibleConicPoly_ne_zero c)
  let mkCurve : ZMod p → AffinePlaneCurve (ZMod p) :=
    fun c ↦ ofPoly (MvPolynomial.X 0 * reducibleConicPoly c) (hf_ne c)
  have hmk_inj : Function.Injective mkCurve := fun c₁ c₂ heq ↦ by
    obtain ⟨u, hu⟩ := (ofPoly_eq_ofPoly_iff _ _).mp heq
    rw [Units.smul_def, Algebra.smul_def, MvPolynomial.algebraMap_eq] at hu
    have hq : MvPolynomial.C (u : ZMod p) * reducibleConicPoly c₁ = reducibleConicPoly c₂ :=
      mul_left_cancel₀ hX0_ne (by linear_combination hu)
    have hev0 := congrArg (MvPolynomial.eval ![(0 : ZMod p), 0]) hq
    have hev1 := congrArg (MvPolynomial.eval ![(1 : ZMod p), 0]) hq
    simp only [reducibleConicPoly, map_mul, map_add, map_pow, MvPolynomial.eval_C,
      MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one] at hev0 hev1
    have hu1 : (u : ZMod p) = 1 := by linear_combination hev1 - hev0
    linear_combination hev0 - c₁ * hu1
  let C : Finset (AffinePlaneCurve (ZMod p)) := Finset.univ.image mkCurve
  refine ⟨P, C, (FiniteFieldIncidence.card_lineFinset _).trans (ZMod.card p),
    (Finset.card_image_of_injective _ hmk_inj).trans (Finset.card_univ.trans (ZMod.card p)),
    fun γ hγ ↦ ?_, ?_⟩
  · obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hγ
    refine ⟨by rw [isCubic_iff, degree_ofPoly,
      MvPolynomial.totalDegree_mul_of_isDomain hX0_ne (reducibleConicPoly_ne_zero c),
      MvPolynomial.totalDegree_X, totalDegree_reducibleConicPoly], ?_⟩
    rw [isIrreducible_ofPoly_iff]; intro hirr
    rcases hirr.isUnit_or_isUnit rfl with hu | hu
    · have h0 := (MvPolynomial.isUnit_iff_totalDegree_eq_zero hX0_ne).mp hu
      rw [MvPolynomial.totalDegree_X] at h0; omega
    · have h0 := (MvPolynomial.isUnit_iff_totalDegree_eq_zero (reducibleConicPoly_ne_zero c)).mp hu
      rw [totalDegree_reducibleConicPoly] at h0; omega
  · rw [curveIncidences_def]
    have hall : (P ×ˢ C).filter (fun pγ ↦ pγ.1 ∈ pγ.2) = P ×ˢ C := by
      ext ⟨pt, γ⟩; simp only [Finset.mem_filter, Finset.mem_product, and_iff_left_iff_imp]
      rintro ⟨hpt, hγ⟩; obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hγ
      have hpt0 : pt.1 = 0 := FiniteFieldIncidence.mem_lineFinset_iff.mp hpt
      rw [mem_ofPoly_iff]; simp [hpt0]
    rw [hall, Finset.card_product]

end ReducibleSharpness

/-! ### 3. Rich Curves and `7`-Tuple Double-Counting Inequality -/

section RichCurvesAPI

variable {F : Type*} [Field F]

/-- The subset `C_k ⊆ C` of `k`-rich curves with respect to `P`, consisting of curves `γ ∈ C`
containing at least `k` and strictly fewer than `2 * k` points of `P`. -/
noncomputable def richCurves (P : Finset (F × F)) (C : Finset (AffinePlaneCurve F)) (k : ℕ) :
    Finset (AffinePlaneCurve F) := by
  classical exact C.filter fun γ ↦ k ≤ (P.filter (· ∈ γ)).card ∧ (P.filter (· ∈ γ)).card < 2 * k

@[simp, grind =] theorem mem_richCurves_iff {P : Finset (F × F)} {C : Finset (AffinePlaneCurve F)}
    {k : ℕ} {γ : AffinePlaneCurve F} [DecidablePred (· ∈ γ)] :
    γ ∈ richCurves P C k ↔
      γ ∈ C ∧ k ≤ (P.filter (· ∈ γ)).card ∧ (P.filter (· ∈ γ)).card < 2 * k := by
  unfold richCurves; simp only [Finset.mem_filter]
  have hflt : @Finset.filter (F × F) (· ∈ γ) (Classical.decPred _) P = P.filter (· ∈ γ) :=
    Subsingleton.elim (Classical.decPred _) _ ▸ rfl
  rw [hflt]

/-- Definitional expansion of `AffinePlaneCurve.richCurves`. -/
theorem richCurves_def (P : Finset (F × F)) (C : Finset (AffinePlaneCurve F)) (k : ℕ)
    [∀ γ : AffinePlaneCurve F, DecidablePred fun p : F × F ↦ p ∈ γ]
    [DecidablePred fun γ : AffinePlaneCurve F ↦
      k ≤ (P.filter (· ∈ γ)).card ∧ (P.filter (· ∈ γ)).card < 2 * k] :
    richCurves P C k =
      C.filter fun γ ↦ k ≤ (P.filter (· ∈ γ)).card ∧ (P.filter (· ∈ γ)).card < 2 * k := by
  ext γ; simp

/-- Every `k`-rich curve in `richCurves P C k` belongs to `C`. -/
theorem richCurves_subset (P : Finset (F × F)) (C : Finset (AffinePlaneCurve F)) (k : ℕ) :
    richCurves P C k ⊆ C := by unfold richCurves; exact Finset.filter_subset _ _

/-- The subset `C_{=k} ⊆ C` of curves containing precisely `k` points of `P`. -/
noncomputable def preciseRichCurves (P : Finset (F × F)) (C : Finset (AffinePlaneCurve F))
    (k : ℕ) : Finset (AffinePlaneCurve F) := by
  classical exact C.filter fun γ ↦ (P.filter (· ∈ γ)).card = k

@[simp, grind =] theorem mem_preciseRichCurves_iff {P : Finset (F × F)}
    {C : Finset (AffinePlaneCurve F)} {k : ℕ} {γ : AffinePlaneCurve F} [DecidablePred (· ∈ γ)] :
    γ ∈ preciseRichCurves P C k ↔ γ ∈ C ∧ (P.filter (· ∈ γ)).card = k := by
  unfold preciseRichCurves; simp only [Finset.mem_filter]
  have hflt : @Finset.filter (F × F) (· ∈ γ) (Classical.decPred _) P = P.filter (· ∈ γ) :=
    Subsingleton.elim (Classical.decPred _) _ ▸ rfl
  rw [hflt]

/-- Definitional expansion of `AffinePlaneCurve.preciseRichCurves`. -/
theorem preciseRichCurves_def (P : Finset (F × F)) (C : Finset (AffinePlaneCurve F)) (k : ℕ)
    [∀ γ : AffinePlaneCurve F, DecidablePred fun p : F × F ↦ p ∈ γ]
    [DecidablePred fun γ : AffinePlaneCurve F ↦ (P.filter (· ∈ γ)).card = k] :
    preciseRichCurves P C k = C.filter fun γ ↦ (P.filter (· ∈ γ)).card = k := by ext γ; simp

/-- The subset `C_{k, S} ⊆ C_k` of `k`-rich curves passing through every point of `S`. -/
noncomputable def richCurvesThrough (P : Finset (F × F)) (C : Finset (AffinePlaneCurve F))
    (k : ℕ) (S : Finset (F × F)) : Finset (AffinePlaneCurve F) := by
  classical exact (richCurves P C k).filter fun γ ↦ ∀ q ∈ S, q ∈ γ

/-- Definitional expansion of `AffinePlaneCurve.richCurvesThrough`. -/
theorem richCurvesThrough_def (P : Finset (F × F)) (C : Finset (AffinePlaneCurve F))
    (k : ℕ) (S : Finset (F × F)) [DecidablePred fun γ : AffinePlaneCurve F ↦ ∀ q ∈ S, q ∈ γ] :
    richCurvesThrough P C k S = (richCurves P C k).filter fun γ ↦ ∀ q ∈ S, q ∈ γ := by
  unfold richCurvesThrough; ext γ; simp only [Finset.mem_filter]

@[simp, grind =] theorem mem_richCurvesThrough_iff {P : Finset (F × F)}
    {C : Finset (AffinePlaneCurve F)} {k : ℕ} {S : Finset (F × F)} {γ : AffinePlaneCurve F} :
    γ ∈ richCurvesThrough P C k S ↔ γ ∈ richCurves P C k ∧ ∀ q ∈ S, q ∈ γ := by
  unfold richCurvesThrough; simp

/-- Every curve in `richCurvesThrough P C k S` belongs to `richCurves P C k`. -/
theorem richCurvesThrough_subset_richCurves (P : Finset (F × F)) (C : Finset (AffinePlaneCurve F))
    (k : ℕ) (S : Finset (F × F)) : richCurvesThrough P C k S ⊆ richCurves P C k :=
  fun _ hγ ↦ (mem_richCurvesThrough_iff.mp hγ).1

/-- Any curve containing precisely `m` points of `P` with `k ≤ m < 2 * k` is `k`-rich. -/
theorem preciseRichCurves_subset_richCurves (P : Finset (F × F)) (C : Finset (AffinePlaneCurve F))
    {k m : ℕ} (hkm : k ≤ m) (hm : m < 2 * k) : preciseRichCurves P C m ⊆ richCurves P C k := by
  classical
  intro γ hγ; rw [mem_preciseRichCurves_iff] at hγ; rw [mem_richCurves_iff, hγ.2]
  exact ⟨hγ.1, hkm, hm⟩

/-- Decomposition of `curveIncidences P C` by exact point-multiplicity fibers `C_{=k}` over
`1 ≤ k ≤ P.card`. -/
theorem curveIncidences_eq_sum_preciseRichCurves (P : Finset (F × F))
    (C : Finset (AffinePlaneCurve F)) :
    curveIncidences P C = ∑ k ∈ Finset.Icc 1 P.card, (preciseRichCurves P C k).card * k := by
  classical
  rw [curveIncidences_eq_sum_curves]
  let Cpos := C.filter fun γ ↦ 1 ≤ (P.filter (· ∈ γ)).card
  have hpos_eq : ∑ γ ∈ C, (P.filter (· ∈ γ)).card = ∑ γ ∈ Cpos, (P.filter (· ∈ γ)).card := by
    rw [← Finset.sum_filter_add_sum_filter_not C (fun γ ↦ 1 ≤ (P.filter (· ∈ γ)).card)]
    have hzero : ∑ γ ∈ C.filter (fun γ ↦ ¬ 1 ≤ (P.filter (· ∈ γ)).card),
        (P.filter (· ∈ γ)).card = 0 :=
      Finset.sum_eq_zero fun _ hγ ↦ by have := (Finset.mem_filter.mp hγ).2; omega
    rw [hzero, add_zero]
  rw [hpos_eq, ← Finset.sum_fiberwise_of_maps_to (t := Finset.Icc 1 P.card) (fun γ hγ ↦
    Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hγ).2, Finset.card_filter_le _ _⟩)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have hfib : Cpos.filter (fun γ ↦ (P.filter (· ∈ γ)).card = k) = preciseRichCurves P C k := by
    ext γ; simp only [Cpos, Finset.mem_filter, mem_preciseRichCurves_iff]
    exact ⟨fun ⟨⟨hC, _⟩, heq⟩ ↦ ⟨hC, heq⟩, fun ⟨hC, heq⟩ ↦ ⟨⟨hC, heq ▸ hk1⟩, heq⟩⟩
  rw [hfib]
  exact (Finset.sum_congr rfl fun _ hγ ↦ (mem_preciseRichCurves_iff.mp hγ).2).trans
    (by rw [Finset.sum_const, smul_eq_mul])

/-- **Local `7`-tuple double-counting bound for `k`-rich curves**: for every `k ≥ 7`, summing
`#(richCurvesThrough P C k S)` over all `7`-element subsets `S ⊆ P` counts each `k`-rich curve at
least `Nat.choose k 7 ≥ k^7 / (7^7 * 7!)` times, yielding
`#(richCurves P C k) ≤ (7^7 * 7!) * ((1 / k^7) * ∑ S, #(richCurvesThrough P C k S))`. -/
theorem card_richCurves_le_sum_powersetCard_seven (P : Finset (F × F))
    (C : Finset (AffinePlaneCurve F)) {k : ℕ} (hk : 7 ≤ k) :
    ((richCurves P C k).card : ℝ) ≤
      (7 ^ 7 * Nat.factorial 7 : ℝ) *
        ((1 / (k : ℝ) ^ 7) *
          ∑ S ∈ P.powersetCard 7, ((richCurvesThrough P C k S).card : ℝ)) := by
  classical
  have hpow_le : k ^ 7 ≤ (7 ^ 7 * Nat.factorial 7) * k.choose 7 := by
    calc
      k ^ 7 = ∏ _i ∈ Finset.range 7, k := by simp
      _ ≤ ∏ i ∈ Finset.range 7, (7 * (k - i)) :=
        Finset.prod_le_prod fun i hi ↦ by have := Finset.mem_range.mp hi; omega
      _ = 7 ^ 7 * ∏ i ∈ Finset.range 7, (k - i) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
      _ = (7 ^ 7 * Nat.factorial 7) * k.choose 7 := by
        rw [← Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_factorial_mul_choose, mul_assoc]
  have hdouble : (richCurves P C k).card * k.choose 7 ≤
      ∑ S ∈ P.powersetCard 7, (richCurvesThrough P C k S).card := by
    have hswap : ∑ S ∈ P.powersetCard 7, (richCurvesThrough P C k S).card =
        ∑ γ ∈ richCurves P C k, ((P.powersetCard 7).filter fun S ↦ ∀ q ∈ S, q ∈ γ).card :=
      (Finset.sum_congr rfl fun S _ ↦ by unfold richCurvesThrough; rw [Finset.card_filter]).trans
        (Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ (Finset.card_filter ..).symm))
    rw [hswap, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun γ hγ ↦ ?_
    have hfilt : ((P.powersetCard 7).filter fun S ↦ ∀ q ∈ S, q ∈ γ) =
        (P.filter (· ∈ γ)).powersetCard 7 := by
      ext S; simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_iff]
      exact ⟨fun ⟨⟨hSP, hcard⟩, hall⟩ ↦ ⟨fun q hq ↦ ⟨hSP hq, hall q hq⟩, hcard⟩,
        fun ⟨hsub, hcard⟩ ↦ ⟨⟨fun q hq ↦ (hsub hq).1, hcard⟩, fun q hq ↦ (hsub hq).2⟩⟩
    rw [hfilt, Finset.card_powersetCard]
    exact Nat.choose_le_choose 7 (mem_richCurves_iff.mp hγ).2.1
  have hnat : (richCurves P C k).card * k ^ 7 ≤
      (7 ^ 7 * Nat.factorial 7) * ∑ S ∈ P.powersetCard 7, (richCurvesThrough P C k S).card :=
    (Nat.mul_le_mul_left _ hpow_le).trans
      (by rw [← mul_assoc, mul_comm (richCurves P C k).card, mul_assoc]
          exact Nat.mul_le_mul_left _ hdouble)
  have hreal : ((richCurves P C k).card : ℝ) * (k : ℝ) ^ 7 ≤
      (7 ^ 7 * Nat.factorial 7 : ℝ) *
        ∑ S ∈ P.powersetCard 7, ((richCurvesThrough P C k S).card : ℝ) := by exact_mod_cast hnat
  have hk_pos : (0 : ℝ) < (k : ℝ) ^ 7 := pow_pos (Nat.cast_pos.mpr (by omega)) 7
  calc
    ((richCurves P C k).card : ℝ)
      = (((richCurves P C k).card : ℝ) * (k : ℝ) ^ 7) * (1 / (k : ℝ) ^ 7) := by
          field_simp [hk_pos.ne']
    _ ≤ ((7 ^ 7 * Nat.factorial 7 : ℝ) *
          ∑ S ∈ P.powersetCard 7, ((richCurvesThrough P C k S).card : ℝ)) * (1 / (k : ℝ) ^ 7) :=
          mul_le_mul_of_nonneg_right hreal (by positivity)
    _ = (7 ^ 7 * Nat.factorial 7 : ℝ) *
          ((1 / (k : ℝ) ^ 7) *
            ∑ S ∈ P.powersetCard 7, ((richCurvesThrough P C k S).card : ℝ)) := by ring

end RichCurvesAPI

/-- Existential-constant form of the `7`-tuple double-counting bound for `k`-rich curves
(`k ≥ 7`). -/
theorem exists_const_card_richCurves_le_sum_powersetCard_seven (F : Type*) [Field F] :
    ∃ c : ℝ, 0 < c ∧ ∀ (P : Finset (F × F)) (C : Finset (AffinePlaneCurve F)) {k : ℕ},
      7 ≤ k →
        ((richCurves P C k).card : ℝ) ≤
          c * ((1 / (k : ℝ) ^ 7) *
            ∑ S ∈ P.powersetCard 7, ((richCurvesThrough P C k S).card : ℝ)) :=
  ⟨(7 ^ 7 * Nat.factorial 7 : ℝ),
    mul_pos (by positivity) (Nat.cast_pos.mpr (Nat.factorial_pos 7)),
    fun P C _ hk ↦ card_richCurves_le_sum_powersetCard_seven P C hk⟩

end AffinePlaneCurve

end Papers.arxiv_2211_09465
