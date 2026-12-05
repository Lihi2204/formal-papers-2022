module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fiammetta Battaglia, Elisa Prato,
   "Generalized Laurent monomials in nonrational toric geometry", arXiv:2212.11104,
   https://arxiv.org/abs/2212.11104, DOI: https://doi.org/10.1090/conm/794/15927. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_11104.CanonicalAtlas
public import Papers.arxiv_2212_11104.DodecahedronPolytope

/-!
# The Regular Dodecahedron: Toric Quasifold, Atlas, Transitions, and Erratum 3

Section 3.5 toric quasifold atlas and generalized Laurent transitions for Battaglia–Prato
(`arXiv:2212.11104`), built on the regular dodecahedron fundamental triple `dodecaTriple`:

- **Toric quasifold `X_Δ`, Lie algebra `𝔫_ℂ`, and kernel `N_ℂ = exp(𝔫_ℂ)`**:
  explicit 3-equation characterization of the 9-dimensional subspace `𝔫_ℂ ⊂ ℂ¹²`, proof that
  `N_ℂ = exp(𝔫_ℂ)`, and explicit fixed-point representatives for all 20 maximal cones (with
  dedicated coordinate identities for `σ_1`, `σ_2`, and `σ_3`).
- **Three explicit canonical charts `V_{123}`, `V_{124}`, `V_{136}`**:
  index equivalences `dodecaEquiv123`, `dodecaEquiv124`, `dodecaEquiv136`; proof that all three
  local cone groups coincide with
  `{(e^{2πi φ(h+k)}, e^{2πi φ(h+l)}, e^{2πi φ(l+k)}) | h, k, l ∈ ℤ}`; explicit chart domains and
  chart maps.
- **Erratum 3**:
  disproof of the printed formula `V_{136} = {[z] ∈ X_Δ | z_i ≠ 0, i ≠ 2, 4, 5}` (0-based excluded
  indices `{1, 3, 4}`), showing that the fixed point of `σ_3` lies in the true chart domain
  `dodecaTriple.chartDomain (dodecaCone_mem_maximalCones 2)` but not in `literalV136`.
- **Two explicit generalized Laurent transitions**:
  `η_{124}⁻¹ ∘ η_{123}` across the edge-adjacent cones `σ_1, σ_2` and `η_{136}⁻¹ ∘ η_{124}` across
  the coplanar non-edge-adjacent cones `σ_2, σ_3`, in both arbitrary-logarithm and principal-branch
  (`chosenLog`) forms.

All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2212_11104.DodecahedronQuasifold`,
  `mem_complexLieAlg_dodecaTriple_iff`, `finrank_complexLieAlg_dodecaTriple`,
  `complexKernel_dodecaTriple_eq_expComplexLieAlg`, `dodeca_fixedPoint_injective`,
  `dodeca_fixedPoint_sigma1`, `dodeca_fixedPoint_sigma2`, `dodeca_fixedPoint_sigma3`.
- `Papers.arxiv_2212_11104.dodecaEquiv123`, `dodecaEquiv124`, `dodecaEquiv136`,
  `mem_localConeGroup_dodeca123_iff`, `mem_localConeGroup_dodeca124_iff`,
  `mem_localConeGroup_dodeca136_iff`, `dodeca_chartDomain123_eq`, `dodeca_chartMap123_apply`,
  `dodeca_chartDomain124_eq`, `dodeca_chartMap124_apply`, `dodeca_chartDomain136_eq`,
  `dodeca_chartMap136_apply`.
- `Papers.arxiv_2212_11104.literalV136`, `fixedPoint_sigma3_notMem_literalV136`,
  `fixedPoint_sigma3_mem_chartDomain`, `literalV136_ne_chartDomain_sigma3`.
- `Papers.arxiv_2212_11104.dodeca_mem_overlap_123_124`,
  `dodeca_chartTransition_123_to_124`, `dodeca_chartTransition_123_to_124_chosenLog`,
  `dodeca_mem_overlap_124_136`, `dodeca_chartTransition_124_to_136`,
  `dodeca_chartTransition_124_to_136_chosenLog`.

## Source correspondence

Compiled source: `laurent.tex` (`arXiv:2212.11104`),
Section 3.5 (lines 935–1073) and Table 1.

## Formalization Notes

- **Erratum 3** (`laurent.tex:1058`): the chart domain `V_{136}` is printed as
  `{[z] ∈ X_Δ | z_i ≠ 0, i ≠ 2, 4, 5}` instead of `{[z] ∈ X_Δ | z_i ≠ 0, i ≠ 1, 3, 6}` (0-based
  `{0, 2, 5}`). Formalized by `literalV136`, `fixedPoint_sigma3_notMem_literalV136`, and
  `literalV136_ne_chartDomain_sigma3`.
-/

public section

namespace Papers.arxiv_2212_11104

open Convex Convex.PolyhedralFan
open scoped RealInnerProductSpace

/-! ### 0. Arithmetic, Finite-Index, and Golden-Ratio Helpers -/

private lemma phi_inv_eq : Real.goldenRatio⁻¹ = Real.goldenRatio - 1 := by
  have h : Real.goldenRatio * (Real.goldenRatio - 1) = 1 := by
    linear_combination Real.goldenRatio_sq
  exact inv_eq_of_mul_eq_one_right h

private lemma phi_inv_pos : (0 : ℝ) < Real.goldenRatio⁻¹ :=
  inv_pos.mpr Real.goldenRatio_pos

private lemma phi_inv_sq : Real.goldenRatio⁻¹ ^ 2 = 2 - Real.goldenRatio := by
  rw [phi_inv_eq]
  linear_combination Real.goldenRatio_sq

private lemma phi_inv_complex_sq :
    ((Real.goldenRatio : ℂ)⁻¹) ^ 2 + (Real.goldenRatio : ℂ)⁻¹ = 1 := by
  have hreal : Real.goldenRatio⁻¹ ^ 2 + Real.goldenRatio⁻¹ = 1 := by
    linarith [phi_inv_eq, phi_inv_sq]
  exact_mod_cast hreal

private lemma vec3_zero {α : Type*} (a b c : α) : (![a, b, c] : Fin 3 → α) 0 = a := rfl
private lemma vec3_one {α : Type*} (a b c : α) : (![a, b, c] : Fin 3 → α) 1 = b := rfl
private lemma vec3_two {α : Type*} (a b c : α) : (![a, b, c] : Fin 3 → α) 2 = c := rfl

private lemma vec6_0 {α : Type*} (a0 a1 a2 a3 a4 a5 : α) :
    (![a0, a1, a2, a3, a4, a5] : Fin 6 → α) 0 = a0 := rfl
private lemma vec6_1 {α : Type*} (a0 a1 a2 a3 a4 a5 : α) :
    (![a0, a1, a2, a3, a4, a5] : Fin 6 → α) 1 = a1 := rfl
private lemma vec6_2 {α : Type*} (a0 a1 a2 a3 a4 a5 : α) :
    (![a0, a1, a2, a3, a4, a5] : Fin 6 → α) 2 = a2 := rfl
private lemma vec6_3 {α : Type*} (a0 a1 a2 a3 a4 a5 : α) :
    (![a0, a1, a2, a3, a4, a5] : Fin 6 → α) 3 = a3 := rfl
private lemma vec6_4 {α : Type*} (a0 a1 a2 a3 a4 a5 : α) :
    (![a0, a1, a2, a3, a4, a5] : Fin 6 → α) 4 = a4 := rfl
private lemma vec6_5 {α : Type*} (a0 a1 a2 a3 a4 a5 : α) :
    (![a0, a1, a2, a3, a4, a5] : Fin 6 → α) 5 = a5 := rfl

private lemma vec12_0 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : α) :
    (![a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11] : Fin 12 → α) 0 = a0 := rfl
private lemma vec12_1 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : α) :
    (![a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11] : Fin 12 → α) 1 = a1 := rfl
private lemma vec12_2 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : α) :
    (![a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11] : Fin 12 → α) 2 = a2 := rfl
private lemma vec12_3 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : α) :
    (![a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11] : Fin 12 → α) 3 = a3 := rfl
private lemma vec12_4 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : α) :
    (![a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11] : Fin 12 → α) 4 = a4 := rfl
private lemma vec12_5 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : α) :
    (![a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11] : Fin 12 → α) 5 = a5 := rfl
private lemma vec12_6 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : α) :
    (![a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11] : Fin 12 → α) 6 = a6 := rfl
private lemma vec12_7 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : α) :
    (![a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11] : Fin 12 → α) 7 = a7 := rfl
private lemma vec12_8 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : α) :
    (![a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11] : Fin 12 → α) 8 = a8 := rfl
private lemma vec12_9 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : α) :
    (![a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11] : Fin 12 → α) 9 = a9 := rfl
private lemma vec12_10 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : α) :
    (![a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11] : Fin 12 → α) 10 = a10 := rfl
private lemma vec12_11 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : α) :
    (![a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11] : Fin 12 → α) 11 = a11 := rfl

private lemma fin3_cases (j : Fin 3) : j = 0 ∨ j = 1 ∨ j = 2 := by
  revert j; decide

private lemma fin12_cases (j : Fin 12) :
    j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨
    j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 := by
  revert j; decide

private lemma sum_fin12 {α : Type*} [AddCommMonoid α] (f : Fin 12 → α) :
    ∑ j : Fin 12, f j =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  abel

private lemma sum_fin6 {α : Type*} [AddCommMonoid α] (f : Fin 6 → α) :
    ∑ j : Fin 6, f j = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  abel

private lemma realTorusExp_eq_iff_sub_int {ι : Type*} {x y : ι → ℝ} :
    realTorusExp x = realTorusExp y ↔ ∀ j, ∃ k : ℤ, x j - y j = k := by
  have h : realTorusExp x = realTorusExp y ↔ realTorusExp (x - y) = 1 := by
    rw [sub_eq_add_neg, realTorusExp_add, realTorusExp_neg, mul_inv_eq_one]
  rw [h, realTorusExp_eq_one_iff]; rfl

private lemma mem_icosahedralQuasilattice_iff_exists_int {v : EuclideanSpace ℝ (Fin 3)} :
    v ∈ icosahedralQuasilattice ↔
      ∃ m : Fin 6 → ℤ,
        (m 0 : ℝ) • icosaVec 0 + (m 1 : ℝ) • icosaVec 1 + (m 2 : ℝ) • icosaVec 2 +
        (m 3 : ℝ) • icosaVec 3 + (m 4 : ℝ) • icosaVec 4 + (m 5 : ℝ) • icosaVec 5 = v := by
  rw [icosahedralQuasilattice_def, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    rw [← hm, sum_fin6]
    simp only [Int.cast_smul_eq_zsmul ℝ]
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    rw [sum_fin6]
    simpa only [Int.cast_smul_eq_zsmul ℝ] using hm

/-! ### 1. Dodecahedron Toric Quasifold, Lie Algebra `𝔫_ℂ`, `N_ℂ = exp(𝔫_ℂ)`, and Fixed Points -/

/-- The complex toric quasifold `X_Δ` associated to the regular dodecahedron. -/
abbrev DodecahedronQuasifold : Type :=
  ToricQuasifold dodecaTriple

private lemma rayLinearMapComplex_dodecaTriple_eq (u : Fin 12 → ℂ) :
    dodecaTriple.rayLinearMapComplex u =
      (u 0 - u 6 - u 4 + u 10 - (Real.goldenRatio : ℂ)⁻¹ * (u 9 - u 3 + u 11 - u 5)) •
          ofRealVec (icosaVec 0) +
        (u 1 - u 7 - u 5 + u 11 - (Real.goldenRatio : ℂ)⁻¹ * (u 9 - u 3 + u 10 - u 4)) •
          ofRealVec (icosaVec 1) +
        (u 2 - u 8 - u 3 + u 9 - (Real.goldenRatio : ℂ)⁻¹ * (u 10 - u 4 + u 11 - u 5)) •
          ofRealVec (icosaVec 2) := by
  ext i
  rw [FundamentalTriple.rayLinearMapComplex_apply, Finset.sum_apply, sum_fin12]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ofRealVec_apply, dodecaTriple_rays,
    dodecaRays_zero, dodecaRays_one, dodecaRays_two, dodecaRays_three, dodecaRays_four,
    dodecaRays_five, dodecaRays_six, dodecaRays_seven, dodecaRays_eight, dodecaRays_nine,
    dodecaRays_ten, dodecaRays_eleven, icosaVec_three_eq, icosaVec_four_eq, icosaVec_five_eq,
    PiLp.neg_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  push_cast
  ring

private lemma icosaVec_012_complex_eq_zero_iff (a b c : ℂ) :
    a • ofRealVec (icosaVec 0) + b • ofRealVec (icosaVec 1) + c • ofRealVec (icosaVec 2) = 0 ↔
      a = 0 ∧ b = 0 ∧ c = 0 := by
  constructor
  · intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, ofRealVec_apply,
      icosaVec_zero, icosaVec_one, icosaVec_two, vec3_zero, vec3_one, vec3_two,
      Complex.ofReal_inv, Complex.ofReal_one, Complex.ofReal_zero, mul_one, mul_zero,
      add_zero, zero_add] at h0 h1 h2
    have hdet_real : (0 : ℝ) < Real.goldenRatio⁻¹ ^ 3 + 1 := by positivity [phi_inv_pos]
    have hdet : ((Real.goldenRatio : ℂ)⁻¹) ^ 3 + 1 ≠ 0 := by
      exact_mod_cast hdet_real.ne'
    have ha_mul : a * (((Real.goldenRatio : ℂ)⁻¹) ^ 3 + 1) = 0 := by
      linear_combination ((Real.goldenRatio : ℂ)⁻¹) ^ 2 * h0 + h1 -
        (Real.goldenRatio : ℂ)⁻¹ * h2
    have ha : a = 0 := (mul_eq_zero.mp ha_mul).resolve_right hdet
    have hc : c = 0 := by linear_combination h0 - (Real.goldenRatio : ℂ)⁻¹ * ha
    have hb : b = 0 := by linear_combination h2 - (Real.goldenRatio : ℂ)⁻¹ * hc
    exact ⟨ha, hb, hc⟩
  · rintro ⟨rfl, rfl, rfl⟩
    simp

/-- Explicit linear equations defining the complex Lie algebra `𝔫_ℂ ⊆ ℂ¹²` of the regular
dodecahedron toric quasifold. -/
theorem mem_complexLieAlg_dodecaTriple_iff {u : Fin 12 → ℂ} :
    u ∈ dodecaTriple.complexLieAlg ↔
      u 0 = u 6 + u 4 - u 10 + (Real.goldenRatio : ℂ)⁻¹ * (u 9 - u 3 + u 11 - u 5) ∧
      u 1 = u 7 + u 5 - u 11 + (Real.goldenRatio : ℂ)⁻¹ * (u 9 - u 3 + u 10 - u 4) ∧
      u 2 = u 8 + u 3 - u 9 + (Real.goldenRatio : ℂ)⁻¹ * (u 10 - u 4 + u 11 - u 5) := by
  rw [FundamentalTriple.mem_complexLieAlg_iff, rayLinearMapComplex_dodecaTriple_eq,
    icosaVec_012_complex_eq_zero_iff]
  constructor
  · rintro ⟨h0, h1, h2⟩
    exact ⟨by linear_combination h0, by linear_combination h1, by linear_combination h2⟩
  · rintro ⟨h0, h1, h2⟩
    exact ⟨by linear_combination h0, by linear_combination h1, by linear_combination h2⟩

/-- The complex Lie algebra `𝔫_ℂ` of the dodecahedron toric quasifold has complex dimension `9`. -/
theorem finrank_complexLieAlg_dodecaTriple :
    Module.finrank ℂ dodecaTriple.complexLieAlg = 9 := by
  simpa using dodecaTriple.finrank_complexLieAlg

/-- Because the 12 dodecahedron rays generate the simple icosahedral quasilattice over `ℤ`, the
kernel `N_ℂ` coincides with `exp(𝔫_ℂ)`. -/
theorem complexKernel_dodecaTriple_eq_expComplexLieAlg :
    dodecaTriple.complexKernel = dodecaTriple.expComplexLieAlg :=
  dodecaTriple.complexKernel_eq_expComplexLieAlg_of_span_rays (by
    rw [dodecaTriple_quasilattice, dodecaTriple_rays]
    exact icosahedralQuasilattice_eq_span_dodecaRays)

/-- Every vector in `ℂ¹²` whose coordinates outside `dodecaTableIndexSet i` are nonzero lies in
`dodecaTriple.openFanSet`. -/
theorem mem_openFanSet_dodecaTriple_of_tableIndexSet (i : Fin 20) {z : Fin 12 → ℂ}
    (hz : ∀ j : Fin 12, j ∉ dodecaTableIndexSet i → z j ≠ 0) :
    z ∈ dodecaTriple.openFanSet :=
  dodecaTriple.openConeSet_subset_openFanSet (dodecaCone_mem_maximalCones i)
    (dodecaTriple.mem_openConeSet_iff.mpr fun j hj ↦
      hz j (by rwa [dodecaTriple_indexSet_dodecaCone i] at hj))

/-- The 20 fixed points `dodecaTriple.fixedPoint (dodecaCone_mem_maximalCones i)` are pairwise
distinct. -/
theorem dodeca_fixedPoint_injective :
    Function.Injective (fun i : Fin 20 ↦ dodecaTriple.fixedPoint (dodecaCone_mem_maximalCones i)) :=
  fun _ _ h ↦ dodecaCone_injective ((dodecaTriple.fixedPoint_eq_iff _ _).mp h)

/-- Every fixed point of the complex quasitorus action on `X_Δ` is one of the 20 fixed points
associated to the maximal cones `dodecaCone i`. -/
theorem dodeca_isFixedPoint_iff {x : DodecahedronQuasifold} :
    (∀ t : Multiplicative (ComplexQuasitorus dodecaTriple.quasilattice), t • x = x) ↔
      ∃ i : Fin 20, x = dodecaTriple.fixedPoint (dodecaCone_mem_maximalCones i) := by
  rw [dodecaTriple.isFixedPoint_iff]
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    obtain ⟨i, rfl⟩ := mem_maximalCones_dodecaTriple_iff.mp hσ
    exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨dodecaCone i, dodecaCone_mem_maximalCones i, rfl⟩

/-- Coordinate formula for the canonical fixed-point representative of the `i`-th maximal cone. -/
theorem dodeca_fixedPoint_rep_apply (i : Fin 20) (j : Fin 12) :
    (dodecaTriple.coneOrbitRep (mem_maximalCones_iff.mp (dodecaCone_mem_maximalCones i)).1 :
      Fin 12 → ℂ) j = if j ∈ dodecaTableIndexSet i then 0 else 1 := by
  rw [FundamentalTriple.coneOrbitRep_coe_apply, dodecaTriple_indexSet_dodecaCone i]

/-- Explicit fixed-point representative for `σ_1`:
`[0 : 0 : 0 : 1 : 1 : 1 : 1 : 1 : 1 : 1 : 1 : 1]`. -/
theorem dodeca_fixedPoint_sigma1 :
    dodecaTriple.fixedPoint (dodecaCone_mem_maximalCones 0) =
      dodecaTriple.toricMk
        ⟨![0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1],
          mem_openFanSet_dodecaTriple_of_tableIndexSet 0 fun j hj ↦ by
            rcases fin12_cases j with
              rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [dodecaTableIndexSet_zero] at hj ⊢⟩ := by
  rw [FundamentalTriple.fixedPoint_def]
  congr 1; apply Subtype.ext; ext j
  change (dodecaTriple.coneOrbitRep _ : Fin 12 → ℂ) j =
    (![0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1] : Fin 12 → ℂ) j
  rw [dodeca_fixedPoint_rep_apply 0 j, dodecaTableIndexSet_zero]
  rcases fin12_cases j with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp

/-- Explicit fixed-point representative for `σ_2`:
`[0 : 0 : 1 : 0 : 1 : 1 : 1 : 1 : 1 : 1 : 1 : 1]`. -/
theorem dodeca_fixedPoint_sigma2 :
    dodecaTriple.fixedPoint (dodecaCone_mem_maximalCones 1) =
      dodecaTriple.toricMk
        ⟨![0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1],
          mem_openFanSet_dodecaTriple_of_tableIndexSet 1 fun j hj ↦ by
            rcases fin12_cases j with
              rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [dodecaTableIndexSet_one] at hj ⊢⟩ := by
  rw [FundamentalTriple.fixedPoint_def]
  congr 1; apply Subtype.ext; ext j
  change (dodecaTriple.coneOrbitRep _ : Fin 12 → ℂ) j =
    (![0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1] : Fin 12 → ℂ) j
  rw [dodeca_fixedPoint_rep_apply 1 j, dodecaTableIndexSet_one]
  rcases fin12_cases j with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp

/-- Explicit fixed-point representative for `σ_3`:
`[0 : 1 : 0 : 1 : 1 : 0 : 1 : 1 : 1 : 1 : 1 : 1]`. -/
theorem dodeca_fixedPoint_sigma3 :
    dodecaTriple.fixedPoint (dodecaCone_mem_maximalCones 2) =
      dodecaTriple.toricMk
        ⟨![0, 1, 0, 1, 1, 0, 1, 1, 1, 1, 1, 1],
          mem_openFanSet_dodecaTriple_of_tableIndexSet 2 fun j hj ↦ by
            rcases fin12_cases j with
              rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [dodecaTableIndexSet_two] at hj ⊢⟩ := by
  rw [FundamentalTriple.fixedPoint_def]
  congr 1; apply Subtype.ext; ext j
  change (dodecaTriple.coneOrbitRep _ : Fin 12 → ℂ) j =
    (![0, 1, 0, 1, 1, 0, 1, 1, 1, 1, 1, 1] : Fin 12 → ℂ) j
  rw [dodeca_fixedPoint_rep_apply 2 j, dodecaTableIndexSet_two]
  rcases fin12_cases j with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp

/-! ### 2. Index Equivalences, Local Cone Groups, and Charts `V_{123}`, `V_{124}`, `V_{136}` -/

/-- The active index sets of `σ_1` and `σ_2` share two indices `{0, 1}` (edge-adjacent vertices). -/
theorem dodecaCone_zero_inter_one :
    dodecaTriple.indexSet (dodecaCone 0) ∩ dodecaTriple.indexSet (dodecaCone 1) = {0, 1} := by
  rw [dodecaTriple_indexSet_dodecaCone 0, dodecaTriple_indexSet_dodecaCone 1,
    dodecaTableIndexSet_zero, dodecaTableIndexSet_one]
  decide

/-- The active index sets of `σ_2` and `σ_3` share one index `{0}` (coplanar, non-edge-adjacent
vertices). -/
theorem dodecaCone_one_inter_two :
    dodecaTriple.indexSet (dodecaCone 1) ∩ dodecaTriple.indexSet (dodecaCone 2) = {0} := by
  rw [dodecaTriple_indexSet_dodecaCone 1, dodecaTriple_indexSet_dodecaCone 2,
    dodecaTableIndexSet_one, dodecaTableIndexSet_two]
  decide

/-- Ordered index equivalence `Fin 3 ≃ I_{σ_1}` sending `0 ↦ 0, 1 ↦ 1, 2 ↦ 2`. -/
noncomputable def dodecaEquiv123 : Fin 3 ≃ dodecaTriple.indexSet (dodecaCone 0) where
  toFun := ![⟨0, by rw [dodecaTriple_indexSet_dodecaCone 0, dodecaTableIndexSet_zero]; decide⟩,
             ⟨1, by rw [dodecaTriple_indexSet_dodecaCone 0, dodecaTableIndexSet_zero]; decide⟩,
             ⟨2, by rw [dodecaTriple_indexSet_dodecaCone 0, dodecaTableIndexSet_zero]; decide⟩]
  invFun := fun i ↦ if i.1 = 0 then 0 else if i.1 = 1 then 1 else 2
  left_inv := fun k ↦ by fin_cases k <;> simp [vec3_two]
  right_inv := fun ⟨j, hj⟩ ↦ by
    rw [dodecaTriple_indexSet_dodecaCone 0, dodecaTableIndexSet_zero] at hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl <;> simp [vec3_two]

/-- Ordered index equivalence `Fin 3 ≃ I_{σ_2}` sending `0 ↦ 0, 1 ↦ 1, 2 ↦ 3`. -/
noncomputable def dodecaEquiv124 : Fin 3 ≃ dodecaTriple.indexSet (dodecaCone 1) where
  toFun := ![⟨0, by rw [dodecaTriple_indexSet_dodecaCone 1, dodecaTableIndexSet_one]; decide⟩,
             ⟨1, by rw [dodecaTriple_indexSet_dodecaCone 1, dodecaTableIndexSet_one]; decide⟩,
             ⟨3, by rw [dodecaTriple_indexSet_dodecaCone 1, dodecaTableIndexSet_one]; decide⟩]
  invFun := fun i ↦ if i.1 = 0 then 0 else if i.1 = 1 then 1 else 2
  left_inv := fun k ↦ by fin_cases k <;> simp [vec3_two]
  right_inv := fun ⟨j, hj⟩ ↦ by
    rw [dodecaTriple_indexSet_dodecaCone 1, dodecaTableIndexSet_one] at hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl <;> simp [vec3_two]

/-- Ordered index equivalence `Fin 3 ≃ I_{σ_3}` sending `0 ↦ 0, 1 ↦ 2, 2 ↦ 5`. -/
noncomputable def dodecaEquiv136 : Fin 3 ≃ dodecaTriple.indexSet (dodecaCone 2) where
  toFun := ![⟨0, by rw [dodecaTriple_indexSet_dodecaCone 2, dodecaTableIndexSet_two]; decide⟩,
             ⟨2, by rw [dodecaTriple_indexSet_dodecaCone 2, dodecaTableIndexSet_two]; decide⟩,
             ⟨5, by rw [dodecaTriple_indexSet_dodecaCone 2, dodecaTableIndexSet_two]; decide⟩]
  invFun := fun i ↦ if i.1 = 0 then 0 else if i.1 = 2 then 1 else 2
  left_inv := fun k ↦ by fin_cases k <;> simp [vec3_two]
  right_inv := fun ⟨j, hj⟩ ↦ by
    rw [dodecaTriple_indexSet_dodecaCone 2, dodecaTableIndexSet_two] at hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl <;> simp [vec3_two]

/-- First coordinate of `dodecaEquiv123`. -/
@[simp] theorem dodecaEquiv123_zero : (dodecaEquiv123 0).1 = 0 := by rfl

/-- Second coordinate of `dodecaEquiv123`. -/
@[simp] theorem dodecaEquiv123_one : (dodecaEquiv123 1).1 = 1 := by rfl

/-- Third coordinate of `dodecaEquiv123`. -/
@[simp] theorem dodecaEquiv123_two : (dodecaEquiv123 2).1 = 2 := by rfl

/-- First coordinate of `dodecaEquiv124`. -/
@[simp] theorem dodecaEquiv124_zero : (dodecaEquiv124 0).1 = 0 := by rfl

/-- Second coordinate of `dodecaEquiv124`. -/
@[simp] theorem dodecaEquiv124_one : (dodecaEquiv124 1).1 = 1 := by rfl

/-- Third coordinate of `dodecaEquiv124`. -/
@[simp] theorem dodecaEquiv124_two : (dodecaEquiv124 2).1 = 3 := by rfl

/-- First coordinate of `dodecaEquiv136`. -/
@[simp] theorem dodecaEquiv136_zero : (dodecaEquiv136 0).1 = 0 := by rfl

/-- Second coordinate of `dodecaEquiv136`. -/
@[simp] theorem dodecaEquiv136_one : (dodecaEquiv136 1).1 = 2 := by rfl

/-- Third coordinate of `dodecaEquiv136`. -/
@[simp] theorem dodecaEquiv136_two : (dodecaEquiv136 2).1 = 5 := by rfl

private lemma piRestricted_dodeca123 (x : Fin 3 → ℝ) :
    dodecaTriple.piRestricted (dodecaCone_mem_maximalCones 0) (x ∘ dodecaEquiv123.symm) =
      x 0 • icosaVec 0 + x 1 • icosaVec 1 + x 2 • icosaVec 2 := by
  rw [FundamentalTriple.piRestricted_apply]
  have hsum :
      (∑ i : dodecaTriple.indexSet (dodecaCone 0),
        (x ∘ dodecaEquiv123.symm) i • dodecaTriple.rays i.1) =
      ∑ k : Fin 3, x k • dodecaRays (dodecaEquiv123 k).1 :=
    Fintype.sum_equiv dodecaEquiv123.symm _ _ fun i ↦ by simp
  rw [hsum, Fin.sum_univ_three]
  simp

private lemma piRestricted_dodeca124 (x : Fin 3 → ℝ) :
    dodecaTriple.piRestricted (dodecaCone_mem_maximalCones 1) (x ∘ dodecaEquiv124.symm) =
      x 0 • icosaVec 0 + x 1 • icosaVec 1 + x 2 • icosaVec 3 := by
  rw [FundamentalTriple.piRestricted_apply]
  have hsum :
      (∑ i : dodecaTriple.indexSet (dodecaCone 1),
        (x ∘ dodecaEquiv124.symm) i • dodecaTriple.rays i.1) =
      ∑ k : Fin 3, x k • dodecaRays (dodecaEquiv124 k).1 :=
    Fintype.sum_equiv dodecaEquiv124.symm _ _ fun i ↦ by simp
  rw [hsum, Fin.sum_univ_three]
  simp

private lemma piRestricted_dodeca136 (x : Fin 3 → ℝ) :
    dodecaTriple.piRestricted (dodecaCone_mem_maximalCones 2) (x ∘ dodecaEquiv136.symm) =
      x 0 • icosaVec 0 + x 1 • icosaVec 2 + x 2 • icosaVec 5 := by
  rw [FundamentalTriple.piRestricted_apply]
  have hsum :
      (∑ i : dodecaTriple.indexSet (dodecaCone 2),
        (x ∘ dodecaEquiv136.symm) i • dodecaTriple.rays i.1) =
      ∑ k : Fin 3, x k • dodecaRays (dodecaEquiv136 k).1 :=
    Fintype.sum_equiv dodecaEquiv136.symm _ _ fun i ↦ by simp
  rw [hsum, Fin.sum_univ_three]
  simp

private lemma eq_of_piRestricted_eq {σ : PointedCone ℝ (EuclideanSpace ℝ (Fin 3))}
    (hσ : σ ∈ maximalCones dodecaTriple.fan) (e : Fin 3 ≃ dodecaTriple.indexSet σ)
    {x y : Fin 3 → ℝ}
    (h : dodecaTriple.piRestricted hσ (x ∘ e.symm) =
      dodecaTriple.piRestricted hσ (y ∘ e.symm)) :
    x = y := by
  have hinj := (dodecaTriple.piRestricted hσ).injective h
  funext k
  simpa using congrFun hinj (e k)

private lemma realTorusExp_phi_inv_eq_phi (a₀ a₁ a₂ h k l : ℤ) :
    realTorusExp
        ![(a₀ : ℝ) + Real.goldenRatio⁻¹ * ((h : ℝ) + (k : ℝ)),
          (a₁ : ℝ) + Real.goldenRatio⁻¹ * ((h : ℝ) + (l : ℝ)),
          (a₂ : ℝ) + Real.goldenRatio⁻¹ * ((l : ℝ) + (k : ℝ))] =
      realTorusExp
        ![Real.goldenRatio * ((h : ℝ) + (k : ℝ)),
          Real.goldenRatio * ((h : ℝ) + (l : ℝ)),
          Real.goldenRatio * ((l : ℝ) + (k : ℝ))] := by
  refine realTorusExp_eq_iff_sub_int.mpr fun j ↦ ?_
  match j with
  | 0 => refine ⟨a₀ - h - k, ?_⟩; simp only [vec3_zero, Int.cast_sub]; rw [phi_inv_eq]; ring
  | 1 => refine ⟨a₁ - h - l, ?_⟩; simp only [vec3_one, Int.cast_sub]; rw [phi_inv_eq]; ring
  | 2 => refine ⟨a₂ - l - k, ?_⟩; simp only [vec3_two, Int.cast_sub]; rw [phi_inv_eq]; ring

/-- Explicit description of the local cone group `Γ_{123}`:
`Γ_{123} = {(e^{2πi φ(h+k)}, e^{2πi φ(h+l)}, e^{2πi φ(l+k)}) | h, k, l ∈ ℤ}`. -/
theorem mem_localConeGroup_dodeca123_iff {u : (Fin 3 → ℂ)ˣ} :
    u ∈ dodecaTriple.reindexLocalConeGroup (dodecaCone_mem_maximalCones 0) dodecaEquiv123 ↔
      ∃ h k l : ℤ,
        u = realTorusExp
          ![Real.goldenRatio * ((h : ℝ) + (k : ℝ)),
            Real.goldenRatio * ((h : ℝ) + (l : ℝ)),
            Real.goldenRatio * ((l : ℝ) + (k : ℝ))] := by
  rw [FundamentalTriple.mem_reindexLocalConeGroup_iff]
  constructor
  · rintro ⟨x, hxq, rfl⟩
    rw [dodecaTriple_quasilattice, mem_icosahedralQuasilattice_iff_exists_int] at hxq
    obtain ⟨m, hm⟩ := hxq
    have hxy : x =
        ![((m 0 - m 4 : ℤ) : ℝ) + Real.goldenRatio⁻¹ * ((m 3 : ℝ) + (m 5 : ℝ)),
          ((m 1 - m 5 : ℤ) : ℝ) + Real.goldenRatio⁻¹ * ((m 3 : ℝ) + (m 4 : ℝ)),
          ((m 2 - m 3 : ℤ) : ℝ) + Real.goldenRatio⁻¹ * ((m 4 : ℝ) + (m 5 : ℝ))] := by
      refine eq_of_piRestricted_eq (dodecaCone_mem_maximalCones 0) dodecaEquiv123 ?_
      rw [← hm, piRestricted_dodeca123]
      simp only [vec3_zero, vec3_one, vec3_two, Int.cast_sub, icosaVec_three_eq, icosaVec_four_eq,
        icosaVec_five_eq]
      module
    rw [hxy]
    exact ⟨m 3, m 5, m 4, realTorusExp_phi_inv_eq_phi (m 0 - m 4) (m 1 - m 5) (m 2 - m 3)
      (m 3) (m 5) (m 4)⟩
  · rintro ⟨h, k, l, rfl⟩
    refine ⟨_, ?_, rfl⟩
    rw [dodecaTriple_quasilattice, mem_icosahedralQuasilattice_iff_exists_int,
      piRestricted_dodeca123]
    let v : Fin 6 → ℤ := ![h + k + l, h + k + l, h + k + l, h, l, k]
    refine ⟨v, ?_⟩
    have hv0 : v 0 = h + k + l := rfl
    have hv1 : v 1 = h + k + l := rfl
    have hv2 : v 2 = h + k + l := rfl
    have hv3 : v 3 = h := rfl
    have hv4 : v 4 = l := rfl
    have hv5 : v 5 = k := rfl
    simp only [hv0, hv1, hv2, hv3, hv4, hv5, vec3_zero, vec3_one, vec3_two,
      Int.cast_add, icosaVec_three_eq, icosaVec_four_eq, icosaVec_five_eq]
    rw [phi_inv_eq]
    module

/-- Explicit description of the local cone group `Γ_{124}`:
`Γ_{124} = {(e^{2πi φ(h+k)}, e^{2πi φ(h+l)}, e^{2πi φ(l+k)}) | h, k, l ∈ ℤ}`. -/
theorem mem_localConeGroup_dodeca124_iff {u : (Fin 3 → ℂ)ˣ} :
    u ∈ dodecaTriple.reindexLocalConeGroup (dodecaCone_mem_maximalCones 1) dodecaEquiv124 ↔
      ∃ h k l : ℤ,
        u = realTorusExp
          ![Real.goldenRatio * ((h : ℝ) + (k : ℝ)),
            Real.goldenRatio * ((h : ℝ) + (l : ℝ)),
            Real.goldenRatio * ((l : ℝ) + (k : ℝ))] := by
  rw [FundamentalTriple.mem_reindexLocalConeGroup_iff]
  constructor
  · rintro ⟨x, hxq, rfl⟩
    rw [dodecaTriple_quasilattice, mem_icosahedralQuasilattice_iff_exists_int] at hxq
    obtain ⟨m, hm⟩ := hxq
    have hxy : x =
        ![((m 0 + m 5 : ℤ) : ℝ) + Real.goldenRatio⁻¹ * (((m 2 : ℤ) : ℝ) + ((-m 4 : ℤ) : ℝ)),
          ((m 1 + m 4 : ℤ) : ℝ) + Real.goldenRatio⁻¹ * (((m 2 : ℤ) : ℝ) + ((-m 5 : ℤ) : ℝ)),
          ((m 3 - m 2 : ℤ) : ℝ) + Real.goldenRatio⁻¹ * (((-m 5 : ℤ) : ℝ) + ((-m 4 : ℤ) : ℝ))] := by
      refine eq_of_piRestricted_eq (dodecaCone_mem_maximalCones 1) dodecaEquiv124 ?_
      rw [← hm, piRestricted_dodeca124]
      simp only [vec3_zero, vec3_one, vec3_two, Int.cast_add, Int.cast_sub, Int.cast_neg,
        icosaVec_two_eq_013, icosaVec_four_eq_013, icosaVec_five_eq_013]
      module
    rw [hxy]
    exact ⟨m 2, -m 4, -m 5, realTorusExp_phi_inv_eq_phi (m 0 + m 5) (m 1 + m 4) (m 3 - m 2)
      (m 2) (-m 4) (-m 5)⟩
  · rintro ⟨h, k, l, rfl⟩
    refine ⟨_, ?_, rfl⟩
    rw [dodecaTriple_quasilattice, mem_icosahedralQuasilattice_iff_exists_int,
      piRestricted_dodeca124]
    let v : Fin 6 → ℤ := ![h + k + l, h + k + l, h, h + k + l, -k, -l]
    refine ⟨v, ?_⟩
    have hv0 : v 0 = h + k + l := rfl
    have hv1 : v 1 = h + k + l := rfl
    have hv2 : v 2 = h := rfl
    have hv3 : v 3 = h + k + l := rfl
    have hv4 : v 4 = -k := rfl
    have hv5 : v 5 = -l := rfl
    simp only [hv0, hv1, hv2, hv3, hv4, hv5, vec3_zero, vec3_one, vec3_two,
      Int.cast_add, Int.cast_neg, icosaVec_two_eq_013, icosaVec_four_eq_013,
      icosaVec_five_eq_013]
    rw [phi_inv_eq]
    module

/-- Explicit description of the local cone group `Γ_{136}`:
`Γ_{136} = {(e^{2πi φ(h+k)}, e^{2πi φ(h+l)}, e^{2πi φ(l+k)}) | h, k, l ∈ ℤ}`. -/
theorem mem_localConeGroup_dodeca136_iff {u : (Fin 3 → ℂ)ˣ} :
    u ∈ dodecaTriple.reindexLocalConeGroup (dodecaCone_mem_maximalCones 2) dodecaEquiv136 ↔
      ∃ h k l : ℤ,
        u = realTorusExp
          ![Real.goldenRatio * ((h : ℝ) + (k : ℝ)),
            Real.goldenRatio * ((h : ℝ) + (l : ℝ)),
            Real.goldenRatio * ((l : ℝ) + (k : ℝ))] := by
  rw [FundamentalTriple.mem_reindexLocalConeGroup_iff]
  constructor
  · rintro ⟨x, hxq, rfl⟩
    rw [dodecaTriple_quasilattice, mem_icosahedralQuasilattice_iff_exists_int] at hxq
    obtain ⟨m, hm⟩ := hxq
    have hxy : x =
        ![((m 0 + m 3 : ℤ) : ℝ) + Real.goldenRatio⁻¹ * (((m 1 : ℤ) : ℝ) + ((-m 4 : ℤ) : ℝ)),
          ((m 2 + m 4 : ℤ) : ℝ) + Real.goldenRatio⁻¹ * (((m 1 : ℤ) : ℝ) + ((-m 3 : ℤ) : ℝ)),
          ((m 5 - m 1 : ℤ) : ℝ) + Real.goldenRatio⁻¹ * (((-m 3 : ℤ) : ℝ) + ((-m 4 : ℤ) : ℝ))] := by
      refine eq_of_piRestricted_eq (dodecaCone_mem_maximalCones 2) dodecaEquiv136 ?_
      rw [← hm, piRestricted_dodeca136]
      simp only [vec3_zero, vec3_one, vec3_two, Int.cast_add, Int.cast_sub, Int.cast_neg,
        icosaVec_one_eq_025, icosaVec_three_eq_025, icosaVec_four_eq_025]
      module
    rw [hxy]
    exact ⟨m 1, -m 4, -m 3, realTorusExp_phi_inv_eq_phi (m 0 + m 3) (m 2 + m 4) (m 5 - m 1)
      (m 1) (-m 4) (-m 3)⟩
  · rintro ⟨h, k, l, rfl⟩
    refine ⟨_, ?_, rfl⟩
    rw [dodecaTriple_quasilattice, mem_icosahedralQuasilattice_iff_exists_int,
      piRestricted_dodeca136]
    let v : Fin 6 → ℤ := ![h + k + l, h, h + k + l, -l, -k, h + k + l]
    refine ⟨v, ?_⟩
    have hv0 : v 0 = h + k + l := rfl
    have hv1 : v 1 = h := rfl
    have hv2 : v 2 = h + k + l := rfl
    have hv3 : v 3 = -l := rfl
    have hv4 : v 4 = -k := rfl
    have hv5 : v 5 = h + k + l := rfl
    simp only [hv0, hv1, hv2, hv3, hv4, hv5, vec3_zero, vec3_one, vec3_two,
      Int.cast_add, Int.cast_neg, icosaVec_one_eq_025, icosaVec_three_eq_025,
      icosaVec_four_eq_025]
    rw [phi_inv_eq]
    module

/-- The reindexed local cone groups `Γ_{123}` and `Γ_{124}` coincide as subgroups of `(ℂ*)³`. -/
theorem localConeGroup_dodeca123_eq_124 :
    dodecaTriple.reindexLocalConeGroup (dodecaCone_mem_maximalCones 0) dodecaEquiv123 =
      dodecaTriple.reindexLocalConeGroup (dodecaCone_mem_maximalCones 1) dodecaEquiv124 := by
  ext u
  rw [mem_localConeGroup_dodeca123_iff, mem_localConeGroup_dodeca124_iff]

/-- The reindexed local cone groups `Γ_{123}` and `Γ_{136}` coincide as subgroups of `(ℂ*)³`. -/
theorem localConeGroup_dodeca123_eq_136 :
    dodecaTriple.reindexLocalConeGroup (dodecaCone_mem_maximalCones 0) dodecaEquiv123 =
      dodecaTriple.reindexLocalConeGroup (dodecaCone_mem_maximalCones 2) dodecaEquiv136 := by
  ext u
  rw [mem_localConeGroup_dodeca123_iff, mem_localConeGroup_dodeca136_iff]

/-- Explicit chart domain `V_{123} = {[z] ∈ X_Δ | z_i ≠ 0 for i ∉ {0, 1, 2}}`. -/
theorem dodeca_chartDomain123_eq :
    dodecaTriple.chartDomain (dodecaCone_mem_maximalCones 0) =
      dodecaTriple.toricMk ''
        {z : dodecaTriple.openFanSet |
          ∀ i : Fin 12, i ∉ ({0, 1, 2} : Finset (Fin 12)) → (z : Fin 12 → ℂ) i ≠ 0} := by
  rw [FundamentalTriple.chartDomain_def]
  congr 1; ext z
  simp only [Set.mem_ofPred_eq, FundamentalTriple.mem_openConeSet_iff,
    dodecaTriple_indexSet_dodecaCone 0, dodecaTableIndexSet_zero]

/-- Explicit chart map `η_{123}([z_1 : z_2 : z_3]) = [z_1 : z_2 : z_3 : 1 : ⋯ : 1]`. -/
theorem dodeca_chartMap123_apply (z₁ z₂ z₃ : ℂ) :
    dodecaTriple.chartMap (dodecaCone_mem_maximalCones 0) dodecaEquiv123
        (localQuasifoldMk _ ![z₁, z₂, z₃]) =
      dodecaTriple.toricMk
        ⟨![z₁, z₂, z₃, 1, 1, 1, 1, 1, 1, 1, 1, 1],
          mem_openFanSet_dodecaTriple_of_tableIndexSet 0 fun j hj ↦ by
            rcases fin12_cases j with
              rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [dodecaTableIndexSet_zero] at hj ⊢⟩ := by
  rw [FundamentalTriple.chartMap_mk]
  congr 1; apply Subtype.ext; ext j
  rcases fin12_cases j with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simpa using dodecaTriple.chartLift_coe_equiv (dodecaCone_mem_maximalCones 0)
      dodecaEquiv123 ![z₁, z₂, z₃] 0
  · simpa using dodecaTriple.chartLift_coe_equiv (dodecaCone_mem_maximalCones 0)
      dodecaEquiv123 ![z₁, z₂, z₃] 1
  · simpa [vec3_two] using dodecaTriple.chartLift_coe_equiv (dodecaCone_mem_maximalCones 0)
      dodecaEquiv123 ![z₁, z₂, z₃] 2
  all_goals
    exact dodecaTriple.chartLift_coe_of_notMem (dodecaCone_mem_maximalCones 0) dodecaEquiv123 _
      (by rw [dodecaTriple_indexSet_dodecaCone 0, dodecaTableIndexSet_zero]; decide)

/-- Explicit chart domain `V_{124} = {[z] ∈ X_Δ | z_i ≠ 0 for i ∉ {0, 1, 3}}`. -/
theorem dodeca_chartDomain124_eq :
    dodecaTriple.chartDomain (dodecaCone_mem_maximalCones 1) =
      dodecaTriple.toricMk ''
        {z : dodecaTriple.openFanSet |
          ∀ i : Fin 12, i ∉ ({0, 1, 3} : Finset (Fin 12)) → (z : Fin 12 → ℂ) i ≠ 0} := by
  rw [FundamentalTriple.chartDomain_def]
  congr 1; ext z
  simp only [Set.mem_ofPred_eq, FundamentalTriple.mem_openConeSet_iff,
    dodecaTriple_indexSet_dodecaCone 1, dodecaTableIndexSet_one]

/-- Explicit chart map `η_{124}([w_1 : w_2 : w_4]) = [w_1 : w_2 : 1 : w_4 : 1 : ⋯ : 1]`. -/
theorem dodeca_chartMap124_apply (w₁ w₂ w₄ : ℂ) :
    dodecaTriple.chartMap (dodecaCone_mem_maximalCones 1) dodecaEquiv124
        (localQuasifoldMk _ ![w₁, w₂, w₄]) =
      dodecaTriple.toricMk
        ⟨![w₁, w₂, 1, w₄, 1, 1, 1, 1, 1, 1, 1, 1],
          mem_openFanSet_dodecaTriple_of_tableIndexSet 1 fun j hj ↦ by
            rcases fin12_cases j with
              rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [dodecaTableIndexSet_one] at hj ⊢⟩ := by
  rw [FundamentalTriple.chartMap_mk]
  congr 1; apply Subtype.ext; ext j
  rcases fin12_cases j with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simpa using dodecaTriple.chartLift_coe_equiv (dodecaCone_mem_maximalCones 1)
      dodecaEquiv124 ![w₁, w₂, w₄] 0
  · simpa using dodecaTriple.chartLift_coe_equiv (dodecaCone_mem_maximalCones 1)
      dodecaEquiv124 ![w₁, w₂, w₄] 1
  · exact dodecaTriple.chartLift_coe_of_notMem (dodecaCone_mem_maximalCones 1) dodecaEquiv124 _
      (by rw [dodecaTriple_indexSet_dodecaCone 1, dodecaTableIndexSet_one]; decide)
  · simpa [vec3_two] using dodecaTriple.chartLift_coe_equiv (dodecaCone_mem_maximalCones 1)
      dodecaEquiv124 ![w₁, w₂, w₄] 2
  all_goals
    exact dodecaTriple.chartLift_coe_of_notMem (dodecaCone_mem_maximalCones 1) dodecaEquiv124 _
      (by rw [dodecaTriple_indexSet_dodecaCone 1, dodecaTableIndexSet_one]; decide)

/-- Explicit chart domain `V_{136} = {[z] ∈ X_Δ | z_i ≠ 0 for i ∉ {0, 2, 5}}`. -/
theorem dodeca_chartDomain136_eq :
    dodecaTriple.chartDomain (dodecaCone_mem_maximalCones 2) =
      dodecaTriple.toricMk ''
        {z : dodecaTriple.openFanSet |
          ∀ i : Fin 12, i ∉ ({0, 2, 5} : Finset (Fin 12)) → (z : Fin 12 → ℂ) i ≠ 0} := by
  rw [FundamentalTriple.chartDomain_def]
  congr 1; ext z
  simp only [Set.mem_ofPred_eq, FundamentalTriple.mem_openConeSet_iff,
    dodecaTriple_indexSet_dodecaCone 2, dodecaTableIndexSet_two]

/-- Explicit chart map `η_{136}([w_1 : w_3 : w_6]) = [w_1 : 1 : w_3 : 1 : 1 : w_6 : 1 : ⋯ : 1]`. -/
theorem dodeca_chartMap136_apply (w₁ w₃ w₆ : ℂ) :
    dodecaTriple.chartMap (dodecaCone_mem_maximalCones 2) dodecaEquiv136
        (localQuasifoldMk _ ![w₁, w₃, w₆]) =
      dodecaTriple.toricMk
        ⟨![w₁, 1, w₃, 1, 1, w₆, 1, 1, 1, 1, 1, 1],
          mem_openFanSet_dodecaTriple_of_tableIndexSet 2 fun j hj ↦ by
            rcases fin12_cases j with
              rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [dodecaTableIndexSet_two] at hj ⊢⟩ := by
  rw [FundamentalTriple.chartMap_mk]
  congr 1; apply Subtype.ext; ext j
  rcases fin12_cases j with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simpa using dodecaTriple.chartLift_coe_equiv (dodecaCone_mem_maximalCones 2)
      dodecaEquiv136 ![w₁, w₃, w₆] 0
  · exact dodecaTriple.chartLift_coe_of_notMem (dodecaCone_mem_maximalCones 2) dodecaEquiv136 _
      (by rw [dodecaTriple_indexSet_dodecaCone 2, dodecaTableIndexSet_two]; decide)
  · simpa using dodecaTriple.chartLift_coe_equiv (dodecaCone_mem_maximalCones 2)
      dodecaEquiv136 ![w₁, w₃, w₆] 1
  · exact dodecaTriple.chartLift_coe_of_notMem (dodecaCone_mem_maximalCones 2) dodecaEquiv136 _
      (by rw [dodecaTriple_indexSet_dodecaCone 2, dodecaTableIndexSet_two]; decide)
  · exact dodecaTriple.chartLift_coe_of_notMem (dodecaCone_mem_maximalCones 2) dodecaEquiv136 _
      (by rw [dodecaTriple_indexSet_dodecaCone 2, dodecaTableIndexSet_two]; decide)
  · simpa [vec3_two] using dodecaTriple.chartLift_coe_equiv (dodecaCone_mem_maximalCones 2)
      dodecaEquiv136 ![w₁, w₃, w₆] 2
  all_goals
    exact dodecaTriple.chartLift_coe_of_notMem (dodecaCone_mem_maximalCones 2) dodecaEquiv136 _
      (by rw [dodecaTriple_indexSet_dodecaCone 2, dodecaTableIndexSet_two]; decide)

/-! ### 3. Erratum 3: Disproof of the Literally Printed Chart Domain `V_{136}` -/

/-- The subset `{[z] ∈ X_Δ | z_i ≠ 0 for i ∉ {1, 3, 4}}` (1-based `i ≠ 2, 4, 5`) literally printed
as `V_{136}` in the source paper. -/
def literalV136 : Set DodecahedronQuasifold :=
  {x | ∃ z : dodecaTriple.openFanSet,
    (∀ i : Fin 12, i ∉ ({1, 3, 4} : Finset (Fin 12)) → (z : Fin 12 → ℂ) i ≠ 0) ∧
    dodecaTriple.toricMk z = x}

/-- Definitional unfolding of `literalV136`. -/
theorem literalV136_def :
    literalV136 =
      {x | ∃ z : dodecaTriple.openFanSet,
        (∀ i : Fin 12, i ∉ ({1, 3, 4} : Finset (Fin 12)) → (z : Fin 12 → ℂ) i ≠ 0) ∧
        dodecaTriple.toricMk z = x} := by rfl

/-- Membership characterization of `literalV136`. -/
@[simp]
theorem mem_literalV136_iff {x : DodecahedronQuasifold} :
    x ∈ literalV136 ↔
      ∃ z : dodecaTriple.openFanSet,
        (∀ i : Fin 12, i ∉ ({1, 3, 4} : Finset (Fin 12)) → (z : Fin 12 → ℂ) i ≠ 0) ∧
        dodecaTriple.toricMk z = x := by
  rw [literalV136_def, Set.mem_ofPred_eq]

/-- `literalV136` is nonempty (it contains `[1 : ⋯ : 1]`). -/
theorem literalV136_nonempty : literalV136.Nonempty := by
  let z₁ : dodecaTriple.openFanSet :=
    ⟨fun _ ↦ 1, dodecaTriple.mem_openFanSet_of_forall_ne_zero fun _ ↦ one_ne_zero⟩
  exact ⟨dodecaTriple.toricMk z₁, mem_literalV136_iff.mpr ⟨z₁, fun _ _ ↦ one_ne_zero, rfl⟩⟩

/-- The fixed point of `σ_3` lies in the true chart domain `V_{136}`. -/
theorem fixedPoint_sigma3_mem_chartDomain :
    dodecaTriple.fixedPoint (dodecaCone_mem_maximalCones 2) ∈
      dodecaTriple.chartDomain (dodecaCone_mem_maximalCones 2) :=
  dodecaTriple.fixedPoint_mem_chartDomain (dodecaCone_mem_maximalCones 2)

/-- **Erratum 3 counterexample**: the fixed point of `σ_3` does not belong to `literalV136`, since
every `N_ℂ`-orbit representative of the fixed point of `σ_3` vanishes in coordinate `0`, whereas
`0 ∉ {1, 3, 4}`. -/
theorem fixedPoint_sigma3_notMem_literalV136 :
    dodecaTriple.fixedPoint (dodecaCone_mem_maximalCones 2) ∉ literalV136 := by
  intro hmem
  obtain ⟨z, hz_ne, hz_eq⟩ := mem_literalV136_iff.mp hmem
  rw [FundamentalTriple.fixedPoint_def, FundamentalTriple.toricMk_eq_iff] at hz_eq
  obtain ⟨g, _, hgz⟩ := hz_eq
  have hcoord : (g : Fin 12 → ℂ) 0 * (dodecaTriple.coneOrbitRep
      (mem_maximalCones_iff.mp (dodecaCone_mem_maximalCones 2)).1 : Fin 12 → ℂ) 0 =
      (z : Fin 12 → ℂ) 0 := congrFun hgz 0
  rw [dodeca_fixedPoint_rep_apply 2 0, dodecaTableIndexSet_two] at hcoord
  have hz0 : (z : Fin 12 → ℂ) 0 = 0 := by simpa using hcoord.symm
  exact hz_ne 0 (by decide) hz0

/-- **Erratum 3**: the literally printed set `literalV136` does not equal the true chart domain
`V_{136} = dodecaTriple.chartDomain (dodecaCone_mem_maximalCones 2)`. -/
theorem literalV136_ne_chartDomain_sigma3 :
    literalV136 ≠ dodecaTriple.chartDomain (dodecaCone_mem_maximalCones 2) := by
  intro heq
  exact fixedPoint_sigma3_notMem_literalV136 (heq ▸ fixedPoint_sigma3_mem_chartDomain)

/-! ### 4. Two Explicit Generalized Laurent Chart Transitions -/

/-- Overlap membership criterion for `[z_1 : z_2 : z_3]` in `η_{123}⁻¹(V_{123} ∩ V_{124})`:
`z_3 ≠ 0`. -/
theorem dodeca_mem_overlap_123_124 {z₁ z₂ z₃ : ℂ} (hz₃ : z₃ ≠ 0) :
    localQuasifoldMk
        (dodecaTriple.reindexLocalConeGroup (dodecaCone_mem_maximalCones 0) dodecaEquiv123)
        ![z₁, z₂, z₃] ∈
      dodecaTriple.chartOverlap (dodecaCone_mem_maximalCones 0) dodecaEquiv123
        (dodecaCone_mem_maximalCones 1) := by
  rw [FundamentalTriple.mem_chartOverlap_iff]
  intro l hl
  match l with
  | 0 =>
    exfalso; apply hl
    rw [dodecaEquiv123_zero, dodecaTriple_indexSet_dodecaCone 1, dodecaTableIndexSet_one]; decide
  | 1 =>
    exfalso; apply hl
    rw [dodecaEquiv123_one, dodecaTriple_indexSet_dodecaCone 1, dodecaTableIndexSet_one]; decide
  | 2 => exact hz₃

/-- **First generalized Laurent transition `η_{124}⁻¹ ∘ η_{123}`** (edge-adjacent vertices):
for `z_3 ≠ 0` and any logarithm branch `w_3` with `e^{2πi w_3} = z_3`,
`[z_1 : z_2 : z_3] ↦ [z_1 z_3^{1/φ} : z_2 z_3^{1/φ} : z_3⁻¹]`. -/
theorem dodeca_chartTransition_123_to_124 {z₁ z₂ z₃ w₃ : ℂ} (hz₃ : z₃ ≠ 0)
    (hw₃ : Complex.exp (2 * ↑Real.pi * Complex.I * w₃) = z₃) :
    (dodecaTriple.chartTransition
        (dodecaCone_mem_maximalCones 0) dodecaEquiv123
        (dodecaCone_mem_maximalCones 1) dodecaEquiv124
        ⟨localQuasifoldMk _ ![z₁, z₂, z₃], dodeca_mem_overlap_123_124 hz₃⟩).1 =
      localQuasifoldMk _
        ![z₁ * expRealPower Real.goldenRatio⁻¹ w₃,
          z₂ * expRealPower Real.goldenRatio⁻¹ w₃,
          z₃⁻¹] := by
  apply dodecaTriple.chartMap_injective (dodecaCone_mem_maximalCones 1) dodecaEquiv124
  rw [FundamentalTriple.chartMap_chartTransition, dodeca_chartMap123_apply,
    dodeca_chartMap124_apply, FundamentalTriple.toricMk_eq_iff]
  let u : Fin 12 → ℂ :=
    ![-(Real.goldenRatio : ℂ)⁻¹ * w₃, -(Real.goldenRatio : ℂ)⁻¹ * w₃, w₃, w₃,
      0, 0, 0, 0, 0, 0, 0, 0]
  have hu : u ∈ dodecaTriple.complexLieAlg := by
    rw [mem_complexLieAlg_dodecaTriple_iff]
    refine ⟨?_, ?_, ?_⟩
    · change -(Real.goldenRatio : ℂ)⁻¹ * w₃ =
        0 + 0 - 0 + (Real.goldenRatio : ℂ)⁻¹ * (0 - w₃ + 0 - 0)
      ring
    · change -(Real.goldenRatio : ℂ)⁻¹ * w₃ =
        0 + 0 - 0 + (Real.goldenRatio : ℂ)⁻¹ * (0 - w₃ + 0 - 0)
      ring
    · change w₃ = 0 + w₃ - 0 + (Real.goldenRatio : ℂ)⁻¹ * (0 - 0 + 0 - 0)
      ring
  refine ⟨torusExp u,
    dodecaTriple.expComplexLieAlg_le_complexKernel
      (dodecaTriple.mem_expComplexLieAlg_iff.mpr ⟨u, hu, rfl⟩),
    funext fun j ↦ ?_⟩
  rcases fin12_cases j with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [Pi.mul_apply, torusExp_coe_apply]
    change Complex.exp (2 * ↑Real.pi * Complex.I * (-(Real.goldenRatio : ℂ)⁻¹ * w₃)) *
        (z₁ * expRealPower Real.goldenRatio⁻¹ w₃) = z₁
    rw [expRealPower_def, Complex.ofReal_inv]
    calc Complex.exp (2 * ↑Real.pi * Complex.I * (-(Real.goldenRatio : ℂ)⁻¹ * w₃)) *
          (z₁ * Complex.exp (2 * ↑Real.pi * Complex.I * (Real.goldenRatio : ℂ)⁻¹ * w₃))
        = z₁ * (Complex.exp (2 * ↑Real.pi * Complex.I * (-(Real.goldenRatio : ℂ)⁻¹ * w₃)) *
          Complex.exp (2 * ↑Real.pi * Complex.I * (Real.goldenRatio : ℂ)⁻¹ * w₃)) := by ring
      _ = z₁ * Complex.exp 0 := by
          rw [← Complex.exp_add]; congr 2; ring
      _ = z₁ := by simp
  · simp only [Pi.mul_apply, torusExp_coe_apply]
    change Complex.exp (2 * ↑Real.pi * Complex.I * (-(Real.goldenRatio : ℂ)⁻¹ * w₃)) *
        (z₂ * expRealPower Real.goldenRatio⁻¹ w₃) = z₂
    rw [expRealPower_def, Complex.ofReal_inv]
    calc Complex.exp (2 * ↑Real.pi * Complex.I * (-(Real.goldenRatio : ℂ)⁻¹ * w₃)) *
          (z₂ * Complex.exp (2 * ↑Real.pi * Complex.I * (Real.goldenRatio : ℂ)⁻¹ * w₃))
        = z₂ * (Complex.exp (2 * ↑Real.pi * Complex.I * (-(Real.goldenRatio : ℂ)⁻¹ * w₃)) *
          Complex.exp (2 * ↑Real.pi * Complex.I * (Real.goldenRatio : ℂ)⁻¹ * w₃)) := by ring
      _ = z₂ * Complex.exp 0 := by
          rw [← Complex.exp_add]; congr 2; ring
      _ = z₂ := by simp
  · simp only [Pi.mul_apply, torusExp_coe_apply]
    change Complex.exp (2 * ↑Real.pi * Complex.I * w₃) * 1 = z₃
    rw [mul_one, hw₃]
  · simp only [Pi.mul_apply, torusExp_coe_apply]
    change Complex.exp (2 * ↑Real.pi * Complex.I * w₃) * z₃⁻¹ = 1
    rw [hw₃, mul_inv_cancel₀ hz₃]
  all_goals simp [u]

/-- Principal-branch specialization of `dodeca_chartTransition_123_to_124` using `chosenLog z_3`. -/
theorem dodeca_chartTransition_123_to_124_chosenLog {z₁ z₂ z₃ : ℂ} (hz₃ : z₃ ≠ 0) :
    (dodecaTriple.chartTransition
        (dodecaCone_mem_maximalCones 0) dodecaEquiv123
        (dodecaCone_mem_maximalCones 1) dodecaEquiv124
        ⟨localQuasifoldMk _ ![z₁, z₂, z₃], dodeca_mem_overlap_123_124 hz₃⟩).1 =
      localQuasifoldMk _
        ![z₁ * expRealPower Real.goldenRatio⁻¹ (chosenLog z₃),
          z₂ * expRealPower Real.goldenRatio⁻¹ (chosenLog z₃),
          z₃⁻¹] :=
  dodeca_chartTransition_123_to_124 hz₃ (exp_chosenLog hz₃)

/-- Overlap membership criterion for `[z_1 : z_2 : z_4]` in `η_{124}⁻¹(V_{124} ∩ V_{136})`:
`z_2 ≠ 0` and `z_4 ≠ 0`. -/
theorem dodeca_mem_overlap_124_136 {z₁ z₂ z₄ : ℂ} (hz₂ : z₂ ≠ 0) (hz₄ : z₄ ≠ 0) :
    localQuasifoldMk
        (dodecaTriple.reindexLocalConeGroup (dodecaCone_mem_maximalCones 1) dodecaEquiv124)
        ![z₁, z₂, z₄] ∈
      dodecaTriple.chartOverlap (dodecaCone_mem_maximalCones 1) dodecaEquiv124
        (dodecaCone_mem_maximalCones 2) := by
  rw [FundamentalTriple.mem_chartOverlap_iff]
  intro l hl
  match l with
  | 0 =>
    exfalso; apply hl
    rw [dodecaEquiv124_zero, dodecaTriple_indexSet_dodecaCone 2, dodecaTableIndexSet_two]; decide
  | 1 => exact hz₂
  | 2 => exact hz₄

/-- **Second generalized Laurent transition `η_{136}⁻¹ ∘ η_{124}`** (same pentagonal facet,
non-edge-adjacent vertices): for `z_2, z_4 ≠ 0` and logarithm branches `w_2, w_4` with
`e^{2πi w_2} = z_2` and `e^{2πi w_4} = z_4`,
`[z_1 : z_2 : z_4] ↦ [z_1 z_2^{1/φ} z_4 : z_2^{1/φ} z_4^{-1/φ} : z_2⁻¹ z_4^{-1/φ}]`. -/
theorem dodeca_chartTransition_124_to_136 {z₁ z₂ z₄ w₂ w₄ : ℂ} (hz₂ : z₂ ≠ 0) (hz₄ : z₄ ≠ 0)
    (hw₂ : Complex.exp (2 * ↑Real.pi * Complex.I * w₂) = z₂)
    (hw₄ : Complex.exp (2 * ↑Real.pi * Complex.I * w₄) = z₄) :
    (dodecaTriple.chartTransition
        (dodecaCone_mem_maximalCones 1) dodecaEquiv124
        (dodecaCone_mem_maximalCones 2) dodecaEquiv136
        ⟨localQuasifoldMk _ ![z₁, z₂, z₄], dodeca_mem_overlap_124_136 hz₂ hz₄⟩).1 =
      localQuasifoldMk _
        ![z₁ * expRealPower Real.goldenRatio⁻¹ w₂ * z₄,
          expRealPower Real.goldenRatio⁻¹ w₂ * expRealPower (-Real.goldenRatio⁻¹) w₄,
          z₂⁻¹ * expRealPower (-Real.goldenRatio⁻¹) w₄] := by
  apply dodecaTriple.chartMap_injective (dodecaCone_mem_maximalCones 2) dodecaEquiv136
  rw [FundamentalTriple.chartMap_chartTransition, dodeca_chartMap124_apply,
    dodeca_chartMap136_apply, FundamentalTriple.toricMk_eq_iff]
  let u : Fin 12 → ℂ :=
    ![-(Real.goldenRatio : ℂ)⁻¹ * w₂ - w₄,
      w₂,
      -(Real.goldenRatio : ℂ)⁻¹ * w₂ + (Real.goldenRatio : ℂ)⁻¹ * w₄,
      w₄,
      0,
      w₂ + (Real.goldenRatio : ℂ)⁻¹ * w₄,
      0, 0, 0, 0, 0, 0]
  have hu : u ∈ dodecaTriple.complexLieAlg := by
    have hsq := phi_inv_complex_sq
    rw [mem_complexLieAlg_dodecaTriple_iff]
    refine ⟨?_, ?_, ?_⟩
    · change -(Real.goldenRatio : ℂ)⁻¹ * w₂ - w₄ =
        0 + 0 - 0 + (Real.goldenRatio : ℂ)⁻¹ *
          (0 - w₄ + 0 - (w₂ + (Real.goldenRatio : ℂ)⁻¹ * w₄))
      linear_combination w₄ * hsq
    · change w₂ =
        0 + (w₂ + (Real.goldenRatio : ℂ)⁻¹ * w₄) - 0 +
          (Real.goldenRatio : ℂ)⁻¹ * (0 - w₄ + 0 - 0)
      ring
    · change -(Real.goldenRatio : ℂ)⁻¹ * w₂ + (Real.goldenRatio : ℂ)⁻¹ * w₄ =
        0 + w₄ - 0 + (Real.goldenRatio : ℂ)⁻¹ *
          (0 - 0 + 0 - (w₂ + (Real.goldenRatio : ℂ)⁻¹ * w₄))
      linear_combination w₄ * hsq
  refine ⟨torusExp u,
    dodecaTriple.expComplexLieAlg_le_complexKernel
      (dodecaTriple.mem_expComplexLieAlg_iff.mpr ⟨u, hu, rfl⟩),
    funext fun j ↦ ?_⟩
  rcases fin12_cases j with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [Pi.mul_apply, torusExp_coe_apply]
    change Complex.exp (2 * ↑Real.pi * Complex.I * (-(Real.goldenRatio : ℂ)⁻¹ * w₂ - w₄)) *
        (z₁ * expRealPower Real.goldenRatio⁻¹ w₂ * z₄) = z₁
    rw [expRealPower_def, Complex.ofReal_inv, ← hw₄]
    calc Complex.exp (2 * ↑Real.pi * Complex.I * (-(Real.goldenRatio : ℂ)⁻¹ * w₂ - w₄)) *
          (z₁ * Complex.exp (2 * ↑Real.pi * Complex.I * (Real.goldenRatio : ℂ)⁻¹ * w₂) *
            Complex.exp (2 * ↑Real.pi * Complex.I * w₄))
        = z₁ * (Complex.exp (2 * ↑Real.pi * Complex.I * (-(Real.goldenRatio : ℂ)⁻¹ * w₂ - w₄)) *
          Complex.exp (2 * ↑Real.pi * Complex.I * (Real.goldenRatio : ℂ)⁻¹ * w₂) *
          Complex.exp (2 * ↑Real.pi * Complex.I * w₄)) := by ring
      _ = z₁ * Complex.exp 0 := by
          rw [← Complex.exp_add, ← Complex.exp_add]; congr 2; ring
      _ = z₁ := by simp
  · simp only [Pi.mul_apply, torusExp_coe_apply]
    change Complex.exp (2 * ↑Real.pi * Complex.I * w₂) * 1 = z₂
    rw [mul_one, hw₂]
  · simp only [Pi.mul_apply, torusExp_coe_apply]
    change Complex.exp (2 * ↑Real.pi * Complex.I *
          (-(Real.goldenRatio : ℂ)⁻¹ * w₂ + (Real.goldenRatio : ℂ)⁻¹ * w₄)) *
        (expRealPower Real.goldenRatio⁻¹ w₂ * expRealPower (-Real.goldenRatio⁻¹) w₄) = 1
    rw [expRealPower_def, expRealPower_def, Complex.ofReal_neg, Complex.ofReal_inv]
    calc Complex.exp (2 * ↑Real.pi * Complex.I *
            (-(Real.goldenRatio : ℂ)⁻¹ * w₂ + (Real.goldenRatio : ℂ)⁻¹ * w₄)) *
          (Complex.exp (2 * ↑Real.pi * Complex.I * (Real.goldenRatio : ℂ)⁻¹ * w₂) *
            Complex.exp (2 * ↑Real.pi * Complex.I * -(Real.goldenRatio : ℂ)⁻¹ * w₄))
        = Complex.exp 0 := by
          rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
      _ = 1 := Complex.exp_zero
  · simp only [Pi.mul_apply, torusExp_coe_apply]
    change Complex.exp (2 * ↑Real.pi * Complex.I * w₄) * 1 = z₄
    rw [mul_one, hw₄]
  · simp [u]
  · simp only [Pi.mul_apply, torusExp_coe_apply]
    change Complex.exp (2 * ↑Real.pi * Complex.I * (w₂ + (Real.goldenRatio : ℂ)⁻¹ * w₄)) *
        (z₂⁻¹ * expRealPower (-Real.goldenRatio⁻¹) w₄) = 1
    rw [expRealPower_def, Complex.ofReal_neg, Complex.ofReal_inv]
    have hsplit :
        Complex.exp (2 * ↑Real.pi * Complex.I * (w₂ + (Real.goldenRatio : ℂ)⁻¹ * w₄)) =
          z₂ * Complex.exp (2 * ↑Real.pi * Complex.I * (Real.goldenRatio : ℂ)⁻¹ * w₄) := by
      rw [← hw₂, ← Complex.exp_add]; congr 1; ring
    rw [hsplit]
    calc z₂ * Complex.exp (2 * ↑Real.pi * Complex.I * (Real.goldenRatio : ℂ)⁻¹ * w₄) *
          (z₂⁻¹ * Complex.exp (2 * ↑Real.pi * Complex.I * -(Real.goldenRatio : ℂ)⁻¹ * w₄))
        = (z₂ * z₂⁻¹) *
          (Complex.exp (2 * ↑Real.pi * Complex.I * (Real.goldenRatio : ℂ)⁻¹ * w₄) *
            Complex.exp (2 * ↑Real.pi * Complex.I * -(Real.goldenRatio : ℂ)⁻¹ * w₄)) := by ring
      _ = 1 * Complex.exp 0 := by
          rw [mul_inv_cancel₀ hz₂, ← Complex.exp_add]; congr 2; ring
      _ = 1 := by simp
  all_goals simp [u]

/-- Principal-branch specialization of `dodeca_chartTransition_124_to_136` using `chosenLog`. -/
theorem dodeca_chartTransition_124_to_136_chosenLog {z₁ z₂ z₄ : ℂ}
    (hz₂ : z₂ ≠ 0) (hz₄ : z₄ ≠ 0) :
    (dodecaTriple.chartTransition
        (dodecaCone_mem_maximalCones 1) dodecaEquiv124
        (dodecaCone_mem_maximalCones 2) dodecaEquiv136
        ⟨localQuasifoldMk _ ![z₁, z₂, z₄], dodeca_mem_overlap_124_136 hz₂ hz₄⟩).1 =
      localQuasifoldMk _
        ![z₁ * expRealPower Real.goldenRatio⁻¹ (chosenLog z₂) * z₄,
          expRealPower Real.goldenRatio⁻¹ (chosenLog z₂) *
            expRealPower (-Real.goldenRatio⁻¹) (chosenLog z₄),
          z₂⁻¹ * expRealPower (-Real.goldenRatio⁻¹) (chosenLog z₄)] :=
  dodeca_chartTransition_124_to_136 hz₂ hz₄ (exp_chosenLog hz₂) (exp_chosenLog hz₄)

end Papers.arxiv_2212_11104
