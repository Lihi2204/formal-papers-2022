module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liliana Gabriela Gheorghe, "Fine
   proprieties of Lemoine point and the inscribed conic", arXiv:2201.05631,
   https://arxiv.org/abs/2201.05631. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_05631.Basic
public import PaperLib.Geometry.Euclidean.BarycentricLine

/-!
# Symmedian Concurrence, Isotomic Segment Lemma, and Homothety Complement of $H_m$

Euclidean triangle theorems for *Fine proprieties of Lemoine point and the inscribed conic*
(`arXiv:2201.05631`), proved over general real inner-product affine torsors.

## Main declarations
* `orthic_side_BC_isAntiparallelToBC`, `midpoint_mem_symmedianLineA_of_isAntiparallelToBC`,
  `orthicMidpointA_mem_symmedianLineA`, `lemma_simedian_mid`: orthic side antiparallelism,
  midpoint locus on symmedians, and unique concurrence at `symmedianPoint`.
* `symmedianPoint_eq_lineMap_sideMidpointA_altitudeMidpointA`, `lemma_isotomico_A`,
  `lemma_isotomico_segment_A`, `lemma_isotomico_segment_A_iff`,
  `obtuse_counterexample_isotomico_segment`: collinearity of `symmedianPoint` with side and
  altitude midpoints, exact non-obtuse closed-segment iff, and obtuse counterexample.
* `isotomicAltitudeFootA`, `complement_isotomicAltitudeFootA`, `isotomicConjugate_baryOrthocenter`,
  `isotomicConjugate_baryOrthocenter_mem_line_A`, `isotomicConjugate_reflect_cevianFoot`,
  `midbase_vsub_altitudeMidpointA`, `complement_mem_line_sideMidpointA_altitudeMidpointA`,
  `line_sideMidpointA_altitudeMidpointA_eq_baryLine`, `thm_anticomplement`,
  `thm_anticomplement_via_homothety`, `thm_anticomplement_triangle`: isotomic cevian/altitude
  reflections, `-1 / 2` centroid homothety, and `symmedianPoint = complement (isotomic H)`.

## Source correspondence
* `main.tex` (`arXiv:2201.05631`):
  - Section 1 (`\label{fig:20070_iconics}` I): `isotomicConjugate_reflect_cevianFoot`.
  - Section 2 (`\label{lemma:simedian_mid}`, `\label{fig:ortico}`):
    `orthic_side_BC_isAntiparallelToBC`, `midpoint_mem_symmedianLineA_of_isAntiparallelToBC`,
    `orthicMidpointA_mem_symmedianLineA`, `lemma_simedian_mid`.
  - Section 2 (`\label{lema:Isotomico}`, `\label{fig:Isotomico}`):
    `symmedianPoint_eq_lineMap_sideMidpointA_altitudeMidpointA`, `lemma_isotomico_A`,
    `lemma_isotomico_segment_A`, `lemma_isotomico_segment_A_iff`,
    `obtuse_counterexample_isotomico_segment`.
  - Section 3.2 (`\label{thm:anticomplement}`, Eq. `(1)` `\label{caso2}`):
    `isotomicAltitudeFootA`, `complement_isotomicAltitudeFootA`,
    `isotomicConjugate_baryOrthocenter`, `isotomicConjugate_baryOrthocenter_mem_line_A`,
    `midbase_vsub_altitudeMidpointA`, `complement_mem_line_sideMidpointA_altitudeMidpointA`,
    `line_sideMidpointA_altitudeMidpointA_eq_baryLine`, `thm_anticomplement`,
    `thm_anticomplement_via_homothety`, `thm_anticomplement_triangle`.
-/

public section

open EuclideanGeometry
open scoped InnerProductSpace Affine

namespace Papers.arxiv_2201_05631

section LemoineProperties

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P]

private theorem sq_norm_BC_pos' {A B C : P} (h : AffineIndependent ℝ ![A, B, C]) :
    0 < ‖B -ᵥ C‖ ^ 2 := by
  have hd := dist_sq_BC_pos h; rwa [dist_eq_norm_vsub V B C] at hd

private theorem sq_norm_CA_pos' {A B C : P} (h : AffineIndependent ℝ ![A, B, C]) :
    0 < ‖C -ᵥ A‖ ^ 2 := by
  have hd := dist_sq_CA_pos h; rwa [dist_eq_norm_vsub V C A] at hd

private theorem sq_norm_AB_pos' {A B C : P} (h : AffineIndependent ℝ ![A, B, C]) :
    0 < ‖A -ᵥ B‖ ^ 2 := by
  have hd := dist_sq_AB_pos h; rwa [dist_eq_norm_vsub V A B] at hd

private theorem sum_side_sq_pos' {A B C : P} (h : AffineIndependent ℝ ![A, B, C]) :
    0 < ‖B -ᵥ C‖ ^ 2 + ‖C -ᵥ A‖ ^ 2 + ‖A -ᵥ B‖ ^ 2 := by
  have ha := sq_norm_BC_pos' h; have hb := sq_norm_CA_pos' h; have hc := sq_norm_AB_pos' h
  linarith

private theorem affineIndependent_cycle {A B C : P} (h : AffineIndependent ℝ ![A, B, C]) :
    AffineIndependent ℝ ![B, C, A] := by
  let σ : Fin 3 ≃ Fin 3 :=
    ⟨![1, 2, 0], ![2, 0, 1], fun i ↦ by fin_cases i <;> rfl, fun i ↦ by fin_cases i <;> rfl⟩
  have hcomp : ![A, B, C] ∘ σ = ![B, C, A] := by ext i; fin_cases i <;> rfl
  exact hcomp ▸ h.comp_embedding σ.toEmbedding

private theorem innerFactorA_cycle (A B C : P) : innerFactorA B C A = innerFactorB A B C := by
  rw [innerFactorA_apply, innerFactorB_apply]

private theorem innerFactorB_cycle (A B C : P) : innerFactorB B C A = innerFactorC A B C := by
  rw [innerFactorB_apply, innerFactorC_apply]

private theorem innerFactorC_cycle (A B C : P) : innerFactorC B C A = innerFactorA A B C := by
  rw [innerFactorC_apply, innerFactorA_apply]

private theorem symmedianPoint_cycle (A B C : P) :
    symmedianPoint B C A = symmedianPoint A B C := by
  rw [symmedianPoint_def, symmedianPoint_def, baryPoint_cycle]

private theorem symmedianLineA_cycle (A B C : P) :
    symmedianLineA B C A = symmedianLineB A B C := by
  rw [symmedianLineA_def, symmedianLineB_def, symmedianPoint_cycle]

private theorem symmedianLineB_cycle (A B C : P) :
    symmedianLineB B C A = symmedianLineC A B C := by
  rw [symmedianLineB_def, symmedianLineC_def, symmedianPoint_cycle]

private theorem sideMidpointA_cycle (A B C : P) :
    sideMidpointA B C A = sideMidpointB A B C := by
  rw [sideMidpointA_eq_baryPoint, sideMidpointB_eq_baryPoint, baryPoint_cycle]

private theorem sideMidpointB_cycle (A B C : P) :
    sideMidpointB B C A = sideMidpointC A B C := by
  rw [sideMidpointB_eq_baryPoint, sideMidpointC_eq_baryPoint, baryPoint_cycle]

private theorem baryAltitudeFootA_cycle (A B C : P) :
    baryAltitudeFootA B C A = baryAltitudeFootB A B C := by
  rw [baryAltitudeFootA_def, baryAltitudeFootB_def, innerFactorC_cycle A B C,
    innerFactorB_cycle A B C, baryPoint_cycle A B C]

private theorem baryAltitudeFootB_cycle (A B C : P) :
    baryAltitudeFootB B C A = baryAltitudeFootC A B C := by
  rw [baryAltitudeFootB_def, baryAltitudeFootC_def, innerFactorC_cycle A B C,
    innerFactorA_cycle A B C, baryPoint_cycle A B C]

private theorem baryAltitudeFootC_cycle (A B C : P) :
    baryAltitudeFootC B C A = baryAltitudeFootA A B C := by
  rw [baryAltitudeFootC_def, baryAltitudeFootA_def, innerFactorB_cycle A B C,
    innerFactorA_cycle A B C, baryPoint_cycle A B C]

private theorem orthicMidpointA_cycle (A B C : P) :
    orthicMidpointA B C A = orthicMidpointB A B C := by
  rw [orthicMidpointA_def, orthicMidpointB_def, baryAltitudeFootB_cycle A B C,
    baryAltitudeFootC_cycle A B C]

private theorem orthicMidpointB_cycle (A B C : P) :
    orthicMidpointB B C A = orthicMidpointC A B C := by
  rw [orthicMidpointB_def, orthicMidpointC_def, baryAltitudeFootC_cycle A B C,
    baryAltitudeFootA_cycle A B C]

private theorem altitudeMidpointA_cycle (A B C : P) :
    altitudeMidpointA B C A = altitudeMidpointB A B C := by
  rw [altitudeMidpointA_def, altitudeMidpointB_def, baryAltitudeFootA_cycle A B C]

private theorem altitudeMidpointB_cycle (A B C : P) :
    altitudeMidpointB B C A = altitudeMidpointC A B C := by
  rw [altitudeMidpointB_def, altitudeMidpointC_def, baryAltitudeFootB_cycle A B C]

private theorem zero_smul_add_zero_smul {U W : V} {x y : ℝ} (hx : x = 0) (hy : y = 0) :
    x • U + y • W = 0 := by
  rw [hx, hy, zero_smul, zero_smul, zero_add]

/-! ### Antiparallelism of Orthic Sides and Symmedian Concurrence -/

/-- Side $B_h C_h$ of the orthic triangle is antiparallel to side $BC$ across angle $A$. -/
theorem orthic_side_BC_isAntiparallelToBC (A B C : P) (h : AffineIndependent ℝ ![A, B, C]) :
    IsAntiparallelToBC A B C (baryAltitudeFootB A B C) (baryAltitudeFootC A B C) := by
  have hb2 : ‖C -ᵥ A‖ ^ 2 ≠ 0 := (sq_norm_CA_pos' h).ne'
  have hc2 : ‖A -ᵥ B‖ ^ 2 ≠ 0 := (sq_norm_AB_pos' h).ne'
  have hb : ‖C -ᵥ A‖ ≠ 0 := fun h0 ↦ hb2 (by simp [h0])
  have hc : ‖A -ᵥ B‖ ≠ 0 := fun h0 ↦ hc2 (by simp [h0])
  rw [isAntiparallelToBC_def]
  refine ⟨innerFactorA A B C / ‖C -ᵥ A‖ ^ 2, innerFactorA A B C / ‖A -ᵥ B‖ ^ 2, ?_, ?_, ?_⟩
  · have h1 : 1 - innerFactorA A B C / ‖C -ᵥ A‖ ^ 2 = innerFactorC A B C / ‖C -ᵥ A‖ ^ 2 := by
      have hCA := innerFactorC_add_innerFactorA A B C; field_simp [hb]; linarith
    rw [baryAltitudeFootB_def, h1,
      ← baryPoint_smul A B C (inv_ne_zero hb2) (innerFactorC A B C) 0 (innerFactorA A B C)]
    congr 1 <;> ring
  · have h1 : 1 - innerFactorA A B C / ‖A -ᵥ B‖ ^ 2 = innerFactorB A B C / ‖A -ᵥ B‖ ^ 2 := by
      have hAB := innerFactorA_add_innerFactorB A B C; field_simp [hc]; linarith
    rw [baryAltitudeFootC_def, h1,
      ← baryPoint_smul A B C (inv_ne_zero hc2) (innerFactorB A B C) (innerFactorA A B C) 0]
    congr 1 <;> ring
  · field_simp [hb, hc]

/-- Side $C_h A_h$ of the orthic triangle is antiparallel to side $CA$ across angle $B$. -/
theorem orthic_side_CA_isAntiparallelToCA (A B C : P) (h : AffineIndependent ℝ ![A, B, C]) :
    IsAntiparallelToBC B C A (baryAltitudeFootC A B C) (baryAltitudeFootA A B C) := by
  rw [← baryAltitudeFootB_cycle A B C, ← baryAltitudeFootC_cycle A B C]
  exact orthic_side_BC_isAntiparallelToBC B C A (affineIndependent_cycle h)

/-- Side $A_h B_h$ of the orthic triangle is antiparallel to side $AB$ across angle $C$. -/
theorem orthic_side_AB_isAntiparallelToAB (A B C : P) (h : AffineIndependent ℝ ![A, B, C]) :
    IsAntiparallelToBC C A B (baryAltitudeFootA A B C) (baryAltitudeFootB A B C) := by
  rw [← baryAltitudeFootC_cycle A B C, ← baryAltitudeFootA_cycle A B C]
  exact orthic_side_CA_isAntiparallelToCA B C A (affineIndependent_cycle h)

/-- The midpoint of any segment $P_b P_c$ antiparallel to $BC$ across angle $A$ lies on the
$A$-symmedian line `symmedianLineA A B C`. -/
theorem midpoint_mem_symmedianLineA_of_isAntiparallelToBC {A B C Pb Pc : P}
    (h : AffineIndependent ℝ ![A, B, C]) (hant : IsAntiparallelToBC A B C Pb Pc) :
    midpoint ℝ Pb Pc ∈ symmedianLineA A B C := by
  rw [isAntiparallelToBC_def] at hant
  rcases hant with ⟨tb, tc, rfl, rfl, hrel⟩
  set σ := ‖B -ᵥ C‖ ^ 2 + ‖C -ᵥ A‖ ^ 2 + ‖A -ᵥ B‖ ^ 2
  have hσ : σ ≠ 0 := (sum_side_sq_pos' h).ne'
  have hc2 : ‖A -ᵥ B‖ ^ 2 ≠ 0 := (sq_norm_AB_pos' h).ne'
  have hc : ‖A -ᵥ B‖ ≠ 0 := fun h0 ↦ hc2 (by simp [h0])
  have hsum2 : (2 - tb - tc) + tc + tb = 2 := by ring
  have hmid : midpoint ℝ (baryPoint A B C (1 - tb) 0 tb) (baryPoint A B C (1 - tc) tc 0) =
      baryPoint A B C (2 - tb - tc) tc tb := by
    rw [midpoint_baryPoint_of_sum_eq A B C (by ring) (by norm_num : (1 - tb) + 0 + tb ≠ 0)]
    congr 1 <;> ring
  have hdisp : midpoint ℝ (baryPoint A B C (1 - tb) 0 tb) (baryPoint A B C (1 - tc) tc 0) -ᵥ A =
      (2⁻¹ * tb * σ / ‖A -ᵥ B‖ ^ 2) • (symmedianPoint A B C -ᵥ A) := by
    rw [hmid, baryPoint_vsub_right A B C A (hsum2.symm ▸ two_ne_zero), hsum2,
      symmedianPoint_def, baryPoint_vsub_right A B C A hσ]
    simp only [vsub_self, smul_zero, zero_add, smul_add, smul_smul]
    have h1 : 2⁻¹ * tb * σ / ‖A -ᵥ B‖ ^ 2 * (σ⁻¹ * ‖C -ᵥ A‖ ^ 2) = 2⁻¹ * tc := by
      have hdiv : tc = tb * ‖C -ᵥ A‖ ^ 2 / ‖A -ᵥ B‖ ^ 2 := eq_div_of_mul_eq hc2 hrel
      rw [hdiv]; field_simp [hσ, hc]
    have h2 : 2⁻¹ * tb * σ / ‖A -ᵥ B‖ ^ 2 * (σ⁻¹ * ‖A -ᵥ B‖ ^ 2) = 2⁻¹ * tb := by
      field_simp [hσ, hc]
    rw [h1, h2]
  rw [symmedianLineA_def, ← AffineSubspace.vsub_right_mem_direction_iff_mem
    (left_mem_affineSpan_pair ℝ A (symmedianPoint A B C)), hdisp, direction_affineSpan,
    vectorSpan_pair_rev]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))

/-- The midpoint $A_m$ of side $B_h C_h$ of the orthic triangle lies on `symmedianLineA A B C`. -/
theorem orthicMidpointA_mem_symmedianLineA (A B C : P) (h : AffineIndependent ℝ ![A, B, C]) :
    orthicMidpointA A B C ∈ symmedianLineA A B C := by
  rw [orthicMidpointA_def]
  exact midpoint_mem_symmedianLineA_of_isAntiparallelToBC h
    (orthic_side_BC_isAntiparallelToBC A B C h)

/-- The midpoint $B_m$ of side $C_h A_h$ of the orthic triangle lies on `symmedianLineB A B C`. -/
theorem orthicMidpointB_mem_symmedianLineB (A B C : P) (h : AffineIndependent ℝ ![A, B, C]) :
    orthicMidpointB A B C ∈ symmedianLineB A B C := by
  rw [← orthicMidpointA_cycle A B C, ← symmedianLineA_cycle A B C]
  exact orthicMidpointA_mem_symmedianLineA B C A (affineIndependent_cycle h)

/-- The midpoint $C_m$ of side $A_h B_h$ of the orthic triangle lies on `symmedianLineC A B C`. -/
theorem orthicMidpointC_mem_symmedianLineC (A B C : P) (h : AffineIndependent ℝ ![A, B, C]) :
    orthicMidpointC A B C ∈ symmedianLineC A B C := by
  rw [← orthicMidpointB_cycle A B C, ← symmedianLineB_cycle A B C]
  exact orthicMidpointB_mem_symmedianLineB B C A (affineIndependent_cycle h)

/-- When $S_A \ne 0$, the orthic midpoint $A_m$ is distinct from vertex $A$, so the line $A A_m$
coincides with `symmedianLineA A B C`. -/
theorem line_orthicMidpointA_eq_symmedianLineA {A B C : P}
    (h : AffineIndependent ℝ ![A, B, C]) (hsA : innerFactorA A B C ≠ 0) :
    line[ℝ, A, orthicMidpointA A B C] = symmedianLineA A B C := by
  have hmem := orthicMidpointA_mem_symmedianLineA A B C h
  have hne : orthicMidpointA A B C ≠ A := by
    intro heq
    have hsum_pos : 0 < ‖C -ᵥ A‖ ^ 2 * innerFactorB A B C +
        ‖A -ᵥ B‖ ^ 2 * innerFactorC A B C + ‖C -ᵥ A‖ ^ 2 * innerFactorA A B C +
        ‖A -ᵥ B‖ ^ 2 * innerFactorA A B C := by
      have h1 := innerFactorC_add_innerFactorA A B C
      have h2 := innerFactorA_add_innerFactorB A B C
      have hb := sq_norm_CA_pos' h; have hc := sq_norm_AB_pos' h; nlinarith
    rw [orthicMidpointA_eq_baryPoint A B C h] at heq
    conv at heq => rhs; rw [← baryPoint_one_zero_zero A B C]
    rw [baryPoint_eq_baryPoint_iff h hsum_pos.ne' (by norm_num : (1 : ℝ) + 0 + 0 ≠ 0)] at heq
    rcases heq with ⟨_, _, _, hky, _⟩
    have hmul : ‖C -ᵥ A‖ ^ 2 * innerFactorA A B C = 0 := by simpa using hky
    exact hsA ((mul_eq_zero.mp hmul).resolve_left (sq_norm_CA_pos' h).ne')
  have hle : line[ℝ, A, orthicMidpointA A B C] ≤ symmedianLineA A B C :=
    affineSpan_pair_le_of_mem_of_mem
      (by rw [symmedianLineA_def]; exact left_mem_affineSpan_pair ℝ A _) hmem
  have hK : symmedianPoint A B C ≠ A := by
    intro hKA
    rw [symmedianPoint_def] at hKA
    conv at hKA => rhs; rw [← baryPoint_one_zero_zero A B C]
    rw [baryPoint_eq_baryPoint_iff h (sum_side_sq_pos' h).ne' (by norm_num)] at hKA
    rcases hKA with ⟨_, _, _, hky, _⟩
    rw [mul_zero] at hky; exact (sq_norm_CA_pos' h).ne' hky
  have hfd : FiniteDimensional ℝ (symmedianLineA A B C).direction := by
    rw [symmedianLineA_def, direction_affineSpan, vectorSpan_pair]; infer_instance
  have hdir :
      (line[ℝ, A, orthicMidpointA A B C]).direction = (symmedianLineA A B C).direction := by
    apply Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le hle)
    rw [symmedianLineA_def, direction_affineSpan, vectorSpan_pair_rev,
      finrank_span_singleton (vsub_ne_zero.mpr hne), direction_affineSpan, vectorSpan_pair_rev,
      finrank_span_singleton (vsub_ne_zero.mpr hK)]
  exact (AffineSubspace.eq_iff_direction_eq_of_mem
    (left_mem_affineSpan_pair ℝ A _)
    (by rw [symmedianLineA_def]; exact left_mem_affineSpan_pair ℝ A _)).mpr hdir

/-- When $S_B \ne 0$, the line $B B_m$ coincides with `symmedianLineB A B C`. -/
theorem line_orthicMidpointB_eq_symmedianLineB {A B C : P}
    (h : AffineIndependent ℝ ![A, B, C]) (hsB : innerFactorB A B C ≠ 0) :
    line[ℝ, B, orthicMidpointB A B C] = symmedianLineB A B C := by
  rw [← innerFactorA_cycle A B C] at hsB
  rw [← orthicMidpointA_cycle A B C, ← symmedianLineA_cycle A B C]
  exact line_orthicMidpointA_eq_symmedianLineA (affineIndependent_cycle h) hsB

/-- When $S_C \ne 0$, the line $C C_m$ coincides with `symmedianLineC A B C`. -/
theorem line_orthicMidpointC_eq_symmedianLineC {A B C : P}
    (h : AffineIndependent ℝ ![A, B, C]) (hsC : innerFactorC A B C ≠ 0) :
    line[ℝ, C, orthicMidpointC A B C] = symmedianLineC A B C := by
  rw [← innerFactorB_cycle A B C] at hsC
  rw [← orthicMidpointB_cycle A B C, ← symmedianLineB_cycle A B C]
  exact line_orthicMidpointB_eq_symmedianLineB (affineIndependent_cycle h) hsC

/-- The three symmedians concur uniquely at `symmedianPoint A B C`. -/
theorem existsUnique_mem_symmedianLine {A B C : P} (h : AffineIndependent ℝ ![A, B, C]) :
    ∃! X : P, X ∈ symmedianLineA A B C ∧ X ∈ symmedianLineB A B C ∧ X ∈ symmedianLineC A B C := by
  set a2 := ‖B -ᵥ C‖ ^ 2; set b2 := ‖C -ᵥ A‖ ^ 2; set c2 := ‖A -ᵥ B‖ ^ 2
  have ha2 : 0 < a2 := sq_norm_BC_pos' h
  have hb2 : 0 < b2 := sq_norm_CA_pos' h
  have hc2 : 0 < c2 := sq_norm_AB_pos' h
  have hσ : 0 < a2 + b2 + c2 := by linarith
  have hLA : symmedianLineA A B C = baryLine h 0 (-c2) b2 := by
    rw [symmedianLineA_def, symmedianPoint_def]
    conv_lhs => arg 2; rw [← baryPoint_one_zero_zero A B C]
    have hne : baryPoint A B C 1 0 0 ≠ baryPoint A B C a2 b2 c2 := by
      intro heq
      rcases (baryPoint_eq_baryPoint_iff h (by norm_num) hσ.ne').mp heq with ⟨k, hk, _, hky, _⟩
      exact hb2.ne' ((mul_eq_zero.mp hky.symm).resolve_left hk)
    have hcr := baryLine_baryCross_eq_line h (by norm_num : (1 : ℝ) + 0 + 0 ≠ 0) hσ.ne' hne
    simpa [baryCross_def] using hcr.symm
  have hLB : symmedianLineB A B C = baryLine h c2 0 (-a2) := by
    rw [symmedianLineB_def, symmedianPoint_def]
    conv_lhs => arg 2; rw [← baryPoint_zero_one_zero A B C]
    have hne : baryPoint A B C 0 1 0 ≠ baryPoint A B C a2 b2 c2 := by
      intro heq
      rcases (baryPoint_eq_baryPoint_iff h (by norm_num) hσ.ne').mp heq with ⟨k, hk, hkx, _, _⟩
      exact ha2.ne' ((mul_eq_zero.mp hkx.symm).resolve_left hk)
    have hcr := baryLine_baryCross_eq_line h (by norm_num : (0 : ℝ) + 1 + 0 ≠ 0) hσ.ne' hne
    simpa [baryCross_def] using hcr.symm
  have hnp : ¬ AreBaryParallel 0 (-c2) b2 c2 0 (-a2) := by
    rw [areBaryParallel_iff, baryDet3_apply]
    have hdet : 1 * (-c2 * -a2 - b2 * 0) + 1 * (b2 * c2 - 0 * -a2) +
        1 * (0 * 0 - -c2 * c2) = c2 * (a2 + b2 + c2) := by ring
    rw [hdet]; exact (mul_pos hc2 hσ).ne'
  have hK_A : symmedianPoint A B C ∈ symmedianLineA A B C := by
    rw [symmedianLineA_def]; exact right_mem_affineSpan_pair ℝ A _
  have hK_B : symmedianPoint A B C ∈ symmedianLineB A B C := by
    rw [symmedianLineB_def]; exact right_mem_affineSpan_pair ℝ B _
  have hK_C : symmedianPoint A B C ∈ symmedianLineC A B C := by
    rw [symmedianLineC_def]; exact right_mem_affineSpan_pair ℝ C _
  refine ⟨symmedianPoint A B C, ⟨hK_A, hK_B, hK_C⟩, fun X ⟨hXA, hXB, _⟩ ↦ ?_⟩
  have hinter := baryLine_inter_baryLine_eq_singleton h hnp
  rw [← hLA, ← hLB] at hinter
  have hXm : X ∈ (symmedianLineA A B C : Set P) ∩ (symmedianLineB A B C : Set P) := ⟨hXA, hXB⟩
  have hKm : symmedianPoint A B C ∈
      (symmedianLineA A B C : Set P) ∩ (symmedianLineB A B C : Set P) := ⟨hK_A, hK_B⟩
  rw [hinter, Set.mem_singleton_iff] at hXm hKm
  exact hXm.trans hKm.symm

/-- In any non-degenerate non-right triangle, the lines joining the vertices $A, B, C$ to the
midpoints $A_m, B_m, C_m$ of the sides of the orthic triangle concur uniquely at
`symmedianPoint A B C`. -/
theorem lemma_simedian_mid {A B C : P} (h : AffineIndependent ℝ ![A, B, C])
    (hnr : IsNonRightTriangle A B C) :
    ∃! X : P, X ∈ line[ℝ, A, orthicMidpointA A B C] ∧
      X ∈ line[ℝ, B, orthicMidpointB A B C] ∧ X ∈ line[ℝ, C, orthicMidpointC A B C] := by
  obtain ⟨hsA, hsB, hsC⟩ := (isNonRightTriangle_iff).mp hnr
  rw [line_orthicMidpointA_eq_symmedianLineA h hsA, line_orthicMidpointB_eq_symmedianLineB h hsB,
    line_orthicMidpointC_eq_symmedianLineC h hsC]
  exact existsUnique_mem_symmedianLine h

/-! ### Collinearity of Side Midpoint, Altitude Midpoint, and Symmedian Point -/

/-- Explicit affine-combination formula expressing `symmedianPoint A B C` on the line through
`sideMidpointA A B C` and `altitudeMidpointA A B C`. -/
theorem symmedianPoint_eq_lineMap_sideMidpointA_altitudeMidpointA
    (A B C : P) (h : AffineIndependent ℝ ![A, B, C]) :
    symmedianPoint A B C =
      AffineMap.lineMap (sideMidpointA A B C) (altitudeMidpointA A B C)
        (2 * ‖B -ᵥ C‖ ^ 2 / (‖B -ᵥ C‖ ^ 2 + ‖C -ᵥ A‖ ^ 2 + ‖A -ᵥ B‖ ^ 2)) := by
  set a2 := ‖B -ᵥ C‖ ^ 2; set b2 := ‖C -ᵥ A‖ ^ 2; set c2 := ‖A -ᵥ B‖ ^ 2
  set σ := a2 + b2 + c2
  have ha2 : a2 ≠ 0 := (sq_norm_BC_pos' h).ne'
  have hσ : σ ≠ 0 := (sum_side_sq_pos' h).ne'
  have hAB := innerFactorA_add_innerFactorB A B C
  have hCA := innerFactorC_add_innerFactorA A B C
  have hBC := innerFactorB_add_innerFactorC A B C
  have hden : a2 + innerFactorC A B C + innerFactorB A B C = 2 * a2 := by linarith
  apply eq_of_vsub_eq_zero
  rw [← vsub_sub_vsub_cancel_right (symmedianPoint A B C) _ A,
    AffineMap.lineMap_apply, vadd_vsub_assoc,
    ← vsub_sub_vsub_cancel_right (altitudeMidpointA A B C) (sideMidpointA A B C) A,
    symmedianPoint_def, baryPoint_vsub_right A B C A hσ,
    sideMidpointA_eq_baryPoint, baryPoint_vsub_right A B C A (by norm_num : (0 : ℝ) + 1 + 1 ≠ 0),
    altitudeMidpointA_eq_baryPoint A B C h,
    baryPoint_vsub_right A B C A (by rw [hden]; exact mul_ne_zero two_ne_zero ha2), hden]
  simp only [vsub_self, smul_zero, zero_add, smul_add, smul_sub, smul_smul]
  have hc1 : (a2 + b2 + c2)⁻¹ * b2 -
      (2 * a2 / σ * ((2 * a2)⁻¹ * innerFactorC A B C - ((1 : ℝ) + 1)⁻¹ * 1) +
        ((1 : ℝ) + 1)⁻¹ * 1) = 0 := by
    dsimp [σ] at hσ ⊢; field_simp [hσ, ha2]; linarith
  have hc2 : (a2 + b2 + c2)⁻¹ * c2 -
      (2 * a2 / σ * ((2 * a2)⁻¹ * innerFactorB A B C - ((1 : ℝ) + 1)⁻¹ * 1) +
        ((1 : ℝ) + 1)⁻¹ * 1) = 0 := by
    dsimp [σ] at hσ ⊢; field_simp [hσ, ha2]; linarith
  convert zero_smul_add_zero_smul (U := B -ᵥ A) (W := C -ᵥ A) hc1 hc2 using 1
  module

/-- The line joining the midpoint of side $BC$ to the midpoint of the $A$-altitude passes through
`symmedianPoint A B C`. -/
theorem lemma_isotomico_A (A B C : P) (h : AffineIndependent ℝ ![A, B, C]) :
    symmedianPoint A B C ∈ line[ℝ, sideMidpointA A B C, altitudeMidpointA A B C] := by
  rw [symmedianPoint_eq_lineMap_sideMidpointA_altitudeMidpointA A B C h]
  exact AffineMap.lineMap_mem_affineSpan_pair _ _ _

/-- The line joining the midpoint of side $CA$ to the midpoint of the $B$-altitude passes through
`symmedianPoint A B C`. -/
theorem lemma_isotomico_B (A B C : P) (h : AffineIndependent ℝ ![A, B, C]) :
    symmedianPoint A B C ∈ line[ℝ, sideMidpointB A B C, altitudeMidpointB A B C] := by
  rw [← symmedianPoint_cycle, ← sideMidpointA_cycle A B C, ← altitudeMidpointA_cycle A B C]
  exact lemma_isotomico_A B C A (affineIndependent_cycle h)

/-- The line joining the midpoint of side $AB$ to the midpoint of the $C$-altitude passes through
`symmedianPoint A B C`. -/
theorem lemma_isotomico_C (A B C : P) (h : AffineIndependent ℝ ![A, B, C]) :
    symmedianPoint A B C ∈ line[ℝ, sideMidpointC A B C, altitudeMidpointC A B C] := by
  rw [← symmedianPoint_cycle, ← sideMidpointB_cycle A B C, ← altitudeMidpointB_cycle A B C]
  exact lemma_isotomico_B B C A (affineIndependent_cycle h)

/-- When $S_A \ge 0$ (non-obtuse angle at $A$), `symmedianPoint A B C` lies on the closed affine
segment joining `sideMidpointA A B C` and `altitudeMidpointA A B C`. -/
theorem lemma_isotomico_segment_A {A B C : P} (h : AffineIndependent ℝ ![A, B, C])
    (hsA : 0 ≤ innerFactorA A B C) :
    symmedianPoint A B C ∈
      AffineMap.lineMap (sideMidpointA A B C) (altitudeMidpointA A B C) '' Set.Icc (0 : ℝ) 1 := by
  refine ⟨2 * ‖B -ᵥ C‖ ^ 2 / (‖B -ᵥ C‖ ^ 2 + ‖C -ᵥ A‖ ^ 2 + ‖A -ᵥ B‖ ^ 2), ⟨?_, ?_⟩,
    (symmedianPoint_eq_lineMap_sideMidpointA_altitudeMidpointA A B C h).symm⟩
  · exact div_nonneg (by positivity) (sum_side_sq_pos' h).le
  · rw [div_le_one (sum_side_sq_pos' h)]
    have hCA := innerFactorC_add_innerFactorA A B C
    have hAB := innerFactorA_add_innerFactorB A B C
    have hBC := innerFactorB_add_innerFactorC A B C
    linarith

/-- When $S_B \ge 0$, `symmedianPoint A B C` lies on the closed affine segment joining
`sideMidpointB A B C` and `altitudeMidpointB A B C`. -/
theorem lemma_isotomico_segment_B {A B C : P} (h : AffineIndependent ℝ ![A, B, C])
    (hsB : 0 ≤ innerFactorB A B C) :
    symmedianPoint A B C ∈
      AffineMap.lineMap (sideMidpointB A B C) (altitudeMidpointB A B C) '' Set.Icc (0 : ℝ) 1 := by
  rw [← innerFactorA_cycle A B C] at hsB
  rw [← symmedianPoint_cycle, ← sideMidpointA_cycle A B C, ← altitudeMidpointA_cycle A B C]
  exact lemma_isotomico_segment_A (affineIndependent_cycle h) hsB

/-- When $S_C \ge 0$, `symmedianPoint A B C` lies on the closed affine segment joining
`sideMidpointC A B C` and `altitudeMidpointC A B C`. -/
theorem lemma_isotomico_segment_C {A B C : P} (h : AffineIndependent ℝ ![A, B, C])
    (hsC : 0 ≤ innerFactorC A B C) :
    symmedianPoint A B C ∈
      AffineMap.lineMap (sideMidpointC A B C) (altitudeMidpointC A B C) '' Set.Icc (0 : ℝ) 1 := by
  rw [← innerFactorB_cycle A B C] at hsC
  rw [← symmedianPoint_cycle, ← sideMidpointB_cycle A B C, ← altitudeMidpointB_cycle A B C]
  exact lemma_isotomico_segment_B (affineIndependent_cycle h) hsC

/-! ### Isotomic Altitude Feet and the Symmedian Point as Complement of $H_m$ -/

/-- Reflection $A'_h = \mathrm{bary}_{A,B,C}(0, S_B, S_C)$ of the altitude foot $A_h$ across the
side midpoint $M_a$. -/
noncomputable def isotomicAltitudeFootA (A B C : P) : P :=
  baryPoint A B C 0 (innerFactorB A B C) (innerFactorC A B C)

/-- Reflection $B'_h = \mathrm{bary}_{A,B,C}(S_A, 0, S_C)$ of the altitude foot $B_h$ across the
side midpoint $M_b$. -/
noncomputable def isotomicAltitudeFootB (A B C : P) : P :=
  baryPoint A B C (innerFactorA A B C) 0 (innerFactorC A B C)

/-- Reflection $C'_h = \mathrm{bary}_{A,B,C}(S_A, S_B, 0)$ of the altitude foot $C_h$ across the
side midpoint $M_c$. -/
noncomputable def isotomicAltitudeFootC (A B C : P) : P :=
  baryPoint A B C (innerFactorA A B C) (innerFactorB A B C) 0

/-- Definitional unfolding of `isotomicAltitudeFootA`. -/
theorem isotomicAltitudeFootA_def (A B C : P) :
    isotomicAltitudeFootA A B C =
      baryPoint A B C 0 (innerFactorB A B C) (innerFactorC A B C) := by rfl

/-- Definitional unfolding of `isotomicAltitudeFootB`. -/
theorem isotomicAltitudeFootB_def (A B C : P) :
    isotomicAltitudeFootB A B C =
      baryPoint A B C (innerFactorA A B C) 0 (innerFactorC A B C) := by rfl

/-- Definitional unfolding of `isotomicAltitudeFootC`. -/
theorem isotomicAltitudeFootC_def (A B C : P) :
    isotomicAltitudeFootC A B C =
      baryPoint A B C (innerFactorA A B C) (innerFactorB A B C) 0 := by rfl

private theorem isotomicAltitudeFootA_cycle (A B C : P) :
    isotomicAltitudeFootA B C A = isotomicAltitudeFootB A B C := by
  rw [isotomicAltitudeFootA_def, isotomicAltitudeFootB_def, innerFactorB_cycle A B C,
    innerFactorC_cycle A B C, baryPoint_cycle A B C]

private theorem isotomicAltitudeFootB_cycle (A B C : P) :
    isotomicAltitudeFootB B C A = isotomicAltitudeFootC A B C := by
  rw [isotomicAltitudeFootB_def, isotomicAltitudeFootC_def, innerFactorA_cycle A B C,
    innerFactorC_cycle A B C, baryPoint_cycle A B C]

/-- The side midpoint $M_a$ is the midpoint of $A_h$ and $A'_h$. -/
theorem midpoint_baryAltitudeFootA_isotomicAltitudeFootA
    (A B C : P) (h : AffineIndependent ℝ ![A, B, C]) :
    midpoint ℝ (baryAltitudeFootA A B C) (isotomicAltitudeFootA A B C) = sideMidpointA A B C := by
  have ha2 : ‖B -ᵥ C‖ ^ 2 ≠ 0 := (sq_norm_BC_pos' h).ne'
  have hBC := innerFactorB_add_innerFactorC A B C
  have hsum1 : (0 : ℝ) + innerFactorC A B C + innerFactorB A B C = ‖B -ᵥ C‖ ^ 2 := by linarith
  have hsum2 : (0 : ℝ) + innerFactorB A B C + innerFactorC A B C = ‖B -ᵥ C‖ ^ 2 := by linarith
  rw [baryAltitudeFootA_def, isotomicAltitudeFootA_def,
    midpoint_baryPoint_of_sum_eq A B C (hsum1.trans hsum2.symm) (hsum1.symm ▸ ha2),
    sideMidpointA_eq_baryPoint, ← baryPoint_smul A B C ha2 0 1 1]
  congr 1 <;> linarith

/-- The complement of vertex $A$ is the opposite side midpoint $M_a$. -/
theorem complement_vertexA (A B C : P) : complement A B C A = sideMidpointA A B C := by
  conv_lhs => arg 4; rw [← baryPoint_one_zero_zero A B C]
  rw [complement_baryPoint A B C (by norm_num), sideMidpointA_eq_baryPoint]
  congr 1 <;> norm_num

/-- Homothety of ratio $-1/2$ centered at the centroid maps $A'_h$ to the altitude midpoint
$A'_m$. -/
theorem complement_isotomicAltitudeFootA (A B C : P) (h : AffineIndependent ℝ ![A, B, C]) :
    complement A B C (isotomicAltitudeFootA A B C) = altitudeMidpointA A B C := by
  have ha2 : ‖B -ᵥ C‖ ^ 2 ≠ 0 := (sq_norm_BC_pos' h).ne'
  have hBC := innerFactorB_add_innerFactorC A B C
  have hsum : (0 : ℝ) + innerFactorB A B C + innerFactorC A B C = ‖B -ᵥ C‖ ^ 2 := by linarith
  rw [isotomicAltitudeFootA_def, complement_baryPoint A B C (hsum.symm ▸ ha2),
    altitudeMidpointA_eq_baryPoint A B C h]
  congr 1 <;> linarith

/-- Homothety of ratio $-1/2$ centered at the centroid maps $B'_h$ to $B'_m$. -/
theorem complement_isotomicAltitudeFootB (A B C : P) (h : AffineIndependent ℝ ![A, B, C]) :
    complement A B C (isotomicAltitudeFootB A B C) = altitudeMidpointB A B C := by
  have hcyc : complement B C A (isotomicAltitudeFootA B C A) =
      complement A B C (isotomicAltitudeFootB A B C) := by
    rw [isotomicAltitudeFootA_cycle, complement_def, complement_def, baryPoint_cycle]
  rw [← hcyc, ← altitudeMidpointA_cycle]
  exact complement_isotomicAltitudeFootA B C A (affineIndependent_cycle h)

/-- Homothety of ratio $-1/2$ centered at the centroid maps $C'_h$ to $C'_m$. -/
theorem complement_isotomicAltitudeFootC (A B C : P) (h : AffineIndependent ℝ ![A, B, C]) :
    complement A B C (isotomicAltitudeFootC A B C) = altitudeMidpointC A B C := by
  have hcyc : complement B C A (isotomicAltitudeFootB B C A) =
      complement A B C (isotomicAltitudeFootC A B C) := by
    rw [isotomicAltitudeFootB_cycle, complement_def, complement_def, baryPoint_cycle]
  rw [← hcyc, ← altitudeMidpointB_cycle]
  exact complement_isotomicAltitudeFootB B C A (affineIndependent_cycle h)

/-- In a non-degenerate non-right triangle, the isotomic conjugate of the orthocenter has
homogeneous barycentric coordinates $(S_A, S_B, S_C)$. -/
theorem isotomicConjugate_baryOrthocenter {A B C : P} (h : AffineIndependent ℝ ![A, B, C])
    (hnr : IsNonRightTriangle A B C) :
    isotomicConjugate h (baryOrthocenter A B C) =
      baryPoint A B C (innerFactorA A B C) (innerFactorB A B C) (innerFactorC A B C) := by
  obtain ⟨hsA, hsB, hsC⟩ := (isNonRightTriangle_iff).mp hnr
  have hk : innerFactorA A B C * innerFactorB A B C * innerFactorC A B C ≠ 0 :=
    mul_ne_zero (mul_ne_zero hsA hsB) hsC
  rw [baryOrthocenter_def, isotomicConjugate_baryPoint h (orthocenter_weight_sum_pos h).ne',
    ← baryPoint_smul A B C hk (innerFactorA A B C) (innerFactorB A B C) (innerFactorC A B C)]
  congr 1 <;> ring

private theorem baryPoint_mem_line_vertex_opposite (A B C : P) {u v w : ℝ}
    (huvw : u + v + w ≠ 0) (hvw : v + w ≠ 0) :
    baryPoint A B C u v w ∈ line[ℝ, A, baryPoint A B C 0 v w] := by
  have hline : baryPoint A B C u v w =
      AffineMap.lineMap A (baryPoint A B C 0 v w) ((v + w) / (u + v + w)) := by
    apply eq_of_vsub_eq_zero
    rw [← vsub_sub_vsub_cancel_right _ _ A, AffineMap.lineMap_apply, vadd_vsub_assoc,
      baryPoint_vsub_right A B C A huvw, baryPoint_vsub_right A B C A (by simpa using hvw)]
    simp only [vsub_self, smul_zero, zero_add, smul_add, smul_smul]
    have hc1 : (u + v + w)⁻¹ * v - (v + w) / (u + v + w) * ((0 + v + w)⁻¹ * v) = 0 := by
      rw [zero_add]; field_simp [huvw, hvw]; ring
    have hc2 : (u + v + w)⁻¹ * w - (v + w) / (u + v + w) * ((0 + v + w)⁻¹ * w) = 0 := by
      rw [zero_add]; field_simp [huvw, hvw]; ring
    convert zero_smul_add_zero_smul (U := B -ᵥ A) (W := C -ᵥ A) hc1 hc2 using 1
    module
  rw [hline]; exact AffineMap.lineMap_mem_affineSpan_pair _ _ _

private theorem baryPoint_mem_line_vertex_opposite_B (A B C : P) {u v w : ℝ}
    (huvw : u + v + w ≠ 0) (hwu : w + u ≠ 0) :
    baryPoint A B C u v w ∈ line[ℝ, B, baryPoint A B C u 0 w] := by
  rw [← baryPoint_cycle A B C u v w, ← baryPoint_cycle A B C u 0 w]
  exact baryPoint_mem_line_vertex_opposite B C A
    (by convert huvw using 1; ring) (by convert hwu using 1)

private theorem baryPoint_mem_line_vertex_opposite_C (A B C : P) {u v w : ℝ}
    (huvw : u + v + w ≠ 0) (huv : u + v ≠ 0) :
    baryPoint A B C u v w ∈ line[ℝ, C, baryPoint A B C u v 0] := by
  rw [← baryPoint_cycle A B C u v w, ← baryPoint_cycle A B C u v 0]
  exact baryPoint_mem_line_vertex_opposite_B B C A
    (by convert huvw using 1; ring) (by convert huv using 1)

/-- The isotomic conjugate $H_m$ of the orthocenter lies on the cevian line $A A'_h$. -/
theorem isotomicConjugate_baryOrthocenter_mem_line_A {A B C : P}
    (h : AffineIndependent ℝ ![A, B, C]) (hnr : IsNonRightTriangle A B C) :
    isotomicConjugate h (baryOrthocenter A B C) ∈ line[ℝ, A, isotomicAltitudeFootA A B C] := by
  have hAB := innerFactorA_add_innerFactorB A B C
  have hCA := innerFactorC_add_innerFactorA A B C
  have hBC := innerFactorB_add_innerFactorC A B C
  have hsumS : innerFactorA A B C + innerFactorB A B C + innerFactorC A B C ≠ 0 := by
    have hpos := sum_side_sq_pos' h; linarith
  have hsumA : innerFactorB A B C + innerFactorC A B C ≠ 0 := by
    rw [hBC]; exact (sq_norm_BC_pos' h).ne'
  rw [isotomicConjugate_baryOrthocenter h hnr, isotomicAltitudeFootA_def]
  exact baryPoint_mem_line_vertex_opposite A B C hsumS hsumA

private theorem isNonRightTriangle_cycle {A B C : P} (hnr : IsNonRightTriangle A B C) :
    IsNonRightTriangle B C A := by
  rw [isNonRightTriangle_iff] at hnr ⊢
  rw [innerFactorA_cycle A B C, innerFactorB_cycle A B C, innerFactorC_cycle A B C]
  exact ⟨hnr.2.1, hnr.2.2, hnr.1⟩

private theorem isotomicConjugate_baryOrthocenter_cycle {A B C : P}
    (h : AffineIndependent ℝ ![A, B, C]) (hnr : IsNonRightTriangle A B C) :
    isotomicConjugate (affineIndependent_cycle h) (baryOrthocenter B C A) =
      isotomicConjugate h (baryOrthocenter A B C) := by
  rw [isotomicConjugate_baryOrthocenter (affineIndependent_cycle h) (isNonRightTriangle_cycle hnr),
    isotomicConjugate_baryOrthocenter h hnr, innerFactorA_cycle A B C, innerFactorB_cycle A B C,
    innerFactorC_cycle A B C, baryPoint_cycle A B C]

/-- The isotomic conjugate $H_m$ of the orthocenter lies on the cevian line $B B'_h$. -/
theorem isotomicConjugate_baryOrthocenter_mem_line_B {A B C : P}
    (h : AffineIndependent ℝ ![A, B, C]) (hnr : IsNonRightTriangle A B C) :
    isotomicConjugate h (baryOrthocenter A B C) ∈ line[ℝ, B, isotomicAltitudeFootB A B C] := by
  rw [← isotomicConjugate_baryOrthocenter_cycle h hnr, ← isotomicAltitudeFootA_cycle A B C]
  exact isotomicConjugate_baryOrthocenter_mem_line_A (affineIndependent_cycle h)
    (isNonRightTriangle_cycle hnr)

/-- The isotomic conjugate $H_m$ of the orthocenter lies on the cevian line $C C'_h$. -/
theorem isotomicConjugate_baryOrthocenter_mem_line_C {A B C : P}
    (h : AffineIndependent ℝ ![A, B, C]) (hnr : IsNonRightTriangle A B C) :
    isotomicConjugate h (baryOrthocenter A B C) ∈ line[ℝ, C, isotomicAltitudeFootC A B C] := by
  rw [← isotomicConjugate_baryOrthocenter_cycle h hnr, ← isotomicAltitudeFootB_cycle A B C]
  exact isotomicConjugate_baryOrthocenter_mem_line_B (affineIndependent_cycle h)
    (isNonRightTriangle_cycle hnr)

/-- Reflecting the cevian feet of $X = \mathrm{bary}_{A,B,C}(p, q, r)$ across the side midpoints
yields points $A', B', C'$ whose cevians $AA', BB', CC'$ pass through `isotomicConjugate h X`
(`\label{fig:20070_iconics}` I). -/
theorem isotomicConjugate_reflect_cevianFoot {A B C : P}
    (h : AffineIndependent ℝ ![A, B, C]) {p q r : ℝ}
    (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0) (hpqr : p + q + r ≠ 0)
    (hqr : q + r ≠ 0) (hrp : r + p ≠ 0) (hpq : p + q ≠ 0)
    (hsteiner : p * q + q * r + r * p ≠ 0) :
    let X := baryPoint A B C p q r
    let A' := baryPoint A B C 0 r q
    let B' := baryPoint A B C r 0 p
    let C' := baryPoint A B C q p 0
    midpoint ℝ (baryPoint A B C 0 q r) A' = sideMidpointA A B C ∧
      midpoint ℝ (baryPoint A B C p 0 r) B' = sideMidpointB A B C ∧
      midpoint ℝ (baryPoint A B C p q 0) C' = sideMidpointC A B C ∧
      isotomicConjugate h X ∈ line[ℝ, A, A'] ∧
      isotomicConjugate h X ∈ line[ℝ, B, B'] ∧
      isotomicConjugate h X ∈ line[ℝ, C, C'] := by
  have hsum : q * r + p * r + p * q ≠ 0 := by convert hsteiner using 1; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [midpoint_baryPoint_of_sum_eq A B C (by ring : (0 : ℝ) + q + r = 0 + r + q)
      (by convert hqr using 1; ring), sideMidpointA_eq_baryPoint, ← baryPoint_smul A B C hqr 0 1 1]
    congr 1 <;> ring
  · rw [midpoint_baryPoint_of_sum_eq A B C (by ring : p + 0 + r = r + 0 + p)
      (by convert hrp using 1; ring), sideMidpointB_eq_baryPoint, ← baryPoint_smul A B C hrp 1 0 1]
    congr 1 <;> ring
  · rw [midpoint_baryPoint_of_sum_eq A B C (by ring : p + q + 0 = q + p + 0)
      (by convert hpq using 1; ring), sideMidpointC_eq_baryPoint, ← baryPoint_smul A B C hpq 1 1 0]
    congr 1 <;> ring
  · rw [isotomicConjugate_baryPoint h hpqr, ← baryPoint_smul A B C hp 0 r q, mul_zero]
    exact baryPoint_mem_line_vertex_opposite A B C hsum
      (by convert mul_ne_zero hp hqr using 1; ring)
  · rw [isotomicConjugate_baryPoint h hpqr, ← baryPoint_smul A B C hq r 0 p, mul_zero,
      mul_comm p q]
    exact baryPoint_mem_line_vertex_opposite_B A B C (by convert hsum using 1; ring)
      (by convert mul_ne_zero hq hrp using 1; ring)
  · rw [isotomicConjugate_baryPoint h hpqr, ← baryPoint_smul A B C hr q p 0, mul_zero,
      mul_comm r q, mul_comm r p]
    exact baryPoint_mem_line_vertex_opposite_C A B C (by convert hsum using 1)
      (by convert mul_ne_zero hr hpq using 1; ring)

/-- In any non-degenerate non-right triangle, the Lemoine point `symmedianPoint A B C` is the
complement of the isotomic conjugate of the orthocenter `baryOrthocenter A B C`. -/
theorem thm_anticomplement {A B C : P} (h : AffineIndependent ℝ ![A, B, C])
    (hnr : IsNonRightTriangle A B C) :
    symmedianPoint A B C = complement A B C (isotomicConjugate h (baryOrthocenter A B C)) := by
  have hAB := innerFactorA_add_innerFactorB A B C
  have hCA := innerFactorC_add_innerFactorA A B C
  have hBC := innerFactorB_add_innerFactorC A B C
  have hsumS : innerFactorA A B C + innerFactorB A B C + innerFactorC A B C ≠ 0 := by
    have hpos := sum_side_sq_pos' h; linarith
  rw [isotomicConjugate_baryOrthocenter h hnr, complement_baryPoint A B C hsumS,
    symmedianPoint_def]
  congr 1 <;> linarith

/-- Triangle-bundled form of `thm_anticomplement` using `T.orthocenter`. -/
theorem thm_anticomplement_triangle (T : Affine.Triangle ℝ P)
    (hnr : IsNonRightTriangle (T.points 0) (T.points 1) (T.points 2)) :
    symmedianPoint (T.points 0) (T.points 1) (T.points 2) =
      complement (T.points 0) (T.points 1) (T.points 2)
        (isotomicConjugate (triangle_affineIndependent T) T.orthocenter) := by
  rw [← baryOrthocenter_eq_orthocenter T]
  exact thm_anticomplement (triangle_affineIndependent T) hnr

private theorem sideMidpointA_ne_altitudeMidpointA {A B C : P}
    (h : AffineIndependent ℝ ![A, B, C]) :
    sideMidpointA A B C ≠ altitudeMidpointA A B C := by
  intro heq
  have ha2 := sq_norm_BC_pos' h
  have hBC := innerFactorB_add_innerFactorC A B C
  have hsum : ‖B -ᵥ C‖ ^ 2 + innerFactorC A B C + innerFactorB A B C ≠ 0 := by linarith
  rw [sideMidpointA_eq_baryPoint, altitudeMidpointA_eq_baryPoint A B C h,
    baryPoint_eq_baryPoint_iff h (by norm_num) hsum] at heq
  rcases heq with ⟨k, hk, hkx, _, _⟩
  exact (mul_eq_zero.mp hkx.symm).elim hk ha2.ne'

/-- Exact non-obtuse characterization of `\label{lema:Isotomico}`: `symmedianPoint A B C` lies on
the closed segment `[sideMidpointA A B C, altitudeMidpointA A B C]` iff `0 ≤ innerFactorA A B C`. -/
theorem lemma_isotomico_segment_A_iff {A B C : P} (h : AffineIndependent ℝ ![A, B, C]) :
    symmedianPoint A B C ∈
      AffineMap.lineMap (sideMidpointA A B C) (altitudeMidpointA A B C) '' Set.Icc (0 : ℝ) 1 ↔
      0 ≤ innerFactorA A B C := by
  refine ⟨fun ⟨s, ⟨_, hs1⟩, hs⟩ ↦ ?_, lemma_isotomico_segment_A h⟩
  rw [symmedianPoint_eq_lineMap_sideMidpointA_altitudeMidpointA A B C h] at hs
  have hsub : (s - 2 * ‖B -ᵥ C‖ ^ 2 / (‖B -ᵥ C‖ ^ 2 + ‖C -ᵥ A‖ ^ 2 + ‖A -ᵥ B‖ ^ 2)) •
      (altitudeMidpointA A B C -ᵥ sideMidpointA A B C) = 0 := by
    have hv := congrArg (· -ᵥ sideMidpointA A B C) hs
    simp only [AffineMap.lineMap_apply, vadd_vsub] at hv; rw [sub_smul, hv, sub_self]
  have hst : s = 2 * ‖B -ᵥ C‖ ^ 2 / (‖B -ᵥ C‖ ^ 2 + ‖C -ᵥ A‖ ^ 2 + ‖A -ᵥ B‖ ^ 2) :=
    sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right
      (vsub_ne_zero.mpr (sideMidpointA_ne_altitudeMidpointA h).symm))
  rw [hst, div_le_one (sum_side_sq_pos' h)] at hs1
  have hA := two_mul_innerFactorA A B C
  rw [dist_eq_norm_vsub V A B, dist_eq_norm_vsub V C A, dist_eq_norm_vsub V B C] at hA; linarith

/-- Exact non-obtuse closed-segment characterization at vertex $B$. -/
theorem lemma_isotomico_segment_B_iff {A B C : P} (h : AffineIndependent ℝ ![A, B, C]) :
    symmedianPoint A B C ∈
      AffineMap.lineMap (sideMidpointB A B C) (altitudeMidpointB A B C) '' Set.Icc (0 : ℝ) 1 ↔
      0 ≤ innerFactorB A B C := by
  rw [← symmedianPoint_cycle, ← sideMidpointA_cycle A B C, ← altitudeMidpointA_cycle A B C,
    ← innerFactorA_cycle A B C]
  exact lemma_isotomico_segment_A_iff (affineIndependent_cycle h)

/-- Exact non-obtuse closed-segment characterization at vertex $C$. -/
theorem lemma_isotomico_segment_C_iff {A B C : P} (h : AffineIndependent ℝ ![A, B, C]) :
    symmedianPoint A B C ∈
      AffineMap.lineMap (sideMidpointC A B C) (altitudeMidpointC A B C) '' Set.Icc (0 : ℝ) 1 ↔
      0 ≤ innerFactorC A B C := by
  rw [← symmedianPoint_cycle, ← sideMidpointB_cycle A B C, ← altitudeMidpointB_cycle A B C,
    ← innerFactorB_cycle A B C]
  exact lemma_isotomico_segment_B_iff (affineIndependent_cycle h)

/-- Explicit obtuse-angle counterexample to `\label{lema:Isotomico}`: for $A = (0, 0)$,
$B = (1, 0)$, $C = (-1, 1)$, `symmedianPoint A B C` lies outside the closed segment $[M_a, A'_m]$.
-/
theorem obtuse_counterexample_isotomico_segment :
    let A : EuclideanSpace ℝ (Fin 2) := !₂[0, 0]
    let B : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    let C : EuclideanSpace ℝ (Fin 2) := !₂[-1, 1]
    AffineIndependent ℝ ![A, B, C] ∧
      symmedianPoint A B C ∉
        AffineMap.lineMap (sideMidpointA A B C) (altitudeMidpointA A B C) '' Set.Icc (0 : ℝ) 1 := by
  intro A B C
  have hind : AffineIndependent ℝ ![A, B, C] := by
    rw [affineIndependent_fin_three_iff_linearIndependent_vsub, Fintype.linearIndependent_iff]
    intro g hg
    have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) hg
    have h1 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 1) hg
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, vsub_eq_sub, PiLp.sub_apply, smul_eq_mul,
      A, B, C] at h0 h1
    intro i; fin_cases i <;> simp <;> linarith
  refine ⟨hind, fun hmem ↦ ?_⟩
  have hsA := (lemma_isotomico_segment_A_iff hind).mp hmem
  rw [innerFactorA_apply, PiLp.inner_apply] at hsA
  simp only [Fin.sum_univ_two, RCLike.inner_apply, conj_trivial, vsub_eq_sub, PiLp.sub_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, A, B, C] at hsA
  norm_num at hsA

private theorem complement_vsub_complement (A B C X Y : P) :
    complement A B C Y -ᵥ complement A B C X = (-1 / 2 : ℝ) • (Y -ᵥ X) := by
  rw [complement_def, complement_def, vadd_vsub_vadd_cancel_right, ← smul_sub,
    vsub_sub_vsub_cancel_right]

private theorem complement_cycle (A B C X : P) : complement B C A X = complement A B C X := by
  rw [complement_def, complement_def, baryPoint_cycle]

/-- Mid-base homothety relation Eq. `(1)` (`\label{caso2}`):
$\overrightarrow{M_a A'_m} = -\frac{1}{2} \overrightarrow{A A'_h}$. -/
theorem midbase_vsub_altitudeMidpointA (A B C : P) (h : AffineIndependent ℝ ![A, B, C]) :
    altitudeMidpointA A B C -ᵥ sideMidpointA A B C =
      (-1 / 2 : ℝ) • (isotomicAltitudeFootA A B C -ᵥ A) := by
  rw [← complement_isotomicAltitudeFootA A B C h, ← complement_vertexA A B C]
  exact complement_vsub_complement A B C A (isotomicAltitudeFootA A B C)

/-- The homothety `complement A B C` maps the cevian line $A A'_h$ into $M_a A'_m$. -/
theorem complement_mem_line_sideMidpointA_altitudeMidpointA {A B C X : P}
    (h : AffineIndependent ℝ ![A, B, C]) (hX : X ∈ line[ℝ, A, isotomicAltitudeFootA A B C]) :
    complement A B C X ∈ line[ℝ, sideMidpointA A B C, altitudeMidpointA A B C] := by
  rw [← AffineSubspace.vsub_right_mem_direction_iff_mem (left_mem_affineSpan_pair ℝ A _),
    direction_affineSpan, vectorSpan_pair_rev, Submodule.mem_span_singleton] at hX
  rcases hX with ⟨t, ht⟩
  rw [← AffineSubspace.vsub_right_mem_direction_iff_mem (left_mem_affineSpan_pair ℝ _ _),
    direction_affineSpan, vectorSpan_pair_rev, Submodule.mem_span_singleton]
  exact ⟨t, by
    rw [← complement_vertexA A B C, complement_vsub_complement, ← ht, smul_comm,
      complement_vertexA, midbase_vsub_altitudeMidpointA A B C h]⟩

/-- The homothety `complement A B C` maps the cevian line $B B'_h$ into $M_b B'_m$. -/
theorem complement_mem_line_sideMidpointB_altitudeMidpointB {A B C X : P}
    (h : AffineIndependent ℝ ![A, B, C]) (hX : X ∈ line[ℝ, B, isotomicAltitudeFootB A B C]) :
    complement A B C X ∈ line[ℝ, sideMidpointB A B C, altitudeMidpointB A B C] := by
  rw [← isotomicAltitudeFootA_cycle A B C] at hX
  rw [← complement_cycle, ← sideMidpointA_cycle A B C, ← altitudeMidpointA_cycle A B C]
  exact complement_mem_line_sideMidpointA_altitudeMidpointA (affineIndependent_cycle h) hX

/-- The homothety `complement A B C` maps the cevian line $C C'_h$ into $M_c C'_m$. -/
theorem complement_mem_line_sideMidpointC_altitudeMidpointC {A B C X : P}
    (h : AffineIndependent ℝ ![A, B, C]) (hX : X ∈ line[ℝ, C, isotomicAltitudeFootC A B C]) :
    complement A B C X ∈ line[ℝ, sideMidpointC A B C, altitudeMidpointC A B C] := by
  rw [← isotomicAltitudeFootB_cycle A B C] at hX
  rw [← complement_cycle, ← sideMidpointB_cycle A B C, ← altitudeMidpointB_cycle A B C]
  exact complement_mem_line_sideMidpointB_altitudeMidpointB (affineIndependent_cycle h) hX

/-- Homogeneous barycentric equation of the line $M_a A'_m$. -/
theorem line_sideMidpointA_altitudeMidpointA_eq_baryLine {A B C : P}
    (h : AffineIndependent ℝ ![A, B, C]) :
    line[ℝ, sideMidpointA A B C, altitudeMidpointA A B C] =
      baryLine h (‖A -ᵥ B‖ ^ 2 - ‖C -ᵥ A‖ ^ 2) (‖B -ᵥ C‖ ^ 2) (-(‖B -ᵥ C‖ ^ 2)) := by
  have hsum2 : ‖B -ᵥ C‖ ^ 2 + innerFactorC A B C + innerFactorB A B C ≠ 0 := by
    linarith only [innerFactorB_add_innerFactorC A B C, sq_norm_BC_pos' h]
  have hcr := baryLine_baryCross_eq_line h (by norm_num : (0 : ℝ) + 1 + 1 ≠ 0) hsum2 (by
    rw [← sideMidpointA_eq_baryPoint, ← altitudeMidpointA_eq_baryPoint A B C h]
    exact sideMidpointA_ne_altitudeMidpointA h)
  rw [← sideMidpointA_eq_baryPoint, ← altitudeMidpointA_eq_baryPoint A B C h] at hcr
  rw [← hcr]; congr 1
  · have hB := two_mul_innerFactorB A B C; have hC := two_mul_innerFactorC A B C
    rw [dist_eq_norm_vsub V B C, dist_eq_norm_vsub V A B, dist_eq_norm_vsub V C A] at hB hC
    simp only [baryCross_fst]; linarith
  all_goals simp only [baryCross_snd_fst, baryCross_snd_snd]; ring

/-- Homogeneous barycentric equation of the line $M_b B'_m$. -/
theorem line_sideMidpointB_altitudeMidpointB_eq_baryLine {A B C : P}
    (h : AffineIndependent ℝ ![A, B, C]) :
    line[ℝ, sideMidpointB A B C, altitudeMidpointB A B C] =
      baryLine h (-(‖C -ᵥ A‖ ^ 2)) (‖B -ᵥ C‖ ^ 2 - ‖A -ᵥ B‖ ^ 2) (‖C -ᵥ A‖ ^ 2) := by
  have hne : sideMidpointB A B C ≠ altitudeMidpointB A B C := by
    rw [← sideMidpointA_cycle A B C, ← altitudeMidpointA_cycle A B C]
    exact sideMidpointA_ne_altitudeMidpointA (affineIndependent_cycle h)
  have hsum2 : innerFactorC A B C + ‖C -ᵥ A‖ ^ 2 + innerFactorA A B C ≠ 0 := by
    linarith only [innerFactorC_add_innerFactorA A B C, sq_norm_CA_pos' h]
  have hcr := baryLine_baryCross_eq_line h (by norm_num : (1 : ℝ) + 0 + 1 ≠ 0) hsum2 (by
    rw [← sideMidpointB_eq_baryPoint, ← altitudeMidpointB_eq_baryPoint A B C h]; exact hne)
  rw [← sideMidpointB_eq_baryPoint, ← altitudeMidpointB_eq_baryPoint A B C h] at hcr
  rw [← hcr]; congr 1
  · simp only [baryCross_fst]; ring
  · have hC := two_mul_innerFactorC A B C; have hA := two_mul_innerFactorA A B C
    rw [dist_eq_norm_vsub V B C, dist_eq_norm_vsub V A B, dist_eq_norm_vsub V C A] at hC hA
    simp only [baryCross_snd_fst]; linarith
  · simp only [baryCross_snd_snd]; ring

/-- Synthetic homothety proof of Theorem 2 (`\label{thm:anticomplement}`): the complement of
`isotomicConjugate h (baryOrthocenter A B C)` lies on both $M_a A'_m$ and $M_b B'_m$, whose
unique intersection is `symmedianPoint A B C`. -/
theorem thm_anticomplement_via_homothety {A B C : P} (h : AffineIndependent ℝ ![A, B, C])
    (hnr : IsNonRightTriangle A B C) :
    complement A B C (isotomicConjugate h (baryOrthocenter A B C)) = symmedianPoint A B C := by
  set a2 := ‖B -ᵥ C‖ ^ 2; set b2 := ‖C -ᵥ A‖ ^ 2; set c2 := ‖A -ᵥ B‖ ^ 2
  have hnp : ¬ AreBaryParallel (c2 - b2) a2 (-a2) (-b2) (a2 - c2) b2 := by
    rw [areBaryParallel_iff, baryDet3_apply]
    have hC := two_mul_innerFactorC A B C
    rw [dist_eq_norm_vsub V C A, dist_eq_norm_vsub V B C, dist_eq_norm_vsub V A B] at hC
    have hdet : 1 * (a2 * b2 - -a2 * (a2 - c2)) + 1 * (-a2 * -b2 - (c2 - b2) * b2) +
        1 * ((c2 - b2) * (a2 - c2) - a2 * -b2) =
        (2 * innerFactorC A B C) * (a2 + b2 + c2) := by
      dsimp [a2, b2, c2]; linear_combination -(a2 + b2 + c2) * hC
    rw [hdet]
    exact mul_ne_zero (mul_ne_zero two_ne_zero ((isNonRightTriangle_iff).mp hnr).2.2)
      (sum_side_sq_pos' h).ne'
  have hinter := baryLine_inter_baryLine_eq_singleton h hnp
  rw [← line_sideMidpointA_altitudeMidpointA_eq_baryLine h,
    ← line_sideMidpointB_altitudeMidpointB_eq_baryLine h] at hinter
  have hHm : complement A B C (isotomicConjugate h (baryOrthocenter A B C)) ∈
      (line[ℝ, sideMidpointA A B C, altitudeMidpointA A B C] : Set P) ∩
        (line[ℝ, sideMidpointB A B C, altitudeMidpointB A B C] : Set P) :=
    ⟨complement_mem_line_sideMidpointA_altitudeMidpointA h
        (isotomicConjugate_baryOrthocenter_mem_line_A h hnr),
      complement_mem_line_sideMidpointB_altitudeMidpointB h
        (isotomicConjugate_baryOrthocenter_mem_line_B h hnr)⟩
  have hKm : symmedianPoint A B C ∈
      (line[ℝ, sideMidpointA A B C, altitudeMidpointA A B C] : Set P) ∩
        (line[ℝ, sideMidpointB A B C, altitudeMidpointB A B C] : Set P) :=
    ⟨lemma_isotomico_A A B C h, lemma_isotomico_B A B C h⟩
  rw [hinter, Set.mem_singleton_iff] at hHm hKm
  exact hHm.trans hKm.symm

end LemoineProperties

end Papers.arxiv_2201_05631
