module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Emily Frost, Dylan Helliwell, and Suki Shergill, "A new perspective on taxicab conic sections",
arXiv:2207.07865, https://arxiv.org/abs/2207.07865. Original paper copyright (c) 2022 Emily
Frost, Dylan Helliwell, and Suki Shergill, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2207_07865.SectionConstruction
import Mathlib.Tactic.FinCases

/-!
# Section 4.4 (Part 1): Vertex Positions Relative to `P^S` and `a`

This module formalizes the vertex-positioning results of Section 4.4 of *A new perspective on
taxicab conic sections* (`arXiv:2207.07865`, Section `\ref{sectioncarsec}`): denominator and
parameter product identities, criteria for finite/infinite vertices and same/opposite sides of
`P^S`, and Lemma `\label{vertexpositionlemma}`.

## Main declarations

* `vertexDenom_mul_opp`, `nonhorizontalVertex_param_mul`, `coneLinearVal_nonhorizontalVertex_mul`:
  exact algebraic identities for pairs of vertices `v^{i±}` on a reference line `ρ^i`.
* `sameSideOfSlicePlane_vertices_iff`, `oppositeSidesOfSlicePlane_vertices_iff`,
  `isFiniteVertex_both_iff`, `exists_isInfiniteVertex_iff`: threshold criteria in terms of
  `|coneLinearVal A (refDirection a i)|` and `planeMaxNorm A / κ`.
* `existsUnique_nonhorizontalVertex_mem_openSegment`,
  `existsUnique_nonhorizontalVertex_mem_segment`, `mem_openSegment_vertices_iff_sameSide`,
  `not_mem_openSegment_vertices_iff_oppositeSides`,
  `oppositeSidesOfSlicePlane_vertices_iff_same_activeRay`: Lemma `\label{vertexpositionlemma}` and
  its segment/ray equivalences.

## Source correspondence

* Section 4.4: all declarations in this module.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2207_07865

open Metric Set

section VertexPositions

private lemma refDirection_ne_zero_of_isActiveRefLine {a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (ha2 : a 2 = 1) {i : Fin 3} (hact : IsActiveRefLine a i) : refDirection a i ≠ 0 := by
  fin_cases i
  · exact fun h ↦ by simpa using congrArg (· 0) h
  · exact fun h ↦ by simpa using congrArg (· 1) h
  · exact (ne_zero_of_isActiveRefLine_two ha2 hact).elim
      (fun h0 h ↦ h0 (by simpa using congrArg (· 0) h))
      (fun h1 h ↦ h1 (by simpa using congrArg (· 1) h))

private lemma add_smul_eq_add_smul_iff {a u : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (hu : u ≠ 0)
    {s t : ℝ} : a + s • u = a + t • u ↔ s = t :=
  ⟨fun h ↦ sub_eq_zero.mp ((smul_eq_zero.mp
    (by rw [sub_smul, sub_eq_zero]; exact add_left_cancel h)).resolve_right hu),
    fun h ↦ by rw [h]⟩

private lemma signReal_of_ne {a b : Bool} (h : a ≠ b) : signReal a = -signReal b := by
  cases a <;> cases b <;> simp_all

/-- Exact denominator product identity `(q - c_i)(-q - c_i) = -(q^2 - c_i^2)`. -/
theorem vertexDenom_mul_opp (a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (κ : ℝ) (i : Fin 3) :
    vertexDenom a A κ i true * vertexDenom a A κ i false =
      -((planeMaxNorm A / κ) ^ 2 - (coneLinearVal A (refDirection a i)) ^ 2) := by
  rw [vertexDenom_def, vertexDenom_def, signReal_true, signReal_false]; ring

/-- Exact product of signed parameters `t⁺ * t⁻ = -D^2 / (q^2 - c_i^2)` on `ρ^i`. -/
theorem nonhorizontalVertex_param_mul (a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (κ : ℝ) (i : Fin 3) :
    (coneLinearVal A a / vertexDenom a A κ i true) *
        (coneLinearVal A a / vertexDenom a A κ i false) =
      -(coneLinearVal A a) ^ 2 /
        ((planeMaxNorm A / κ) ^ 2 - (coneLinearVal A (refDirection a i)) ^ 2) := by
  rw [div_mul_div_comm, vertexDenom_mul_opp, div_neg, neg_div]; ring

/-- Exact product `L(v^{i+}) * L(v^{i-}) = D^2 q^2 / (q^2 - c_i^2)` measuring slice-plane
separation. -/
theorem coneLinearVal_nonhorizontalVertex_mul {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} {κ : ℝ}
    {i : Fin 3} (hfinT : IsFiniteVertex a A κ i true) (hfinF : IsFiniteVertex a A κ i false) :
    coneLinearVal A (nonhorizontalVertex a A κ i true) *
        coneLinearVal A (nonhorizontalVertex a A κ i false) =
      (coneLinearVal A a) ^ 2 * (planeMaxNorm A / κ) ^ 2 /
        ((planeMaxNorm A / κ) ^ 2 - (coneLinearVal A (refDirection a i)) ^ 2) := by
  rw [coneLinearVal_nonhorizontalVertex κ i true hfinT,
    coneLinearVal_nonhorizontalVertex κ i false hfinF,
    div_mul_div_comm, vertexDenom_mul_opp, signReal_true, signReal_false, div_neg]; ring

/-- Two finite vertices `v^{i±}` lie on the same side of `P^S` if and only if
`|coneLinearVal A (refDirection a i)| < planeMaxNorm A / κ`. -/
theorem sameSideOfSlicePlane_vertices_iff {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (hA : A ≠ 0)
    {κ : ℝ} (hκ : 0 < κ) (hdeg : IsNondegenerateCone A a) {i : Fin 3}
    (hfinT : IsFiniteVertex a A κ i true) (hfinF : IsFiniteVertex a A κ i false) :
    SameSideOfSlicePlane A (nonhorizontalVertex a A κ i true)
        (nonhorizontalVertex a A κ i false) ↔
      |coneLinearVal A (refDirection a i)| < planeMaxNorm A / κ := by
  have hq : 0 < planeMaxNorm A / κ := div_pos ((planeMaxNorm_pos_iff A).mpr hA) hκ
  have hD : coneLinearVal A a ≠ 0 := (isNondegenerateCone_iff_coneLinearVal_ne_zero A a).mp hdeg
  rw [sameSideOfSlicePlane_def, coneLinearVal_nonhorizontalVertex_mul hfinT hfinF,
    div_pos_iff_of_pos_left (mul_pos (sq_pos_of_ne_zero hD) (sq_pos_of_ne_zero hq.ne')),
    sub_pos, sq_lt_sq, abs_of_pos hq]

/-- Two finite vertices `v^{i±}` lie on opposite sides of `P^S` if and only if
`planeMaxNorm A / κ < |coneLinearVal A (refDirection a i)|`. -/
theorem oppositeSidesOfSlicePlane_vertices_iff {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (hA : A ≠ 0)
    {κ : ℝ} (hκ : 0 < κ) (hdeg : IsNondegenerateCone A a) {i : Fin 3}
    (hfinT : IsFiniteVertex a A κ i true) (hfinF : IsFiniteVertex a A κ i false) :
    OppositeSidesOfSlicePlane A (nonhorizontalVertex a A κ i true)
        (nonhorizontalVertex a A κ i false) ↔
      planeMaxNorm A / κ < |coneLinearVal A (refDirection a i)| := by
  have hq : 0 < planeMaxNorm A / κ := div_pos ((planeMaxNorm_pos_iff A).mpr hA) hκ
  have hnum : 0 < (coneLinearVal A a) ^ 2 * (planeMaxNorm A / κ) ^ 2 :=
    mul_pos (sq_pos_of_ne_zero ((isNondegenerateCone_iff_coneLinearVal_ne_zero A a).mp hdeg))
      (sq_pos_of_ne_zero hq.ne')
  rw [oppositeSidesOfSlicePlane_def, coneLinearVal_nonhorizontalVertex_mul hfinT hfinF,
    div_neg_iff, sub_neg, sq_lt_sq, abs_of_pos hq]
  exact ⟨fun h ↦ h.elim (·.2) fun p ↦ absurd p.1 hnum.not_gt, fun h ↦ Or.inl ⟨hnum, h⟩⟩

/-- Both vertices `v^{i±}` on `ρ^i` are finite if and only if
`|coneLinearVal A (refDirection a i)| ≠ planeMaxNorm A / κ`. -/
theorem isFiniteVertex_both_iff {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (hA : A ≠ 0) {κ : ℝ}
    (hκ : 0 < κ) (i : Fin 3) :
    IsFiniteVertex a A κ i true ∧ IsFiniteVertex a A κ i false ↔
      |coneLinearVal A (refDirection a i)| ≠ planeMaxNorm A / κ := by
  have hq : 0 < planeMaxNorm A / κ := div_pos ((planeMaxNorm_pos_iff A).mpr hA) hκ
  rw [isFiniteVertex_def, isFiniteVertex_def, vertexDenom_def, vertexDenom_def,
    signReal_true, signReal_false]
  refine ⟨fun ⟨hT, hF⟩ habs ↦ ?_, fun hne ↦ ⟨fun hT ↦ hne ?_, fun hF ↦ hne ?_⟩⟩
  · rcases (abs_eq hq.le).mp habs with heq | heq <;> [apply hT; apply hF] <;> linarith
  · rw [show coneLinearVal A (refDirection a i) = planeMaxNorm A / κ by linarith, abs_of_pos hq]
  · rw [show coneLinearVal A (refDirection a i) = -(planeMaxNorm A / κ) by linarith, abs_neg,
      abs_of_pos hq]

/-- One of the vertices `v^{i±}` on `ρ^i` lies at infinity if and only if
`|coneLinearVal A (refDirection a i)| = planeMaxNorm A / κ`. -/
theorem exists_isInfiniteVertex_iff {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (hA : A ≠ 0) {κ : ℝ}
    (hκ : 0 < κ) (i : Fin 3) :
    (∃ s : Bool, IsInfiniteVertex a A κ i s) ↔
      |coneLinearVal A (refDirection a i)| = planeMaxNorm A / κ := by
  have hq : 0 < planeMaxNorm A / κ := div_pos ((planeMaxNorm_pos_iff A).mpr hA) hκ
  constructor
  · rintro ⟨s, hs⟩; rw [isInfiniteVertex_def, vertexDenom_def] at hs
    rw [show coneLinearVal A (refDirection a i) = signReal s * (planeMaxNorm A / κ) by linarith,
      abs_mul, abs_signReal, one_mul, abs_of_pos hq]
  · intro habs; rcases (abs_eq hq.le).mp habs with hc | hc
    · exact ⟨true, by rw [isInfiniteVertex_def, vertexDenom_def, signReal_true]; linarith⟩
    · exact ⟨false, by rw [isInfiniteVertex_def, vertexDenom_def, signReal_false]; linarith⟩

private lemma nonhorizontalVertex_mem_segment_unique {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (ha2 : a 2 = 1) (hA : A ≠ 0) {κ : ℝ} (hκ : 0 < κ) (hdeg : IsNondegenerateCone A a)
    {i : Fin 3} (hact : IsActiveRefLine a i) {p : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (hp : p ∈ refLine a i ∩ planeSliceLine A) :
    let s₀ : Bool := decide (coneLinearVal A (refDirection a i) < 0)
    IsFiniteVertex a A κ i s₀ ∧ nonhorizontalVertex a A κ i s₀ ∈ openSegment ℝ p a ∧
      ∀ s : Bool, IsFiniteVertex a A κ i s →
        nonhorizontalVertex a A κ i s ∈ segment ℝ p a → s = s₀ := by
  have hq : 0 < planeMaxNorm A / κ := div_pos ((planeMaxNorm_pos_iff A).mpr hA) hκ
  have hD : coneLinearVal A a ≠ 0 := (isNondegenerateCone_iff_coneLinearVal_ne_zero A a).mp hdeg
  have hu : refDirection a i ≠ 0 := refDirection_ne_zero_of_isActiveRefLine ha2 hact
  obtain ⟨tp, rfl⟩ := exists_param_of_mem_refLine ha2 hact hp.1
  have hpL := (coneLinearVal_eq_zero_iff_mem_planeSliceLine hp.1.2).mpr hp.2
  rw [coneLinearVal_add, coneLinearVal_smul] at hpL
  set c := coneLinearVal A (refDirection a i)
  set D := coneLinearVal A a; set q := planeMaxNorm A / κ
  have hc_ne : c ≠ 0 := fun h0 ↦ by rw [h0, mul_zero, add_zero] at hpL; exact hD hpL
  have htp : tp = -D / c := eq_div_of_mul_eq hc_ne (by linarith)
  let s₀ : Bool := decide (c < 0)
  have hs₀_mul : signReal s₀ * c = -|c| := by
    rcases lt_or_gt_of_ne hc_ne with h | h <;>
      simp [s₀, h, not_lt.mpr h.le, abs_of_neg, abs_of_pos]
  have hs₀_abs : signReal s₀ * |c| = -c := by
    have h1 := signReal_mul_self s₀; linear_combination signReal s₀ * hs₀_mul - c * h1
  have hden0_eq : vertexDenom a A κ i s₀ = signReal s₀ * (q + |c|) := by
    rw [vertexDenom_def]; linear_combination -hs₀_abs
  have hden0 : IsFiniteVertex a A κ i s₀ := by
    rw [isFiniteVertex_def, hden0_eq]; exact mul_ne_zero (signReal_ne_zero _) (by positivity)
  have hmem0 : nonhorizontalVertex a A κ i s₀ ∈ openSegment ℝ (a + tp • refDirection a i) a := by
    rw [openSegment_eq_image]; refine ⟨q / (q + |c|), ⟨div_pos hq (by positivity),
      (div_lt_one (by positivity)).mpr (by linarith [abs_pos.mpr hc_ne])⟩, ?_⟩
    dsimp only; have hqc : q + |c| ≠ 0 := by positivity
    rw [show (1 - q / (q + |c|)) • (a + tp • refDirection a i) + (q / (q + |c|)) • a =
        a + ((1 - q / (q + |c|)) * tp) • refDirection a i by module,
      nonhorizontalVertex_def, add_smul_eq_add_smul_iff hu, htp, hden0_eq, one_sub_div hqc,
      add_sub_cancel_left]
    field_simp [hqc, hc_ne, signReal_ne_zero s₀]; linear_combination -D * hs₀_abs
  refine ⟨hden0, hmem0, fun s hfin hs_seg ↦ ?_⟩; by_contra hne
  rw [segment_eq_image] at hs_seg; obtain ⟨θ, ⟨hθ0, hθ1⟩, hpt⟩ := hs_seg; dsimp only at hpt
  rw [show (1 - θ) • (a + tp • refDirection a i) + θ • a =
      a + ((1 - θ) * tp) • refDirection a i by module,
    nonhorizontalVertex_def, add_smul_eq_add_smul_iff hu, htp] at hpt
  have hfin' : vertexDenom a A κ i s ≠ 0 := hfin
  field_simp [hc_ne, hfin'] at hpt
  have hcross : (1 - θ) * vertexDenom a A κ i s = -c :=
    mul_left_cancel₀ hD (by linear_combination -hpt)
  have hsc : signReal s * c = |c| := by rw [signReal_of_ne hne, neg_mul, hs₀_mul, neg_neg]
  have hs_den : signReal s * vertexDenom a A κ i s = q - |c| := by
    rw [vertexDenom_def]; linear_combination q * signReal_mul_self s - hsc
  have hzero : (1 - θ) * q + θ * |c| = 0 := by
    linear_combination signReal s * hcross - (1 - θ) * hs_den - hsc
  have h1θ : 1 - θ = 0 := le_antisymm
    (nonpos_of_mul_nonpos_left (by nlinarith [abs_nonneg c]) hq) (sub_nonneg.mpr hθ1)
  nlinarith [abs_pos.mpr hc_ne]

/-- Lemma `\label{vertexpositionlemma}` (Part 1, open segment): on an active reference line `ρ^i`
meeting `P^S` at `p`, exactly one of `v^{i±}` is finite and lies in `openSegment ℝ p a`. -/
theorem existsUnique_nonhorizontalVertex_mem_openSegment {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (ha2 : a 2 = 1) (hA : A ≠ 0) {κ : ℝ} (hκ : 0 < κ) (hdeg : IsNondegenerateCone A a)
    {i : Fin 3} (hact : IsActiveRefLine a i) {p : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (hp : p ∈ refLine a i ∩ planeSliceLine A) :
    ∃! s : Bool, IsFiniteVertex a A κ i s ∧
      nonhorizontalVertex a A κ i s ∈ openSegment ℝ p a := by
  obtain ⟨hfin, hmem, huniq⟩ := nonhorizontalVertex_mem_segment_unique ha2 hA hκ hdeg hact hp
  exact ⟨_, ⟨hfin, hmem⟩, fun s ⟨hsf, hsm⟩ ↦ huniq s hsf (openSegment_subset_segment ℝ p a hsm)⟩

/-- Lemma `\label{vertexpositionlemma}` (Part 1, closed segment): on an active reference line
`ρ^i` meeting `P^S` at `p`, exactly one of `v^{i±}` is finite and lies in `segment ℝ p a`. -/
theorem existsUnique_nonhorizontalVertex_mem_segment {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (ha2 : a 2 = 1) (hA : A ≠ 0) {κ : ℝ} (hκ : 0 < κ) (hdeg : IsNondegenerateCone A a)
    {i : Fin 3} (hact : IsActiveRefLine a i) {p : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (hp : p ∈ refLine a i ∩ planeSliceLine A) :
    ∃! s : Bool, IsFiniteVertex a A κ i s ∧
      nonhorizontalVertex a A κ i s ∈ segment ℝ p a := by
  obtain ⟨hfin, hmem, huniq⟩ := nonhorizontalVertex_mem_segment_unique ha2 hA hκ hdeg hact hp
  exact ⟨_, ⟨hfin, openSegment_subset_segment ℝ p a hmem⟩, fun s ⟨hsf, hsm⟩ ↦ huniq s hsf hsm⟩

/-- Lemma `\label{vertexpositionlemma}` (Part 2): when both `v^{i±}` are finite, `a` lies between
them on `ρ^i` (`a ∈ openSegment ℝ v^{i+} v^{i-}`) if and only if they lie on the same side of
`P^S`. -/
theorem mem_openSegment_vertices_iff_sameSide {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (hA : A ≠ 0)
    {κ : ℝ} (hκ : 0 < κ) (hdeg : IsNondegenerateCone A a) {i : Fin 3}
    (hfinT : IsFiniteVertex a A κ i true) (hfinF : IsFiniteVertex a A κ i false) :
    a ∈ openSegment ℝ (nonhorizontalVertex a A κ i true)
        (nonhorizontalVertex a A κ i false) ↔
      SameSideOfSlicePlane A (nonhorizontalVertex a A κ i true)
        (nonhorizontalVertex a A κ i false) := by
  have hq : 0 < planeMaxNorm A / κ := div_pos ((planeMaxNorm_pos_iff A).mpr hA) hκ
  have hD : coneLinearVal A a ≠ 0 := (isNondegenerateCone_iff_coneLinearVal_ne_zero A a).mp hdeg
  let tT := coneLinearVal A a / vertexDenom a A κ i true
  let tF := coneLinearVal A a / vertexDenom a A κ i false
  have htT_ne : tT ≠ 0 := div_ne_zero hD hfinT; have htF_ne : tF ≠ 0 := div_ne_zero hD hfinF
  have ht_neg_iff : tT * tF < 0 ↔
      |coneLinearVal A (refDirection a i)| < planeMaxNorm A / κ := by
    rw [show tT * tF = -(coneLinearVal A a) ^ 2 /
        ((planeMaxNorm A / κ) ^ 2 - (coneLinearVal A (refDirection a i)) ^ 2) from
      nonhorizontalVertex_param_mul a A κ i, neg_div, neg_lt_zero,
      div_pos_iff_of_pos_left (sq_pos_of_ne_zero hD), sub_pos, sq_lt_sq, abs_of_pos hq]
  rw [sameSideOfSlicePlane_vertices_iff hA hκ hdeg hfinT hfinF, ← ht_neg_iff, openSegment_eq_image]
  simp only [mem_image, mem_Ioo]; constructor
  · rintro ⟨θ, ⟨hθ0, hθ1⟩, hpt⟩; by_cases hu : refDirection a i = 0
    · have hc0 : coneLinearVal A (refDirection a i) = 0 := by rw [hu]; simp [coneLinearVal_def]
      rwa [ht_neg_iff, hc0, abs_zero]
    · have hpt' : a + ((1 - θ) * tT + θ * tF) • refDirection a i =
          a + (0 : ℝ) • refDirection a i := by
        simpa [show (1 - θ) • nonhorizontalVertex a A κ i true +
          θ • nonhorizontalVertex a A κ i false = a + ((1 - θ) * tT + θ * tF) • refDirection a i
          by simp only [nonhorizontalVertex_def, tT, tF]; module] using hpt
      rw [add_smul_eq_add_smul_iff hu] at hpt'
      have hR : (1 - θ) * (tT * tF) < 0 := by
        rw [show (1 - θ) * (tT * tF) = -(θ * tF ^ 2) by linear_combination tF * hpt']
        exact neg_lt_zero.mpr (mul_pos hθ0 (sq_pos_of_ne_zero htF_ne))
      exact ((mul_neg_iff.mp hR).resolve_right fun ⟨h1, _⟩ ↦ by linarith).2
  · intro hneg; let θ := |tT| / (|tT| + |tF|)
    have hs : 0 < |tT| + |tF| := add_pos (abs_pos.mpr htT_ne) (abs_pos.mpr htF_ne)
    refine ⟨θ, ⟨div_pos (abs_pos.mpr htT_ne) hs,
      (div_lt_one hs).mpr (by linarith [abs_pos.mpr htF_ne])⟩, ?_⟩
    have h1θ : 1 - θ = |tF| / (|tT| + |tF|) := by dsimp [θ]; field_simp [hs.ne']; ring
    have hz : (|tF| / (|tT| + |tF|)) * tT + (|tT| / (|tT| + |tF|)) * tF = 0 := by
      rcases mul_neg_iff.mp hneg with ⟨hTp, hFn⟩ | ⟨hTn, hFp⟩ <;>
        [rw [abs_of_pos hTp, abs_of_neg hFn]; rw [abs_of_neg hTn, abs_of_pos hFp]] <;>
        (field_simp [hs.ne']; ring)
    rw [show (1 - θ) • nonhorizontalVertex a A κ i true + θ • nonhorizontalVertex a A κ i false =
        a + ((1 - θ) * tT + θ * tF) • refDirection a i by
      simp only [nonhorizontalVertex_def, tT, tF]; module, h1θ, hz, zero_smul, add_zero]

/-- Lemma `\label{vertexpositionlemma}` (Part 2, opposite-sides form): when both `v^{i±}` are
finite, `a` does not lie between them on `ρ^i` if and only if they lie on opposite sides of `P^S`.
-/
theorem not_mem_openSegment_vertices_iff_oppositeSides {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (hA : A ≠ 0) {κ : ℝ} (hκ : 0 < κ) (hdeg : IsNondegenerateCone A a) {i : Fin 3}
    (hfinT : IsFiniteVertex a A κ i true) (hfinF : IsFiniteVertex a A κ i false) :
    a ∉ openSegment ℝ (nonhorizontalVertex a A κ i true)
        (nonhorizontalVertex a A κ i false) ↔
      OppositeSidesOfSlicePlane A (nonhorizontalVertex a A κ i true)
        (nonhorizontalVertex a A κ i false) := by
  rw [mem_openSegment_vertices_iff_sameSide hA hκ hdeg hfinT hfinF,
    sameSideOfSlicePlane_vertices_iff hA hκ hdeg hfinT hfinF,
    oppositeSidesOfSlicePlane_vertices_iff hA hκ hdeg hfinT hfinF, not_lt]
  have hne := (isFiniteVertex_both_iff hA hκ i).mp ⟨hfinT, hfinF⟩
  exact ⟨fun hle ↦ lt_of_le_of_ne hle hne.symm, fun hlt ↦ hlt.le⟩

/-- Along an active reference line `ρ^i`, two finite vertices `v^{i±}` lie on opposite sides of
`P^S` if and only if they lie on the same active ray of `ρ^i` starting at `a`. -/
theorem oppositeSidesOfSlicePlane_vertices_iff_same_activeRay {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (ha2 : a 2 = 1) (hA : A ≠ 0) {κ : ℝ} (hκ : 0 < κ) (hdeg : IsNondegenerateCone A a)
    {i : Fin 3} (hact : IsActiveRefLine a i)
    (hfinT : IsFiniteVertex a A κ i true) (hfinF : IsFiniteVertex a A κ i false) :
    OppositeSidesOfSlicePlane A (nonhorizontalVertex a A κ i true)
        (nonhorizontalVertex a A κ i false) ↔
      ∃ d : Bool, nonhorizontalVertex a A κ i true ∈ activeRay a i d ∧
        nonhorizontalVertex a A κ i false ∈ activeRay a i d := by
  have hq : 0 < planeMaxNorm A / κ := div_pos ((planeMaxNorm_pos_iff A).mpr hA) hκ
  have hD : coneLinearVal A a ≠ 0 := (isNondegenerateCone_iff_coneLinearVal_ne_zero A a).mp hdeg
  let tT := coneLinearVal A a / vertexDenom a A κ i true
  let tF := coneLinearVal A a / vertexDenom a A κ i false
  have hmul_pos : OppositeSidesOfSlicePlane A (nonhorizontalVertex a A κ i true)
      (nonhorizontalVertex a A κ i false) ↔ 0 < tT * tF := by
    rw [oppositeSidesOfSlicePlane_vertices_iff hA hκ hdeg hfinT hfinF,
      show tT * tF = -(coneLinearVal A a) ^ 2 /
        ((planeMaxNorm A / κ) ^ 2 - (coneLinearVal A (refDirection a i)) ^ 2) from
        nonhorizontalVertex_param_mul a A κ i,
      neg_div, neg_pos, div_neg_iff, sub_neg, sq_lt_sq, abs_of_pos hq]
    exact ⟨fun h ↦ Or.inl ⟨sq_pos_of_ne_zero hD, h⟩,
      fun h ↦ h.elim (·.2) fun p ↦ absurd p.1 (sq_pos_of_ne_zero hD).not_gt⟩
  rw [hmul_pos]
  have hiff : ∀ d : Bool, (nonhorizontalVertex a A κ i true ∈ activeRay a i d ∧
      nonhorizontalVertex a A κ i false ∈ activeRay a i d) ↔
      0 < tT * signReal d ∧ 0 < tF * signReal d := fun d ↦ by
    rw [nonhorizontalVertex_def, nonhorizontalVertex_def,
      mem_activeRay_iff_param_pos ha2 hact d (div_ne_zero hD hfinT),
      mem_activeRay_iff_param_pos ha2 hact d (div_ne_zero hD hfinF)]
  simp_rw [hiff]; constructor
  · intro hpos; rcases mul_pos_iff.mp hpos with ⟨hT, hF⟩ | ⟨hT, hF⟩
    · exact ⟨true, by simpa using hT, by simpa using hF⟩
    · exact ⟨false, by simpa using neg_pos.mpr hT, by simpa using neg_pos.mpr hF⟩
  · rintro ⟨d, hT, hF⟩; have h := mul_pos hT hF
    rwa [show (tT * signReal d) * (tF * signReal d) = (tT * tF) * (signReal d * signReal d) by
      ring, signReal_mul_self, mul_one] at h

end VertexPositions

end Papers.arxiv_2207_07865
