module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Emily Frost, Dylan Helliwell, and Suki Shergill, "A new perspective on taxicab conic sections",
arXiv:2207.07865, https://arxiv.org/abs/2207.07865. Original paper copyright (c) 2022 Emily
Frost, Dylan Helliwell, and Suki Shergill, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2207_07865.VertexPositions
import Mathlib.Tactic.FinCases

/-!
# Section 4.4 (Part 2): Connectedness and Vertex Criteria for Conic Types

This module formalizes the topological connectedness and boundedness characterizations of
nonhorizontal taxicab conic sections in Section 4.4 of *A new perspective on taxicab conic
sections* (`arXiv:2207.07865`, Section `\ref{sectioncarsec}`), relating `IsEllipseSection`,
`IsHyperbolaSection`, and `IsParabolaSection` to the finiteness and relative positions of the
vertices `v^{i±}` on the active reference lines `ρ^i`.

## Main declarations

* `isEllipseSection_iff_all_finite_sameSide`, `isEllipseSection_iff_all_finite_openSegment`:
  `C ∩ S` is an ellipse if and only if on every active reference line both vertices are finite and
  lie on the same side of `P^S` (equivalently, `a` lies on the open segment between them).
* `isHyperbolaSection_iff_exists_oppositeSides`, `isHyperbolaSection_iff_exists_sameRay`:
  `C ∩ S` is a hyperbola if and only if on some active reference line both vertices are finite and
  lie on opposite sides of `P^S` (equivalently, on the same active ray starting at `a`).
* `isParabolaSection_iff`: `C ∩ S` is a parabola if and only if no active reference line has
  opposite-side vertices and at least one active reference line has a vertex at infinity.

## Source correspondence

* Section 4.4 (`\ref{sectioncarsec}`): connectedness, boundedness, and vertex-position criteria
  for ellipses, hyperbolas, and parabolas.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2207_07865

open Metric Set

section ConnectednessAndClassification

private noncomputable def signedVal (A a x : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) : ℝ :=
  signReal (decide (0 < coneLinearVal A a)) * coneLinearVal A x

private lemma signedVal_add (A a x y : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :
    signedVal A a (x + y) = signedVal A a x + signedVal A a y := by
  simp only [signedVal, coneLinearVal_add]; ring

private lemma signedVal_smul (A a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (r : ℝ)
    (x : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) : signedVal A a (r • x) = r * signedVal A a x := by
  simp only [signedVal, coneLinearVal_smul]; ring

private lemma abs_signedVal (A a x : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :
    |signedVal A a x| = |coneLinearVal A x| := by
  dsimp [signedVal]; rw [abs_mul, abs_signReal, one_mul]

private lemma signedVal_self (A a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :
    signedVal A a a = |coneLinearVal A a| := by
  by_cases h : 0 < coneLinearVal A a <;>
    simp [signedVal, h, abs_of_pos, abs_of_nonpos (not_lt.mp h)]

private lemma sameSide_of_opp_cone {A a x y : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (hxy : OppositeSidesOfSlicePlane A x y) :
    (0 < signedVal A a x → signedVal A a y < 0) ∧
      (signedVal A a x < 0 → 0 < signedVal A a y) := by
  set σa := decide (0 < coneLinearVal A a)
  have hL : signedVal A a x * signedVal A a y < 0 := by
    dsimp [signedVal]
    rwa [show (signReal σa * coneLinearVal A x) * (signReal σa * coneLinearVal A y) =
      (signReal σa * signReal σa) * (coneLinearVal A x * coneLinearVal A y) by ring,
      signReal_mul_self, one_mul]
  rcases mul_neg_iff.mp hL with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
    exact ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩

private lemma continuous_signedVal (A a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :
    Continuous (signedVal A a) := by
  have h : signedVal A a = fun x ↦
      signReal (decide (0 < coneLinearVal A a)) * (A 0 * x 0 + A 1 * x 1 + A 2 * x 2) := rfl
  rw [h]; fun_prop

private lemma bool_eq_of_signReal_mul_pos {b₁ b₂ : Bool} {r : ℝ}
    (h1 : 0 < signReal b₁ * r) (h2 : 0 < signReal b₂ * r) : b₁ = b₂ := by
  cases b₁ <;> cases b₂ <;> first | rfl | (simp at h1 h2; linarith)

private lemma coneLinearVal_ne_zero_of_mem_section {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (ha2 : a 2 = 1) (hA : A ≠ 0) (hdeg : IsNondegenerateCone A a) {κ : ℝ}
    {x : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (hx : x ∈ taxicabCone a A κ ∩ slicingPlane) :
    coneLinearVal A x ≠ 0 := by
  intro hz; obtain ⟨i₁, i₂, d₁, d₂, hadj, t₁, t₂, ht₁, ht₂, rfl⟩ :=
    exists_activeWedge_mem_of_mem_slicingPlane ha2 hx.2
  have hc := mem_taxicabCone_iff.mp hx.1
  rw [infDist_activeWedge ha2 hadj ht₁ ht₂, infDist_taxicabPlane_eq_div_planeMaxNorm hA,
    hz, abs_zero, zero_div, mul_zero] at hc
  have h0 : t₁ = 0 ∧ t₂ = 0 := ⟨by linarith, by linarith⟩
  simp only [h0.1, h0.2, zero_smul, add_zero] at hz
  exact (isNondegenerateCone_iff_coneLinearVal_ne_zero A a).mp hdeg hz

private lemma preconnected_subset_halfSpace {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (ha2 : a 2 = 1)
    (hA : A ≠ 0) (hdeg : IsNondegenerateCone A a) {κ : ℝ}
    {R : Set (PiLp 1 (fun _ : Fin 3 ↦ ℝ))} (hR_pre : IsPreconnected R)
    (hR_sub : R ⊆ taxicabCone a A κ ∩ slicingPlane) {v₀ x : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (hv₀ : v₀ ∈ R) (hx : x ∈ R) {b : Bool} :
    0 < signReal b * signedVal A a x ↔ 0 < signReal b * signedVal A a v₀ := by
  have hdir : ∀ {u w}, u ∈ R → w ∈ R →
      0 < signReal b * signedVal A a u → 0 < signReal b * signedVal A a w := fun hu hw hup ↦
    (hR_pre.subset_left_of_subset_union
      (isOpen_lt continuous_const (continuous_const.mul (continuous_signedVal A a)))
      (isOpen_lt (continuous_const.mul (continuous_signedVal A a)) continuous_const)
      (disjoint_left.mpr fun _ (h1 : 0 < _) (h2 : _ < 0) ↦ lt_asymm h1 h2)
      (fun y hy ↦ (lt_or_gt_of_ne (mul_ne_zero (signReal_ne_zero b)
        (mul_ne_zero (signReal_ne_zero _)
          (coneLinearVal_ne_zero_of_mem_section ha2 hA hdeg (hR_sub hy))))).symm)
      ⟨_, hu, hup⟩) hw
  exact ⟨hdir hx hv₀, hdir hv₀ hx⟩

private lemma closedRay_isPreconnected (v u : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :
    IsPreconnected (closedRay v u) := by
  have heq : closedRay v u = (fun t : ℝ ↦ v + t • u) '' Ici 0 := by
    ext x; simp only [mem_closedRay_iff, mem_image, mem_Ici]
    exact ⟨fun ⟨t, ht, h⟩ ↦ ⟨t, ht, h.symm⟩, fun ⟨t, ht, h⟩ ↦ ⟨t, ht, h.symm⟩⟩
  rw [heq]; exact isPreconnected_Ici.image _ (Continuous.continuousOn (by fun_prop))

private lemma mul_decide_pos {t : ℝ} (ht : t ≠ 0) : 0 < t * signReal (decide (0 < t)) := by
  rcases lt_or_gt_of_ne ht with h | h <;> simp [h, not_lt.mpr h.le]

private lemma vertexDenom_eq_signReal_mul (a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (κ : ℝ)
    (i : Fin 3) (s : Bool) :
    vertexDenom a A κ i s =
      signReal s * (planeMaxNorm A / κ - signReal s * coneLinearVal A (refDirection a i)) := by
  rw [vertexDenom_def, mul_sub, ← mul_assoc, signReal_mul_self, one_mul]

private lemma signedVal_nonhorizontalVertex {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (κ : ℝ)
    {i : Fin 3} {s : Bool} (hfin : IsFiniteVertex a A κ i s) :
    signedVal A a (nonhorizontalVertex a A κ i s) =
      |coneLinearVal A a| * (planeMaxNorm A / κ) /
        (planeMaxNorm A / κ - signReal s * coneLinearVal A (refDirection a i)) := by
  rw [signedVal, coneLinearVal_nonhorizontalVertex κ i s hfin, vertexDenom_eq_signReal_mul,
    mul_div_assoc', ← signedVal_self A a]
  dsimp [signedVal]; field_simp [signReal_ne_zero s]

private def vertSign (σa d b : Bool) : Bool := if b then (σa == d) else !(σa == d)

private lemma signReal_vertSign (σa d b : Bool) :
    signReal (vertSign σa d b) = signReal b * signReal σa * signReal d := by
  cases σa <;> cases d <;> cases b <;> norm_num [vertSign]

private lemma vertSign_eq_self (σa d s : Bool) : s = vertSign σa d (s == (σa == d)) := by
  cases s <;> cases σa <;> cases d <;> rfl

private lemma vertSign_sub_eq (a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (κ : ℝ) (i : Fin 3)
    (d b : Bool) :
    planeMaxNorm A / κ -
        signReal (vertSign (decide (0 < coneLinearVal A a)) d b) *
          coneLinearVal A (refDirection a i) =
      signReal b * (signReal b * (planeMaxNorm A / κ) -
        signedVal A a (signReal d • refDirection a i)) := by
  rw [signReal_vertSign, signedVal, coneLinearVal_smul, mul_sub, ← mul_assoc, signReal_mul_self,
    one_mul]; ring

private lemma signedVal_ray_vertex {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (ha2 : a 2 = 1)
    (hA : A ≠ 0) {κ : ℝ} (hκ : 0 < κ) (hdeg : IsNondegenerateCone A a)
    {i : Fin 3} (hact : IsActiveRefLine a i) (d b : Bool)
    (hlt : signedVal A a (signReal d • refDirection a i) < signReal b * (planeMaxNorm A / κ)) :
    let s := vertSign (decide (0 < coneLinearVal A a)) d b
    IsFiniteVertex a A κ i s ∧ nonhorizontalVertex a A κ i s ∈ activeRay a i d ∧
      0 < signReal b * signedVal A a (nonhorizontalVertex a A κ i s) := by
  have hq : 0 < planeMaxNorm A / κ := div_pos ((planeMaxNorm_pos_iff A).mpr hA) hκ
  have hD : coneLinearVal A a ≠ 0 := (isNondegenerateCone_iff_coneLinearVal_ne_zero A a).mp hdeg
  set σa := decide (0 < coneLinearVal A a); set s := vertSign σa d b
  set R := signReal b * (planeMaxNorm A / κ) - signedVal A a (signReal d • refDirection a i)
  have hR : 0 < R := sub_pos.mpr hlt
  have hfin : IsFiniteVertex a A κ i s := by
    rw [isFiniteVertex_def, vertexDenom_eq_signReal_mul, vertSign_sub_eq]
    exact mul_ne_zero (signReal_ne_zero _) (mul_ne_zero (signReal_ne_zero _) hR.ne')
  refine ⟨hfin, ?_, ?_⟩
  · rw [nonhorizontalVertex_def, mem_activeRay_iff_param_pos ha2 hact d (div_ne_zero hD hfin),
      vertexDenom_eq_signReal_mul, vertSign_sub_eq]
    have heq : coneLinearVal A a / (signReal s * (signReal b * R)) * signReal d =
        |coneLinearVal A a| / R := by
      rw [← signedVal_self A a]; dsimp [signedVal]
      have hsb : signReal s * signReal b = signReal σa * signReal d := by
        rw [signReal_vertSign]
        linear_combination signReal σa * signReal d * signReal_mul_self b
      rw [show signReal s * (signReal b * R) = (signReal s * signReal b) * R by ring, hsb]
      field_simp [signReal_ne_zero σa, signReal_ne_zero d, hR.ne']
      by_cases hσ : 0 < coneLinearVal A a <;> simp [σa, hσ]
    rw [heq]; exact div_pos (abs_pos.mpr hD) hR
  · rw [signedVal_nonhorizontalVertex κ hfin, vertSign_sub_eq]
    rw [show signReal b * (|coneLinearVal A a| * (planeMaxNorm A / κ) / (signReal b * R)) =
      |coneLinearVal A a| * (planeMaxNorm A / κ) / R by field_simp [signReal_ne_zero b]]
    exact div_pos (mul_pos (abs_pos.mpr hD) hq) hR

private lemma active_vertex_on_ray {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (ha2 : a 2 = 1)
    (hA : A ≠ 0) {κ : ℝ} (hκ : 0 < κ) (hdeg : IsNondegenerateCone A a)
    {i : Fin 3} (hact : IsActiveRefLine a i) {s : Bool} (hfin : IsFiniteVertex a A κ i s) :
    ∃ d b : Bool, s = vertSign (decide (0 < coneLinearVal A a)) d b ∧
      nonhorizontalVertex a A κ i s ∈ activeRay a i d ∧
      0 < signReal b * signedVal A a (nonhorizontalVertex a A κ i s) ∧
      signedVal A a (signReal d • refDirection a i) < signReal b * (planeMaxNorm A / κ) := by
  have hD : coneLinearVal A a ≠ 0 := (isNondegenerateCone_iff_coneLinearVal_ne_zero A a).mp hdeg
  let t := coneLinearVal A a / vertexDenom a A κ i s
  let d : Bool := decide (0 < t); set σa := decide (0 < coneLinearVal A a)
  let b : Bool := s == (σa == d); have hs_eq : s = vertSign σa d b := vertSign_eq_self σa d s
  set R := signReal b * (planeMaxNorm A / κ) - signedVal A a (signReal d • refDirection a i)
  have hden_eq : vertexDenom a A κ i s = signReal s * (signReal b * R) := by
    rw [vertexDenom_eq_signReal_mul, hs_eq, vertSign_sub_eq]
  have hR_ne : R ≠ 0 := fun hz ↦ hfin (by rw [hden_eq, hz, mul_zero, mul_zero])
  have hparam : t * signReal d = |coneLinearVal A a| / R := by
    dsimp [t]; rw [hden_eq, ← signedVal_self A a]; dsimp [signedVal]
    have hsb : signReal s * signReal b = signReal σa * signReal d := by
      rw [hs_eq, signReal_vertSign]
      linear_combination signReal σa * signReal d * signReal_mul_self b
    rw [show signReal s * (signReal b * R) = (signReal s * signReal b) * R by ring, hsb]
    field_simp [signReal_ne_zero σa, signReal_ne_zero d, hR_ne]
    by_cases hσ : 0 < coneLinearVal A a <;> simp [σa, hσ]
  have hlt : signedVal A a (signReal d • refDirection a i) < signReal b * (planeMaxNorm A / κ) := by
    have hd_pos : 0 < t * signReal d := mul_decide_pos (div_ne_zero hD hfin)
    rw [hparam] at hd_pos; by_contra hle; push Not at hle
    linarith [div_nonpos_of_nonneg_of_nonpos (abs_nonneg (coneLinearVal A a)) (sub_nonpos.mpr hle)]
  have hres := signedVal_ray_vertex ha2 hA hκ hdeg hact d b hlt
  refine ⟨d, b, hs_eq, ?_, ?_, hlt⟩ <;> rw [hs_eq] <;> [exact hres.2.1; exact hres.2.2]

private lemma exists_sameSide_vertex_on_activeRefLine {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (hA : A ≠ 0) {κ : ℝ} (hκ : 0 < κ) (hdeg : IsNondegenerateCone A a) (i : Fin 3) :
    ∃ s : Bool, IsFiniteVertex a A κ i s ∧ 0 < signedVal A a (nonhorizontalVertex a A κ i s) := by
  have hq : 0 < planeMaxNorm A / κ := div_pos ((planeMaxNorm_pos_iff A).mpr hA) hκ
  have hD : 0 < |coneLinearVal A a| :=
    abs_pos.mpr ((isNondegenerateCone_iff_coneLinearVal_ne_zero A a).mp hdeg)
  let s : Bool := decide (coneLinearVal A (refDirection a i) ≤ 0)
  have hsub : 0 < planeMaxNorm A / κ - signReal s * coneLinearVal A (refDirection a i) := by
    rcases le_or_gt (coneLinearVal A (refDirection a i)) 0 with h | h <;>
      simp [s, h, not_le.mpr] <;> linarith
  have hfin : IsFiniteVertex a A κ i s := by
    rw [isFiniteVertex_def, vertexDenom_eq_signReal_mul]
    exact mul_ne_zero (signReal_ne_zero s) hsub.ne'
  exact ⟨s, hfin, by rw [signedVal_nonhorizontalVertex κ hfin]; exact div_pos (mul_pos hD hq) hsub⟩

private def rayCycle6 (s₀ s₁ : Bool) (m : Fin 6) : Fin 3 × Bool :=
  match m with
  | 0 => (2, true) | 1 => (1, s₁) | 2 => (0, !s₀)
  | 3 => (2, false) | 4 => (1, !s₁) | 5 => (0, s₀)

private lemma rayCycle6_opp (s₀ s₁ : Bool) (m : Fin 6) :
    (rayCycle6 s₀ s₁ (m + 3)).1 = (rayCycle6 s₀ s₁ m).1 ∧
      (rayCycle6 s₀ s₁ (m + 3)).2 = !(rayCycle6 s₀ s₁ m).2 := by
  cases s₀ <;> cases s₁ <;> fin_cases m <;> decide

private lemma rayCycle6_surj (s₀ s₁ : Bool) (p : Fin 3 × Bool) :
    ∃ m : Fin 6, rayCycle6 s₀ s₁ m = p := by
  rcases p with ⟨i, d⟩; fin_cases i <;> cases s₀ <;> cases s₁ <;> cases d <;> decide

private lemma rayCycle6_adj {a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (ha2 : a 2 = 1)
    (hi : IsIntermediateLine a) (m : Fin 6) :
    let s₀ := decide (0 < a 0); let s₁ := decide (0 < a 1)
    AreAdjacentRays a (rayCycle6 s₀ s₁ m).1 (rayCycle6 s₀ s₁ m).2
      (rayCycle6 s₀ s₁ (m + 1)).1 (rayCycle6 s₀ s₁ (m + 1)).2 := by
  have ha_ne := all_ne_zero_of_no_dom_fin3 hi.2.1 hi.2.2
  have hs0 : 0 < signReal (decide (0 < a 0)) * a 0 := by
    rcases lt_or_gt_of_ne (ha_ne 0) with h | h <;> simp [h, not_lt.mpr h.le]
  have hs1 : 0 < signReal (decide (0 < a 1)) * a 1 := by
    rcases lt_or_gt_of_ne (ha_ne 1) with h | h <;> simp [h, not_lt.mpr h.le]
  fin_cases m <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, rayCycle6]
  · exact areAdjacentRays_symm ((areAdjacentRays_intermediate_one_two ha2 hi _ true).mpr
      (by simpa using hs1))
  · exact areAdjacentRays_symm ((areAdjacentRays_intermediate_zero_one ha2 hi _ _).mpr
      (by simp only [Fin.reduceAdd, signReal_not]; nlinarith))
  · exact (areAdjacentRays_intermediate_zero_two ha2 hi _ false).mpr
      (by simp only [signReal_not, signReal_false]; nlinarith)
  · exact areAdjacentRays_symm ((areAdjacentRays_intermediate_one_two ha2 hi _ false).mpr
      (by simp only [Fin.reduceAdd, signReal_not, signReal_false]; nlinarith))
  · exact areAdjacentRays_symm ((areAdjacentRays_intermediate_zero_one ha2 hi _ _).mpr
      (by simp only [Fin.reduceAdd, signReal_not]; nlinarith))
  · exact (areAdjacentRays_intermediate_zero_two ha2 hi _ true).mpr (by simpa using hs0)

private lemma rayCycle6_between_val {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (ha2 : a 2 = 1)
    (hi : IsIntermediateLine a) (m : Fin 6) :
    let s₀ := decide (0 < a 0); let s₁ := decide (0 < a 1)
    let f : Fin 6 → ℝ := fun k ↦
      signedVal A a (signReal (rayCycle6 s₀ s₁ k).2 • refDirection a (rayCycle6 s₀ s₁ k).1)
    ∃ lam mu : ℝ, 0 < lam ∧ 0 < mu ∧ 1 < lam + mu ∧
      f m = lam * f (m + 5) + mu * f (m + 1) := by
  intro s₀ s₁ f; have ha_ne := all_ne_zero_of_no_dom_fin3 hi.2.1 hi.2.2
  have ha0 := ha_ne 0; have ha1 := ha_ne 1
  have htri := (isIntermediateLine_iff_of_z_eq_one ha2).mp hi
  have ha0_abs : 0 < |a 0| := abs_pos.mpr ha0; have ha1_abs : 0 < |a 1| := abs_pos.mpr ha1
  have he0 : signReal s₀ * |a 0| = a 0 := by
    rcases lt_or_gt_of_ne ha0 with h | h <;> simp [s₀, h, not_lt.mpr h.le, abs_of_neg, abs_of_pos]
  have he1 : signReal s₁ * |a 1| = a 1 := by
    rcases lt_or_gt_of_ne ha1 with h | h <;> simp [s₁, h, not_lt.mpr h.le, abs_of_neg, abs_of_pos]
  have hf_opp : ∀ k : Fin 6, f (k + 3) = -f k := fun k ↦ by
    dsimp [f]; rw [(rayCycle6_opp s₀ s₁ k).1, (rayCycle6_opp s₀ s₁ k).2, signReal_not, neg_smul,
      ← neg_one_smul ℝ _, signedVal_smul]; ring
  have h0 : f 0 = |a 0| * f 5 + |a 1| * f 1 := by
    have hvec : signReal true • refDirection a 2 =
        |a 0| • (signReal s₀ • refDirection a 0) + |a 1| • (signReal s₁ • refDirection a 1) := by
      ext j; fin_cases j
      · simp only [signReal_true, Fin.isValue, refDirection_two, one_smul, Fin.zero_eta,
          mkVec3_zero, refDirection_zero, mkVec3_smul, mul_one, mul_zero, refDirection_one,
          mkVec3_add, add_zero, zero_add]
        rw [mul_comm, he0]
      · simp only [signReal_true, Fin.isValue, refDirection_two, one_smul, Fin.mk_one,
          mkVec3_one, refDirection_zero, mkVec3_smul, mul_one, mul_zero, refDirection_one,
          mkVec3_add, add_zero, zero_add]
        rw [mul_comm, he1]
      · simp
    change signedVal A a (signReal true • refDirection a 2) =
      |a 0| * signedVal A a (signReal s₀ • refDirection a 0) +
        |a 1| * signedVal A a (signReal s₁ • refDirection a 1)
    simp only [hvec, signedVal_add, signedVal_smul]
  have h52 : f 2 = -f 5 := hf_opp 5
  have h03 : f 3 = -f 0 := hf_opp 0
  have h1 : f 1 = (1 / |a 1|) * f 0 + (|a 0| / |a 1|) * f 2 := by
    rw [h52]; field_simp [ha1_abs.ne']; linarith [h0]
  have h2 : f 2 = (|a 1| / |a 0|) * f 1 + (1 / |a 0|) * f 3 := by
    rw [h52, h03]; field_simp [ha0_abs.ne']; linarith [h0]
  have hshift : ∀ k : Fin 6, ∀ lam mu : ℝ, f k = lam * f (k + 5) + mu * f (k + 1) →
      f (k + 3) = lam * f (k + 3 + 5) + mu * f (k + 3 + 1) := fun k lam mu hk ↦ by
    rw [show k + 3 + 5 = (k + 5) + 3 by abel, show k + 3 + 1 = (k + 1) + 3 by abel,
      hf_opp, hf_opp, hf_opp, hk]; ring
  fin_cases m
  · exact ⟨|a 0|, |a 1|, ha0_abs, ha1_abs, htri.1, h0⟩
  · exact ⟨1 / |a 1|, |a 0| / |a 1|, div_pos one_pos ha1_abs, div_pos ha0_abs ha1_abs,
      by rw [← add_div, one_lt_div ha1_abs]; linarith [htri.2.2], h1⟩
  · exact ⟨|a 1| / |a 0|, 1 / |a 0|, div_pos ha1_abs ha0_abs, div_pos one_pos ha0_abs,
      by rw [← add_div, one_lt_div ha0_abs]; linarith [htri.2.1], h2⟩
  · exact ⟨|a 0|, |a 1|, ha0_abs, ha1_abs, htri.1, hshift 0 _ _ h0⟩
  · exact ⟨1 / |a 1|, |a 0| / |a 1|, div_pos one_pos ha1_abs, div_pos ha0_abs ha1_abs,
      by rw [← add_div, one_lt_div ha1_abs]; linarith [htri.2.2], hshift 1 _ _ h1⟩
  · exact ⟨|a 1| / |a 0|, 1 / |a 0|, div_pos ha1_abs ha0_abs, div_pos one_pos ha0_abs,
      by rw [← add_div, one_lt_div ha0_abs]; linarith [htri.2.1], hshift 2 _ _ h2⟩

private lemma fin6_propagate_of_lt {f : Fin 6 → ℝ} {q : ℝ} (hq : 0 < q) (b : Bool)
    (hopp : ∀ m : Fin 6, f (m + 3) = -f m)
    (hbet : ∀ m : Fin 6, ∃ lam mu : ℝ, 0 < lam ∧ 0 < mu ∧ 1 < lam + mu ∧
      f m = lam * f (m + 5) + mu * f (m + 1))
    {C : Fin 6 → Prop} {m₀ : Fin 6} (hm₀ : f m₀ < signReal b * q) (hCm₀ : C m₀)
    (hstep : ∀ m : Fin 6, f m < signReal b * q → f (m + 1) < signReal b * q →
      (C m ↔ C (m + 1))) :
    ∀ m : Fin 6, f m < signReal b * q → C m := by
  let g : Fin 6 → ℝ := fun k ↦ f (m₀ + k); let D : Fin 6 → Prop := fun k ↦ C (m₀ + k)
  have hg0 : g 0 < signReal b * q := by simpa [g] using hm₀
  have hD0 : D 0 := by simpa [D] using hCm₀
  have h3 : g 3 = -g 0 := by simpa [g] using hopp m₀
  have h4 : g 4 = -g 1 := by
    dsimp [g]; rw [show (4 : Fin 6) = 1 + 3 from rfl, ← add_assoc]; exact hopp (m₀ + 1)
  have h5 : g 5 = -g 2 := by
    dsimp [g]; rw [show (5 : Fin 6) = 2 + 3 from rfl, ← add_assoc]; exact hopp (m₀ + 2)
  have hadj : ∀ k, g k < signReal b * q → g (k + 1) < signReal b * q → (D k ↔ D (k + 1)) :=
    fun k h0 h1 ↦ by dsimp [D]; rw [← add_assoc]; exact hstep _ h0 (by rwa [add_assoc])
  intro m hm; have hm_eq : m = m₀ + (m - m₀) := (add_sub_cancel m₀ m).symm
  rw [hm_eq]; change D (m - m₀)
  have hd : g (m - m₀) < signReal b * q := by dsimp [g]; rwa [← hm_eq]
  generalize m - m₀ = d at hd ⊢; cases b
  · simp only [signReal_false, neg_one_mul] at hg0 hd hadj
    have hmid : ∀ k, g (k + 5) < -q → g (k + 1) < -q → g k < -q := fun k h5' h1' ↦ by
      obtain ⟨lam, mu, _, _, hs, heq⟩ := hbet (m₀ + k)
      have heq' : g k = lam * g (k + 5) + mu * g (k + 1) := by
        dsimp [g]; simp only [← add_assoc]; exact heq
      have : g k < (lam + mu) * (-q) := by rw [heq']; nlinarith
      linarith [mul_lt_mul_of_pos_right hs hq]
    fin_cases d <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hd ⊢
    · exact hD0
    · exact (hadj 0 hg0 hd).mp hD0
    · have g1 := hmid 1 hg0 hd; exact (hadj 1 g1 hd).mp ((hadj 0 hg0 g1).mp hD0)
    · exfalso; linarith
    · have g5 := hmid 5 hd hg0; exact (hadj 4 hd g5).mpr ((hadj 5 g5 hg0).mpr hD0)
    · exact (hadj 5 hd hg0).mpr hD0
  · simp only [signReal_true, one_mul] at hg0 hd hadj
    have hnot : ∀ k, ¬ (q ≤ g (k + 5) ∧ q ≤ g (k + 1) ∧ g k < q) := by
      rintro k ⟨h5', h1', hk⟩; obtain ⟨lam, mu, _, _, hs, heq⟩ := hbet (m₀ + k)
      have heq' : g k = lam * g (k + 5) + mu * g (k + 1) := by
        dsimp [g]; simp only [← add_assoc]; exact heq
      have : (lam + mu) * q ≤ g k := by rw [heq']; nlinarith
      linarith [mul_lt_mul_of_pos_right hs hq]
    fin_cases d <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hd ⊢
    · exact hD0
    · exact (hadj 0 hg0 hd).mp hD0
    · by_cases g1 : g 1 < q
      · exact (hadj 1 g1 hd).mp ((hadj 0 hg0 g1).mp hD0)
      · have g4 : g 4 < q := by linarith [not_lt.mp g1]
        have g5 : g 5 < q := by
          by_contra h5'; exact hnot 0 ⟨not_lt.mp h5', not_lt.mp g1, hg0⟩
        have g3 : g 3 < q := by
          by_contra h3'; exact hnot 2 ⟨not_lt.mp g1, not_lt.mp h3', hd⟩
        exact (hadj 2 hd g3).mpr
          ((hadj 3 g3 g4).mpr ((hadj 4 g4 g5).mpr ((hadj 5 g5 hg0).mpr hD0)))
    · by_cases h12 : g 1 < q ∧ g 2 < q
      · exact (hadj 2 h12.2 hd).mp ((hadj 1 h12.1 h12.2).mp ((hadj 0 hg0 h12.1).mp hD0))
      · have h45 : g 4 < q ∧ g 5 < q := by
          by_contra hn; rw [not_and_or, not_lt, not_lt] at h12 hn
          rcases h12 with h1' | h2' <;> rcases hn with h4' | h5' <;> first
            | linarith | exact hnot 0 ⟨h5', h1', hg0⟩ | exact hnot 3 ⟨h2', h4', hd⟩
        exact (hadj 3 hd h45.1).mpr ((hadj 4 h45.1 h45.2).mpr ((hadj 5 h45.2 hg0).mpr hD0))
    · by_cases g5 : g 5 < q
      · exact (hadj 4 hd g5).mpr ((hadj 5 g5 hg0).mpr hD0)
      · have g2 : g 2 < q := by linarith [not_lt.mp g5]
        have g1 : g 1 < q := by
          by_contra h1'; exact hnot 0 ⟨not_lt.mp g5, not_lt.mp h1', hg0⟩
        have g3 : g 3 < q := by
          by_contra h3'; exact hnot 4 ⟨not_lt.mp h3', not_lt.mp g5, hd⟩
        exact (hadj 3 g3 hd).mp
          ((hadj 2 g2 g3).mp ((hadj 1 g1 g2).mp ((hadj 0 hg0 g1).mp hD0)))
    · exact (hadj 5 hd hg0).mpr hD0

private lemma preconnected_to_vertex_of_mem_section {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (ha2 : a 2 = 1) (hA : A ≠ 0) {κ : ℝ} (hκ : 0 < κ) (hdeg : IsNondegenerateCone A a)
    {x : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (hx : x ∈ taxicabCone a A κ ∩ slicingPlane) :
    ∃ (i : Fin 3) (s : Bool) (R : Set (PiLp 1 (fun _ : Fin 3 ↦ ℝ))),
      IsActiveRefLine a i ∧ IsFiniteVertex a A κ i s ∧ IsPreconnected R ∧
      R ⊆ taxicabCone a A κ ∩ slicingPlane ∧ nonhorizontalVertex a A κ i s ∈ R ∧ x ∈ R := by
  have hx' := hx; rw [taxicabCone_inter_slicingPlane_eq ha2 hA hκ hdeg] at hx'
  simp only [mem_union, mem_ofPred_eq, mem_iUnion] at hx'
  rcases hx' with ((⟨i, s, hact, hfin, rfl⟩ | ⟨p, hp, hxseg⟩) | ⟨p, hp, hxanti⟩) |
      ⟨q, hq_inf, hxray⟩
  · exact ⟨i, s, {nonhorizontalVertex a A κ i s}, hact, hfin, isPreconnected_singleton,
      singleton_subset_iff.mpr hx, rfl, rfl⟩
  · refine ⟨p.1.1, p.1.2, _, hp.2.2.2.choose_spec.choose_spec.1.1, hp.1,
      (convex_segment _ _).isPreconnected, fun y hy ↦ ?_, left_mem_segment ℝ _ _, hxseg⟩
    rw [taxicabCone_inter_slicingPlane_eq ha2 hA hκ hdeg]
    exact Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨p, mem_iUnion.mpr ⟨hp, hy⟩⟩)))
  · rcases hxanti with hx1 | hx2
    · refine ⟨p.1.1, p.1.2, _, hp.2.2.2.choose_spec.choose_spec.1.1, hp.1,
        closedRay_isPreconnected _ _, fun y hy ↦ ?_, left_mem_closedRay _ _, hx1⟩
      rw [taxicabCone_inter_slicingPlane_eq ha2 hA hκ hdeg]
      exact Or.inl (Or.inr (mem_iUnion.mpr ⟨p, mem_iUnion.mpr ⟨hp, Or.inl hy⟩⟩))
    · refine ⟨p.2.1, p.2.2, _, (areAdjacentRays_neg ha2
          (areAdjacentRays_symm hp.2.2.2.choose_spec.choose_spec.1)).1, hp.2.1,
        closedRay_isPreconnected _ _, fun y hy ↦ ?_, left_mem_closedRay _ _, hx2⟩
      rw [taxicabCone_inter_slicingPlane_eq ha2 hA hκ hdeg]
      exact Or.inl (Or.inr (mem_iUnion.mpr ⟨p, mem_iUnion.mpr ⟨hp, Or.inr hy⟩⟩))
  · refine ⟨q.1.1, q.1.2.1, _, hq_inf.2.2.1.1, hq_inf.1, closedRay_isPreconnected _ _,
      fun y hy ↦ ?_, left_mem_closedRay _ _, hxray⟩
    rw [taxicabCone_inter_slicingPlane_eq ha2 hA hκ hdeg]
    exact Or.inr (mem_iUnion.mpr ⟨q, mem_iUnion.mpr ⟨hq_inf, hy⟩⟩)

private lemma isConnected_halfSpace_of_vertices {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (ha2 : a 2 = 1)
    (hA : A ≠ 0) {κ : ℝ} (hκ : 0 < κ) (hdeg : IsNondegenerateCone A a) (b : Bool)
    {v₀ : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (hv₀ : v₀ ∈ taxicabCone a A κ ∩ slicingPlane ∩ {x | 0 < signReal b * signedVal A a x})
    (hverts : ∀ i s, IsActiveRefLine a i → IsFiniteVertex a A κ i s →
      0 < signReal b * signedVal A a (nonhorizontalVertex a A κ i s) →
      nonhorizontalVertex a A κ i s ∈
        connectedComponentIn
          (taxicabCone a A κ ∩ slicingPlane ∩ {x | 0 < signReal b * signedVal A a x}) v₀) :
    IsConnected (taxicabCone a A κ ∩ slicingPlane ∩ {x | 0 < signReal b * signedVal A a x}) := by
  let T := taxicabCone a A κ ∩ slicingPlane ∩ {x | 0 < signReal b * signedVal A a x}
  have hsub : T ⊆ connectedComponentIn T v₀ := fun x ⟨hxC, hxH⟩ ↦ by
    obtain ⟨i, s, R, hact, hfin, hpre, hR_sub, hvR, hxR⟩ :=
      preconnected_to_vertex_of_mem_section ha2 hA hκ hdeg hxC
    have hvH := (preconnected_subset_halfSpace ha2 hA hdeg hpre hR_sub hvR hxR).mp hxH
    have hRT : R ⊆ T := fun y hy ↦
      ⟨hR_sub hy, (preconnected_subset_halfSpace ha2 hA hdeg hpre hR_sub hvR hy).mpr hvH⟩
    rw [connectedComponentIn_eq (hverts i s hact hfin hvH)]
    exact hpre.subset_connectedComponentIn hvR hRT hxR
  change IsConnected T
  rw [← subset_antisymm (connectedComponentIn_subset T v₀) hsub]
  exact ⟨⟨v₀, mem_connectedComponentIn hv₀⟩, isPreconnected_connectedComponentIn⟩

private lemma connected_step_of_adj {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (ha2 : a 2 = 1)
    (hA : A ≠ 0) {κ : ℝ} (hκ : 0 < κ) (hdeg : IsNondegenerateCone A a) (b : Bool)
    {v₀ : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} {i₁ i₂ : Fin 3} {s₁ s₂ d₁ d₂ : Bool}
    (hfin1 : IsFiniteVertex a A κ i₁ s₁) (hfin2 : IsFiniteVertex a A κ i₂ s₂)
    (hv1_ray : nonhorizontalVertex a A κ i₁ s₁ ∈ activeRay a i₁ d₁)
    (hv2_ray : nonhorizontalVertex a A κ i₂ s₂ ∈ activeRay a i₂ d₂)
    (hadj : AreAdjacentRays a i₁ d₁ i₂ d₂)
    (hv1H : 0 < signReal b * signedVal A a (nonhorizontalVertex a A κ i₁ s₁))
    (hv2H : 0 < signReal b * signedVal A a (nonhorizontalVertex a A κ i₂ s₂)) :
    let T := taxicabCone a A κ ∩ slicingPlane ∩ {x | 0 < signReal b * signedVal A a x}
    nonhorizontalVertex a A κ i₁ s₁ ∈ connectedComponentIn T v₀ ↔
      nonhorizontalVertex a A κ i₂ s₂ ∈ connectedComponentIn T v₀ := by
  intro T; let v₁ := nonhorizontalVertex a A κ i₁ s₁; let v₂ := nonhorizontalVertex a A κ i₂ s₂
  set σa := decide (0 < coneLinearVal A a)
  have hsame : SameSideOfSlicePlane A v₁ v₂ := by
    rw [sameSideOfSlicePlane_def]; have hpos := mul_pos hv1H hv2H; dsimp [signedVal] at hpos
    rwa [show (signReal b * (signReal σa * coneLinearVal A v₁)) *
        (signReal b * (signReal σa * coneLinearVal A v₂)) =
      (signReal b * signReal b) * (signReal σa * signReal σa) *
        (coneLinearVal A v₁ * coneLinearVal A v₂) by ring,
      signReal_mul_self, signReal_mul_self, one_mul, one_mul] at hpos
  have hseg_sub : segment ℝ v₁ v₂ ⊆ T := by
    have hS : segment ℝ v₁ v₂ ⊆ taxicabCone a A κ ∩ slicingPlane := fun y hy ↦ by
      rw [taxicabCone_inter_slicingPlane_eq ha2 hA hκ hdeg]
      exact Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨((i₁, s₁), (i₂, s₂)), mem_iUnion.mpr
        ⟨⟨hfin1, hfin2, hsame, d₁, d₂, hadj, hv1_ray, hv2_ray⟩, hy⟩⟩)))
    exact fun y hy ↦ ⟨hS hy, (preconnected_subset_halfSpace ha2 hA hdeg
      (convex_segment v₁ v₂).isPreconnected hS (left_mem_segment ℝ v₁ v₂) hy).mpr hv1H⟩
  constructor <;> intro hv <;> rw [connectedComponentIn_eq hv]
  · exact (convex_segment v₁ v₂).isPreconnected.subset_connectedComponentIn
      (left_mem_segment ℝ v₁ v₂) hseg_sub (right_mem_segment ℝ v₁ v₂)
  · exact (convex_segment v₁ v₂).isPreconnected.subset_connectedComponentIn
      (right_mem_segment ℝ v₁ v₂) hseg_sub (left_mem_segment ℝ v₁ v₂)

private lemma areAdjacentRays_nonintermediate_of_ne {a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (ha2 : a 2 = 1) {k : Fin 3} (hk : HasActiveDistCoord a k) {i₁ i₂ : Fin 3}
    (h1 : i₁ ≠ k) (h2 : i₂ ≠ k) (h12 : i₁ ≠ i₂) (d₁ d₂ : Bool) :
    AreAdjacentRays a i₁ d₁ i₂ d₂ := by
  have hor := areAdjacentRays_of_nonintermediate ha2 hk
  fin_cases k <;> fin_cases i₁ <;> fin_cases i₂ <;>
    dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] at h1 h2 h12 ⊢
  all_goals first
    | exact absurd rfl h1 | exact absurd rfl h2 | exact absurd rfl h12
    | exact hor d₁ d₂ | exact areAdjacentRays_symm (hor d₂ d₁)

private lemma isConnected_halfSpace_aux {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (ha2 : a 2 = 1)
    (hA : A ≠ 0) {κ : ℝ} (hκ : 0 < κ) (hdeg : IsNondegenerateCone A a) (b : Bool)
    (hseed : ∃ i₀ s₀, IsActiveRefLine a i₀ ∧ IsFiniteVertex a A κ i₀ s₀ ∧
      0 < signReal b * signedVal A a (nonhorizontalVertex a A κ i₀ s₀)) :
    IsConnected (taxicabCone a A κ ∩ slicingPlane ∩ {x | 0 < signReal b * signedVal A a x}) := by
  have ha_ne : a ≠ 0 := fun hz ↦ by simp [hz] at ha2
  have hq : 0 < planeMaxNorm A / κ := div_pos ((planeMaxNorm_pos_iff A).mpr hA) hκ
  have hD : coneLinearVal A a ≠ 0 := (isNondegenerateCone_iff_coneLinearVal_ne_zero A a).mp hdeg
  let T := taxicabCone a A κ ∩ slicingPlane ∩ {x | 0 < signReal b * signedVal A a x}
  obtain ⟨i₀, s₀, hact0, hfin0, hv0H⟩ := hseed; let v₀ := nonhorizontalVertex a A κ i₀ s₀
  have hv₀T : v₀ ∈ T := ⟨⟨nonhorizontalVertex_mem_taxicabCone ha2 hA hκ hact0 hdeg hfin0,
    nonhorizontalVertex_mem_slicingPlane ha2 κ i₀ s₀⟩, hv0H⟩
  by_cases hex : ∃ k : Fin 3, HasActiveDistCoord a k
  · obtain ⟨k, hk⟩ := hex
    have hray_of : ∀ {i s}, IsActiveRefLine a i → IsFiniteVertex a A κ i s →
        ∃ d : Bool, nonhorizontalVertex a A κ i s ∈ activeRay a i d := fun hact hfin ↦
      ⟨_, by rw [nonhorizontalVertex_def, mem_activeRay_iff_param_pos ha2 hact _
        (div_ne_zero hD hfin)]; exact mul_decide_pos (div_ne_zero hD hfin)⟩
    obtain ⟨d₀, hray0⟩ := hray_of hact0 hfin0
    have hik0 : i₀ ≠ k := (isActiveRefLine_of_hasActiveDistCoord ha2 hk i₀).mp hact0
    refine isConnected_halfSpace_of_vertices ha2 hA hκ hdeg b hv₀T fun i s hact hfin hvH ↦ ?_
    obtain ⟨d, hray⟩ := hray_of hact hfin
    have hik : i ≠ k := (isActiveRefLine_of_hasActiveDistCoord ha2 hk i).mp hact
    by_cases hi : i = i₀
    · cases b
      · rcases eq_or_ne s s₀ with rfl | hne
        · rw [hi]; exact mem_connectedComponentIn hv₀T
        · exfalso; simp only [signReal_false, neg_one_mul, neg_pos] at hv0H hvH
          rw [signedVal_nonhorizontalVertex κ hfin, hi] at hvH
          rw [signedVal_nonhorizontalVertex κ hfin0] at hv0H
          have hnum : 0 < |coneLinearVal A a| * (planeMaxNorm A / κ) :=
            mul_pos (abs_pos.mpr hD) hq
          have hd1 : planeMaxNorm A / κ -
              signReal s * coneLinearVal A (refDirection a i₀) < 0 := by
            by_contra hge; linarith [div_nonneg hnum.le (not_lt.mp hge)]
          have hd2 : planeMaxNorm A / κ -
              signReal s₀ * coneLinearVal A (refDirection a i₀) < 0 := by
            by_contra hge; linarith [div_nonneg hnum.le (not_lt.mp hge)]
          cases s <;> cases s₀ <;> first
            | exact absurd rfl hne
            | (simp only [signReal_true, signReal_false] at hd1 hd2; linarith)
      · let i' := if i₀ = (otherCoords k).1 then (otherCoords k).2 else (otherCoords k).1
        have hi'ne : i' ≠ i₀ := by
          dsimp only [i']; split_ifs with h <;>
            [exact h ▸ (otherCoords_ne k).2.2.symm; exact Ne.symm h]
        have hi'k : i' ≠ k := by
          dsimp only [i']; split_ifs <;>
            [exact (otherCoords_ne k).2.1.symm; exact (otherCoords_ne k).1.symm]
        have hact' := (isActiveRefLine_of_hasActiveDistCoord ha2 hk i').mpr hi'k
        obtain ⟨s', hfin', hv'p⟩ := exists_sameSide_vertex_on_activeRefLine hA hκ hdeg i'
        obtain ⟨d', hray'⟩ := hray_of hact' hfin'
        have hv'H : 0 < signReal true * signedVal A a (nonhorizontalVertex a A κ i' s') := by
          simpa using hv'p
        have hconn' := (connected_step_of_adj ha2 hA hκ hdeg true hfin0 hfin' hray0 hray'
          (areAdjacentRays_nonintermediate_of_ne ha2 hk hik0 hi'k hi'ne.symm d₀ d')
          hv0H hv'H).mp (mem_connectedComponentIn hv₀T)
        exact (connected_step_of_adj ha2 hA hκ hdeg true hfin' hfin hray' hray
          (areAdjacentRays_nonintermediate_of_ne ha2 hk hi'k hik (hi ▸ hi'ne) d' d)
          hv'H hvH).mp hconn'
    · exact (connected_step_of_adj ha2 hA hκ hdeg b hfin0 hfin hray0 hray
        (areAdjacentRays_nonintermediate_of_ne ha2 hk hik0 hik (Ne.symm hi) d₀ d)
        hv0H hvH).mp (mem_connectedComponentIn hv₀T)
  · push Not at hex
    have hi : IsIntermediateLine a := (not_hasActiveDistCoord_iff ha_ne).mp hex
    have ha2_ne : a 2 ≠ 0 := by simp [ha2]
    let rs₀ := decide (0 < a 0); let rs₁ := decide (0 < a 1)
    let f : Fin 6 → ℝ := fun m ↦
      signedVal A a (signReal (rayCycle6 rs₀ rs₁ m).2 • refDirection a (rayCycle6 rs₀ rs₁ m).1)
    have hopp : ∀ m : Fin 6, f (m + 3) = -f m := fun m ↦ by
      dsimp [f]; rw [(rayCycle6_opp rs₀ rs₁ m).1, (rayCycle6_opp rs₀ rs₁ m).2, signReal_not,
        neg_smul, ← neg_one_smul ℝ _, signedVal_smul]; ring
    obtain ⟨d₀, b₀, hs0_eq, _, hv0p, hm₀_lt⟩ := active_vertex_on_ray ha2 hA hκ hdeg hact0 hfin0
    rw [bool_eq_of_signReal_mul_pos hv0p hv0H] at hs0_eq hm₀_lt
    obtain ⟨m₀, hm₀_eq⟩ := rayCycle6_surj rs₀ rs₁ (i₀, d₀)
    have hm₀ : f m₀ < signReal b * (planeMaxNorm A / κ) := by dsimp [f]; rwa [hm₀_eq]
    let σa := decide (0 < coneLinearVal A a)
    let vcyc : Fin 6 → PiLp 1 (fun _ : Fin 3 ↦ ℝ) := fun m ↦
      nonhorizontalVertex a A κ (rayCycle6 rs₀ rs₁ m).1 (vertSign σa (rayCycle6 rs₀ rs₁ m).2 b)
    have hvcyc_spec : ∀ m, f m < signReal b * (planeMaxNorm A / κ) →
        IsFiniteVertex a A κ (rayCycle6 rs₀ rs₁ m).1 (vertSign σa (rayCycle6 rs₀ rs₁ m).2 b) ∧
        vcyc m ∈ activeRay a (rayCycle6 rs₀ rs₁ m).1 (rayCycle6 rs₀ rs₁ m).2 ∧
        0 < signReal b * signedVal A a (vcyc m) := fun m hm ↦
      signedVal_ray_vertex ha2 hA hκ hdeg (isActiveRefLine_of_intermediate ha2_ne hi _) _ b hm
    have hv₀_mem : vcyc m₀ ∈ connectedComponentIn T v₀ :=
      (show v₀ = vcyc m₀ by dsimp [v₀, vcyc]; rw [hm₀_eq, hs0_eq]) ▸
        mem_connectedComponentIn hv₀T
    have hprop := fin6_propagate_of_lt hq b hopp (rayCycle6_between_val ha2 hi) hm₀ hv₀_mem
      (fun m hm hm1 ↦ connected_step_of_adj ha2 hA hκ hdeg b
        (hvcyc_spec m hm).1 (hvcyc_spec (m + 1) hm1).1
        (hvcyc_spec m hm).2.1 (hvcyc_spec (m + 1) hm1).2.1
        (rayCycle6_adj ha2 hi m) (hvcyc_spec m hm).2.2 (hvcyc_spec (m + 1) hm1).2.2)
    refine isConnected_halfSpace_of_vertices ha2 hA hκ hdeg b hv₀T fun i s hact hfin hvH ↦ ?_
    obtain ⟨d, b', hs_eq, _, hvp, hlt⟩ := active_vertex_on_ray ha2 hA hκ hdeg hact hfin
    rw [bool_eq_of_signReal_mul_pos hvp hvH] at hs_eq hlt
    obtain ⟨m, hm_eq⟩ := rayCycle6_surj rs₀ rs₁ (i, d)
    rw [show nonhorizontalVertex a A κ i s = vcyc m by dsimp [vcyc]; rw [hm_eq, hs_eq]]
    exact hprop m (by dsimp [f]; rwa [hm_eq])

private lemma not_isBounded_of_abs_ge {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (ha2 : a 2 = 1)
    (hA : A ≠ 0) {κ : ℝ} (hκ : 0 < κ) (hdeg : IsNondegenerateCone A a) {i₀ : Fin 3}
    (hact : IsActiveRefLine a i₀)
    (hge : planeMaxNorm A / κ ≤ |coneLinearVal A (refDirection a i₀)|) :
    ¬ Bornology.IsBounded (taxicabCone a A κ ∩ slicingPlane) := by
  have hM : 0 < planeMaxNorm A := (planeMaxNorm_pos_iff A).mpr hA
  have hq : 0 < planeMaxNorm A / κ := div_pos hM hκ
  have hA01 : A 0 ≠ 0 ∨ A 1 ≠ 0 := by
    by_contra h0; push Not at h0; rw [coneLinearVal_refDirection] at hge
    fin_cases i₀ <;> simp [h0.1, h0.2] at hge <;> linarith
  obtain ⟨d₀, hu₀_val⟩ : ∃ d₀ : Bool, signedVal A a (signReal d₀ • refDirection a i₀) =
      |coneLinearVal A (refDirection a i₀)| := by
    by_cases hp : 0 ≤ signedVal A a (refDirection a i₀)
    · exact ⟨true, by rw [signReal_true, one_smul, ← abs_of_nonneg hp, abs_signedVal]⟩
    · exact ⟨false, by rw [signedVal_smul, signReal_false, neg_one_mul,
        ← abs_of_neg (not_le.mp hp), abs_signedVal]⟩
  let u₀ := signReal d₀ • refDirection a i₀
  have hu₀_L : coneLinearVal A u₀ ≠ 0 := fun h0 ↦ by
    have := abs_signedVal A a u₀; rw [hu₀_val, abs_abs, h0, abs_zero] at this; linarith
  obtain ⟨p₀, hp0_2, hp0_L⟩ :
      ∃ p₀ : PiLp 1 (fun _ : Fin 3 ↦ ℝ), p₀ 2 = 1 ∧ coneLinearVal A p₀ = 0 := by
    rcases hA01 with h0 | h1
    · exact ⟨mkVec3 (-A 2 / A 0) 0 1, rfl, by simp [coneLinearVal_def]; field_simp [h0]; ring⟩
    · exact ⟨mkVec3 0 (-A 2 / A 1) 1, rfl, by simp [coneLinearVal_def]; field_simp [h1]; ring⟩
  let w := mkVec3 (-A 1) (A 0) 0
  have hw_L : coneLinearVal A w = 0 := by simp [w, coneLinearVal_def]; ring
  have hw_ne : w ≠ 0 := fun hw0 ↦ hA01.elim
    (fun h0 ↦ h0 (by simpa [w] using congrArg (· 1) hw0))
    (fun h1 ↦ h1 (neg_eq_zero.mp (by simpa [w] using congrArg (· 0) hw0)))
  let z : ℝ → PiLp 1 (fun _ : Fin 3 ↦ ℝ) := fun θ ↦ (1 - θ) • u₀ + θ • w
  have hz_cont : Continuous fun θ : ℝ ↦ ‖z θ‖ := by
    change Continuous fun θ : ℝ ↦ ‖(1 - θ) • u₀ + θ • w‖
    fun_prop
  obtain ⟨θ₀, _, hmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (zero_le_one (α := ℝ))) hz_cont.continuousOn
  have hm₀_pos : 0 < ‖z θ₀‖ := by
    by_contra hle
    have hz0 : z θ₀ = 0 := norm_eq_zero.mp (le_antisymm (not_lt.mp hle) (norm_nonneg _))
    have hL0 : (1 - θ₀) * coneLinearVal A u₀ = 0 := by
      have := congrArg (coneLinearVal A) hz0; dsimp [z] at this
      simpa [coneLinearVal_add, coneLinearVal_smul, hw_L,
        show coneLinearVal A 0 = 0 by simp [coneLinearVal_def]] using this
    exact hw_ne (by simpa [z, (by linarith [(mul_eq_zero.mp hL0).resolve_right hu₀_L] : θ₀ = 1)]
      using hz0)
  intro hbd; obtain ⟨r, hr⟩ := hbd.subset_closedBall (0 : PiLp 1 (fun _ : Fin 3 ↦ ℝ))
  let R₀ := max r 0 + ‖a‖ + ‖p₀‖ + 1; let t := R₀ / ‖z θ₀‖
  have ht : 0 < t := div_pos
    (by dsimp [R₀]; linarith [le_max_right r 0, norm_nonneg a, norm_nonneg p₀]) hm₀_pos
  let γ : ℝ → PiLp 1 (fun _ : Fin 3 ↦ ℝ) := fun θ ↦ (1 - θ) • (a + t • u₀) + θ • (p₀ + t • w)
  let g : ℝ → ℝ := fun θ ↦ infDist (γ θ) (taxicabLine a) - κ * infDist (γ θ) (taxicabPlane A)
  have hg_cont : Continuous g := by
    have hγ : Continuous γ := ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
    exact ((continuous_infDist_pt _).comp hγ).sub
      (continuous_const.mul ((continuous_infDist_pt _).comp hγ))
  have hg0 : g 0 < 0 := by
    have hd_line : infDist (γ 0) (taxicabLine a) = t := by
      rw [show γ 0 = a + (t * signReal d₀) • refDirection a i₀ by simp [γ, u₀, smul_smul],
        infDist_taxicabLine_add_smul_refDirection ha2 hact, abs_mul, abs_signReal, mul_one,
        abs_of_pos ht]
    have hsv0 : signedVal A a (γ 0) =
        |coneLinearVal A a| + t * |coneLinearVal A (refDirection a i₀)| := by
      rw [show γ 0 = a + t • u₀ by simp [γ], signedVal_add, signedVal_smul, signedVal_self,
        hu₀_val]
    have hL_ge : |coneLinearVal A a| + t * (planeMaxNorm A / κ) ≤ |coneLinearVal A (γ 0)| := by
      calc |coneLinearVal A a| + t * (planeMaxNorm A / κ)
        _ ≤ |coneLinearVal A a| + t * |coneLinearVal A (refDirection a i₀)| := by gcongr
        _ = signedVal A a (γ 0) := hsv0.symm
        _ ≤ |signedVal A a (γ 0)| := le_abs_self _
        _ = |coneLinearVal A (γ 0)| := abs_signedVal A a (γ 0)
    have hD_pos : 0 < |coneLinearVal A a| :=
      abs_pos.mpr ((isNondegenerateCone_iff_coneLinearVal_ne_zero A a).mp hdeg)
    have hd_plane : t < κ * infDist (γ 0) (taxicabPlane A) := by
      rw [infDist_taxicabPlane_eq_div_planeMaxNorm hA]
      calc t = κ * (t * (planeMaxNorm A / κ)) / planeMaxNorm A := by field_simp [hM.ne', hκ.ne']
        _ < κ * (|coneLinearVal A a| + t * (planeMaxNorm A / κ)) / planeMaxNorm A := by
            rw [div_lt_div_iff_of_pos_right hM]; exact mul_lt_mul_of_pos_left (by linarith) hκ
        _ ≤ κ * |coneLinearVal A (γ 0)| / planeMaxNorm A := by gcongr
        _ = κ * (|coneLinearVal A (γ 0)| / planeMaxNorm A) := by ring
    dsimp [g]; linarith
  have hg1 : 0 ≤ g 1 := by
    have hL1 : coneLinearVal A (γ 1) = 0 := by
      rw [show γ 1 = p₀ + t • w by simp [γ], coneLinearVal_add, coneLinearVal_smul, hp0_L, hw_L,
        mul_zero, add_zero]
    dsimp [g]; rw [infDist_taxicabPlane_eq_div_planeMaxNorm hA, hL1, abs_zero, zero_div, mul_zero,
      sub_zero]; exact infDist_nonneg
  obtain ⟨θ, hθ, hzero⟩ := intermediate_value_Icc zero_le_one hg_cont.continuousOn ⟨hg0.le, hg1⟩
  have hmem : γ θ ∈ taxicabCone a A κ ∩ slicingPlane := ⟨sub_eq_zero.mp hzero, by
    rw [mem_slicingPlane_iff]; simp only [γ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ha2,
      hp0_2, show u₀ 2 = 0 by simp [u₀, refDirection_apply_two], show w 2 = 0 from rfl, mul_zero,
      add_zero, mul_one]; ring⟩
  have hy_bd : ‖(1 - θ) • a + θ • p₀‖ ≤ ‖a‖ + ‖p₀‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr hθ.2), abs_of_nonneg hθ.1]
    nlinarith [norm_nonneg a, norm_nonneg p₀, hθ.1, hθ.2]
  have hlow : R₀ ≤ t * ‖z θ‖ :=
    (show R₀ = t * ‖z θ₀‖ by dsimp [t]; exact (div_mul_cancel₀ _ hm₀_pos.ne').symm) ▸
      mul_le_mul_of_nonneg_left (hmin hθ) ht.le
  have hup : t * ‖z θ‖ ≤ r + (‖a‖ + ‖p₀‖) := by
    calc t * ‖z θ‖ = ‖t • z θ‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
      _ = ‖γ θ - ((1 - θ) • a + θ • p₀)‖ := by
          rw [show γ θ = ((1 - θ) • a + θ • p₀) + t • z θ by dsimp [γ, z]; module,
            add_sub_cancel_left]
      _ ≤ ‖γ θ‖ + ‖(1 - θ) • a + θ • p₀‖ := norm_sub_le _ _
      _ ≤ r + (‖a‖ + ‖p₀‖) := add_le_add (by simpa [dist_zero_right] using hr hmem) hy_bd
  dsimp [R₀] at hlow; linarith [le_max_left r 0]

private lemma all_vertices_pos_of_not_exists_opp {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (hA : A ≠ 0) {κ : ℝ} (hκ : 0 < κ) (hdeg : IsNondegenerateCone A a)
    (hno : ∀ i : Fin 3, IsActiveRefLine a i →
      ¬ (IsFiniteVertex a A κ i true ∧ IsFiniteVertex a A κ i false ∧
        OppositeSidesOfSlicePlane A (nonhorizontalVertex a A κ i true)
          (nonhorizontalVertex a A κ i false))) :
    ∀ i s, IsActiveRefLine a i → IsFiniteVertex a A κ i s →
      0 < signedVal A a (nonhorizontalVertex a A κ i s) := by
  intro i s hact hfin
  have hq : 0 < planeMaxNorm A / κ := div_pos ((planeMaxNorm_pos_iff A).mpr hA) hκ
  have hnum : 0 < |coneLinearVal A a| * (planeMaxNorm A / κ) :=
    mul_pos (abs_pos.mpr ((isNondegenerateCone_iff_coneLinearVal_ne_zero A a).mp hdeg)) hq
  by_contra hle; push Not at hle; rw [signedVal_nonhorizontalVertex κ hfin] at hle
  have hden_neg : planeMaxNorm A / κ - signReal s * coneLinearVal A (refDirection a i) < 0 := by
    by_contra hge
    have hne : planeMaxNorm A / κ - signReal s * coneLinearVal A (refDirection a i) ≠ 0 :=
      fun hz ↦ hfin (by rw [vertexDenom_eq_signReal_mul, hz, mul_zero])
    linarith [div_pos hnum (lt_of_le_of_ne (not_lt.mp hge) hne.symm)]
  have habs : planeMaxNorm A / κ < |coneLinearVal A (refDirection a i)| := by
    have h1 : |signReal s * coneLinearVal A (refDirection a i)| =
        |coneLinearVal A (refDirection a i)| := by rw [abs_mul, abs_signReal, one_mul]
    exact h1 ▸ lt_of_lt_of_le (by linarith) (le_abs_self _)
  obtain ⟨hft, hff⟩ := (isFiniteVertex_both_iff hA hκ i).mpr habs.ne'
  exact hno i hact ⟨hft, hff, (oppositeSidesOfSlicePlane_vertices_iff hA hκ hdeg hft hff).mpr habs⟩

private lemma isConnected_section_of_not_exists_opp {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (ha2 : a 2 = 1) (hA : A ≠ 0) {κ : ℝ} (hκ : 0 < κ) (hdeg : IsNondegenerateCone A a)
    (hno : ∀ i : Fin 3, IsActiveRefLine a i →
      ¬ (IsFiniteVertex a A κ i true ∧ IsFiniteVertex a A κ i false ∧
        OppositeSidesOfSlicePlane A (nonhorizontalVertex a A κ i true)
          (nonhorizontalVertex a A κ i false)))
    (hseed : ∃ i₀ s₀, IsActiveRefLine a i₀ ∧ IsFiniteVertex a A κ i₀ s₀ ∧
      0 < signReal true * signedVal A a (nonhorizontalVertex a A κ i₀ s₀)) :
    IsConnected (taxicabCone a A κ ∩ slicingPlane) := by
  have hsub : taxicabCone a A κ ∩ slicingPlane ⊆
      taxicabCone a A κ ∩ slicingPlane ∩ {x | 0 < signReal true * signedVal A a x} := by
    intro x hx; refine ⟨hx, ?_⟩
    obtain ⟨i, s, R, hact, hfin, hpre, hR_sub, hvR, hxR⟩ :=
      preconnected_to_vertex_of_mem_section ha2 hA hκ hdeg hx
    exact (preconnected_subset_halfSpace ha2 hA hdeg hpre hR_sub hvR hxR).mpr
      (by simpa using all_vertices_pos_of_not_exists_opp hA hκ hdeg hno i s hact hfin)
  rw [subset_antisymm hsub (fun _ h ↦ h.1)]
  exact isConnected_halfSpace_aux ha2 hA hκ hdeg true hseed

private lemma hasActiveDistCoord_unique {a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} {k m : Fin 3}
    (hk : HasActiveDistCoord a k) (hm : HasActiveDistCoord a m) : k = m := by
  fin_cases k <;> fin_cases m <;> simp_all [hasActiveDistCoord_def]

private lemma exists_halfSpace_seed {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (ha2 : a 2 = 1)
    (hA : A ≠ 0) {κ : ℝ} (hκ : 0 < κ) (hdeg : IsNondegenerateCone A a) (b : Bool)
    (hb : b = false → ∃ i, IsActiveRefLine a i ∧
      IsFiniteVertex a A κ i true ∧ IsFiniteVertex a A κ i false ∧
      OppositeSidesOfSlicePlane A (nonhorizontalVertex a A κ i true)
        (nonhorizontalVertex a A κ i false)) :
    ∃ i₀ s₀, IsActiveRefLine a i₀ ∧ IsFiniteVertex a A κ i₀ s₀ ∧
      0 < signReal b * signedVal A a (nonhorizontalVertex a A κ i₀ s₀) := by
  cases b
  · obtain ⟨i₀, hact0, hT, hF, hopp⟩ := hb rfl
    have hne : signedVal A a (nonhorizontalVertex a A κ i₀ true) ≠ 0 :=
      mul_ne_zero (signReal_ne_zero _) (coneLinearVal_ne_zero_of_mem_section ha2 hA hdeg
        ⟨nonhorizontalVertex_mem_taxicabCone ha2 hA hκ hact0 hdeg hT,
          nonhorizontalVertex_mem_slicingPlane ha2 κ i₀ true⟩)
    rcases lt_or_gt_of_ne hne with hn | hp
    · exact ⟨i₀, true, hact0, hT, by simpa using hn⟩
    · exact ⟨i₀, false, hact0, hF, by simpa using (sameSide_of_opp_cone (a := a) hopp).1 hp⟩
  · have hact0 : IsActiveRefLine a 2 ∨ IsActiveRefLine a 0 := by
      by_cases h2 : IsActiveRefLine a 2; · exact Or.inl h2
      · refine Or.inr ?_; rw [isActiveRefLine_of_z_eq_one_iff ha2] at h2 ⊢; push Not at h2
        obtain ⟨k, hk, hk2⟩ := h2
        exact fun m hm hm0 ↦ absurd (hm0.trans ((hasActiveDistCoord_unique hm hk).trans hk2.symm))
          (by decide)
    rcases hact0 with hact | hact <;>
      obtain ⟨s, hfin, hp⟩ := exists_sameSide_vertex_on_activeRefLine hA hκ hdeg _ <;>
      exact ⟨_, s, hact, hfin, by simpa using hp⟩

private lemma not_isConnected_of_equiv_fin2 {S : Set (PiLp 1 (fun _ : Fin 3 ↦ ℝ))}
    (hc : IsConnected S) (h2 : Nonempty (ConnectedComponents S ≃ Fin 2)) : False := by
  obtain ⟨e1⟩ := isConnected_iff_nonempty_connectedComponents_equiv_fin1.mp hc
  obtain ⟨e2⟩ := h2; have hcard := Fintype.card_congr (e1.symm.trans e2); simp at hcard

/-- Ellipse vertex criterion: `C ∩ S` is an ellipse (`IsEllipseSection`) if and only if on every
active reference line both vertices are finite and lie on the same side of `P^S`. -/
theorem isEllipseSection_iff_all_finite_sameSide {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (ha2 : a 2 = 1) (hA : A ≠ 0) {κ : ℝ} (hκ : 0 < κ) (hdeg : IsNondegenerateCone A a) :
    IsEllipseSection (taxicabCone a A κ ∩ slicingPlane) ↔
      ∀ i : Fin 3, IsActiveRefLine a i →
        IsFiniteVertex a A κ i true ∧ IsFiniteVertex a A κ i false ∧
        SameSideOfSlicePlane A (nonhorizontalVertex a A κ i true)
          (nonhorizontalVertex a A κ i false) := by
  constructor
  · intro hell i hact; by_contra hnot; by_cases hinf : ∃ s : Bool, IsInfiniteVertex a A κ i s
    · exact not_isBounded_of_abs_ge ha2 hA hκ hdeg hact
        ((exists_isInfiniteVertex_iff hA hκ i).mp hinf).ge hell
    · push Not at hinf
      have hns : ¬ SameSideOfSlicePlane A (nonhorizontalVertex a A κ i true)
          (nonhorizontalVertex a A κ i false) := fun hs ↦ hnot ⟨hinf true, hinf false, hs⟩
      rw [sameSideOfSlicePlane_vertices_iff hA hκ hdeg (hinf true) (hinf false), not_lt] at hns
      exact not_isBounded_of_abs_ge ha2 hA hκ hdeg hact hns hell
  · intro hall
    let R : ℝ := ‖nonhorizontalVertex a A κ 0 true‖ + ‖nonhorizontalVertex a A κ 0 false‖ +
      ‖nonhorizontalVertex a A κ 1 true‖ + ‖nonhorizontalVertex a A κ 1 false‖ +
      ‖nonhorizontalVertex a A κ 2 true‖ + ‖nonhorizontalVertex a A κ 2 false‖
    have hball : ∀ i s, nonhorizontalVertex a A κ i s ∈
        closedBall (0 : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) R := fun i s ↦ by
      rw [mem_closedBall, dist_zero_right]
      have hnn : ∀ j t, 0 ≤ ‖nonhorizontalVertex a A κ j t‖ := fun _ _ ↦ norm_nonneg _
      fin_cases i <;> cases s <;>
        dsimp only [R, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;>
        linarith [hnn 0 true, hnn 0 false, hnn 1 true, hnn 1 false, hnn 2 true, hnn 2 false]
    have hno : ∀ i, IsActiveRefLine a i → ¬ (IsFiniteVertex a A κ i true ∧
        IsFiniteVertex a A κ i false ∧ OppositeSidesOfSlicePlane A
          (nonhorizontalVertex a A κ i true) (nonhorizontalVertex a A κ i false)) :=
      fun j hj ⟨hT, hF, hopp⟩ ↦ by
        have hlt := (sameSideOfSlicePlane_vertices_iff hA hκ hdeg (hall j hj).1
          (hall j hj).2.1).mp (hall j hj).2.2
        linarith [(oppositeSidesOfSlicePlane_vertices_iff hA hκ hdeg hT hF).mp hopp]
    have hpos := all_vertices_pos_of_not_exists_opp hA hκ hdeg hno
    refine (isBounded_closedBall (x := (0 : PiLp 1 (fun _ : Fin 3 ↦ ℝ))) (r := R)).subset
      fun x hx ↦ ?_
    rw [taxicabCone_inter_slicingPlane_eq ha2 hA hκ hdeg] at hx
    simp only [mem_union, mem_ofPred_eq, mem_iUnion] at hx
    rcases hx with ((⟨i, s, _, _, rfl⟩ | ⟨p, _, hxseg⟩) | ⟨p, hp, _⟩) | ⟨q, hq_inf, _⟩
    · exact hball i s
    · exact (convex_closedBall (0 : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) R).segment_subset
        (hball p.1.1 p.1.2) (hball p.2.1 p.2.2) hxseg
    · exfalso; obtain ⟨hfin1, hfin2, hopp, d₁, d₂, hadj, _⟩ := hp
      have hm1 := hpos p.1.1 p.1.2 hadj.1 hfin1
      have hm2 := hpos p.2.1 p.2.2 (areAdjacentRays_neg ha2 (areAdjacentRays_symm hadj)).1 hfin2
      linarith [(sameSide_of_opp_cone (a := a) hopp).1 hm1]
    · exfalso; obtain ⟨s₂, hs₂⟩ := hq_inf.2.1
      obtain ⟨hft, hff, _⟩ := hall q.2.1 hq_inf.2.2.1.2.1
      cases s₂ <;> [exact hff hs₂; exact hft hs₂]

/-- Ellipse vertex criterion (opposite-sides-of-`a` equivalent): `C ∩ S` is an ellipse if and only
if on every active reference line both vertices are finite and `a` lies between them. -/
theorem isEllipseSection_iff_all_finite_openSegment {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (ha2 : a 2 = 1) (hA : A ≠ 0) {κ : ℝ} (hκ : 0 < κ) (hdeg : IsNondegenerateCone A a) :
    IsEllipseSection (taxicabCone a A κ ∩ slicingPlane) ↔
      ∀ i : Fin 3, IsActiveRefLine a i →
        IsFiniteVertex a A κ i true ∧ IsFiniteVertex a A κ i false ∧
        a ∈ openSegment ℝ (nonhorizontalVertex a A κ i true)
          (nonhorizontalVertex a A κ i false) := by
  rw [isEllipseSection_iff_all_finite_sameSide ha2 hA hκ hdeg]
  refine forall₂_congr fun i _ ↦ ?_
  constructor <;> rintro ⟨hT, hF, h⟩ <;> exact ⟨hT, hF,
    by first | exact (mem_openSegment_vertices_iff_sameSide hA hκ hdeg hT hF).mpr h |
               exact (mem_openSegment_vertices_iff_sameSide hA hκ hdeg hT hF).mp h⟩

/-- Hyperbola vertex criterion: `C ∩ S` is a hyperbola (`IsHyperbolaSection`) if and only if on
some active reference line both vertices are finite and lie on opposite sides of `P^S`. -/
theorem isHyperbolaSection_iff_exists_oppositeSides {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (ha2 : a 2 = 1) (hA : A ≠ 0) {κ : ℝ} (hκ : 0 < κ) (hdeg : IsNondegenerateCone A a) :
    IsHyperbolaSection (taxicabCone a A κ ∩ slicingPlane) ↔
      ∃ i : Fin 3, IsActiveRefLine a i ∧
        IsFiniteVertex a A κ i true ∧ IsFiniteVertex a A κ i false ∧
        OppositeSidesOfSlicePlane A (nonhorizontalVertex a A κ i true)
          (nonhorizontalVertex a A κ i false) := by
  constructor
  · rintro ⟨_, hcomp⟩; by_contra hno; push Not at hno
    exact not_isConnected_of_equiv_fin2 (isConnected_section_of_not_exists_opp ha2 hA hκ hdeg
      (fun i hi ⟨hT, hF, hopp⟩ ↦ hno i hi hT hF hopp)
      (exists_halfSpace_seed ha2 hA hκ hdeg true fun h ↦ by simp at h)) hcomp
  · rintro ⟨i, hact, hfinT, hfinF, hopp⟩
    refine ⟨not_isBounded_of_abs_ge ha2 hA hκ hdeg hact
      ((oppositeSidesOfSlicePlane_vertices_iff hA hκ hdeg hfinT hfinF).mp hopp).le, ?_⟩
    let U₁ := {x : PiLp 1 (fun _ : Fin 3 ↦ ℝ) | 0 < signReal true * signedVal A a x}
    let U₂ := {x : PiLp 1 (fun _ : Fin 3 ↦ ℝ) | 0 < signReal false * signedVal A a x}
    have hdisj : Disjoint U₁ U₂ := disjoint_left.mpr fun x (hx1 : 0 < _) (hx2 : 0 < _) ↦ by
      simp only [signReal_true, signReal_false, one_mul, neg_one_mul] at hx1 hx2; linarith
    have hunion : taxicabCone a A κ ∩ slicingPlane =
        (taxicabCone a A κ ∩ slicingPlane ∩ U₁) ∪ (taxicabCone a A κ ∩ slicingPlane ∩ U₂) := by
      ext x; simp only [mem_union, mem_inter_iff, U₁, U₂, mem_ofPred_eq, signReal_true,
        signReal_false, one_mul, neg_one_mul, neg_pos]
      exact ⟨fun hx ↦ (lt_or_gt_of_ne (mul_ne_zero (signReal_ne_zero _)
        (coneLinearVal_ne_zero_of_mem_section ha2 hA hdeg hx))).elim
        (fun h ↦ Or.inr ⟨hx, h⟩) (fun h ↦ Or.inl ⟨hx, h⟩), fun h ↦ h.elim (·.1) (·.1)⟩
    exact nonempty_connectedComponents_equiv_fin2_of_union hunion
      (isConnected_halfSpace_aux ha2 hA hκ hdeg true
        (exists_halfSpace_seed ha2 hA hκ hdeg true fun h ↦ by simp at h))
      (isConnected_halfSpace_aux ha2 hA hκ hdeg false
        (exists_halfSpace_seed ha2 hA hκ hdeg false fun _ ↦ ⟨i, hact, hfinT, hfinF, hopp⟩))
      ⟨U₁, U₂, isOpen_lt continuous_const (continuous_const.mul (continuous_signedVal A a)),
        isOpen_lt continuous_const (continuous_const.mul (continuous_signedVal A a)),
        inter_subset_right, inter_subset_right, hdisj⟩

/-- Hyperbola vertex criterion (same-ray equivalent): `C ∩ S` is a hyperbola if and only if on some
active reference line both vertices are finite and lie on the same active ray starting at `a`. -/
theorem isHyperbolaSection_iff_exists_sameRay {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (ha2 : a 2 = 1) (hA : A ≠ 0) {κ : ℝ} (hκ : 0 < κ) (hdeg : IsNondegenerateCone A a) :
    IsHyperbolaSection (taxicabCone a A κ ∩ slicingPlane) ↔
      ∃ i : Fin 3, IsActiveRefLine a i ∧
        IsFiniteVertex a A κ i true ∧ IsFiniteVertex a A κ i false ∧
        ∃ d : Bool, nonhorizontalVertex a A κ i true ∈ activeRay a i d ∧
          nonhorizontalVertex a A κ i false ∈ activeRay a i d := by
  rw [isHyperbolaSection_iff_exists_oppositeSides ha2 hA hκ hdeg]
  exact exists_congr fun i ↦ ⟨fun ⟨hact, hT, hF, hopp⟩ ↦ ⟨hact, hT, hF,
    (oppositeSidesOfSlicePlane_vertices_iff_same_activeRay ha2 hA hκ hdeg hact hT hF).mp hopp⟩,
    fun ⟨hact, hT, hF, hray⟩ ↦ ⟨hact, hT, hF,
      (oppositeSidesOfSlicePlane_vertices_iff_same_activeRay ha2 hA hκ hdeg hact hT hF).mpr hray⟩⟩

/-- Parabola vertex criterion: `C ∩ S` is a parabola (`IsParabolaSection`) if and only if no active
reference line has opposite-side vertices and at least one active reference line has a vertex at
infinity. -/
theorem isParabolaSection_iff {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (ha2 : a 2 = 1) (hA : A ≠ 0)
    {κ : ℝ} (hκ : 0 < κ) (hdeg : IsNondegenerateCone A a) :
    IsParabolaSection (taxicabCone a A κ ∩ slicingPlane) ↔
      (∀ i : Fin 3, IsActiveRefLine a i →
        ¬ (IsFiniteVertex a A κ i true ∧ IsFiniteVertex a A κ i false ∧
          OppositeSidesOfSlicePlane A (nonhorizontalVertex a A κ i true)
            (nonhorizontalVertex a A κ i false))) ∧
      (∃ i : Fin 3, IsActiveRefLine a i ∧ ∃ s : Bool, IsInfiniteVertex a A κ i s) := by
  rw [isParabolaSection_def]; constructor
  · rintro ⟨hunb, hconn⟩
    refine ⟨fun i hact ⟨hT, hF, hopp⟩ ↦ not_isConnected_of_equiv_fin2 hconn
      ((isHyperbolaSection_iff_exists_oppositeSides ha2 hA hκ hdeg).mpr
        ⟨i, hact, hT, hF, hopp⟩).2, ?_⟩
    by_contra hno_inf; push Not at hno_inf; apply hunb
    change IsEllipseSection (taxicabCone a A κ ∩ slicingPlane)
    rw [isEllipseSection_iff_all_finite_sameSide ha2 hA hκ hdeg]
    intro i hact; refine ⟨hno_inf i hact true, hno_inf i hact false, ?_⟩
    by_contra hns
    rw [sameSideOfSlicePlane_vertices_iff hA hκ hdeg (hno_inf i hact true) (hno_inf i hact false),
      not_lt] at hns
    have hopp := (oppositeSidesOfSlicePlane_vertices_iff hA hκ hdeg (hno_inf i hact true)
      (hno_inf i hact false)).mpr (lt_of_le_of_ne hns ((isFiniteVertex_both_iff hA hκ i).mp
      ⟨hno_inf i hact true, hno_inf i hact false⟩).symm)
    exact not_isConnected_of_equiv_fin2 hconn
      ((isHyperbolaSection_iff_exists_oppositeSides ha2 hA hκ hdeg).mpr
        ⟨i, hact, hno_inf i hact true, hno_inf i hact false, hopp⟩).2
  · rintro ⟨hno_opp, i₀, hact0, hinf0⟩
    exact ⟨not_isBounded_of_abs_ge ha2 hA hκ hdeg hact0
      ((exists_isInfiniteVertex_iff hA hκ i₀).mp hinf0).ge,
      isConnected_section_of_not_exists_opp ha2 hA hκ hdeg hno_opp
        (exists_halfSpace_seed ha2 hA hκ hdeg true fun h ↦ by simp at h)⟩

end ConnectednessAndClassification

end Papers.arxiv_2207_07865
