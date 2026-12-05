module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alvise Sommarivaa, Marco Vianello, "InRS:
   implementing the indicator function of NURBS-shaped planar domains", arXiv:2201.02393,
   https://arxiv.org/abs/2201.02393. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Papers.arxiv_2201_02393.Defs

import PaperLib.Geometry.PlanarCurve.RayCrossing
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Order.IntermediateValue

/-!
# Monotone Bounding Boxes, Polynomial Sections, and Box Refinement

Formalizes the monotone bounding-box partition, global bounding-box enclosure, polynomial section
equations for ray intersections, and box subdivision from Section 2 of Alvise Sommariva and Marco
Vianello, *"inRS: implementing the indicator function of NURBS-shaped planar domains"*,
`arXiv:2201.02393v1` (`inrs0.tex`, lines 309–410, 467–505), under
standard Lean axioms.

## Main declarations
* `Papers.arxiv_2201_02393.MonotoneBox`, `RationalSplineSpan.monotoneBoxes`, `xSectionPoly`,
  `ySectionPoly`, `RationalSplineCurve.monotoneBoxes`, and `globalBoxRect`.

## Source correspondence
* Equation (5) (, `inrs0.tex:323-335`), Step `(i)` (`inrs0.tex:520-523`):
  `interiorCritFinset`, `critBreakpoints`, `monotoneBoxes`.
* Equation (6) (, `inrs0.tex:336-381`), Steps `(ii)`–`(iii)` (`inrs0.tex:524-530`):
  `MonotoneBox`, `a`, `b`, `c`, `d`, `rect`, `isLeast_alpha`, `isGreatest_alpha`, `isLeast_beta`,
  `isGreatest_beta`, `exists_cartesian_graph_of_a_lt_b`, `globalBoxRect`,
  `notMem_domain_of_notMem_globalBoxRect`.
* Equations (7)–(8) (, , `inrs0.tex:382-410`),
  Steps `(v)`, `(vii)` (`inrs0.tex:534-546`): `xSectionPoly`, `ySectionPoly`, `meetsDownwardRayBox`,
  `meetsLeftwardRayBox`, `vertRoot`, `horizRoot`, `downwardRay_inter_trace_eq`,
  `leftwardRay_inter_trace_eq`.
* Remark 2.1, Equation (12) (, `inrs0.tex:467-495`): `subBox`, `IsRefinement`,
  `uniformRefine`, `IsRefinement.c_eq_min_beta_and_isLeast`, `IsRefinement.biUnion_rect_subset`,
  `IsRefinement.volume_biUnion_rect_le`, `IsRefinement.biUnion_trace_eq`,
  `IsRefinement.downwardRay_inter_filter_eq`.

## Formalization Notes
None in this module.
-/
public section
noncomputable section
namespace Papers.arxiv_2201_02393

private lemma chain_mem_t0_le {α : Type*} {t0 t1 : α → ℝ} {xs : List α}
    (ht : ∀ x ∈ xs, t0 x < t1 x) (hc : ∀ i (hi : i + 1 < xs.length), t1 xs[i] = t0 xs[i + 1])
    {i j : ℕ} (hij : i ≤ j) (hj : j < xs.length) : t0 xs[i] ≤ t0 xs[j] := by
  induction j with
  | zero => simp [Nat.eq_zero_of_le_zero hij]
  | succ j ih =>
    rcases eq_or_lt_of_le hij with rfl | hlt
    exacts [le_rfl, (ih (Nat.lt_succ_iff.mp hlt) (Nat.lt_of_succ_lt hj)).trans
      ((ht xs[j] (List.getElem_mem _)).le.trans (hc j hj).le)]
private lemma chain_mem_t1_le {α : Type*} {t0 t1 : α → ℝ} {xs : List α}
    (ht : ∀ x ∈ xs, t0 x < t1 x) (hc : ∀ i (hi : i + 1 < xs.length), t1 xs[i] = t0 xs[i + 1])
    {i j : ℕ} (hij : i ≤ j) (hj : j < xs.length) : t1 xs[i] ≤ t1 xs[j] := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  exacts [le_rfl, (hc i (by omega)) ▸
    (chain_mem_t0_le ht hc hlt hj).trans (ht xs[j] (List.getElem_mem _)).le]
private lemma chain_mem_Icc_subset {α : Type*} {t0 t1 : α → ℝ} {xs : List α} (hne : xs ≠ [])
    (ht : ∀ x ∈ xs, t0 x < t1 x) (hc : ∀ i (hi : i + 1 < xs.length), t1 xs[i] = t0 xs[i + 1])
    {i : ℕ} (hi : i < xs.length) :
    Set.Icc (t0 xs[i]) (t1 xs[i]) ⊆ Set.Icc (t0 (xs.head hne)) (t1 (xs.getLast hne)) :=
  fun _ hx ↦ ⟨(List.head_eq_getElem hne ▸ chain_mem_t0_le ht hc (Nat.zero_le _) hi).trans hx.1,
    hx.2.trans (List.getLast_eq_getElem hne ▸ chain_mem_t1_le ht hc (by omega)
      (Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.one_pos))⟩
private lemma chain_mem_iUnion_Ico {α : Type*} {t0 t1 : α → ℝ} {xs : List α} (hne : xs ≠ [])
    (ht : ∀ x ∈ xs, t0 x < t1 x) (hc : ∀ i (hi : i + 1 < xs.length), t1 xs[i] = t0 xs[i + 1]) :
    (⋃ i : Fin xs.length, Set.Ico (t0 xs[i]) (t1 xs[i])) =
      Set.Ico (t0 (xs.head hne)) (t1 (xs.getLast hne)) := by
  have hpos := List.length_pos_of_ne_nil hne; ext t; simp only [Set.mem_iUnion, Set.mem_Ico]
  refine ⟨fun ⟨i, h0, h1⟩ ↦ ⟨(chain_mem_Icc_subset hne ht hc i.isLt ⟨h0, h1.le⟩).1,
    lt_of_lt_of_le h1 (chain_mem_Icc_subset hne ht hc i.isLt
      ⟨(ht xs[i] (List.getElem_mem _)).le, le_rfl⟩).2⟩, fun ⟨ht0, ht1⟩ ↦ ?_⟩
  let S := Finset.univ.filter fun i : Fin xs.length ↦ t < t1 xs[i]
  have hSne : S.Nonempty := ⟨⟨xs.length - 1, Nat.sub_lt hpos Nat.one_pos⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [List.getLast_eq_getElem] using ht1⟩⟩
  let i := S.min' hSne; refine ⟨i, ?_, (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2⟩
  by_cases hi0 : i.val = 0
  · have hh : xs[i] = xs.head hne := by rw [List.head_eq_getElem]; simp [Fin.getElem_fin, hi0]
    simpa [hh] using ht0
  · let i' : Fin xs.length := ⟨i.val - 1, by omega⟩
    have hnot : ¬ t < t1 xs[i'] := fun hlt ↦ not_le_of_gt
      (show i' < i from by change i.val - 1 < i.val; omega)
      (Finset.min'_le S i' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩))
    have hci := hc i'.val (by change i.val - 1 + 1 < _; omega)
    rw [show xs[i'.val + 1] = xs[i] by congr 1; simp [i']; omega] at hci
    exact hci ▸ not_lt.mp hnot
private lemma chain_mem_iUnion_Icc {α : Type*} {t0 t1 : α → ℝ} {xs : List α} (hne : xs ≠ [])
    (ht : ∀ x ∈ xs, t0 x < t1 x) (hc : ∀ i (hi : i + 1 < xs.length), t1 xs[i] = t0 xs[i + 1]) :
    (⋃ i : Fin xs.length, Set.Icc (t0 xs[i]) (t1 xs[i])) =
      Set.Icc (t0 (xs.head hne)) (t1 (xs.getLast hne)) := by
  have hpos := List.length_pos_of_ne_nil hne; ext t; simp only [Set.mem_iUnion, Set.mem_Icc]
  refine ⟨fun ⟨i, hx⟩ ↦ chain_mem_Icc_subset hne ht hc i.isLt hx, fun ⟨ht0, ht1⟩ ↦ ?_⟩
  rcases eq_or_lt_of_le ht1 with rfl | hlt
  · exact ⟨⟨xs.length - 1, Nat.sub_lt hpos Nat.one_pos⟩,
      by simpa [List.getLast_eq_getElem] using (ht (xs.getLast hne) (List.getLast_mem hne)).le,
      by simp [List.getLast_eq_getElem]⟩
  · have hm : t ∈ ⋃ i : Fin xs.length, Set.Ico (t0 xs[i]) (t1 xs[i]) := by
      rw [chain_mem_iUnion_Ico hne ht hc]; exact ⟨ht0, hlt⟩
    obtain ⟨i, hi0, hi1⟩ := Set.mem_iUnion.mp hm; exact ⟨i, hi0, hi1.le⟩
private lemma isLeast_isGreatest_of_mono_or_const {f : ℝ → ℝ} {t0 t1 : ℝ} (ht : t0 < t1)
    (h : StrictMonoOn f (Set.Icc t0 t1) ∨ StrictAntiOn f (Set.Icc t0 t1) ∨
      ∀ t ∈ Set.Icc t0 t1, f t = f t0) :
    IsLeast (f '' Set.Icc t0 t1) (min (f t0) (f t1)) ∧
      IsGreatest (f '' Set.Icc t0 t1) (max (f t0) (f t1)) := by
  have ht0 : t0 ∈ Set.Icc t0 t1 := ⟨le_rfl, ht.le⟩
  have ht1 : t1 ∈ Set.Icc t0 t1 := ⟨ht.le, le_rfl⟩
  have hmin : min (f t0) (f t1) ∈ f '' Set.Icc t0 t1 := by
    rcases min_choice (f t0) (f t1) with hm | hm <;> rw [hm] <;> [exact ⟨t0, ht0, rfl⟩;
      exact ⟨t1, ht1, rfl⟩]
  have hmax : max (f t0) (f t1) ∈ f '' Set.Icc t0 t1 := by
    rcases max_choice (f t0) (f t1) with hm | hm <;> rw [hm] <;> [exact ⟨t0, ht0, rfl⟩;
      exact ⟨t1, ht1, rfl⟩]
  refine ⟨⟨hmin, ?_⟩, ⟨hmax, ?_⟩⟩ <;> rintro _ ⟨t, hm, rfl⟩ <;> rcases h with hmo | han | hc
  exacts [min_le_of_left_le (hmo.monotoneOn ht0 hm hm.1),
    min_le_of_right_le (han.antitoneOn hm ht1 hm.2), hc t hm ▸ min_le_left _ _,
    le_max_of_le_right (hmo.monotoneOn hm ht1 hm.2),
    le_max_of_le_left (han.antitoneOn ht0 hm hm.1), hc t hm ▸ le_max_left _ _]
private lemma existsUnique_on_Icc_of_lt {f : ℝ → ℝ} {t0 t1 : ℝ} (ht : t0 < t1)
    (hcont : ContinuousOn f (Set.Icc t0 t1))
    (h : StrictMonoOn f (Set.Icc t0 t1) ∨ StrictAntiOn f (Set.Icc t0 t1) ∨
      ∀ t ∈ Set.Icc t0 t1, f t = f t0)
    (hlt : min (f t0) (f t1) < max (f t0) (f t1)) {v : ℝ}
    (hv : v ∈ Set.Icc (min (f t0) (f t1)) (max (f t0) (f t1))) :
    ∃! t, t ∈ Set.Icc t0 t1 ∧ f t = v := by
  have hinj : Set.InjOn f (Set.Icc t0 t1) := by
    rcases h with hm | ha | hc; exacts [hm.injOn, ha.injOn, by
      exfalso; rw [hc t1 ⟨ht.le, le_rfl⟩, min_self, max_self] at hlt; exact lt_irrefl _ hlt]
  obtain ⟨t, ht_mem, hft⟩ : ∃ t ∈ Set.Icc t0 t1, f t = v := by
    rcases le_total (f t0) (f t1) with hle | hle
    · rw [min_eq_left hle, max_eq_right hle] at hv; exact intermediate_value_Icc ht.le hcont hv
    · rw [min_eq_right hle, max_eq_left hle] at hv; exact intermediate_value_Icc' ht.le hcont hv
  exact ⟨t, ⟨ht_mem, hft⟩, fun s ⟨hs_mem, hfs⟩ ↦ hinj hs_mem ht_mem (hfs.trans hft.symm)⟩

/-! ### 1. Polynomial Section Equations and Local Monotone Bounding Boxes -/

namespace RationalSplineSpan
variable (s : RationalSplineSpan)
/-- Vertical-line polynomial `u - x * v`. -/ def xSectionPoly (x : ℝ) := s.u - Polynomial.C x * s.v
theorem xSectionPoly_def (x : ℝ) : s.xSectionPoly x = s.u - Polynomial.C x * s.v := by rfl
/-- Horizontal-line polynomial `w - y * z`. -/ def ySectionPoly (y : ℝ) :=
  s.w - Polynomial.C y * s.z
theorem ySectionPoly_def (y : ℝ) : s.ySectionPoly y = s.w - Polynomial.C y * s.z := by rfl
/-- Degree bound for `xSectionPoly`. -/ theorem natDegree_xSectionPoly_le (x : ℝ) :
    (s.xSectionPoly x).natDegree ≤ max s.pDeg s.qDeg :=
  xSectionPoly_def s x ▸ (Polynomial.natDegree_sub_le _ _).trans (max_le
    (s.hu_deg.trans (le_max_left _ _))
    ((Polynomial.natDegree_C_mul_le x s.v).trans (s.hv_deg.trans (le_max_right _ _))))
/-- Degree bound for `ySectionPoly`. -/ theorem natDegree_ySectionPoly_le (y : ℝ) :
    (s.ySectionPoly y).natDegree ≤ max s.pDeg s.qDeg :=
  ySectionPoly_def s y ▸ (Polynomial.natDegree_sub_le _ _).trans (max_le
    (s.hw_deg.trans (le_max_left _ _))
    ((Polynomial.natDegree_C_mul_le y s.z).trans (s.hz_deg.trans (le_max_right _ _))))
/-- Zero characterization for `xSectionPoly` on `[s.t0, s.t1]`. -/
theorem eval_xSectionPoly_eq_zero_iff (x : ℝ) {t : ℝ} (ht : t ∈ Set.Icc s.t0 s.t1) :
    (s.xSectionPoly x).eval t = 0 ↔ s.alpha t = x := by
  rw [xSectionPoly_def, s.alpha_def, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
    sub_eq_zero, div_eq_iff (s.hv_ne t ht), mul_comm]
/-- Zero characterization for `ySectionPoly` on `[s.t0, s.t1]`. -/
theorem eval_ySectionPoly_eq_zero_iff (y : ℝ) {t : ℝ} (ht : t ∈ Set.Icc s.t0 s.t1) :
    (s.ySectionPoly y).eval t = 0 ↔ s.beta t = y := by
  rw [ySectionPoly_def, s.beta_def, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
    sub_eq_zero, div_eq_iff (s.hz_ne t ht), mul_comm]
end RationalSplineSpan

/-- Local monotone box on `[t0, t1] ⊆ [span.t0, span.t1]` free of interior Wronskian zeros. -/
structure MonotoneBox where
  /-- Underlying rational spline span. -/ span : RationalSplineSpan
  /-- Left parameter endpoint. -/ t0 : ℝ
  /-- Right parameter endpoint. -/ t1 : ℝ
  /-- Nondegeneracy `t0 < t1`. -/ ht : t0 < t1
  /-- Subinterval inclusion. -/ hsub : Set.Icc t0 t1 ⊆ Set.Icc span.t0 span.t1
  /-- Open-interior root-freeness or identical vanishing of `span.wronskianX`. -/
  hx_mono : (∀ t ∈ Set.Ioo t0 t1, span.wronskianX.eval t ≠ 0) ∨ span.wronskianX = 0
  /-- Open-interior root-freeness or identical vanishing of `span.wronskianY`. -/
  hy_mono : (∀ t ∈ Set.Ioo t0 t1, span.wronskianY.eval t ≠ 0) ∨ span.wronskianY = 0

private lemma ray_inter_eq_aux {S : Set ℝ} {ev : ℝ → ℂ} {p₁ p₂ : ℂ → ℝ} {v₁ v₂ r : ℝ}
    (hr : r ∈ S) (h₁ : p₁ (ev r) = v₁) (hun : ∀ t ∈ S, p₁ (ev t) = v₁ → t = r) :
    {q ∈ ev '' S | p₁ q = v₁ ∧ p₂ q ≤ v₂} = if p₂ (ev r) ≤ v₂ then {ev r} else ∅ := by
  ext q; simp only [Set.mem_ofPred_eq, Set.mem_image]; refine ⟨?_, ?_⟩
  · rintro ⟨⟨t, ht, rfl⟩, hq₁, hq₂⟩; rw [hun t ht hq₁] at hq₂ ⊢
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hq₂ h, Set.mem_singleton_iff]
  · intro hq; split_ifs at hq with hle
    exacts [Set.mem_singleton_iff.mp hq ▸ ⟨⟨r, hr, rfl⟩, h₁, hle⟩, (Set.notMem_empty q hq).elim]

namespace MonotoneBox
section
variable (B : MonotoneBox)
/-- Left abscissa `min (α(t0), α(t1))`. -/ def a : ℝ := min (B.span.alpha B.t0) (B.span.alpha B.t1)
theorem a_def : B.a = min (B.span.alpha B.t0) (B.span.alpha B.t1) := by rfl
/-- Right abscissa `max (α(t0), α(t1))`. -/ def b : ℝ := max (B.span.alpha B.t0) (B.span.alpha B.t1)
theorem b_def : B.b = max (B.span.alpha B.t0) (B.span.alpha B.t1) := by rfl
/-- Lower ordinate `min (β(t0), β(t1))`. -/ def c : ℝ := min (B.span.beta B.t0) (B.span.beta B.t1)
theorem c_def : B.c = min (B.span.beta B.t0) (B.span.beta B.t1) := by rfl
/-- Upper ordinate `max (β(t0), β(t1))`. -/ def d : ℝ := max (B.span.beta B.t0) (B.span.beta B.t1)
theorem d_def : B.d = max (B.span.beta B.t0) (B.span.beta B.t1) := by rfl
/-- Rectangle `[B.a, B.b] ×ℂ [B.c, B.d]`. -/ def rect : Set ℂ := Set.Icc B.a B.b ×ℂ Set.Icc B.c B.d
theorem rect_def : B.rect = Set.Icc B.a B.b ×ℂ Set.Icc B.c B.d := by rfl
/-- Arc `B.span.eval '' [B.t0, B.t1]`. -/ def trace : Set ℂ := B.span.eval '' Set.Icc B.t0 B.t1
theorem trace_def : B.trace = B.span.eval '' Set.Icc B.t0 B.t1 := by rfl
@[simp, grind =] theorem mem_rect_iff (z : ℂ) :
    z ∈ B.rect ↔ z.re ∈ Set.Icc B.a B.b ∧ z.im ∈ Set.Icc B.c B.d := by
  rw [rect_def, Complex.mem_reProdIm]
/-- Strict monotonicity, strict antitonicity, or constancy of `α` on `[B.t0, B.t1]`. -/
theorem alpha_strictMono_or_strictAnti_or_const :
    StrictMonoOn B.span.alpha (Set.Icc B.t0 B.t1) ∨ StrictAntiOn B.span.alpha (Set.Icc B.t0 B.t1) ∨
      ∀ t ∈ Set.Icc B.t0 B.t1, B.span.alpha t = B.span.alpha B.t0 :=
  B.hx_mono.elim
    (fun h ↦ (B.span.strictMonoOn_or_strictAntiOn_alpha_of_no_roots B.ht B.hsub h).imp id Or.inl)
    fun h0 ↦ Or.inr (Or.inr fun _ ht ↦
      B.span.alpha_const_of_wronskianX_eq_zero h0 (B.hsub ht) (B.hsub ⟨le_rfl, B.ht.le⟩))
/-- Strict monotonicity, strict antitonicity, or constancy of `β` on `[B.t0, B.t1]`. -/
theorem beta_strictMono_or_strictAnti_or_const :
    StrictMonoOn B.span.beta (Set.Icc B.t0 B.t1) ∨ StrictAntiOn B.span.beta (Set.Icc B.t0 B.t1) ∨
      ∀ t ∈ Set.Icc B.t0 B.t1, B.span.beta t = B.span.beta B.t0 :=
  B.hy_mono.elim
    (fun h ↦ (B.span.strictMonoOn_or_strictAntiOn_beta_of_no_roots B.ht B.hsub h).imp id Or.inl)
    fun h0 ↦ Or.inr (Or.inr fun _ ht ↦
      B.span.beta_const_of_wronskianY_eq_zero h0 (B.hsub ht) (B.hsub ⟨le_rfl, B.ht.le⟩))
/-- `B.a` is least for `α` on `[B.t0, B.t1]`. -/ theorem isLeast_alpha :
    IsLeast (B.span.alpha '' Set.Icc B.t0 B.t1) B.a :=
  a_def B ▸ (isLeast_isGreatest_of_mono_or_const B.ht B.alpha_strictMono_or_strictAnti_or_const).1
/-- `B.b` is greatest for `α` on `[B.t0, B.t1]`. -/ theorem isGreatest_alpha :
    IsGreatest (B.span.alpha '' Set.Icc B.t0 B.t1) B.b :=
  b_def B ▸ (isLeast_isGreatest_of_mono_or_const B.ht B.alpha_strictMono_or_strictAnti_or_const).2
/-- `B.c` is least for `β` on `[B.t0, B.t1]`. -/ theorem isLeast_beta :
    IsLeast (B.span.beta '' Set.Icc B.t0 B.t1) B.c :=
  c_def B ▸ (isLeast_isGreatest_of_mono_or_const B.ht B.beta_strictMono_or_strictAnti_or_const).1
/-- `B.d` is greatest for `β` on `[B.t0, B.t1]`. -/ theorem isGreatest_beta :
    IsGreatest (B.span.beta '' Set.Icc B.t0 B.t1) B.d :=
  d_def B ▸ (isLeast_isGreatest_of_mono_or_const B.ht B.beta_strictMono_or_strictAnti_or_const).2
/-- Enclosure `α(t) ∈ [B.a, B.b]`. -/ theorem alpha_mem_Icc {t : ℝ} (ht : t ∈ Set.Icc B.t0 B.t1) :
    B.span.alpha t ∈ Set.Icc B.a B.b :=
  ⟨B.isLeast_alpha.2 ⟨t, ht, rfl⟩, B.isGreatest_alpha.2 ⟨t, ht, rfl⟩⟩
/-- Enclosure `β(t) ∈ [B.c, B.d]`. -/ theorem beta_mem_Icc {t : ℝ} (ht : t ∈ Set.Icc B.t0 B.t1) :
    B.span.beta t ∈ Set.Icc B.c B.d :=
  ⟨B.isLeast_beta.2 ⟨t, ht, rfl⟩, B.isGreatest_beta.2 ⟨t, ht, rfl⟩⟩
/-- Rectangle enclosure `B.trace ⊆ B.rect`. -/ theorem trace_subset_rect : B.trace ⊆ B.rect :=
  fun _ ⟨_, ht, hq⟩ ↦ hq ▸ (B.mem_rect_iff _).mpr ⟨B.span.eval_re _ ▸ B.alpha_mem_Icc ht,
    B.span.eval_im _ ▸ B.beta_mem_Icc ht⟩
/-- Degeneracy `B.a = B.b ↔ α` constant on `[B.t0, B.t1]`. -/ theorem a_eq_b_iff_alpha_const :
    B.a = B.b ↔ ∀ t ∈ Set.Icc B.t0 B.t1, B.span.alpha t = B.a :=
  ⟨fun hab _ ht ↦ le_antisymm (hab ▸ (B.alpha_mem_Icc ht).2) (B.alpha_mem_Icc ht).1, fun hc ↦ by
    rw [a_def, b_def, hc B.t0 ⟨le_rfl, B.ht.le⟩, hc B.t1 ⟨B.ht.le, le_rfl⟩, min_self, max_self]⟩
/-- Degeneracy `B.c = B.d ↔ β` constant on `[B.t0, B.t1]`. -/ theorem c_eq_d_iff_beta_const :
    B.c = B.d ↔ ∀ t ∈ Set.Icc B.t0 B.t1, B.span.beta t = B.c :=
  ⟨fun hcd _ ht ↦ le_antisymm (hcd ▸ (B.beta_mem_Icc ht).2) (B.beta_mem_Icc ht).1, fun hc ↦ by
    rw [c_def, d_def, hc B.t0 ⟨le_rfl, B.ht.le⟩, hc B.t1 ⟨B.ht.le, le_rfl⟩, min_self, max_self]⟩

/-! ### 2. Local Ray Intersections and Cartesian Graph Representation -/

/-- Downward-ray filter. -/ def meetsDownwardRayBox (P : ℂ) := B.a ≤ P.re ∧ P.re ≤ B.b ∧ B.c ≤ P.im
@[simp, grind =] theorem meetsDownwardRayBox_iff (P : ℂ) :
    B.meetsDownwardRayBox P ↔ B.a ≤ P.re ∧ P.re ≤ B.b ∧ B.c ≤ P.im := by rfl
/-- Decidability of `meetsDownwardRayBox`. -/ instance instDecidableMeetsDownwardRayBox (P : ℂ) :
    Decidable (B.meetsDownwardRayBox P) :=
  inferInstanceAs (Decidable (B.a ≤ P.re ∧ P.re ≤ B.b ∧ B.c ≤ P.im))
/-- Leftward-ray filter. -/ def meetsLeftwardRayBox (P : ℂ) := B.c ≤ P.im ∧ P.im ≤ B.d ∧ B.a ≤ P.re
@[simp, grind =] theorem meetsLeftwardRayBox_iff (P : ℂ) :
    B.meetsLeftwardRayBox P ↔ B.c ≤ P.im ∧ P.im ≤ B.d ∧ B.a ≤ P.re := by rfl
/-- Decidability of `meetsLeftwardRayBox`. -/ instance instDecidableMeetsLeftwardRayBox (P : ℂ) :
    Decidable (B.meetsLeftwardRayBox P) :=
  inferInstanceAs (Decidable (B.c ≤ P.im ∧ P.im ≤ B.d ∧ B.a ≤ P.re))
/-- Disjointness from downward ray. -/ theorem not_downwardRay_of_not_meetsDownwardRayBox {P : ℂ}
    (h : ¬ B.meetsDownwardRayBox P) : ∀ q ∈ B.trace, ¬ (q.re = P.re ∧ q.im ≤ P.im) :=
  fun q hq ⟨hre, him⟩ ↦ by
    have hr := (B.mem_rect_iff q).mp (B.trace_subset_rect hq)
    exact h ⟨hre ▸ hr.1.1, hre ▸ hr.1.2, hr.2.1.trans him⟩
/-- Disjointness from leftward ray. -/ theorem not_leftwardRay_of_not_meetsLeftwardRayBox {P : ℂ}
    (h : ¬ B.meetsLeftwardRayBox P) : ∀ q ∈ B.trace, ¬ (q.im = P.im ∧ q.re ≤ P.re) :=
  fun q hq ⟨him, hre⟩ ↦ by
    have hr := (B.mem_rect_iff q).mp (B.trace_subset_rect hq)
    exact h ⟨him ▸ hr.2.1, him ▸ hr.2.2, hr.1.1.trans hre⟩
/-- Unique root of `xSectionPoly x` on `[B.t0, B.t1]`. -/ theorem existsUnique_vertRoot
    (hab : B.a < B.b) {x : ℝ} (hx : x ∈ Set.Icc B.a B.b) :
    ∃! t, t ∈ Set.Icc B.t0 B.t1 ∧ (B.span.xSectionPoly x).eval t = 0 := by
  obtain ⟨t, ⟨ht, hft⟩, hun⟩ := existsUnique_on_Icc_of_lt B.ht
    (B.span.contDiffOn_alpha.continuousOn.mono B.hsub) B.alpha_strictMono_or_strictAnti_or_const
    (by rwa [← a_def, ← b_def]) (by rwa [← a_def, ← b_def])
  exact ⟨t, ⟨ht, (B.span.eval_xSectionPoly_eq_zero_iff x (B.hsub ht)).mpr hft⟩, fun s ⟨hs, hfs⟩ ↦
    hun s ⟨hs, (B.span.eval_xSectionPoly_eq_zero_iff x (B.hsub hs)).mp hfs⟩⟩
/-- Unique vertical root in `[B.t0, B.t1]`. -/ def vertRoot (hab : B.a < B.b) {x : ℝ}
    (hx : x ∈ Set.Icc B.a B.b) : ℝ := (B.existsUnique_vertRoot hab hx).choose
/-- Membership `B.vertRoot hab hx ∈ [B.t0, B.t1]`. -/ theorem vertRoot_mem (hab : B.a < B.b)
    {x : ℝ} (hx : x ∈ Set.Icc B.a B.b) : B.vertRoot hab hx ∈ Set.Icc B.t0 B.t1 :=
  (B.existsUnique_vertRoot hab hx).choose_spec.1.1
/-- Polynomial zero at `vertRoot`. -/ theorem vertRoot_xSectionPoly (hab : B.a < B.b) {x : ℝ}
    (hx : x ∈ Set.Icc B.a B.b) : (B.span.xSectionPoly x).eval (B.vertRoot hab hx) = 0 :=
  (B.existsUnique_vertRoot hab hx).choose_spec.1.2
/-- Abscissa identity `α(B.vertRoot hab hx) = x`. -/ @[simp] theorem vertRoot_alpha
    (hab : B.a < B.b) {x : ℝ} (hx : x ∈ Set.Icc B.a B.b) : B.span.alpha (B.vertRoot hab hx) = x :=
  (B.span.eval_xSectionPoly_eq_zero_iff x (B.hsub (B.vertRoot_mem hab hx))).mp
    (B.vertRoot_xSectionPoly hab hx)
/-- Uniqueness of `B.vertRoot hab hx` on `[B.t0, B.t1]`. -/ theorem vertRoot_unique
    (hab : B.a < B.b) {x : ℝ} (hx : x ∈ Set.Icc B.a B.b) {t : ℝ} (ht : t ∈ Set.Icc B.t0 B.t1)
    (hft : B.span.alpha t = x) : t = B.vertRoot hab hx :=
  (B.existsUnique_vertRoot hab hx).choose_spec.2 t
    ⟨ht, (B.span.eval_xSectionPoly_eq_zero_iff x (B.hsub ht)).mpr hft⟩
/-- Over-box ordinate bound when `B.d < P.im`. -/ theorem beta_vertRoot_lt_of_d_lt
    (hab : B.a < B.b) {P : ℂ} (hx : P.re ∈ Set.Icc B.a B.b) (hd : B.d < P.im) :
    B.span.beta (B.vertRoot hab hx) < P.im :=
  (B.beta_mem_Icc (B.vertRoot_mem hab hx)).2.trans_lt hd
/-- Exact downward-ray intersection set with `B.trace`. -/ theorem downwardRay_inter_trace_eq
    (hab : B.a < B.b) {P : ℂ} (hx : P.re ∈ Set.Icc B.a B.b) :
    {q ∈ B.trace | q.re = P.re ∧ q.im ≤ P.im} =
      if B.span.beta (B.vertRoot hab hx) ≤ P.im
      then {B.span.eval (B.vertRoot hab hx)} else ∅ := by
  rw [trace_def, ← B.span.eval_im]; exact ray_inter_eq_aux (p₁ := Complex.re) (p₂ := Complex.im)
    (B.vertRoot_mem hab hx) (by rw [B.span.eval_re, B.vertRoot_alpha])
    (fun t ht hre ↦ B.vertRoot_unique hab hx ht (B.span.eval_re t ▸ hre))
/-- Over-box downward-ray shortcut when `B.d < P.im`. -/ theorem downwardRay_inter_trace_of_d_lt
    (hab : B.a < B.b) {P : ℂ} (hx : P.re ∈ Set.Icc B.a B.b) (hd : B.d < P.im) :
    {q ∈ B.trace | q.re = P.re ∧ q.im ≤ P.im} = {B.span.eval (B.vertRoot hab hx)} := by
  rw [B.downwardRay_inter_trace_eq hab hx,
    ite_eq_left_iff.mpr fun h ↦ absurd (B.beta_vertRoot_lt_of_d_lt hab hx hd).le h]
/-- Unique root of `ySectionPoly y` on `[B.t0, B.t1]`. -/ theorem existsUnique_horizRoot
    (hcd : B.c < B.d) {y : ℝ} (hy : y ∈ Set.Icc B.c B.d) :
    ∃! t, t ∈ Set.Icc B.t0 B.t1 ∧ (B.span.ySectionPoly y).eval t = 0 := by
  obtain ⟨t, ⟨ht, hft⟩, hun⟩ := existsUnique_on_Icc_of_lt B.ht
    (B.span.contDiffOn_beta.continuousOn.mono B.hsub) B.beta_strictMono_or_strictAnti_or_const
    (by rwa [← c_def, ← d_def]) (by rwa [← c_def, ← d_def])
  exact ⟨t, ⟨ht, (B.span.eval_ySectionPoly_eq_zero_iff y (B.hsub ht)).mpr hft⟩, fun s ⟨hs, hfs⟩ ↦
    hun s ⟨hs, (B.span.eval_ySectionPoly_eq_zero_iff y (B.hsub hs)).mp hfs⟩⟩
/-- Unique horizontal root in `[B.t0, B.t1]`. -/ def horizRoot (hcd : B.c < B.d) {y : ℝ}
    (hy : y ∈ Set.Icc B.c B.d) : ℝ := (B.existsUnique_horizRoot hcd hy).choose
/-- Membership `B.horizRoot hcd hy ∈ [B.t0, B.t1]`. -/ theorem horizRoot_mem (hcd : B.c < B.d)
    {y : ℝ} (hy : y ∈ Set.Icc B.c B.d) : B.horizRoot hcd hy ∈ Set.Icc B.t0 B.t1 :=
  (B.existsUnique_horizRoot hcd hy).choose_spec.1.1
/-- Polynomial zero at `horizRoot`. -/ theorem horizRoot_ySectionPoly (hcd : B.c < B.d) {y : ℝ}
    (hy : y ∈ Set.Icc B.c B.d) : (B.span.ySectionPoly y).eval (B.horizRoot hcd hy) = 0 :=
  (B.existsUnique_horizRoot hcd hy).choose_spec.1.2
/-- Ordinate identity `β(B.horizRoot hcd hy) = y`. -/ @[simp] theorem horizRoot_beta
    (hcd : B.c < B.d) {y : ℝ} (hy : y ∈ Set.Icc B.c B.d) : B.span.beta (B.horizRoot hcd hy) = y :=
  (B.span.eval_ySectionPoly_eq_zero_iff y (B.hsub (B.horizRoot_mem hcd hy))).mp
    (B.horizRoot_ySectionPoly hcd hy)
/-- Uniqueness of `B.horizRoot hcd hy` on `[B.t0, B.t1]`. -/ theorem horizRoot_unique
    (hcd : B.c < B.d) {y : ℝ} (hy : y ∈ Set.Icc B.c B.d) {t : ℝ} (ht : t ∈ Set.Icc B.t0 B.t1)
    (hft : B.span.beta t = y) : t = B.horizRoot hcd hy :=
  (B.existsUnique_horizRoot hcd hy).choose_spec.2 t
    ⟨ht, (B.span.eval_ySectionPoly_eq_zero_iff y (B.hsub ht)).mpr hft⟩
/-- Right-of-box abscissa bound when `B.b < P.re`. -/ theorem alpha_horizRoot_lt_of_b_lt
    (hcd : B.c < B.d) {P : ℂ} (hy : P.im ∈ Set.Icc B.c B.d) (hb : B.b < P.re) :
    B.span.alpha (B.horizRoot hcd hy) < P.re :=
  (B.alpha_mem_Icc (B.horizRoot_mem hcd hy)).2.trans_lt hb
/-- Exact leftward-ray intersection set with `B.trace`. -/ theorem leftwardRay_inter_trace_eq
    (hcd : B.c < B.d) {P : ℂ} (hy : P.im ∈ Set.Icc B.c B.d) :
    {q ∈ B.trace | q.im = P.im ∧ q.re ≤ P.re} =
      if B.span.alpha (B.horizRoot hcd hy) ≤ P.re
      then {B.span.eval (B.horizRoot hcd hy)} else ∅ := by
  rw [trace_def, ← B.span.eval_re]; exact ray_inter_eq_aux (p₁ := Complex.im) (p₂ := Complex.re)
    (B.horizRoot_mem hcd hy) (by rw [B.span.eval_im, B.horizRoot_beta])
    (fun t ht him ↦ B.horizRoot_unique hcd hy ht (B.span.eval_im t ▸ him))
/-- Right-of-box leftward-ray shortcut when `B.b < P.re`. -/ theorem leftwardRay_inter_trace_of_b_lt
    (hcd : B.c < B.d) {P : ℂ} (hy : P.im ∈ Set.Icc B.c B.d) (hb : B.b < P.re) :
    {q ∈ B.trace | q.im = P.im ∧ q.re ≤ P.re} = {B.span.eval (B.horizRoot hcd hy)} := by
  rw [B.leftwardRay_inter_trace_eq hcd hy,
    ite_eq_left_iff.mpr fun h ↦ absurd (B.alpha_horizRoot_lt_of_b_lt hcd hy hb).le h]
/-- Cartesian monotone or constant graph representation of `B.trace` over `[B.a, B.b]`. -/
theorem exists_cartesian_graph_of_a_lt_b (hab : B.a < B.b) :
    ∃ g : ℝ → ℝ, ContinuousOn g (Set.Icc B.a B.b) ∧
      (B.c < B.d → StrictMonoOn g (Set.Icc B.a B.b) ∨ StrictAntiOn g (Set.Icc B.a B.b)) ∧
      (B.c = B.d → ∀ x ∈ Set.Icc B.a B.b, g x = B.c) ∧
      B.trace = (fun x : ℝ ↦ (x : ℂ) + (g x : ℂ) * Complex.I) '' Set.Icc B.a B.b := by
  have hca := B.span.contDiffOn_alpha.continuousOn.mono B.hsub
  have hcb := B.span.contDiffOn_beta.continuousOn.mono B.hsub
  let inv : ℝ → ℝ := fun x ↦ if hx : x ∈ Set.Icc B.a B.b then B.vertRoot hab hx else B.t0
  have hinv_eq {x} (hx : x ∈ Set.Icc B.a B.b) : inv x = B.vertRoot hab hx := by
    simp only [inv, hx, ↓reduceDIte]
  have hinv_m {x} (hx : x ∈ Set.Icc B.a B.b) := hinv_eq hx ▸ B.vertRoot_mem hab hx
  have hinv_r {x} (hx : x ∈ Set.Icc B.a B.b) : B.span.alpha (inv x) = x := by
    rw [hinv_eq hx, B.vertRoot_alpha]
  have hinv_l {t} (ht : t ∈ Set.Icc B.t0 B.t1) : inv (B.span.alpha t) = t := by
    rw [hinv_eq (B.alpha_mem_Icc ht)]; exact (B.vertRoot_unique hab _ ht rfl).symm
  let e : Set.Icc B.t0 B.t1 ≃ Set.Icc B.a B.b :=
    ⟨fun t ↦ ⟨B.span.alpha t.1, B.alpha_mem_Icc t.2⟩, fun x ↦ ⟨inv x.1, hinv_m x.2⟩,
      fun t ↦ Subtype.ext (hinv_l t.2), fun x ↦ Subtype.ext (hinv_r x.2)⟩
  have : CompactSpace (Set.Icc B.t0 B.t1) := isCompact_iff_compactSpace.mp isCompact_Icc
  have he_c : Continuous e := .subtype_mk (continuousOn_iff_continuous_domRestrict.mp hca) _
  have hinv_c : ContinuousOn inv (Set.Icc B.a B.b) := continuousOn_iff_continuous_domRestrict.mpr
    (continuous_subtype_val.comp (he_c.homeoOfEquivCompactToT2).symm.continuous)
  have hinv_ma : StrictMonoOn inv (Set.Icc B.a B.b) ∨ StrictAntiOn inv (Set.Icc B.a B.b) := by
    rcases B.alpha_strictMono_or_strictAnti_or_const with hm | ha | hc
    · exact Or.inl fun _ hx₁ _ hx₂ hlt ↦ not_le.mp fun hge ↦ not_le_of_gt hlt
        (hinv_r hx₂ ▸ hinv_r hx₁ ▸ hm.monotoneOn (hinv_m hx₂) (hinv_m hx₁) hge)
    · exact Or.inr fun _ hx₁ _ hx₂ hlt ↦ not_le.mp fun hge ↦ not_le_of_gt hlt
        (hinv_r hx₂ ▸ hinv_r hx₁ ▸ ha.antitoneOn (hinv_m hx₁) (hinv_m hx₂) hge)
    · rw [a_def, b_def, hc B.t1 ⟨B.ht.le, le_rfl⟩, min_self, max_self] at hab; exact hab.false.elim
  refine ⟨fun x ↦ B.span.beta (inv x), hcb.comp hinv_c (fun _ hx ↦ hinv_m hx),
    fun hcd ↦ ?_, fun hcd _ hx ↦ B.c_eq_d_iff_beta_const.mp hcd _ (hinv_m hx), ?_⟩
  · rcases B.beta_strictMono_or_strictAnti_or_const with hbm | hba | hc
    · exact hinv_ma.imp (fun him _ h₁ _ h₂ l ↦ hbm (hinv_m h₁) (hinv_m h₂) (him h₁ h₂ l))
        (fun hia _ h₁ _ h₂ l ↦ hbm (hinv_m h₂) (hinv_m h₁) (hia h₁ h₂ l))
    · exact hinv_ma.symm.imp (fun hia _ h₁ _ h₂ l ↦ hba (hinv_m h₂) (hinv_m h₁) (hia h₁ h₂ l))
        (fun him _ h₁ _ h₂ l ↦ hba (hinv_m h₁) (hinv_m h₂) (him h₁ h₂ l))
    · rw [c_def, d_def, hc B.t1 ⟨B.ht.le, le_rfl⟩, min_self, max_self] at hcd; exact hcd.false.elim
  · ext z; simp only [trace_def, Set.mem_image]; refine ⟨fun ⟨t, ht, hz⟩ ↦
      ⟨B.span.alpha t, B.alpha_mem_Icc ht, hz ▸ by rw [hinv_l ht, ← B.span.eval_def]⟩,
      fun ⟨x, hx, hz⟩ ↦ ⟨inv x, hinv_m hx, hz ▸ by rw [B.span.eval_def, hinv_r hx]⟩⟩
end
end MonotoneBox

/-! ### 3. Canonical Wronskian Partition and Global Bounding Box -/

namespace RationalSplineSpan
section
variable (s : RationalSplineSpan)
/-- Interior critical parameters in `(s.t0, s.t1)`. -/ def interiorCritFinset : Finset ℝ :=
  (if s.wronskianX = 0 then ∅
    else s.wronskianX.roots.toFinset.filter (fun t ↦ s.t0 < t ∧ t < s.t1)) ∪
  (if s.wronskianY = 0 then ∅
    else s.wronskianY.roots.toFinset.filter (fun t ↦ s.t0 < t ∧ t < s.t1))
@[simp, grind =] theorem mem_interiorCritFinset_iff (t : ℝ) :
    t ∈ s.interiorCritFinset ↔ (s.t0 < t ∧ t < s.t1) ∧
      ((s.wronskianX ≠ 0 ∧ s.wronskianX.eval t = 0) ∨
        (s.wronskianY ≠ 0 ∧ s.wronskianY.eval t = 0)) := by
  have hp (p : Polynomial ℝ) :
      (t ∈ if p = 0 then ∅ else p.roots.toFinset.filter (fun x ↦ s.t0 < x ∧ x < s.t1)) ↔
        (s.t0 < t ∧ t < s.t1) ∧ (p ≠ 0 ∧ p.eval t = 0) := by
    split_ifs with h0
    exacts [by simp [h0], by simp [h0, Polynomial.mem_roots h0, Polynomial.IsRoot, and_comm]]
  rw [interiorCritFinset, Finset.mem_union, hp, hp, ← and_or_left]
/-- Sorted breakpoints `{s.t0, s.t1} ∪ s.interiorCritFinset`. -/ def critBreakpoints : List ℝ :=
  (({s.t0, s.t1} : Finset ℝ) ∪ s.interiorCritFinset).sort (· ≤ ·)
private lemma mem_critFinset_Icc {t : ℝ}
    (ht : t ∈ ({s.t0, s.t1} : Finset ℝ) ∪ s.interiorCritFinset) : t ∈ Set.Icc s.t0 s.t1 := by
  rcases Finset.mem_union.mp ht with hpair | hcrit
  · rcases Finset.mem_insert.mp hpair with rfl | h1
    exacts [⟨le_rfl, s.ht.le⟩, by rw [Finset.mem_singleton.mp h1]; exact ⟨s.ht.le, le_rfl⟩]
  · exact ⟨((s.mem_interiorCritFinset_iff t).mp hcrit).1.1.le,
      ((s.mem_interiorCritFinset_iff t).mp hcrit).1.2.le⟩
/-- Strict monotonicity of `s.critBreakpoints`. -/ theorem pairwise_lt_critBreakpoints :
    s.critBreakpoints.Pairwise (· < ·) :=
  ((({s.t0, s.t1} : Finset ℝ) ∪ s.interiorCritFinset).sortedLT_sort).pairwise
/-- Length bound `2 ≤ s.critBreakpoints.length`. -/ theorem two_le_length_critBreakpoints :
    2 ≤ s.critBreakpoints.length := by
  rw [critBreakpoints, Finset.length_sort, ← Finset.card_pair s.ht.ne]
  exact Finset.card_le_card Finset.subset_union_left
/-- Nonemptiness of `s.critBreakpoints`. -/ theorem critBreakpoints_nonempty :
    s.critBreakpoints ≠ [] :=
  List.ne_nil_of_length_pos (Nat.lt_of_lt_of_le Nat.zero_lt_two s.two_le_length_critBreakpoints)
/-- Head identity `head = s.t0`. -/ theorem critBreakpoints_head :
    s.critBreakpoints.head s.critBreakpoints_nonempty = s.t0 := by
  rw [List.head_eq_getElem]; let F := ({s.t0, s.t1} : Finset ℝ) ∪ s.interiorCritFinset
  exact Finset.sorted_zero_eq_min'.trans (le_antisymm
    (Finset.min'_le F s.t0 (Finset.mem_union_left _ (Finset.mem_insert_self _ _)))
    (s.mem_critFinset_Icc (Finset.min'_mem F _)).1)
/-- Last-element identity `getLast = s.t1`. -/ theorem critBreakpoints_getLast :
    s.critBreakpoints.getLast s.critBreakpoints_nonempty = s.t1 := by
  rw [List.getLast_eq_getElem]; let F := ({s.t0, s.t1} : Finset ℝ) ∪ s.interiorCritFinset
  exact Finset.sorted_last_eq_max'.trans (le_antisymm
    (s.mem_critFinset_Icc (Finset.max'_mem F _)).2 (Finset.le_max' F s.t1
      (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))))
private lemma critBreakpoints_le_of_le {i j : ℕ} (hij : i ≤ j) (hj : j < s.critBreakpoints.length) :
    s.critBreakpoints[i] ≤ s.critBreakpoints[j] :=
  (eq_or_lt_of_le hij).elim (fun e ↦ by simp [e]) fun hlt ↦
    (List.pairwise_iff_getElem.mp s.pairwise_lt_critBreakpoints i j (hlt.trans hj) hj hlt).le
private lemma critBreakpoints_Icc_subset {i : ℕ} (hi : i + 1 < s.critBreakpoints.length) :
    Set.Icc s.critBreakpoints[i] s.critBreakpoints[i + 1] ⊆ Set.Icc s.t0 s.t1 := fun _ ht ↦ by
  have h0 := (List.head_eq_getElem s.critBreakpoints_nonempty).symm.trans s.critBreakpoints_head
  have hl :=
    (List.getLast_eq_getElem s.critBreakpoints_nonempty).symm.trans s.critBreakpoints_getLast
  exact ⟨(h0.symm.trans_le (s.critBreakpoints_le_of_le (Nat.zero_le _)
      (Nat.lt_of_succ_lt hi))).trans ht.1,
    ht.2.trans ((s.critBreakpoints_le_of_le (by omega) (by omega)).trans_eq hl)⟩
/-- Root-freeness between consecutive breakpoints. -/ theorem no_roots_between_critBreakpoints
    {i : ℕ} (hi : i + 1 < s.critBreakpoints.length) :
    ((∀ t ∈ Set.Ioo s.critBreakpoints[i] s.critBreakpoints[i + 1], s.wronskianX.eval t ≠ 0) ∨
      s.wronskianX = 0) ∧
    ((∀ t ∈ Set.Ioo s.critBreakpoints[i] s.critBreakpoints[i + 1], s.wronskianY.eval t ≠ 0) ∨
      s.wronskianY = 0) := by
  have hnot_mem : ∀ t ∈ Set.Ioo s.critBreakpoints[i] s.critBreakpoints[i + 1],
      t ∉ s.interiorCritFinset := fun t ht hmem ↦ by
    have hs : t ∈ s.critBreakpoints :=
      (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_union_right _ hmem)
    obtain ⟨k, hk, hkt⟩ := List.mem_iff_getElem.mp hs; rw [← hkt] at ht
    exact (le_or_gt k i).elim
      (fun hki ↦ not_le_of_gt ht.1 (s.critBreakpoints_le_of_le hki (Nat.lt_of_succ_lt hi)))
      (fun hik ↦ not_le_of_gt ht.2 (s.critBreakpoints_le_of_le (Nat.succ_le_of_lt hik) hk))
  have hsub := s.critBreakpoints_Icc_subset hi
  have hlt := s.critBreakpoints_le_of_le (Nat.le_succ i) hi
  have hIoo {t} (ht : t ∈ Set.Ioo s.critBreakpoints[i] s.critBreakpoints[i + 1]) :=
    And.intro ((hsub ⟨le_rfl, hlt⟩).1.trans_lt ht.1) (ht.2.trans_le (hsub ⟨hlt, le_rfl⟩).2)
  refine ⟨?_, ?_⟩ <;> [by_cases h0 : s.wronskianX = 0; by_cases h0 : s.wronskianY = 0]
  exacts [Or.inr h0, Or.inl fun t ht hev ↦ hnot_mem t ht
      ((s.mem_interiorCritFinset_iff t).mpr ⟨hIoo ht, Or.inl ⟨h0, hev⟩⟩),
    Or.inr h0, Or.inl fun t ht hev ↦ hnot_mem t ht
      ((s.mem_interiorCritFinset_iff t).mpr ⟨hIoo ht, Or.inr ⟨h0, hev⟩⟩)]
/-- Canonical monotone boxes of `s`. -/ def monotoneBoxes : List MonotoneBox :=
  List.ofFn fun i : Fin (s.critBreakpoints.length - 1) ↦
    have hi : i.val + 1 < s.critBreakpoints.length := by omega
    { span := s, t0 := s.critBreakpoints[i.val], t1 := s.critBreakpoints[i.val + 1],
      ht := List.pairwise_iff_getElem.mp s.pairwise_lt_critBreakpoints i.val (i.val + 1)
        (Nat.lt_of_succ_lt hi) hi (Nat.lt_succ_self _),
      hsub := s.critBreakpoints_Icc_subset hi,
      hx_mono := (s.no_roots_between_critBreakpoints hi).1,
      hy_mono := (s.no_roots_between_critBreakpoints hi).2 }
/-- Nonemptiness of `s.monotoneBoxes`. -/ theorem monotoneBoxes_nonempty : s.monotoneBoxes ≠ [] :=
  List.ne_nil_of_length_pos (by
    have := s.two_le_length_critBreakpoints; simp [monotoneBoxes]; omega)
/-- Contiguity of `s.monotoneBoxes`. -/ theorem monotoneBoxes_contiguous (m : ℕ)
    (hm : m + 1 < s.monotoneBoxes.length) : s.monotoneBoxes[m].t1 = s.monotoneBoxes[m + 1].t0 := by
  simp [monotoneBoxes]
/-- Head left endpoint of `s.monotoneBoxes`. -/ theorem monotoneBoxes_head_t0 :
    (s.monotoneBoxes.head s.monotoneBoxes_nonempty).t0 = s.t0 := by
  rw [List.head_eq_getElem]; simp only [monotoneBoxes, List.getElem_ofFn]
  exact (List.head_eq_getElem s.critBreakpoints_nonempty).symm.trans s.critBreakpoints_head
/-- Last right endpoint of `s.monotoneBoxes`. -/ theorem monotoneBoxes_getLast_t1 :
    (s.monotoneBoxes.getLast s.monotoneBoxes_nonempty).t1 = s.t1 := by
  rw [List.getLast_eq_getElem]; have h2 := s.two_le_length_critBreakpoints
  simp only [monotoneBoxes, List.length_ofFn, List.getElem_ofFn]
  rw [show s.critBreakpoints[s.critBreakpoints.length - 1 - 1 + 1] =
      s.critBreakpoints[s.critBreakpoints.length - 1] by congr 1; omega]
  exact (List.getLast_eq_getElem s.critBreakpoints_nonempty).symm.trans s.critBreakpoints_getLast
/-- Closed-interval partition of `[s.t0, s.t1]`. -/ theorem iUnion_monotoneBoxes_Icc :
    (⋃ m : Fin s.monotoneBoxes.length, Set.Icc s.monotoneBoxes[m].t0 s.monotoneBoxes[m].t1) =
      Set.Icc s.t0 s.t1 := by
  rw [chain_mem_iUnion_Icc s.monotoneBoxes_nonempty (fun B _ ↦ B.ht) s.monotoneBoxes_contiguous,
    s.monotoneBoxes_head_t0, s.monotoneBoxes_getLast_t1]
/-- Half-open partition of `[s.t0, s.t1)`. -/ theorem iUnion_monotoneBoxes_Ico :
    (⋃ m : Fin s.monotoneBoxes.length, Set.Ico s.monotoneBoxes[m].t0 s.monotoneBoxes[m].t1) =
      Set.Ico s.t0 s.t1 := by
  rw [chain_mem_iUnion_Ico s.monotoneBoxes_nonempty (fun B _ ↦ B.ht) s.monotoneBoxes_contiguous,
    s.monotoneBoxes_head_t0, s.monotoneBoxes_getLast_t1]
end
/-- Underlying span identity for `B ∈ s.monotoneBoxes`. -/ theorem span_eq_of_mem_monotoneBoxes
    {s : RationalSplineSpan} {B : MonotoneBox} (hB : B ∈ s.monotoneBoxes) : B.span = s := by
  obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hB; simp [monotoneBoxes]
end RationalSplineSpan

namespace RationalSplineCurve
private lemma flatMap_monotoneBoxes_props :
    ∀ (ss : List RationalSplineSpan) (hss : ss ≠ []),
      (∀ j (hj : j + 1 < ss.length), ss[j].t1 = ss[j + 1].t0) →
      let boxes := ss.flatMap RationalSplineSpan.monotoneBoxes
      ∃ hne : boxes ≠ [], (∀ m (hm : m + 1 < boxes.length), boxes[m].t1 = boxes[m + 1].t0) ∧
        (boxes.head hne).t0 = (ss.head hss).t0 ∧ (boxes.getLast hne).t1 = (ss.getLast hss).t1
  | [], h, _ => absurd rfl h
  | [s], _, _ => by
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.head_cons,
      List.getLast_singleton]
    exact ⟨s.monotoneBoxes_nonempty, s.monotoneBoxes_contiguous, s.monotoneBoxes_head_t0,
      s.monotoneBoxes_getLast_t1⟩
  | s :: r :: rest, _, hc => by
    obtain ⟨hne2, hcon2, hhead2, hlast2⟩ := flatMap_monotoneBoxes_props (r :: rest)
      (List.cons_ne_nil r rest) (fun j hj ↦ hc (j + 1) (Nat.succ_lt_succ hj))
    let L1 := s.monotoneBoxes; let L2 := (r :: rest).flatMap RationalSplineSpan.monotoneBoxes
    have h_eq : (s :: r :: rest).flatMap RationalSplineSpan.monotoneBoxes = L1 ++ L2 := rfl
    have hne : L1 ++ L2 ≠ [] := List.append_ne_nil_of_left_ne_nil s.monotoneBoxes_nonempty L2
    have hlink : (L1.getLast s.monotoneBoxes_nonempty).t1 = (L2.head hne2).t0 := by
      rw [s.monotoneBoxes_getLast_t1, hhead2]; exact hc 0 (by simp)
    refine ⟨h_eq ▸ hne, ?_, ?_, ?_⟩
    · intro m hm; change m + 1 < (L1 ++ L2).length at hm; rw [List.length_append] at hm
      change (L1 ++ L2)[m].t1 = (L1 ++ L2)[m + 1].t0
      by_cases hm1 : m + 1 < L1.length
      · rw [List.getElem_append_left (Nat.lt_of_succ_lt hm1), List.getElem_append_left hm1]
        exact s.monotoneBoxes_contiguous m hm1
      · by_cases hmeq : m + 1 = L1.length
        · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega),
            show L1[m] = L1.getLast s.monotoneBoxes_nonempty by
              rw [List.getLast_eq_getElem]; congr 1; omega,
            show L2[m + 1 - L1.length] = L2.head hne2 by rw [List.head_eq_getElem]; congr 1; omega]
          exact hlink
        · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
          have h2 := hcon2 (m - L1.length) (by change m - L1.length + 1 < L2.length; omega)
          rwa [show L2[m - L1.length + 1] = L2[m + 1 - L1.length] by congr 1; omega] at h2
    · simp only [h_eq]; rw [List.head_append_of_ne_nil s.monotoneBoxes_nonempty]
      exact s.monotoneBoxes_head_t0
    · simp only [h_eq]; rw [List.getLast_append_of_ne_nil hne (h₂ := hne2), hlast2]
      simp [List.getLast_cons]
section
variable (c : RationalSplineCurve)
/-- Flattened monotone boxes. -/ def monotoneBoxes :=
  c.allSpans.flatMap RationalSplineSpan.monotoneBoxes
theorem monotoneBoxes_def :
    c.monotoneBoxes = c.allSpans.flatMap RationalSplineSpan.monotoneBoxes := by rfl
private theorem cBoxProps : ∃ hne : c.monotoneBoxes ≠ [],
    (∀ m (hm : m + 1 < c.monotoneBoxes.length), c.monotoneBoxes[m].t1 = c.monotoneBoxes[m + 1].t0) ∧
    (c.monotoneBoxes.head hne).t0 = (c.allSpans.head c.allSpans_nonempty).t0 ∧
    (c.monotoneBoxes.getLast hne).t1 = (c.allSpans.getLast c.allSpans_nonempty).t1 :=
  flatMap_monotoneBoxes_props c.allSpans c.allSpans_nonempty c.allSpans_contiguous
/-- Nonemptiness of `c.monotoneBoxes`. -/ theorem monotoneBoxes_nonempty : c.monotoneBoxes ≠ [] :=
  c.cBoxProps.1
/-- Contiguity of `c.monotoneBoxes`. -/ theorem monotoneBoxes_contiguous :
    ∀ m (hm : m + 1 < c.monotoneBoxes.length), c.monotoneBoxes[m].t1 = c.monotoneBoxes[m + 1].t0 :=
  c.cBoxProps.2.1
/-- Head left endpoint `= c.tMin`. -/ theorem monotoneBoxes_head_t0 :
    (c.monotoneBoxes.head c.monotoneBoxes_nonempty).t0 = c.tMin :=
  c.cBoxProps.2.2.1.trans c.allSpans_head_t0
/-- Last right endpoint `= c.tMax`. -/ theorem monotoneBoxes_getLast_t1 :
    (c.monotoneBoxes.getLast c.monotoneBoxes_nonempty).t1 = c.tMax :=
  c.cBoxProps.2.2.2.trans c.allSpans_getLast_t1
/-- Endpoint ordering `B_i.t1 ≤ B_j.t0` for `i < j`. -/ theorem monotoneBoxes_t1_le_t0_of_lt
    {i j : ℕ} (hij : i < j) (hj : j < c.monotoneBoxes.length) :
    c.monotoneBoxes[i].t1 ≤ c.monotoneBoxes[j].t0 :=
  c.monotoneBoxes_contiguous i (by omega) ▸
    chain_mem_t0_le (fun B _ ↦ B.ht) c.monotoneBoxes_contiguous (by omega) hj
/-- Evaluation agreement on `[t0, t1]`. -/ theorem eval_eq_monotoneBox_eval {m : ℕ}
    (hm : m < c.monotoneBoxes.length) {t : ℝ}
    (ht : t ∈ Set.Icc c.monotoneBoxes[m].t0 c.monotoneBoxes[m].t1) :
    c.eval t = c.monotoneBoxes[m].span.eval t := by
  have hmem : c.monotoneBoxes[m] ∈ c.allSpans.flatMap RationalSplineSpan.monotoneBoxes :=
    List.getElem_mem hm
  obtain ⟨s, hs_mem, hB_mem⟩ := List.mem_flatMap.mp hmem
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hs_mem
  have hspan := RationalSplineSpan.span_eq_of_mem_monotoneBoxes hB_mem
  rw [c.eval_eq_span_eval hj (hspan ▸ c.monotoneBoxes[m].hsub ht), hspan]
/-- Closed-interval partition of `[c.tMin, c.tMax]`. -/ theorem iUnion_monotoneBoxes_Icc :
    (⋃ m : Fin c.monotoneBoxes.length, Set.Icc c.monotoneBoxes[m].t0 c.monotoneBoxes[m].t1) =
      Set.Icc c.tMin c.tMax := by
  rw [chain_mem_iUnion_Icc c.monotoneBoxes_nonempty (fun B _ ↦ B.ht) c.monotoneBoxes_contiguous,
    c.monotoneBoxes_head_t0, c.monotoneBoxes_getLast_t1]
/-- Disjoint half-open partition of `[c.tMin, c.tMax)`. -/ theorem iUnion_monotoneBoxes_Ico :
    (⋃ m : Fin c.monotoneBoxes.length, Set.Ico c.monotoneBoxes[m].t0 c.monotoneBoxes[m].t1) =
      Set.Ico c.tMin c.tMax := by
  rw [chain_mem_iUnion_Ico c.monotoneBoxes_nonempty (fun B _ ↦ B.ht) c.monotoneBoxes_contiguous,
    c.monotoneBoxes_head_t0, c.monotoneBoxes_getLast_t1]
/-- Boundary trace union across `c.monotoneBoxes`. -/ theorem iUnion_monotoneBoxes_trace :
    (⋃ m : Fin c.monotoneBoxes.length, c.monotoneBoxes[m].trace) = c.trace := by
  rw [c.trace_def, ← c.iUnion_monotoneBoxes_Icc, Set.image_iUnion]
  exact Set.iUnion_congr fun m ↦ MonotoneBox.trace_def _ ▸
    Set.image_congr fun _ ht ↦ (c.eval_eq_monotoneBox_eval m.isLt ht).symm
/-- Box cover of `c.trace`. -/ theorem trace_subset_iUnion_monotoneBoxes_rect :
    c.trace ⊆ ⋃ m : Fin c.monotoneBoxes.length, c.monotoneBoxes[m].rect :=
  c.iUnion_monotoneBoxes_trace ▸ Set.iUnion_mono fun m ↦ c.monotoneBoxes[m].trace_subset_rect
private lemma boxCoords_nonempty (f : MonotoneBox → ℝ) :
    (c.monotoneBoxes.map f).toFinset.Nonempty :=
  ⟨f (c.monotoneBoxes.head c.monotoneBoxes_nonempty),
    List.mem_toFinset.mpr (List.mem_map_of_mem (List.head_mem c.monotoneBoxes_nonempty))⟩
/-- Global minimum abscissa of `c`. -/ def xMin : ℝ :=
  (c.monotoneBoxes.map MonotoneBox.a).toFinset.min' (c.boxCoords_nonempty MonotoneBox.a)
/-- Global maximum abscissa of `c`. -/ def xMax : ℝ :=
  (c.monotoneBoxes.map MonotoneBox.b).toFinset.max' (c.boxCoords_nonempty MonotoneBox.b)
/-- Global minimum ordinate of `c`. -/ def yMin : ℝ :=
  (c.monotoneBoxes.map MonotoneBox.c).toFinset.min' (c.boxCoords_nonempty MonotoneBox.c)
/-- Global maximum ordinate of `c`. -/ def yMax : ℝ :=
  (c.monotoneBoxes.map MonotoneBox.d).toFinset.max' (c.boxCoords_nonempty MonotoneBox.d)
/-- Global box `[c.xMin, c.xMax] ×ℂ [c.yMin, c.yMax]`. -/ def globalBoxRect : Set ℂ :=
  Set.Icc c.xMin c.xMax ×ℂ Set.Icc c.yMin c.yMax
theorem globalBoxRect_def : c.globalBoxRect = Set.Icc c.xMin c.xMax ×ℂ Set.Icc c.yMin c.yMax := by
  rfl
/-- Global box coordinate bounds for every `B ∈ c.monotoneBoxes`. -/
theorem monotoneBox_bounds_global {B : MonotoneBox} (hB : B ∈ c.monotoneBoxes) :
    c.xMin ≤ B.a ∧ B.b ≤ c.xMax ∧ c.yMin ≤ B.c ∧ B.d ≤ c.yMax := by
  have memf (f : MonotoneBox → ℝ) := List.mem_toFinset.mpr (List.mem_map_of_mem (f := f) hB)
  exact ⟨Finset.min'_le _ _ (memf _), Finset.le_max' _ _ (memf _),
    Finset.min'_le _ _ (memf _), Finset.le_max' _ _ (memf _)⟩
/-- Enclosure `c.trace ⊆ c.globalBoxRect`. -/ theorem trace_subset_globalBoxRect :
    c.trace ⊆ c.globalBoxRect :=
  c.trace_subset_iUnion_monotoneBoxes_rect.trans <| Set.iUnion_subset fun m _ hz ↦ by
    have hB := List.getElem_mem m.isLt
    have memf (f : MonotoneBox → ℝ) := List.mem_toFinset.mpr (List.mem_map_of_mem (f := f) hB)
    rw [MonotoneBox.mem_rect_iff] at hz; rw [globalBoxRect_def, Complex.mem_reProdIm]
    exact ⟨⟨(Finset.min'_le _ _ (memf _)).trans hz.1.1, hz.1.2.trans (Finset.le_max' _ _ (memf _))⟩,
      ⟨(Finset.min'_le _ _ (memf _)).trans hz.2.1, hz.2.2.trans (Finset.le_max' _ _ (memf _))⟩⟩
/-- Rectangle upper/lower enclosure for `c.globalBoxRect` from bounds on `c.trace`. -/
theorem globalBoxRect_subset_reProdIm {x₀ x₁ y₀ y₁ : ℝ}
    (hsub : c.trace ⊆ Set.Icc x₀ x₁ ×ℂ Set.Icc y₀ y₁) :
    c.globalBoxRect ⊆ Set.Icc x₀ x₁ ×ℂ Set.Icc y₀ y₁ := by
  have hbox : ∀ B ∈ c.monotoneBoxes, x₀ ≤ B.a ∧ B.b ≤ x₁ ∧ y₀ ≤ B.c ∧ B.d ≤ y₁ := by
    intro B hB; obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hB
    have htr : c.monotoneBoxes[m].trace ⊆ c.trace :=
      c.iUnion_monotoneBoxes_trace ▸ Set.subset_iUnion (fun k : Fin c.monotoneBoxes.length ↦
        c.monotoneBoxes[k].trace) ⟨m, hm⟩
    have h0 := Complex.mem_reProdIm.mp (hsub (htr ⟨c.monotoneBoxes[m].t0,
      ⟨le_rfl, c.monotoneBoxes[m].ht.le⟩, rfl⟩))
    have h1 := Complex.mem_reProdIm.mp (hsub (htr ⟨c.monotoneBoxes[m].t1,
      ⟨c.monotoneBoxes[m].ht.le, le_rfl⟩, rfl⟩))
    rw [c.monotoneBoxes[m].span.eval_re] at h0 h1; rw [c.monotoneBoxes[m].span.eval_im] at h0 h1
    rw [c.monotoneBoxes[m].a_def, c.monotoneBoxes[m].b_def,
      c.monotoneBoxes[m].c_def, c.monotoneBoxes[m].d_def]
    exact ⟨le_min h0.1.1 h1.1.1, max_le h0.1.2 h1.1.2, le_min h0.2.1 h1.2.1, max_le h0.2.2 h1.2.2⟩
  have hmin_a : x₀ ≤ c.xMin := Finset.le_min' _ _ _ fun x hx ↦ by
    obtain ⟨B, hB, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx); exact (hbox B hB).1
  have hmax_b : c.xMax ≤ x₁ := Finset.max'_le _ _ _ fun x hx ↦ by
    obtain ⟨B, hB, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx); exact (hbox B hB).2.1
  have hmin_c : y₀ ≤ c.yMin := Finset.le_min' _ _ _ fun y hy ↦ by
    obtain ⟨B, hB, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hy); exact (hbox B hB).2.2.1
  have hmax_d : c.yMax ≤ y₁ := Finset.max'_le _ _ _ fun y hy ↦ by
    obtain ⟨B, hB, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hy); exact (hbox B hB).2.2.2
  intro z hz; rw [globalBoxRect_def] at hz; rw [Complex.mem_reProdIm] at hz ⊢
  exact ⟨⟨hmin_a.trans hz.1.1, hz.1.2.trans hmax_b⟩, ⟨hmin_c.trans hz.2.1, hz.2.2.trans hmax_d⟩⟩
/-- Filled-hull enclosure in `c.globalBoxRect`. -/ theorem filledHull_subset_globalBoxRect :
    TauCeti.filledHull c.trace ⊆ c.globalBoxRect :=
  Geometry.filledHull_subset_reProdIm
    ⟨c.eval c.tMin, c.trace_def ▸ ⟨c.tMin, ⟨le_rfl, c.tMin_le_tMax⟩, rfl⟩⟩
    c.trace_subset_globalBoxRect
/-- Exterior exclusion outside `c.globalBoxRect`. -/ theorem notMem_domain_of_notMem_globalBoxRect
    {P : ℂ} (hP : P ∉ c.globalBoxRect) : P ∉ c.domain ∧ P ∉ c.trace :=
  ⟨fun hd ↦ hP (c.filledHull_subset_globalBoxRect ((c.domain_def ▸ hd).1)),
    fun ht ↦ hP (c.trace_subset_globalBoxRect ht)⟩
end
end RationalSplineCurve
/-! ### 4. Monotone Box Refinement -/
namespace MonotoneBox
/-- Restriction of `B` to `[τ0, τ1] ⊆ [B.t0, B.t1]`. -/ def subBox (B : MonotoneBox) (τ0 τ1 : ℝ)
    (hτ : τ0 < τ1) (hsub : Set.Icc τ0 τ1 ⊆ Set.Icc B.t0 B.t1) : MonotoneBox where
  span := B.span; t0 := τ0; t1 := τ1; ht := hτ; hsub := hsub.trans B.hsub
  hx_mono := B.hx_mono.imp (fun hno t ht ↦ hno t ⟨(hsub ⟨le_rfl, hτ.le⟩).1.trans_lt ht.1,
    ht.2.trans_le (hsub ⟨hτ.le, le_rfl⟩).2⟩) id
  hy_mono := B.hy_mono.imp (fun hno t ht ↦ hno t ⟨(hsub ⟨le_rfl, hτ.le⟩).1.trans_lt ht.1,
    ht.2.trans_le (hsub ⟨hτ.le, le_rfl⟩).2⟩) id
private lemma rect_subset_of_span_eq_of_Icc_subset {S B : MonotoneBox} (hsp : S.span = B.span)
    (hsub : Set.Icc S.t0 S.t1 ⊆ Set.Icc B.t0 B.t1) : S.rect ⊆ B.rect := fun z hz ↦ by
  have ha0 := B.alpha_mem_Icc (hsub ⟨le_rfl, S.ht.le⟩)
  have ha1 := B.alpha_mem_Icc (hsub ⟨S.ht.le, le_rfl⟩)
  have hb0 := B.beta_mem_Icc (hsub ⟨le_rfl, S.ht.le⟩)
  have hb1 := B.beta_mem_Icc (hsub ⟨S.ht.le, le_rfl⟩)
  rw [mem_rect_iff] at hz ⊢
  exact ⟨⟨(S.a_def ▸ hsp ▸ le_min ha0.1 ha1.1).trans hz.1.1,
      hz.1.2.trans (S.b_def ▸ hsp ▸ max_le ha0.2 ha1.2)⟩,
    ⟨(S.c_def ▸ hsp ▸ le_min hb0.1 hb1.1).trans hz.2.1,
      hz.2.2.trans (S.d_def ▸ hsp ▸ max_le hb0.2 hb1.2)⟩⟩
/-- Contiguous refinement of `B`. -/ def IsRefinement (B : MonotoneBox) (subs : List MonotoneBox) :=
  ∃ hne : subs ≠ [],
    (∀ S ∈ subs, S.span = B.span ∧ Set.Icc S.t0 S.t1 ⊆ Set.Icc B.t0 B.t1) ∧
    (∀ i (hi : i + 1 < subs.length), subs[i].t1 = subs[i + 1].t0) ∧
    (subs.head hne).t0 = B.t0 ∧ (subs.getLast hne).t1 = B.t1
@[simp, grind =] theorem isRefinement_iff (B : MonotoneBox) (subs : List MonotoneBox) :
    B.IsRefinement subs ↔ ∃ hne : subs ≠ [],
      (∀ S ∈ subs, S.span = B.span ∧ Set.Icc S.t0 S.t1 ⊆ Set.Icc B.t0 B.t1) ∧
      (∀ i (hi : i + 1 < subs.length), subs[i].t1 = subs[i + 1].t0) ∧
      (subs.head hne).t0 = B.t0 ∧ (subs.getLast hne).t1 = B.t1 := by rfl
private def uniformNode (B : MonotoneBox) (k i : ℕ) : ℝ :=
  B.t0 + (i : ℝ) * ((B.t1 - B.t0) / (k : ℝ))
private lemma uniformNode_lt_succ (B : MonotoneBox) {k : ℕ} (hk : 0 < k) (i : ℕ) :
    uniformNode B k i < uniformNode B k (i + 1) := by
  have hstep : 0 < (B.t1 - B.t0) / (k : ℝ) := div_pos (sub_pos.mpr B.ht) (Nat.cast_pos.mpr hk)
  simp only [uniformNode]; push_cast; linarith
private lemma uniformNode_Icc_subset (B : MonotoneBox) {k i : ℕ} (hk : 0 < k) (hi : i < k) :
    Set.Icc (uniformNode B k i) (uniformNode B k (i + 1)) ⊆ Set.Icc B.t0 B.t1 := fun _ ht ↦ by
  have hstep : 0 ≤ (B.t1 - B.t0) / (k : ℝ) :=
    div_nonneg (sub_nonneg.mpr B.ht.le) (Nat.cast_nonneg k)
  have hmul : ((i + 1 : ℕ) : ℝ) * ((B.t1 - B.t0) / (k : ℝ)) ≤ B.t1 - B.t0 :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hstep).trans_eq
      (mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hk.ne'))
  exact ⟨(le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hstep)).trans ht.1,
    ht.2.trans (by simp only [uniformNode]; linarith)⟩
/-- Uniform `k`-part subdivision of `B`. -/ def uniformRefine (B : MonotoneBox) (k : ℕ)
    (hk : 0 < k) : List MonotoneBox :=
  List.ofFn fun i : Fin k ↦ B.subBox (uniformNode B k i.val) (uniformNode B k (i.val + 1))
    (uniformNode_lt_succ B hk i.val) (uniformNode_Icc_subset B hk i.isLt)
/-- Validity of `B.uniformRefine k hk`. -/ theorem isRefinement_uniformRefine (B : MonotoneBox)
    (k : ℕ) (hk : 0 < k) : B.IsRefinement (B.uniformRefine k hk) := by
  have hne : B.uniformRefine k hk ≠ [] := by simp [uniformRefine, hk.ne']
  refine ⟨hne, fun S hS ↦ ?_, fun i _ ↦ by simp [uniformRefine, subBox], ?_, ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hS
    simp only [uniformRefine, List.length_ofFn] at hi
    simpa [uniformRefine, subBox] using uniformNode_Icc_subset B hk hi
  · rw [List.head_eq_getElem]; simp [uniformRefine, subBox, uniformNode]
  · rw [List.getLast_eq_getElem]
    simp only [uniformRefine, List.length_ofFn, List.getElem_ofFn, subBox]
    rw [show k - 1 + 1 = k by omega, uniformNode,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hk.ne'), add_sub_cancel]
/-- Endpoint formula for `S.c`. -/ theorem IsRefinement.c_eq_min_beta_and_isLeast
    {B : MonotoneBox} {subs : List MonotoneBox} (h : B.IsRefinement subs) {S : MonotoneBox}
    (hS : S ∈ subs) : S.c = min (B.span.beta S.t0) (B.span.beta S.t1) ∧
      IsLeast (B.span.beta '' Set.Icc S.t0 S.t1) S.c := by
  obtain ⟨_, hmem, _, _, _⟩ := h; have hsp := (hmem S hS).1
  exact ⟨by rw [S.c_def, hsp], hsp ▸ S.isLeast_beta⟩
/-- Union enclosure `(⋃ S ∈ subs, S.rect) ⊆ B.rect`. -/ theorem IsRefinement.biUnion_rect_subset
    {B : MonotoneBox} {subs : List MonotoneBox} (h : B.IsRefinement subs) :
    (⋃ S ∈ subs, S.rect) ⊆ B.rect :=
  let ⟨_, hmem, _, _, _⟩ := h
  Set.iUnion₂_subset fun S hS ↦ rect_subset_of_span_eq_of_Icc_subset (hmem S hS).1 (hmem S hS).2
/-- Lebesgue volume monotonicity under refinement. -/ theorem IsRefinement.volume_biUnion_rect_le
    {B : MonotoneBox} {subs : List MonotoneBox} (h : B.IsRefinement subs) :
    MeasureTheory.volume (⋃ S ∈ subs, S.rect) ≤ MeasureTheory.volume B.rect :=
  MeasureTheory.measure_mono h.biUnion_rect_subset
/-- Boundary arc preservation `(⋃ S ∈ subs, S.trace) = B.trace`. -/
theorem IsRefinement.biUnion_trace_eq {B : MonotoneBox} {subs : List MonotoneBox}
    (h : B.IsRefinement subs) : (⋃ S ∈ subs, S.trace) = B.trace := by
  obtain ⟨hne, hmem, hcon, hhead, hlast⟩ := h
  have hiU : (⋃ i : Fin subs.length, Set.Icc subs[i].t0 subs[i].t1) = Set.Icc B.t0 B.t1 := by
    rw [chain_mem_iUnion_Icc hne (fun S _ ↦ S.ht) hcon, hhead, hlast]
  rw [B.trace_def, ← hiU, Set.image_iUnion]
  ext z; simp only [Set.mem_iUnion, MonotoneBox.trace_def]; refine ⟨?_, ?_⟩
  · rintro ⟨S, hS, t, ht, rfl⟩; obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hS
    exact ⟨⟨i, hi⟩, t, ht, by rw [(hmem subs[i] (List.getElem_mem hi)).1]⟩
  · rintro ⟨i, t, ht, rfl⟩
    exact ⟨subs[i], List.getElem_mem i.isLt, t, ht,
      by rw [(hmem subs[i] (List.getElem_mem i.isLt)).1]⟩
/-- Preservation of downward-ray intersections under sub-box filtering. -/
theorem IsRefinement.downwardRay_inter_filter_eq {B : MonotoneBox} {subs : List MonotoneBox}
    (h : B.IsRefinement subs) (P : ℂ) :
    (⋃ S ∈ subs.filter (fun S ↦ decide (S.meetsDownwardRayBox P)),
      {q ∈ S.trace | q.re = P.re ∧ q.im ≤ P.im}) =
      {q ∈ B.trace | q.re = P.re ∧ q.im ≤ P.im} := by
  rw [← h.biUnion_trace_eq]
  ext q; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, List.mem_filter, decide_eq_true_eq]
  refine ⟨fun ⟨S, ⟨hS, _⟩, hqS, hr⟩ ↦ ⟨⟨S, hS, hqS⟩, hr⟩, fun ⟨⟨S, hS, hqS⟩, hr⟩ ↦ ?_⟩
  exact ⟨S, ⟨hS, by_contra fun hnm ↦ S.not_downwardRay_of_not_meetsDownwardRayBox hnm q hqS hr⟩,
    hqS, hr⟩

end MonotoneBox
end Papers.arxiv_2201_02393
end
