module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. F. Du Plessis, Xerxes D. Arsiwalla, "A
   Cosine Rule-Based Discrete Sectional Curvature for Graphs", arXiv:2212.04406,
   https://arxiv.org/abs/2212.04406v1, DOI: https://doi.org/10.1093/comnet/cnad022. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Papers.arxiv_2212_04406.ConstantCurvatureRecovery

/-!
# Continuity, Continuum Convergence, Unit-Leg Sensitivity, and Vertex Curvature Estimator

Formalization of Sections 2.1.2 (Fig. `\ref{fig:curv}`), 3, 4, and 5 (`\label{sec:vertex}`, Fig.
`\ref{fig:vertCurvs}`) of
`main.tex` (J.F. Du Plessis and Xerxes D. Arsiwalla, *A Cosine
Rule-Based Discrete Sectional Curvature for Graphs*):

1. **Continuity and continuum sample convergence** (Sections 3–4,
   Figs. `\ref{fig:sphrErDist}`–`\ref{fig:eucErDist}`):
   - Sign trichotomy of `Papers.arxiv_2212_04406.masterResidual a b c x` relative to `0` and
     `Papers.arxiv_2212_04406.discreteSectionalCurvature a b c`.
   - Openness of strict triangle triples and `ContinuousOn` of `discreteSectionalCurvature` on
     `{t | IsStrictTriangle t.1 t.2.1 t.2.2}`.
   - Convergence of sample mean curvature `Papers.arxiv_2212_04406.sampleMeanCurvature` (and
     its absolute error) and mean absolute error `Papers.arxiv_2212_04406.sampleMeanAbsError`
     to `K` and `0` as discrete triangle side lengths converge to constant-curvature geodesic
     triangles.
2. **Unit-leg sensitivity curve** (Section 2.1.2, Fig. `\ref{fig:curv}`):
   - Strict anti-monotonicity of `c ↦ discreteSectionalCurvature 1 1 c` on `(0, 2)`, boundedness in
     `(0, π²)` for `c ∈ (0, √2)` with finite limit `π²` as `c → 0⁺`, vanishing at `c = √2`, and
     unbounded divergence to `-∞` (`atBot`) as `c → 2⁻`.
3. **Vertex-based sectional curvature estimator** (Section 5,
   Fig. `\ref{fig:vertCurvs}`):
   - `Papers.arxiv_2212_04406.vertexIncidentTriangles`,
     `Papers.arxiv_2212_04406.vertexSectionalCurvature`, and
     `Papers.arxiv_2212_04406.graphIsoscelesTriangleCurvature` with inverse-square scaling.
   - Constant-curvature exactness, `ε`-error stability, `2ε` pairwise vertex variation bound,
     degree-weighted double-counting conservation identity `∑_v deg_S(v) κ(v) = 3 ∑_{t ∈ S} κ(t)`,
     and a concrete graph witness.

## Main declarations

- **Continuity and sample convergence**:
  - `Papers.arxiv_2212_04406.continuousAt_discreteSectionalCurvature`,
    `Papers.arxiv_2212_04406.continuousOn_discreteSectionalCurvature`,
    `Papers.arxiv_2212_04406.tendsto_discreteSectionalCurvature_of_tendsto`,
    `Papers.arxiv_2212_04406.sampleMeanCurvature`,
    `Papers.arxiv_2212_04406.sampleMeanCurvature_def`,
    `Papers.arxiv_2212_04406.sampleMeanAbsError`,
    `Papers.arxiv_2212_04406.sampleMeanAbsError_def`,
    `Papers.arxiv_2212_04406.tendsto_sampleMeanCurvature`,
    `Papers.arxiv_2212_04406.tendsto_sampleMeanAbsError`.
- **Unit-leg sensitivity (`fig:curv`)**:
  - `Papers.arxiv_2212_04406.isStrictTriangle_one_one_iff`,
    `Papers.arxiv_2212_04406.discreteSectionalCurvature_one_one_strictAnti`,
    `Papers.arxiv_2212_04406.discreteSectionalCurvature_one_one_mem_Ioo`,
    `Papers.arxiv_2212_04406.discreteSectionalCurvature_one_one_sqrt_two`,
    `Papers.arxiv_2212_04406.discreteSectionalCurvature_one_one_neg`,
    `Papers.arxiv_2212_04406.tendsto_discreteSectionalCurvature_one_one_zero`,
    `Papers.arxiv_2212_04406.tendsto_discreteSectionalCurvature_one_one_two`.
- **Vertex-based curvature estimator**:
  - `Papers.arxiv_2212_04406.vertexIncidentTriangles`,
    `Papers.arxiv_2212_04406.vertexSectionalCurvature`,
    `Papers.arxiv_2212_04406.graphIsoscelesTriangleCurvature`,
    `Papers.arxiv_2212_04406.graphIsoscelesTriangleCurvature_def`,
    `Papers.arxiv_2212_04406.graphIsoscelesTriangleCurvature_scale`,
    `Papers.arxiv_2212_04406.vertexSectionalCurvature_eq_const`,
    `Papers.arxiv_2212_04406.abs_vertexSectionalCurvature_sub_le`,
    `Papers.arxiv_2212_04406.abs_vertexSectionalCurvature_sub_vertexSectionalCurvature_le`,
    `Papers.arxiv_2212_04406.sum_card_incident_mul_vertexSectionalCurvature`,
    `Papers.arxiv_2212_04406.exists_vertexSectionalCurvature_witness`.

## Source correspondence

Read against `main.tex`:
- Section 2.1.2, Fig. `\ref{fig:curv}` (lines 209–216): unit-leg `(1, 1, c)` boundedness and
  asymptotics.
- Sections `\ref{sec:results}` & `\ref{sec:convergence}` (lines 266–356): sample mean and mean
  absolute error convergence in the continuum limit.
- Section `\ref{sec:vertex}` & Fig. `\ref{fig:vertCurvs}` (lines 359–373): vertex-based
  sectional curvature estimator.

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2212_04406

/-! ### 1. Continuity of Discrete Sectional Curvature and Continuum Sample Convergence -/

section ContinuityAndConvergence

private lemma max_three_comm_left (a b c : ℝ) : max a (max b c) = max b (max a c) := by
  rw [← max_assoc, max_comm a b, max_assoc]

private lemma cos_mul_cos_mem_Icc (x y : ℝ) : Real.cos x * Real.cos y ∈ Icc (-1 : ℝ) 1 := by
  refine abs_le.mp ?_; rw [abs_mul]
  nlinarith [Real.abs_cos_le_one x, Real.abs_cos_le_one y,
    abs_nonneg (Real.cos x), abs_nonneg (Real.cos y)]

private lemma sqrt_le_pi_div {x M : ℝ} (hM : 0 < M) (hx : x ≤ Real.pi ^ 2 / M ^ 2) :
    Real.sqrt x ≤ Real.pi / M := by
  have h1 := Real.sqrt_le_sqrt hx
  rwa [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq Real.pi_pos.le, Real.sqrt_sq hM.le] at h1

private lemma sphHypotenuse_eq_of_pos_root {a b c x : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hx : x ∈ Ioc 0 (Real.pi ^ 2 / (max a (max b c)) ^ 2))
    (hroot : masterResidual a b c x = 0) : sphHypotenuse a b (Real.sqrt x) = c := by
  set M := max a (max b c); have hM : 0 < M := lt_of_lt_of_le ha (le_max_left _ _)
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx.1
  have hcs_le : c * Real.sqrt x ≤ Real.pi :=
    (mul_le_mul ((le_max_right b c).trans (le_max_right a (max b c)))
      (sqrt_le_pi_div hM hx.2) hs.le hM.le).trans_eq (mul_div_cancel₀ _ hM.ne')
  rw [masterResidual_of_nonneg hx.1.le, sub_eq_zero] at hroot
  rw [sphHypotenuse_def, ← hroot, Real.arccos_cos (mul_pos hc hs).le hcs_le,
    mul_div_cancel_right₀ c hs.ne']

private lemma hypHypotenuse_eq_of_neg_root {a b c x : ℝ} (hc : 0 < c) (hx : x < 0)
    (hroot : masterResidual a b c x = 0) : hypHypotenuse a b (Real.sqrt (-x)) = c := by
  have hs : 0 < Real.sqrt (-x) := Real.sqrt_pos.mpr (neg_pos.mpr hx)
  rw [masterResidual_of_neg hx, sub_eq_zero] at hroot
  rw [hypHypotenuse_def, ← hroot, Real.arcosh_cosh (mul_pos hc hs).le,
    mul_div_cancel_right₀ c hs.ne']

private lemma masterResidual_pos_of_pos_lt_root {a b c x : ℝ} (h : IsStrictTriangle a b c)
    (hx_pos : 0 < x) (hx_lt : x < discreteSectionalCurvature a b c) :
    0 < masterResidual a b c x := by
  wlog hba : b ≤ a generalizing a b
  · rw [masterResidual_comm_legs]
    exact this h.comm_legs (by rwa [discreteSectionalCurvature_comm_legs])
      (le_of_not_ge hba)
  rcases isStrictTriangle_iff.mp h with ⟨ha, hb, hc, _, _, _⟩
  set K := discreteSectionalCurvature a b c
  have hK_pos : 0 < K := hx_pos.trans hx_lt
  have hK_le : K ≤ Real.pi ^ 2 / (max a (max b c)) ^ 2 := discreteSectionalCurvature_le_bound h
  have hM_pos : 0 < max a (max b c) := lt_of_lt_of_le ha (le_max_left _ _)
  have hpiM_le : Real.pi / max a (max b c) ≤ Real.pi / a :=
    div_le_div_of_nonneg_left Real.pi_pos.le ha (le_max_left _ _)
  have hK_sph := sphHypotenuse_eq_of_pos_root ha hc ⟨hK_pos, hK_le⟩
    (masterResidual_discreteSectionalCurvature h)
  have hsqrt_lt : Real.sqrt x < Real.sqrt K := Real.sqrt_lt_sqrt hx_pos.le hx_lt
  have hsqrt_K_le : Real.sqrt K ≤ Real.pi / a :=
    (sqrt_le_pi_div hM_pos hK_le).trans hpiM_le
  have hanti := (strictAntiOn_sphHypotenuse hb hba)
    ⟨Real.sqrt_pos.mpr hx_pos, hsqrt_lt.le.trans hsqrt_K_le⟩
    ⟨Real.sqrt_pos.mpr hK_pos, hsqrt_K_le⟩ hsqrt_lt
  rw [hK_sph, sphHypotenuse_def, lt_div_iff₀ (Real.sqrt_pos.mpr hx_pos)] at hanti
  have hct_le : c * Real.sqrt x ≤ Real.pi := by
    have h1 : Real.sqrt x ≤ Real.pi / max a (max b c) :=
      hsqrt_lt.le.trans (sqrt_le_pi_div hM_pos hK_le)
    exact (mul_le_mul ((le_max_right b c).trans (le_max_right a (max b c))) h1
      (Real.sqrt_pos.mpr hx_pos).le hM_pos.le).trans_eq (mul_div_cancel₀ _ hM_pos.ne')
  have hcos_lt : Real.cos (a * Real.sqrt x) * Real.cos (b * Real.sqrt x) <
      Real.cos (c * Real.sqrt x) := by
    rw [← Real.cos_arccos (cos_mul_cos_mem_Icc (a * Real.sqrt x) (b * Real.sqrt x)).1
      (cos_mul_cos_mem_Icc (a * Real.sqrt x) (b * Real.sqrt x)).2]
    exact Real.strictAntiOn_cos ⟨(mul_pos hc (Real.sqrt_pos.mpr hx_pos)).le, hct_le⟩
      ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩ hanti
  rw [masterResidual_of_nonneg hx_pos.le]
  linarith

private lemma masterResidual_neg_of_pos_gt_root {a b c x : ℝ} (h : IsStrictTriangle a b c)
    (hx_gt : discreteSectionalCurvature a b c < x)
    (hx_le : x ≤ Real.pi ^ 2 / (max a (max b c)) ^ 2)
    (hx_pos : 0 < x) :
    masterResidual a b c x < 0 := by
  wlog hba : b ≤ a generalizing a b
  · rw [masterResidual_comm_legs]
    exact this h.comm_legs (by rwa [discreteSectionalCurvature_comm_legs])
      (by rwa [max_three_comm_left]) (le_of_not_ge hba)
  rcases isStrictTriangle_iff.mp h with ⟨ha, hb, hc, _, _, _⟩
  set K := discreteSectionalCurvature a b c
  rcases le_or_gt K 0 with hK_le0 | hK_pos
  · have hsq_le : a ^ 2 + b ^ 2 ≤ c ^ 2 := by
      by_contra hlt
      linarith [(discreteSectionalCurvature_pos_iff h).mpr (not_le.mp hlt)]
    exact masterResidual_neg_of_pos_of_add_sq_le ha hb hc hsq_le ⟨hx_pos, hx_le⟩
  · have hK_le : K ≤ Real.pi ^ 2 / (max a (max b c)) ^ 2 := discreteSectionalCurvature_le_bound h
    have hM_pos : 0 < max a (max b c) := lt_of_lt_of_le ha (le_max_left _ _)
    have hpiM_le : Real.pi / max a (max b c) ≤ Real.pi / a :=
      div_le_div_of_nonneg_left Real.pi_pos.le ha (le_max_left _ _)
    have hK_sph := sphHypotenuse_eq_of_pos_root ha hc ⟨hK_pos, hK_le⟩
      (masterResidual_discreteSectionalCurvature h)
    have hsqrt_gt : Real.sqrt K < Real.sqrt x := Real.sqrt_lt_sqrt hK_pos.le hx_gt
    have hsqrt_x_le : Real.sqrt x ≤ Real.pi / a := (sqrt_le_pi_div hM_pos hx_le).trans hpiM_le
    have hanti := (strictAntiOn_sphHypotenuse hb hba)
      ⟨Real.sqrt_pos.mpr hK_pos, (sqrt_le_pi_div hM_pos hK_le).trans hpiM_le⟩
      ⟨Real.sqrt_pos.mpr hx_pos, hsqrt_x_le⟩ hsqrt_gt
    rw [hK_sph, sphHypotenuse_def, div_lt_iff₀ (Real.sqrt_pos.mpr hx_pos)] at hanti
    have hct_le : c * Real.sqrt x ≤ Real.pi :=
      (mul_le_mul ((le_max_right b c).trans (le_max_right a (max b c)))
        (sqrt_le_pi_div hM_pos hx_le) (Real.sqrt_pos.mpr hx_pos).le hM_pos.le).trans_eq
        (mul_div_cancel₀ _ hM_pos.ne')
    have hcos_lt : Real.cos (c * Real.sqrt x) <
        Real.cos (a * Real.sqrt x) * Real.cos (b * Real.sqrt x) := by
      rw [← Real.cos_arccos (cos_mul_cos_mem_Icc (a * Real.sqrt x) (b * Real.sqrt x)).1
        (cos_mul_cos_mem_Icc (a * Real.sqrt x) (b * Real.sqrt x)).2]
      exact Real.strictAntiOn_cos ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
        ⟨(mul_pos hc (Real.sqrt_pos.mpr hx_pos)).le, hct_le⟩ hanti
    rw [masterResidual_of_nonneg hx_pos.le]
    linarith

private lemma masterResidual_neg_of_neg_lt_root {a b c x : ℝ} (h : IsStrictTriangle a b c)
    (hx_lt : x < discreteSectionalCurvature a b c) (hx_neg : x < 0) :
    masterResidual a b c x < 0 := by
  rcases isStrictTriangle_iff.mp h with ⟨ha, hb, hc, _, _, _⟩
  set K := discreteSectionalCurvature a b c
  rcases le_or_gt 0 K with hK_ge0 | hK_neg
  · have hsq_le : c ^ 2 ≤ a ^ 2 + b ^ 2 := by
      by_contra hgt
      linarith [(discreteSectionalCurvature_neg_iff h).mpr (not_le.mp hgt)]
    exact masterResidual_neg_of_neg_of_sq_le ha hb hc hsq_le hx_neg
  · have hK_eq :=
      hypHypotenuse_eq_of_neg_root hc hK_neg (masterResidual_discreteSectionalCurvature h)
    have hsqrt_gt : Real.sqrt (-K) < Real.sqrt (-x) :=
      Real.sqrt_lt_sqrt (neg_pos.mpr hK_neg).le (by linarith)
    have hmono := (strictMonoOn_hypHypotenuse ha hb)
      (Real.sqrt_pos.mpr (neg_pos.mpr hK_neg)) (Real.sqrt_pos.mpr (neg_pos.mpr hx_neg)) hsqrt_gt
    rw [hK_eq, hypHypotenuse_def, lt_div_iff₀ (Real.sqrt_pos.mpr (neg_pos.mpr hx_neg))] at hmono
    have hp1 : 1 ≤ Real.cosh (a * Real.sqrt (-x)) * Real.cosh (b * Real.sqrt (-x)) := by
      nlinarith [Real.one_le_cosh (a * Real.sqrt (-x)), Real.one_le_cosh (b * Real.sqrt (-x))]
    have hcosh_lt : Real.cosh (c * Real.sqrt (-x)) <
        Real.cosh (a * Real.sqrt (-x)) * Real.cosh (b * Real.sqrt (-x)) := by
      rw [← Real.cosh_arcosh hp1, Real.cosh_lt_cosh,
        abs_of_pos (mul_pos hc (Real.sqrt_pos.mpr (neg_pos.mpr hx_neg))),
        abs_of_nonneg (Real.arcosh_nonneg hp1)]
      exact hmono
    rw [masterResidual_of_neg hx_neg]
    linarith

private lemma masterResidual_pos_of_neg_gt_root {a b c x : ℝ} (h : IsStrictTriangle a b c)
    (hx_gt : discreteSectionalCurvature a b c < x) (hx_neg : x < 0) :
    0 < masterResidual a b c x := by
  rcases isStrictTriangle_iff.mp h with ⟨ha, hb, hc, _, _, _⟩
  set K := discreteSectionalCurvature a b c
  have hK_neg : K < 0 := hx_gt.trans hx_neg
  have hK_eq := hypHypotenuse_eq_of_neg_root hc hK_neg (masterResidual_discreteSectionalCurvature h)
  have hsqrt_lt : Real.sqrt (-x) < Real.sqrt (-K) :=
    Real.sqrt_lt_sqrt (neg_pos.mpr hx_neg).le (by linarith)
  have hmono := (strictMonoOn_hypHypotenuse ha hb)
    (Real.sqrt_pos.mpr (neg_pos.mpr hx_neg)) (Real.sqrt_pos.mpr (neg_pos.mpr hK_neg)) hsqrt_lt
  rw [hK_eq, hypHypotenuse_def, div_lt_iff₀ (Real.sqrt_pos.mpr (neg_pos.mpr hx_neg))] at hmono
  have hp1 : 1 ≤ Real.cosh (a * Real.sqrt (-x)) * Real.cosh (b * Real.sqrt (-x)) := by
    nlinarith [Real.one_le_cosh (a * Real.sqrt (-x)), Real.one_le_cosh (b * Real.sqrt (-x))]
  have hcosh_lt : Real.cosh (a * Real.sqrt (-x)) * Real.cosh (b * Real.sqrt (-x)) <
      Real.cosh (c * Real.sqrt (-x)) := by
    rw [← Real.cosh_arcosh hp1, Real.cosh_lt_cosh,
      abs_of_nonneg (Real.arcosh_nonneg hp1),
      abs_of_pos (mul_pos hc (Real.sqrt_pos.mpr (neg_pos.mpr hx_neg)))]
    exact hmono
  rw [masterResidual_of_neg hx_neg]
  linarith

private lemma lt_curvature_of_pos_residual {a b c x : ℝ} (h : IsStrictTriangle a b c)
    (hx_pos : 0 < x) (hx_le : x ≤ Real.pi ^ 2 / (max a (max b c)) ^ 2)
    (hres : 0 < masterResidual a b c x) :
    x < discreteSectionalCurvature a b c := by
  by_contra hle
  rcases eq_or_lt_of_le (not_lt.mp hle) with heq | hgt
  · rw [← heq, masterResidual_discreteSectionalCurvature h] at hres
    exact lt_irrefl 0 hres
  · exact (masterResidual_neg_of_pos_gt_root h hgt hx_le hx_pos).not_gt hres

private lemma curvature_lt_of_neg_residual {a b c x : ℝ} (h : IsStrictTriangle a b c)
    (hx_pos : 0 < x) (hres : masterResidual a b c x < 0) :
    discreteSectionalCurvature a b c < x := by
  by_contra hle
  rcases eq_or_lt_of_le (not_lt.mp hle) with heq | hlt
  · rw [heq, masterResidual_discreteSectionalCurvature h] at hres
    exact lt_irrefl 0 hres
  · exact (masterResidual_pos_of_pos_lt_root h hx_pos hlt).not_gt hres

private lemma lt_curvature_of_neg_residual {a b c x : ℝ} (h : IsStrictTriangle a b c)
    (hx_neg : x < 0) (hres : masterResidual a b c x < 0) :
    x < discreteSectionalCurvature a b c := by
  by_contra hle
  rcases eq_or_lt_of_le (not_lt.mp hle) with heq | hgt
  · rw [← heq, masterResidual_discreteSectionalCurvature h] at hres
    exact lt_irrefl 0 hres
  · exact (masterResidual_pos_of_neg_gt_root h hgt hx_neg).not_gt hres

private lemma curvature_lt_of_pos_residual {a b c x : ℝ} (h : IsStrictTriangle a b c)
    (hx_neg : x < 0) (hres : 0 < masterResidual a b c x) :
    discreteSectionalCurvature a b c < x := by
  by_contra hle
  rcases eq_or_lt_of_le (not_lt.mp hle) with heq | hlt
  · rw [heq, masterResidual_discreteSectionalCurvature h] at hres
    exact lt_irrefl 0 hres
  · exact (masterResidual_neg_of_neg_lt_root h hlt hx_neg).not_gt hres

/-- The set of strict triangle triples in `ℝ × ℝ × ℝ` is open. -/
theorem isOpen_isStrictTriangle :
    IsOpen {t : ℝ × ℝ × ℝ | IsStrictTriangle t.1 t.2.1 t.2.2} := by
  have heq : {t : ℝ × ℝ × ℝ | IsStrictTriangle t.1 t.2.1 t.2.2} =
      {t | 0 < t.1} ∩ {t | 0 < t.2.1} ∩ {t | 0 < t.2.2} ∩
      {t | t.2.2 < t.1 + t.2.1} ∩ {t | t.2.1 < t.1 + t.2.2} ∩ {t | t.1 < t.2.1 + t.2.2} := by
    ext t; simp only [mem_ofPred_eq, mem_inter_iff, isStrictTriangle_iff]; tauto
  rw [heq]
  exact (((((isOpen_lt continuous_const continuous_fst).inter
    (isOpen_lt continuous_const (continuous_fst.comp continuous_snd))).inter
    (isOpen_lt continuous_const (continuous_snd.comp continuous_snd))).inter
    (isOpen_lt (continuous_snd.comp continuous_snd)
      (continuous_fst.add (continuous_fst.comp continuous_snd)))).inter
    (isOpen_lt (continuous_fst.comp continuous_snd)
      (continuous_fst.add (continuous_snd.comp continuous_snd)))).inter
    (isOpen_lt continuous_fst
      ((continuous_fst.comp continuous_snd).add (continuous_snd.comp continuous_snd)))

private lemma continuous_masterResidual_triple (x : ℝ) :
    Continuous (fun t : ℝ × ℝ × ℝ ↦ masterResidual t.1 t.2.1 t.2.2 x) := by
  by_cases hx : 0 ≤ x
  · simp_rw [masterResidual_of_nonneg hx]; fun_prop
  · simp_rw [masterResidual_of_neg (not_le.mp hx)]; fun_prop

private lemma continuousAt_bound {t₀ : ℝ × ℝ × ℝ} (ht₀ : IsStrictTriangle t₀.1 t₀.2.1 t₀.2.2) :
    ContinuousAt (fun t : ℝ × ℝ × ℝ ↦ Real.pi ^ 2 / (max t.1 (max t.2.1 t.2.2)) ^ 2) t₀ := by
  have hmax : Continuous (fun t : ℝ × ℝ × ℝ ↦ max t.1 (max t.2.1 t.2.2)) :=
    continuous_fst.max ((continuous_fst.comp continuous_snd).max
      (continuous_snd.comp continuous_snd))
  have ha0 : 0 < t₀.1 := (isStrictTriangle_iff.mp ht₀).1
  have hpos : 0 < max t₀.1 (max t₀.2.1 t₀.2.2) := lt_of_lt_of_le ha0 (le_max_left _ _)
  exact ContinuousAt.div continuousAt_const (hmax.continuousAt.pow 2) (pow_ne_zero 2 hpos.ne')

/-- **Continuity at every strict triangle**: `(a, b, c) ↦ discreteSectionalCurvature a b c` is
continuous at every `(a₀, b₀, c₀)` satisfying `IsStrictTriangle a₀ b₀ c₀`. -/
theorem continuousAt_discreteSectionalCurvature {a₀ b₀ c₀ : ℝ}
    (h₀ : IsStrictTriangle a₀ b₀ c₀) :
    ContinuousAt (fun t : ℝ × ℝ × ℝ ↦ discreteSectionalCurvature t.1 t.2.1 t.2.2)
      (a₀, b₀, c₀) := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  set t₀ : ℝ × ℝ × ℝ := (a₀, b₀, c₀)
  set K₀ := discreteSectionalCurvature a₀ b₀ c₀
  set B : ℝ × ℝ × ℝ → ℝ := fun t ↦ Real.pi ^ 2 / (max t.1 (max t.2.1 t.2.2)) ^ 2
  have hB₀ : K₀ < B t₀ := discreteSectionalCurvature_lt_bound h₀
  have h_open : ∀ᶠ t : ℝ × ℝ × ℝ in 𝓝 t₀, IsStrictTriangle t.1 t.2.1 t.2.2 :=
    isOpen_isStrictTriangle.mem_nhds h₀
  rcases lt_trichotomy K₀ 0 with hK₀_neg | hK₀_zero | hK₀_pos
  · set x₁ := K₀ - ε / 2
    set x₂ := min (K₀ / 2) (K₀ + ε / 2)
    have hx₁_neg : x₁ < 0 := by dsimp only [x₁]; linarith
    have hx₁_lt : x₁ < K₀ := by dsimp only [x₁]; linarith
    have hx₂_neg : x₂ < 0 := (min_le_left _ _).trans_lt (by linarith)
    have hx₂_gt : K₀ < x₂ := lt_min (by linarith) (by linarith)
    have hres₁ : masterResidual a₀ b₀ c₀ x₁ < 0 :=
      masterResidual_neg_of_neg_lt_root h₀ hx₁_lt hx₁_neg
    have hres₂ : 0 < masterResidual a₀ b₀ c₀ x₂ :=
      masterResidual_pos_of_neg_gt_root h₀ hx₂_gt hx₂_neg
    have hev₁ : ∀ᶠ t : ℝ × ℝ × ℝ in 𝓝 t₀, masterResidual t.1 t.2.1 t.2.2 x₁ < 0 :=
      (continuous_masterResidual_triple x₁).continuousAt.eventually (gt_mem_nhds hres₁)
    have hev₂ : ∀ᶠ t : ℝ × ℝ × ℝ in 𝓝 t₀, 0 < masterResidual t.1 t.2.1 t.2.2 x₂ :=
      (continuous_masterResidual_triple x₂).continuousAt.eventually (lt_mem_nhds hres₂)
    rcases Metric.nhds_basis_ball.eventually_iff.mp (h_open.and (hev₁.and hev₂)) with
      ⟨δ, hδ, hball⟩
    refine ⟨δ, hδ, fun t ht ↦ ?_⟩
    rcases hball ht with ⟨ht_tri, ht_r₁, ht_r₂⟩
    have hlow : x₁ < discreteSectionalCurvature t.1 t.2.1 t.2.2 :=
      lt_curvature_of_neg_residual ht_tri hx₁_neg ht_r₁
    have hhigh : discreteSectionalCurvature t.1 t.2.1 t.2.2 < x₂ :=
      curvature_lt_of_pos_residual ht_tri hx₂_neg ht_r₂
    rw [Real.dist_eq, abs_lt]
    have hx₂_le : x₂ ≤ K₀ + ε / 2 := min_le_right _ _
    dsimp only [K₀, x₁] at hlow hhigh hx₂_le ⊢
    constructor <;> linarith
  · have hM₀ : 0 < max a₀ (max b₀ c₀) :=
      lt_of_lt_of_le (isStrictTriangle_iff.mp h₀).1 (le_max_left _ _)
    have hB₀_pos : 0 < B t₀ := by dsimp only [B, t₀]; positivity
    set d := min (ε / 2) (B t₀ / 2)
    have hd_pos : 0 < d := lt_min (half_pos hε) (half_pos hB₀_pos)
    have hd_lt_B : d < B t₀ := (min_le_right _ _).trans_lt (half_lt_self hB₀_pos)
    have hres₁ : masterResidual a₀ b₀ c₀ (-d) < 0 :=
      masterResidual_neg_of_neg_lt_root h₀ (by linarith) (neg_lt_zero.mpr hd_pos)
    have hres₂ : masterResidual a₀ b₀ c₀ d < 0 :=
      masterResidual_neg_of_pos_gt_root h₀ (by linarith) hd_lt_B.le hd_pos
    have hev₁ : ∀ᶠ t : ℝ × ℝ × ℝ in 𝓝 t₀, masterResidual t.1 t.2.1 t.2.2 (-d) < 0 :=
      (continuous_masterResidual_triple (-d)).continuousAt.eventually (gt_mem_nhds hres₁)
    have hev₂ : ∀ᶠ t : ℝ × ℝ × ℝ in 𝓝 t₀, masterResidual t.1 t.2.1 t.2.2 d < 0 :=
      (continuous_masterResidual_triple d).continuousAt.eventually (gt_mem_nhds hres₂)
    have hevB : ∀ᶠ t : ℝ × ℝ × ℝ in 𝓝 t₀, d < B t :=
      (continuousAt_bound h₀).eventually (lt_mem_nhds hd_lt_B)
    rcases Metric.nhds_basis_ball.eventually_iff.mp (h_open.and (hev₁.and (hev₂.and hevB))) with
      ⟨δ, hδ, hball⟩
    refine ⟨δ, hδ, fun t ht ↦ ?_⟩
    rcases hball ht with ⟨ht_tri, ht_r₁, ht_r₂, ht_B⟩
    have hlow : -d < discreteSectionalCurvature t.1 t.2.1 t.2.2 :=
      lt_curvature_of_neg_residual ht_tri (neg_lt_zero.mpr hd_pos) ht_r₁
    have hhigh : discreteSectionalCurvature t.1 t.2.1 t.2.2 < d :=
      curvature_lt_of_neg_residual ht_tri hd_pos ht_r₂
    rw [Real.dist_eq, abs_lt]
    have hd_le : d ≤ ε / 2 := min_le_left _ _
    dsimp only [K₀] at hK₀_zero ⊢
    rw [hK₀_zero, sub_zero]
    constructor <;> linarith
  · set x₁ := max (K₀ / 2) (K₀ - ε / 2)
    set x₂ := min ((K₀ + B t₀) / 2) (K₀ + ε / 2)
    have hx₁_pos : 0 < x₁ := (half_pos hK₀_pos).trans_le (le_max_left _ _)
    have hx₁_lt : x₁ < K₀ := max_lt (half_lt_self hK₀_pos) (by linarith)
    have hx₂_pos : 0 < x₂ := lt_min (by linarith) (by linarith)
    have hx₂_gt : K₀ < x₂ := lt_min (by linarith) (by linarith)
    have hx₂_lt_B : x₂ < B t₀ := (min_le_left _ _).trans_lt (by linarith)
    have hres₁ : 0 < masterResidual a₀ b₀ c₀ x₁ :=
      masterResidual_pos_of_pos_lt_root h₀ hx₁_pos hx₁_lt
    have hres₂ : masterResidual a₀ b₀ c₀ x₂ < 0 :=
      masterResidual_neg_of_pos_gt_root h₀ hx₂_gt hx₂_lt_B.le hx₂_pos
    have hev₁ : ∀ᶠ t : ℝ × ℝ × ℝ in 𝓝 t₀, 0 < masterResidual t.1 t.2.1 t.2.2 x₁ :=
      (continuous_masterResidual_triple x₁).continuousAt.eventually (lt_mem_nhds hres₁)
    have hev₂ : ∀ᶠ t : ℝ × ℝ × ℝ in 𝓝 t₀, masterResidual t.1 t.2.1 t.2.2 x₂ < 0 :=
      (continuous_masterResidual_triple x₂).continuousAt.eventually (gt_mem_nhds hres₂)
    have hevB : ∀ᶠ t : ℝ × ℝ × ℝ in 𝓝 t₀, x₂ < B t :=
      (continuousAt_bound h₀).eventually (lt_mem_nhds hx₂_lt_B)
    rcases Metric.nhds_basis_ball.eventually_iff.mp (h_open.and (hev₁.and (hev₂.and hevB))) with
      ⟨δ, hδ, hball⟩
    refine ⟨δ, hδ, fun t ht ↦ ?_⟩
    rcases hball ht with ⟨ht_tri, ht_r₁, ht_r₂, ht_B⟩
    have hlow : x₁ < discreteSectionalCurvature t.1 t.2.1 t.2.2 :=
      lt_curvature_of_pos_residual ht_tri hx₁_pos (hx₁_lt.le.trans (hx₂_gt.le.trans ht_B.le)) ht_r₁
    have hhigh : discreteSectionalCurvature t.1 t.2.1 t.2.2 < x₂ :=
      curvature_lt_of_neg_residual ht_tri hx₂_pos ht_r₂
    rw [Real.dist_eq, abs_lt]
    have hx₁_ge : K₀ - ε / 2 ≤ x₁ := le_max_right _ _
    have hx₂_le : x₂ ≤ K₀ + ε / 2 := min_le_right _ _
    dsimp only [K₀] at hlow hhigh hx₁_ge hx₂_le ⊢
    constructor <;> linarith

/-- **Continuity on the domain of strict triangles**: `(a, b, c) ↦ discreteSectionalCurvature a b c`
is continuous on `{t : ℝ × ℝ × ℝ | IsStrictTriangle t.1 t.2.1 t.2.2}`. -/
theorem continuousOn_discreteSectionalCurvature :
    ContinuousOn (fun t : ℝ × ℝ × ℝ ↦ discreteSectionalCurvature t.1 t.2.1 t.2.2)
      {t : ℝ × ℝ × ℝ | IsStrictTriangle t.1 t.2.1 t.2.2} :=
  fun _ ht ↦ (continuousAt_discreteSectionalCurvature ht).continuousWithinAt

/-- Filter convergence of `discreteSectionalCurvature` when triangle side lengths converge to a
strict limit triangle `(a₀, b₀, c₀)`. -/
theorem tendsto_discreteSectionalCurvature_of_tendsto {α : Type*} {l : Filter α}
    {a b c : α → ℝ} {a₀ b₀ c₀ : ℝ} (h₀ : IsStrictTriangle a₀ b₀ c₀)
    (ha : Tendsto a l (nhds a₀)) (hb : Tendsto b l (nhds b₀)) (hc : Tendsto c l (nhds c₀)) :
    Tendsto (fun n ↦ discreteSectionalCurvature (a n) (b n) (c n)) l
      (nhds (discreteSectionalCurvature a₀ b₀ c₀)) := by
  have hp : Tendsto (fun n ↦ (a n, b n, c n)) l (nhds (a₀, b₀, c₀)) := by
    rw [nhds_prod_eq, nhds_prod_eq]
    exact ha.prodMk (hb.prodMk hc)
  exact (continuousAt_discreteSectionalCurvature h₀).tendsto.comp hp

private lemma tendsto_finset_sum' {ι α : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} {g : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (nhds (g i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) l (nhds (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Sample mean of discrete sectional curvature estimates over a finite triangle sample `S`. -/
def sampleMeanCurvature {ι : Type*} (S : Finset ι) (a b c : ι → ℝ) : ℝ :=
  (∑ i ∈ S, discreteSectionalCurvature (a i) (b i) (c i)) / S.card

/-- Definitional unfolding of `sampleMeanCurvature`. -/
lemma sampleMeanCurvature_def {ι : Type*} (S : Finset ι) (a b c : ι → ℝ) :
    sampleMeanCurvature S a b c =
      (∑ i ∈ S, discreteSectionalCurvature (a i) (b i) (c i)) / S.card := by rfl

/-- Sample mean absolute error of discrete sectional curvature estimates relative to target
curvature `K` over a finite triangle sample `S`. -/
def sampleMeanAbsError {ι : Type*} (S : Finset ι) (a b c : ι → ℝ) (K : ℝ) : ℝ :=
  (∑ i ∈ S, |discreteSectionalCurvature (a i) (b i) (c i) - K|) / S.card

/-- Definitional unfolding of `sampleMeanAbsError`. -/
lemma sampleMeanAbsError_def {ι : Type*} (S : Finset ι) (a b c : ι → ℝ) (K : ℝ) :
    sampleMeanAbsError S a b c K =
      (∑ i ∈ S, |discreteSectionalCurvature (a i) (b i) (c i) - K|) / S.card := by rfl

/-- **Continuum convergence of sample mean curvature** (Sections 3–4): as discrete triangle side
lengths `(aₙ(i), bₙ(i), cₙ(i))` converge to strict geodesic triangles `(a₀(i), b₀(i), c₀(i))`
with exact curvature `K` for all `i ∈ S`, the sample mean converges to `K` (and the absolute error
of the sample mean converges to `0`). -/
theorem tendsto_sampleMeanCurvature {ι : Type*} {S : Finset ι} (hS : S.Nonempty)
    {a b c : ℕ → ι → ℝ} {a₀ b₀ c₀ : ι → ℝ} {K : ℝ}
    (htri : ∀ i ∈ S, IsStrictTriangle (a₀ i) (b₀ i) (c₀ i))
    (hcurv : ∀ i ∈ S, discreteSectionalCurvature (a₀ i) (b₀ i) (c₀ i) = K)
    (ha : ∀ i ∈ S, Tendsto (fun n ↦ a n i) atTop (nhds (a₀ i)))
    (hb : ∀ i ∈ S, Tendsto (fun n ↦ b n i) atTop (nhds (b₀ i)))
    (hc : ∀ i ∈ S, Tendsto (fun n ↦ c n i) atTop (nhds (c₀ i))) :
    Tendsto (fun n ↦ sampleMeanCurvature S (a n) (b n) (c n)) atTop (nhds K) ∧
    Tendsto (fun n ↦ |sampleMeanCurvature S (a n) (b n) (c n) - K|) atTop (nhds 0) := by
  have hsum : Tendsto (fun n ↦ ∑ i ∈ S, discreteSectionalCurvature (a n i) (b n i) (c n i))
      atTop (nhds (∑ i ∈ S, K)) := by
    refine tendsto_finset_sum' S fun i hi ↦ ?_
    rw [← hcurv i hi]
    exact tendsto_discreteSectionalCurvature_of_tendsto (htri i hi) (ha i hi) (hb i hi) (hc i hi)
  have hcard : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_pos.ne'
  have hmean : Tendsto (fun n ↦ sampleMeanCurvature S (a n) (b n) (c n)) atTop (nhds K) := by
    have hdiv := hsum.div_const (S.card : ℝ)
    rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel_left₀ K hcard] at hdiv
    simpa only [sampleMeanCurvature_def] using hdiv
  refine ⟨hmean, ?_⟩
  simpa using (hmean.sub (tendsto_const_nhds (x := K))).abs

/-- **Continuum convergence of mean absolute error** (Sections 3–4): under the same convergence
of discrete triangle side lengths to exact constant-curvature triangles, the sample mean absolute
error converges to `0`. -/
theorem tendsto_sampleMeanAbsError {ι : Type*} {S : Finset ι}
    {a b c : ℕ → ι → ℝ} {a₀ b₀ c₀ : ι → ℝ} {K : ℝ}
    (htri : ∀ i ∈ S, IsStrictTriangle (a₀ i) (b₀ i) (c₀ i))
    (hcurv : ∀ i ∈ S, discreteSectionalCurvature (a₀ i) (b₀ i) (c₀ i) = K)
    (ha : ∀ i ∈ S, Tendsto (fun n ↦ a n i) atTop (nhds (a₀ i)))
    (hb : ∀ i ∈ S, Tendsto (fun n ↦ b n i) atTop (nhds (b₀ i)))
    (hc : ∀ i ∈ S, Tendsto (fun n ↦ c n i) atTop (nhds (c₀ i))) :
    Tendsto (fun n ↦ sampleMeanAbsError S (a n) (b n) (c n) K) atTop (nhds 0) := by
  have hsum : Tendsto (fun n ↦ ∑ i ∈ S, |discreteSectionalCurvature (a n i) (b n i) (c n i) - K|)
      atTop (nhds (∑ _ ∈ S, (0 : ℝ))) := by
    refine tendsto_finset_sum' S fun i hi ↦ ?_
    have hi_lim := tendsto_discreteSectionalCurvature_of_tendsto (htri i hi) (ha i hi) (hb i hi)
      (hc i hi)
    rw [hcurv i hi] at hi_lim
    simpa using (hi_lim.sub (tendsto_const_nhds (x := K))).abs
  have hdiv := hsum.div_const (S.card : ℝ)
  rw [Finset.sum_const, smul_zero, zero_div] at hdiv
  simpa only [sampleMeanAbsError_def] using hdiv

end ContinuityAndConvergence

/-! ### 2. Unit-Leg Sensitivity Curve (`fig:curv`, Section 2.1.2) -/

section UnitLegSensitivity

/-- `(1, 1, c)` is a strict triangle if and only if `c ∈ (0, 2)`. -/
theorem isStrictTriangle_one_one_iff (c : ℝ) : IsStrictTriangle 1 1 c ↔ c ∈ Ioo 0 2 := by
  rw [isStrictTriangle_iff_mem_Ioo zero_lt_one zero_lt_one]
  norm_num

/-- Strict anti-monotonicity of `c ↦ discreteSectionalCurvature 1 1 c` on `(0, 2)`
(Figure `\ref{fig:curv}`). -/
theorem discreteSectionalCurvature_one_one_strictAnti :
    StrictAntiOn (discreteSectionalCurvature 1 1) (Ioo 0 2) := by
  have h := discreteSectionalCurvature_strictAnti_hyp zero_lt_one zero_lt_one
  rwa [sub_self, abs_zero, one_add_one_eq_two] at h

/-- For every `c ∈ (0, 2)`, `discreteSectionalCurvature 1 1 c < π ^ 2`. -/
theorem discreteSectionalCurvature_one_one_lt_pi_sq {c : ℝ} (hc0 : 0 < c) (hc2 : c < 2) :
    discreteSectionalCurvature 1 1 c < Real.pi ^ 2 := by
  have htri : IsStrictTriangle 1 1 c := (isStrictTriangle_one_one_iff c).mpr ⟨hc0, hc2⟩
  have hlt := discreteSectionalCurvature_lt_bound htri
  have hmax : 1 ≤ max (1 : ℝ) (max 1 c) := le_max_left _ _
  have hdiv : Real.pi ^ 2 / (max (1 : ℝ) (max 1 c)) ^ 2 ≤ Real.pi ^ 2 :=
    div_le_self (sq_nonneg Real.pi) (one_le_pow₀ hmax)
  exact hlt.trans_le hdiv

/-- **Positive-curvature boundedness (`fig:curv`)**: on the entire positive-curvature interval
`c ∈ (0, √2)`, `discreteSectionalCurvature 1 1 c` remains strictly inside `(0, π²)`. -/
theorem discreteSectionalCurvature_one_one_mem_Ioo {c : ℝ} (hc0 : 0 < c) (hc : c < Real.sqrt 2) :
    discreteSectionalCurvature 1 1 c ∈ Ioo 0 (Real.pi ^ 2) := by
  have hsqrt_lt2 : Real.sqrt 2 < 2 := by
    nlinarith [Real.sq_sqrt zero_le_two, Real.sqrt_pos.mpr zero_lt_two]
  have htri : IsStrictTriangle 1 1 c :=
    (isStrictTriangle_one_one_iff c).mpr ⟨hc0, hc.trans hsqrt_lt2⟩
  refine ⟨(discreteSectionalCurvature_pos_iff htri).mpr ?_,
    discreteSectionalCurvature_one_one_lt_pi_sq hc0 (hc.trans hsqrt_lt2)⟩
  have hsq : c ^ 2 < Real.sqrt 2 ^ 2 := sq_lt_sq.mpr (by
    rw [abs_of_pos hc0, abs_of_pos (Real.sqrt_pos.mpr zero_lt_two)]; exact hc)
  rw [Real.sq_sqrt zero_le_two] at hsq
  linarith

/-- Euclidean transition point (`fig:curv`): `discreteSectionalCurvature 1 1 (√2) = 0`. -/
theorem discreteSectionalCurvature_one_one_sqrt_two :
    discreteSectionalCurvature 1 1 (Real.sqrt 2) = 0 := by
  have hsqrt_gt0 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hsqrt_lt2 : Real.sqrt 2 < 2 := by
    nlinarith [Real.sq_sqrt zero_le_two, hsqrt_gt0]
  have htri : IsStrictTriangle 1 1 (Real.sqrt 2) :=
    (isStrictTriangle_one_one_iff (Real.sqrt 2)).mpr ⟨hsqrt_gt0, hsqrt_lt2⟩
  exact (discreteSectionalCurvature_eq_zero_iff htri).mpr
    (by rw [Real.sq_sqrt zero_le_two]; norm_num)

/-- Negative-curvature regime (`fig:curv`): for `c ∈ (√2, 2)`,
`discreteSectionalCurvature 1 1 c < 0`. -/
theorem discreteSectionalCurvature_one_one_neg {c : ℝ} (hc : Real.sqrt 2 < c) (hc2 : c < 2) :
    discreteSectionalCurvature 1 1 c < 0 := by
  have hsqrt_gt0 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have htri : IsStrictTriangle 1 1 c :=
    (isStrictTriangle_one_one_iff c).mpr ⟨hsqrt_gt0.trans hc, hc2⟩
  refine (discreteSectionalCurvature_neg_iff htri).mpr ?_
  have hsq : Real.sqrt 2 ^ 2 < c ^ 2 := sq_lt_sq.mpr (by
    rw [abs_of_pos hsqrt_gt0, abs_of_pos (hsqrt_gt0.trans hc)]; exact hc)
  rw [Real.sq_sqrt zero_le_two] at hsq
  linarith

/-- **Finite positive limit (`fig:curv`)**: as `c → 0⁺`, `discreteSectionalCurvature 1 1 c`
converges to `π ^ 2`. -/
theorem tendsto_discreteSectionalCurvature_one_one_zero :
    Tendsto (discreteSectionalCurvature 1 1) (nhdsWithin 0 (Ioi 0)) (nhds (Real.pi ^ 2)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  set K₁ := max (Real.pi ^ 2 / 2) (Real.pi ^ 2 - ε / 2)
  have hpi2_pos : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  have hK₁_pos : 0 < K₁ := (half_pos hpi2_pos).trans_le (le_max_left _ _)
  have hK₁_lt : K₁ < Real.pi ^ 2 := max_lt (half_lt_self hpi2_pos) (by linarith)
  have hsqrt_pos : 0 < Real.sqrt K₁ := Real.sqrt_pos.mpr hK₁_pos
  have hsqrt_lt_pi : Real.sqrt K₁ < Real.pi := by
    rw [← Real.sqrt_sq Real.pi_pos.le]; exact Real.sqrt_lt_sqrt hK₁_pos.le hK₁_lt
  have hcos_lt1 : Real.cos (Real.sqrt K₁) ^ 2 < 1 := by
    have hlt1 : Real.cos (Real.sqrt K₁) < 1 := by
      rw [← Real.cos_zero]
      exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hsqrt_pos.le, hsqrt_lt_pi.le⟩ hsqrt_pos
    have hgt_neg1 : -1 < Real.cos (Real.sqrt K₁) := by
      rw [← Real.cos_pi]
      exact Real.strictAntiOn_cos ⟨hsqrt_pos.le, hsqrt_lt_pi.le⟩ ⟨Real.pi_pos.le, le_rfl⟩
        hsqrt_lt_pi
    nlinarith [sq_abs (Real.cos (Real.sqrt K₁)), abs_lt.mpr ⟨hgt_neg1, hlt1⟩]
  have hcont :
      Continuous (fun c : ℝ ↦ Real.cos (c * Real.sqrt K₁) - Real.cos (Real.sqrt K₁) ^ 2) := by
    fun_prop
  have h0_pos : 0 < Real.cos (0 * Real.sqrt K₁) - Real.cos (Real.sqrt K₁) ^ 2 := by
    rw [zero_mul, Real.cos_zero]; linarith
  have hev_res : ∀ᶠ c in nhdsWithin (0 : ℝ) (Ioi 0),
      0 < Real.cos (c * Real.sqrt K₁) - Real.cos (Real.sqrt K₁) ^ 2 :=
    (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) (lt_mem_nhds h0_pos)
  have hev_Ioo : ∀ᶠ c in nhdsWithin (0 : ℝ) (Ioi 0), c ∈ Ioo (0 : ℝ) 1 :=
    Ioo_mem_nhdsGT zero_lt_one
  refine (hev_Ioo.and hev_res).mono fun c ⟨hc_mem, hc_res⟩ ↦ ?_
  have htri : IsStrictTriangle 1 1 c :=
    (isStrictTriangle_one_one_iff c).mpr ⟨hc_mem.1, hc_mem.2.trans one_lt_two⟩
  have hmax1 : max (1 : ℝ) (max 1 c) = 1 := by
    rw [max_eq_left hc_mem.2.le, max_self]
  have hK₁_le : K₁ ≤ Real.pi ^ 2 / (max (1 : ℝ) (max 1 c)) ^ 2 := by
    rw [hmax1, one_pow, div_one]; exact hK₁_lt.le
  have hres' : 0 < masterResidual 1 1 c K₁ := by
    rw [masterResidual_of_nonneg hK₁_pos.le, one_mul, ← sq]
    exact hc_res
  have hlow : K₁ < discreteSectionalCurvature 1 1 c :=
    lt_curvature_of_pos_residual htri hK₁_pos hK₁_le hres'
  have hhigh : discreteSectionalCurvature 1 1 c < Real.pi ^ 2 :=
    discreteSectionalCurvature_one_one_lt_pi_sq hc_mem.1 (hc_mem.2.trans one_lt_two)
  rw [Real.dist_eq, abs_lt]
  have hK₁_ge : Real.pi ^ 2 - ε / 2 ≤ K₁ := le_max_right _ _
  constructor <;> linarith

/-- **Unbounded negative divergence (`fig:curv`)**: as `c → 2⁻`, `discreteSectionalCurvature 1 1 c`
diverges to `-∞` (`atBot`). -/
theorem tendsto_discreteSectionalCurvature_one_one_two :
    Tendsto (discreteSectionalCurvature 1 1) (nhdsWithin 2 (Iio 2)) atBot := by
  rw [tendsto_atBot]
  intro M
  set x₁ := min M (-1 : ℝ)
  have hx₁_neg : x₁ < 0 := (min_le_right _ _).trans_lt (by norm_num)
  have hx₁_le : x₁ ≤ M := min_le_left _ _
  set t := Real.sqrt (-x₁)
  have ht_pos : 0 < t := Real.sqrt_pos.mpr (neg_pos.mpr hx₁_neg)
  have h2_pos : 0 < Real.cosh (2 * t) - Real.cosh t ^ 2 := by
    rw [Real.cosh_two_mul]
    have hsq : Real.sinh t ^ 2 > 0 := sq_pos_of_pos (Real.sinh_pos_iff.mpr ht_pos)
    linarith
  have hcont : Continuous (fun c : ℝ ↦ Real.cosh (c * t) - Real.cosh t ^ 2) := by fun_prop
  have hev_res : ∀ᶠ c in nhdsWithin (2 : ℝ) (Iio 2),
      0 < Real.cosh (c * t) - Real.cosh t ^ 2 :=
    (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) (lt_mem_nhds h2_pos)
  have hev_Ioo : ∀ᶠ c in nhdsWithin (2 : ℝ) (Iio 2), c ∈ Ioo (1 : ℝ) 2 :=
    Ioo_mem_nhdsLT one_lt_two
  refine (hev_Ioo.and hev_res).mono fun c ⟨hc_mem, hc_res⟩ ↦ ?_
  have htri : IsStrictTriangle 1 1 c :=
    (isStrictTriangle_one_one_iff c).mpr ⟨zero_lt_one.trans hc_mem.1, hc_mem.2⟩
  have hres' : 0 < masterResidual 1 1 c x₁ := by
    rw [masterResidual_of_neg hx₁_neg, one_mul, ← sq]
    exact hc_res
  exact (curvature_lt_of_pos_residual htri hx₁_neg hres').le.trans hx₁_le

end UnitLegSensitivity

/-! ### 3. Vertex-Based Sectional Curvature Estimator (`\label{sec:vertex}`, Section 5) -/

section VertexCurvature

/-- Sample triangles in `S : Finset (V × V × V)` incident to vertex `v : V`. -/
def vertexIncidentTriangles {V : Type*} [DecidableEq V]
    (S : Finset (V × V × V)) (v : V) : Finset (V × V × V) :=
  S.filter (fun t ↦ v = t.1 ∨ v = t.2.1 ∨ v = t.2.2)

/-- Definitional unfolding of `vertexIncidentTriangles`. -/
lemma vertexIncidentTriangles_def {V : Type*} [DecidableEq V]
    (S : Finset (V × V × V)) (v : V) :
    vertexIncidentTriangles S v = S.filter (fun t ↦ v = t.1 ∨ v = t.2.1 ∨ v = t.2.2) := by rfl

@[simp, grind =]
theorem mem_vertexIncidentTriangles {V : Type*} [DecidableEq V]
    {S : Finset (V × V × V)} {v : V} {t : V × V × V} :
    t ∈ vertexIncidentTriangles S v ↔ t ∈ S ∧ (v = t.1 ∨ v = t.2.1 ∨ v = t.2.2) :=
  Finset.mem_filter

/-- **Vertex-based discrete sectional curvature** (Section 5): average of
triangle curvature estimates `κ t` over all sample triangles `t ∈ S` incident to vertex `v`. -/
def vertexSectionalCurvature {V : Type*} [DecidableEq V]
    (κ : V × V × V → ℝ) (S : Finset (V × V × V)) (v : V) : ℝ :=
  (∑ t ∈ vertexIncidentTriangles S v, κ t) / (vertexIncidentTriangles S v).card

/-- Definitional unfolding of `vertexSectionalCurvature`. -/
lemma vertexSectionalCurvature_def {V : Type*} [DecidableEq V]
    (κ : V × V × V → ℝ) (S : Finset (V × V × V)) (v : V) :
    vertexSectionalCurvature κ S v =
      (∑ t ∈ vertexIncidentTriangles S v, κ t) / (vertexIncidentTriangles S v).card := by rfl

/-- Graph-metric discrete sectional curvature on an isosceles bisected vertex configuration
`(p, q, r; m)` in a simple graph `G` with effective edge length `l_e`. -/
def graphIsoscelesTriangleCurvature {V : Type*} (G : SimpleGraph V) (l_e : ℝ)
    (p q r m : V) : ℝ :=
  discreteSectionalCurvature (l_e * (G.dist p m : ℝ))
    (l_e * (G.dist q r : ℝ) / 2) (l_e * (G.dist p q : ℝ))

/-- Definitional unfolding of `graphIsoscelesTriangleCurvature`. -/
lemma graphIsoscelesTriangleCurvature_def {V : Type*} (G : SimpleGraph V) (l_e : ℝ)
    (p q r m : V) :
    graphIsoscelesTriangleCurvature G l_e p q r m =
      discreteSectionalCurvature (l_e * (G.dist p m : ℝ))
        (l_e * (G.dist q r : ℝ) / 2) (l_e * (G.dist p q : ℝ)) := by rfl

/-- Inverse-square scaling of `graphIsoscelesTriangleCurvature` with respect to effective edge
length `l_e > 0`. -/
theorem graphIsoscelesTriangleCurvature_scale {V : Type*} (G : SimpleGraph V) {l_e : ℝ}
    (hl : 0 < l_e) (p q r m : V) :
    graphIsoscelesTriangleCurvature G l_e p q r m =
      graphIsoscelesTriangleCurvature G 1 p q r m / l_e ^ 2 := by
  rw [graphIsoscelesTriangleCurvature_def, graphIsoscelesTriangleCurvature_def]
  have h1 : l_e * (G.dist q r : ℝ) / 2 = l_e * ((G.dist q r : ℝ) / 2) := by ring
  rw [h1, discreteSectionalCurvature_scale _ _ _ hl, one_mul, one_mul, one_mul]

/-- Exact constant recovery of `vertexSectionalCurvature` when every sample triangle incident to
`v` has curvature `K`. -/
theorem vertexSectionalCurvature_eq_const {V : Type*} [DecidableEq V]
    {κ : V × V × V → ℝ} {S : Finset (V × V × V)} {v : V} {K : ℝ}
    (hne : (vertexIncidentTriangles S v).Nonempty)
    (hconst : ∀ t ∈ vertexIncidentTriangles S v, κ t = K) :
    vertexSectionalCurvature κ S v = K := by
  rw [vertexSectionalCurvature_def, Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
    mul_div_cancel_left₀ K (Nat.cast_ne_zero.mpr hne.card_pos.ne')]

/-- Stability of `vertexSectionalCurvature` under per-triangle curvature error `≤ ε`. -/
theorem abs_vertexSectionalCurvature_sub_le {V : Type*} [DecidableEq V]
    {κ : V × V × V → ℝ} {S : Finset (V × V × V)} {v : V} {K ε : ℝ}
    (hne : (vertexIncidentTriangles S v).Nonempty)
    (herr : ∀ t ∈ vertexIncidentTriangles S v, |κ t - K| ≤ ε) :
    |vertexSectionalCurvature κ S v - K| ≤ ε := by
  have hcard : (0 : ℝ) < (vertexIncidentTriangles S v).card := Nat.cast_pos.mpr hne.card_pos
  have hrew : vertexSectionalCurvature κ S v - K =
      (∑ t ∈ vertexIncidentTriangles S v, (κ t - K)) / (vertexIncidentTriangles S v).card := by
    rw [vertexSectionalCurvature_def, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      sub_div, mul_div_cancel_left₀ K hcard.ne']
  rw [hrew, abs_div, abs_of_pos hcard, div_le_iff₀ hcard]
  calc |∑ t ∈ vertexIncidentTriangles S v, (κ t - K)|
      ≤ ∑ t ∈ vertexIncidentTriangles S v, |κ t - K| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ vertexIncidentTriangles S v, ε := Finset.sum_le_sum herr
    _ = ε * (vertexIncidentTriangles S v).card := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- **Pairwise vertex variation bound** (Section 5): if every sample triangle in `S` approximates
`K` within `ε`, then any two sampled vertices `u, v` (in particular, adjacent vertices) with
nonempty incident sample triangles have vertex curvature estimates within `2 * ε` of each other. -/
theorem abs_vertexSectionalCurvature_sub_vertexSectionalCurvature_le {V : Type*} [DecidableEq V]
    {κ : V × V × V → ℝ} {S : Finset (V × V × V)} {u v : V} {K ε : ℝ}
    (hu : (vertexIncidentTriangles S u).Nonempty)
    (hv : (vertexIncidentTriangles S v).Nonempty)
    (herr : ∀ t ∈ S, |κ t - K| ≤ ε) :
    |vertexSectionalCurvature κ S u - vertexSectionalCurvature κ S v| ≤ 2 * ε := by
  have hu_err := abs_vertexSectionalCurvature_sub_le hu fun t ht ↦
    herr t (mem_vertexIncidentTriangles.mp ht).1
  have hv_err := abs_vertexSectionalCurvature_sub_le hv fun t ht ↦
    herr t (mem_vertexIncidentTriangles.mp ht).1
  calc |vertexSectionalCurvature κ S u - vertexSectionalCurvature κ S v|
      = |(vertexSectionalCurvature κ S u - K) - (vertexSectionalCurvature κ S v - K)| := by ring_nf
    _ ≤ |vertexSectionalCurvature κ S u - K| + |vertexSectionalCurvature κ S v - K| :=
        abs_sub _ _
    _ ≤ ε + ε := add_le_add hu_err hv_err
    _ = 2 * ε := by ring

/-- **Degree-weighted conservation identity**: when every triangle `t = (a, b, c) ∈ S` has
pairwise distinct vertices (`a ≠ b`, `b ≠ c`, `a ≠ c`), summing `(incident count) * vertexCurvature`
over all vertices in the support of `S` equals `3 * ∑ t ∈ S, κ t`. -/
theorem sum_card_incident_mul_vertexSectionalCurvature {V : Type*} [DecidableEq V]
    (κ : V × V × V → ℝ) (S : Finset (V × V × V))
    (hnd : ∀ t ∈ S, t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2) :
    ∑ v ∈ S.biUnion (fun t ↦ ({t.1, t.2.1, t.2.2} : Finset V)),
        ((vertexIncidentTriangles S v).card : ℝ) * vertexSectionalCurvature κ S v =
      3 * ∑ t ∈ S, κ t := by
  set supp := S.biUnion (fun t ↦ ({t.1, t.2.1, t.2.2} : Finset V))
  have hterm : ∀ v ∈ supp,
      ((vertexIncidentTriangles S v).card : ℝ) * vertexSectionalCurvature κ S v =
        ∑ t ∈ S, if v = t.1 ∨ v = t.2.1 ∨ v = t.2.2 then κ t else 0 := by
    intro v _
    rcases eq_or_ne (vertexIncidentTriangles S v).card 0 with h0 | hne
    · have hemp : vertexIncidentTriangles S v = ∅ := Finset.card_eq_zero.mp h0
      rw [vertexSectionalCurvature_def, hemp]
      simp only [Finset.card_empty, CharP.cast_eq_zero, Finset.sum_empty, zero_div, mul_zero]
      symm
      refine Finset.sum_eq_zero fun t ht ↦ ?_
      split_ifs with hor
      · have hmem : t ∈ vertexIncidentTriangles S v :=
          mem_vertexIncidentTriangles.mpr ⟨ht, hor⟩
        rw [hemp] at hmem
        exact (Finset.notMem_empty t hmem).elim
      · rfl
    · rw [vertexSectionalCurvature_def, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hne),
        vertexIncidentTriangles_def, Finset.sum_filter]
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  rcases hnd t ht with ⟨hab, hbc, hac⟩
  have hsub : ({t.1, t.2.1, t.2.2} : Finset V) ⊆ supp :=
    Finset.subset_biUnion_of_mem (fun u : V × V × V ↦ ({u.1, u.2.1, u.2.2} : Finset V)) ht
  have hfilter : supp.filter (fun v ↦ v = t.1 ∨ v = t.2.1 ∨ v = t.2.2) = {t.1, t.2.1, t.2.2} := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun h ↦ h.2, fun h ↦ ⟨hsub ?_, h⟩⟩
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact h
  rw [← Finset.sum_filter, hfilter, Finset.sum_insert (by simp [hab, hac]),
    Finset.sum_insert (by simp [hbc]), Finset.sum_singleton]
  ring

/-- Non-vacuity witness for `vertexSectionalCurvature` and the degree-weighted conservation
identity on the complete graph `⊤ : SimpleGraph (Fin 4)` with equilateral unit triangles. -/
theorem exists_vertexSectionalCurvature_witness :
    ∃ (S : Finset (Fin 4 × Fin 4 × Fin 4)) (κ : Fin 4 × Fin 4 × Fin 4 → ℝ),
      (∀ v : Fin 4, vertexSectionalCurvature κ S v = (Real.pi / 2) ^ 2) ∧
      (∑ v ∈ S.biUnion (fun t ↦ ({t.1, t.2.1, t.2.2} : Finset (Fin 4))),
        ((vertexIncidentTriangles S v).card : ℝ) * vertexSectionalCurvature κ S v =
        3 * ∑ t ∈ S, κ t) := by
  let S : Finset (Fin 4 × Fin 4 × Fin 4) := {(0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3)}
  let κ : Fin 4 × Fin 4 × Fin 4 → ℝ := fun _ ↦ discreteSectionalCurvature 1 1 1
  have hnd : ∀ t ∈ S, t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2 := by decide
  refine ⟨S, κ, fun v ↦ ?_, sum_card_incident_mul_vertexSectionalCurvature κ S hnd⟩
  have hne : (vertexIncidentTriangles S v).Nonempty := by
    fin_cases v
    · exact ⟨(0, 1, 2), by decide⟩
    · exact ⟨(0, 1, 2), by decide⟩
    · exact ⟨(0, 1, 2), by decide⟩
    · exact ⟨(0, 1, 3), by decide⟩
  exact vertexSectionalCurvature_eq_const hne fun t _ ↦ discreteSectionalCurvature_one_one_one

end VertexCurvature

end Papers.arxiv_2212_04406

end
