module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huynh P. N. Le, Thuy T. Le, Loc H. Nguyen,
   "The Carleman convexification method for Hamilton-Jacobi equations on the whole space",
   arXiv:2206.09824, https://arxiv.org/abs/2206.09824, DOI:
   https://doi.org/10.1016/j.camwa.2024.02.021. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2206_09824.Basic
public import Papers.arxiv_2206_09824.SmoothDomainBridge
public import PaperLib.Analysis.Sobolev.HilbertSpace.SupercriticalJet

import Papers.arxiv_2206_09824.LaplacianCarleman
import TauCeti.Analysis.Calculus.Gradient

/-!
# Sobolev $H^p(\Omega)$ Integral Carleman Estimate for the Laplacian

Extends the all-$\beta > 0$ Euclidean Laplacian integral Carleman estimate from
`integral_carleman_laplacian_all_beta` to arbitrary elements of the supercritical Hilbert–Sobolev
space $H^p(\Omega)$ ($p > \lceil d/2 \rceil + 2$, $d \ge 1$) by test-function density
(`denseRange_ofTestFunctionL_of_isBoundedLipschitzDomain`) and compact $C^2(\overline{\Omega})$ jet
embeddings (`valBCFCLM`, `gradBCFCLM`, `laplacianBCFCLM`).

## Main declarations

* `corollary_3_2_sobolev_laplacian`: global integral Carleman estimate for $\Delta$ on
  $H^p(\Omega)$ ($p > \lceil d/2 \rceil + 2$, $d \ge 1$) holding for every $\beta > 0$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2206.09824v1`):
* Section 4: $H^p(\Omega)$ Laplacian Carleman estimate (`main.tex` lines 1263–1272)
  for all $\beta > 1$ (proved here for every $\beta > 0$).

## Formalization Notes

None (uses $\mathbf{x}_0 \notin \overline{\Omega}$; see `README.md#formalization-notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2206_09824

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set Sobolev TauCeti.PDE
  TopologicalSpace Topology
open scoped BoundedContinuousFunction ContDiff Distributions ENNReal InnerProductSpace NNReal
  Topology

section SobolevLaplacian

variable {d : ℕ}

/-- Supercritical order `p > ⌈d/2⌉₊ + 2` implies `2 ≤ p`. -/
theorem sc_hp_two_le {p : ℕ} (hp : Nat.ceil ((d : ℝ) / 2) + 2 < p) : 2 ≤ p :=
  (Sobolev.dim_lt_two_mul_sub_two_of_ceil_div_two_add_two_lt hp).1

/-- Supercritical order `p > ⌈d/2⌉₊ + 2` implies `1 ≤ p`. -/
theorem sc_hp_one_le {p : ℕ} (hp : Nat.ceil ((d : ℝ) / 2) + 2 < p) : 1 ≤ p := by
  have := sc_hp_two_le hp; omega

/-- Supercritical order `p > ⌈d/2⌉₊ + 2` implies `d < 2 * (p - 2)`. -/
theorem sc_hp_d_lt_two_sub_two {p : ℕ} (hp : Nat.ceil ((d : ℝ) / 2) + 2 < p) :
    d < 2 * (p - 2) :=
  (Sobolev.dim_lt_two_mul_sub_two_of_ceil_div_two_add_two_lt hp).2

/-- Supercritical order `p > ⌈d/2⌉₊ + 2` implies `d < 2 * (p - 1)`. -/
theorem sc_hp_d_lt_two_sub_one {p : ℕ} (hp : Nat.ceil ((d : ℝ) / 2) + 2 < p) :
    d < 2 * (p - 1) := by
  have := sc_hp_d_lt_two_sub_two hp; omega

/-- Supercritical order `p > ⌈d/2⌉₊ + 2` implies `d < 2 * p`. -/
theorem sc_hp_d_lt_two {p : ℕ} (hp : Nat.ceil ((d : ℝ) / 2) + 2 < p) :
    d < 2 * p := by
  have := sc_hp_d_lt_two_sub_two hp; omega

private lemma sc_integrable_volume_of_continuousOn_closure
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContinuousOn g (closure Ω)) :
    IntegrableOn g Ω volume :=
  (hg.integrableOn_compact hΩ.isBounded.isCompact_closure).mono_set subset_closure

private lemma sc_continuous_weighted_bcf_integral {p : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∉ closure Ω) (lam β : ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ]
    (hμ_cl : ∀ᵐ x ∂μ, x ∈ closure Ω)
    (hμ_int : ∀ {g : EuclideanSpace ℝ (Fin d) → ℝ},
      ContinuousOn g (closure Ω) → Integrable g μ)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : Sobolev.SobolevHk ⟨Ω, hΩ.isOpen⟩ p →L[ℝ] (closure Ω →ᵇ E))
    (f : Sobolev.SobolevHk ⟨Ω, hΩ.isOpen⟩ p → EuclideanSpace ℝ (Fin d) → E)
    (hf_cont : ∀ w, ContinuousOn (f w) (closure Ω))
    (hf_eq : ∀ w, ∀ x (hx : x ∈ closure Ω), f w x = T w ⟨x, hx⟩) :
    Continuous (fun w ↦ ∫ x, carlemanWeight lam β x₀ x * ‖f w x‖ ^ 2 ∂μ) := by
  have hW_cont : ContinuousOn (carlemanWeight lam β x₀) (closure Ω) := fun x hx ↦
    have hxne : x ≠ x₀ := fun h0 ↦ hx₀ (h0 ▸ hx)
    (contDiffAt_carlemanWeight lam β hxne).continuousAt.continuousWithinAt
  obtain ⟨MW_raw, hMW_raw⟩ := hΩ.isBounded.isCompact_closure.exists_bound_of_continuousOn hW_cont
  let MW := max MW_raw 1
  have h_diff_sq_bound : ∀ a b : E, |‖a‖ ^ 2 - ‖b‖ ^ 2| ≤ (‖a - b‖ + 2 * ‖b‖) * ‖a - b‖ :=
    fun a b ↦ by
      have h1 : ‖a‖ ≤ ‖a - b‖ + ‖b‖ := by simpa using norm_add_le (a - b) b
      have h2 : ‖b‖ ≤ ‖a - b‖ + ‖a‖ := by
        have := norm_add_le (b - a) a; rwa [sub_add_cancel, norm_sub_rev] at this
      have habs : |‖a‖ - ‖b‖| ≤ ‖a - b‖ := abs_le.mpr ⟨by linarith, by linarith⟩
      have hid : ‖a‖ ^ 2 - ‖b‖ ^ 2 = (‖a‖ + ‖b‖) * (‖a‖ - ‖b‖) := by ring
      rw [hid, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖a‖ + ‖b‖)]
      exact mul_le_mul (by linarith) habs (abs_nonneg _) (by positivity)
  rw [continuous_iff_continuousAt]
  intro w
  rw [Metric.continuousAt_iff]
  intro ε hε
  let K := MW * (1 + 2 * ‖T w‖ + ‖T‖) * μ.real univ + 1
  refine ⟨min 1 (ε / (K * (‖T‖ + 1))), by positivity, fun {w'} hw' ↦ ?_⟩
  have hw'1 : dist w' w < 1 := lt_of_lt_of_le hw' (min_le_left _ _)
  have hw'2 : dist w' w < ε / (K * (‖T‖ + 1)) := lt_of_lt_of_le hw' (min_le_right _ _)
  have hdiff_norm : ‖T w' - T w‖ ≤ ‖T‖ * dist w' w := by
    rw [← map_sub, dist_eq_norm]; exact ContinuousLinearMap.le_opNorm _ _
  have hdiff_le1 : ‖T w' - T w‖ ≤ ‖T‖ + 1 := by
    have : ‖T‖ * dist w' w ≤ ‖T‖ * 1 := mul_le_mul_of_nonneg_left hw'1.le (norm_nonneg _)
    linarith
  have hint1 : Integrable (fun x ↦ carlemanWeight lam β x₀ x * ‖f w' x‖ ^ 2) μ :=
    hμ_int (hW_cont.mul ((hf_cont w').norm.pow 2))
  have hint2 : Integrable (fun x ↦ carlemanWeight lam β x₀ x * ‖f w x‖ ^ 2) μ :=
    hμ_int (hW_cont.mul ((hf_cont w).norm.pow 2))
  rw [dist_eq_norm, ← integral_sub hint1 hint2]
  refine (norm_integral_le_integral_norm _).trans_lt ?_
  have hbound :
      (∫ x, ‖carlemanWeight lam β x₀ x * ‖f w' x‖ ^ 2 -
        carlemanWeight lam β x₀ x * ‖f w x‖ ^ 2‖ ∂μ) ≤
      ∫ _x, (MW * (1 + 2 * ‖T w‖ + ‖T‖) * ‖T w' - T w‖) ∂μ := by
    refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (integrable_const _) ?_
    filter_upwards [hμ_cl] with x hx
    rw [hf_eq w' x hx, hf_eq w x hx, ← mul_sub, Real.norm_eq_abs, abs_mul,
      abs_of_pos (carlemanWeight_pos lam β x₀ x)]
    have hW_le : carlemanWeight lam β x₀ x ≤ MW :=
      ((le_abs_self _).trans (Real.norm_eq_abs _ ▸ hMW_raw x hx)).trans (le_max_left _ _)
    have hd_pt : ‖T w' ⟨x, hx⟩ - T w ⟨x, hx⟩‖ ≤ ‖T w' - T w‖ :=
      (T w' - T w).norm_coe_le_norm ⟨x, hx⟩
    have hb_pt : ‖T w ⟨x, hx⟩‖ ≤ ‖T w‖ := (T w).norm_coe_le_norm ⟨x, hx⟩
    have hsq2 : |‖T w' ⟨x, hx⟩‖ ^ 2 - ‖T w ⟨x, hx⟩‖ ^ 2| ≤
        (1 + 2 * ‖T w‖ + ‖T‖) * ‖T w' - T w‖ := by
      calc |‖T w' ⟨x, hx⟩‖ ^ 2 - ‖T w ⟨x, hx⟩‖ ^ 2|
          ≤ (‖T w' ⟨x, hx⟩ - T w ⟨x, hx⟩‖ + 2 * ‖T w ⟨x, hx⟩‖) *
              ‖T w' ⟨x, hx⟩ - T w ⟨x, hx⟩‖ := h_diff_sq_bound _ _
        _ ≤ (‖T w' - T w‖ + 2 * ‖T w‖) * ‖T w' - T w‖ :=
            mul_le_mul (by linarith) hd_pt (norm_nonneg _) (by positivity)
        _ ≤ (1 + 2 * ‖T w‖ + ‖T‖) * ‖T w' - T w‖ :=
            mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    calc carlemanWeight lam β x₀ x * |‖T w' ⟨x, hx⟩‖ ^ 2 - ‖T w ⟨x, hx⟩‖ ^ 2|
        ≤ MW * ((1 + 2 * ‖T w‖ + ‖T‖) * ‖T w' - T w‖) :=
          mul_le_mul hW_le hsq2 (abs_nonneg _) (by positivity)
      _ = _ := by ring
  refine hbound.trans_lt ?_
  rw [integral_const, smul_eq_mul]
  have hK_ne : K ≠ 0 := by positivity
  have hT1_ne : ‖T‖ + 1 ≠ 0 := by positivity
  calc μ.real univ * (MW * (1 + 2 * ‖T w‖ + ‖T‖) * ‖T w' - T w‖)
      ≤ K * (‖T‖ * dist w' w) := by
        have h1 : μ.real univ * (MW * (1 + 2 * ‖T w‖ + ‖T‖)) ≤ K := by dsimp only [K]; linarith
        calc μ.real univ * (MW * (1 + 2 * ‖T w‖ + ‖T‖) * ‖T w' - T w‖)
            = (μ.real univ * (MW * (1 + 2 * ‖T w‖ + ‖T‖))) * ‖T w' - T w‖ := by ring
          _ ≤ K * (‖T‖ * dist w' w) := mul_le_mul h1 hdiff_norm (norm_nonneg _) (by positivity)
    _ ≤ K * ((‖T‖ + 1) * dist w' w) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (by linarith) dist_nonneg) (by positivity)
    _ < K * ((‖T‖ + 1) * (ε / (K * (‖T‖ + 1)))) :=
        mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hw'2 (by positivity)) (by positivity)
    _ = ε := by field_simp [hK_ne, hT1_ne]

private lemma sc_weighted_sum_integral_eq
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∉ closure Ω)
    (lam β : ℝ) (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (hμ_int : ∀ {g : EuclideanSpace ℝ (Fin d) → ℝ},
      ContinuousOn g (closure Ω) → Integrable g μ)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu : ContinuousOn u (closure Ω)) (hg : ContinuousOn g (closure Ω)) :
    (∫ x, carlemanWeight lam β x₀ x * (lam ^ 3 * |u x| ^ 2 + lam * ‖g x‖ ^ 2) ∂μ) =
      lam ^ 3 * (∫ x, carlemanWeight lam β x₀ x * ‖u x‖ ^ 2 ∂μ) +
        lam * (∫ x, carlemanWeight lam β x₀ x * ‖g x‖ ^ 2 ∂μ) := by
  have hW_cont : ContinuousOn (carlemanWeight lam β x₀) (closure Ω) := fun x hx ↦
    have hxne : x ≠ x₀ := fun h0 ↦ hx₀ (h0 ▸ hx)
    (contDiffAt_carlemanWeight lam β hxne).continuousAt.continuousWithinAt
  have hi1 : Integrable (fun x ↦ carlemanWeight lam β x₀ x * (lam ^ 3 * |u x| ^ 2)) μ :=
    hμ_int (hW_cont.mul (continuousOn_const.mul (hu.abs.pow 2)))
  have hi2 : Integrable (fun x ↦ carlemanWeight lam β x₀ x * (lam * ‖g x‖ ^ 2)) μ :=
    hμ_int (hW_cont.mul (continuousOn_const.mul (hg.norm.pow 2)))
  have hfn : (fun x ↦ carlemanWeight lam β x₀ x * (lam ^ 3 * |u x| ^ 2 + lam * ‖g x‖ ^ 2)) =
      fun x ↦ carlemanWeight lam β x₀ x * (lam ^ 3 * |u x| ^ 2) +
        carlemanWeight lam β x₀ x * (lam * ‖g x‖ ^ 2) := by
    ext x; ring
  rw [hfn, integral_add hi1 hi2]
  congr 1
  · rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      dsimp only; rw [Real.norm_eq_abs]; ring)
  · rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by ring)

/-- Sobolev $H^p(\Omega)$ integral Carleman estimate for the Laplacian $\Delta$ on a smooth
bounded domain $\Omega \subset \mathbb{R}^d$ ($d \ge 1$, $p > \lceil d/2 \rceil + 2$), holding
for **every** $\beta > 0$ via test-function density and compact $C^2(\overline{\Omega})$ jet
embeddings (`valBCFCLM`, `gradBCFCLM`, `laplacianBCFCLM`). -/
theorem corollary_3_2_sobolev_laplacian (hd : 1 ≤ d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) (hΩ_ne : Ω.Nonempty)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∉ closure Ω) :
    (let hΩ_lip := isBoundedLipschitzDomain_of_isSmoothBoundedDomain hd hΩ;
    ∀ {β : ℝ}, 0 < β →
      ∃ lam₀ > 0, ∃ C_vol > 0, ∃ C_bdry > 0,
      ∀ {lam : ℝ}, lam₀ ≤ lam →
      ∀ {p : ℕ} (hp : Nat.ceil ((d : ℝ) / 2) + 2 < p),
      ∀ h : Sobolev.SobolevHk ⟨Ω, hΩ.isOpen⟩ p,
      ∫ x in Ω, carlemanWeight lam β x₀ x *
          |Sobolev.SobolevHk.laplacianOnClosure (sc_hp_two_le hp) (sc_hp_d_lt_two_sub_two hp)
            hΩ_lip h x| ^ 2 ≥
        C_vol * (∫ x in Ω, carlemanWeight lam β x₀ x *
          (lam ^ 3 * |Sobolev.SobolevHk.evalOnClosure (sc_hp_d_lt_two hp) hΩ_lip h x| ^ 2 +
            lam * ‖Sobolev.SobolevHk.gradOnClosure (sc_hp_one_le hp) (sc_hp_d_lt_two_sub_one hp)
              hΩ_lip h x‖ ^ 2)) -
        C_bdry * (∫ x, carlemanWeight lam β x₀ x *
          (lam ^ 3 * |Sobolev.SobolevHk.evalOnClosure (sc_hp_d_lt_two hp) hΩ_lip h x| ^ 2 +
            lam * ‖Sobolev.SobolevHk.gradOnClosure (sc_hp_one_le hp) (sc_hp_d_lt_two_sub_one hp)
              hΩ_lip h x‖ ^ 2) ∂(TauCeti.PDE.surfaceMeasure Ω))) := by
  intro hΩ_lip β hβ
  obtain ⟨lam₀, hlam₀, C_vol, hC_vol, C_bdry, hC_bdry, hint⟩ :=
    integral_carleman_laplacian_all_beta hd hΩ hΩ_ne hx₀ (β := β) hβ
  refine ⟨lam₀, hlam₀, C_vol, hC_vol, C_bdry, hC_bdry, fun {lam} hlam {p} hp h ↦ ?_⟩
  let Ωo : Opens (EuclideanSpace ℝ (Fin d)) := ⟨Ω, hΩ.isOpen⟩
  have hdense := SobolevHk.denseRange_ofTestFunctionL_of_isBoundedLipschitzDomain
    (Ω := Ωo) hΩ_lip p
  obtain ⟨s, hs_mem, hs_tendsto⟩ := mem_closure_iff_seq_limit.mp (hdense h)
  choose φ hφ_eq using hs_mem
  have hφ_tendsto :
      Tendsto (fun n ↦ SobolevHk.ofTestFunctionL (Ω := Ωo) (k := p) (φ n)) atTop (𝓝 h) := by
    simpa only [hφ_eq] using hs_tendsto
  let T_val := SobolevHk.valBCFCLM (Ω := Ωo) (sc_hp_d_lt_two hp) hΩ_lip
  let T_grad :=
    SobolevHk.gradBCFCLM (Ω := Ωo) (sc_hp_one_le hp) (sc_hp_d_lt_two_sub_one hp) hΩ_lip
  let T_lap :=
    SobolevHk.laplacianBCFCLM (Ω := Ωo) (sc_hp_two_le hp) (sc_hp_d_lt_two_sub_two hp) hΩ_lip
  have _ : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by simpa using hΩ.isBounded.measure_lt_top⟩
  have _ : IsFiniteMeasure (TauCeti.PDE.surfaceMeasure Ω) :=
    isFiniteMeasure_surfaceMeasure_of_one_le hd hΩ
  have hvol_cl : ∀ᵐ x ∂(volume.restrict Ω), x ∈ closure Ω :=
    (ae_restrict_mem hΩ.isOpen.measurableSet).mono fun _ hx ↦ subset_closure hx
  have hsurf_cl : ∀ᵐ x ∂(TauCeti.PDE.surfaceMeasure Ω), x ∈ closure Ω :=
    (TauCeti.PDE.ae_surfaceMeasure_frontier Ω).mono fun _ hx ↦ frontier_subset_closure hx
  have hvol_int : ∀ {g : EuclideanSpace ℝ (Fin d) → ℝ},
      ContinuousOn g (closure Ω) → Integrable g (volume.restrict Ω) := fun hg ↦
    sc_integrable_volume_of_continuousOn_closure hΩ hg
  have hsurf_int : ∀ {g : EuclideanSpace ℝ (Fin d) → ℝ},
      ContinuousOn g (closure Ω) → Integrable g (TauCeti.PDE.surfaceMeasure Ω) := fun hg ↦
    integrable_surface_of_continuousOn_closure_of_one_le hd hΩ hg
  let lhsFn : SobolevHk Ωo p → ℝ := fun w ↦
    ∫ x in Ω, carlemanWeight lam β x₀ x *
      ‖SobolevHk.laplacianOnClosure (sc_hp_two_le hp) (sc_hp_d_lt_two_sub_two hp) hΩ_lip w x‖ ^ 2
  let volFn : SobolevHk Ωo p → ℝ := fun w ↦
    lam ^ 3 * (∫ x in Ω, carlemanWeight lam β x₀ x *
      ‖SobolevHk.evalOnClosure (sc_hp_d_lt_two hp) hΩ_lip w x‖ ^ 2) +
    lam * (∫ x in Ω, carlemanWeight lam β x₀ x *
      ‖SobolevHk.gradOnClosure (sc_hp_one_le hp) (sc_hp_d_lt_two_sub_one hp) hΩ_lip w x‖ ^ 2)
  let surfFn : SobolevHk Ωo p → ℝ := fun w ↦
    lam ^ 3 * (∫ x, carlemanWeight lam β x₀ x *
      ‖SobolevHk.evalOnClosure (sc_hp_d_lt_two hp) hΩ_lip w x‖ ^ 2
      ∂(TauCeti.PDE.surfaceMeasure Ω)) +
    lam * (∫ x, carlemanWeight lam β x₀ x *
      ‖SobolevHk.gradOnClosure (sc_hp_one_le hp) (sc_hp_d_lt_two_sub_one hp) hΩ_lip w x‖ ^ 2
      ∂(TauCeti.PDE.surfaceMeasure Ω))
  have hlhs_cont : Continuous lhsFn :=
    sc_continuous_weighted_bcf_integral hΩ hx₀ lam β (volume.restrict Ω) hvol_cl hvol_int T_lap
      (fun w ↦ SobolevHk.laplacianOnClosure (sc_hp_two_le hp) (sc_hp_d_lt_two_sub_two hp)
        hΩ_lip w)
      (fun w ↦ SobolevHk.continuousOn_laplacianOnClosure _ _ _ w)
      (fun w x hx ↦ SobolevHk.laplacianOnClosure_eq_of_mem_closure _ _ _ w hx)
  have hvol_cont : Continuous volFn :=
    (continuous_const.mul (sc_continuous_weighted_bcf_integral hΩ hx₀ lam β (volume.restrict Ω)
      hvol_cl hvol_int T_val
      (fun w ↦ SobolevHk.evalOnClosure (sc_hp_d_lt_two hp) hΩ_lip w)
      (fun w ↦ SobolevHk.continuousOn_evalOnClosure _ _ w)
      (fun w x hx ↦ SobolevHk.evalOnClosure_eq_of_mem_closure _ _ w hx))).add
      (continuous_const.mul (sc_continuous_weighted_bcf_integral hΩ hx₀ lam β (volume.restrict Ω)
        hvol_cl hvol_int T_grad
        (fun w ↦ SobolevHk.gradOnClosure (sc_hp_one_le hp) (sc_hp_d_lt_two_sub_one hp)
          hΩ_lip w)
        (fun w ↦ SobolevHk.continuousOn_gradOnClosure _ _ _ w)
        (fun w x hx ↦ SobolevHk.gradOnClosure_eq_of_mem_closure _ _ _ w hx)))
  have hsurf_cont : Continuous surfFn :=
    (continuous_const.mul (sc_continuous_weighted_bcf_integral hΩ hx₀ lam β
      (TauCeti.PDE.surfaceMeasure Ω) hsurf_cl hsurf_int T_val
      (fun w ↦ SobolevHk.evalOnClosure (sc_hp_d_lt_two hp) hΩ_lip w)
      (fun w ↦ SobolevHk.continuousOn_evalOnClosure _ _ w)
      (fun w x hx ↦ SobolevHk.evalOnClosure_eq_of_mem_closure _ _ w hx))).add
      (continuous_const.mul (sc_continuous_weighted_bcf_integral hΩ hx₀ lam β
        (TauCeti.PDE.surfaceMeasure Ω) hsurf_cl hsurf_int T_grad
        (fun w ↦ SobolevHk.gradOnClosure (sc_hp_one_le hp) (sc_hp_d_lt_two_sub_one hp)
          hΩ_lip w)
        (fun w ↦ SobolevHk.continuousOn_gradOnClosure _ _ _ w)
        (fun w x hx ↦ SobolevHk.gradOnClosure_eq_of_mem_closure _ _ _ w hx)))
  have hseq_ineq : ∀ n,
      C_vol * volFn (SobolevHk.ofTestFunctionL (φ n)) -
        C_bdry * surfFn (SobolevHk.ofTestFunctionL (φ n)) ≤
      lhsFn (SobolevHk.ofTestFunctionL (φ n)) := by
    intro n
    let wn := SobolevHk.ofTestFunctionL (Ω := Ωo) (k := p) (φ n)
    have hφ_cd : ContDiff ℝ 2 (φ n : EuclideanSpace ℝ (Fin d) → ℝ) :=
      (φ n).contDiff.of_le (by decide)
    have hgrad_cont : Continuous (gradient (φ n : _ → ℝ)) :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
        (hφ_cd.continuous_fderiv (by decide))
    have hcar := hint hlam hφ_cd
    have hlhs_eq : lhsFn wn =
        ∫ x in Ω, carlemanWeight lam β x₀ x * |Laplacian.laplacian (φ n : _ → ℝ) x| ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem hΩ.isOpen.measurableSet] with x hxΩ
      have hx := subset_closure hxΩ
      rw [SobolevHk.laplacianOnClosure_eq_of_mem_closure _ _ _ wn hx,
        SobolevHk.laplacianBCFCLM_ofTestFunctionL _ _ _ (φ n) ⟨x, hx⟩, Real.norm_eq_abs]
    have hvol_eq : volFn wn =
        ∫ x in Ω, carlemanWeight lam β x₀ x *
          (lam ^ 3 * |(φ n : _ → ℝ) x| ^ 2 + lam * ‖gradient (φ n : _ → ℝ) x‖ ^ 2) := by
      rw [sc_weighted_sum_integral_eq hx₀ lam β (volume.restrict Ω) hvol_int
        hφ_cd.continuous.continuousOn hgrad_cont.continuousOn]
      dsimp only [volFn]
      congr 2
      · refine integral_congr_ae ?_
        filter_upwards [ae_restrict_mem hΩ.isOpen.measurableSet] with x hxΩ
        have hx := subset_closure hxΩ
        rw [SobolevHk.evalOnClosure_eq_of_mem_closure _ _ wn hx,
          SobolevHk.valBCFCLM_ofTestFunctionL _ _ (φ n) ⟨x, hx⟩]
      · refine integral_congr_ae ?_
        filter_upwards [ae_restrict_mem hΩ.isOpen.measurableSet] with x hxΩ
        have hx := subset_closure hxΩ
        rw [SobolevHk.gradOnClosure_eq_of_mem_closure _ _ _ wn hx,
          SobolevHk.gradBCFCLM_ofTestFunctionL _ _ _ (φ n) ⟨x, hx⟩]
    have hsurf_eq : surfFn wn =
        ∫ x, carlemanWeight lam β x₀ x *
          (lam ^ 3 * |(φ n : _ → ℝ) x| ^ 2 + lam * ‖gradient (φ n : _ → ℝ) x‖ ^ 2)
          ∂(TauCeti.PDE.surfaceMeasure Ω) := by
      rw [sc_weighted_sum_integral_eq hx₀ lam β (TauCeti.PDE.surfaceMeasure Ω) hsurf_int
        hφ_cd.continuous.continuousOn hgrad_cont.continuousOn]
      dsimp only [surfFn]
      congr 2
      · refine integral_congr_ae ?_
        filter_upwards [TauCeti.PDE.ae_surfaceMeasure_frontier Ω] with x hxF
        have hx := frontier_subset_closure hxF
        rw [SobolevHk.evalOnClosure_eq_of_mem_closure _ _ wn hx,
          SobolevHk.valBCFCLM_ofTestFunctionL _ _ (φ n) ⟨x, hx⟩]
      · refine integral_congr_ae ?_
        filter_upwards [TauCeti.PDE.ae_surfaceMeasure_frontier Ω] with x hxF
        have hx := frontier_subset_closure hxF
        rw [SobolevHk.gradOnClosure_eq_of_mem_closure _ _ _ wn hx,
          SobolevHk.gradBCFCLM_ofTestFunctionL _ _ _ (φ n) ⟨x, hx⟩]
    rw [hlhs_eq, hvol_eq, hsurf_eq]
    exact hcar
  have hlim_ineq : C_vol * volFn h - C_bdry * surfFn h ≤ lhsFn h :=
    le_of_tendsto_of_tendsto'
      (((continuous_const.mul hvol_cont).sub
        (continuous_const.mul hsurf_cont)).continuousAt.tendsto.comp hφ_tendsto)
      (hlhs_cont.continuousAt.tendsto.comp hφ_tendsto)
      hseq_ineq
  have hvol_h : volFn h =
      ∫ x in Ω, carlemanWeight lam β x₀ x *
        (lam ^ 3 * |SobolevHk.evalOnClosure (sc_hp_d_lt_two hp) hΩ_lip h x| ^ 2 +
          lam * ‖SobolevHk.gradOnClosure (sc_hp_one_le hp) (sc_hp_d_lt_two_sub_one hp)
            hΩ_lip h x‖ ^ 2) :=
    (sc_weighted_sum_integral_eq hx₀ lam β (volume.restrict Ω) hvol_int
      (SobolevHk.continuousOn_evalOnClosure _ _ h)
      (SobolevHk.continuousOn_gradOnClosure _ _ _ h)).symm
  have hsurf_h : surfFn h =
      ∫ x, carlemanWeight lam β x₀ x *
        (lam ^ 3 * |SobolevHk.evalOnClosure (sc_hp_d_lt_two hp) hΩ_lip h x| ^ 2 +
          lam * ‖SobolevHk.gradOnClosure (sc_hp_one_le hp) (sc_hp_d_lt_two_sub_one hp)
            hΩ_lip h x‖ ^ 2) ∂(TauCeti.PDE.surfaceMeasure Ω) :=
    (sc_weighted_sum_integral_eq hx₀ lam β (TauCeti.PDE.surfaceMeasure Ω) hsurf_int
      (SobolevHk.continuousOn_evalOnClosure _ _ h)
      (SobolevHk.continuousOn_gradOnClosure _ _ _ h)).symm
  have hlhs_h : lhsFn h =
      ∫ x in Ω, carlemanWeight lam β x₀ x *
        |SobolevHk.laplacianOnClosure (sc_hp_two_le hp) (sc_hp_d_lt_two_sub_two hp)
          hΩ_lip h x| ^ 2 := by
    dsimp only [lhsFn]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp only; rw [Real.norm_eq_abs])
  rw [ge_iff_le, ← hlhs_h, ← hvol_h, ← hsurf_h]
  exact hlim_ineq

end SobolevLaplacian

end Papers.arxiv_2206_09824
