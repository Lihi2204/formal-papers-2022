module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gernot Akemann, Sung-Soo Byun, Markus Ebke,
   "Universality of the Number Variance in Rotational Invariant Two-Dimensional Coulomb Gases",
   arXiv:2206.08815, https://arxiv.org/abs/2206.08815, DOI:
   https://doi.org/10.1007/s10955-022-03005-2. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_08815.Ensembles
public import Papers.arxiv_2206_08815.SpecialAsymptotics

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Suitable Radial Potentials, Logarithmic Convexity, and Macroscopic Mean

This module formalizes under standard Lean axioms the radial Laplacian, the suitability class
for rotationally invariant external potentials, the logarithmic change of variables and
convexity/tail bounds for truncated planar moments, and the macroscopic expected-count limit
for two-dimensional complex ($\beta = 2$) and symplectic ($\beta = 4$) Coulomb gases:

- The radial Laplacian $\Delta Q(z) = \frac{1}{4}(g''(r) + g'(r)/r)$, the radial derivative
  identity $(r g'(r))' = 4 r \Delta Q(z)$, and the suitability predicate `IsSuitablePotential`
  for $N$-dependent extended-real radial potentials $g_N : \mathbb{R} \to \overline{\mathbb{R}}$
  converging to a limiting profile $g : \mathbb{R} \to \mathbb{R}$;
- Stationary potential constructor `IsSuitablePotential.of_stationary`, suitability of the
  Gaussian Ginibre potential `ginibrePotential`, and automatic positivity, strict monotonicity,
  and moment-finiteness (`HasFiniteMoments`) consequences of `IsSuitablePotential`;
- Unified finite-$N$ truncated-moment sums `momentMeanSum` and `momentVarianceSum` for symmetry
  index $d \in \{1, 2\}$ ($\beta = 2d$), logarithmic-coordinate integral representations,
  quadratic Taylor bounds, exponential tail bounds, and the macroscopic expected-count limit
  `tendsto_momentMeanSum_div_natCast`.

## Main declarations

- `Papers.arxiv_2206_08815.radialLaplacian`,
  `Papers.arxiv_2206_08815.hasDerivAt_mul_deriv_eq_radialLaplacian`
- `Papers.arxiv_2206_08815.IsSuitablePotential`,
  `Papers.arxiv_2206_08815.isSuitablePotential_iff`,
  `Papers.arxiv_2206_08815.IsSuitablePotential.of_stationary`
- `Papers.arxiv_2206_08815.ginibreRadialProfile`,
  `Papers.arxiv_2206_08815.ginibrePotential`,
  `Papers.arxiv_2206_08815.radialLaplacian_ginibreRadialProfile`,
  `Papers.arxiv_2206_08815.isSuitablePotential_ginibre`
- `Papers.arxiv_2206_08815.IsSuitablePotential.beta_pos`,
  `Papers.arxiv_2206_08815.IsSuitablePotential.radialLaplacian_pos`,
  `Papers.arxiv_2206_08815.IsSuitablePotential.mul_deriv_pos`,
  `Papers.arxiv_2206_08815.IsSuitablePotential.mul_deriv_lt_beta`,
  `Papers.arxiv_2206_08815.IsSuitablePotential.hasFiniteMoments`
- `Papers.arxiv_2206_08815.momentMeanSum`,
  `Papers.arxiv_2206_08815.momentVarianceSum`,
  `Papers.arxiv_2206_08815.tendsto_momentMeanSum_div_natCast`

## Source correspondence

- `ABEv2.tex`, Definition 1.1 (`\label{Qsuit}`, lines 341–365),
  Proposition 1.1 (`\label{Prop_VN rep}`, lines 401–413), Corollary 1.3 (`\label{Cor_in prob conv}`,
  lines 458–465), and Section 4.1 (lines 1451–1590).

## Formalization Notes

- Definition 1.1 (`\label{Qsuit}`, lines 341–353 of `arXiv:2206.08815v2`) states $g_N \in
  C^2(0, 1]$ without specifying the rate at which $g_N$ approaches its limiting profile $g$,
  whereas the edge saddle-point expansion in Section 4.1 (lines 1515–1568) evaluates $g'_N$ and
  $g''_N$ on a neighborhood extending past $r = 1$ and requires $g'_N - g' = o(N^{-1/2})$ and
  $g''_N \to g''$ locally uniformly so that the saddle-point location does not shift at scale
  $N^{-1/2}$; `IsSuitablePotential` incorporates an active open domain $(0, R_{\max})$ with
  $1 < R_{\max} \le \infty$ together with these uniform compact-subset convergence conditions,
  which hold for all suitable model potentials in the paper.
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory Set
open scoped ContDiff Nat Real Topology ENNReal

namespace Papers.arxiv_2206_08815

/-! ### 1. Radial Laplacian, suitability predicate, and Ginibre benchmark -/

/-- Radial planar Laplacian $\frac{1}{4}(f''(r) + f'(r)/r)$ corresponding to
$\Delta = \partial \bar{\partial} = \frac{1}{4}(\partial_r^2 + \frac{1}{r}\partial_r)$ on a
radially symmetric profile $Q(z) = f(|z|)$. -/
def radialLaplacian (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  (deriv (deriv f) r + deriv f r / r) / 4

theorem radialLaplacian_def (f : ℝ → ℝ) (r : ℝ) :
    radialLaplacian f r = (deriv (deriv f) r + deriv f r / r) / 4 := by rfl

/-- Radial derivative identity $(u f'(u))'|_{u = r} = 4 r \Delta Q(r)$ for a $C^2$ profile $f$
away from the origin. -/
theorem hasDerivAt_mul_deriv_eq_radialLaplacian {f : ℝ → ℝ} {r : ℝ}
    (hf : ContDiffAt ℝ 2 f r) (hr : r ≠ 0) :
    HasDerivAt (fun u ↦ u * deriv f u) (4 * r * radialLaplacian f r) r := by
  have hd2 : HasDerivAt (deriv f) (deriv (deriv f) r) r :=
    ((hf.derivWithin (m := 1) (by decide)).differentiableAt (by decide)).hasDerivAt
  refine ((hasDerivAt_id r).mul hd2).congr_deriv ?_
  simp only [id_eq, radialLaplacian_def]; field_simp [hr]; ring

/-- Suitability conditions on an $N$-dependent radial potential $g_N : \mathbb{R} \to
\overline{\mathbb{R}}$ with limiting profile $g_{\mathrm{lim}} : \mathbb{R} \to \mathbb{R}$ at
inverse temperature $\beta$, normalized so that the equilibrium droplet is the unit disc. -/
def IsSuitablePotential (β : ℝ) (gseq : ℕ → ℝ → EReal) (gLim : ℝ → ℝ) : Prop :=
  ∃ (R_max : EReal) (fseq : ℕ → ℝ → ℝ),
    (1 : EReal) < R_max ∧
    let D : Set ℝ := {r : ℝ | 0 < r ∧ (r : EReal) < R_max}
    (∀ N ≥ 1, Measurable (gseq N)) ∧
    (∀ N ≥ 1, ∀ r ∈ D, gseq N r = (fseq N r : EReal)) ∧
    (∀ N ≥ 1, ∀ r : ℝ, 0 < r → R_max ≤ (r : EReal) → gseq N r = ⊤) ∧
    (R_max = ⊤ → ∀ N ≥ 1, Tendsto (fun r : ℝ ↦ fseq N r / Real.log r) atTop atTop) ∧
    (∀ N ≥ 1, IntegrableOn (fun r : ℝ ↦ r * radialWeight N (gseq N) r) (Set.Ioo 0 1) volume) ∧
    (ContDiffOn ℝ 2 gLim D ∧ ∀ N ≥ 1, ContDiffOn ℝ 2 (fseq N) D) ∧
    (∀ r ∈ D, 0 < radialLaplacian gLim r) ∧
    (∀ N ≥ 1, ∀ r ∈ D, 0 < radialLaplacian (fseq N) r) ∧
    (Tendsto (fun r : ℝ ↦ r * deriv gLim r) (𝓝[>] 0) (𝓝 0) ∧ deriv gLim 1 = β) ∧
    (∀ r₁ r₂ : ℝ, 0 < r₁ → r₁ ≤ r₂ → (r₂ : EReal) < R_max →
      TendstoUniformlyOn
        (fun (N : ℕ) (r : ℝ) ↦ Real.sqrt (N : ℝ) * (deriv (fseq N) r - deriv gLim r))
        0 atTop (Set.Icc r₁ r₂) ∧
      TendstoUniformlyOn (fun (N : ℕ) (r : ℝ) ↦ deriv (deriv (fseq N)) r) (deriv (deriv gLim))
        atTop (Set.Icc r₁ r₂))

theorem isSuitablePotential_iff (β : ℝ) (gseq : ℕ → ℝ → EReal) (gLim : ℝ → ℝ) :
    IsSuitablePotential β gseq gLim ↔
      ∃ (R_max : EReal) (fseq : ℕ → ℝ → ℝ),
        (1 : EReal) < R_max ∧
        let D : Set ℝ := {r : ℝ | 0 < r ∧ (r : EReal) < R_max}
        (∀ N ≥ 1, Measurable (gseq N)) ∧
        (∀ N ≥ 1, ∀ r ∈ D, gseq N r = (fseq N r : EReal)) ∧
        (∀ N ≥ 1, ∀ r : ℝ, 0 < r → R_max ≤ (r : EReal) → gseq N r = ⊤) ∧
        (R_max = ⊤ → ∀ N ≥ 1, Tendsto (fun r : ℝ ↦ fseq N r / Real.log r) atTop atTop) ∧
        (∀ N ≥ 1,
          IntegrableOn (fun r : ℝ ↦ r * radialWeight N (gseq N) r) (Set.Ioo 0 1) volume) ∧
        (ContDiffOn ℝ 2 gLim D ∧ ∀ N ≥ 1, ContDiffOn ℝ 2 (fseq N) D) ∧
        (∀ r ∈ D, 0 < radialLaplacian gLim r) ∧
        (∀ N ≥ 1, ∀ r ∈ D, 0 < radialLaplacian (fseq N) r) ∧
        (Tendsto (fun r : ℝ ↦ r * deriv gLim r) (𝓝[>] 0) (𝓝 0) ∧ deriv gLim 1 = β) ∧
        (∀ r₁ r₂ : ℝ, 0 < r₁ → r₁ ≤ r₂ → (r₂ : EReal) < R_max →
          TendstoUniformlyOn
            (fun (N : ℕ) (r : ℝ) ↦ Real.sqrt (N : ℝ) * (deriv (fseq N) r - deriv gLim r))
            0 atTop (Set.Icc r₁ r₂) ∧
          TendstoUniformlyOn (fun (N : ℕ) (r : ℝ) ↦ deriv (deriv (fseq N)) r)
            (deriv (deriv gLim)) atTop (Set.Icc r₁ r₂)) := by rfl

/-- Constructor for `IsSuitablePotential` when the radial potential is independent of $N$
(`gseq = fun _ ↦ g`). -/
theorem IsSuitablePotential.of_stationary {β : ℝ} {g : ℝ → EReal} {gLim : ℝ → ℝ}
    (R_max : EReal) (hR : (1 : EReal) < R_max) (hmeas : Measurable g)
    (hcoe : ∀ r : ℝ, 0 < r → (r : EReal) < R_max → g r = (gLim r : EReal))
    (htop : ∀ r : ℝ, 0 < r → R_max ≤ (r : EReal) → g r = ⊤)
    (hgrowth : R_max = ⊤ → Tendsto (fun r : ℝ ↦ gLim r / Real.log r) atTop atTop)
    (hint : ∀ N ≥ 1, IntegrableOn (fun r : ℝ ↦ r * radialWeight N g r) (Set.Ioo 0 1) volume)
    (hc2 : ContDiffOn ℝ 2 gLim {r : ℝ | 0 < r ∧ (r : EReal) < R_max})
    (hlap : ∀ r : ℝ, 0 < r → (r : EReal) < R_max → 0 < radialLaplacian gLim r)
    (hzero : Tendsto (fun r : ℝ ↦ r * deriv gLim r) (𝓝[>] 0) (𝓝 0))
    (hone : deriv gLim 1 = β) :
    IsSuitablePotential β (fun _ ↦ g) gLim :=
  ⟨R_max, fun _ ↦ gLim, hR, fun _ _ ↦ hmeas, fun _ _ r hr ↦ hcoe r hr.1 hr.2,
    fun _ _ r hr hge ↦ htop r hr hge, fun htopR _ _ ↦ hgrowth htopR, hint,
    ⟨hc2, fun _ _ ↦ hc2⟩, fun r hr ↦ hlap r hr.1 hr.2, fun _ _ r hr ↦ hlap r hr.1 hr.2,
    ⟨hzero, hone⟩, fun _ _ _ _ _ ↦
      ⟨Metric.tendstoUniformlyOn_iff.mpr fun _ hε ↦ Eventually.of_forall fun _ _ _ ↦ by
          simpa using hε,
       Metric.tendstoUniformlyOn_iff.mpr fun _ hε ↦ Eventually.of_forall fun _ _ _ ↦ by
          simpa using hε⟩⟩

/-- Real-valued radial profile $g_{\mathrm{Gin}}(r) = \frac{\beta}{2} r^2$ of the Ginibre
ensemble. -/
def ginibreRadialProfile (β : ℝ) (r : ℝ) : ℝ := β / 2 * r ^ 2

theorem ginibreRadialProfile_def (β : ℝ) (r : ℝ) :
    ginibreRadialProfile β r = β / 2 * r ^ 2 := by rfl

/-- Extended-real radial potential $Q_{\mathrm{Gin}}(r) = \frac{\beta}{2} r^2$ of the Ginibre
ensemble. -/
def ginibrePotential (β : ℝ) (r : ℝ) : EReal := (ginibreRadialProfile β r : EReal)

theorem ginibrePotential_def (β : ℝ) (r : ℝ) :
    ginibrePotential β r = (ginibreRadialProfile β r : EReal) := by rfl

private lemma deriv_ginibreRadialProfile (β : ℝ) :
    deriv (ginibreRadialProfile β) = fun r : ℝ ↦ β * r := by
  ext r; unfold ginibreRadialProfile
  exact (((hasDerivAt_pow 2 r).const_mul (β / 2)).congr_deriv (by ring)).deriv

private lemma deriv2_ginibreRadialProfile (β : ℝ) :
    deriv (deriv (ginibreRadialProfile β)) = fun _ : ℝ ↦ β := by
  rw [deriv_ginibreRadialProfile]; ext r; simp

/-- For $r \ne 0$, the radial Laplacian of `ginibreRadialProfile β` is the constant $\beta / 2$. -/
theorem radialLaplacian_ginibreRadialProfile (β : ℝ) {r : ℝ} (hr : r ≠ 0) :
    radialLaplacian (ginibreRadialProfile β) r = β / 2 := by
  rw [radialLaplacian_def, deriv2_ginibreRadialProfile, deriv_ginibreRadialProfile]
  field_simp [hr]; ring

/-- The Gaussian Ginibre potential `ginibrePotential β` is suitable for every $\beta > 0$. -/
theorem isSuitablePotential_ginibre {β : ℝ} (hβ : 0 < β) :
    IsSuitablePotential β (fun _ ↦ ginibrePotential β) (ginibreRadialProfile β) := by
  have hmeas : Measurable (ginibrePotential β) :=
    measurable_coe_real_ereal.comp
      ((by unfold ginibreRadialProfile; fun_prop : Continuous (ginibreRadialProfile β)).measurable)
  refine IsSuitablePotential.of_stationary ⊤ (EReal.coe_lt_top 1) hmeas (fun _ _ _ ↦ rfl)
    (fun r _ hge ↦ absurd hge (not_le.mpr (EReal.coe_lt_top r))) (fun _ ↦ ?_) (fun N _ ↦ ?_)
    ((by unfold ginibreRadialProfile; fun_prop :
      ContDiff ℝ 2 (ginibreRadialProfile β)).contDiffOn)
    (fun r hr _ ↦ by rw [radialLaplacian_ginibreRadialProfile β hr.ne']; exact half_pos hβ) ?_
    (by simp [deriv_ginibreRadialProfile])
  · refine tendsto_atTop_mono' atTop ?_ (tendsto_id.const_mul_atTop (half_pos hβ))
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with r hr1
    have hlog_pos : 0 < Real.log r := Real.log_pos hr1
    have hlog_le : Real.log r ≤ r :=
      (Real.log_le_sub_one_of_pos (zero_lt_one.trans hr1)).trans (by linarith)
    rw [ginibreRadialProfile_def, id_eq, le_div_iff₀ hlog_pos]
    exact (mul_le_mul_of_nonneg_left hlog_le (by positivity)).trans_eq (by ring)
  · have hcont : Continuous fun r : ℝ ↦ r * Real.exp (-(N : ℝ) * ginibreRadialProfile β r) := by
      unfold ginibreRadialProfile; fun_prop
    refine (hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun
      (fun r _ ↦ ?_) measurableSet_Ioo
    dsimp only; rw [radialWeight_coe (ginibrePotential_def β r)]
  · have hcont : Continuous fun r : ℝ ↦ r * deriv (ginibreRadialProfile β) r := by
      rw [deriv_ginibreRadialProfile]; fun_prop
    have hlim : Tendsto (fun r : ℝ ↦ r * deriv (ginibreRadialProfile β) r) (𝓝 0) (𝓝 0) := by
      simpa [deriv_ginibreRadialProfile] using hcont.tendsto 0
    exact hlim.mono_left nhdsWithin_le_nhds

/-- Openness and convexity of the active radial domain $\{r > 0 : r < R_{\max}\}$. -/
theorem activeDomain_open_convex (R_max : EReal) :
    IsOpen {r : ℝ | 0 < r ∧ (r : EReal) < R_max} ∧
      Convex ℝ {r : ℝ | 0 < r ∧ (r : EReal) < R_max} := by
  cases R_max using EReal.rec with
  | bot =>
    have h : {r : ℝ | 0 < r ∧ (r : EReal) < ⊥} = ∅ := Set.ext fun _ ↦ by simp
    rw [h]; exact ⟨isOpen_empty, convex_empty⟩
  | coe R₀ =>
    have h : {r : ℝ | 0 < r ∧ (r : EReal) < (R₀ : EReal)} = Ioo 0 R₀ := Set.ext fun _ ↦ by simp
    rw [h]; exact ⟨isOpen_Ioo, convex_Ioo 0 R₀⟩
  | top =>
    have h : {r : ℝ | 0 < r ∧ (r : EReal) < ⊤} = Ioi 0 := Set.ext fun _ ↦ by simp
    rw [h]; exact ⟨isOpen_Ioi, convex_Ioi 0⟩

private lemma strictMonoOn_mul_deriv {R_max : EReal} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f {r : ℝ | 0 < r ∧ (r : EReal) < R_max})
    (hlap : ∀ r ∈ {r : ℝ | 0 < r ∧ (r : EReal) < R_max}, 0 < radialLaplacian f r) :
    StrictMonoOn (fun r : ℝ ↦ r * deriv f r) {r : ℝ | 0 < r ∧ (r : EReal) < R_max} := by
  obtain ⟨hopen, hconv⟩ := activeDomain_open_convex R_max
  refine strictMonoOn_of_deriv_pos hconv (fun r hr ↦
    (hasDerivAt_mul_deriv_eq_radialLaplacian (hf.contDiffAt (hopen.mem_nhds hr))
      hr.1.ne').continuousAt.continuousWithinAt) fun r hr ↦ ?_
  rw [interior_eq_iff_isOpen.mpr hopen] at hr
  rw [(hasDerivAt_mul_deriv_eq_radialLaplacian (hf.contDiffAt (hopen.mem_nhds hr))
    hr.1.ne').deriv]
  exact mul_pos (mul_pos (by norm_num) hr.1) (hlap r hr)

/-- On `(0, 1]`, the radial Laplacian of the limiting profile `gLim` is strictly positive. -/
theorem IsSuitablePotential.radialLaplacian_pos {β : ℝ} {gseq : ℕ → ℝ → EReal} {gLim : ℝ → ℝ}
    (h : IsSuitablePotential β gseq gLim) {r : ℝ} (hr : r ∈ Ioc 0 1) :
    0 < radialLaplacian gLim r := by
  obtain ⟨R_max, _, hR, _, _, _, _, _, _, hlap, _, _, _⟩ := h
  exact hlap r ⟨hr.1, lt_of_le_of_lt (by exact_mod_cast hr.2) hR⟩

/-- On `(0, 1]`, `r * deriv gLim r` is strictly positive. -/
theorem IsSuitablePotential.mul_deriv_pos {β : ℝ} {gseq : ℕ → ℝ → EReal} {gLim : ℝ → ℝ}
    (h : IsSuitablePotential β gseq gLim) {r : ℝ} (hr : r ∈ Ioc 0 1) :
    0 < r * deriv gLim r := by
  obtain ⟨R_max, _, hR, _, _, _, _, _, ⟨hc2, _⟩, hlap, _, ⟨hzero, _⟩, _⟩ := h
  have hmono := strictMonoOn_mul_deriv hc2 hlap
  have hrD : r ∈ {u : ℝ | 0 < u ∧ (u : EReal) < R_max} :=
    ⟨hr.1, lt_of_le_of_lt (by exact_mod_cast hr.2) hR⟩
  have hr2D : r / 2 ∈ {u : ℝ | 0 < u ∧ (u : EReal) < R_max} :=
    ⟨half_pos hr.1, lt_trans (by exact_mod_cast half_lt_self hr.1) hrD.2⟩
  refine lt_of_le_of_lt (le_of_tendsto hzero ?_) (hmono hr2D hrD (half_lt_self hr.1))
  rw [eventually_nhdsWithin_iff]
  filter_upwards [eventually_lt_nhds (half_pos hr.1)] with u hu hu_pos
  exact (hmono ⟨hu_pos, lt_trans (by exact_mod_cast hu) hr2D.2⟩ hr2D hu).le

/-- On `(0, 1)`, `r * deriv gLim r < β`. -/
theorem IsSuitablePotential.mul_deriv_lt_beta {β : ℝ} {gseq : ℕ → ℝ → EReal} {gLim : ℝ → ℝ}
    (h : IsSuitablePotential β gseq gLim) {r : ℝ} (hr : r ∈ Ioo 0 1) :
    r * deriv gLim r < β := by
  obtain ⟨R_max, _, hR, _, _, _, _, _, ⟨hc2, _⟩, hlap, _, ⟨_, hone⟩, _⟩ := h
  simpa [hone] using strictMonoOn_mul_deriv hc2 hlap
    ⟨hr.1, lt_trans (by exact_mod_cast hr.2) hR⟩ ⟨zero_lt_one, hR⟩ hr.2

/-- Every suitable potential has strictly positive inverse temperature `0 < β`. -/
theorem IsSuitablePotential.beta_pos {β : ℝ} {gseq : ℕ → ℝ → EReal} {gLim : ℝ → ℝ}
    (h : IsSuitablePotential β gseq gLim) : 0 < β := by
  have h1 := h.mul_deriv_pos (right_mem_Ioc.mpr zero_lt_one)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, ⟨_, hone⟩, _⟩ := h
  simpa [hone] using h1

/-- Every suitable potential has finite and strictly positive radial moments of all orders for
every `N ≥ 1`. -/
theorem IsSuitablePotential.hasFiniteMoments {β : ℝ} {gseq : ℕ → ℝ → EReal} {gLim : ℝ → ℝ}
    (h : IsSuitablePotential β gseq gLim) {N : ℕ} (hN : 1 ≤ N) (M : ℕ) :
    HasFiniteMoments N M (gseq N) := by
  rw [hasFiniteMoments_iff]
  obtain ⟨R_max, fseq, hR, hmeas, hcoe, htop, hgrowth, hint01, ⟨_, hc2N⟩, _, hlapN, _, _⟩ := h
  let D := {r : ℝ | 0 < r ∧ (r : EReal) < R_max}
  have hopen : IsOpen D := (activeDomain_open_convex R_max).1
  have hN0 : 0 < N := by omega
  have hNR_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN0
  refine ⟨hmeas N hN, fun j _ ↦ ?_⟩
  have hmeas_fun : Measurable fun r : ℝ ↦ r ^ (2 * j + 1) * radialWeight N (gseq N) r :=
    (continuous_pow (2 * j + 1)).measurable.mul (measurable_radialWeight (hmeas N hN))
  have hint_low : IntegrableOn (fun r : ℝ ↦ r ^ (2 * j + 1) * radialWeight N (gseq N) r)
      (Ioc 0 1) volume := by
    rw [integrableOn_Ioc_iff_integrableOn_Ioo]
    refine (hint01 N hN).mono' hmeas_fun.aestronglyMeasurable ?_
    filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with r hr
    have hw := radialWeight_nonneg N (gseq N) r
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hr.1.le _) hw)]
    exact mul_le_mul_of_nonneg_right
      (by simpa using pow_le_pow_of_le_one hr.1.le hr.2.le (by omega : 1 ≤ 2 * j + 1)) hw
  have hint_high : IntegrableOn (fun r : ℝ ↦ r ^ (2 * j + 1) * radialWeight N (gseq N) r)
      (Ioi 1) volume := by
    cases R_max using EReal.rec with
    | bot => exact absurd hR (by simp)
    | coe R₀ =>
      have hR₀ : 1 < R₀ := by exact_mod_cast hR
      rw [(Ioo_union_Ici_eq_Ioi hR₀).symm]
      refine IntegrableOn.union ?_ ?_
      · have hmono := strictMonoOn_mul_deriv (hc2N N hN) (hlapN N hN)
        let c₁ : ℝ := |deriv (fseq N) 1|
        let B : ℝ := R₀ ^ (2 * j + 1) * Real.exp ((N : ℝ) * (|fseq N 1| + c₁ * R₀))
        refine (integrableOn_const (hs := by simp) : IntegrableOn (fun _ ↦ B) _ _).mono'
          hmeas_fun.aestronglyMeasurable ?_
        filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with r hr
        have hr_pos : 0 < r := zero_lt_one.trans hr.1
        have hw := radialWeight_nonneg N (gseq N) r
        rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hr_pos.le _) hw),
          radialWeight_coe (hcoe N hN r ⟨hr_pos, by exact_mod_cast hr.2⟩)]
        have hsub : Icc 1 r ⊆ D := fun _ hu ↦
          ⟨zero_lt_one.trans_le hu.1, by exact_mod_cast lt_of_le_of_lt hu.2 hr.2⟩
        have hdiff_lb : -c₁ * (r - 1) ≤ fseq N r - fseq N 1 :=
          (convex_Icc 1 r).mul_sub_le_image_sub_of_le_deriv ((hc2N N hN).continuousOn.mono hsub)
            (fun u hu ↦ (((hc2N N hN).contDiffAt (hopen.mem_nhds
              (hsub (interior_subset hu)))).differentiableAt (by decide)).differentiableWithinAt)
            (fun u hu ↦ by
              rw [interior_Icc] at hu
              have hmul := hmono ⟨zero_lt_one, hR⟩ (hsub (Ioo_subset_Icc_self hu)) hu.1
              have h1le : -c₁ * u ≤ 1 * deriv (fseq N) 1 :=
                (mul_le_mul_of_nonpos_left hu.1.le (neg_nonpos.mpr (abs_nonneg _))).trans
                  (by simpa [c₁] using neg_abs_le (deriv (fseq N) 1))
              exact le_of_mul_le_mul_left (by linarith) (zero_lt_one.trans hu.1))
            1 (left_mem_Icc.mpr hr.1.le) r (right_mem_Icc.mpr hr.1.le) hr.1.le
        have h1 : -fseq N r ≤ |fseq N 1| + c₁ * R₀ := by
          have habs := le_abs_self (-fseq N 1); rw [abs_neg] at habs
          nlinarith [abs_nonneg (deriv (fseq N) 1), hr.2]
        exact mul_le_mul (pow_le_pow_left₀ hr_pos.le hr.2.le _)
          (Real.exp_le_exp.mpr (by nlinarith)) (Real.exp_pos _).le
          (pow_nonneg (zero_lt_one.trans hR₀).le _)
      · refine (integrableOn_zero (s := Ici R₀) (μ := volume)).congr_fun (fun r hr ↦ ?_)
          measurableSet_Ici
        dsimp only
        rw [radialWeight_eq_zero_of_eq_top hN0
          (htop N hN r ((zero_lt_one.trans hR₀).trans_le hr) (by exact_mod_cast hr)), mul_zero]
    | top =>
      obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp
        ((hgrowth rfl N hN).eventually_ge_atTop ((2 * j + 3 : ℕ) : ℝ))
      let R₂ : ℝ := max 2 R₁
      have hR₂_gt1 : 1 < R₂ := lt_of_lt_of_le one_lt_two (le_max_left 2 R₁)
      rw [(Ioc_union_Ioi_eq_Ioi hR₂_gt1.le).symm]
      refine IntegrableOn.union ?_ ?_
      · have hsub : Icc 1 R₂ ⊆ D := fun _ hu ↦ ⟨zero_lt_one.trans_le hu.1, EReal.coe_lt_top _⟩
        have hcont : ContinuousOn
            (fun r : ℝ ↦ r ^ (2 * j + 1) * Real.exp (-(N : ℝ) * fseq N r)) (Icc 1 R₂) :=
          (continuous_pow (2 * j + 1)).continuousOn.mul (Real.continuous_exp.comp_continuousOn
            (continuousOn_const.mul ((hc2N N hN).continuousOn.mono hsub)))
        refine (hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr_fun
          (fun r hr ↦ ?_) measurableSet_Ioc
        dsimp only; rw [radialWeight_coe (hcoe N hN r (hsub (Ioc_subset_Icc_self hr)))]
      · refine (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1)
          (zero_lt_one.trans hR₂_gt1)).mono' hmeas_fun.aestronglyMeasurable ?_
        filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with r hr
        have hr_gt1 : 1 < r := hR₂_gt1.trans hr
        have hr_pos : 0 < r := zero_lt_one.trans hr_gt1
        have hw := radialWeight_nonneg N (gseq N) r
        rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hr_pos.le _) hw),
          radialWeight_coe (hcoe N hN r ⟨hr_pos, EReal.coe_lt_top r⟩)]
        have hlog_pos : 0 < Real.log r := Real.log_pos hr_gt1
        have hf_ge : ((2 * j + 3 : ℕ) : ℝ) * Real.log r ≤ fseq N r :=
          (le_div_iff₀ hlog_pos).mp (hR₁ r ((le_max_right 2 R₁).trans hr.le))
        have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        have hNf_ge : ((2 * j + 3 : ℕ) : ℝ) * Real.log r ≤ (N : ℝ) * fseq N r := by
          have hf_nn : 0 ≤ fseq N r :=
            le_trans (mul_nonneg (Nat.cast_nonneg _) hlog_pos.le) hf_ge
          nlinarith
        have hexp_le : Real.exp (-(N : ℝ) * fseq N r) ≤
            Real.exp (-(((2 * j + 3 : ℕ) : ℝ) * Real.log r)) :=
          Real.exp_le_exp.mpr (by linarith)
        refine (mul_le_mul_of_nonneg_left hexp_le (pow_nonneg hr_pos.le _)).trans_eq ?_
        rw [← Real.rpow_natCast r (2 * j + 1), Real.rpow_def_of_pos hr_pos,
          Real.rpow_def_of_pos hr_pos, ← Real.exp_add]
        congr 1; push_cast; ring
  have hint_all : IntegrableOn (fun r : ℝ ↦ r ^ (2 * j + 1) * radialWeight N (gseq N) r)
      (Ioi 0) volume := by
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]; exact hint_low.union hint_high
  refine ⟨hint_all, ?_⟩
  have hsub_half : Icc (1 / 2 : ℝ) 1 ⊆ D := fun _ hu ↦
    ⟨by linarith [hu.1], lt_of_le_of_lt (by exact_mod_cast hu.2) hR⟩
  obtain ⟨r_max, _, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (by norm_num : (1 / 2 : ℝ) ≤ 1))
    ((hc2N N hN).continuousOn.mono hsub_half)
  let c₀ : ℝ := (1 / 2 : ℝ) ^ (2 * j + 1) * Real.exp (-(N : ℝ) * fseq N r_max)
  have hlo_half : ∫ _ in Ioo (1 / 2 : ℝ) 1, c₀ ≤
      ∫ r in Ioo (1 / 2 : ℝ) 1, r ^ (2 * j + 1) * radialWeight N (gseq N) r := by
    refine setIntegral_mono_on (integrableOn_const (hs := by simp))
      (hint_all.mono_set fun _ hr ↦ lt_trans (by norm_num : (0 : ℝ) < 1 / 2) hr.1)
      measurableSet_Ioo fun r hr ↦ ?_
    rw [radialWeight_coe (hcoe N hN r (hsub_half (Ioo_subset_Icc_self hr)))]
    have hfr_le : fseq N r ≤ fseq N r_max := hmax (Ioo_subset_Icc_self hr)
    have hr_pos : 0 ≤ r := by linarith [hr.1]
    exact mul_le_mul (pow_le_pow_left₀ (by norm_num) hr.1.le _)
      (Real.exp_le_exp.mpr (by nlinarith)) (Real.exp_pos _).le (pow_nonneg hr_pos _)
  have hval_half : ∫ _ in Ioo (1 / 2 : ℝ) 1, c₀ = (1 / 2 : ℝ) * c₀ := by
    rw [setIntegral_const, Real.volume_real_Ioo, max_eq_left (by norm_num), smul_eq_mul]; ring
  have hmono_set : ∫ r in Ioo (1 / 2 : ℝ) 1, r ^ (2 * j + 1) * radialWeight N (gseq N) r ≤
      ∫ r in Ioi (0 : ℝ), r ^ (2 * j + 1) * radialWeight N (gseq N) r := by
    refine setIntegral_mono_set hint_all ?_
      (Eventually.of_forall fun _ hr ↦ lt_trans (by norm_num : (0 : ℝ) < 1 / 2) hr.1)
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with r hr
    exact mul_nonneg (pow_nonneg (le_of_lt hr) _) (radialWeight_nonneg _ _ _)
  have hc₀_pos : 0 < c₀ := by positivity
  linarith

/-! ### 2. Truncated-moment sums, logarithmic coordinates, convexity, and tail bounds -/

/-- Finite-$N$ truncated-moment mean sum $\sum_{j=0}^{N-1} \frac{h_{m_j, 1}(a)}{h_{m_j}}$ with
$m_j = d j + (d - 1)$ ($m_j = j$ for $d = 1$, $m_j = 2 j + 1$ for $d = 2$). -/
def momentMeanSum (d N : ℕ) (g : ℝ → EReal) (a : ℝ) : ℝ :=
  ∑ j ∈ Finset.range N,
    lowerTruncMoment N g (d * j + (d - 1)) a / planarMoment N g (d * j + (d - 1))

theorem momentMeanSum_def (d N : ℕ) (g : ℝ → EReal) (a : ℝ) :
    momentMeanSum d N g a =
      ∑ j ∈ Finset.range N,
        lowerTruncMoment N g (d * j + (d - 1)) a / planarMoment N g (d * j + (d - 1)) := by rfl

@[simp, grind =]
theorem momentMeanSum_one (N : ℕ) (g : ℝ → EReal) (a : ℝ) :
    momentMeanSum 1 N g a =
      ∑ j ∈ Finset.range N, lowerTruncMoment N g j a / planarMoment N g j := by
  simp [momentMeanSum]

@[simp, grind =]
theorem momentMeanSum_two (N : ℕ) (g : ℝ → EReal) (a : ℝ) :
    momentMeanSum 2 N g a =
      ∑ j ∈ Finset.range N,
        lowerTruncMoment N g (2 * j + 1) a / planarMoment N g (2 * j + 1) := by
  simp [momentMeanSum]

/-- Finite-$N$ truncated-moment variance sum
$\sum_{j=0}^{N-1} \frac{h_{m_j, 1}(a)\, h_{m_j, 2}(a)}{h_{m_j}^2}$ with $m_j = d j + (d - 1)$. -/
def momentVarianceSum (d N : ℕ) (g : ℝ → EReal) (a : ℝ) : ℝ :=
  ∑ j ∈ Finset.range N,
    lowerTruncMoment N g (d * j + (d - 1)) a * upperTruncMoment N g (d * j + (d - 1)) a /
      planarMoment N g (d * j + (d - 1)) ^ 2

theorem momentVarianceSum_def (d N : ℕ) (g : ℝ → EReal) (a : ℝ) :
    momentVarianceSum d N g a =
      ∑ j ∈ Finset.range N,
        lowerTruncMoment N g (d * j + (d - 1)) a * upperTruncMoment N g (d * j + (d - 1)) a /
          planarMoment N g (d * j + (d - 1)) ^ 2 := by rfl

@[simp, grind =]
theorem momentVarianceSum_one (N : ℕ) (g : ℝ → EReal) (a : ℝ) :
    momentVarianceSum 1 N g a =
      ∑ j ∈ Finset.range N,
        lowerTruncMoment N g j a * upperTruncMoment N g j a / planarMoment N g j ^ 2 := by
  simp [momentVarianceSum]

@[simp, grind =]
theorem momentVarianceSum_two (N : ℕ) (g : ℝ → EReal) (a : ℝ) :
    momentVarianceSum 2 N g a =
      ∑ j ∈ Finset.range N,
        lowerTruncMoment N g (2 * j + 1) a * upperTruncMoment N g (2 * j + 1) a /
          planarMoment N g (2 * j + 1) ^ 2 := by
  simp [momentVarianceSum]

/-- Logarithmic active domain $\{s \in \mathbb{R} : e^s < R_{\max}\}$. -/
def logDomain (R_max : EReal) : Set ℝ := {s : ℝ | (Real.exp s : EReal) < R_max}

theorem logDomain_def (R_max : EReal) :
    logDomain R_max = {s : ℝ | (Real.exp s : EReal) < R_max} := by rfl

@[simp, grind =]
theorem mem_logDomain_iff (R_max : EReal) (s : ℝ) :
    s ∈ logDomain R_max ↔ (Real.exp s : EReal) < R_max := by rfl

/-- Openness and convexity of `logDomain R_max`. -/
theorem logDomain_open_convex (R_max : EReal) :
    IsOpen (logDomain R_max) ∧ Convex ℝ (logDomain R_max) := by
  cases R_max using EReal.rec with
  | bot =>
    have h : logDomain ⊥ = ∅ := Set.ext fun _ ↦ by simp [logDomain]
    rw [h]; exact ⟨isOpen_empty, convex_empty⟩
  | coe R₀ =>
    rcases le_or_gt R₀ 0 with hR₀ | hR₀
    · have h : logDomain (R₀ : EReal) = ∅ := Set.ext fun s ↦ by
        simp only [logDomain, mem_ofPred_eq, EReal.coe_lt_coe_iff, mem_empty_iff_false, iff_false,
          not_lt]; exact hR₀.trans (Real.exp_pos s).le
      rw [h]; exact ⟨isOpen_empty, convex_empty⟩
    · have h : logDomain (R₀ : EReal) = Iio (Real.log R₀) :=
        Set.ext fun s ↦ by simp [logDomain, Real.lt_log_iff_exp_lt hR₀]
      rw [h]; exact ⟨isOpen_Iio, convex_Iio _⟩
  | top =>
    have h : logDomain ⊤ = univ := Set.ext fun _ ↦ by simp [logDomain, EReal.coe_lt_top]
    rw [h]; exact ⟨isOpen_univ, convex_univ⟩

/-- Downward closure of `logDomain R_max`. -/
theorem Iio_subset_logDomain {R_max : EReal} {s₀ : ℝ} (hs₀ : s₀ ∈ logDomain R_max) :
    Iio s₀ ⊆ logDomain R_max := fun _ hs ↦
  lt_trans (EReal.coe_lt_coe_iff.mpr (Real.exp_lt_exp.mpr hs)) hs₀

private lemma integral_comp_exp_Iio (g : ℝ → ℝ) (a : ℝ) :
    ∫ x in Iio a, Real.exp x * g (Real.exp x) = ∫ y in Ioo 0 (Real.exp a), g y := by
  have himg : Real.exp '' Iio a = Ioo 0 (Real.exp a) := by
    ext y; simp only [mem_image, mem_Iio, mem_Ioo]
    exact ⟨fun ⟨x, hx, hx_eq⟩ ↦ hx_eq ▸ ⟨Real.exp_pos x, Real.exp_lt_exp.mpr hx⟩,
      fun ⟨hy0, hya⟩ ↦ ⟨Real.log y, (Real.log_lt_iff_lt_exp hy0).mpr hya, Real.exp_log hy0⟩⟩
  symm; rw [← himg]
  simpa [abs_of_pos (Real.exp_pos _), smul_eq_mul] using
    integral_image_eq_integral_abs_deriv_smul (measurableSet_Iio (a := a))
      (fun x _ ↦ (Real.hasDerivAt_exp x).hasDerivWithinAt)
      (fun _ _ _ _ hxy ↦ Real.exp_injective hxy) g

private lemma exp_mul_pow_radialWeight_eq_indicator {N : ℕ} (hN : 1 ≤ N) {R_max : EReal}
    {g : ℝ → EReal} {f : ℝ → ℝ}
    (hcoe : ∀ r ∈ {r : ℝ | 0 < r ∧ (r : EReal) < R_max}, g r = (f r : EReal))
    (htop : ∀ r : ℝ, 0 < r → R_max ≤ (r : EReal) → g r = ⊤) (m : ℕ) (s : ℝ) :
    Real.exp s * (Real.exp s ^ (2 * m + 1) * radialWeight N g (Real.exp s)) =
      (logDomain R_max).indicator
        (fun u ↦ Real.exp (-(N : ℝ) * (f (Real.exp u) - ((2 * m + 2 : ℕ) : ℝ) / (N : ℝ) * u)))
        s := by
  have hN0 : 0 < N := by omega
  have hNR_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN0.ne'
  by_cases hs : s ∈ logDomain R_max
  · rw [indicator_of_mem hs, radialWeight_coe (hcoe (Real.exp s) ⟨Real.exp_pos s, hs⟩),
      show Real.exp s * (Real.exp s ^ (2 * m + 1) * Real.exp (-(N : ℝ) * f (Real.exp s))) =
        Real.exp s ^ (2 * m + 2) * Real.exp (-(N : ℝ) * f (Real.exp s)) by rw [pow_succ']; ring,
      ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1; field_simp [hNR_ne]; ring
  · rw [indicator_of_notMem hs, radialWeight_eq_zero_of_eq_top hN0
      (htop (Real.exp s) (Real.exp_pos s) (not_lt.mp hs))]
    ring

/-- Integrability of the logarithmic-coordinate Laplace integrand on `logDomain R_max`. -/
theorem logIntegrand_integrableOn {N : ℕ} (hN : 1 ≤ N) {R_max : EReal}
    {g : ℝ → EReal} {f : ℝ → ℝ}
    (hcoe : ∀ r ∈ {r : ℝ | 0 < r ∧ (r : EReal) < R_max}, g r = (f r : EReal))
    (htop : ∀ r : ℝ, 0 < r → R_max ≤ (r : EReal) → g r = ⊤) (m : ℕ)
    (hint : IntegrableOn (fun r : ℝ ↦ r ^ (2 * m + 1) * radialWeight N g r) (Ioi 0) volume) :
    IntegrableOn
      (fun s : ℝ ↦ Real.exp (-(N : ℝ) * (f (Real.exp s) - ((2 * m + 2 : ℕ) : ℝ) / (N : ℝ) * s)))
      (logDomain R_max) volume := by
  rw [← integrable_indicator_iff (logDomain_open_convex R_max).1.measurableSet]
  have hcomp : Integrable
      (fun s : ℝ ↦ Real.exp s * (Real.exp s ^ (2 * m + 1) * radialWeight N g (Real.exp s))) := by
    simpa [smul_eq_mul] using
      (integrable_comp_exp (fun r : ℝ ↦ r ^ (2 * m + 1) * radialWeight N g r)).mpr hint
  exact hcomp.congr (Eventually.of_forall (exp_mul_pow_radialWeight_eq_indicator hN hcoe htop m))

/-- Logarithmic-coordinate integral identities for `planarMoment`, `lowerTruncMoment`, and
`upperTruncMoment` under $r = e^s$. -/
theorem moment_eq_logIntegrals {N : ℕ} (hN : 1 ≤ N) {R_max : EReal}
    {g : ℝ → EReal} {f : ℝ → ℝ}
    (hcoe : ∀ r ∈ {r : ℝ | 0 < r ∧ (r : EReal) < R_max}, g r = (f r : EReal))
    (htop : ∀ r : ℝ, 0 < r → R_max ≤ (r : EReal) → g r = ⊤) (m : ℕ)
    {a : ℝ} (ha : 0 < a) (haR : (a : EReal) < R_max) :
    let w : ℝ → ℝ :=
      fun s ↦ Real.exp (-(N : ℝ) * (f (Real.exp s) - ((2 * m + 2 : ℕ) : ℝ) / (N : ℝ) * s))
    planarMoment N g m = 2 * ∫ s in logDomain R_max, w s ∧
    lowerTruncMoment N g m a = 2 * ∫ s in Iio (Real.log a), w s ∧
    upperTruncMoment N g m a = 2 * ∫ s in logDomain R_max ∩ Ioi (Real.log a), w s := by
  refine ⟨?_, ?_, ?_⟩
  · rw [planarMoment_eq_radial]
    have h := integral_comp_exp (fun r : ℝ ↦ r ^ (2 * m + 1) * radialWeight N g r)
    simp only [smul_eq_mul] at h
    rw [← h, integral_congr_ae (Eventually.of_forall
      (exp_mul_pow_radialWeight_eq_indicator hN hcoe htop m)),
      integral_indicator (logDomain_open_convex R_max).1.measurableSet]
  · rw [lowerTruncMoment_eq_radial N g m a]
    have h := integral_comp_exp_Iio (fun r : ℝ ↦ r ^ (2 * m + 1) * radialWeight N g r) (Real.log a)
    rw [Real.exp_log ha] at h; rw [← h]
    congr 1; refine setIntegral_congr_fun measurableSet_Iio fun s hs ↦ ?_
    rw [exp_mul_pow_radialWeight_eq_indicator hN hcoe htop m s,
      indicator_of_mem (Iio_subset_logDomain (by simpa [logDomain, Real.exp_log ha] using haR) hs)]
  · rw [upperTruncMoment_eq_radial N g m ha.le]
    have h := integral_comp_exp_Ioi (fun r : ℝ ↦ r ^ (2 * m + 1) * radialWeight N g r) (Real.log a)
    simp only [smul_eq_mul, Real.exp_log ha] at h
    rw [← h, setIntegral_congr_fun measurableSet_Ioi (fun s _ ↦
      exp_mul_pow_radialWeight_eq_indicator hN hcoe htop m s),
      setIntegral_indicator (logDomain_open_convex R_max).1.measurableSet, inter_comm]

/-- First derivative of the log-radial profile $s \mapsto f(e^s)$ on `logDomain R_max`. -/
theorem hasDerivAt_comp_exp {R_max : EReal} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f {r : ℝ | 0 < r ∧ (r : EReal) < R_max})
    {s : ℝ} (hs : s ∈ logDomain R_max) :
    HasDerivAt (fun u : ℝ ↦ f (Real.exp u)) (Real.exp s * deriv f (Real.exp s)) s :=
  ((((hf.contDiffAt ((activeDomain_open_convex R_max).1.mem_nhds
    ⟨Real.exp_pos s, hs⟩)).differentiableAt (by decide)).hasDerivAt).comp s
    (Real.hasDerivAt_exp s)).congr_deriv (mul_comm _ _)

/-- Second derivative of the log-radial profile $s \mapsto f(e^s)$ in terms of `radialLaplacian`. -/
theorem hasDerivAt_deriv_comp_exp {R_max : EReal} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f {r : ℝ | 0 < r ∧ (r : EReal) < R_max})
    {s : ℝ} (hs : s ∈ logDomain R_max) :
    HasDerivAt (deriv fun u : ℝ ↦ f (Real.exp u))
      (4 * Real.exp (2 * s) * radialLaplacian f (Real.exp s)) s := by
  have hcd := hf.contDiffAt ((activeDomain_open_convex R_max).1.mem_nhds ⟨Real.exp_pos s, hs⟩)
  have hcomp := (hasDerivAt_mul_deriv_eq_radialLaplacian hcd (Real.exp_pos s).ne').comp s
    (Real.hasDerivAt_exp s)
  have heq : deriv (fun u : ℝ ↦ f (Real.exp u)) =ᶠ[𝓝 s]
      fun u : ℝ ↦ Real.exp u * deriv f (Real.exp u) := by
    filter_upwards [(logDomain_open_convex R_max).1.mem_nhds hs] with u hu
    exact (hasDerivAt_comp_exp hf hu).deriv
  refine (hcomp.congr_of_eventuallyEq heq).congr_deriv ?_
  rw [two_mul, Real.exp_add]; ring

/-- Continuity of the second derivative of $s \mapsto f(e^s)$ on `logDomain R_max`. -/
theorem continuousOn_deriv2_comp_exp {R_max : EReal} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f {r : ℝ | 0 < r ∧ (r : EReal) < R_max}) :
    ContinuousOn (deriv (deriv fun u : ℝ ↦ f (Real.exp u))) (logDomain R_max) := by
  let D := {r : ℝ | 0 < r ∧ (r : EReal) < R_max}
  have hopen : IsOpen D := (activeDomain_open_convex R_max).1
  have hc1 := hf.continuousOn_deriv_of_isOpen hopen (by decide)
  have hc2 := (hf.deriv_of_isOpen hopen
    (by decide : (1 : ℕ∞ω) + 1 ≤ 2)).continuousOn_deriv_of_isOpen hopen (by decide)
  have hmaps : MapsTo Real.exp (logDomain R_max) D := fun s hs ↦ ⟨Real.exp_pos s, hs⟩
  have hc_exp2 : ContinuousOn (fun s : ℝ ↦ Real.exp (2 * s)) (logDomain R_max) :=
    (by fun_prop : Continuous fun s : ℝ ↦ Real.exp (2 * s)).continuousOn
  refine ((hc_exp2.mul (hc2.comp Real.continuous_exp.continuousOn hmaps)).add
    (Real.continuous_exp.continuousOn.mul
      (hc1.comp Real.continuous_exp.continuousOn hmaps))).congr fun s hs ↦ ?_
  have hexp_ne : Real.exp s ≠ 0 := (Real.exp_pos s).ne'
  rw [(hasDerivAt_deriv_comp_exp hf hs).deriv, radialLaplacian_def]
  simp only [Pi.add_apply, Pi.mul_apply, Function.comp_apply, two_mul, Real.exp_add]
  field_simp [hexp_ne]

/-- Uniform convergence of the first and second derivatives of $s \mapsto f_N(e^s)$ on compact
subintervals of `logDomain R_max`. -/
theorem tendstoUniformlyOn_logProfile {R_max : EReal} {fseq : ℕ → ℝ → ℝ} {gLim : ℝ → ℝ}
    (hc2Lim : ContDiffOn ℝ 2 gLim {r : ℝ | 0 < r ∧ (r : EReal) < R_max})
    (hc2N : ∀ N ≥ 1, ContDiffOn ℝ 2 (fseq N) {r : ℝ | 0 < r ∧ (r : EReal) < R_max})
    (hunif : ∀ r₁ r₂ : ℝ, 0 < r₁ → r₁ ≤ r₂ → (r₂ : EReal) < R_max →
      TendstoUniformlyOn
        (fun (N : ℕ) (r : ℝ) ↦ Real.sqrt (N : ℝ) * (deriv (fseq N) r - deriv gLim r))
        0 atTop (Icc r₁ r₂) ∧
      TendstoUniformlyOn (fun (N : ℕ) (r : ℝ) ↦ deriv (deriv (fseq N)) r) (deriv (deriv gLim))
        atTop (Icc r₁ r₂))
    {s₁ s₂ : ℝ} (hs₁₂ : s₁ ≤ s₂) (hs₂ : s₂ ∈ logDomain R_max) :
    TendstoUniformlyOn
      (fun (N : ℕ) (s : ℝ) ↦ Real.sqrt (N : ℝ) *
        (deriv (fun u ↦ fseq N (Real.exp u)) s - deriv (fun u ↦ gLim (Real.exp u)) s))
      0 atTop (Icc s₁ s₂) ∧
    TendstoUniformlyOn
      (fun (N : ℕ) (s : ℝ) ↦ deriv (deriv fun u ↦ fseq N (Real.exp u)) s)
      (deriv (deriv fun u ↦ gLim (Real.exp u))) atTop (Icc s₁ s₂) := by
  obtain ⟨hu1, hu2⟩ := hunif (Real.exp s₁) (Real.exp s₂) (Real.exp_pos s₁)
    (Real.exp_le_exp.mpr hs₁₂) hs₂
  have hsubU : Icc s₁ s₂ ⊆ logDomain R_max := fun _ hs ↦
    lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr (Real.exp_le_exp.mpr hs.2)) hs₂
  have hmaps : MapsTo Real.exp (Icc s₁ s₂) (Icc (Real.exp s₁) (Real.exp s₂)) := fun _ hs ↦
    ⟨Real.exp_le_exp.mpr hs.1, Real.exp_le_exp.mpr hs.2⟩
  constructor
  · rw [Metric.tendstoUniformlyOn_iff] at hu1 ⊢
    intro ε hε
    have hexp_pos : 0 < Real.exp s₂ := Real.exp_pos s₂
    filter_upwards [eventually_ge_atTop 1, hu1 (ε / Real.exp s₂) (div_pos hε hexp_pos)]
      with N hN hN_u1 s hs
    rw [Pi.zero_apply, dist_zero_left, (hasDerivAt_comp_exp (hc2N N hN) (hsubU hs)).deriv,
      (hasDerivAt_comp_exp hc2Lim (hsubU hs)).deriv,
      show Real.sqrt (N : ℝ) * (Real.exp s * deriv (fseq N) (Real.exp s) -
          Real.exp s * deriv gLim (Real.exp s)) =
        Real.exp s * (Real.sqrt (N : ℝ) *
          (deriv (fseq N) (Real.exp s) - deriv gLim (Real.exp s))) by ring,
      Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos s)]
    have hd1 : |Real.sqrt (N : ℝ) * (deriv (fseq N) (Real.exp s) - deriv gLim (Real.exp s))| <
        ε / Real.exp s₂ := by simpa [dist_zero_left] using hN_u1 (Real.exp s) (hmaps hs)
    exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hs.2) (abs_nonneg _)).trans_lt
      ((mul_lt_mul_of_pos_left hd1 hexp_pos).trans_eq (mul_div_cancel₀ ε hexp_pos.ne'))
  · rw [Metric.tendstoUniformlyOn_iff] at hu1 hu2 ⊢
    intro ε hε
    have hexp2_pos : 0 < Real.exp (2 * s₂) := Real.exp_pos _
    have hexp1_pos : 0 < Real.exp s₂ := Real.exp_pos _
    filter_upwards [eventually_ge_atTop 1,
      hu1 (ε / (2 * Real.exp s₂)) (div_pos hε (by positivity)),
      hu2 (ε / (2 * Real.exp (2 * s₂))) (div_pos hε (by positivity))]
      with N hN hN_u1 hN_u2 s hs
    have hid (f : ℝ → ℝ) (hf : ContDiffOn ℝ 2 f {r : ℝ | 0 < r ∧ (r : EReal) < R_max}) :
        deriv (deriv fun u ↦ f (Real.exp u)) s =
          Real.exp (2 * s) * deriv (deriv f) (Real.exp s) +
            Real.exp s * deriv f (Real.exp s) := by
      rw [(hasDerivAt_deriv_comp_exp hf (hsubU hs)).deriv, radialLaplacian_def, two_mul,
        Real.exp_add]
      field_simp [(Real.exp_pos s).ne']
    rw [Real.dist_eq, hid (fseq N) (hc2N N hN), hid gLim hc2Lim]
    have hd2 : |deriv (deriv (fseq N)) (Real.exp s) - deriv (deriv gLim) (Real.exp s)| <
        ε / (2 * Real.exp (2 * s₂)) := by
      simpa [Real.dist_eq, abs_sub_comm] using hN_u2 (Real.exp s) (hmaps hs)
    have hd1_sqrt : |Real.sqrt (N : ℝ) *
        (deriv (fseq N) (Real.exp s) - deriv gLim (Real.exp s))| < ε / (2 * Real.exp s₂) := by
      simpa [dist_zero_left] using hN_u1 (Real.exp s) (hmaps hs)
    have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (N : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hN)
    have hd1 : |deriv (fseq N) (Real.exp s) - deriv gLim (Real.exp s)| < ε / (2 * Real.exp s₂) := by
      rw [abs_mul, abs_of_pos (zero_lt_one.trans_le hsqrt_ge1)] at hd1_sqrt
      exact lt_of_le_of_lt (le_mul_of_one_le_left (abs_nonneg _) hsqrt_ge1) hd1_sqrt
    rw [show (Real.exp (2 * s) * deriv (deriv gLim) (Real.exp s) +
          Real.exp s * deriv gLim (Real.exp s)) -
        (Real.exp (2 * s) * deriv (deriv (fseq N)) (Real.exp s) +
          Real.exp s * deriv (fseq N) (Real.exp s)) =
        -(Real.exp (2 * s) *
          (deriv (deriv (fseq N)) (Real.exp s) - deriv (deriv gLim) (Real.exp s))) -
        Real.exp s * (deriv (fseq N) (Real.exp s) - deriv gLim (Real.exp s)) by ring]
    have hsum_eq : Real.exp (2 * s₂) * (ε / (2 * Real.exp (2 * s₂))) +
        Real.exp s₂ * (ε / (2 * Real.exp s₂)) = ε := by
      field_simp [hexp2_pos.ne', hexp1_pos.ne']; ring
    refine ((abs_sub _ _).trans ?_).trans_lt
      ((add_lt_add (mul_lt_mul_of_pos_left hd2 hexp2_pos)
        (mul_lt_mul_of_pos_left hd1 hexp1_pos)).trans_eq hsum_eq)
    rw [abs_neg, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
    exact add_le_add
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith [hs.2])) (abs_nonneg _))
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hs.2) (abs_nonneg _))

/-- Two-sided mean-value bounds on the first derivative of $s \mapsto f(e^s)$ from bounds on its
second derivative on a compact subinterval of `logDomain R_max`. -/
theorem deriv_logProfile_bounds {R_max : EReal} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f {r : ℝ | 0 < r ∧ (r : EReal) < R_max})
    {s₁ s₂ A B : ℝ} (hsub : Icc s₁ s₂ ⊆ logDomain R_max)
    (hAB : ∀ u ∈ Icc s₁ s₂, A ≤ deriv (deriv fun v ↦ f (Real.exp v)) u ∧
      deriv (deriv fun v ↦ f (Real.exp v)) u ≤ B)
    {x y : ℝ} (hx : x ∈ Icc s₁ s₂) (hy : y ∈ Icc s₁ s₂) (hxy : x ≤ y) :
    A * (y - x) ≤ deriv (fun v ↦ f (Real.exp v)) y - deriv (fun v ↦ f (Real.exp v)) x ∧
      deriv (fun v ↦ f (Real.exp v)) y - deriv (fun v ↦ f (Real.exp v)) x ≤ B * (y - x) := by
  have hcont : ContinuousOn (deriv fun v ↦ f (Real.exp v)) (Icc s₁ s₂) := fun _ hu ↦
    (hasDerivAt_deriv_comp_exp hf (hsub hu)).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ (deriv fun v ↦ f (Real.exp v)) (interior (Icc s₁ s₂)) :=
    fun _ hu ↦ (hasDerivAt_deriv_comp_exp hf
      (hsub (interior_subset hu))).differentiableAt.differentiableWithinAt
  exact ⟨(convex_Icc s₁ s₂).mul_sub_le_image_sub_of_le_deriv hcont hdiff
      (fun u hu ↦ (hAB u (interior_subset hu)).1) x hx y hy hxy,
    (convex_Icc s₁ s₂).image_sub_le_mul_sub_of_deriv_le hcont hdiff
      (fun u hu ↦ (hAB u (interior_subset hu)).2) x hx y hy hxy⟩

/-- Tangent-line lower bound for the strictly convex log-radial profile $s \mapsto f(e^s)$. -/
theorem tangent_le_logProfile {R_max : EReal} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f {r : ℝ | 0 < r ∧ (r : EReal) < R_max})
    (hlap : ∀ r ∈ {r : ℝ | 0 < r ∧ (r : EReal) < R_max}, 0 < radialLaplacian f r)
    {s₀ s : ℝ} (hs₀ : s₀ ∈ logDomain R_max) (hs : s ∈ logDomain R_max) :
    f (Real.exp s₀) + deriv (fun u : ℝ ↦ f (Real.exp u)) s₀ * (s - s₀) ≤ f (Real.exp s) := by
  let Φ : ℝ → ℝ := fun u ↦ f (Real.exp u)
  obtain ⟨hopen, hconv⟩ := logDomain_open_convex R_max
  have hmono : StrictMonoOn (deriv Φ) (logDomain R_max) :=
    strictMonoOn_of_deriv_pos hconv
      (fun _ hu ↦ (hasDerivAt_deriv_comp_exp hf hu).continuousAt.continuousWithinAt) fun u hu ↦ by
        rw [interior_eq_iff_isOpen.mpr hopen] at hu
        rw [(hasDerivAt_deriv_comp_exp hf hu).deriv]
        exact mul_pos (mul_pos (by norm_num) (Real.exp_pos _))
          (hlap (Real.exp u) ⟨Real.exp_pos u, hu⟩)
  rcases le_total s₀ s with hle | hle
  · have hsub := hconv.ordConnected.out hs₀ hs
    have hdiff : DifferentiableOn ℝ Φ (interior (Icc s₀ s)) := fun _ hu ↦
      (hasDerivAt_comp_exp hf (hsub (interior_subset hu))).differentiableAt.differentiableWithinAt
    have h1 := (convex_Icc s₀ s).mul_sub_le_image_sub_of_le_deriv
      (fun _ hu ↦ (hasDerivAt_comp_exp hf (hsub hu)).continuousAt.continuousWithinAt) hdiff
      (fun u hu ↦ hmono.monotoneOn hs₀ (hsub (interior_subset hu)) (interior_subset hu).1)
      s₀ (left_mem_Icc.mpr hle) s (right_mem_Icc.mpr hle) hle
    dsimp [Φ] at h1; linarith
  · have hsub := hconv.ordConnected.out hs hs₀
    have hdiff : DifferentiableOn ℝ Φ (interior (Icc s s₀)) := fun _ hu ↦
      (hasDerivAt_comp_exp hf (hsub (interior_subset hu))).differentiableAt.differentiableWithinAt
    have h1 := (convex_Icc s s₀).image_sub_le_mul_sub_of_deriv_le
      (fun _ hu ↦ (hasDerivAt_comp_exp hf (hsub hu)).continuousAt.continuousWithinAt) hdiff
      (fun u hu ↦ hmono.monotoneOn (hsub (interior_subset hu)) hs₀ (interior_subset hu).2)
      s (left_mem_Icc.mpr hle) s₀ (right_mem_Icc.mpr hle) hle
    dsimp [Φ] at h1; linarith

/-- Two-sided quadratic Taylor bounds for $s \mapsto f(e^s)$ from uniform second-derivative
bounds on a compact subinterval of `logDomain R_max`. -/
theorem taylor_quadratic_bounds_logProfile {R_max : EReal} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f {r : ℝ | 0 < r ∧ (r : EReal) < R_max})
    {s₁ s₂ A B : ℝ} (hsub : Icc s₁ s₂ ⊆ logDomain R_max)
    (hAB : ∀ u ∈ Icc s₁ s₂, A ≤ deriv (deriv fun v ↦ f (Real.exp v)) u ∧
      deriv (deriv fun v ↦ f (Real.exp v)) u ≤ B)
    {s₀ s : ℝ} (hs₀ : s₀ ∈ Icc s₁ s₂) (hs : s ∈ Icc s₁ s₂) :
    f (Real.exp s₀) + deriv (fun v ↦ f (Real.exp v)) s₀ * (s - s₀) + A / 2 * (s - s₀) ^ 2 ≤
      f (Real.exp s) ∧
    f (Real.exp s) ≤ f (Real.exp s₀) + deriv (fun v ↦ f (Real.exp v)) s₀ * (s - s₀) +
      B / 2 * (s - s₀) ^ 2 := by
  let Φ : ℝ → ℝ := fun v ↦ f (Real.exp v)
  have hdΦ : ∀ u ∈ Icc s₁ s₂, HasDerivAt Φ (deriv Φ u) u := fun u hu ↦
    (hasDerivAt_comp_exp hf (hsub hu)).congr_deriv (hasDerivAt_comp_exp hf (hsub hu)).deriv.symm
  have hd_lin (u : ℝ) : HasDerivAt (fun v ↦ deriv Φ s₀ * (v - s₀)) (deriv Φ s₀) u := by
    simpa using ((hasDerivAt_id u).sub_const s₀).const_mul (deriv Φ s₀)
  have hd_quad (C u : ℝ) : HasDerivAt (fun v ↦ C / 2 * (v - s₀) ^ 2) (C * (u - s₀)) u := by
    have h1 :=
      ((hasDerivAt_pow 2 (u - s₀)).comp u ((hasDerivAt_id u).sub_const s₀)).const_mul (C / 2)
    refine h1.congr_deriv ?_; simp only [mul_one]; ring
  have hnonneg_of_deriv : ∀ (R R' : ℝ → ℝ), R s₀ = 0 →
      (∀ u ∈ Icc s₁ s₂, HasDerivAt R (R' u) u) →
      (∀ u ∈ Icc s₁ s₂, (s₀ ≤ u → 0 ≤ R' u) ∧ (u ≤ s₀ → R' u ≤ 0)) → 0 ≤ R s := by
    intro R R' hR0 hdR hsign
    rcases le_total s₀ s with hle | hle
    · have hI := (convex_Icc s₁ s₂).ordConnected.out hs₀ hs
      have hm := monotoneOn_of_deriv_nonneg (convex_Icc s₀ s)
        (fun _ hv ↦ (hdR _ (hI hv)).continuousAt.continuousWithinAt)
        (fun _ hv ↦ (hdR _ (hI (interior_subset hv))).differentiableAt.differentiableWithinAt)
        (fun u hu ↦ by
          rw [(hdR u (hI (interior_subset hu))).deriv]
          exact (hsign u (hI (interior_subset hu))).1 (interior_subset hu).1)
      linarith [hm (left_mem_Icc.mpr hle) (right_mem_Icc.mpr hle) hle]
    · have hI := (convex_Icc s₁ s₂).ordConnected.out hs hs₀
      have ha := antitoneOn_of_deriv_nonpos (convex_Icc s s₀)
        (fun _ hv ↦ (hdR _ (hI hv)).continuousAt.continuousWithinAt)
        (fun _ hv ↦ (hdR _ (hI (interior_subset hv))).differentiableAt.differentiableWithinAt)
        (fun u hu ↦ by
          rw [(hdR u (hI (interior_subset hu))).deriv]
          exact (hsign u (hI (interior_subset hu))).2 (interior_subset hu).2)
      linarith [ha (left_mem_Icc.mpr hle) (right_mem_Icc.mpr hle) hle]
  constructor
  · let R₁ : ℝ → ℝ := fun u ↦ Φ u - Φ s₀ - deriv Φ s₀ * (u - s₀) - A / 2 * (u - s₀) ^ 2
    have h0 : 0 ≤ R₁ s := hnonneg_of_deriv R₁ (fun u ↦ deriv Φ u - deriv Φ s₀ - A * (u - s₀))
      (by simp [R₁])
      (fun u hu ↦ (((hdΦ u hu).sub_const (Φ s₀)).sub (hd_lin u)).sub (hd_quad A u))
      fun u hu ↦ ⟨fun h ↦ by linarith [(deriv_logProfile_bounds hf hsub hAB hs₀ hu h).1],
        fun h ↦ by linarith [(deriv_logProfile_bounds hf hsub hAB hu hs₀ h).1]⟩
    dsimp [R₁, Φ] at h0; linarith
  · let R₂ : ℝ → ℝ := fun u ↦ Φ s₀ + deriv Φ s₀ * (u - s₀) + B / 2 * (u - s₀) ^ 2 - Φ u
    have h0 : 0 ≤ R₂ s := hnonneg_of_deriv R₂ (fun u ↦ B * (u - s₀) - (deriv Φ u - deriv Φ s₀))
      (by simp [R₂])
      (fun u hu ↦ ((((hd_lin u).const_add (Φ s₀)).add (hd_quad B u)).sub (hdΦ u hu)).congr_deriv
        (by ring))
      fun u hu ↦ ⟨fun h ↦ by linarith [(deriv_logProfile_bounds hf hsub hAB hs₀ hu h).2],
        fun h ↦ by linarith [(deriv_logProfile_bounds hf hsub hAB hu hs₀ h).2]⟩
    dsimp [R₂, Φ] at h0; linarith

/-- Explicit integrals of one-sided decaying exponentials $\exp(-c |s - s_0|)$ on $(s_0, \infty)$
and $(-\infty, s_0)$. -/
theorem integrableOn_exp_neg_abs_half {c : ℝ} (hc : 0 < c) (s₀ : ℝ) :
    (IntegrableOn (fun s : ℝ ↦ Real.exp (-(c * (s - s₀)))) (Ioi s₀) volume ∧
      ∫ s in Ioi s₀, Real.exp (-(c * (s - s₀))) = 1 / c) ∧
    (IntegrableOn (fun s : ℝ ↦ Real.exp (-(c * (s₀ - s)))) (Iio s₀) volume ∧
      ∫ s in Iio s₀, Real.exp (-(c * (s₀ - s))) = 1 / c) := by
  constructor
  · rw [show (fun s : ℝ ↦ Real.exp (-(c * (s - s₀)))) =
        fun s ↦ Real.exp (c * s₀) * Real.exp ((-c) * s) by
          ext s; rw [← Real.exp_add]; congr 1; ring]
    have hint : IntegrableOn (fun s : ℝ ↦ Real.exp ((-c) * s)) (Ioi s₀) := by
      have hre : ((-c : ℝ) : ℂ).re < 0 := by simpa using neg_lt_zero.mpr hc
      have h1 := (integrableOn_exp_mul_complex_Ioi hre s₀).re
      refine h1.congr_fun (fun s _ ↦ ?_) measurableSet_Ioi
      dsimp only
      rw [show ((-c : ℝ) : ℂ) * (s : ℂ) = (((-c) * s : ℝ) : ℂ) by push_cast; ring]
      exact Complex.exp_ofReal_re ((-c) * s)
    refine ⟨hint.const_mul _, ?_⟩
    rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hc) s₀]
    have hmul : Real.exp (c * s₀) * Real.exp (-c * s₀) = 1 := by rw [← Real.exp_add]; simp
    have h1 : Real.exp (c * s₀) * (-Real.exp (-c * s₀) / -c) =
        (Real.exp (c * s₀) * Real.exp (-c * s₀)) / c := by field_simp [hc.ne']
    rw [h1, hmul]
  · rw [show (fun s : ℝ ↦ Real.exp (-(c * (s₀ - s)))) =
        fun s ↦ Real.exp (-(c * s₀)) * Real.exp (c * s) by
          ext s; rw [← Real.exp_add]; congr 1; ring,
      ← integrableOn_Iic_iff_integrableOn_Iio, ← integral_Iic_eq_integral_Iio]
    have hint : IntegrableOn (fun s : ℝ ↦ Real.exp (c * s)) (Iic s₀) := by
      have hre : 0 < ((c : ℝ) : ℂ).re := by simpa using hc
      have h1 := (integrableOn_exp_mul_complex_Iic hre s₀).re
      refine h1.congr_fun (fun s _ ↦ ?_) measurableSet_Iic
      dsimp only
      rw [show ((c : ℝ) : ℂ) * (s : ℂ) = ((c * s : ℝ) : ℂ) by push_cast; ring]
      exact Complex.exp_ofReal_re (c * s)
    refine ⟨hint.const_mul _, ?_⟩
    rw [integral_const_mul, integral_exp_mul_Iic hc s₀]
    have hmul : Real.exp (-(c * s₀)) * Real.exp (c * s₀) = 1 := by rw [← Real.exp_add]; simp
    have h1 : Real.exp (-(c * s₀)) * (Real.exp (c * s₀) / c) =
        (Real.exp (-(c * s₀)) * Real.exp (c * s₀)) / c := by ring
    rw [h1, hmul]

/-- Exponential upper bounds on the upper and lower truncated-moment ratios away from the
saddle-point slope $\Phi'(s_a)$. -/
theorem tailRatio_le_exp {N : ℕ} (hN : 1 ≤ N) {R_max : EReal}
    {g : ℝ → EReal} {f : ℝ → ℝ}
    (hcoe : ∀ r ∈ {r : ℝ | 0 < r ∧ (r : EReal) < R_max}, g r = (f r : EReal))
    (htop : ∀ r : ℝ, 0 < r → R_max ≤ (r : EReal) → g r = ⊤)
    (hf : ContDiffOn ℝ 2 f {r : ℝ | 0 < r ∧ (r : EReal) < R_max})
    (hlap : ∀ r ∈ {r : ℝ | 0 < r ∧ (r : EReal) < R_max}, 0 < radialLaplacian f r)
    (m : ℕ) (hmom : HasFiniteMoments N (m + 1) g)
    {a δ K η : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hK : 0 < K) (hη : 0 < η)
    (hIcc : Icc (Real.log a - δ) (Real.log a + δ) ⊆ logDomain R_max)
    (hK_ub : ∀ u ∈ Icc (Real.log a - δ) (Real.log a + δ),
      deriv (deriv fun v : ℝ ↦ f (Real.exp v)) u ≤ 2 * K) :
    (((2 * m + 2 : ℕ) : ℝ) / (N : ℝ) ≤
        deriv (fun v : ℝ ↦ f (Real.exp v)) (Real.log a) - η →
      upperTruncMoment N g m a / planarMoment N g m ≤
        Real.exp 1 * Real.exp (-(3 / 8) * (N : ℝ) * η * min δ (η / (4 * K)))) ∧
    (deriv (fun v : ℝ ↦ f (Real.exp v)) (Real.log a) + η ≤
        ((2 * m + 2 : ℕ) : ℝ) / (N : ℝ) →
      lowerTruncMoment N g m a / planarMoment N g m ≤
        Real.exp 1 * Real.exp (-(3 / 8) * (N : ℝ) * η * min δ (η / (4 * K)))) := by
  let s_a := Real.log a; let α := ((2 * m + 2 : ℕ) : ℝ) / (N : ℝ)
  let ψ : ℝ → ℝ := fun s ↦ f (Real.exp s) - α * s
  let w : ℝ → ℝ := fun s ↦ Real.exp (-(N : ℝ) * ψ s)
  have hNR_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hs_a : s_a ∈ logDomain R_max := hIcc ⟨by linarith, by linarith⟩
  have haR : (a : EReal) < R_max := by simpa [logDomain, s_a, Real.exp_log ha] using hs_a
  have hint_m := ((hasFiniteMoments_iff N (m + 1) g).mp hmom).2 m (Nat.lt_succ_self m) |>.1
  have hint_U := logIntegrand_integrableOn hN hcoe htop m hint_m
  have hmom_eq := moment_eq_logIntegrals hN hcoe htop m ha haR
  have hpm_pos := hmom.planarMoment_pos (Nat.lt_succ_self m)
  let τ : ℝ := min δ (η / (4 * K))
  have hτ_pos : 0 < τ := lt_min hδ (by positivity)
  have hτ_le_δ : τ ≤ δ := min_le_left _ _
  have hKτ : K * τ ≤ η / 4 := by
    have h1 : τ ≤ η / (4 * K) := min_le_right _ _
    have h2 : 4 * K * τ ≤ η := (le_div_iff₀' (by positivity : 0 < 4 * K)).mp h1
    linarith
  have hAB : ∀ u ∈ Icc (s_a - δ) (s_a + δ),
      0 ≤ deriv (deriv fun v : ℝ ↦ f (Real.exp v)) u ∧
        deriv (deriv fun v : ℝ ↦ f (Real.exp v)) u ≤ 2 * K := fun u hu ↦
    ⟨le_of_lt (by
      rw [(hasDerivAt_deriv_comp_exp hf (hIcc hu)).deriv]
      exact mul_pos (mul_pos (by norm_num) (Real.exp_pos _))
        (hlap (Real.exp u) ⟨Real.exp_pos u, hIcc hu⟩)), hK_ub u hu⟩
  have hclean : ∀ q : ℝ, q ≤ 1 →
      q ≤ 2 / ((N : ℝ) * η * τ) * Real.exp (-(3 / 8) * ((N : ℝ) * η * τ)) →
      q ≤ Real.exp 1 * Real.exp (-(3 / 8) * (N : ℝ) * η * τ) := fun q hq1 hraw ↦ by
    refine (?_ : q ≤ Real.exp 1 * Real.exp (-(3 / 8) * ((N : ℝ) * η * τ))).trans_eq (by ring_nf)
    rcases le_or_gt 2 ((N : ℝ) * η * τ) with hx2 | hx2
    · exact hraw.trans (mul_le_mul_of_nonneg_right
        (((div_le_one (by positivity)).mpr hx2).trans (Real.one_le_exp zero_le_one))
        (Real.exp_pos _).le)
    · exact hq1.trans ((Real.one_le_exp (by linarith)).trans_eq (Real.exp_add _ _))
  have hden_box : ∀ x₁ x₂ : ℝ, x₁ < x₂ → x₂ - x₁ = τ / 2 →
      Ioo x₁ x₂ ⊆ Icc (s_a - δ) (s_a + δ) →
      (∀ s ∈ Ioo x₁ x₂, ψ s ≤ ψ s_a - (3 / 8) * η * τ) →
      (τ / 2) * (Real.exp (-(N : ℝ) * ψ s_a) * Real.exp ((3 / 8) * ((N : ℝ) * η * τ))) ≤
        ∫ s in logDomain R_max, w s := fun x₁ x₂ hx hlen hsub hψ ↦ by
    let c_lb := Real.exp (-(N : ℝ) * ψ s_a) * Real.exp ((3 / 8) * ((N : ℝ) * η * τ))
    have h1 : ∫ _ in Ioo x₁ x₂, c_lb ≤ ∫ s in Ioo x₁ x₂, w s :=
      setIntegral_mono_on (integrableOn_const (hs := by simp)) (hint_U.mono_set (hsub.trans hIcc))
        measurableSet_Ioo fun s hs ↦ by
          dsimp [c_lb, w]; rw [← Real.exp_add]
          exact Real.exp_le_exp.mpr (by have := hψ s hs; nlinarith)
    have h2 : ∫ s in Ioo x₁ x₂, w s ≤ ∫ s in logDomain R_max, w s :=
      setIntegral_mono_set hint_U (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
        (Eventually.of_forall (hsub.trans hIcc))
    rw [setIntegral_const, Real.volume_real_Ioo, max_eq_left (by linarith), hlen, smul_eq_mul] at h1
    exact h1.trans h2
  have hdiv_alg : (Real.exp (-(N : ℝ) * ψ s_a) / ((N : ℝ) * η)) /
      ((τ / 2) * (Real.exp (-(N : ℝ) * ψ s_a) * Real.exp ((3 / 8) * ((N : ℝ) * η * τ)))) =
      2 / ((N : ℝ) * η * τ) * Real.exp (-(3 / 8) * ((N : ℝ) * η * τ)) := by
    rw [show -(3 / 8) * ((N : ℝ) * η * τ) = -((3 / 8) * ((N : ℝ) * η * τ)) by ring, Real.exp_neg]
    field_simp [(Real.exp_pos _).ne', hNR_pos.ne', hη.ne', hτ_pos.ne']
  have hexp_half := integrableOn_exp_neg_abs_half (mul_pos hNR_pos hη) s_a
  have hcm1 : IntegrableOn (fun s ↦ Real.exp (-(N : ℝ) * ψ s_a) *
      Real.exp (-((N : ℝ) * η * (s - s_a)))) (Ioi s_a) volume := hexp_half.1.1.const_mul _
  have hcm2 : IntegrableOn (fun s ↦ Real.exp (-(N : ℝ) * ψ s_a) *
      Real.exp (-((N : ℝ) * η * (s_a - s)))) (Iio s_a) volume := hexp_half.2.1.const_mul _
  constructor
  · intro hα
    have hα' : α ≤ deriv (fun v : ℝ ↦ f (Real.exp v)) s_a - η := hα
    have hq1 : upperTruncMoment N g m a / planarMoment N g m ≤ 1 := by
      rw [div_le_one hpm_pos, planarMoment_eq_lowerTruncMoment_add_upperTruncMoment ha.le hint_m]
      linarith [lowerTruncMoment_nonneg N g m a]
    refine hclean _ hq1 ?_
    have hnum_ub : ∫ s in logDomain R_max ∩ Ioi s_a, w s ≤
        Real.exp (-(N : ℝ) * ψ s_a) / ((N : ℝ) * η) := by
      have h1 : ∫ s in logDomain R_max ∩ Ioi s_a, w s ≤
          ∫ s in logDomain R_max ∩ Ioi s_a,
            Real.exp (-(N : ℝ) * ψ s_a) * Real.exp (-((N : ℝ) * η * (s - s_a))) := by
        refine setIntegral_mono_on (hint_U.mono_set inter_subset_left)
          (hcm1.mono_set inter_subset_right)
          ((logDomain_open_convex R_max).1.measurableSet.inter measurableSet_Ioi) fun s hs ↦ ?_
        have htan := tangent_le_logProfile hf hlap hs_a hs.1
        have hψ_ge : ψ s_a + η * (s - s_a) ≤ ψ s := by dsimp [ψ]; nlinarith [sub_pos.mpr hs.2]
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
      have h2 : ∫ s in logDomain R_max ∩ Ioi s_a,
            Real.exp (-(N : ℝ) * ψ s_a) * Real.exp (-((N : ℝ) * η * (s - s_a))) ≤
          ∫ s in Ioi s_a,
            Real.exp (-(N : ℝ) * ψ s_a) * Real.exp (-((N : ℝ) * η * (s - s_a))) :=
        setIntegral_mono_set hcm1 (Eventually.of_forall fun _ ↦ by positivity)
          (Eventually.of_forall fun _ hs ↦ hs.2)
      have h3 : ∫ s in Ioi s_a,
            Real.exp (-(N : ℝ) * ψ s_a) * Real.exp (-((N : ℝ) * η * (s - s_a))) =
          Real.exp (-(N : ℝ) * ψ s_a) / ((N : ℝ) * η) := by
        rw [integral_const_mul, hexp_half.1.2]; ring
      exact h1.trans (h2.trans_eq h3)
    have hden_lb := hden_box (s_a - τ) (s_a - τ / 2) (by linarith) (by ring)
      (fun _ hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩)
      fun s hs ↦ by
        have htay := (taylor_quadratic_bounds_logProfile hf hIcc hAB (s₀ := s_a) (s := s)
          ⟨by linarith, by linarith⟩ ⟨by linarith [hs.1], by linarith [hs.2]⟩).2
        have hv1 : τ / 2 < s_a - s := by linarith [hs.2]
        have hv2 : s_a - s < τ := by linarith [hs.1]
        have hsq : (2 * K) / 2 * (s - s_a) ^ 2 ≤ (η / 4) * (s_a - s) :=
          (by ring : (2 * K) / 2 * (s - s_a) ^ 2 = (K * (s_a - s)) * (s_a - s)).trans_le
            ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv2.le hK.le)
              (by linarith)).trans (mul_le_mul_of_nonneg_right hKτ (by linarith)))
        dsimp [ψ]; nlinarith
    rw [hmom_eq.2.2, hmom_eq.1, mul_div_mul_left _ _ two_ne_zero]
    exact (div_le_div₀ (by positivity) hnum_ub (by positivity) hden_lb).trans_eq hdiv_alg
  · intro hα
    have hα' : deriv (fun v : ℝ ↦ f (Real.exp v)) s_a + η ≤ α := hα
    have hp1 : lowerTruncMoment N g m a / planarMoment N g m ≤ 1 := by
      rw [div_le_one hpm_pos, planarMoment_eq_lowerTruncMoment_add_upperTruncMoment ha.le hint_m]
      linarith [upperTruncMoment_nonneg N g m a]
    refine hclean _ hp1 ?_
    have hnum_ub : ∫ s in Iio s_a, w s ≤ Real.exp (-(N : ℝ) * ψ s_a) / ((N : ℝ) * η) := by
      have h1 : ∫ s in Iio s_a, w s ≤
          ∫ s in Iio s_a,
            Real.exp (-(N : ℝ) * ψ s_a) * Real.exp (-((N : ℝ) * η * (s_a - s))) := by
        refine setIntegral_mono_on (hint_U.mono_set (Iio_subset_logDomain hs_a))
          hcm2 measurableSet_Iio fun s hs ↦ ?_
        have htan := tangent_le_logProfile hf hlap hs_a (Iio_subset_logDomain hs_a hs)
        have hψ_ge : ψ s_a + η * (s_a - s) ≤ ψ s := by dsimp [ψ]; nlinarith [sub_pos.mpr hs]
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
      rw [integral_const_mul, hexp_half.2.2] at h1
      exact h1.trans_eq (by ring)
    have hden_lb := hden_box (s_a + τ / 2) (s_a + τ) (by linarith) (by ring)
      (fun _ hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩)
      fun s hs ↦ by
        have htay := (taylor_quadratic_bounds_logProfile hf hIcc hAB (s₀ := s_a) (s := s)
          ⟨by linarith, by linarith⟩ ⟨by linarith [hs.1], by linarith [hs.2]⟩).2
        have hv1 : τ / 2 < s - s_a := by linarith [hs.1]
        have hv2 : s - s_a < τ := by linarith [hs.2]
        have hsq : (2 * K) / 2 * (s - s_a) ^ 2 ≤ (η / 4) * (s - s_a) :=
          (by ring : (2 * K) / 2 * (s - s_a) ^ 2 = (K * (s - s_a)) * (s - s_a)).trans_le
            ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv2.le hK.le)
              (by linarith)).trans (mul_le_mul_of_nonneg_right hKτ (by linarith)))
        dsimp [ψ]; nlinarith
    rw [hmom_eq.2.1, hmom_eq.1, mul_div_mul_left _ _ two_ne_zero]
    exact (div_le_div₀ (by positivity) hnum_ub (by positivity) hden_lb).trans_eq hdiv_alg

/-- Positive margin past $s = 0$ inside `logDomain R_max` whenever $1 < R_{\max}$. -/
theorem exists_radius_delta {R_max : EReal} (hR : (1 : EReal) < R_max) :
    ∃ S_max : ℝ, 0 < S_max ∧ Iic S_max ⊆ logDomain R_max := by
  cases R_max using EReal.rec with
  | bot => exact absurd hR (by simp)
  | coe R₀ =>
    have hR₀ : 1 < R₀ := by exact_mod_cast hR
    refine ⟨Real.log R₀ / 2, half_pos (Real.log_pos hR₀), fun s hs ↦ ?_⟩
    simp only [logDomain, mem_ofPred_eq, EReal.coe_lt_coe_iff]
    exact (Real.lt_log_iff_exp_lt (zero_lt_one.trans hR₀)).mp
      (lt_of_le_of_lt hs (half_lt_self (Real.log_pos hR₀)))
  | top => exact ⟨1, zero_lt_one, fun _ _ ↦ EReal.coe_lt_top _⟩

/-- Exponential decay $C e^{-c N} \to 0$ as $N \to \infty$ for $c > 0$. -/
theorem tendsto_exp_neg_natCast_mul {c : ℝ} (hc : 0 < c) (C : ℝ) :
    Tendsto (fun N : ℕ ↦ C * Real.exp (-(c * (N : ℝ)))) atTop (𝓝 0) := by
  have hlin : Tendsto (fun N : ℕ ↦ -(c * (N : ℝ))) atTop atBot :=
    tendsto_neg_atTop_atBot.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hc)
  simpa using (Real.tendsto_exp_atBot.comp hlin).const_mul C

/-! ### 3. Macroscopic expected-count limit -/

/-- Macroscopic expected-count limit: for any $a \in (0, 1]$ and symmetry index $d \ge 1$
($\beta = 2 d$), $\frac{1}{N} \sum_{j=0}^{N-1} \frac{h_{m_j, 1}(a)}{h_{m_j}} \to
\frac{a g_{\mathrm{lim}}'(a)}{2 d}$ as $N \to \infty$. -/
theorem tendsto_momentMeanSum_div_natCast {d : ℕ} {gseq : ℕ → ℝ → EReal} {gLim : ℝ → ℝ}
    (hd : 1 ≤ d) (h : IsSuitablePotential (2 * (d : ℝ)) gseq gLim)
    {a : ℝ} (ha : a ∈ Set.Ioc (0 : ℝ) 1) :
    Tendsto (fun N : ℕ ↦ momentMeanSum d N (gseq N) a / (N : ℝ))
      atTop (𝓝 (a * deriv gLim a / (2 * (d : ℝ)))) := by
  let β : ℝ := 2 * (d : ℝ); have hβ_pos : 0 < β := by positivity
  let μ : ℝ := a * deriv gLim a; have hμ_pos : 0 < μ := h.mul_deriv_pos ha
  have hμ_le_β : μ ≤ β := by
    rcases eq_or_lt_of_le ha.2 with rfl | hlt
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, ⟨_, hone⟩, _⟩ := h; simp [μ, β, hone]
    · exact (h.mul_deriv_lt_beta ⟨ha.1, hlt⟩).le
  let θ : ℝ := μ / β; have hθ_pos : 0 < θ := div_pos hμ_pos hβ_pos
  have hθ_le1 : θ ≤ 1 := (div_le_one hβ_pos).mpr hμ_le_β
  have h_suit := h
  obtain ⟨R_max, fseq, hR, _, hcoe, htop, _, _, ⟨hc2Lim, hc2N⟩, _, hlapN, _, hunif⟩ := h
  obtain ⟨S_max, hS_pos, hIic_U⟩ := exists_radius_delta hR
  let s_a : ℝ := Real.log a
  have hs_a_nonpos : s_a ≤ 0 := Real.log_nonpos ha.1.le ha.2
  have hIcc_U : Icc (s_a - S_max) (s_a + S_max) ⊆ logDomain R_max := fun _ hs ↦
    hIic_U (show _ ≤ S_max by linarith [hs.2])
  have hunif_log := tendstoUniformlyOn_logProfile hc2Lim hc2N hunif
    (by linarith : s_a - S_max ≤ s_a + S_max) (hIcc_U ⟨by linarith, le_rfl⟩)
  obtain ⟨u_max, _, hmax_d2⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (by linarith : s_a - S_max ≤ s_a + S_max))
    ((continuousOn_deriv2_comp_exp hc2Lim).mono hIcc_U)
  let K : ℝ := max 1 (deriv (deriv fun v ↦ gLim (Real.exp v)) u_max + 1)
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hev_K : ∀ᶠ N : ℕ in atTop, ∀ u ∈ Icc (s_a - S_max) (s_a + S_max),
      deriv (deriv fun v ↦ fseq N (Real.exp v)) u ≤ 2 * K := by
    filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hunif_log.2) 1 zero_lt_one] with N hN u hu
    have hd2 := hN u hu; rw [Real.dist_eq] at hd2
    have hK_ge : deriv (deriv fun v ↦ gLim (Real.exp v)) u_max + 1 ≤ K := le_max_right _ _
    have hu_le : deriv (deriv fun v ↦ gLim (Real.exp v)) u ≤
        deriv (deriv fun v ↦ gLim (Real.exp v)) u_max := hmax_d2 hu
    linarith [abs_lt.mp hd2, hK_pos]
  have hderiv_sa : deriv (fun v ↦ gLim (Real.exp v)) s_a = μ := by
    rw [(hasDerivAt_comp_exp hc2Lim (hIcc_U ⟨by linarith, by linarith⟩)).deriv, Real.exp_log ha.1]
  have hmj_eq (j : ℕ) : ((2 * (d * j + (d - 1)) + 2 : ℕ) : ℝ) = β * ((j + 1 : ℕ) : ℝ) := by
    have hnat : 2 * (d * j + (d - 1)) + 2 = 2 * d * (j + 1) := by
      have : 2 * (d - 1) + 2 = 2 * d := by omega
      linarith
    rw [hnat]; push_cast [β]; ring
  rw [tendsto_order]
  constructor
  · intro b hb
    let ε : ℝ := min ((θ - b) / 2) θ
    have hε_pos : 0 < ε := lt_min (half_pos (sub_pos.mpr hb)) hθ_pos
    have hε_le_θ : ε ≤ θ := min_le_right _ _
    have hb_lt_mid : b < θ - ε / 2 := by
      have : ε ≤ (θ - b) / 2 := min_le_left _ _
      linarith
    let η : ℝ := ε / 4 * β; have hη_pos : 0 < η := by positivity
    let τ : ℝ := min S_max (η / (4 * K)); have hτ_pos : 0 < τ := lt_min hS_pos (by positivity)
    have hexp_tend : Tendsto
        (fun N : ℕ ↦ Real.exp 1 * Real.exp (-(3 / 8) * (N : ℝ) * η * τ)) atTop (𝓝 0) :=
      (tendsto_exp_neg_natCast_mul (by positivity : 0 < (3 / 8) * η * τ) (Real.exp 1)).congr
        fun N ↦ by congr 2; ring
    have hlim_lb : Tendsto
        (fun N : ℕ ↦ (θ - ε / 2 - 1 / (N : ℝ)) *
          (1 - Real.exp 1 * Real.exp (-(3 / 8) * (N : ℝ) * η * τ))) atTop (𝓝 (θ - ε / 2)) := by
      have h1 : Tendsto (fun N : ℕ ↦ θ - ε / 2 - 1 / (N : ℝ)) atTop (𝓝 (θ - ε / 2 - 0)) :=
        tendsto_const_nhds.sub
          ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
      rw [sub_zero] at h1
      simpa using h1.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hexp_tend)
    filter_upwards [eventually_ge_atTop 1, hev_K,
      (Metric.tendstoUniformlyOn_iff.mp hunif_log.1) η hη_pos,
      hexp_tend.eventually (eventually_lt_nhds zero_lt_one),
      hlim_lb.eventually (eventually_gt_nhds hb_lt_mid)]
      with N hN hNK hN_d1 hE_lt1 hN_lb
    have hNR_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hd1_sa : |deriv (fun v ↦ fseq N (Real.exp v)) s_a - μ| < η := by
      have h1 := hN_d1 s_a ⟨by linarith, by linarith⟩
      rw [Pi.zero_apply, dist_zero_left, hderiv_sa, Real.norm_eq_abs, abs_mul,
        abs_of_pos (Real.sqrt_pos.mpr hNR_pos)] at h1
      exact lt_of_le_of_lt
        (le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_sqrt.mpr (by exact_mod_cast hN))) h1
    let y : ℝ := (N : ℝ) * (θ - ε / 2); have hy_pos : 0 < y := mul_pos hNR_pos (by linarith)
    have hfloor_le : ⌊y⌋₊ ≤ N := by
      simpa using Nat.floor_mono (mul_le_of_le_one_right hNR_pos.le (by linarith) : y ≤ (N : ℝ))
    let E_N : ℝ := Real.exp 1 * Real.exp (-(3 / 8) * (N : ℝ) * η * τ)
    have hterm_lb : ∀ j ∈ Finset.range ⌊y⌋₊,
        1 - E_N ≤ lowerTruncMoment N (gseq N) (d * j + (d - 1)) a /
          planarMoment N (gseq N) (d * j + (d - 1)) := fun j hj ↦ by
      let m := d * j + (d - 1); have hmom := h_suit.hasFiniteMoments hN (m + 1)
      have hint_m :=
        ((hasFiniteMoments_iff N (m + 1) (gseq N)).mp hmom).2 m (Nat.lt_succ_self m) |>.1
      have hα_le : ((2 * m + 2 : ℕ) : ℝ) / (N : ℝ) ≤
          deriv (fun v ↦ fseq N (Real.exp v)) s_a - η := by
        rw [hmj_eq j]
        have hj_le : ((j + 1 : ℕ) : ℝ) ≤ y :=
          (Nat.cast_le.mpr (Finset.mem_range.mp hj)).trans (Nat.floor_le hy_pos.le)
        have h1 : β * ((j + 1 : ℕ) : ℝ) / (N : ℝ) ≤ β * (θ - ε / 2) :=
          (div_le_iff₀ hNR_pos).mpr ((mul_le_mul_of_nonneg_left hj_le hβ_pos.le).trans_eq
            (by dsimp [y]; ring))
        have h2 : β * (θ - ε / 2) = μ - 2 * η := by dsimp [θ, η]; field_simp [hβ_pos.ne']; ring
        linarith [abs_lt.mp hd1_sa]
      have hq := (tailRatio_le_exp hN (hcoe N hN) (htop N hN) (hc2N N hN) (hlapN N hN) m hmom
        ha.1 hS_pos hK_pos hη_pos hIcc_U hNK).1 hα_le
      have hpq : lowerTruncMoment N (gseq N) m a / planarMoment N (gseq N) m +
          upperTruncMoment N (gseq N) m a / planarMoment N (gseq N) m = 1 := by
        rw [← add_div, ← planarMoment_eq_lowerTruncMoment_add_upperTruncMoment ha.1.le hint_m,
          div_self (hmom.planarMoment_pos (Nat.lt_succ_self m)).ne']
      linarith
    have hsum_lb : (⌊y⌋₊ : ℝ) * (1 - E_N) ≤ momentMeanSum d N (gseq N) a := by
      have h1 : (⌊y⌋₊ : ℝ) * (1 - E_N) ≤ ∑ j ∈ Finset.range ⌊y⌋₊,
          lowerTruncMoment N (gseq N) (d * j + (d - 1)) a /
            planarMoment N (gseq N) (d * j + (d - 1)) := by
        have hsum := Finset.sum_le_sum hterm_lb
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
        exact hsum
      exact h1.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hfloor_le)
        fun _ _ _ ↦ div_nonneg (lowerTruncMoment_nonneg _ _ _ _) (planarMoment_nonneg _ _ _))
    refine lt_of_lt_of_le hN_lb ((le_div_iff₀ hNR_pos).mpr ?_)
    rw [show (θ - ε / 2 - 1 / (N : ℝ)) * (1 - E_N) * (N : ℝ) = (y - 1) * (1 - E_N) by
      dsimp [y]; field_simp [hNR_pos.ne']]
    exact (mul_le_mul_of_nonneg_right (by linarith [Nat.lt_floor_add_one y])
      (by dsimp [E_N]; linarith)).trans hsum_lb
  · intro b hb
    let ε : ℝ := b - θ; have hε_pos : 0 < ε := sub_pos.mpr hb
    let η : ℝ := ε / 4 * β; have hη_pos : 0 < η := by positivity
    let τ : ℝ := min S_max (η / (4 * K)); have hτ_pos : 0 < τ := lt_min hS_pos (by positivity)
    have hexp_tend : Tendsto
        (fun N : ℕ ↦ Real.exp 1 * Real.exp (-(3 / 8) * (N : ℝ) * η * τ)) atTop (𝓝 0) :=
      (tendsto_exp_neg_natCast_mul (by positivity : 0 < (3 / 8) * η * τ) (Real.exp 1)).congr
        fun N ↦ by congr 2; ring
    filter_upwards [eventually_ge_atTop 1, hev_K,
      (Metric.tendstoUniformlyOn_iff.mp hunif_log.1) η hη_pos,
      hexp_tend.eventually (eventually_lt_nhds (half_pos hε_pos))] with N hN hNK hN_d1 hE_lt
    have hNR_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hd1_sa : |deriv (fun v ↦ fseq N (Real.exp v)) s_a - μ| < η := by
      have h1 := hN_d1 s_a ⟨by linarith, by linarith⟩
      rw [Pi.zero_apply, dist_zero_left, hderiv_sa, Real.norm_eq_abs, abs_mul,
        abs_of_pos (Real.sqrt_pos.mpr hNR_pos)] at h1
      exact lt_of_le_of_lt
        (le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_sqrt.mpr (by exact_mod_cast hN))) h1
    let x : ℝ := (N : ℝ) * (θ + ε / 2); have hx_pos : 0 < x := mul_pos hNR_pos (by positivity)
    let E_N : ℝ := Real.exp 1 * Real.exp (-(3 / 8) * (N : ℝ) * η * τ)
    let term : ℕ → ℝ := fun j ↦
      lowerTruncMoment N (gseq N) (d * j + (d - 1)) a / planarMoment N (gseq N) (d * j + (d - 1))
    have hsplit :=
      (Finset.sum_filter_add_sum_filter_not (Finset.range N) (fun j ↦ j < ⌊x⌋₊) term).symm
    have hpart1 : ∑ j ∈ (Finset.range N).filter (fun j ↦ j < ⌊x⌋₊), term j ≤ x := by
      have hle1 : ∀ j ∈ (Finset.range N).filter (fun j ↦ j < ⌊x⌋₊), term j ≤ 1 := fun j _ ↦ by
        let m := d * j + (d - 1); have hmom := h_suit.hasFiniteMoments hN (m + 1)
        rw [div_le_one (hmom.planarMoment_pos (Nat.lt_succ_self m)),
          planarMoment_eq_lowerTruncMoment_add_upperTruncMoment ha.1.le
            (((hasFiniteMoments_iff N (m + 1) (gseq N)).mp hmom).2 m (Nat.lt_succ_self m)).1]
        linarith [upperTruncMoment_nonneg N (gseq N) m a]
      have hcard : ((Finset.range N).filter (fun j ↦ j < ⌊x⌋₊)).card ≤ ⌊x⌋₊ :=
        (Finset.card_le_card fun _ hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2).trans_eq
          (Finset.card_range _)
      exact (Finset.sum_le_sum hle1).trans
        (by simpa using (Nat.cast_le.mpr hcard).trans (Nat.floor_le hx_pos.le))
    have hpart2 : ∑ j ∈ (Finset.range N).filter (fun j ↦ ¬ j < ⌊x⌋₊), term j ≤ (N : ℝ) * E_N := by
      have hleE : ∀ j ∈ (Finset.range N).filter (fun j ↦ ¬ j < ⌊x⌋₊), term j ≤ E_N := fun j hj ↦ by
        let m := d * j + (d - 1); have hmom := h_suit.hasFiniteMoments hN (m + 1)
        have hx_lt_j1 : x < ((j + 1 : ℕ) : ℝ) :=
          (Nat.lt_floor_add_one x).trans_le
            (by exact_mod_cast Nat.add_le_add_right (not_lt.mp (Finset.mem_filter.mp hj).2) 1)
        have hα_ge : deriv (fun v ↦ fseq N (Real.exp v)) s_a + η ≤
            ((2 * m + 2 : ℕ) : ℝ) / (N : ℝ) := by
          rw [hmj_eq j]
          have h1 : β * (θ + ε / 2) ≤ β * ((j + 1 : ℕ) : ℝ) / (N : ℝ) :=
            (le_div_iff₀ hNR_pos).mpr
              ((by dsimp [x]; ring : β * (θ + ε / 2) * (N : ℝ) = β * x).trans_le
                (mul_le_mul_of_nonneg_left hx_lt_j1.le hβ_pos.le))
          have h2 : β * (θ + ε / 2) = μ + 2 * η := by dsimp [θ, η]; field_simp [hβ_pos.ne']; ring
          linarith [abs_lt.mp hd1_sa]
        exact (tailRatio_le_exp hN (hcoe N hN) (htop N hN) (hc2N N hN) (hlapN N hN) m hmom
          ha.1 hS_pos hK_pos hη_pos hIcc_U hNK).2 hα_ge
      have hcard : ((Finset.range N).filter (fun j ↦ ¬ j < ⌊x⌋₊)).card ≤ N :=
        (Finset.card_filter_le _ _).trans_eq (Finset.card_range N)
      have hEN_nn : 0 ≤ E_N := by dsimp [E_N]; positivity
      exact (Finset.sum_le_sum hleE).trans
        (by simpa [nsmul_eq_mul] using mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) hEN_nn)
    rw [div_lt_iff₀ hNR_pos]
    have htot : momentMeanSum d N (gseq N) a ≤ x + (N : ℝ) * E_N := by
      change ∑ j ∈ Finset.range N, term j ≤ _; rw [hsplit]; exact add_le_add hpart1 hpart2
    have hNE : (N : ℝ) * E_N < (N : ℝ) * (ε / 2) := mul_lt_mul_of_pos_left hE_lt hNR_pos
    have hxb : x + (N : ℝ) * (ε / 2) = b * (N : ℝ) := by dsimp [x, ε]; ring
    linarith

end Papers.arxiv_2206_08815
