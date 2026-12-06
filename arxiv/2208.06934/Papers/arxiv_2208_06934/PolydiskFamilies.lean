module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Chuaqui, Rodrigo Hernández,
   "Families of Homomorphic Mappings in the Polydisk", arXiv:2208.06934,
   https://arxiv.org/abs/2208.06934. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
public import Papers.arxiv_2208_06934.Preliminaries

import PaperLib.Analysis.SeveralComplexVariables.Marty
import PaperLib.Analysis.SeveralComplexVariables.SphericalDerivative
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Algebra.IsUniformGroup.Basic
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.Algebra
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.UniformLimit

/-!
# Analytical Infrastructure for Holomorphic Families on the Polydisk

This module supplies the multivariate normal-families, Weierstrass convergence, contraction-mapping
covering, and radial Gronwall PDE estimates used in Sections 3 and 4 of Martin Chuaqui and Rodrigo
Hernández, *Families of Homomorphic Mappings in the Polydisk* (`arXiv:2208.06934`), proved in Lean
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2208_06934.tendstoLocallyUniformlyOn_subseq_of_bounded_polydiskR`,
  `Papers.arxiv_2208_06934.tendstoLocallyUniformlyOn_tuple_subseq_of_bounded_polydiskR`:
  Montel compactness on scaled polydisks `polydiskR n r` for scalar sequences and finite tuples.
* `Papers.arxiv_2208_06934.differentiableOn_of_tendstoLocallyUniformlyOn`,
  `Papers.arxiv_2208_06934.tendstoLocallyUniformlyOn_fderiv`,
  `Papers.arxiv_2208_06934.tendstoLocallyUniformlyOn_cPartial`,
  `Papers.arxiv_2208_06934.tendstoLocallyUniformlyOn_cPartial2`,
  `Papers.arxiv_2208_06934.tendsto_jacMatrix_of_tendstoLocallyUniformlyOn`,
  `Papers.arxiv_2208_06934.tendsto_complexJacobian_of_tendstoLocallyUniformlyOn`,
  `Papers.arxiv_2208_06934.tendsto_schwarzianCoeff_of_tendstoLocallyUniformlyOn`,
  `Papers.arxiv_2208_06934.tendsto_schwarzianZeroCoeff_of_tendstoLocallyUniformlyOn`:
  Weierstrass locally uniform convergence of derivatives, Jacobians, and Schwarzian coefficients.
* `Papers.arxiv_2208_06934.exists_mem_closedBall_eq_of_norm_fderiv_sub_id_le`,
  `Papers.arxiv_2208_06934.uniformCoveringRadius`,
  `Papers.arxiv_2208_06934.euclidBall_subset_image_of_uniform_bound`,
  `Papers.arxiv_2208_06934.exists_euclidBall_subset_image_of_uniform_bound`:
  uniform Euclidean ball covering via Banach's contraction mapping theorem and Cauchy estimates.
* `Papers.arxiv_2208_06934.pdeGronwallConst`,
  `Papers.arxiv_2208_06934.pde_solution_norm_sq_add_grad_le`,
  `Papers.arxiv_2208_06934.exists_pde_solution_norm_sq_add_grad_le`:
  explicit radial Gronwall bound for solutions of `SchwarzianPDE` on concentric balls.

## Source correspondence

* Analytical infrastructure supporting compactness, covering, and solution bounds in Sections 3
  and 4 of `arXiv:2208.06934`.

## Formalization Notes

None in this supporting analytical module.
-/

public section

noncomputable section

open Complex Filter Function Metric Set Topology
open scoped NNReal Topology

namespace Papers.arxiv_2208_06934

/-! ### Montel Compactness on `polydiskR n r` -/

private lemma tendstoLocallyUniformlyOn_subseq {α β : Type*} [TopologicalSpace α] [UniformSpace β]
    {F : ℕ → α → β} {g : α → β} {s : Set α}
    (hconv : TendstoLocallyUniformlyOn F g Filter.atTop s)
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ) :
    TendstoLocallyUniformlyOn (fun k ↦ F (ψ k)) g Filter.atTop s := by
  intro u hu x hx
  obtain ⟨t, ht, hev⟩ := hconv u hu x hx
  exact ⟨t, ht, hψ.tendsto_atTop.eventually hev⟩

/-- **Montel compactness on a polydisk**: if a sequence of holomorphic scalar functions on
`polydiskR n r` (`0 < r`) is uniformly bounded on every smaller concentric polydisk
`polydiskR n ρ` (`0 < ρ < r`), then it admits a strictly monotone subsequence converging locally
uniformly on `polydiskR n r` to a holomorphic function. -/
theorem tendstoLocallyUniformlyOn_subseq_of_bounded_polydiskR {n : ℕ} {r : ℝ} (hr : 0 < r)
    {F : ℕ → (Fin n → ℂ) → ℂ} (hF : ∀ m, DifferentiableOn ℂ (F m) (polydiskR n r))
    (hbd : ∀ ρ ∈ Set.Ioo 0 r, ∃ M : ℝ, ∀ m, ∀ z ∈ polydiskR n ρ, ‖F m z‖ ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ g : (Fin n → ℂ) → ℂ, DifferentiableOn ℂ g (polydiskR n r) ∧
        TendstoLocallyUniformlyOn (fun k ↦ F (φ k)) g Filter.atTop (polydiskR n r) := by
  have hU : IsOpen (polydiskR n r) := isOpen_polydiskR n r
  have hconn : IsPreconnected (polydiskR n r) := (convex_polydiskR n r).isPreconnected
  have hbd_sph : ∀ K ⊆ polydiskR n r, IsCompact K →
      ∃ M : ℝ, ∀ m, ∀ z ∈ K, Complex.sphericalDeriv (F m) z ≤ M := by
    intro K hKU hK
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · exact ⟨0, fun _ _ hz ↦ False.elim (by simp at hz)⟩
    · obtain ⟨zmax, hzmax_K, hmax⟩ := hK.exists_isMaxOn hKne continuous_norm.continuousOn
      have hzmax_lt : ‖zmax‖ < r := by
        simpa only [polydiskR_def, mem_ball_zero_iff] using hKU hzmax_K
      let ρ : ℝ := (‖zmax‖ + r) / 2
      have hρ_pos : 0 < ρ := by
        have := norm_nonneg zmax
        dsimp only [ρ]
        linarith
      have hρ_lt : ρ < r := by dsimp only [ρ]; linarith
      let δ : ℝ := (r - ‖zmax‖) / 2
      have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
      obtain ⟨M, hM⟩ := hbd ρ ⟨hρ_pos, hρ_lt⟩
      refine ⟨2 * M / δ, fun m z hz ↦ ?_⟩
      have hz_le : ‖z‖ ≤ ‖zmax‖ := hmax hz
      have hball_sub : Metric.ball z δ ⊆ polydiskR n ρ := by
        intro y hy
        rw [polydiskR_def, mem_ball_zero_iff]
        rw [Metric.mem_ball, dist_eq_norm] at hy
        calc ‖y‖ = ‖(y - z) + z‖ := by congr 1; abel
          _ ≤ ‖y - z‖ + ‖z‖ := norm_add_le _ _
          _ < δ + ‖zmax‖ := by linarith
          _ = ρ := by dsimp only [δ, ρ]; ring
      have hsub_r : polydiskR n ρ ⊆ polydiskR n r := by
        rw [polydiskR_def, polydiskR_def]
        exact Metric.ball_subset_ball hρ_lt.le
      have hm_diff : DifferentiableOn ℂ (F m) (Metric.ball z δ) :=
        (hF m).mono (hball_sub.trans hsub_r)
      have hm_bd : ∀ y ∈ Metric.ball z δ, ‖F m y‖ ≤ M := fun y hy ↦ hM m y (hball_sub hy)
      have hfd_le : ‖fderiv ℂ (F m) z‖ ≤ 2 * M / δ :=
        TauCeti.norm_fderiv_le_of_forall_mem_ball_norm_le hm_diff hδ_pos hm_bd
      have hden : (1 : ℝ) ≤ 1 + ‖F m z‖ ^ 2 := by nlinarith [sq_nonneg ‖F m z‖]
      calc Complex.sphericalDeriv (F m) z
          = ‖fderiv ℂ (F m) z‖ / (1 + ‖F m z‖ ^ 2) := Complex.sphericalDeriv_def _ _
        _ ≤ ‖fderiv ℂ (F m) z‖ / 1 :=
            div_le_div_of_nonneg_left (norm_nonneg _) zero_lt_one hden
        _ = ‖fderiv ℂ (F m) z‖ := div_one _
        _ ≤ 2 * M / δ := hfd_le
  obtain ⟨φ, hφ, hconv | hdiv⟩ :=
    Complex.exists_subseq_marty_of_bounded_sphericalDeriv hU hconn hF hbd_sph
  · exact ⟨φ, hφ, hconv⟩
  · exfalso
    have hhalf_mem : r / 2 ∈ Set.Ioo 0 r := ⟨half_pos hr, half_lt_self hr⟩
    obtain ⟨M₀, hM₀⟩ := hbd (r / 2) hhalf_mem
    have h0_half : (0 : Fin n → ℂ) ∈ polydiskR n (r / 2) := zero_mem_polydiskR (half_pos hr)
    have h0_sub : ({(0 : Fin n → ℂ)} : Set (Fin n → ℂ)) ⊆ polydiskR n r :=
      singleton_subset_iff.mpr (zero_mem_polydiskR hr)
    obtain ⟨k, hk⟩ := (hdiv (M₀ + 1) {(0 : Fin n → ℂ)} h0_sub isCompact_singleton).exists
    have h1 := hk 0 (mem_singleton 0)
    have h2 := hM₀ (φ k) 0 h0_half
    linarith

/-- **Simultaneous Montel compactness for finite tuples**: given `m` sequences of holomorphic
functions `U k a` on `polydiskR n r` (`0 < r`) uniformly bounded on every smaller polydisk
`polydiskR n ρ` (`0 < ρ < r`), there exist a common strictly monotone subsequence `φ` and
holomorphic limits `G a` such that `U (φ k) a → G a` locally uniformly on `polydiskR n r` for
every `a : Fin m`. -/
theorem tendstoLocallyUniformlyOn_tuple_subseq_of_bounded_polydiskR {n m : ℕ} {r : ℝ}
    (hr : 0 < r) {U : ℕ → Fin m → (Fin n → ℂ) → ℂ}
    (hU : ∀ a m', DifferentiableOn ℂ (U m' a) (polydiskR n r))
    (hbd : ∀ ρ ∈ Set.Ioo 0 r, ∃ M : ℝ, ∀ m' a, ∀ z ∈ polydiskR n ρ, ‖U m' a z‖ ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ G : Fin m → (Fin n → ℂ) → ℂ, ∀ a,
        DifferentiableOn ℂ (G a) (polydiskR n r) ∧
          TendstoLocallyUniformlyOn (fun k ↦ U (φ k) a) (G a) Filter.atTop (polydiskR n r) := by
  induction m with
  | zero =>
      exact ⟨id, strictMono_id, fun a ↦ Fin.elim0 a, fun a ↦ Fin.elim0 a⟩
  | succ m ih =>
      have hU_head : ∀ a : Fin m, ∀ m', DifferentiableOn ℂ (U m' a.castSucc) (polydiskR n r) :=
        fun a m' ↦ hU a.castSucc m'
      have hbd_head : ∀ ρ ∈ Set.Ioo 0 r,
          ∃ M : ℝ, ∀ m' (a : Fin m), ∀ z ∈ polydiskR n ρ, ‖U m' a.castSucc z‖ ≤ M := by
        intro ρ hρ
        obtain ⟨M, hM⟩ := hbd ρ hρ
        exact ⟨M, fun m' a z hz ↦ hM m' a.castSucc z hz⟩
      obtain ⟨φ₁, hφ₁, G₁, hG₁⟩ := ih (U := fun k a ↦ U k a.castSucc) hU_head hbd_head
      have hU_last : ∀ k, DifferentiableOn ℂ (U (φ₁ k) (Fin.last m)) (polydiskR n r) :=
        fun k ↦ hU (Fin.last m) (φ₁ k)
      have hbd_last : ∀ ρ ∈ Set.Ioo 0 r,
          ∃ M : ℝ, ∀ k, ∀ z ∈ polydiskR n ρ, ‖U (φ₁ k) (Fin.last m) z‖ ≤ M := by
        intro ρ hρ
        obtain ⟨M, hM⟩ := hbd ρ hρ
        exact ⟨M, fun k z hz ↦ hM (φ₁ k) (Fin.last m) z hz⟩
      obtain ⟨ψ, hψ, g_last, hg_last_diff, hg_last_conv⟩ :=
        tendstoLocallyUniformlyOn_subseq_of_bounded_polydiskR hr hU_last hbd_last
      refine ⟨φ₁ ∘ ψ, hφ₁.comp hψ, Fin.lastCases g_last G₁, ?_⟩
      intro a
      refine Fin.lastCases ?_ ?_ a
      · simpa only [Fin.lastCases_last, Function.comp_apply] using
          ⟨hg_last_diff, hg_last_conv⟩
      · intro b
        simpa only [Fin.lastCases_castSucc, Function.comp_apply] using
          ⟨(hG₁ b).1, tendstoLocallyUniformlyOn_subseq (hG₁ b).2 hψ⟩

/-! ### Derivative and Schwarzian Convergence under Locally Uniform Convergence -/

/-- Locally uniform limits of holomorphic functions on an open subset of `ℂⁿ` are holomorphic. -/
theorem differentiableOn_of_tendstoLocallyUniformlyOn {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {Ω : Set (Fin n → ℂ)} (hΩ : IsOpen Ω) {F : ℕ → (Fin n → ℂ) → E} {g : (Fin n → ℂ) → E}
    (hF : ∀ k, DifferentiableOn ℂ (F k) Ω)
    (hconv : TendstoLocallyUniformlyOn F g Filter.atTop Ω) :
    DifferentiableOn ℂ g Ω := by
  intro x hx
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hΩ x hx
  have hcpt : IsCompact (Metric.closedBall x (r / 2)) := isCompact_closedBall x (r / 2)
  have hsub_closed : Metric.closedBall x (r / 2) ⊆ Ω :=
    (Metric.closedBall_subset_ball (by linarith)).trans hball
  have hunif : TendstoUniformlyOn F g Filter.atTop (Metric.closedBall x (r / 2)) :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact hΩ).mp hconv _ hsub_closed hcpt
  have hsub_ball : Metric.ball x (r / 2) ⊆ Ω :=
    Metric.ball_subset_closedBall.trans hsub_closed
  have hdiff_ball : DifferentiableOn ℂ g (Metric.ball x (r / 2)) :=
    (hunif.mono Metric.ball_subset_closedBall).differentiableOn
      (Eventually.of_forall fun k ↦ (hF k).mono hsub_ball) Metric.isOpen_ball
  exact (hdiff_ball.differentiableAt
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (half_pos hr)))).differentiableWithinAt

/-- **Weierstrass derivative convergence on open subsets of `ℂⁿ`**: if holomorphic maps
`F k : (Fin n → ℂ) → E` converge locally uniformly on an open set `Ω` to `g` (with `E` complete),
then their complex Fréchet derivatives `fderiv ℂ (F k)` converge locally uniformly on `Ω` to
`fderiv ℂ g`. -/
theorem tendstoLocallyUniformlyOn_fderiv {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {Ω : Set (Fin n → ℂ)} (hΩ : IsOpen Ω) {F : ℕ → (Fin n → ℂ) → E} {g : (Fin n → ℂ) → E}
    (hF : ∀ k, DifferentiableOn ℂ (F k) Ω)
    (hconv : TendstoLocallyUniformlyOn F g Filter.atTop Ω) :
    TendstoLocallyUniformlyOn (fun k ↦ fderiv ℂ (F k)) (fderiv ℂ g) Filter.atTop Ω := by
  have hg : DifferentiableOn ℂ g Ω := differentiableOn_of_tendstoLocallyUniformlyOn hΩ hF hconv
  refine tendstoLocallyUniformlyOn_of_forall_exists_nhds fun z₀ hz₀ ↦ ?_
  obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.mp hΩ z₀ hz₀
  have hsub_closed : Metric.closedBall z₀ (r₀ / 2) ⊆ Ω :=
    (Metric.closedBall_subset_ball (by linarith)).trans hball
  have hunif : TendstoUniformlyOn F g Filter.atTop (Metric.closedBall z₀ (r₀ / 2)) :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact hΩ).mp hconv _ hsub_closed
      (isCompact_closedBall z₀ (r₀ / 2))
  refine ⟨Metric.ball z₀ (r₀ / 4),
    nhdsWithin_le_nhds (Metric.ball_mem_nhds z₀ (by positivity)), ?_⟩
  rw [Metric.tendstoUniformlyOn_iff] at hunif ⊢
  intro ε hε
  have hr4 : 0 < r₀ / 4 := by positivity
  have hδ : 0 < ε * (r₀ / 4) / 4 := by positivity
  filter_upwards [hunif (ε * (r₀ / 4) / 4) hδ] with k hk z hz
  have hz_ball_sub : Metric.ball z (r₀ / 4) ⊆ Metric.closedBall z₀ (r₀ / 2) := by
    intro y hy
    rw [Metric.mem_closedBall, dist_eq_norm]
    rw [Metric.mem_ball, dist_eq_norm] at hy hz
    calc ‖y - z₀‖ = ‖(y - z) + (z - z₀)‖ := by congr 1; abel
      _ ≤ ‖y - z‖ + ‖z - z₀‖ := norm_add_le _ _
      _ ≤ r₀ / 4 + r₀ / 4 := by linarith
      _ = r₀ / 2 := by ring
  have hz_mem : z ∈ Ω := hsub_closed (hz_ball_sub (Metric.mem_ball_self hr4))
  have hsub_diff : DifferentiableOn ℂ (fun y ↦ F k y - g y) (Metric.ball z (r₀ / 4)) :=
    ((hF k).sub hg).mono (hz_ball_sub.trans hsub_closed)
  have hbd_sub : ∀ y ∈ Metric.ball z (r₀ / 4), ‖F k y - g y‖ ≤ ε * (r₀ / 4) / 4 := fun y hy ↦ by
    have hdy := hk y (hz_ball_sub hy)
    rw [dist_eq_norm, norm_sub_rev] at hdy
    exact hdy.le
  have hest : ‖fderiv ℂ (fun y ↦ F k y - g y) z‖ ≤ 2 * (ε * (r₀ / 4) / 4) / (r₀ / 4) :=
    TauCeti.norm_fderiv_le_of_forall_mem_ball_norm_le hsub_diff hr4 hbd_sub
  have hfk_at : DifferentiableAt ℂ (F k) z := (hF k).differentiableAt (hΩ.mem_nhds hz_mem)
  have hg_at : DifferentiableAt ℂ g z := hg.differentiableAt (hΩ.mem_nhds hz_mem)
  rw [fderiv_fun_sub hfk_at hg_at] at hest
  rw [dist_eq_norm, norm_sub_rev]
  calc ‖fderiv ℂ (F k) z - fderiv ℂ g z‖ ≤ 2 * (ε * (r₀ / 4) / 4) / (r₀ / 4) := hest
    _ = ε / 2 := by field_simp [hr4.ne']; ring
    _ < ε := by linarith

/-- Locally uniform convergence of holomorphic functions on an open set `Ω ⊆ Fin n → ℂ` implies
locally uniform convergence of every first complex partial derivative `cPartial i`. -/
theorem tendstoLocallyUniformlyOn_cPartial {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {Ω : Set (Fin n → ℂ)} (hΩ : IsOpen Ω) {F : ℕ → (Fin n → ℂ) → E} {g : (Fin n → ℂ) → E}
    (hF : ∀ k, DifferentiableOn ℂ (F k) Ω)
    (hconv : TendstoLocallyUniformlyOn F g Filter.atTop Ω) (i : Fin n) :
    TendstoLocallyUniformlyOn (fun k ↦ cPartial i (F k)) (cPartial i g) Filter.atTop Ω := by
  let ev : ((Fin n → ℂ) →L[ℂ] E) →L[ℂ] E := ContinuousLinearMap.apply ℂ E (Pi.single i 1)
  have hcomp := ev.uniformContinuous.comp_tendstoLocallyUniformlyOn
    (tendstoLocallyUniformlyOn_fderiv hΩ hF hconv)
  have heq : ∀ h : (Fin n → ℂ) → E,
      (fun z ↦ ev (fderiv ℂ h z)) = cPartial i h := fun h ↦ by
    ext z
    simp only [ev, ContinuousLinearMap.apply_apply, cPartial_def]
  simpa only [Function.comp_def, heq] using hcomp

/-- Locally uniform convergence of holomorphic functions on an open set `Ω ⊆ Fin n → ℂ` implies
locally uniform convergence of every second complex partial derivative `cPartial2 i j`. -/
theorem tendstoLocallyUniformlyOn_cPartial2 {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {Ω : Set (Fin n → ℂ)} (hΩ : IsOpen Ω) {F : ℕ → (Fin n → ℂ) → E} {g : (Fin n → ℂ) → E}
    (hF : ∀ k, DifferentiableOn ℂ (F k) Ω)
    (hconv : TendstoLocallyUniformlyOn F g Filter.atTop Ω) (i j : Fin n) :
    TendstoLocallyUniformlyOn (fun k ↦ cPartial2 i j (F k)) (cPartial2 i j g) Filter.atTop Ω := by
  have heq : ∀ h : (Fin n → ℂ) → E, cPartial2 i j h = cPartial i (cPartial j h) := fun h ↦ by
    ext z
    exact cPartial2_def i j h z
  simp_rw [heq]
  exact tendstoLocallyUniformlyOn_cPartial hΩ
    (fun k ↦ differentiableOn_cPartial hΩ (hF k) j)
    (tendstoLocallyUniformlyOn_cPartial hΩ hF hconv j) i

private lemma differentiableOn_coord {n : ℕ} {f : (Fin n → ℂ) → (Fin n → ℂ)}
    {Ω : Set (Fin n → ℂ)} (hf : DifferentiableOn ℂ f Ω) (l : Fin n) :
    DifferentiableOn ℂ (fun w ↦ f w l) Ω := fun w hw ↦
  (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ)
    l).differentiableAt.comp_differentiableWithinAt w (hf w hw)

private lemma tendstoLocallyUniformlyOn_coord {n : ℕ} {Ω : Set (Fin n → ℂ)}
    {F : ℕ → (Fin n → ℂ) → (Fin n → ℂ)} {g : (Fin n → ℂ) → (Fin n → ℂ)}
    (hconv : TendstoLocallyUniformlyOn F g Filter.atTop Ω) (l : Fin n) :
    TendstoLocallyUniformlyOn (fun k w ↦ F k w l) (fun w ↦ g w l) Filter.atTop Ω := by
  let p : (Fin n → ℂ) →L[ℂ] ℂ :=
    ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) l
  exact p.uniformContinuous.comp_tendstoLocallyUniformlyOn hconv

private lemma tendstoLocallyUniformlyOn_jacMatrix_entry {n : ℕ} {Ω : Set (Fin n → ℂ)}
    (hΩ : IsOpen Ω) {F : ℕ → (Fin n → ℂ) → (Fin n → ℂ)} {g : (Fin n → ℂ) → (Fin n → ℂ)}
    (hF : ∀ k, DifferentiableOn ℂ (F k) Ω)
    (hconv : TendstoLocallyUniformlyOn F g Filter.atTop Ω) (l j : Fin n) :
    TendstoLocallyUniformlyOn (fun k z ↦ jacMatrix (F k) z l j) (fun z ↦ jacMatrix g z l j)
      Filter.atTop Ω := by
  have heq : ∀ h : (Fin n → ℂ) → (Fin n → ℂ),
      (fun z ↦ jacMatrix h z l j) = cPartial j (fun w ↦ h w l) := fun h ↦ by
    ext z
    exact jacMatrix_apply h z l j
  simp_rw [heq]
  exact tendstoLocallyUniformlyOn_cPartial hΩ (fun k ↦ differentiableOn_coord (hF k) l)
    (tendstoLocallyUniformlyOn_coord hconv l) j

private lemma tendstoLocallyUniformlyOn_const_complex {n : ℕ} {Ω : Set (Fin n → ℂ)} (c : ℂ) :
    TendstoLocallyUniformlyOn (fun (_ : ℕ) (_ : Fin n → ℂ) ↦ c) (fun _ ↦ c) Filter.atTop Ω :=
  fun _ hu _ _ ↦ ⟨Ω, self_mem_nhdsWithin, Eventually.of_forall fun _ _ _ ↦ refl_mem_uniformity hu⟩

private lemma tendstoLocallyUniformlyOn_mul_fun {n : ℕ} {Ω : Set (Fin n → ℂ)}
    {F G : ℕ → (Fin n → ℂ) → ℂ} {f g : (Fin n → ℂ) → ℂ}
    (hF : TendstoLocallyUniformlyOn F f Filter.atTop Ω)
    (hG : TendstoLocallyUniformlyOn G g Filter.atTop Ω)
    (hf : ContinuousOn f Ω) (hg : ContinuousOn g Ω) :
    TendstoLocallyUniformlyOn (fun k z ↦ F k z * G k z) (fun z ↦ f z * g z) Filter.atTop Ω :=
  hF.mul₀ hG hf hg

private lemma tendstoLocallyUniformlyOn_add_fun {n : ℕ} {Ω : Set (Fin n → ℂ)}
    {F G : ℕ → (Fin n → ℂ) → ℂ} {f g : (Fin n → ℂ) → ℂ}
    (hF : TendstoLocallyUniformlyOn F f Filter.atTop Ω)
    (hG : TendstoLocallyUniformlyOn G g Filter.atTop Ω) :
    TendstoLocallyUniformlyOn (fun k z ↦ F k z + G k z) (fun z ↦ f z + g z) Filter.atTop Ω :=
  hF.add hG

private lemma tendstoLocallyUniformlyOn_complexJacobian {n : ℕ} {Ω : Set (Fin n → ℂ)}
    (hΩ : IsOpen Ω) {F : ℕ → (Fin n → ℂ) → (Fin n → ℂ)} {g : (Fin n → ℂ) → (Fin n → ℂ)}
    (hF : ∀ k, DifferentiableOn ℂ (F k) Ω)
    (hconv : TendstoLocallyUniformlyOn F g Filter.atTop Ω) :
    TendstoLocallyUniformlyOn (fun k ↦ complexJacobian (F k)) (complexJacobian g)
      Filter.atTop Ω := by
  classical
  have hg : DifferentiableOn ℂ g Ω := differentiableOn_of_tendstoLocallyUniformlyOn hΩ hF hconv
  have hprod : ∀ (σ : Equiv.Perm (Fin n)) (s : Finset (Fin n)),
      TendstoLocallyUniformlyOn (fun k z ↦ ∏ i ∈ s, jacMatrix (F k) z (σ i) i)
        (fun z ↦ ∏ i ∈ s, jacMatrix g z (σ i) i) Filter.atTop Ω ∧
      ContinuousOn (fun z ↦ ∏ i ∈ s, jacMatrix g z (σ i) i) Ω := by
    intro σ s
    induction s using Finset.induction_on with
    | empty =>
        simpa only [Finset.prod_empty] using
          ⟨tendstoLocallyUniformlyOn_const_complex (Ω := Ω) 1, continuousOn_const⟩
    | @insert a s ha ih =>
        have ha_conv := tendstoLocallyUniformlyOn_jacMatrix_entry hΩ hF hconv (σ a) a
        have ha_cont : ContinuousOn (fun z ↦ jacMatrix g z (σ a) a) Ω :=
          (differentiableOn_jacMatrix hΩ hg (σ a) a).continuousOn
        have hmul_conv := tendstoLocallyUniformlyOn_mul_fun ha_conv ih.1 ha_cont ih.2
        have hmul_cont := ha_cont.mul ih.2
        simp_rw [Finset.prod_insert ha]
        exact ⟨hmul_conv, hmul_cont⟩
  have hsum : ∀ (S : Finset (Equiv.Perm (Fin n))),
      TendstoLocallyUniformlyOn
        (fun k z ↦ ∑ σ ∈ S, Equiv.Perm.sign σ • ∏ i, jacMatrix (F k) z (σ i) i)
        (fun z ↦ ∑ σ ∈ S, Equiv.Perm.sign σ • ∏ i, jacMatrix g z (σ i) i) Filter.atTop Ω := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
        simpa only [Finset.sum_empty] using tendstoLocallyUniformlyOn_const_complex (Ω := Ω) 0
    | @insert σ S hσ ih =>
        let c : ℂ := ((Equiv.Perm.sign σ : ℤ) : ℂ)
        have hterm : TendstoLocallyUniformlyOn
            (fun k z ↦ Equiv.Perm.sign σ • ∏ i, jacMatrix (F k) z (σ i) i)
            (fun z ↦ Equiv.Perm.sign σ • ∏ i, jacMatrix g z (σ i) i) Filter.atTop Ω := by
          have huc : UniformContinuous (fun z : ℂ ↦ c * z) :=
            (LinearMap.mul ℂ ℂ c).toContinuousLinearMap.uniformContinuous
          have hmul := huc.comp_tendstoLocallyUniformlyOn (hprod σ Finset.univ).1
          simpa only [Function.comp_def, c, Units.smul_def, zsmul_eq_mul] using hmul
        simpa only [Finset.sum_insert hσ] using tendstoLocallyUniformlyOn_add_fun hterm ih
  have heq : ∀ f : (Fin n → ℂ) → (Fin n → ℂ),
      complexJacobian f =
        fun z ↦ ∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ • ∏ i, jacMatrix f z (σ i) i := by
    intro f; ext z; rw [complexJacobian_def, Matrix.det_apply]
  simpa only [heq] using hsum Finset.univ

/-- Pointwise convergence of the Jacobian matrix `jacMatrix (F k) z` under locally uniform
convergence of holomorphic maps on an open set `Ω`. -/
theorem tendsto_jacMatrix_of_tendstoLocallyUniformlyOn {n : ℕ} {Ω : Set (Fin n → ℂ)}
    (hΩ : IsOpen Ω) {F : ℕ → (Fin n → ℂ) → (Fin n → ℂ)} {g : (Fin n → ℂ) → (Fin n → ℂ)}
    (hF : ∀ k, DifferentiableOn ℂ (F k) Ω)
    (hconv : TendstoLocallyUniformlyOn F g Filter.atTop Ω) {z : Fin n → ℂ} (hz : z ∈ Ω) :
    Filter.Tendsto (fun k ↦ jacMatrix (F k) z) Filter.atTop (𝓝 (jacMatrix g z)) := by
  exact tendsto_pi_nhds.mpr fun l ↦ tendsto_pi_nhds.mpr fun j ↦
    (tendstoLocallyUniformlyOn_jacMatrix_entry hΩ hF hconv l j).tendsto_at hz

/-- Pointwise convergence of the complex Jacobian determinant `complexJacobian (F k) z` under
locally uniform convergence of holomorphic maps on an open set `Ω`. -/
theorem tendsto_complexJacobian_of_tendstoLocallyUniformlyOn {n : ℕ} {Ω : Set (Fin n → ℂ)}
    (hΩ : IsOpen Ω) {F : ℕ → (Fin n → ℂ) → (Fin n → ℂ)} {g : (Fin n → ℂ) → (Fin n → ℂ)}
    (hF : ∀ k, DifferentiableOn ℂ (F k) Ω)
    (hconv : TendstoLocallyUniformlyOn F g Filter.atTop Ω) {z : Fin n → ℂ} (hz : z ∈ Ω) :
    Filter.Tendsto (fun k ↦ complexJacobian (F k) z) Filter.atTop (𝓝 (complexJacobian g z)) :=
  (tendstoLocallyUniformlyOn_complexJacobian hΩ hF hconv).tendsto_at hz

private lemma tendsto_finset_sum_complex {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℂ} {a : ι → ℂ}
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (𝓝 (a i))) :
    Filter.Tendsto (fun k ↦ ∑ i ∈ s, f i k) Filter.atTop (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (hf i (Finset.mem_insert_self i s)).add
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Pointwise convergence of Oda's Schwarzian coefficients `schwarzianCoeff (F k) a i j z` at
any point `z ∈ Ω` with `complexJacobian g z ≠ 0`, under locally uniform convergence of holomorphic
maps on an open set `Ω`. -/
theorem tendsto_schwarzianCoeff_of_tendstoLocallyUniformlyOn {n : ℕ} {Ω : Set (Fin n → ℂ)}
    (hΩ : IsOpen Ω) {F : ℕ → (Fin n → ℂ) → (Fin n → ℂ)} {g : (Fin n → ℂ) → (Fin n → ℂ)}
    (hF : ∀ k, DifferentiableOn ℂ (F k) Ω)
    (hconv : TendstoLocallyUniformlyOn F g Filter.atTop Ω)
    {z : Fin n → ℂ} (hz : z ∈ Ω) (hgJ : complexJacobian g z ≠ 0) (a i j : Fin n) :
    Filter.Tendsto (fun k ↦ schwarzianCoeff (F k) a i j z) Filter.atTop
      (𝓝 (schwarzianCoeff g a i j z)) := by
  have hjac : Tendsto (fun k ↦ jacMatrix (F k) z) Filter.atTop (𝓝 (jacMatrix g z)) :=
    tendsto_jacMatrix_of_tendstoLocallyUniformlyOn hΩ hF hconv hz
  have hJ : Tendsto (fun k ↦ complexJacobian (F k) z) Filter.atTop (𝓝 (complexJacobian g z)) :=
    tendsto_complexJacobian_of_tendstoLocallyUniformlyOn hΩ hF hconv hz
  have hinv_entry : ∀ l, Tendsto (fun k ↦ (jacMatrix (F k) z)⁻¹ a l) Filter.atTop
      (𝓝 ((jacMatrix g z)⁻¹ a l)) := by
    intro l
    have hadj : Tendsto (fun k ↦ (jacMatrix (F k) z).adjugate a l) Filter.atTop
        (𝓝 ((jacMatrix g z).adjugate a l)) := by
      have hcont : Continuous (fun A : Matrix (Fin n) (Fin n) ℂ ↦ A.adjugate a l) :=
        (continuous_apply_apply a l).comp (continuous_id.matrix_adjugate)
      exact hcont.continuousAt.tendsto.comp hjac
    have hdet_inv : Tendsto (fun k ↦ (complexJacobian (F k) z)⁻¹) Filter.atTop
        (𝓝 ((complexJacobian g z)⁻¹)) := hJ.inv₀ hgJ
    have hmul := hdet_inv.mul hadj
    simpa only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv,
      complexJacobian_def] using hmul
  have hc2 : ∀ l, Tendsto (fun k ↦ cPartial2 i j (fun w ↦ F k w l) z) Filter.atTop
      (𝓝 (cPartial2 i j (fun w ↦ g w l) z)) := fun l ↦
    (tendstoLocallyUniformlyOn_cPartial2 hΩ (fun k ↦ differentiableOn_coord (hF k) l)
      (tendstoLocallyUniformlyOn_coord hconv l) i j).tendsto_at hz
  have hsum : Tendsto
      (fun k ↦ ∑ l, cPartial2 i j (fun w ↦ F k w l) z * (jacMatrix (F k) z)⁻¹ a l)
      Filter.atTop
      (𝓝 (∑ l, cPartial2 i j (fun w ↦ g w l) z * (jacMatrix g z)⁻¹ a l)) :=
    tendsto_finset_sum_complex Finset.univ fun l _ ↦ (hc2 l).mul (hinv_entry l)
  have hJ_conv := tendstoLocallyUniformlyOn_complexJacobian hΩ hF hconv
  have hJ_diff : ∀ k, DifferentiableOn ℂ (complexJacobian (F k)) Ω :=
    fun k ↦ differentiableOn_complexJacobian hΩ (hF k)
  have hlogJ : ∀ m, Tendsto
      (fun k ↦ cPartial m (complexJacobian (F k)) z / complexJacobian (F k) z)
      Filter.atTop (𝓝 (cPartial m (complexJacobian g) z / complexJacobian g z)) := fun m ↦
    ((tendstoLocallyUniformlyOn_cPartial hΩ hJ_diff hJ_conv m).tendsto_at hz).div hJ hgJ
  simp_rw [schwarzianCoeff_def]
  exact hsum.sub
    (tendsto_const_nhds.mul
      ((tendsto_const_nhds.mul (hlogJ j)).add (tendsto_const_nhds.mul (hlogJ i))))

/-- Pointwise convergence of Oda's zeroth-order Schwarzian coefficients
`schwarzianZeroCoeff (F k) i j z` at any point `z ∈ Ω` with `complexJacobian g z ≠ 0`, under
locally uniform convergence of holomorphic maps on an open set `Ω`. -/
theorem tendsto_schwarzianZeroCoeff_of_tendstoLocallyUniformlyOn {n : ℕ} {Ω : Set (Fin n → ℂ)}
    (hΩ : IsOpen Ω) {F : ℕ → (Fin n → ℂ) → (Fin n → ℂ)} {g : (Fin n → ℂ) → (Fin n → ℂ)}
    (hF : ∀ k, DifferentiableOn ℂ (F k) Ω)
    (hconv : TendstoLocallyUniformlyOn F g Filter.atTop Ω)
    {z : Fin n → ℂ} (hz : z ∈ Ω) (hgJ : complexJacobian g z ≠ 0) (i j : Fin n) :
    Filter.Tendsto (fun k ↦ schwarzianZeroCoeff (F k) i j z) Filter.atTop
      (𝓝 (schwarzianZeroCoeff g i j z)) := by
  have hJ : Tendsto (fun k ↦ complexJacobian (F k) z) Filter.atTop (𝓝 (complexJacobian g z)) :=
    tendsto_complexJacobian_of_tendstoLocallyUniformlyOn hΩ hF hconv hz
  have hJ_conv := tendstoLocallyUniformlyOn_complexJacobian hΩ hF hconv
  have hJ_diff : ∀ k, DifferentiableOn ℂ (complexJacobian (F k)) Ω :=
    fun k ↦ differentiableOn_complexJacobian hΩ (hF k)
  have hJ1 : ∀ m, Tendsto (fun k ↦ cPartial m (complexJacobian (F k)) z) Filter.atTop
      (𝓝 (cPartial m (complexJacobian g) z)) := fun m ↦
    (tendstoLocallyUniformlyOn_cPartial hΩ hJ_diff hJ_conv m).tendsto_at hz
  have hJ2 : Tendsto (fun k ↦ cPartial2 i j (complexJacobian (F k)) z) Filter.atTop
      (𝓝 (cPartial2 i j (complexJacobian g) z)) :=
    (tendstoLocallyUniformlyOn_cPartial2 hΩ hJ_diff hJ_conv i j).tendsto_at hz
  have hterm1 : Tendsto
      (fun k ↦ -(1 / ((n : ℂ) + 1)) * (cPartial2 i j (complexJacobian (F k)) z /
        complexJacobian (F k) z))
      Filter.atTop
      (𝓝 (-(1 / ((n : ℂ) + 1)) * (cPartial2 i j (complexJacobian g) z /
        complexJacobian g z))) :=
    tendsto_const_nhds.mul (hJ2.div hJ hgJ)
  have hterm2 : Tendsto
      (fun k ↦ ((n : ℂ) + 2) / ((n : ℂ) + 1) ^ 2 *
        (cPartial i (complexJacobian (F k)) z * cPartial j (complexJacobian (F k)) z /
          (complexJacobian (F k) z) ^ 2))
      Filter.atTop
      (𝓝 (((n : ℂ) + 2) / ((n : ℂ) + 1) ^ 2 *
        (cPartial i (complexJacobian g) z * cPartial j (complexJacobian g) z /
          (complexJacobian g z) ^ 2))) :=
    tendsto_const_nhds.mul
      (((hJ1 i).mul (hJ1 j)).div (hJ.pow 2) (pow_ne_zero 2 hgJ))
  have hterm3 : Tendsto
      (fun k ↦ (1 / ((n : ℂ) + 1)) *
        ∑ a, (cPartial a (complexJacobian (F k)) z / complexJacobian (F k) z) *
          schwarzianCoeff (F k) a i j z)
      Filter.atTop
      (𝓝 ((1 / ((n : ℂ) + 1)) *
        ∑ a, (cPartial a (complexJacobian g) z / complexJacobian g z) *
          schwarzianCoeff g a i j z)) := by
    refine tendsto_const_nhds.mul (tendsto_finset_sum_complex Finset.univ fun a _ ↦ ?_)
    exact ((hJ1 a).div hJ hgJ).mul
      (tendsto_schwarzianCoeff_of_tendstoLocallyUniformlyOn hΩ hF hconv hz hgJ a i j)
  simp_rw [schwarzianZeroCoeff_def]
  exact (hterm1.add hterm2).add hterm3

/-! ### Uniform Covering via Contraction Mapping -/

/-- **Contraction covering lemma**: if `g` is holomorphic on `Metric.ball 0 R` (`0 < ρ < R`) with
`g 0 = 0` and `‖fderiv ℂ g z - id‖ ≤ 1 / 2` on `Metric.closedBall 0 ρ`, then for every `w` with
`‖w‖ ≤ ρ / 2`, there exists `z ∈ Metric.closedBall 0 ρ` with `g z = w`. -/
theorem exists_mem_closedBall_eq_of_norm_fderiv_sub_id_le {n : ℕ} {ρ R : ℝ}
    (hρ : 0 < ρ) (hρR : ρ < R) {g : (Fin n → ℂ) → (Fin n → ℂ)}
    (hg : DifferentiableOn ℂ g (Metric.ball (0 : Fin n → ℂ) R)) (hg0 : g 0 = 0)
    (hder : ∀ z ∈ Metric.closedBall (0 : Fin n → ℂ) ρ,
      ‖fderiv ℂ g z - ContinuousLinearMap.id ℂ (Fin n → ℂ)‖ ≤ 1 / 2)
    {w : Fin n → ℂ} (hw : ‖w‖ ≤ ρ / 2) :
    ∃ z ∈ Metric.closedBall (0 : Fin n → ℂ) ρ, g z = w := by
  let S : Set (Fin n → ℂ) := Metric.closedBall 0 ρ
  have hS_sub : S ⊆ Metric.ball 0 R := Metric.closedBall_subset_ball hρR
  have hg_at : ∀ z ∈ S, DifferentiableAt ℂ g z := fun z hz ↦
    hg.differentiableAt (Metric.isOpen_ball.mem_nhds (hS_sub hz))
  let Φ : (Fin n → ℂ) → (Fin n → ℂ) := fun z ↦ z + (w - g z)
  have hlip : ∀ x ∈ S, ∀ y ∈ S, ‖Φ x - Φ y‖ ≤ (1 / 2 : ℝ) * ‖x - y‖ := by
    intro x hx y hy
    have hmvt := (convex_closedBall (0 : Fin n → ℂ) ρ).norm_image_sub_le_of_norm_fderiv_le'
      hg_at hder hy hx
    have hdiff_eq : Φ x - Φ y = -(g x - g y - ContinuousLinearMap.id ℂ (Fin n → ℂ) (x - y)) := by
      simp only [Φ, ContinuousLinearMap.id_apply]
      abel
    rw [hdiff_eq, norm_neg]
    exact hmvt
  have h0_S : (0 : Fin n → ℂ) ∈ S := Metric.mem_closedBall_self hρ.le
  have hmaps : MapsTo Φ S S := by
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right]
    have hΦ0 : Φ 0 = w := by simp [Φ, hg0]
    have hz_norm : ‖z - 0‖ ≤ ρ := by simpa [S, Metric.mem_closedBall, dist_eq_norm] using hz
    have hlip0 := hlip z hz 0 h0_S
    calc ‖Φ z‖ = ‖(Φ z - Φ 0) + Φ 0‖ := by congr 1; abel
      _ ≤ ‖Φ z - Φ 0‖ + ‖Φ 0‖ := norm_add_le _ _
      _ ≤ (1 / 2 : ℝ) * ‖z - 0‖ + ‖w‖ := by rw [hΦ0] at hlip0 ⊢; linarith
      _ ≤ (1 / 2 : ℝ) * ρ + ρ / 2 := add_le_add (by linarith) hw
      _ = ρ := by ring
  have hS_complete : IsComplete S := Metric.isClosed_closedBall.isComplete
  have : CompleteSpace S := hS_complete.completeSpace_coe
  have : Nonempty S := ⟨⟨0, h0_S⟩⟩
  let ΦS : S → S := hmaps.restrict Φ S S
  have hcontract : ContractingWith (1 / 2 : ℝ≥0) ΦS := by
    refine ⟨by norm_num, ?_⟩
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    simpa [ΦS, Subtype.dist_eq, dist_eq_norm] using hlip x.1 x.2 y.1 y.2
  let z := ContractingWith.fixedPoint ΦS hcontract
  have hz_fix : Φ z.1 = z.1 := Subtype.ext_iff.mp (ContractingWith.fixedPoint_isFixedPt hcontract)
  refine ⟨z.1, z.2, ?_⟩
  have hz_eq : z.1 + (w - g z.1) = z.1 := hz_fix
  calc g z.1 = z.1 + w - (z.1 + (w - g z.1)) := by abel
    _ = z.1 + w - z.1 := by rw [hz_eq]
    _ = w := by abel

/-- Euclidean-norm corollary of `exists_mem_closedBall_eq_of_norm_fderiv_sub_id_le`. -/
theorem exists_mem_closedBall_eq_of_norm_fderiv_sub_id_le_euclidNorm {n : ℕ} {ρ R : ℝ}
    (hρ : 0 < ρ) (hρR : ρ < R) {g : (Fin n → ℂ) → (Fin n → ℂ)}
    (hg : DifferentiableOn ℂ g (Metric.ball (0 : Fin n → ℂ) R)) (hg0 : g 0 = 0)
    (hder : ∀ z ∈ Metric.closedBall (0 : Fin n → ℂ) ρ,
      ‖fderiv ℂ g z - ContinuousLinearMap.id ℂ (Fin n → ℂ)‖ ≤ 1 / 2)
    {w : Fin n → ℂ} (hw : euclidNorm w < ρ / 2) :
    ∃ z ∈ Metric.closedBall (0 : Fin n → ℂ) ρ, g z = w :=
  exists_mem_closedBall_eq_of_norm_fderiv_sub_id_le hρ hρR hg hg0 hder
    ((norm_le_euclidNorm w).trans hw.le)

/-- Explicit uniform covering radius `min (r₀ / 4) (r₀ ^ 2 / (64 * M + 2)) / 2`. -/
@[expose, nolint defsWithUnderscore]
def uniformCoveringRadius (r₀ M : ℝ) : ℝ :=
  min (r₀ / 4) (r₀ ^ 2 / (64 * M + 2)) / 2

lemma uniformCoveringRadius_def (r₀ M : ℝ) :
    uniformCoveringRadius r₀ M = min (r₀ / 4) (r₀ ^ 2 / (64 * M + 2)) / 2 := rfl

lemma uniformCoveringRadius_pos {r₀ M : ℝ} (hr₀ : 0 < r₀) (hM : 0 ≤ M) :
    0 < uniformCoveringRadius r₀ M := by
  rw [uniformCoveringRadius_def]
  positivity

/-- **Explicit-radius uniform covering theorem**: if `g` is holomorphic on `Metric.ball 0 r₀` with
`g 0 = 0`, `fderiv ℂ g 0 = ContinuousLinearMap.id ℂ (Fin n → ℂ)`, and `‖g z‖ ≤ M` on
`Metric.ball 0 r₀`, then `g '' Metric.ball 0 r₀` contains the Euclidean ball of radius
`uniformCoveringRadius r₀ M`. -/
theorem euclidBall_subset_image_of_uniform_bound {n : ℕ} {r₀ M : ℝ}
    (hr₀ : 0 < r₀) (hM : 0 ≤ M) {g : (Fin n → ℂ) → (Fin n → ℂ)}
    (hg : DifferentiableOn ℂ g (Metric.ball (0 : Fin n → ℂ) r₀))
    (hg0 : g 0 = 0)
    (hdg0 : fderiv ℂ g 0 = ContinuousLinearMap.id ℂ (Fin n → ℂ))
    (hbd : ∀ z ∈ Metric.ball (0 : Fin n → ℂ) r₀, ‖g z‖ ≤ M) :
    {w : Fin n → ℂ | euclidNorm w < uniformCoveringRadius r₀ M} ⊆
      g '' Metric.ball (0 : Fin n → ℂ) r₀ := by
  let ρ : ℝ := min (r₀ / 4) (r₀ ^ 2 / (64 * M + 2))
  have hρ_pos : 0 < ρ := by dsimp only [ρ]; positivity
  have hρ_le_r4 : ρ ≤ r₀ / 4 := min_le_left _ _
  have hρ_lt_r0 : ρ < r₀ := lt_of_le_of_lt hρ_le_r4 (by linarith)
  have hr2_pos : 0 < r₀ / 2 := by positivity
  have hr4_pos : 0 < r₀ / 4 := by positivity
  have hdg_est₁ : ∀ y ∈ Metric.ball (0 : Fin n → ℂ) (r₀ / 2), ‖fderiv ℂ g y‖ ≤ 4 * M / r₀ := by
    intro y hy
    have hball_y : Metric.ball y (r₀ / 2) ⊆ Metric.ball 0 r₀ := by
      intro x hx
      rw [Metric.mem_ball, dist_zero_right] at hy ⊢
      rw [Metric.mem_ball, dist_eq_norm] at hx
      calc ‖x‖ = ‖(x - y) + y‖ := by congr 1; abel
        _ ≤ ‖x - y‖ + ‖y‖ := norm_add_le _ _
        _ < r₀ / 2 + r₀ / 2 := add_lt_add hx hy
        _ = r₀ := by ring
    have hest := TauCeti.norm_fderiv_le_of_forall_mem_ball_norm_le
      (hg.mono hball_y) hr2_pos (fun x hx ↦ hbd x (hball_y hx))
    calc ‖fderiv ℂ g y‖ ≤ 2 * M / (r₀ / 2) := hest
      _ = 4 * M / r₀ := by ring
  have hdg : DifferentiableOn ℂ (fderiv ℂ g) (Metric.ball (0 : Fin n → ℂ) r₀) :=
    ((hg.analyticOnNhd_of_finiteDimensional Metric.isOpen_ball).fderiv_of_isOpen
      Metric.isOpen_ball).differentiableOn
  have hdg_est₂ : ∀ y ∈ Metric.closedBall (0 : Fin n → ℂ) ρ,
      ‖fderiv ℂ (fderiv ℂ g) y‖ ≤ 32 * M / r₀ ^ 2 := by
    intro y hy
    rw [Metric.mem_closedBall, dist_zero_right] at hy
    have hy_le : ‖y‖ ≤ r₀ / 4 := hy.trans hρ_le_r4
    have hball_y : Metric.ball y (r₀ / 4) ⊆ Metric.ball 0 (r₀ / 2) := by
      intro x hx
      rw [Metric.mem_ball, dist_zero_right]
      rw [Metric.mem_ball, dist_eq_norm] at hx
      calc ‖x‖ = ‖(x - y) + y‖ := by congr 1; abel
        _ ≤ ‖x - y‖ + ‖y‖ := norm_add_le _ _
        _ < r₀ / 4 + r₀ / 4 := add_lt_add_of_lt_of_le hx hy_le
        _ = r₀ / 2 := by ring
    have hball_sub : Metric.ball y (r₀ / 4) ⊆ Metric.ball 0 r₀ :=
      hball_y.trans (Metric.ball_subset_ball (by linarith))
    have hest := TauCeti.norm_fderiv_le_of_forall_mem_ball_norm_le
      (hdg.mono hball_sub) hr4_pos (fun x hx ↦ hdg_est₁ x (hball_y hx))
    calc ‖fderiv ℂ (fderiv ℂ g) y‖ ≤ 2 * (4 * M / r₀) / (r₀ / 4) := hest
      _ = 32 * M / r₀ ^ 2 := by field_simp [hr₀.ne']; ring
  have hder : ∀ z ∈ Metric.closedBall (0 : Fin n → ℂ) ρ,
      ‖fderiv ℂ g z - ContinuousLinearMap.id ℂ (Fin n → ℂ)‖ ≤ 1 / 2 := by
    intro z hz
    have hdg_at : ∀ y ∈ Metric.closedBall (0 : Fin n → ℂ) ρ,
        DifferentiableAt ℂ (fderiv ℂ g) y := fun y hy ↦
      hdg.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.closedBall_subset_ball hρ_lt_r0 hy))
    have hmvt := (convex_closedBall (0 : Fin n → ℂ) ρ).norm_image_sub_le_of_norm_fderiv_le
      hdg_at hdg_est₂ (Metric.mem_closedBall_self hρ_pos.le) hz
    have hz_norm : ‖z - 0‖ ≤ ρ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    have hbound_C : 0 ≤ 32 * M / r₀ ^ 2 := by positivity
    have hρ_le_m : ρ ≤ r₀ ^ 2 / (64 * M + 2) := min_le_right _ _
    have hden : 0 < 64 * M + 2 := by positivity
    rw [hdg0] at hmvt
    calc ‖fderiv ℂ g z - ContinuousLinearMap.id ℂ (Fin n → ℂ)‖
        ≤ (32 * M / r₀ ^ 2) * ‖z - 0‖ := hmvt
      _ ≤ (32 * M / r₀ ^ 2) * ρ := mul_le_mul_of_nonneg_left hz_norm hbound_C
      _ ≤ (32 * M / r₀ ^ 2) * (r₀ ^ 2 / (64 * M + 2)) :=
          mul_le_mul_of_nonneg_left hρ_le_m hbound_C
      _ = 32 * M / (64 * M + 2) := by field_simp [hr₀.ne']
      _ ≤ 1 / 2 := by
          rw [div_le_div_iff₀ hden two_pos]
          linarith
  intro w hw
  have hw_lt : euclidNorm w < ρ / 2 := by simpa [uniformCoveringRadius, ρ] using hw
  obtain ⟨z, hz_mem, hgz⟩ := exists_mem_closedBall_eq_of_norm_fderiv_sub_id_le_euclidNorm
    hρ_pos hρ_lt_r0 hg hg0 hder hw_lt
  exact ⟨z, Metric.closedBall_subset_ball hρ_lt_r0 hz_mem, hgz⟩

/-- **Uniform covering theorem**: given `0 < r₀` and `0 < M`, there is an explicit radius
`s = min (r₀ / 4) (r₀ ^ 2 / (64 * M + 2)) / 2 > 0` such that every holomorphic map `g` on
`Metric.ball 0 r₀` with `g 0 = 0`, `fderiv ℂ g 0 = id`, and `‖g z‖ ≤ M` covers the Euclidean
ball `{w | euclidNorm w < s}`. -/
theorem exists_euclidBall_subset_image_of_uniform_bound {n : ℕ} {r₀ M : ℝ}
    (hr₀ : 0 < r₀) (hM : 0 < M) :
    ∃ s > 0, ∀ g : (Fin n → ℂ) → (Fin n → ℂ),
      DifferentiableOn ℂ g (Metric.ball (0 : Fin n → ℂ) r₀) →
      g 0 = 0 →
      fderiv ℂ g 0 = ContinuousLinearMap.id ℂ (Fin n → ℂ) →
      (∀ z ∈ Metric.ball (0 : Fin n → ℂ) r₀, ‖g z‖ ≤ M) →
      {w : Fin n → ℂ | euclidNorm w < s} ⊆ g '' Metric.ball (0 : Fin n → ℂ) r₀ :=
  ⟨uniformCoveringRadius r₀ M, uniformCoveringRadius_pos hr₀ hM.le,
    fun _ hg hg0 hdg0 hbd ↦ euclidBall_subset_image_of_uniform_bound hr₀ hM.le hg hg0 hdg0 hbd⟩

/-! ### Radial Gronwall Upper Bound for PDE Solutions -/

/-- Explicit Gronwall exponent `K(n, ρ, M₁, M₀) ≥ 0` bounding `‖u‖² + ∑ j, ‖∂_j u‖²` along
radial segments in `Metric.ball 0 ρ` for solutions of `SchwarzianPDE`. -/
@[expose, nolint defsWithUnderscore]
def pdeGronwallConst (n : ℕ) (ρ M₁ M₀ : ℝ) : ℝ :=
  ρ * ((n : ℝ) + 1 + 2 * (n : ℝ) ^ 2 * M₁ + (n : ℝ) * ((n : ℝ) + 1) * M₀)

lemma pdeGronwallConst_def (n : ℕ) (ρ M₁ M₀ : ℝ) :
    pdeGronwallConst n ρ M₁ M₀ =
      ρ * ((n : ℝ) + 1 + 2 * (n : ℝ) ^ 2 * M₁ + (n : ℝ) * ((n : ℝ) + 1) * M₀) := rfl

lemma pdeGronwallConst_nonneg {n : ℕ} {ρ M₁ M₀ : ℝ}
    (hρ : 0 < ρ) (hM₁ : 0 ≤ M₁) (hM₀ : 0 ≤ M₀) :
    0 ≤ pdeGronwallConst n ρ M₁ M₀ := by
  rw [pdeGronwallConst_def]
  positivity

/-- **Radial Gronwall upper bound for `SchwarzianPDE` solutions**: if the coefficients of `S` are
bounded by `M₁, M₀ ≥ 0` on `Metric.ball 0 ρ` (`0 < ρ`) and `u` solves `S` there, then for the
explicit constant `K = pdeGronwallConst n ρ M₁ M₀ ≥ 0` (independent of `u` and `S`) and every
`z ∈ Metric.ball 0 ρ`,
`‖u z‖ ^ 2 + ∑ j, ‖cPartial j u z‖ ^ 2 ≤ (‖u 0‖ ^ 2 + ∑ j, ‖cPartial j u 0‖ ^ 2) * exp K`. -/
theorem pde_solution_norm_sq_add_grad_le {n : ℕ} {S : SchwarzianPDE n}
    {ρ M₁ M₀ : ℝ} (hρ : 0 < ρ) (hM₁ : 0 ≤ M₁) (hM₀ : 0 ≤ M₀)
    (hbd : ∀ z ∈ Metric.ball (0 : Fin n → ℂ) ρ,
      (∀ k i j, ‖S.P k i j z‖ ≤ M₁) ∧ (∀ i j, ‖S.P0 i j z‖ ≤ M₀))
    {u : (Fin n → ℂ) → ℂ} (hu : S.IsSolution (Metric.ball 0 ρ) u)
    {z : Fin n → ℂ} (hz : z ∈ Metric.ball 0 ρ) :
    ‖u z‖ ^ 2 + ∑ j, ‖cPartial j u z‖ ^ 2 ≤
      (‖u 0‖ ^ 2 + ∑ j, ‖cPartial j u 0‖ ^ 2) * Real.exp (pdeGronwallConst n ρ M₁ M₀) := by
  have hz_norm : ‖z‖ < ρ := mem_ball_zero_iff.mp hz
  have hz_coord : ∀ i : Fin n, ‖z i‖ ≤ ρ := fun i ↦ (norm_le_pi_norm z i).trans hz_norm.le
  let γ : ℝ → Fin n → ℂ := fun t ↦ (t : ℂ) • z
  have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Metric.ball (0 : Fin n → ℂ) ρ := by
    intro t ht
    rw [mem_ball_zero_iff]
    calc ‖γ t‖ = ‖(t : ℂ)‖ * ‖z‖ := norm_smul (t : ℂ) z
      _ = t * ‖z‖ := by rw [Complex.norm_real, Real.norm_of_nonneg ht.1]
      _ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg z)
      _ < ρ := by simpa using hz_norm
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ z t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
    simpa [γ] using h1.smul_const z
  have hcomp_deriv : ∀ {h : (Fin n → ℂ) → ℂ},
      DifferentiableOn ℂ h (Metric.ball 0 ρ) →
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ h (γ s)) (fderiv ℂ h (γ t) z) t := by
    intro h hh t ht
    have h_at : DifferentiableAt ℂ h (γ t) :=
      hh.differentiableAt (Metric.isOpen_ball.mem_nhds (hγ_mem t ht))
    simpa only [Function.comp_def, ContinuousLinearMap.coe_restrictScalars'] using
      (h_at.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t (hγ_deriv t)
  have hdu_diff : ∀ j : Fin n, DifferentiableOn ℂ (cPartial j u) (Metric.ball 0 ρ) :=
    fun j ↦ differentiableOn_cPartial Metric.isOpen_ball hu.1 j
  let E : ℝ → ℝ := fun t ↦ ‖u (γ t)‖ ^ 2 + ∑ j, ‖cPartial j u (γ t)‖ ^ 2
  let E' : ℝ → ℝ := fun t ↦
    2 * inner ℝ (u (γ t)) (fderiv ℂ u (γ t) z) +
      ∑ j, 2 * inner ℝ (cPartial j u (γ t)) (fderiv ℂ (cPartial j u) (γ t) z)
  have hE_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt E (E' t) t := by
    intro t ht
    have hu_sq : HasDerivAt (fun s ↦ ‖u (γ s)‖ ^ 2)
        (2 * inner ℝ (u (γ t)) (fderiv ℂ u (γ t) z)) t :=
      (hcomp_deriv hu.1 t ht).norm_sq
    have hdu_sq : ∀ j ∈ Finset.univ, HasDerivAt (fun s ↦ ‖cPartial j u (γ s)‖ ^ 2)
        (2 * inner ℝ (cPartial j u (γ t)) (fderiv ℂ (cPartial j u) (γ t) z)) t := fun j _ ↦
      (hcomp_deriv (hdu_diff j) t ht).norm_sq
    exact hu_sq.add (HasDerivAt.fun_sum hdu_sq)
  let K : ℝ := pdeGronwallConst n ρ M₁ M₀
  have hE_ineq : ∀ t ∈ Set.Icc (0 : ℝ) 1, E' t ≤ K * E t := by
    intro t ht
    let w : Fin n → ℂ := γ t
    have hw : w ∈ Metric.ball (0 : Fin n → ℂ) ρ := hγ_mem t ht
    have hw_bd := hbd w hw
    have hfu_bd : ‖fderiv ℂ u w z‖ ≤ ρ * ∑ j, ‖cPartial j u w‖ := by
      rw [fderiv_apply_eq_sum_cPartial u w z]
      calc ‖∑ j, z j • cPartial j u w‖
          ≤ ∑ j, ‖z j • cPartial j u w‖ := norm_sum_le _ _
        _ = ∑ j, ‖z j‖ * ‖cPartial j u w‖ := by
            refine Finset.sum_congr rfl fun j _ ↦ norm_smul _ _
        _ ≤ ∑ j, ρ * ‖cPartial j u w‖ := Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_right (hz_coord j) (norm_nonneg _)
        _ = ρ * ∑ j, ‖cPartial j u w‖ := (Finset.mul_sum _ _ _).symm
    have hterm1 : 2 * inner ℝ (u w) (fderiv ℂ u w z) ≤ ρ * ((n : ℝ) + 1) * E t := by
      have hin := real_inner_le_norm (u w) (fderiv ℂ u w z)
      have hsq_sum : ∑ j : Fin n, (2 * ‖u w‖ * ‖cPartial j u w‖) ≤
          (n : ℝ) * ‖u w‖ ^ 2 + ∑ j, ‖cPartial j u w‖ ^ 2 := by
        calc ∑ j : Fin n, (2 * ‖u w‖ * ‖cPartial j u w‖)
            ≤ ∑ j : Fin n, (‖u w‖ ^ 2 + ‖cPartial j u w‖ ^ 2) :=
              Finset.sum_le_sum fun j _ ↦ two_mul_le_add_sq _ _
          _ = (n : ℝ) * ‖u w‖ ^ 2 + ∑ j, ‖cPartial j u w‖ ^ 2 := by
              simp [Finset.sum_add_distrib]
      have hle_n1 : (n : ℝ) * ‖u w‖ ^ 2 + ∑ j, ‖cPartial j u w‖ ^ 2 ≤
          ((n : ℝ) + 1) * E t := by
        have hsum_nn : 0 ≤ ∑ j, ‖cPartial j u w‖ ^ 2 :=
          Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        dsimp only [E, w]
        nlinarith [sq_nonneg ‖u (γ t)‖, Nat.cast_nonneg (α := ℝ) n]
      calc 2 * inner ℝ (u w) (fderiv ℂ u w z)
          ≤ 2 * (‖u w‖ * ‖fderiv ℂ u w z‖) := by linarith
        _ ≤ 2 * (‖u w‖ * (ρ * ∑ j, ‖cPartial j u w‖)) := by gcongr
        _ = ρ * ∑ j : Fin n, (2 * ‖u w‖ * ‖cPartial j u w‖) := by
            simp_rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ ≤ ρ * (((n : ℝ) + 1) * E t) :=
            mul_le_mul_of_nonneg_left (hsq_sum.trans hle_n1) hρ.le
        _ = ρ * ((n : ℝ) + 1) * E t := by ring
    have hfdu_bd : ∀ j : Fin n, ‖fderiv ℂ (cPartial j u) w z‖ ≤
        (n : ℝ) * ρ * (M₁ * ∑ k, ‖cPartial k u w‖ + M₀ * ‖u w‖) := by
      intro j
      rw [fderiv_apply_eq_sum_cPartial (cPartial j u) w z]
      have hc2_bd : ∀ i : Fin n,
          ‖cPartial2 i j u w‖ ≤ M₁ * ∑ k, ‖cPartial k u w‖ + M₀ * ‖u w‖ := by
        intro i
        rw [hu.2 w hw i j]
        calc ‖∑ k, S.P k i j w * cPartial k u w + S.P0 i j w * u w‖
            ≤ ‖∑ k, S.P k i j w * cPartial k u w‖ + ‖S.P0 i j w * u w‖ := norm_add_le _ _
          _ ≤ ∑ k, ‖S.P k i j w * cPartial k u w‖ + ‖S.P0 i j w‖ * ‖u w‖ :=
              add_le_add (norm_sum_le _ _) (norm_mul _ _).le
          _ ≤ ∑ k, M₁ * ‖cPartial k u w‖ + M₀ * ‖u w‖ := by
              refine add_le_add (Finset.sum_le_sum fun k _ ↦ ?_) ?_
              · rw [norm_mul]
                exact mul_le_mul_of_nonneg_right (hw_bd.1 k i j) (norm_nonneg _)
              · exact mul_le_mul_of_nonneg_right (hw_bd.2 i j) (norm_nonneg _)
          _ = M₁ * ∑ k, ‖cPartial k u w‖ + M₀ * ‖u w‖ := by rw [← Finset.mul_sum]
      calc ‖∑ i, z i • cPartial i (cPartial j u) w‖
          ≤ ∑ i, ‖z i • cPartial2 i j u w‖ := norm_sum_le _ _
        _ = ∑ i, ‖z i‖ * ‖cPartial2 i j u w‖ := by
            refine Finset.sum_congr rfl fun i _ ↦ norm_smul _ _
        _ ≤ ∑ _i : Fin n, ρ * (M₁ * ∑ k, ‖cPartial k u w‖ + M₀ * ‖u w‖) :=
            Finset.sum_le_sum fun i _ ↦
              mul_le_mul (hz_coord i) (hc2_bd i) (norm_nonneg _) hρ.le
        _ = (n : ℝ) * ρ * (M₁ * ∑ k, ‖cPartial k u w‖ + M₀ * ‖u w‖) := by
            simp [mul_assoc]
    have hterm2 : ∑ j, 2 * inner ℝ (cPartial j u w) (fderiv ℂ (cPartial j u) w z) ≤
        ρ * (2 * (n : ℝ) ^ 2 * M₁ + (n : ℝ) * ((n : ℝ) + 1) * M₀) * E t := by
      have hterm2_step : ∑ j, 2 * inner ℝ (cPartial j u w) (fderiv ℂ (cPartial j u) w z) ≤
          (n : ℝ) * ρ * M₁ * ∑ j, ∑ k, (2 * ‖cPartial j u w‖ * ‖cPartial k u w‖) +
            (n : ℝ) * ρ * M₀ * ∑ j, (2 * ‖cPartial j u w‖ * ‖u w‖) := by
        calc ∑ j, 2 * inner ℝ (cPartial j u w) (fderiv ℂ (cPartial j u) w z)
            ≤ ∑ j, 2 * (‖cPartial j u w‖ * ‖fderiv ℂ (cPartial j u) w z‖) :=
              Finset.sum_le_sum fun j _ ↦ by
                linarith [real_inner_le_norm (cPartial j u w) (fderiv ℂ (cPartial j u) w z)]
          _ ≤ ∑ j, 2 * (‖cPartial j u w‖ *
                ((n : ℝ) * ρ * (M₁ * ∑ k, ‖cPartial k u w‖ + M₀ * ‖u w‖))) :=
              Finset.sum_le_sum fun j _ ↦
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left (hfdu_bd j) (norm_nonneg _)) (by positivity)
          _ = (n : ℝ) * ρ * M₁ * ∑ j, ∑ k, (2 * ‖cPartial j u w‖ * ‖cPartial k u w‖) +
                (n : ℝ) * ρ * M₀ * ∑ j, (2 * ‖cPartial j u w‖ * ‖u w‖) := by
              simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
              refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
                (Finset.sum_congr rfl fun j _ ↦ by ring)
              refine Finset.sum_congr rfl fun k _ ↦ by ring
      have hsum_jk : ∑ j : Fin n, ∑ k : Fin n, (2 * ‖cPartial j u w‖ * ‖cPartial k u w‖) ≤
          2 * (n : ℝ) * E t := by
        calc ∑ j : Fin n, ∑ k : Fin n, (2 * ‖cPartial j u w‖ * ‖cPartial k u w‖)
            ≤ ∑ j : Fin n, ∑ k : Fin n, (‖cPartial j u w‖ ^ 2 + ‖cPartial k u w‖ ^ 2) :=
              Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ two_mul_le_add_sq _ _
          _ = 2 * (n : ℝ) * ∑ j, ‖cPartial j u w‖ ^ 2 := by
              simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
                Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
              ring
          _ ≤ 2 * (n : ℝ) * E t := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              dsimp only [E, w]
              linarith [sq_nonneg ‖u (γ t)‖]
      have hsum_ju : ∑ j : Fin n, (2 * ‖cPartial j u w‖ * ‖u w‖) ≤ ((n : ℝ) + 1) * E t := by
        calc ∑ j : Fin n, (2 * ‖cPartial j u w‖ * ‖u w‖)
            ≤ ∑ j : Fin n, (‖cPartial j u w‖ ^ 2 + ‖u w‖ ^ 2) :=
              Finset.sum_le_sum fun j _ ↦ two_mul_le_add_sq _ _
          _ = ∑ j, ‖cPartial j u w‖ ^ 2 + (n : ℝ) * ‖u w‖ ^ 2 := by
              simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
                Fintype.card_fin, nsmul_eq_mul]
          _ ≤ ((n : ℝ) + 1) * E t := by
              have hsum_nn : 0 ≤ ∑ j, ‖cPartial j u w‖ ^ 2 :=
                Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
              dsimp only [E, w]
              nlinarith [sq_nonneg ‖u (γ t)‖, Nat.cast_nonneg (α := ℝ) n]
      calc ∑ j, 2 * inner ℝ (cPartial j u w) (fderiv ℂ (cPartial j u) w z)
          ≤ (n : ℝ) * ρ * M₁ * ∑ j, ∑ k, (2 * ‖cPartial j u w‖ * ‖cPartial k u w‖) +
              (n : ℝ) * ρ * M₀ * ∑ j, (2 * ‖cPartial j u w‖ * ‖u w‖) := hterm2_step
        _ ≤ (n : ℝ) * ρ * M₁ * (2 * (n : ℝ) * E t) +
              (n : ℝ) * ρ * M₀ * (((n : ℝ) + 1) * E t) :=
            add_le_add (mul_le_mul_of_nonneg_left hsum_jk (by positivity))
              (mul_le_mul_of_nonneg_left hsum_ju (by positivity))
        _ = ρ * (2 * (n : ℝ) ^ 2 * M₁ + (n : ℝ) * ((n : ℝ) + 1) * M₀) * E t := by ring
    calc E' t
        = 2 * inner ℝ (u w) (fderiv ℂ u w z) +
            ∑ j, 2 * inner ℝ (cPartial j u w) (fderiv ℂ (cPartial j u) w z) := rfl
      _ ≤ ρ * ((n : ℝ) + 1) * E t +
            ρ * (2 * (n : ℝ) ^ 2 * M₁ + (n : ℝ) * ((n : ℝ) + 1) * M₀) * E t :=
          add_le_add hterm1 hterm2
      _ = K * E t := by dsimp only [K, pdeGronwallConst]; ring
  let Φ : ℝ → ℝ := fun t ↦ Real.exp (-K * t) * E t
  have hΦ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt Φ (Real.exp (-K * t) * (E' t - K * E t)) t := by
    intro t ht
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-K * s)) (Real.exp (-K * t) * (-K)) t := by
      simpa using ((hasDerivAt_id t).const_mul (-K)).exp
    have hmul := hexp.mul (hE_deriv t ht)
    convert hmul using 1
    ring
  have hΦ_cont : ContinuousOn Φ (Set.Icc 0 1) :=
    fun t ht ↦ (hΦ_deriv t ht).continuousAt.continuousWithinAt
  have hΦ_rderiv : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      HasDerivWithinAt Φ (Real.exp (-K * t) * (E' t - K * E t)) (Set.Ici t) t :=
    fun t ht ↦ (hΦ_deriv t (Set.Ico_subset_Icc_self ht)).hasDerivWithinAt
  have hΦ_nonpos : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      Real.exp (-K * t) * (E' t - K * E t) ≤ 0 := fun t ht ↦
    mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      (sub_nonpos.mpr (hE_ineq t (Set.Ico_subset_Icc_self ht)))
  have hΦ1_le : Φ 1 ≤ Φ 0 :=
    image_le_of_deriv_right_le_deriv_boundary hΦ_cont hΦ_rderiv (B := fun _ ↦ Φ 0) (B' := fun _ ↦ 0)
      le_rfl continuousOn_const (fun _ _ ↦ (hasDerivAt_const _ (Φ 0)).hasDerivWithinAt) hΦ_nonpos
      (Set.right_mem_Icc.mpr zero_le_one)
  have hE1_le : E 1 ≤ E 0 * Real.exp K := by
    have hΦ0 : Φ 0 = E 0 := by simp [Φ]
    have hΦ1 : Φ 1 = Real.exp (-K) * E 1 := by simp [Φ]
    rw [hΦ0, hΦ1, Real.exp_neg] at hΦ1_le
    have hmul := mul_le_mul_of_nonneg_left hΦ1_le (Real.exp_pos K).le
    rw [← mul_assoc, mul_inv_cancel₀ (Real.exp_ne_zero K), one_mul] at hmul
    linarith
  have hγ0 : γ 0 = 0 := by simp [γ]
  have hγ1 : γ 1 = z := by simp [γ]
  simpa [E, hγ0, hγ1] using hE1_le

/-- Existential form of `pde_solution_norm_sq_add_grad_le` exhibiting `K ≥ 0` uniformly over all
`SchwarzianPDE n` systems and solutions `u`. -/
theorem exists_pde_solution_norm_sq_add_grad_le (n : ℕ) {ρ M₁ M₀ : ℝ}
    (hρ : 0 < ρ) (hM₁ : 0 ≤ M₁) (hM₀ : 0 ≤ M₀) :
    ∃ K ≥ 0, ∀ (S : SchwarzianPDE n) (u : (Fin n → ℂ) → ℂ),
      (∀ z ∈ Metric.ball (0 : Fin n → ℂ) ρ,
        (∀ k i j, ‖S.P k i j z‖ ≤ M₁) ∧ (∀ i j, ‖S.P0 i j z‖ ≤ M₀)) →
      S.IsSolution (Metric.ball 0 ρ) u →
      ∀ z ∈ Metric.ball 0 ρ,
        ‖u z‖ ^ 2 + ∑ j, ‖cPartial j u z‖ ^ 2 ≤
          (‖u 0‖ ^ 2 + ∑ j, ‖cPartial j u 0‖ ^ 2) * Real.exp K :=
  ⟨pdeGronwallConst n ρ M₁ M₀, pdeGronwallConst_nonneg hρ hM₁ hM₀,
    fun _ _ hbd hu _ hz ↦ pde_solution_norm_sq_add_grad_le hρ hM₁ hM₀ hbd hu hz⟩

end Papers.arxiv_2208_06934
