module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. A. Larkin, "Global Regular Solutions for
   the Multi-dimensional Kuramoto-Sivashinsky Equation posed on Smooth Domains",
   arXiv:2203.14739v1, https://arxiv.org/abs/2203.14739. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2203_14739.WeakCompactness

import PaperLib.Analysis.EllipticBoundarySystems.StokesFlux
import PaperLib.Analysis.NonlinearParabolicRegularity.NeumannSpectrum
import PaperLib.Analysis.Sobolev.BanachAubinLions
import PaperLib.Analysis.Sobolev.WkpReflexive
import PaperLib.Probability.VariationalSPDE.ReflexiveCompactness
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Galerkin Weak–Strong Limit Passage for the Multi-Dimensional Kuramoto–Sivashinsky System

This module carries out the compactness and limit-passage step of Theorem 3.1 in N. A. Larkin
(`arXiv:2203.14739v1`) under standard Lean axioms,
passing from a `GalerkinApproxSequence` `(u_gal N, ut_gal N)` on `Ω × [0, ∞)` to a global
strong–regular solution `(u, u_t, u_h2)` satisfying `IsRegularKSSolution`, the initial condition
`u_h2 0 = u₀`, and the pointwise exponential decay and integrated dissipation bounds
`(3.11)`–`(3.12)` for all `t ≥ 0`:

1. **Finite-horizon joint extraction (`LocalGalerkinLimit`, `exists_localGalerkinLimit_step`)**:
   on each `(0, M + 1)`, extracts a subsequence along which `u_gal` converges weakly in
   `L²((0, M + 1); W^{4,2}(Ω))`, `ut_gal` converges weakly in `L²((0, M + 1); L²(Ω))`, and
   `Wkp.value 4 (u_gal ·)` converges strongly in `L²((0, M + 1); L²(Ω))` by Banach Aubin–Lions
   (`exists_subseq_tendsto_compLp_of_ae_add_intervalIntegral` +
   `isCompactOperator_valueL_smoothDomain`).
2. **Cantor diagonal extraction and infinite-horizon gluing**:
   diagonalizes across `M : ℕ` (`exists_diagonal_subseq`), verifies compatibility on `(0, M₁ + 1)
   ⊆ (0, M₂ + 1)` (`ae_eq_of_weak_bochner_eq`), and glues into global curves `(u, u_t)` on `(0, ∞)`
   satisfying `memLp_two_h4`, `memLp_two_dt`, Navier boundary conditions `dirichlet_u` and
   `dirichlet_laplacian` (`ae_mem_closedSubmodule_of_weak_bochner`), `bochner_ftc`, and the strong
   `L²(Ω)` Kuramoto–Sivashinsky PDE `pde_ae` (`tendsto_integral_inner_ksNonlinearityLp_basis` +
   completeness of `D.basis`).

## Main declarations

* `Papers.arxiv_2203_14739.exists_subseq_galerkin_weak_limit`

## Source correspondence

* Completes the Galerkin compactness and limit passage in Theorem 3.1 of
  `main.tex` (`arXiv:2203.14739v1`, lines 279–349).
-/

public section

noncomputable section

namespace Papers.arxiv_2203_14739

open Bornology Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Real Topology ZeroAtInfty

section LocalExtraction

private lemma isFiniteMeasure_Ioo_horizon (T₁ : ℝ) :
    IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) T₁)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩

private lemma two_div_two_sub_one : (2 : ℝ) / ((2 : ℝ) - 1) = 2 := by norm_num

private lemma ennreal_ofReal_two_eq : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num

private lemma l2_abs_integral_mul_le' {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f g : Lp ℝ 2 μ) :
    Integrable (fun x ↦ |f x * g x|) μ ∧ ∫ x, |f x * g x| ∂μ ≤ ‖f‖ * ‖g‖ := by
  have hf_abs : MemLp (fun x ↦ |f x|) 2 μ := (Lp.memLp f).norm
  have hg_abs : MemLp (fun x ↦ |g x|) 2 μ := (Lp.memLp g).norm
  let fA : Lp ℝ 2 μ := hf_abs.toLp (fun x ↦ |f x|)
  let gA : Lp ℝ 2 μ := hg_abs.toLp (fun x ↦ |g x|)
  have hfA_norm : ‖fA‖ = ‖f‖ := by
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hf_abs.coeFn_toLp]
    simp_rw [← Real.norm_eq_abs]
    rw [eLpNorm_norm f (Lp.aestronglyMeasurable f)]
  have hgA_norm : ‖gA‖ = ‖g‖ := by
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hg_abs.coeFn_toLp]
    simp_rw [← Real.norm_eq_abs]
    rw [eLpNorm_norm g (Lp.aestronglyMeasurable g)]
  have hint_inner : ∫ x, ⟪fA x, gA x⟫_ℝ ∂μ = ⟪fA, gA⟫_ℝ := (L2.inner_def fA gA).symm
  have hae : (fun x ↦ ⟪fA x, gA x⟫_ℝ) =ᵐ[μ] fun x ↦ |f x * g x| := by
    filter_upwards [hf_abs.coeFn_toLp, hg_abs.coeFn_toLp] with x hfx hgx
    rw [RCLike.inner_apply, conj_trivial, hfx, hgx, abs_mul, mul_comm]
  refine ⟨(L2.integrable_inner fA gA).congr hae, ?_⟩
  rw [← integral_congr_ae hae, hint_inner, ← hfA_norm, ← hgA_norm]
  exact real_inner_le_norm fA gA

private lemma tendsto_dual_pairing_of_tendsto_lp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure ℝ}
    {w_seq : ℕ → Lp E 2 μ} {w_lim : Lp E 2 μ} (htend : Tendsto w_seq atTop (𝓝 w_lim))
    {χ : ℝ → StrongDual ℝ E} (hχ : MemLp χ 2 μ) :
    Tendsto (fun m ↦ ∫ s, χ s (w_seq m s) ∂μ) atTop (𝓝 (∫ s, χ s (w_lim s) ∂μ)) := by
  have hint_fn : ∀ w : Lp E 2 μ, Integrable (fun s ↦ χ s (w s)) μ := fun w ↦ by
    have hsm : AEStronglyMeasurable (fun s ↦ χ s (w s)) μ :=
      (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := E) (F := ℝ)).continuous.comp_aestronglyMeasurable
        (hχ.aestronglyMeasurable.prodMk (Lp.aestronglyMeasurable w))
    obtain ⟨habs_int, _⟩ := l2_abs_integral_mul_le'
      (hχ.norm.toLp (fun s ↦ ‖χ s‖)) ((Lp.memLp w).norm.toLp (fun s ↦ ‖w s‖))
    refine habs_int.mono' hsm ?_
    filter_upwards [hχ.norm.coeFn_toLp, (Lp.memLp w).norm.coeFn_toLp] with s hs1 hs2
    rw [hs1, hs2, abs_mul, abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)]
    exact (χ s).le_opNorm (w s)
  let χN : Lp ℝ 2 μ := hχ.norm.toLp (fun s ↦ ‖χ s‖)
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun m ↦ ?_) (by simpa only [mul_zero] using
      (tendsto_iff_norm_sub_tendsto_zero.mp htend).const_mul ‖χN‖))
  rw [Real.norm_eq_abs, ← integral_sub (hint_fn (w_seq m)) (hint_fn w_lim)]
  let dN : Lp ℝ 2 μ := (Lp.memLp (w_seq m - w_lim)).norm.toLp (fun s ↦ ‖(w_seq m - w_lim) s‖)
  obtain ⟨habs_int, habs_le⟩ := l2_abs_integral_mul_le' χN dN
  have hdN_norm : ‖dN‖ = ‖w_seq m - w_lim‖ := by
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (Lp.memLp (w_seq m - w_lim)).norm.coeFn_toLp,
      eLpNorm_norm _ (Lp.aestronglyMeasurable _)]
  have hae_le : ∀ᵐ s ∂μ, ‖χ s (w_seq m s) - χ s (w_lim s)‖ ≤ |χN s * dN s| := by
    filter_upwards [hχ.norm.coeFn_toLp, (Lp.memLp (w_seq m - w_lim)).norm.coeFn_toLp,
      Lp.coeFn_sub (w_seq m) w_lim] with s hs1 hs2 hsub
    dsimp only [χN, dN]
    rw [hs1, hs2, hsub, Pi.sub_apply, abs_mul, abs_of_nonneg (norm_nonneg _),
      abs_of_nonneg (norm_nonneg _), ← map_sub]
    exact (χ s).le_opNorm _
  calc |∫ s, (χ s (w_seq m s) - χ s (w_lim s)) ∂μ|
      = ‖∫ s, (χ s (w_seq m s) - χ s (w_lim s)) ∂μ‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ s, ‖χ s (w_seq m s) - χ s (w_lim s)‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ s, |χN s * dN s| ∂μ :=
        integral_mono_ae ((hint_fn (w_seq m)).sub (hint_fn w_lim)).norm habs_int hae_le
    _ ≤ ‖χN‖ * ‖dN‖ := habs_le
    _ = ‖χN‖ * ‖w_seq m - w_lim‖ := by rw [hdN_norm]

/-- Bundled weak/strong limit data on the finite time interval `(0, (M : ℝ) + 1)` along a
subsequence `φ : ℕ → ℕ`. -/
private structure LocalGalerkinLimit {n : ℕ} {hn : 2 ≤ n} {hn7 : n ≤ 7} {l₀ l₁ : Fin n → ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n)))}
    {hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty}
    {D : PDE.DirichletEigenbasis hn Ω hΩ hΩ_ne}
    {u₀ : Fin n → TauCeti.Wkp volume Ω 2 2}
    (G : GalerkinApproxSequence hn hn7 l₀ l₁ D u₀) (M : ℕ) (φ : ℕ → ℕ) : Prop where
  exists_limits :
    ∃ (u_M : ℝ → Fin n → TauCeti.Wkp volume Ω 2 4)
      (ut_M : ℝ → Fin n → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))),
      (∀ j, StronglyMeasurable (fun s ↦ u_M s j)) ∧
      (∀ j, StronglyMeasurable (fun s ↦ ut_M s j)) ∧
      (∀ j, eLpNorm (fun s ↦ u_M s j) (ENNReal.ofReal 2)
        (volume.restrict (Ioo 0 ((M : ℝ) + 1))) ≤ ENNReal.ofReal G.M_h4) ∧
      (∀ j, eLpNorm (fun s ↦ ut_M s j) (ENNReal.ofReal 2)
        (volume.restrict (Ioo 0 ((M : ℝ) + 1))) ≤ ENNReal.ofReal G.M_dt) ∧
      (∀ j (ψ : ℝ → StrongDual ℝ (TauCeti.Wkp volume Ω 2 4)),
        MemLp ψ (ENNReal.ofReal 2) (volume.restrict (Ioo 0 ((M : ℝ) + 1))) →
          Tendsto (fun m ↦ ∫ s in Ioo 0 ((M : ℝ) + 1), ψ s (G.u_gal (φ m) s j)) atTop
            (𝓝 (∫ s in Ioo 0 ((M : ℝ) + 1), ψ s (u_M s j)))) ∧
      (∀ j (ψ : ℝ → StrongDual ℝ
          (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))),
        MemLp ψ (ENNReal.ofReal 2) (volume.restrict (Ioo 0 ((M : ℝ) + 1))) →
          Tendsto (fun m ↦ ∫ s in Ioo 0 ((M : ℝ) + 1), ψ s (G.ut_gal (φ m) s j)) atTop
            (𝓝 (∫ s in Ioo 0 ((M : ℝ) + 1), ψ s (ut_M s j)))) ∧
      (∀ j, Tendsto (fun m ↦ eLpNorm
          (fun s ↦ TauCeti.Wkp.value 4 (G.u_gal (φ m) s j) - TauCeti.Wkp.value 4 (u_M s j)) 2
          (volume.restrict (Ioo 0 ((M : ℝ) + 1)))) atTop (𝓝 0))

private lemma localGalerkinLimit_shift {n : ℕ} {hn : 2 ≤ n} {hn7 : n ≤ 7} {l₀ l₁ : Fin n → ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n)))}
    {hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty}
    {D : PDE.DirichletEigenbasis hn Ω hΩ hΩ_ne}
    {u₀ : Fin n → TauCeti.Wkp volume Ω 2 2}
    (G : GalerkinApproxSequence hn hn7 l₀ l₁ D u₀) (M : ℕ) (φ : ℕ → ℕ) (k : ℕ)
    (h : LocalGalerkinLimit G M (fun m ↦ φ (m + k))) :
    LocalGalerkinLimit G M φ := by
  rcases h with ⟨⟨u_M, ut_M, hu_sm, hut_sm, hu_bd, hut_bd, hu_wk, hut_wk, hstr⟩⟩
  refine ⟨⟨u_M, ut_M, hu_sm, hut_sm, hu_bd, hut_bd,
    fun j ψ hψ ↦ (tendsto_add_atTop_iff_nat k).mp (hu_wk j ψ hψ),
    fun j ψ hψ ↦ (tendsto_add_atTop_iff_nat k).mp (hut_wk j ψ hψ),
    fun j ↦ (tendsto_add_atTop_iff_nat k).mp (hstr j)⟩⟩

private lemma localGalerkinLimit_comp {n : ℕ} {hn : 2 ≤ n} {hn7 : n ≤ 7} {l₀ l₁ : Fin n → ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n)))}
    {hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty}
    {D : PDE.DirichletEigenbasis hn Ω hΩ hΩ_ne}
    {u₀ : Fin n → TauCeti.Wkp volume Ω 2 2}
    (G : GalerkinApproxSequence hn hn7 l₀ l₁ D u₀) (M : ℕ) (φ ψ : ℕ → ℕ) (hψ : StrictMono ψ)
    (h : LocalGalerkinLimit G M φ) :
    LocalGalerkinLimit G M (φ ∘ ψ) := by
  rcases h with ⟨⟨u_M, ut_M, hu_sm, hut_sm, hu_bd, hut_bd, hu_wk, hut_wk, hstr⟩⟩
  refine ⟨⟨u_M, ut_M, hu_sm, hut_sm, hu_bd, hut_bd,
    fun j χ hχ ↦ (hu_wk j χ hχ).comp hψ.tendsto_atTop,
    fun j χ hχ ↦ (hut_wk j χ hχ).comp hψ.tendsto_atTop,
    fun j ↦ (hstr j).comp hψ.tendsto_atTop⟩⟩

private lemma exists_weak_bochner_w4_fin {n : ℕ} {hn : 2 ≤ n} {hn7 : n ≤ 7} {l₀ l₁ : Fin n → ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n)))}
    {hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty}
    {D : PDE.DirichletEigenbasis hn Ω hΩ hΩ_ne}
    {u₀ : Fin n → TauCeti.Wkp volume Ω 2 2}
    (G : GalerkinApproxSequence hn hn7 l₀ l₁ D u₀) {T₁ : ℝ} (hT₁_pos : 0 < T₁)
    (τ : ℕ → ℕ) (hτ : StrictMono τ) :
    ∃ (σ : ℕ → ℕ) (u_j : Fin n → ℝ → TauCeti.Wkp volume Ω 2 4),
      StrictMono σ ∧
      (∀ j, StronglyMeasurable (u_j j)) ∧
      (∀ j, eLpNorm (u_j j) (ENNReal.ofReal 2) (volume.restrict (Ioo 0 T₁)) ≤
        ENNReal.ofReal G.M_h4) ∧
      (∀ j (ψ : ℝ → StrongDual ℝ (TauCeti.Wkp volume Ω 2 4)),
        MemLp ψ (ENNReal.ofReal 2) (volume.restrict (Ioo 0 T₁)) →
        Tendsto (fun m ↦ ∫ s in Ioo 0 T₁, ψ s (G.u_gal ((τ ∘ σ) m) s j)) atTop
          (𝓝 (∫ s in Ioo 0 T₁, ψ s (u_j j s)))) := by
  let μ : Measure ℝ := volume.restrict (Ioo 0 T₁)
  let _ : IsFiniteMeasure μ := isFiniteMeasure_Ioo_horizon T₁
  let W4 := TauCeti.Wkp volume Ω 2 4
  have hp2 : (1 : ℝ≥0∞) < 2 := by norm_num
  have _ : SeparableSpace W4 := TauCeti.Wkp.separableSpace ENNReal.ofNat_ne_top 4
  have hrefl_W4 : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ W4) :=
    TauCeti.Wkp.surjective_inclusionInDoubleDual hp2 ENNReal.ofNat_ne_top 4
  have hu_sm : ∀ N j, StronglyMeasurable (fun s ↦ G.u_gal N s j) := fun N j ↦
    ((Continuous.comp (continuous_apply j) (G.u_cont N)).stronglyMeasurable)
  have hu_mem : ∀ N j, MemLp (fun s ↦ G.u_gal N s j) 2 μ := fun N j ↦
    ((Continuous.comp (continuous_apply j)
      (G.u_cont N)).continuousOn).memLp_restrict_of_subset_isCompact
      (isCompact_Icc (a := 0) (b := T₁)) measurableSet_Ioo Ioo_subset_Icc_self 2
  have hu_eLp : ∀ N j, eLpNorm (fun s ↦ G.u_gal N s j) (ENNReal.ofReal 2) μ ≤
      ENNReal.ofReal G.M_h4 := fun N j ↦
    eLpNorm_two_le_of_intervalIntegral_sq_le hT₁_pos.le G.M_h4_nonneg (hu_mem N j)
      (G.integral_norm_h4_sq_le N hT₁_pos.le j)
  obtain ⟨σ₁, hσ₁_mono, hσ₁_u⟩ := exists_subseq_forall_fin
    (P := fun j φ ↦ ∃ u_j : ℝ → W4, StronglyMeasurable u_j ∧
      eLpNorm u_j (ENNReal.ofReal 2) μ ≤ ENNReal.ofReal G.M_h4 ∧
      ∀ ψ : ℝ → StrongDual ℝ W4, MemLp ψ (ENNReal.ofReal 2) μ →
        Tendsto (fun m ↦ ∫ s, ψ s (G.u_gal (φ m) s j) ∂μ) atTop (𝓝 (∫ s, ψ s (u_j s) ∂μ)))
    (fun j φ σ hσ ⟨u_j, hsm, hbd, hwk⟩ ↦
      ⟨u_j, hsm, hbd, fun ψ hψ ↦ (hwk ψ hψ).comp hσ.tendsto_atTop⟩)
    (fun j φ _ ↦ by
      obtain ⟨σ, u_j, hσ, hsm, hbd, hwk⟩ :=
        ProbabilityTheory.exists_subseq_tendsto_weak_bochner (μ := μ) hrefl_W4 one_lt_two
          G.M_h4_nonneg (fun m ↦ hu_sm (φ m) j) (fun m ↦ hu_eLp (φ m) j)
      rw [two_div_two_sub_one] at hwk
      exact ⟨σ, hσ, u_j, hsm, hbd, hwk⟩)
    hτ
  choose u_j hu_j_sm hu_j_bd hu_j_wk using hσ₁_u
  exact ⟨σ₁, u_j, hσ₁_mono, hu_j_sm, hu_j_bd, hu_j_wk⟩

private lemma exists_weak_bochner_l2_fin {n : ℕ} {hn : 2 ≤ n} {hn7 : n ≤ 7} {l₀ l₁ : Fin n → ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n)))}
    {hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty}
    {D : PDE.DirichletEigenbasis hn Ω hΩ hΩ_ne}
    {u₀ : Fin n → TauCeti.Wkp volume Ω 2 2}
    (G : GalerkinApproxSequence hn hn7 l₀ l₁ D u₀) {T₁ : ℝ} (hT₁_pos : 0 < T₁)
    (τ : ℕ → ℕ) (hτ : StrictMono τ) :
    ∃ (σ : ℕ → ℕ)
      (ut_j : Fin n → ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))),
      StrictMono σ ∧
      (∀ j, StronglyMeasurable (ut_j j)) ∧
      (∀ j, eLpNorm (ut_j j) (ENNReal.ofReal 2) (volume.restrict (Ioo 0 T₁)) ≤
        ENNReal.ofReal G.M_dt) ∧
      (∀ j (ψ : ℝ → StrongDual ℝ
          (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))),
        MemLp ψ (ENNReal.ofReal 2) (volume.restrict (Ioo 0 T₁)) →
        Tendsto (fun m ↦ ∫ s in Ioo 0 T₁, ψ s (G.ut_gal ((τ ∘ σ) m) s j)) atTop
          (𝓝 (∫ s in Ioo 0 T₁, ψ s (ut_j j s)))) := by
  let μ : Measure ℝ := volume.restrict (Ioo 0 T₁)
  let _ : IsFiniteMeasure μ := isFiniteMeasure_Ioo_horizon T₁
  let H := ↥(Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
  have hp2 : (1 : ℝ≥0∞) < 2 := by norm_num
  have _ : SeparableSpace H := TauCeti.Wkp.separableSpace ENNReal.ofNat_ne_top 0
  have hrefl_H : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ H) :=
    MeasureTheory.Lp.surjective_inclusionInDoubleDual hp2 ENNReal.ofNat_ne_top
  have hut_sm : ∀ N j, StronglyMeasurable (fun s ↦ G.ut_gal N s j) := fun N j ↦
    ((Continuous.comp (continuous_apply j) (G.ut_cont N)).stronglyMeasurable)
  have hut_mem : ∀ N j, MemLp (fun s ↦ G.ut_gal N s j) 2 μ := fun N j ↦
    ((Continuous.comp (continuous_apply j)
      (G.ut_cont N)).continuousOn).memLp_restrict_of_subset_isCompact
      (isCompact_Icc (a := 0) (b := T₁)) measurableSet_Ioo Ioo_subset_Icc_self 2
  have hut_eLp : ∀ N j, eLpNorm (fun s ↦ G.ut_gal N s j) (ENNReal.ofReal 2) μ ≤
      ENNReal.ofReal G.M_dt := fun N j ↦
    eLpNorm_two_le_of_intervalIntegral_sq_le hT₁_pos.le G.M_dt_nonneg (hut_mem N j)
      (G.integral_norm_dt_sq_le N hT₁_pos.le j)
  obtain ⟨σ₂, hσ₂_mono, hσ₂_ut⟩ := exists_subseq_forall_fin
    (P := fun j φ ↦ ∃ ut_j : ℝ → H, StronglyMeasurable ut_j ∧
      eLpNorm ut_j (ENNReal.ofReal 2) μ ≤ ENNReal.ofReal G.M_dt ∧
      ∀ ψ : ℝ → StrongDual ℝ H, MemLp ψ (ENNReal.ofReal 2) μ →
        Tendsto (fun m ↦ ∫ s, ψ s (G.ut_gal (φ m) s j) ∂μ) atTop (𝓝 (∫ s, ψ s (ut_j s) ∂μ)))
    (fun j φ σ hσ ⟨ut_j, hsm, hbd, hwk⟩ ↦
      ⟨ut_j, hsm, hbd, fun ψ hψ ↦ (hwk ψ hψ).comp hσ.tendsto_atTop⟩)
    (fun j φ _ ↦ by
      obtain ⟨σ, ut_j, hσ, hsm, hbd, hwk⟩ :=
        ProbabilityTheory.exists_subseq_tendsto_weak_bochner (μ := μ) hrefl_H one_lt_two
          G.M_dt_nonneg (fun m ↦ hut_sm (φ m) j) (fun m ↦ hut_eLp (φ m) j)
      rw [two_div_two_sub_one] at hwk
      exact ⟨σ, hσ, ut_j, hsm, hbd, hwk⟩)
    hτ
  choose ut_j hut_j_sm hut_j_bd hut_j_wk using hσ₂_ut
  exact ⟨σ₂, ut_j, hσ₂_mono, hut_j_sm, hut_j_bd, hut_j_wk⟩

private lemma exists_strong_bochner_l2_single_abstract {W0 H : Type*}
    [NormedAddCommGroup W0] [NormedSpace ℝ W0] [CompleteSpace W0]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    {T₁ : ℝ} (hT₁_pos : 0 < T₁) (ι₁ : W0 →L[ℝ] H) (hcompact : IsCompactOperator ι₁)
    {M₀ M₁ : ℝ}
    (w0Lp : ℕ → Lp W0 2 (volume.restrict (Ioo 0 T₁)))
    (vtLp : ℕ → Lp H 2 (volume.restrict (Ioo 0 T₁)))
    (hw0_norm : ∀ m, ‖w0Lp m‖ ≤ M₀) (hvt_norm : ∀ m, ‖vtLp m‖ ≤ M₁)
    (hanti : ∀ m, ∃ c : H,
      (fun t ↦ ContinuousLinearMap.id ℝ H (ι₁ (w0Lp m t))) =ᵐ[volume.restrict (Ioo 0 T₁)]
      fun t ↦ c + ∫ s in (0 : ℝ)..t, vtLp m s) :
    ∃ (σ : ℕ → ℕ) (v_lim : Lp H 2 (volume.restrict (Ioo 0 T₁))),
      StrictMono σ ∧ Tendsto (fun k ↦ ι₁.compLp (w0Lp (σ k))) atTop (𝓝 v_lim) :=
  TauCeti.exists_subseq_tendsto_compLp_of_ae_add_intervalIntegral
    (X₀ := W0) (X₁ := H) (X₂ := H)
    (p := 2) (q := 2) ENNReal.ofNat_ne_top (by norm_num : (1 : ℝ≥0∞) < 2)
    hcompact (ι₂ := ContinuousLinearMap.id ℝ H) Function.injective_id hT₁_pos
    hw0_norm hvt_norm hanti

private lemma exists_strong_bochner_l2_single {n : ℕ} {hn : 2 ≤ n} {hn7 : n ≤ 7}
    {l₀ l₁ : Fin n → ℝ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n)))}
    {hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty}
    {D : PDE.DirichletEigenbasis hn Ω hΩ hΩ_ne}
    {u₀ : Fin n → TauCeti.Wkp volume Ω 2 2}
    (G : GalerkinApproxSequence hn hn7 l₀ l₁ D u₀) {T₁ : ℝ} (hT₁_pos : 0 < T₁)
    (j : Fin n) (φ : ℕ → ℕ) :
    ∃ (σ : ℕ → ℕ)
      (v_lim : Lp ↥(Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) 2
        (volume.restrict (Ioo 0 T₁)))
      (comp_seq : ℕ → Lp ↥(Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) 2
        (volume.restrict (Ioo 0 T₁))),
      StrictMono σ ∧
      (∀ m, (comp_seq m : ℝ → ↥(Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))) =ᵐ[
          volume.restrict (Ioo 0 T₁)]
        fun s ↦ TauCeti.Wkp.value 4 (G.u_gal (φ m) s j)) ∧
      Tendsto (fun k ↦ comp_seq (σ k)) atTop (𝓝 v_lim) := by
  let μ : Measure ℝ := volume.restrict (Ioo 0 T₁)
  let _ : IsFiniteMeasure μ := isFiniteMeasure_Ioo_horizon T₁
  let H : Type := ↥(Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
  let W1 : Type := TauCeti.W1p volume Ω 2
  have hut_mem : ∀ N, MemLp (fun s ↦ G.ut_gal N s j) 2 μ := fun N ↦
    ((Continuous.comp (continuous_apply j)
      (G.ut_cont N)).continuousOn).memLp_restrict_of_subset_isCompact
      (isCompact_Icc (a := 0) (b := T₁)) measurableSet_Ioo Ioo_subset_Icc_self 2
  have hut_eLp : ∀ N, eLpNorm (fun s ↦ G.ut_gal N s j) (ENNReal.ofReal 2) μ ≤
      ENNReal.ofReal G.M_dt := fun N ↦
    eLpNorm_two_le_of_intervalIntegral_sq_le hT₁_pos.le G.M_dt_nonneg (hut_mem N)
      (G.integral_norm_dt_sq_le N hT₁_pos.le j)
  have hw1_cont : ∀ N, Continuous (fun s : ℝ ↦ TauCeti.Wkp.firstOrder 3 (G.u_gal N s j)) :=
    fun N ↦
      ((TauCeti.Wkp.firstOrderL 3).continuous.comp
        ((continuous_apply j).comp (G.u_cont N))).congr fun s ↦ TauCeti.Wkp.firstOrderL_apply 3 _
  have hw1_mem : ∀ N, MemLp (fun s ↦ TauCeti.Wkp.firstOrder 3 (G.u_gal N s j)) 2 μ := fun N ↦
    (hw1_cont N).continuousOn.memLp_restrict_of_subset_isCompact
      (isCompact_Icc (a := 0) (b := T₁)) measurableSet_Ioo Ioo_subset_Icc_self 2
  let w1Lp : ℕ → Lp W1 2 μ := fun N ↦ (hw1_mem N).toLp _
  let vtLp : ℕ → Lp H 2 μ := fun N ↦ (hut_mem N).toLp _
  have hw1_norm : ∀ N, ‖w1Lp N‖ ≤ G.M_h4 := fun N ↦ by
    have hpt : ∀ s, ‖TauCeti.Wkp.firstOrder 3 (G.u_gal N s j)‖ ≤ ‖G.u_gal N s j‖ := fun s ↦
      TauCeti.PDE.norm_firstOrder_le 3 (G.u_gal N s j)
    have hint_le : ∫ s in (0 : ℝ)..T₁,
        ‖TauCeti.Wkp.firstOrder 3 (G.u_gal N s j)‖ ^ 2 ≤ G.M_h4 ^ 2 :=
      (intervalIntegral.integral_mono_on hT₁_pos.le
        (((hw1_cont N).norm.pow 2).intervalIntegrable 0 T₁)
        ((((continuous_apply j).comp (G.u_cont N)).norm.pow 2).intervalIntegrable 0 T₁)
        fun s _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hpt s) 2).trans
        (G.integral_norm_h4_sq_le N hT₁_pos.le j)
    have heLp := eLpNorm_two_le_of_intervalIntegral_sq_le hT₁_pos.le G.M_h4_nonneg
      (hw1_mem N) hint_le
    rw [ennreal_ofReal_two_eq] at heLp
    rw [Lp.norm_def, eLpNorm_congr_ae (hw1_mem N).coeFn_toLp]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top heLp).trans_eq
      (ENNReal.toReal_ofReal G.M_h4_nonneg)
  have hvt_norm : ∀ N, ‖vtLp N‖ ≤ G.M_dt := fun N ↦ by
    have heLp := hut_eLp N
    rw [ennreal_ofReal_two_eq] at heLp
    rw [Lp.norm_def, eLpNorm_congr_ae (hut_mem N).coeFn_toLp]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top heLp).trans_eq
      (ENNReal.toReal_ofReal G.M_dt_nonneg)
  let ι₁ : W1 →L[ℝ] H := TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2)
  have hcompact_ι₁ : IsCompactOperator ι₁ :=
    TauCeti.PDE.isCompactOperator_valueL_smoothDomain hn hΩ
  have hanti : ∀ N, ∃ c : H,
      (fun t ↦ ContinuousLinearMap.id ℝ H (ι₁ (w1Lp N t))) =ᵐ[μ]
      fun t ↦ c + ∫ s in (0 : ℝ)..t, vtLp N s := fun N ↦ by
    refine ⟨TauCeti.Wkp.value 4 (G.u_gal N 0 j), ?_⟩
    filter_upwards [(hw1_mem N).coeFn_toLp, ae_restrict_mem measurableSet_Ioo] with t hwt ht
    dsimp only [ι₁]
    rw [ContinuousLinearMap.id_apply, hwt, TauCeti.W1p.valueL_apply,
      TauCeti.Wkp.value_firstOrder, G.bochner_ftc N j ht.1.le]
    congr 1
    refine intervalIntegral.integral_congr_ae ?_
    have hsub_t : Ioo 0 t ⊆ Ioo 0 T₁ := Ioo_subset_Ioo_right ht.2.le
    have hae_vt := ae_restrict_of_ae_restrict_of_subset hsub_t (hut_mem N).coeFn_toLp
    rw [ae_restrict_iff' measurableSet_Ioo] at hae_vt
    have hne_ae : ∀ᵐ s ∂volume, s ≠ t := ae_iff.mpr (by simp)
    filter_upwards [hae_vt, hne_ae] with s hs hne hs_uIoc
    rw [uIoc_of_le ht.1.le] at hs_uIoc
    exact (hs ⟨hs_uIoc.1, lt_of_le_of_ne hs_uIoc.2 hne⟩).symm
  obtain ⟨σ, v_lim, hσ, hlim⟩ :=
    exists_strong_bochner_l2_single_abstract hT₁_pos ι₁ hcompact_ι₁
      (fun m ↦ w1Lp (φ m)) (fun m ↦ vtLp (φ m))
      (fun m ↦ hw1_norm (φ m)) (fun m ↦ hvt_norm (φ m)) (fun m ↦ hanti (φ m))
  refine ⟨σ, v_lim, fun m ↦ ι₁.compLp (w1Lp (φ m)), hσ, fun m ↦ ?_, hlim⟩
  filter_upwards [ι₁.coeFn_compLp (w1Lp (φ m)), (hw1_mem (φ m)).coeFn_toLp] with s hs1 hs2
  dsimp only [ι₁] at hs1
  rw [hs1, hs2, TauCeti.W1p.valueL_apply, TauCeti.Wkp.value_firstOrder]

private lemma exists_strong_bochner_l2_fin {n : ℕ} {hn : 2 ≤ n} {hn7 : n ≤ 7} {l₀ l₁ : Fin n → ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n)))}
    {hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty}
    {D : PDE.DirichletEigenbasis hn Ω hΩ hΩ_ne}
    {u₀ : Fin n → TauCeti.Wkp volume Ω 2 2}
    (G : GalerkinApproxSequence hn hn7 l₀ l₁ D u₀) {T₁ : ℝ} (hT₁_pos : 0 < T₁)
    (τ : ℕ → ℕ) (hτ : StrictMono τ) :
    ∃ (σ : ℕ → ℕ)
      (v_lim : Fin n → Lp ↥(Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) 2
        (volume.restrict (Ioo 0 T₁))),
      StrictMono σ ∧
      ∀ j, ∃ comp_seq : ℕ → Lp ↥(Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) 2
          (volume.restrict (Ioo 0 T₁)),
        (∀ m, (comp_seq m : ℝ →
            ↥(Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))) =ᵐ[
              volume.restrict (Ioo 0 T₁)]
          fun s ↦ TauCeti.Wkp.value 4 (G.u_gal ((τ ∘ σ) m) s j)) ∧
        Tendsto comp_seq atTop (𝓝 (v_lim j)) := by
  let μ : Measure ℝ := volume.restrict (Ioo 0 T₁)
  let H : Type := ↥(Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
  obtain ⟨σ₃, hσ₃_mono, hσ₃_str⟩ := exists_subseq_forall_fin
    (P := fun j φ ↦ ∃ (v_lim : Lp H 2 μ) (comp_seq : ℕ → Lp H 2 μ),
      (∀ m, (comp_seq m : ℝ → H) =ᵐ[μ] fun s ↦ TauCeti.Wkp.value 4 (G.u_gal (φ m) s j)) ∧
      Tendsto comp_seq atTop (𝓝 v_lim))
    (fun j φ σ hσ ⟨v_lim, comp_seq, hae, hlim⟩ ↦
      ⟨v_lim, fun m ↦ comp_seq (σ m), fun m ↦ hae (σ m), hlim.comp hσ.tendsto_atTop⟩)
    (fun j φ _ ↦ by
      obtain ⟨σ, v_lim, comp_seq, hσ, hae, hlim⟩ :=
        exists_strong_bochner_l2_single G hT₁_pos j φ
      exact ⟨σ, hσ, v_lim, fun k ↦ comp_seq (σ k), fun k ↦ hae (σ k), hlim⟩)
    hτ
  choose v_lim hv_lim_data using hσ₃_str
  exact ⟨σ₃, v_lim, hσ₃_mono, hv_lim_data⟩

private lemma exists_localGalerkinLimit_step {n : ℕ} {hn : 2 ≤ n} {hn7 : n ≤ 7}
    {l₀ l₁ : Fin n → ℝ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n)))}
    {hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty}
    {D : PDE.DirichletEigenbasis hn Ω hΩ hΩ_ne}
    {u₀ : Fin n → TauCeti.Wkp volume Ω 2 2}
    (G : GalerkinApproxSequence hn hn7 l₀ l₁ D u₀) (M : ℕ) (τ : ℕ → ℕ) (hτ : StrictMono τ) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ LocalGalerkinLimit G M (τ ∘ ψ) := by
  let T₁ : ℝ := (M : ℝ) + 1
  have hT₁_pos : 0 < T₁ := by positivity
  let μ : Measure ℝ := volume.restrict (Ioo 0 T₁)
  let _ : IsFiniteMeasure μ := isFiniteMeasure_Ioo_horizon T₁
  let W4 : Type := TauCeti.Wkp volume Ω 2 4
  let H : Type := ↥(Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
  have _ : SeparableSpace H := TauCeti.Wkp.separableSpace ENNReal.ofNat_ne_top 0
  obtain ⟨σ₁, u_j, hσ₁_mono, hu_j_sm, hu_j_bd, hu_j_wk⟩ :=
    exists_weak_bochner_w4_fin G hT₁_pos τ hτ
  obtain ⟨σ₂, ut_j, hσ₂_mono, hut_j_sm, hut_j_bd, hut_j_wk⟩ :=
    exists_weak_bochner_l2_fin G hT₁_pos (τ ∘ σ₁) (hτ.comp hσ₁_mono)
  obtain ⟨σ₃, v_lim, hσ₃_mono, hv_lim_data⟩ :=
    exists_strong_bochner_l2_fin G hT₁_pos ((τ ∘ σ₁) ∘ σ₂) ((hτ.comp hσ₁_mono).comp hσ₂_mono)
  let ψ_sub : ℕ → ℕ := σ₁ ∘ σ₂ ∘ σ₃
  have hψ_mono : StrictMono ψ_sub := hσ₁_mono.comp (hσ₂_mono.comp hσ₃_mono)
  refine ⟨ψ_sub, hψ_mono, ⟨⟨fun s j ↦ u_j j s, fun s j ↦ ut_j j s, hu_j_sm, hut_j_sm,
    hu_j_bd, hut_j_bd,
    fun j χ hχ ↦ (hu_j_wk j χ hχ).comp (hσ₂_mono.comp hσ₃_mono).tendsto_atTop,
    fun j χ hχ ↦ (hut_j_wk j χ hχ).comp hσ₃_mono.tendsto_atTop,
    fun j ↦ ?_⟩⟩⟩
  obtain ⟨comp_seq, hcomp_ae, hv_lim_tend⟩ := hv_lim_data j
  have hu_j_mem : MemLp (u_j j) 2 μ := by
    rw [memLp_iff]
    simpa only [ennreal_ofReal_two_eq] using (hu_j_bd j).trans_lt ENNReal.ofReal_lt_top
  have hval_uj_mem : MemLp (fun s ↦ TauCeti.Wkp.value 4 (u_j j s)) 2 μ :=
    ((TauCeti.Wkp.valueL 4).comp_memLp' hu_j_mem).congr_norm
      (hu_j_sm j |> (TauCeti.Wkp.valueL 4).continuous.comp_stronglyMeasurable
        |>.aestronglyMeasurable.congr
        (Eventually.of_forall fun s ↦ TauCeti.Wkp.valueL_apply 4 (u_j j s)))
      (Eventually.of_forall fun s ↦ congrArg norm (TauCeti.Wkp.valueL_apply 4 (u_j j s)))
  have hv_ae_eq : (v_lim j : ℝ → H) =ᵐ[μ] fun s ↦ TauCeti.Wkp.value 4 (u_j j s) := by
    refine ae_eq_of_weak_bochner_eq (Lp.memLp (v_lim j)) hval_uj_mem fun χ hχ ↦ ?_
    have hχ2 : MemLp χ 2 μ := hχ.mono_exponent ennreal_ofReal_two_eq.symm.le
    have hlim_strong := tendsto_dual_pairing_of_tendsto_lp hv_lim_tend hχ2
    let ψ_w4 : ℝ → StrongDual ℝ W4 := fun s ↦ (χ s).comp (TauCeti.Wkp.valueL 4)
    have hψ_w4_mem : MemLp ψ_w4 (ENNReal.ofReal 2) μ := by
      have hsm : AEStronglyMeasurable ψ_w4 μ :=
        ((ContinuousLinearMap.compL ℝ W4 H ℝ).flip (TauCeti.Wkp.valueL 4)).continuous
          |>.comp_aestronglyMeasurable hχ2.aestronglyMeasurable
      have hmem2 : MemLp ψ_w4 2 μ :=
        (hχ2.norm.const_mul ‖(TauCeti.Wkp.valueL 4 : W4 →L[ℝ] H)‖).mono' hsm
          (Eventually.of_forall fun s ↦
            ((ContinuousLinearMap.opNorm_comp_le (χ s)
              (TauCeti.Wkp.valueL 4 : W4 →L[ℝ] H)).trans_eq (mul_comm _ _)))
      exact hmem2.mono_exponent ennreal_ofReal_two_eq.le
    have hlim_weak : Tendsto (fun m ↦ ∫ s, χ s (comp_seq m s) ∂μ) atTop
        (𝓝 (∫ s, χ s (TauCeti.Wkp.value 4 (u_j j s)) ∂μ)) := by
      have htarget : ∫ s, ψ_w4 s (u_j j s) ∂μ = ∫ s, χ s (TauCeti.Wkp.value 4 (u_j j s)) ∂μ :=
        integral_congr_ae (Eventually.of_forall fun s ↦ by
          dsimp only [ψ_w4, ContinuousLinearMap.comp_apply]
          rw [TauCeti.Wkp.valueL_apply])
      rw [← htarget]
      refine ((hu_j_wk j ψ_w4 hψ_w4_mem).comp
        (hσ₂_mono.comp hσ₃_mono).tendsto_atTop).congr fun m ↦ integral_congr_ae ?_
      filter_upwards [hcomp_ae m] with s hs
      dsimp only [ψ_w4, ContinuousLinearMap.comp_apply]
      rw [TauCeti.Wkp.valueL_apply]
      exact congrArg (χ s) hs.symm
    exact tendsto_nhds_unique hlim_strong hlim_weak
  refine ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' comp_seq (v_lim j)).mp hv_lim_tend).congr
    fun m ↦ eLpNorm_congr_ae ?_
  filter_upwards [hcomp_ae m, hv_ae_eq] with s hs1 hs2
  change comp_seq m s - v_lim j s =
    TauCeti.Wkp.value 4 (G.u_gal ((((τ ∘ σ₁) ∘ σ₂) ∘ σ₃) m) s j) - TauCeti.Wkp.value 4 (u_j j s)
  rw [hs1, hs2]

end LocalExtraction

section GlobalLimitPassage

private lemma ae_Ioi_of_forall_Ioo (P : ℝ → Prop)
    (hM : ∀ M : ℕ, ∀ᵐ t ∂volume.restrict (Ioo 0 ((M : ℝ) + 1)), P t) :
    ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), P t := by
  rw [ae_restrict_iff' measurableSet_Ioi]
  have hall : ∀ᵐ t, ∀ M : ℕ, t ∈ Ioo 0 ((M : ℝ) + 1) → P t := by
    rw [ae_all_iff]
    intro M
    have h := hM M
    rwa [ae_restrict_iff' measurableSet_Ioo] at h
  filter_upwards [hall] with t ht ht_pos
  obtain ⟨M, hM_gt⟩ := exists_nat_gt t
  exact ht M ⟨ht_pos, hM_gt.trans (by linarith)⟩

private lemma memLp_indicator_strongDual {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T₁ T₂ : ℝ} {ψ : ℝ → StrongDual ℝ E}
    (hψ : MemLp ψ (ENNReal.ofReal 2) (volume.restrict (Ioo 0 T₁))) :
    MemLp ((Ioo 0 T₁).indicator ψ) (ENNReal.ofReal 2) (volume.restrict (Ioo 0 T₂)) := by
  have h1 : MemLp ψ 2 (volume.restrict (Ioo 0 T₁)) :=
    hψ.mono_exponent ennreal_ofReal_two_eq.symm.le
  have hsm : AEStronglyMeasurable ((Ioo 0 T₁).indicator ψ) (volume.restrict (Ioo 0 T₂)) :=
    ((aestronglyMeasurable_indicator_iff measurableSet_Ioo).mpr
      h1.aestronglyMeasurable).mono_measure Measure.restrict_le_self
  have heLp : eLpNorm ((Ioo 0 T₁).indicator ψ) 2 (volume.restrict (Ioo 0 T₂)) ≤
      eLpNorm ψ 2 (volume.restrict (Ioo 0 T₁)) := by
    rw [← eLpNorm_indicator_eq_eLpNorm_restrict (μ := volume) (f := ψ)
      measurableSet_Ioo.nullMeasurableSet]
    exact eLpNorm_mono_measure _ Measure.restrict_le_self
  have hmem2 : MemLp ((Ioo 0 T₁).indicator ψ) 2 (volume.restrict (Ioo 0 T₂)) :=
    (memLp_iff.mpr (heLp.trans_lt h1.eLpNorm_lt_top)).congr_norm hsm
      (Eventually.of_forall fun _ ↦ rfl)
  exact hmem2.mono_exponent ennreal_ofReal_two_eq.le

private lemma glued_ae_eq_loc {E : Type*} {f_loc : ℕ → ℝ → E}
    (hcompat : ∀ {k M : ℕ}, k ≤ M →
      (fun s ↦ f_loc k s) =ᵐ[volume.restrict (Ioo 0 ((k : ℝ) + 1))] (fun s ↦ f_loc M s))
    (M : ℕ) :
    (fun s ↦ if 0 < s then f_loc ⌊s⌋₊ s else f_loc 0 s) =ᵐ[
      volume.restrict (Ioo 0 ((M : ℝ) + 1))]
      (fun s ↦ f_loc M s) := by
  let μ_M : Measure ℝ := volume.restrict (Ioo 0 ((M : ℝ) + 1))
  have hk_ae : ∀ k : ℕ, ∀ᵐ s ∂μ_M, k ≤ M → s ∈ Ioo 0 ((k : ℝ) + 1) → f_loc k s = f_loc M s := by
    intro k
    by_cases hk : k ≤ M
    · have hc := hcompat hk
      rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo] at hc
      rw [ae_restrict_iff' measurableSet_Ioo]
      filter_upwards [hc] with s hs _ _ hs_k
      exact hs hs_k
    · exact Eventually.of_forall fun _ h ↦ absurd h hk
  filter_upwards [ae_all_iff.mpr hk_ae, ae_restrict_mem measurableSet_Ioo] with s hs hs_mem
  have hfl_le : ⌊s⌋₊ ≤ M := by
    by_contra! hgt
    have hge : (M : ℝ) + 1 ≤ (⌊s⌋₊ : ℝ) := by exact_mod_cast hgt
    linarith [Nat.floor_le hs_mem.1.le, hs_mem.2]
  have hs_in : s ∈ Ioo 0 ((⌊s⌋₊ : ℝ) + 1) :=
    ⟨hs_mem.1, Nat.lt_floor_add_one s⟩
  have hite : (if 0 < s then f_loc ⌊s⌋₊ s else f_loc 0 s) = f_loc ⌊s⌋₊ s :=
    ite_eq_left_iff.mpr fun h ↦ absurd hs_mem.1 h
  rw [hite]
  exact hs ⌊s⌋₊ hfl_le hs_in

private lemma dual_indicator_memLp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T₁ : ℝ} {S : Set ℝ} (hS_meas : MeasurableSet S) (ℓ : StrongDual ℝ E) :
    MemLp (S.indicator (fun _ ↦ ℓ)) (ENNReal.ofReal 2) (volume.restrict (Ioo 0 T₁)) := by
  have _ : IsFiniteMeasure (volume.restrict (Ioo 0 T₁)) := isFiniteMeasure_Ioo_horizon T₁
  have hmem_top : MemLp (S.indicator (fun _ ↦ ℓ)) ⊤ (volume.restrict (Ioo 0 T₁)) := by
    refine memLp_top_of_bound ((stronglyMeasurable_const.indicator hS_meas).aestronglyMeasurable)
      ‖ℓ‖ (Eventually.of_forall fun t ↦ ?_)
    by_cases ht : t ∈ S <;> simp [ht]
  exact (hmem_top.mono_exponent le_top).mono_exponent ennreal_ofReal_two_eq.le

private lemma setIntegral_linear_map_tendsto {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] {T₁ : ℝ} {S : Set ℝ}
    (hS_sub : S ⊆ Ioo 0 T₁) (hS_meas : MeasurableSet S) (L : E →L[ℝ] F) (y : F)
    {u_seq : ℕ → ℝ → E} {u_lim : ℝ → E}
    (hwk : ∀ ψ : ℝ → StrongDual ℝ E,
      MemLp ψ (ENNReal.ofReal 2) (volume.restrict (Ioo 0 T₁)) →
      Tendsto (fun m ↦ ∫ s in Ioo 0 T₁, ψ s (u_seq m s)) atTop
        (𝓝 (∫ s in Ioo 0 T₁, ψ s (u_lim s)))) :
    Tendsto (fun m ↦ ∫ s in S, ⟪L (u_seq m s), y⟫_ℝ) atTop
      (𝓝 (∫ s in S, ⟪L (u_lim s), y⟫_ℝ)) := by
  let ℓ : StrongDual ℝ E := (innerSL ℝ y).comp L
  let ψ : ℝ → StrongDual ℝ E := S.indicator (fun _ ↦ ℓ)
  have hψ_mem : MemLp ψ (ENNReal.ofReal 2) (volume.restrict (Ioo 0 T₁)) :=
    dual_indicator_memLp hS_meas ℓ
  have hrew : ∀ w : ℝ → E, ∫ s in Ioo 0 T₁, ψ s (w s) = ∫ s in S, ⟪L (w s), y⟫_ℝ := fun w ↦ by
    rw [← integral_indicator measurableSet_Ioo, ← integral_indicator hS_meas]
    refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
    by_cases hs : s ∈ S
    · simp [ψ, hs, hS_sub hs, ℓ, real_inner_comm]
    · simp [ψ, hs]
  simpa only [hrew] using hwk ψ hψ_mem

private lemma hilbertBasis_ext_elem {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (b : HilbertBasis ℕ ℝ E)
    {x y : E} (h : ∀ k : ℕ, ⟪b k, x⟫_ℝ = ⟪b k, y⟫_ℝ) : x = y :=
  b.repr.injective <| lp.ext <| funext fun k ↦ by
    rw [b.repr_apply_apply, b.repr_apply_apply, h k]

private lemma fubini_inner_primitive_tendsto {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {T_M : ℝ} (hT_pos : 0 < T_M)
    {S : Set ℝ} (hS_sub : S ⊆ Ioo 0 T_M) (hS_meas : MeasurableSet S) (y : H)
    {ut_seq : ℕ → ℝ → H} {ut_lim : ℝ → H}
    (hut_seq : ∀ m, MemLp (ut_seq m) 2 (volume.restrict (Ioo 0 T_M)))
    (hut_lim : MemLp ut_lim 2 (volume.restrict (Ioo 0 T_M)))
    (hwk : ∀ ψ : ℝ → StrongDual ℝ H,
      MemLp ψ (ENNReal.ofReal 2) (volume.restrict (Ioo 0 T_M)) →
      Tendsto (fun m ↦ ∫ s in Ioo 0 T_M, ψ s (ut_seq m s)) atTop
        (𝓝 (∫ s in Ioo 0 T_M, ψ s (ut_lim s)))) :
    Tendsto (fun m ↦ ∫ s in S, ⟪y, ∫ r in (0 : ℝ)..s, ut_seq m r⟫_ℝ) atTop
      (𝓝 (∫ s in S, ⟪y, ∫ r in (0 : ℝ)..s, ut_lim r⟫_ℝ)) := by
  let μ_M : Measure ℝ := volume.restrict (Ioo 0 T_M)
  have _ : IsFiniteMeasure μ_M := isFiniteMeasure_Ioo_horizon T_M
  let χ : ℝ → StrongDual ℝ H := fun r ↦ (volume.real (S ∩ Ioi r)) • innerSL ℝ y
  have hχ_mem : MemLp χ (ENNReal.ofReal 2) μ_M := by
    have hmeas_w : Measurable (fun r : ℝ ↦ volume.real (S ∩ Ioi r)) := by
      have h_eq : (fun r : ℝ ↦ volume.real (S ∩ Ioi r)) =
          fun r ↦ ∫ s in S, (Ioi r).indicator (fun _ ↦ (1 : ℝ)) s := by
        ext r
        rw [setIntegral_indicator measurableSet_Ioi, setIntegral_const, smul_eq_mul, mul_one,
          Measure.real, Set.inter_comm]
      have hf_meas : StronglyMeasurable
          (Function.uncurry fun (r s : ℝ) ↦ (Ioi r).indicator (fun _ ↦ (1 : ℝ)) s) := by
        have hset : MeasurableSet {p : ℝ × ℝ | p.1 < p.2} :=
          (isOpen_lt continuous_fst continuous_snd).measurableSet
        have hm : Measurable (fun p : ℝ × ℝ ↦
            ({q : ℝ × ℝ | q.1 < q.2}).indicator (fun _ ↦ (1 : ℝ)) p) :=
          measurable_const.indicator hset
        have hfun : (Function.uncurry fun (r s : ℝ) ↦ (Ioi r).indicator (fun _ ↦ (1 : ℝ)) s) =
            fun p : ℝ × ℝ ↦ ({q : ℝ × ℝ | q.1 < q.2}).indicator (fun _ ↦ (1 : ℝ)) p := by
          ext ⟨r, s⟩
          by_cases hrs : r < s <;> simp [Function.uncurry, hrs]
        rw [hfun]
        exact hm.stronglyMeasurable
      have h_int : StronglyMeasurable
          (fun r : ℝ ↦ ∫ s in S, (Ioi r).indicator (fun _ ↦ (1 : ℝ)) s) :=
        hf_meas.integral_prod_right'
      rw [h_eq]
      exact h_int.measurable
    have hsm_χ : StronglyMeasurable χ :=
      hmeas_w.stronglyMeasurable.smul continuous_const.stronglyMeasurable
    have hbd_χ : ∀ r : ℝ, ‖χ r‖ ≤ T_M * ‖innerSL ℝ y‖ := fun r ↦ by
      have hsub_vol : volume.real (S ∩ Ioi r) ≤ T_M := by
        have h_le : volume.real (S ∩ Ioi r) ≤ volume.real (Ioo (0 : ℝ) T_M) :=
          measureReal_mono (Set.inter_subset_left.trans hS_sub)
            (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne)
        have hvol_eq : volume.real (Ioo (0 : ℝ) T_M) = T_M := by
          rw [measureReal_def, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hT_pos.le]
        exact h_le.trans_eq hvol_eq
      calc ‖χ r‖ = |volume.real (S ∩ Ioi r)| * ‖innerSL ℝ y‖ := by
            rw [norm_smul, Real.norm_eq_abs]
        _ = volume.real (S ∩ Ioi r) * ‖innerSL ℝ y‖ := by
            rw [abs_of_nonneg (measureReal_nonneg (μ := volume) (s := S ∩ Ioi r))]
        _ ≤ T_M * ‖innerSL ℝ y‖ := mul_le_mul_of_nonneg_right hsub_vol (norm_nonneg _)
    exact ((memLp_top_of_bound hsm_χ.aestronglyMeasurable
      (T_M * ‖innerSL ℝ y‖) (Eventually.of_forall hbd_χ)).mono_exponent
      le_top).mono_exponent ennreal_ofReal_two_eq.le
  have h_fubini : ∀ w : ℝ → H, MemLp w 2 μ_M →
      ∫ s in S, ⟪y, ∫ r in (0 : ℝ)..s, w r⟫_ℝ = ∫ r in Ioo 0 T_M, χ r (w r) := fun w hw_mem ↦ by
    let F : ℝ → ℝ → ℝ := fun s r ↦ if 0 < r ∧ r < s then ⟪y, w r⟫_ℝ else 0
    have hw_int : Integrable w μ_M := hw_mem.integrable one_le_two
    have hF_meas : AEStronglyMeasurable (Function.uncurry F)
        ((volume.restrict S).prod μ_M) := by
      have hset : MeasurableSet {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1} :=
        (measurableSet_lt measurable_const measurable_snd).inter
          (measurableSet_lt measurable_snd measurable_fst)
      have hg : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ ⟪y, w p.2⟫_ℝ)
          ((volume.restrict S).prod μ_M) :=
        ((innerSL ℝ y).continuous.comp_aestronglyMeasurable
          hw_int.aestronglyMeasurable).comp_snd
      refine (hg.indicator hset).congr (Eventually.of_forall fun p ↦ ?_)
      by_cases hp : 0 < p.2 ∧ p.2 < p.1 <;> simp [F, Function.uncurry, hp]
    have _ : IsFiniteMeasure (volume.restrict S) :=
      ⟨by
        rw [Measure.restrict_apply_univ]
        exact (measure_mono hS_sub (μ := volume)).trans_lt
          (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)⟩
    have hF_int : Integrable (Function.uncurry F) ((volume.restrict S).prod μ_M) := by
      have hdom : Integrable (fun p : ℝ × ℝ ↦ ‖⟪y, w p.2⟫_ℝ‖)
          ((volume.restrict S).prod μ_M) :=
        (((innerSL ℝ y).integrable_comp hw_int).norm).comp_snd (volume.restrict S)
      refine hdom.mono' hF_meas (Eventually.of_forall fun p ↦ ?_)
      rw [Real.norm_eq_abs, Function.uncurry]
      by_cases hp : 0 < p.2 ∧ p.2 < p.1
      · simp [F, hp]
      · simp [F, hp]
    have hleft : (∫ s in S, ∫ r in Ioo 0 T_M, F s r) =
        ∫ s in S, ⟪y, ∫ r in (0 : ℝ)..s, w r⟫_ℝ := by
      refine setIntegral_congr_ae hS_meas (Eventually.of_forall fun s hs ↦ ?_)
      have hs_mem : s ∈ Ioo 0 T_M := hS_sub hs
      have hw_iv : IntervalIntegrable w volume 0 s :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le hs_mem.1.le).mpr
          (hw_int.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo_right hs_mem.2.le) le_rfl))
      have hinner_comm : ⟪y, ∫ r in (0 : ℝ)..s, w r⟫_ℝ = ∫ r in (0 : ℝ)..s, ⟪y, w r⟫_ℝ :=
        ((innerSL ℝ y).intervalIntegral_comp_comm hw_iv).symm
      rw [hinner_comm, intervalIntegral.integral_of_le hs_mem.1.le, integral_Ioc_eq_integral_Ioo,
        ← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
      refine integral_congr_ae (Eventually.of_forall fun r ↦ ?_)
      by_cases hr0 : 0 < r
      · by_cases hrs : r < s
        · have h1 : r ∈ Ioo 0 T_M := ⟨hr0, hrs.trans hs_mem.2⟩
          have h2 : r ∈ Ioo 0 s := ⟨hr0, hrs⟩
          rw [indicator_of_mem h1, indicator_of_mem h2]
          dsimp only [F]
          exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨hr0, hrs⟩ h
        · have h2 : r ∉ Ioo 0 s := fun h ↦ hrs h.2
          by_cases hrM : r < T_M
          · have h1 : r ∈ Ioo 0 T_M := ⟨hr0, hrM⟩
            rw [indicator_of_mem h1, indicator_of_notMem h2]
            dsimp only [F]
            exact ite_eq_right_iff.mpr fun h ↦ absurd h.2 hrs
          · have h1 : r ∉ Ioo 0 T_M := fun h ↦ hrM h.2
            rw [indicator_of_notMem h1, indicator_of_notMem h2]
      · have h1 : r ∉ Ioo 0 T_M := fun h ↦ hr0 h.1
        have h2 : r ∉ Ioo 0 s := fun h ↦ hr0 h.1
        rw [indicator_of_notMem h1, indicator_of_notMem h2]
    have hright : (∫ r in Ioo 0 T_M, ∫ s in S, F s r) =
        ∫ r in Ioo 0 T_M, χ r (w r) := by
      refine setIntegral_congr_ae measurableSet_Ioo (Eventually.of_forall fun r hr ↦ ?_)
      have h_ind : (fun s ↦ F s r) = (Ioi r).indicator (fun _ ↦ ⟪y, w r⟫_ℝ) := by
        ext s
        by_cases hrs : r < s <;> simp [F, hr.1, hrs]
      rw [h_ind, setIntegral_indicator measurableSet_Ioi, setIntegral_const, smul_eq_mul]
      simp only [χ, smul_apply, innerSL_apply_apply, smul_eq_mul]
    exact hleft.symm.trans ((integral_integral_swap hF_int).trans hright)
  simpa only [h_fubini _ (hut_seq _), h_fubini _ hut_lim] using hwk χ hχ_mem

private lemma bochner_ftc_of_weak_limit {n : ℕ} {hn : 2 ≤ n} {hn7 : n ≤ 7} {l₀ l₁ : Fin n → ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n)))}
    {hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty}
    (D : PDE.DirichletEigenbasis hn Ω hΩ hΩ_ne)
    {u₀ : Fin n → TauCeti.Wkp volume Ω 2 2}
    (G : GalerkinApproxSequence hn hn7 l₀ l₁ D u₀)
    {φ : ℕ → ℕ} (hφ_mono : StrictMono φ)
    {u : ℝ → Fin n → TauCeti.Wkp volume Ω 2 4}
    {u_t : ℝ → Fin n → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    (hu_mem_loc : ∀ M : ℕ, ∀ j, MemLp (fun s ↦ u s j) 2 (volume.restrict (Ioo 0 ((M : ℝ) + 1))))
    (hut_mem_loc : ∀ M : ℕ, ∀ j, MemLp (fun s ↦ u_t s j) 2 (volume.restrict (Ioo 0 ((M : ℝ) + 1))))
    (hu_wk_M : ∀ (M : ℕ) j (ψ : ℝ → StrongDual ℝ (TauCeti.Wkp volume Ω 2 4)),
      MemLp ψ (ENNReal.ofReal 2) (volume.restrict (Ioo 0 ((M : ℝ) + 1))) →
      Tendsto (fun m ↦ ∫ s in Ioo 0 ((M : ℝ) + 1), ψ s (G.u_gal (φ m) s j)) atTop
        (𝓝 (∫ s in Ioo 0 ((M : ℝ) + 1), ψ s (u s j))))
    (hut_wk_M : ∀ (M : ℕ) j (ψ : ℝ → StrongDual ℝ
        (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))),
      MemLp ψ (ENNReal.ofReal 2) (volume.restrict (Ioo 0 ((M : ℝ) + 1))) →
      Tendsto (fun m ↦ ∫ s in Ioo 0 ((M : ℝ) + 1), ψ s (G.ut_gal (φ m) s j)) atTop
        (𝓝 (∫ s in Ioo 0 ((M : ℝ) + 1), ψ s (u_t s j))))
    (hut_gal_mem : ∀ N (M : ℕ) j, MemLp (fun s ↦ G.ut_gal N s j) 2
      (volume.restrict (Ioo 0 ((M : ℝ) + 1)))) :
    ∀ j : Fin n, ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
      TauCeti.Wkp.value 4 (u t j) =
        TauCeti.Wkp.value 2 (u₀ j) + ∫ s in (0 : ℝ)..t, u_t s j := by
  let H : Type := ↥(Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
  intro j
  refine ae_Ioi_of_forall_Ioo (fun t ↦ TauCeti.Wkp.value 4 (u t j) =
    TauCeti.Wkp.value 2 (u₀ j) + ∫ s in (0 : ℝ)..t, u_t s j) fun M ↦ ?_
  let T_M : ℝ := (M : ℝ) + 1
  let I_M : Set ℝ := Ioo 0 T_M
  let μ_M : Measure ℝ := volume.restrict I_M
  have _ : IsFiniteMeasure μ_M := isFiniteMeasure_Ioo_horizon T_M
  have hT_pos : 0 < T_M := by positivity
  have hut_int_M : Integrable (fun r ↦ u_t r j) μ_M :=
    (hut_mem_loc M j).integrable one_le_two
  have hut_int_iv : IntervalIntegrable (fun r ↦ u_t r j) volume 0 T_M :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hT_pos.le).mpr hut_int_M
  have hprim_cont : ContinuousOn (fun s ↦ ∫ r in (0 : ℝ)..s, u_t r j) (Icc 0 T_M) := by
    simpa only [uIcc_of_le hT_pos.le] using
      intervalIntegral.continuousOn_primitive_interval' hut_int_iv left_mem_uIcc
  have hprim_int : Integrable
      (fun s ↦ TauCeti.Wkp.value 2 (u₀ j) + ∫ r in (0 : ℝ)..s, u_t r j) μ_M :=
    (integrable_const _).add ((hprim_cont.integrableOn_Icc).mono_set Ioo_subset_Icc_self)
  have hval_int : Integrable (fun s ↦ TauCeti.Wkp.value 4 (u s j)) μ_M := by
    have h0 := ((TauCeti.Wkp.valueL 4).comp_memLp' (hu_mem_loc M j)).integrable one_le_two
    exact h0.congr (Eventually.of_forall fun s ↦ by
      dsimp only [Function.comp_def]
      rw [TauCeti.Wkp.valueL_apply])
  have hdiff_ae : ∀ᵐ s ∂μ_M,
      TauCeti.Wkp.value 4 (u s j) -
        (TauCeti.Wkp.value 2 (u₀ j) + ∫ r in (0 : ℝ)..s, u_t r j) = 0 := by
    have hb_ae : ∀ b : ℕ, ∀ᵐ s ∂μ_M,
        ⟪D.basis b, TauCeti.Wkp.value 4 (u s j) -
          (TauCeti.Wkp.value 2 (u₀ j) + ∫ r in (0 : ℝ)..s, u_t r j)⟫_ℝ = 0 := fun b ↦ by
      refine ae_eq_zero_of_forall_setIntegral_eq_of_sigmaFinite (fun S _ _ ↦ ?_)
        fun S hS _ ↦ ?_
      · exact ((innerSL ℝ (D.basis b)).integrable_comp (hval_int.sub hprim_int)).integrableOn
      · have hS_sub : S ∩ I_M ⊆ I_M := Set.inter_subset_right
        have hS_meas : MeasurableSet (S ∩ I_M) := hS.inter measurableSet_Ioo
        have hvol_ne_top : volume (S ∩ I_M) ≠ ⊤ :=
          ((measure_mono hS_sub (μ := volume)).trans_lt
            (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)).ne
        rw [Measure.restrict_restrict hS]
        have hcongr_sub :
            ∫ s in S ∩ I_M, ⟪D.basis b, TauCeti.Wkp.value 4 (u s j) -
                (TauCeti.Wkp.value 2 (u₀ j) + ∫ r in (0 : ℝ)..s, u_t r j)⟫_ℝ =
              ∫ s in S ∩ I_M, (⟪D.basis b, TauCeti.Wkp.value 4 (u s j)⟫_ℝ -
                (⟪D.basis b, TauCeti.Wkp.value 2 (u₀ j)⟫_ℝ +
                  ⟪D.basis b, ∫ r in (0 : ℝ)..s, u_t r j⟫_ℝ)) :=
          integral_congr_ae (Eventually.of_forall fun s ↦ by
            dsimp only
            rw [inner_sub_right, inner_add_right])
        rw [hcongr_sub]
        have h1_int : IntegrableOn (fun s ↦ ⟪D.basis b, TauCeti.Wkp.value 4 (u s j)⟫_ℝ)
            (S ∩ I_M) :=
          ((innerSL ℝ (D.basis b)).integrable_comp hval_int).mono_measure
            (Measure.restrict_mono hS_sub le_rfl)
        have h2_int : IntegrableOn
            (fun s ↦ ⟪D.basis b, TauCeti.Wkp.value 2 (u₀ j)⟫_ℝ +
              ⟪D.basis b, ∫ r in (0 : ℝ)..s, u_t r j⟫_ℝ) (S ∩ I_M) :=
          ((integrable_const _).add
            ((innerSL ℝ (D.basis b)).integrable_comp
              ((hprim_cont.integrableOn_Icc).mono_set Ioo_subset_Icc_self))).mono_measure
            (Measure.restrict_mono hS_sub le_rfl)
        rw [integral_sub h1_int h2_int]
        have h_lhs_tend : Tendsto (fun m ↦
            ∫ s in S ∩ I_M, ⟪D.basis b, TauCeti.Wkp.value 4 (G.u_gal (φ m) s j)⟫_ℝ)
            atTop (𝓝 (∫ s in S ∩ I_M, ⟪D.basis b, TauCeti.Wkp.value 4 (u s j)⟫_ℝ)) := by
          have hl := setIntegral_linear_map_tendsto hS_sub hS_meas
            (TauCeti.Wkp.valueL 4) (D.basis b) (hu_wk_M M j)
          have hrhs : ∫ s in S ∩ I_M, ⟪TauCeti.Wkp.valueL 4 (u s j), D.basis b⟫_ℝ =
              ∫ s in S ∩ I_M, ⟪D.basis b, TauCeti.Wkp.value 4 (u s j)⟫_ℝ :=
            integral_congr_ae (Eventually.of_forall fun s ↦ by
              dsimp only
              rw [TauCeti.Wkp.valueL_apply, real_inner_comm])
          rw [hrhs] at hl
          exact hl.congr fun m ↦ integral_congr_ae (Eventually.of_forall fun s ↦ by
            dsimp only
            rw [TauCeti.Wkp.valueL_apply, real_inner_comm])
        have h_rhs0_tend : Tendsto (fun m ↦
            ∫ _s in S ∩ I_M, ⟪D.basis b, TauCeti.Wkp.value 4 (G.u_gal (φ m) 0 j)⟫_ℝ)
            atTop (𝓝 (∫ _s in S ∩ I_M, ⟪D.basis b, TauCeti.Wkp.value 2 (u₀ j)⟫_ℝ)) := by
          have hval_tend : Tendsto (fun m ↦
              ⟪D.basis b, TauCeti.Wkp.value 4 (G.u_gal (φ m) 0 j)⟫_ℝ) atTop
              (𝓝 ⟪D.basis b, TauCeti.Wkp.value 2 (u₀ j)⟫_ℝ) := by
            have ht0 := (((TauCeti.Wkp.valueL 2).continuous.tendsto (u₀ j)).comp
              (G.tendsto_initial_h2 j)).comp hφ_mono.tendsto_atTop
            have ht_rew : Tendsto (fun m ↦ TauCeti.Wkp.value 4 (G.u_gal (φ m) 0 j))
                atTop (𝓝 (TauCeti.Wkp.value 2 (u₀ j))) := by
              rw [TauCeti.Wkp.valueL_apply] at ht0
              exact ht0.congr fun m ↦ by
                dsimp only [Function.comp_apply]
                rw [TauCeti.Wkp.valueL_apply, TauCeti.Wkp.value_lowerOrderIter]
            exact (innerSL ℝ (D.basis b)).continuous.tendsto _ |>.comp ht_rew
          simpa only [setIntegral_const, smul_eq_mul] using
            (hval_tend.const_mul (volume.real (S ∩ I_M)))
        have h_rhs1_tend := fubini_inner_primitive_tendsto hT_pos hS_sub hS_meas (D.basis b)
          (fun m ↦ hut_gal_mem (φ m) M j) (hut_mem_loc M j) (hut_wk_M M j)
        have h_seq_eq : ∀ m : ℕ,
            (∫ s in S ∩ I_M, ⟪D.basis b, TauCeti.Wkp.value 4 (G.u_gal (φ m) s j)⟫_ℝ) =
            (∫ _s in S ∩ I_M, ⟪D.basis b, TauCeti.Wkp.value 4 (G.u_gal (φ m) 0 j)⟫_ℝ) +
            (∫ s in S ∩ I_M,
              ⟪D.basis b, ∫ r in (0 : ℝ)..s, G.ut_gal (φ m) r j⟫_ℝ) := fun m ↦ by
          have hi0 : IntegrableOn
              (fun _s ↦ ⟪D.basis b, TauCeti.Wkp.value 4 (G.u_gal (φ m) 0 j)⟫_ℝ)
              (S ∩ I_M) := integrableOn_const hvol_ne_top
          have hi1 : IntegrableOn
              (fun s ↦ ⟪D.basis b, ∫ r in (0 : ℝ)..s, G.ut_gal (φ m) r j⟫_ℝ)
              (S ∩ I_M) := by
            have hc : Continuous (fun s ↦ ∫ r in (0 : ℝ)..s, G.ut_gal (φ m) r j) :=
              intervalIntegral.continuous_primitive
                (fun a b ↦ ((continuous_apply j).comp (G.ut_cont (φ m))).intervalIntegrable a b)
                0
            exact ((innerSL ℝ (D.basis b)).continuous.comp hc).continuousOn.integrableOn_Icc
              |>.mono_set (hS_sub.trans Ioo_subset_Icc_self)
          rw [← integral_add hi0 hi1]
          refine setIntegral_congr_ae hS_meas (Eventually.of_forall fun s hs ↦ ?_)
          have hs_mem := hS_sub hs
          rw [G.bochner_ftc (φ m) j hs_mem.1.le, inner_add_right]
        have h_sum_eq :
            (∫ s in S ∩ I_M, ⟪D.basis b, TauCeti.Wkp.value 4 (u s j)⟫_ℝ) =
            (∫ _s in S ∩ I_M, ⟪D.basis b, TauCeti.Wkp.value 2 (u₀ j)⟫_ℝ) +
            (∫ s in S ∩ I_M, ⟪D.basis b, ∫ r in (0 : ℝ)..s, u_t r j⟫_ℝ) :=
          tendsto_nhds_unique h_lhs_tend
            ((h_rhs0_tend.add h_rhs1_tend).congr fun m ↦ (h_seq_eq m).symm)
        have hint_c : IntegrableOn (fun _s : ℝ ↦ ⟪D.basis b, TauCeti.Wkp.value 2 (u₀ j)⟫_ℝ)
            (S ∩ I_M) := integrableOn_const hvol_ne_top
        have hint_p : IntegrableOn (fun s ↦ ⟪D.basis b, ∫ r in (0 : ℝ)..s, u_t r j⟫_ℝ)
            (S ∩ I_M) :=
          ((innerSL ℝ (D.basis b)).integrable_comp
            ((hprim_cont.integrableOn_Icc).mono_set Ioo_subset_Icc_self)).mono_measure
            (Measure.restrict_mono hS_sub le_rfl)
        rw [integral_add hint_c hint_p, h_sum_eq, sub_self]
    filter_upwards [ae_all_iff.mpr hb_ae] with s hs
    exact hilbertBasis_ext_elem D.basis fun b ↦ by rw [hs b, inner_zero_right]
  filter_upwards [hdiff_ae] with s hs
  exact sub_eq_zero.mp hs

private lemma pde_ae_of_weak_limit {n : ℕ} {hn : 2 ≤ n} {hn7 : n ≤ 7} {l₀ l₁ : Fin n → ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n)))}
    {hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty}
    (D : PDE.DirichletEigenbasis hn Ω hΩ hΩ_ne)
    {u₀ : Fin n → TauCeti.Wkp volume Ω 2 2}
    (G : GalerkinApproxSequence hn hn7 l₀ l₁ D u₀)
    {φ : ℕ → ℕ} (hφ_mono : StrictMono φ)
    {u : ℝ → Fin n → TauCeti.Wkp volume Ω 2 4}
    {u_t : ℝ → Fin n → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    (hu_mem_loc : ∀ M : ℕ, ∀ j, MemLp (fun s ↦ u s j) 2 (volume.restrict (Ioo 0 ((M : ℝ) + 1))))
    (hut_mem_loc : ∀ M : ℕ, ∀ j, MemLp (fun s ↦ u_t s j) 2 (volume.restrict (Ioo 0 ((M : ℝ) + 1))))
    (hu_wk_M : ∀ (M : ℕ) j (ψ : ℝ → StrongDual ℝ (TauCeti.Wkp volume Ω 2 4)),
      MemLp ψ (ENNReal.ofReal 2) (volume.restrict (Ioo 0 ((M : ℝ) + 1))) →
      Tendsto (fun m ↦ ∫ s in Ioo 0 ((M : ℝ) + 1), ψ s (G.u_gal (φ m) s j)) atTop
        (𝓝 (∫ s in Ioo 0 ((M : ℝ) + 1), ψ s (u s j))))
    (hut_wk_M : ∀ (M : ℕ) j (ψ : ℝ → StrongDual ℝ
        (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))),
      MemLp ψ (ENNReal.ofReal 2) (volume.restrict (Ioo 0 ((M : ℝ) + 1))) →
      Tendsto (fun m ↦ ∫ s in Ioo 0 ((M : ℝ) + 1), ψ s (G.ut_gal (φ m) s j)) atTop
        (𝓝 (∫ s in Ioo 0 ((M : ℝ) + 1), ψ s (u_t s j))))
    (hu_str_M : ∀ (M : ℕ) j, Tendsto (fun m ↦ eLpNorm
        (fun s ↦ TauCeti.Wkp.value 4 (G.u_gal (φ m) s j) - TauCeti.Wkp.value 4 (u s j)) 2
        (volume.restrict (Ioo 0 ((M : ℝ) + 1)))) atTop (𝓝 0))
    (hu_gal_mem : ∀ N (M : ℕ) j, MemLp (fun s ↦ G.u_gal N s j) 2
      (volume.restrict (Ioo 0 ((M : ℝ) + 1))))
    (hut_gal_mem : ∀ N (M : ℕ) j, MemLp (fun s ↦ G.ut_gal N s j) 2
      (volume.restrict (Ioo 0 ((M : ℝ) + 1)))) :
    ∀ j : Fin n, ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
      u_t t j +
        TauCeti.Wkp.weakLaplacianL (PDE.weakLaplacianWkpL 2 (u t j)) +
        TauCeti.Wkp.value 2 (PDE.weakLaplacianWkpL 2 (u t j)) +
        ksNonlinearityLp hn hn7 hΩ (u t) j = 0 := by
  let W4 : Type := TauCeti.Wkp volume Ω 2 4
  let H : Type := ↥(Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
  let B_op : W4 →L[ℝ] H := TauCeti.Wkp.weakLaplacianL.comp (PDE.weakLaplacianWkpL 2)
  let L_op : W4 →L[ℝ] H := (TauCeti.Wkp.valueL 2).comp (PDE.weakLaplacianWkpL 2)
  intro j
  refine ae_Ioi_of_forall_Ioo (fun t ↦ u_t t j +
    TauCeti.Wkp.weakLaplacianL (PDE.weakLaplacianWkpL 2 (u t j)) +
    TauCeti.Wkp.value 2 (PDE.weakLaplacianWkpL 2 (u t j)) +
    ksNonlinearityLp hn hn7 hΩ (u t) j = 0) fun M ↦ ?_
  let T_M : ℝ := (M : ℝ) + 1
  let I_M : Set ℝ := Ioo 0 T_M
  let μ_M : Measure ℝ := volume.restrict I_M
  have _ : IsFiniteMeasure μ_M := isFiniteMeasure_Ioo_horizon T_M
  have hT_pos : 0 < T_M := by positivity
  have hB_int : Integrable (fun s ↦ B_op (u s j)) μ_M :=
    (B_op.comp_memLp' (hu_mem_loc M j)).integrable one_le_two
  have hL_int : Integrable (fun s ↦ L_op (u s j)) μ_M :=
    (L_op.comp_memLp' (hu_mem_loc M j)).integrable one_le_two
  have hut_int_M : Integrable (fun s ↦ u_t s j) μ_M :=
    (hut_mem_loc M j).integrable one_le_two
  have hks_sm : AEStronglyMeasurable (fun s ↦ ksNonlinearityLp hn hn7 hΩ (u s) j) μ_M := by
    let g_loc : Fin n → ℝ → W4 :=
      fun i s ↦ (hu_mem_loc M i).aestronglyMeasurable.mk (fun t ↦ u t i) s
    have hg_sm : StronglyMeasurable (fun s i ↦ g_loc i s) := by
      let _ : MeasurableSpace W4 := borel W4
      have _ : BorelSpace W4 := ⟨rfl⟩
      have _ : SeparableSpace W4 := TauCeti.Wkp.separableSpace ENNReal.ofNat_ne_top 4
      have _ : SecondCountableTopology W4 :=
        UniformSpace.secondCountable_of_separable W4
      have hm_pi : Measurable (fun s i ↦ g_loc i s) :=
        measurable_pi_iff.mpr fun i ↦
          (hu_mem_loc M i).aestronglyMeasurable.stronglyMeasurable_mk.measurable
      exact hm_pi.stronglyMeasurable
    have hu_ae : (fun s ↦ u s) =ᵐ[μ_M] (fun s i ↦ g_loc i s) := by
      have hcoord : ∀ i : Fin n, (fun s ↦ u s i) =ᵐ[μ_M] fun s ↦ g_loc i s :=
        fun i ↦ (hu_mem_loc M i).aestronglyMeasurable.ae_eq_mk
      filter_upwards [ae_all_iff.mpr hcoord] with s hs
      exact funext hs
    have hks_g : AEStronglyMeasurable
        (fun s ↦ ksNonlinearityLp hn hn7 hΩ (fun i ↦ g_loc i s) j) μ_M :=
      (continuous_ksNonlinearityLp hn hn7 hΩ j).comp_stronglyMeasurable
        hg_sm |>.aestronglyMeasurable
    exact hks_g.congr (hu_ae.symm.mono fun s hs ↦
      congrArg (fun v ↦ ksNonlinearityLp hn hn7 hΩ v j) hs)
  have hks_mem : MemLp (fun s ↦ ksNonlinearityLp hn hn7 hΩ (u s) j) 1 μ_M := by
    obtain ⟨T₀, _, _, hT₀⟩ := PDE.exists_zeroAtInfty_sup_bound_wkp hn hΩ (m := 4) (by omega)
    have h_term_int : ∀ i : Fin n,
        Integrable (fun s ↦ ‖T₀ (u s i)‖ * ‖TauCeti.W1p.gradient
          (TauCeti.Wkp.firstOrder 3 (u s i))‖) μ_M := fun i ↦ by
      have hm1 : MemLp (fun s ↦ T₀ (u s i)) 2 μ_M := T₀.comp_memLp' (hu_mem_loc M i)
      let G_op : W4 →L[ℝ] Lp (EuclideanSpace ℝ (Fin n)) 2
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
        (TauCeti.W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).comp
          (TauCeti.Wkp.firstOrderL 3)
      have hm2' : MemLp (fun s ↦ G_op (u s i)) 2 μ_M := G_op.comp_memLp' (hu_mem_loc M i)
      have hm2 : MemLp (fun s ↦ TauCeti.W1p.gradient
          (TauCeti.Wkp.firstOrder 3 (u s i))) 2 μ_M :=
        hm2'.ae_eq (Eventually.of_forall fun s ↦ by
          dsimp only [G_op, ContinuousLinearMap.comp_apply]
          rw [TauCeti.Wkp.firstOrderL_apply, TauCeti.W1p.gradientL_apply])
      exact ((hm1.norm).integrable_mul (hm2.norm)).congr (Eventually.of_forall fun _ ↦ rfl)
    have hks_norm_le : ∀ s : ℝ, ‖ksNonlinearityLp hn hn7 hΩ (u s) j‖ ≤
        ∑ i : Fin n, ‖T₀ (u s i)‖ *
          ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 3 (u s i))‖ := fun s ↦ by
      let μΩ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))
      let term_fn : Fin n → EuclideanSpace ℝ (Fin n) → ℝ := fun i x ↦
        T₀ (u s i) x * TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 3 (u s i)) x j
      have hT_bdd : ∀ (i : Fin n) (x : EuclideanSpace ℝ (Fin n)),
          |T₀ (u s i) x| ≤ ‖T₀ (u s i)‖ := fun i x ↦
        (Real.norm_eq_abs _).symm.trans_le
          (((T₀ (u s i)).toBCF.norm_coe_le_norm x).trans_eq
            ZeroAtInftyContinuousMap.norm_toBCF_eq_norm)
      have hterm_mem : ∀ i : Fin n, MemLp (term_fn i) 2 μΩ := fun i ↦ by
        obtain ⟨hmem, _⟩ := memLp_two_mul_of_bdd (F := fun x ↦ T₀ (u s i) x)
          (T₀ (u s i)).continuous (norm_nonneg _)
          (hT_bdd i) (weakPartialL Ω j (TauCeti.Wkp.firstOrder 3 (u s i)))
        refine hmem.ae_eq ?_
        filter_upwards [weakPartialL_apply_ae j (TauCeti.Wkp.firstOrder 3 (u s i))] with x hx
        simp [term_fn, hx]
      let term_lp : Fin n → Lp ℝ 2 μΩ := fun i ↦ (hterm_mem i).toLp (term_fn i)
      have hks_eq_sum : ksNonlinearityLp hn hn7 hΩ (u s) j = ∑ i : Fin n, term_lp i := by
        refine Lp.ext ?_
        have hall : ∀ᵐ x ∂μΩ, ∀ i : Fin n, term_lp i x = term_fn i x := by
          rw [ae_all_iff]
          exact fun i ↦ (hterm_mem i).coeFn_toLp
        have hall_T₀ : ∀ᵐ x ∂μΩ, ∀ i : Fin n,
            TauCeti.Wkp.value 4 (u s i) x = T₀ (u s i) x :=
          ae_all_iff.mpr fun i ↦ (hT₀ (u s i)).1
        filter_upwards [ksNonlinearityLp_apply_ae hn hn7 hΩ (u s) j,
          Lp.coeFn_fun_finsetSum Finset.univ term_lp, hall, hall_T₀] with
            x hx_ks hx_sum hx_all hx_T₀
        rw [hx_ks, hx_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [hx_T₀ i]; exact (hx_all i).symm
      rw [hks_eq_sum]
      refine (norm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      obtain ⟨hmem_p, hnorm_p⟩ := memLp_two_mul_of_bdd (F := fun x ↦ T₀ (u s i) x)
        (T₀ (u s i)).continuous (norm_nonneg _) (hT_bdd i)
        (weakPartialL Ω j (TauCeti.Wkp.firstOrder 3 (u s i)))
      have hlp_eq : term_lp i = hmem_p.toLp
          (fun x ↦ T₀ (u s i) x * weakPartialL Ω j (TauCeti.Wkp.firstOrder 3 (u s i)) x) := by
        refine Lp.ext ?_
        filter_upwards [(hterm_mem i).coeFn_toLp, hmem_p.coeFn_toLp,
          weakPartialL_apply_ae j (TauCeti.Wkp.firstOrder 3 (u s i))] with x h1 h2 h3
        rw [h1, h2]
        dsimp only [term_fn]
        exact congrArg (T₀ (u s i) x * ·) h3.symm
      rw [hlp_eq]
      exact hnorm_p.trans (mul_le_mul_of_nonneg_left (norm_weakPartialL_le j _) (norm_nonneg _))
    have hsum_int : Integrable (fun s : ℝ ↦ ∑ i : Fin n,
        ‖T₀ (u s i)‖ * ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 3 (u s i))‖) μ_M :=
      (Finset.univ.sum_induction
        (f := fun i s ↦ ‖T₀ (u s i)‖ * ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 3 (u s i))‖)
        (p := fun g : ℝ → ℝ ↦ Integrable g μ_M)
        (fun f g hf hg ↦ hf.add hg) (integrable_zero ℝ ℝ μ_M) fun i _ ↦ h_term_int i).congr
        (Eventually.of_forall fun s ↦ Finset.sum_apply s Finset.univ _)
    exact memLp_one_iff_integrable.mpr
      (hsum_int.mono' hks_sm (Eventually.of_forall hks_norm_le))
  have hks_int : Integrable (fun s ↦ ksNonlinearityLp hn hn7 hΩ (u s) j) μ_M :=
    memLp_one_iff_integrable.mp hks_mem
  have hres_int : Integrable
      (fun s ↦ u_t s j + B_op (u s j) + L_op (u s j) + ksNonlinearityLp hn hn7 hΩ (u s) j)
      μ_M :=
    ((hut_int_M.add hB_int).add hL_int).add hks_int
  have hval_gal_mem : ∀ N i,
      MemLp (fun s ↦ TauCeti.Wkp.value 4 (G.u_gal N s i)) 2 μ_M := fun N i ↦
    ((TauCeti.Wkp.valueL 4).comp_memLp' (hu_gal_mem N M i)).ae_eq
      (Eventually.of_forall fun s ↦ TauCeti.Wkp.valueL_apply 4 _)
  have hval_u_mem : ∀ i, MemLp (fun s ↦ TauCeti.Wkp.value 4 (u s i)) 2 μ_M := fun i ↦
    ((TauCeti.Wkp.valueL 4).comp_memLp' (hu_mem_loc M i)).ae_eq
      (Eventually.of_forall fun s ↦ TauCeti.Wkp.valueL_apply 4 _)
  have hC_gal_bd : ∀ (N : ℕ) (i : Fin n),
      eLpNorm (fun s ↦ TauCeti.Wkp.value 4 (G.u_gal N s i)) 2 μ_M ≤
        ENNReal.ofReal G.M_h4 := fun N i ↦ by
    have h_val_le : ∀ s, ‖TauCeti.Wkp.value 4 (G.u_gal N s i)‖ ≤ ‖G.u_gal N s i‖ := fun s ↦
      TauCeti.Wkp.norm_value_le 4 (G.u_gal N s i)
    have hval_cont : Continuous (fun s ↦ TauCeti.Wkp.value 4 (G.u_gal N s i)) :=
      ((TauCeti.Wkp.valueL 4).continuous.comp ((continuous_apply i).comp (G.u_cont N))).congr
        fun s ↦ TauCeti.Wkp.valueL_apply 4 _
    have h_int_le : ∫ s in (0 : ℝ)..T_M, ‖TauCeti.Wkp.value 4 (G.u_gal N s i)‖ ^ 2 ≤
        G.M_h4 ^ 2 := by
      refine (intervalIntegral.integral_mono_on hT_pos.le
        ((hval_cont.norm.pow 2).intervalIntegrable 0 T_M)
        ((((continuous_apply i).comp (G.u_cont N)).norm.pow 2).intervalIntegrable 0 T_M)
        fun s _ ↦ pow_le_pow_left₀ (norm_nonneg _) (h_val_le s) 2).trans
        (G.integral_norm_h4_sq_le N hT_pos.le i)
    have he := eLpNorm_two_le_of_intervalIntegral_sq_le hT_pos.le G.M_h4_nonneg
      (hval_gal_mem N i) h_int_le
    rwa [ennreal_ofReal_two_eq] at he
  have hb_ae : ∀ b : ℕ, ∀ᵐ s ∂μ_M,
      ⟪D.basis b, u_t s j + B_op (u s j) + L_op (u s j) +
        ksNonlinearityLp hn hn7 hΩ (u s) j⟫_ℝ = 0 := fun b ↦ by
    refine ae_eq_zero_of_forall_setIntegral_eq_of_sigmaFinite (fun S _ _ ↦ ?_)
      fun S hS _ ↦ ?_
    · exact ((innerSL ℝ (D.basis b)).integrable_comp hres_int).integrableOn
    · have hS_sub : S ∩ I_M ⊆ I_M := Set.inter_subset_right
      have hS_meas : MeasurableSet (S ∩ I_M) := hS.inter measurableSet_Ioo
      rw [Measure.restrict_restrict hS]
      have h1 : Tendsto (fun m ↦
          ∫ s in S ∩ I_M, ⟪D.basis b, G.ut_gal (φ m) s j⟫_ℝ) atTop
          (𝓝 (∫ s in S ∩ I_M, ⟪D.basis b, u_t s j⟫_ℝ)) := by
        have hl := setIntegral_linear_map_tendsto hS_sub hS_meas
          (ContinuousLinearMap.id ℝ H) (D.basis b) (hut_wk_M M j)
        have hrhs : ∫ s in S ∩ I_M, ⟪(ContinuousLinearMap.id ℝ H) (u_t s j), D.basis b⟫_ℝ =
            ∫ s in S ∩ I_M, ⟪D.basis b, u_t s j⟫_ℝ :=
          integral_congr_ae (Eventually.of_forall fun s ↦ by
            dsimp only
            rw [ContinuousLinearMap.id_apply, real_inner_comm])
        rw [hrhs] at hl
        exact hl.congr fun m ↦ integral_congr_ae (Eventually.of_forall fun s ↦ by
          dsimp only
          rw [ContinuousLinearMap.id_apply, real_inner_comm])
      have h2 : Tendsto (fun m ↦
          ∫ s in S ∩ I_M, ⟪D.basis b, B_op (G.u_gal (φ m) s j)⟫_ℝ) atTop
          (𝓝 (∫ s in S ∩ I_M, ⟪D.basis b, B_op (u s j)⟫_ℝ)) := by
        have hl := setIntegral_linear_map_tendsto hS_sub hS_meas B_op (D.basis b) (hu_wk_M M j)
        have hrhs : ∫ s in S ∩ I_M, ⟪B_op (u s j), D.basis b⟫_ℝ =
            ∫ s in S ∩ I_M, ⟪D.basis b, B_op (u s j)⟫_ℝ :=
          integral_congr_ae (Eventually.of_forall fun s ↦ real_inner_comm _ _)
        rw [hrhs] at hl
        exact hl.congr fun m ↦ integral_congr_ae
          (Eventually.of_forall fun s ↦ real_inner_comm _ _)
      have h3 : Tendsto (fun m ↦
          ∫ s in S ∩ I_M, ⟪D.basis b, L_op (G.u_gal (φ m) s j)⟫_ℝ) atTop
          (𝓝 (∫ s in S ∩ I_M, ⟪D.basis b, L_op (u s j)⟫_ℝ)) := by
        have hl := setIntegral_linear_map_tendsto hS_sub hS_meas L_op (D.basis b) (hu_wk_M M j)
        have hrhs : ∫ s in S ∩ I_M, ⟪L_op (u s j), D.basis b⟫_ℝ =
            ∫ s in S ∩ I_M, ⟪D.basis b, L_op (u s j)⟫_ℝ :=
          integral_congr_ae (Eventually.of_forall fun s ↦ real_inner_comm _ _)
        rw [hrhs] at hl
        exact hl.congr fun m ↦ integral_congr_ae
          (Eventually.of_forall fun s ↦ real_inner_comm _ _)
      have h4 := tendsto_integral_inner_ksNonlinearityLp_basis hn7 D hS_sub
        (u_seq := fun m ↦ G.u_gal (φ m)) (u_lim := u) G.M_h4_nonneg
        (fun m i ↦ (hu_gal_mem (φ m) M i).aestronglyMeasurable)
        (fun i ↦ (hu_mem_loc M i).aestronglyMeasurable)
        (fun m i ↦ hval_gal_mem (φ m) i)
        (fun m i ↦ hC_gal_bd (φ m) i)
        (fun i ↦ hval_u_mem i)
        (fun i ↦ hu_str_M M i) j b
      have h4' : Tendsto (fun m ↦
          ∫ s in S ∩ I_M, ⟪D.basis b, ksNonlinearityLp hn hn7 hΩ (G.u_gal (φ m) s) j⟫_ℝ) atTop
          (𝓝 (∫ s in S ∩ I_M, ⟪D.basis b, ksNonlinearityLp hn hn7 hΩ (u s) j⟫_ℝ)) := by
        have hrhs : ∫ s in S ∩ I_M, ⟪ksNonlinearityLp hn hn7 hΩ (u s) j, D.basis b⟫_ℝ =
            ∫ s in S ∩ I_M, ⟪D.basis b, ksNonlinearityLp hn hn7 hΩ (u s) j⟫_ℝ :=
          integral_congr_ae (Eventually.of_forall fun s ↦ real_inner_comm _ _)
        rw [hrhs] at h4
        exact h4.congr fun m ↦ integral_congr_ae
          (Eventually.of_forall fun s ↦ real_inner_comm _ _)
      have hsum_tend := ((h1.add h2).add h3).add h4'
      have hgal_zero : ∀ᶠ m in atTop,
          (∫ s in S ∩ I_M, ⟪D.basis b, G.ut_gal (φ m) s j⟫_ℝ) +
          (∫ s in S ∩ I_M, ⟪D.basis b, B_op (G.u_gal (φ m) s j)⟫_ℝ) +
          (∫ s in S ∩ I_M, ⟪D.basis b, L_op (G.u_gal (φ m) s j)⟫_ℝ) +
          (∫ s in S ∩ I_M,
            ⟪D.basis b, ksNonlinearityLp hn hn7 hΩ (G.u_gal (φ m) s) j⟫_ℝ) = 0 := by
        filter_upwards [Filter.eventually_gt_atTop b] with m hm_gt
        have hm_lt : b < φ m := lt_of_lt_of_le hm_gt (hφ_mono.id_le m)
        have hi1 : IntegrableOn (fun s ↦ ⟪D.basis b, G.ut_gal (φ m) s j⟫_ℝ) (S ∩ I_M) :=
          ((innerSL ℝ (D.basis b)).integrable_comp ((hut_gal_mem (φ m) M j).integrable
            one_le_two)).mono_measure (Measure.restrict_mono hS_sub le_rfl)
        have hi2 : IntegrableOn (fun s ↦ ⟪D.basis b, B_op (G.u_gal (φ m) s j)⟫_ℝ)
            (S ∩ I_M) :=
          (((innerSL ℝ (D.basis b)).comp B_op).integrable_comp
            ((hu_gal_mem (φ m) M j).integrable one_le_two)).mono_measure
            (Measure.restrict_mono hS_sub le_rfl)
        have hi3 : IntegrableOn (fun s ↦ ⟪D.basis b, L_op (G.u_gal (φ m) s j)⟫_ℝ)
            (S ∩ I_M) :=
          (((innerSL ℝ (D.basis b)).comp L_op).integrable_comp
            ((hu_gal_mem (φ m) M j).integrable one_le_two)).mono_measure
            (Measure.restrict_mono hS_sub le_rfl)
        have hi4 : IntegrableOn
            (fun s ↦ ⟪D.basis b, ksNonlinearityLp hn hn7 hΩ (G.u_gal (φ m) s) j⟫_ℝ)
            (S ∩ I_M) := by
          have hcont : Continuous
              (fun s ↦ ⟪D.basis b, ksNonlinearityLp hn hn7 hΩ (G.u_gal (φ m) s) j⟫_ℝ) :=
            (innerSL ℝ (D.basis b)).continuous.comp
              ((continuous_ksNonlinearityLp hn hn7 hΩ j).comp (G.u_cont (φ m)))
          exact (hcont.continuousOn.integrableOn_Icc).mono_set
            (hS_sub.trans Ioo_subset_Icc_self)
        have hi12 : IntegrableOn (fun s ↦
            ⟪D.basis b, G.ut_gal (φ m) s j⟫_ℝ + ⟪D.basis b, B_op (G.u_gal (φ m) s j)⟫_ℝ)
            (S ∩ I_M) := hi1.add hi2
        have hi123 : IntegrableOn (fun s ↦
            ⟪D.basis b, G.ut_gal (φ m) s j⟫_ℝ + ⟪D.basis b, B_op (G.u_gal (φ m) s j)⟫_ℝ +
              ⟪D.basis b, L_op (G.u_gal (φ m) s j)⟫_ℝ) (S ∩ I_M) := hi12.add hi3
        rw [← integral_add hi1 hi2, ← integral_add hi12 hi3, ← integral_add hi123 hi4]
        refine setIntegral_eq_zero_of_forall_eq_zero fun s _ ↦ ?_
        have hode := G.galerkin_ode (φ m) s j b hm_lt
        rw [real_inner_comm] at hode
        simp only [inner_add_right] at hode
        dsimp only [B_op, L_op, ContinuousLinearMap.comp_apply]
        rw [TauCeti.Wkp.valueL_apply]
        exact hode
      have hsum_zero := tendsto_nhds_unique hsum_tend
        (tendsto_const_nhds.congr' (hgal_zero.mono fun m hm ↦ hm.symm))
      have hi_ut : IntegrableOn (fun s ↦ ⟪D.basis b, u_t s j⟫_ℝ) (S ∩ I_M) :=
        ((innerSL ℝ (D.basis b)).integrable_comp hut_int_M).mono_measure
          (Measure.restrict_mono hS_sub le_rfl)
      have hi_B : IntegrableOn (fun s ↦ ⟪D.basis b, B_op (u s j)⟫_ℝ) (S ∩ I_M) :=
        ((innerSL ℝ (D.basis b)).integrable_comp hB_int).mono_measure
          (Measure.restrict_mono hS_sub le_rfl)
      have hi_L : IntegrableOn (fun s ↦ ⟪D.basis b, L_op (u s j)⟫_ℝ) (S ∩ I_M) :=
        ((innerSL ℝ (D.basis b)).integrable_comp hL_int).mono_measure
          (Measure.restrict_mono hS_sub le_rfl)
      have hi_ks : IntegrableOn (fun s ↦ ⟪D.basis b, ksNonlinearityLp hn hn7 hΩ (u s) j⟫_ℝ)
          (S ∩ I_M) :=
        ((innerSL ℝ (D.basis b)).integrable_comp hks_int).mono_measure
          (Measure.restrict_mono hS_sub le_rfl)
      have hi_utB : IntegrableOn (fun s ↦ ⟪D.basis b, u_t s j⟫_ℝ +
          ⟪D.basis b, B_op (u s j)⟫_ℝ) (S ∩ I_M) := hi_ut.add hi_B
      have hi_utBL : IntegrableOn (fun s ↦ ⟪D.basis b, u_t s j⟫_ℝ +
          ⟪D.basis b, B_op (u s j)⟫_ℝ + ⟪D.basis b, L_op (u s j)⟫_ℝ) (S ∩ I_M) :=
        hi_utB.add hi_L
      have hrw : ∫ s in S ∩ I_M, ⟪D.basis b, u_t s j + B_op (u s j) + L_op (u s j) +
            ksNonlinearityLp hn hn7 hΩ (u s) j⟫_ℝ =
          (∫ s in S ∩ I_M, ⟪D.basis b, u_t s j⟫_ℝ) +
          (∫ s in S ∩ I_M, ⟪D.basis b, B_op (u s j)⟫_ℝ) +
          (∫ s in S ∩ I_M, ⟪D.basis b, L_op (u s j)⟫_ℝ) +
          (∫ s in S ∩ I_M, ⟪D.basis b, ksNonlinearityLp hn hn7 hΩ (u s) j⟫_ℝ) := by
        simp_rw [inner_add_right]
        rw [integral_add hi_utBL hi_ks, integral_add hi_utB hi_L, integral_add hi_ut hi_B]
      exact hrw.trans hsum_zero
  filter_upwards [ae_all_iff.mpr hb_ae] with s hs
  have hz : u_t s j + B_op (u s j) + L_op (u s j) + ksNonlinearityLp hn hn7 hΩ (u s) j = 0 :=
    hilbertBasis_ext_elem D.basis fun b ↦ by rw [hs b, inner_zero_right]
  dsimp only [B_op, L_op, ContinuousLinearMap.comp_apply] at hz
  rwa [TauCeti.Wkp.valueL_apply] at hz

private lemma dirichlet_u_ae_of_weak_limit {n : ℕ} {hn : 2 ≤ n} {hn7 : n ≤ 7}
    {l₀ l₁ : Fin n → ℝ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n)))}
    {hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty}
    {D : PDE.DirichletEigenbasis hn Ω hΩ hΩ_ne}
    {u₀ : Fin n → TauCeti.Wkp volume Ω 2 2}
    (G : GalerkinApproxSequence hn hn7 l₀ l₁ D u₀)
    {φ : ℕ → ℕ} {u : ℝ → Fin n → TauCeti.Wkp volume Ω 2 4}
    (hu_mem_loc : ∀ M : ℕ, ∀ j, MemLp (fun s ↦ u s j) 2 (volume.restrict (Ioo 0 ((M : ℝ) + 1))))
    (hu_wk_M : ∀ (M : ℕ) j (ψ : ℝ → StrongDual ℝ (TauCeti.Wkp volume Ω 2 4)),
      MemLp ψ (ENNReal.ofReal 2) (volume.restrict (Ioo 0 ((M : ℝ) + 1))) →
      Tendsto (fun m ↦ ∫ s in Ioo 0 ((M : ℝ) + 1), ψ s (G.u_gal (φ m) s j)) atTop
        (𝓝 (∫ s in Ioo 0 ((M : ℝ) + 1), ψ s (u s j)))) :
    (∀ j : Fin n, ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
      TauCeti.Wkp.firstOrder 3 (u t j) ∈ TauCeti.w1p0Submodule volume Ω 2) ∧
    (∀ j : Fin n, ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
      TauCeti.Wkp.lowerOrder 1 (PDE.weakLaplacianWkpL 2 (u t j)) ∈
        TauCeti.w1p0Submodule volume Ω 2) := by
  let W4 : Type := TauCeti.Wkp volume Ω 2 4
  let W1 : Type := TauCeti.W1p volume Ω 2
  have _ : SeparableSpace W1 := TauCeti.Wkp.separableSpace ENNReal.ofNat_ne_top 1
  refine ⟨fun j ↦ ae_Ioi_of_forall_Ioo (fun t ↦
      TauCeti.Wkp.firstOrder 3 (u t j) ∈ TauCeti.w1p0Submodule volume Ω 2) fun M ↦ ?_,
      fun j ↦ ae_Ioi_of_forall_Ioo (fun t ↦
      TauCeti.Wkp.lowerOrder 1 (PDE.weakLaplacianWkpL 2 (u t j)) ∈
        TauCeti.w1p0Submodule volume Ω 2) fun M ↦ ?_⟩
  · have _ : IsFiniteMeasure (volume.restrict (Ioo 0 ((M : ℝ) + 1))) :=
      isFiniteMeasure_Ioo_horizon ((M : ℝ) + 1)
    have hae := ae_mem_closedSubmodule_of_weak_bochner
      (TauCeti.w1p0Submodule volume Ω 2)
      (TauCeti.Wkp.firstOrderL (mu := volume) (Omega := Ω) (p := 2) 3)
      (hu_mem_loc M j) (fun k s ↦ by
        rw [TauCeti.Wkp.firstOrderL_apply]
        exact G.dirichlet_u (φ k) s j)
      (hu_wk_M M j)
    filter_upwards [hae] with t ht
    rwa [TauCeti.Wkp.firstOrderL_apply] at ht
  · have _ : IsFiniteMeasure (volume.restrict (Ioo 0 ((M : ℝ) + 1))) :=
      isFiniteMeasure_Ioo_horizon ((M : ℝ) + 1)
    let L_Δ : W4 →L[ℝ] W1 :=
      (TauCeti.Wkp.firstOrderL (mu := volume) (Omega := Ω) (p := 2) 1).comp
        (PDE.weakLaplacianWkpL 2)
    have hae := ae_mem_closedSubmodule_of_weak_bochner
      (TauCeti.w1p0Submodule volume Ω 2) L_Δ
      (hu_mem_loc M j) (fun k s ↦ by
        dsimp only [L_Δ, ContinuousLinearMap.comp_apply]
        rw [TauCeti.Wkp.firstOrderL_apply, TauCeti.Wkp.firstOrder_one]
        exact G.dirichlet_laplacian (φ k) s j)
      (hu_wk_M M j)
    filter_upwards [hae] with t ht
    dsimp only [L_Δ, ContinuousLinearMap.comp_apply] at ht
    rwa [TauCeti.Wkp.firstOrderL_apply, TauCeti.Wkp.firstOrder_one] at ht

/-- Cantor diagonal extraction and infinite-horizon gluing of Galerkin approximations `(u_gal,
ut_gal)` into a global trajectory `(u, u_t)` on `(0, ∞)` satisfying the `L²(ℝ⁺; W^{4,2}(Ω))` and
`L²(ℝ⁺; L²(Ω))` bounds, Navier boundary conditions a.e. on `(0, ∞)`, Bochner fundamental theorem of
calculus a.e. on `(0, ∞)`, strong `L²(Ω)` PDE `(3.1)` a.e. on `(0, ∞)`, and weak `L²((0, M + 1))`
and strong `L²((0, M + 1); L²(Ω))` convergence along a subsequence `φ`. -/
theorem exists_subseq_galerkin_weak_limit {n : ℕ} {hn : 2 ≤ n} {hn7 : n ≤ 7} {l₀ l₁ : Fin n → ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n)))}
    {hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty}
    {D : PDE.DirichletEigenbasis hn Ω hΩ hΩ_ne}
    {u₀ : Fin n → TauCeti.Wkp volume Ω 2 2}
    (G : GalerkinApproxSequence hn hn7 l₀ l₁ D u₀) :
    ∃ (φ : ℕ → ℕ)
      (u : ℝ → Fin n → TauCeti.Wkp volume Ω 2 4)
      (u_t : ℝ → Fin n → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))),
      StrictMono φ ∧
      (∀ j : Fin n, MemLp (fun t ↦ u t j) 2 (volume.restrict (Ioi (0 : ℝ)))) ∧
      (∀ j : Fin n, MemLp (fun t ↦ u_t t j) 2 (volume.restrict (Ioi (0 : ℝ)))) ∧
      (∀ j : Fin n, ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
        TauCeti.Wkp.firstOrder 3 (u t j) ∈ TauCeti.w1p0Submodule volume Ω 2) ∧
      (∀ j : Fin n, ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
        TauCeti.Wkp.lowerOrder 1 (PDE.weakLaplacianWkpL 2 (u t j)) ∈
          TauCeti.w1p0Submodule volume Ω 2) ∧
      (∀ j : Fin n, ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
        TauCeti.Wkp.value 4 (u t j) =
          TauCeti.Wkp.value 2 (u₀ j) + ∫ s in (0 : ℝ)..t, u_t s j) ∧
      (∀ j : Fin n, ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
        u_t t j +
          TauCeti.Wkp.weakLaplacianL (PDE.weakLaplacianWkpL 2 (u t j)) +
          TauCeti.Wkp.value 2 (PDE.weakLaplacianWkpL 2 (u t j)) +
          ksNonlinearityLp hn hn7 hΩ (u t) j = 0) ∧
      (∀ (M : ℕ) (j : Fin n) (ψ : ℝ → StrongDual ℝ (TauCeti.Wkp volume Ω 2 4)),
        MemLp ψ (ENNReal.ofReal 2) (volume.restrict (Ioo 0 ((M : ℝ) + 1))) →
        Tendsto (fun m ↦ ∫ s in Ioo 0 ((M : ℝ) + 1), ψ s (G.u_gal (φ m) s j)) atTop
          (𝓝 (∫ s in Ioo 0 ((M : ℝ) + 1), ψ s (u s j)))) ∧
      (∀ (M : ℕ) (j : Fin n) (ψ : ℝ → StrongDual ℝ
          (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))),
        MemLp ψ (ENNReal.ofReal 2) (volume.restrict (Ioo 0 ((M : ℝ) + 1))) →
        Tendsto (fun m ↦ ∫ s in Ioo 0 ((M : ℝ) + 1), ψ s (G.ut_gal (φ m) s j)) atTop
          (𝓝 (∫ s in Ioo 0 ((M : ℝ) + 1), ψ s (u_t s j)))) := by
  let W4 : Type := TauCeti.Wkp volume Ω 2 4
  let H : Type := ↥(Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
  have _ : SeparableSpace W4 := TauCeti.Wkp.separableSpace ENNReal.ofNat_ne_top 4
  have _ : SeparableSpace H := TauCeti.Wkp.separableSpace ENNReal.ofNat_ne_top 0
  obtain ⟨φ, hφ_mono, hφ_lim⟩ := exists_diagonal_subseq
    (P := fun M ψ ↦ LocalGalerkinLimit G M ψ)
    (fun M ψ k h ↦ localGalerkinLimit_shift G M ψ k h)
    (fun M ψ τ hτ h ↦ localGalerkinLimit_comp G M ψ τ hτ h)
    (fun M τ hτ ↦ exists_localGalerkinLimit_step G M τ hτ)
  choose u_loc ut_loc hu_loc_sm hut_loc_sm hu_loc_bd hut_loc_bd hu_loc_wk hut_loc_wk
    hu_loc_str using fun M ↦ (hφ_lim M).exists_limits
  let I_M : ℕ → Set ℝ := fun M ↦ Ioo 0 ((M : ℝ) + 1)
  let μ_M : ℕ → Measure ℝ := fun M ↦ volume.restrict (I_M M)
  have _ : ∀ M, IsFiniteMeasure (μ_M M) := fun M ↦ isFiniteMeasure_Ioo_horizon ((M : ℝ) + 1)
  let u : ℝ → Fin n → W4 := fun t j ↦ if 0 < t then u_loc ⌊t⌋₊ t j else u_loc 0 t j
  let u_t : ℝ → Fin n → H := fun t j ↦ if 0 < t then ut_loc ⌊t⌋₊ t j else ut_loc 0 t j
  have hu_loc_mem : ∀ M j, MemLp (fun s ↦ u_loc M s j) 2 (μ_M M) := fun M j ↦ by
    rw [memLp_iff]
    simpa only [ennreal_ofReal_two_eq] using (hu_loc_bd M j).trans_lt ENNReal.ofReal_lt_top
  have hut_loc_mem : ∀ M j, MemLp (fun s ↦ ut_loc M s j) 2 (μ_M M) := fun M j ↦ by
    rw [memLp_iff]
    simpa only [ennreal_ofReal_two_eq] using (hut_loc_bd M j).trans_lt ENNReal.ofReal_lt_top
  have hcompat : ∀ {M₁ M₂ : ℕ}, M₁ ≤ M₂ → ∀ j : Fin n,
      (fun s ↦ u_loc M₁ s j) =ᵐ[μ_M M₁] (fun s ↦ u_loc M₂ s j) ∧
      (fun s ↦ ut_loc M₁ s j) =ᵐ[μ_M M₁] (fun s ↦ ut_loc M₂ s j) := by
    intro M₁ M₂ hle j
    have hsub : I_M M₁ ⊆ I_M M₂ :=
      Ioo_subset_Ioo_right (by exact_mod_cast Nat.add_le_add_right hle 1)
    have hmem_u2 : MemLp (fun s ↦ u_loc M₂ s j) 2 (μ_M M₁) :=
      (hu_loc_mem M₂ j).mono_measure (Measure.restrict_mono hsub le_rfl)
    have hmem_ut2 : MemLp (fun s ↦ ut_loc M₂ s j) 2 (μ_M M₁) :=
      (hut_loc_mem M₂ j).mono_measure (Measure.restrict_mono hsub le_rfl)
    refine ⟨ae_eq_of_weak_bochner_eq (hu_loc_mem M₁ j) hmem_u2 fun ψ hψ ↦ ?_,
      ae_eq_of_weak_bochner_eq (hut_loc_mem M₁ j) hmem_ut2 fun ψ hψ ↦ ?_⟩
    · have hrew : ∀ w : ℝ → W4,
          ∫ s in I_M M₂, (I_M M₁).indicator ψ s (w s) = ∫ s in I_M M₁, ψ s (w s) := fun w ↦ by
        dsimp only [I_M]
        rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
        refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
        by_cases hs₁ : s ∈ Ioo 0 ((M₁ : ℝ) + 1)
        · have hs₂ : s ∈ Ioo 0 ((M₂ : ℝ) + 1) := hsub hs₁
          rw [indicator_of_mem hs₂, indicator_of_mem hs₁, indicator_of_mem hs₁]
        · rw [indicator_of_notMem hs₁]
          by_cases hs₂ : s ∈ Ioo 0 ((M₂ : ℝ) + 1)
          · rw [indicator_of_mem hs₂, indicator_of_notMem hs₁, zero_apply]
          · rw [indicator_of_notMem hs₂]
      have hlim := hu_loc_wk M₂ j _ (memLp_indicator_strongDual hψ)
      change Tendsto (fun m ↦ ∫ s in I_M M₂, (I_M M₁).indicator ψ s (G.u_gal (φ m) s j))
        atTop (𝓝 (∫ s in I_M M₂, (I_M M₁).indicator ψ s (u_loc M₂ s j))) at hlim
      simp_rw [hrew] at hlim
      exact tendsto_nhds_unique (hu_loc_wk M₁ j ψ hψ) hlim
    · have hrew : ∀ w : ℝ → H,
          ∫ s in I_M M₂, (I_M M₁).indicator ψ s (w s) = ∫ s in I_M M₁, ψ s (w s) := fun w ↦ by
        dsimp only [I_M]
        rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
        refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
        by_cases hs₁ : s ∈ Ioo 0 ((M₁ : ℝ) + 1)
        · have hs₂ : s ∈ Ioo 0 ((M₂ : ℝ) + 1) := hsub hs₁
          rw [indicator_of_mem hs₂, indicator_of_mem hs₁, indicator_of_mem hs₁]
        · rw [indicator_of_notMem hs₁]
          by_cases hs₂ : s ∈ Ioo 0 ((M₂ : ℝ) + 1)
          · rw [indicator_of_mem hs₂, indicator_of_notMem hs₁, zero_apply]
          · rw [indicator_of_notMem hs₂]
      have hlim := hut_loc_wk M₂ j _ (memLp_indicator_strongDual hψ)
      change Tendsto (fun m ↦ ∫ s in I_M M₂, (I_M M₁).indicator ψ s (G.ut_gal (φ m) s j))
        atTop (𝓝 (∫ s in I_M M₂, (I_M M₁).indicator ψ s (ut_loc M₂ s j))) at hlim
      simp_rw [hrew] at hlim
      exact tendsto_nhds_unique (hut_loc_wk M₁ j ψ hψ) hlim
  have hu_glued_eq : ∀ M j, (fun s ↦ u s j) =ᵐ[μ_M M] (fun s ↦ u_loc M s j) := fun M j ↦
    glued_ae_eq_loc (f_loc := fun k s ↦ u_loc k s j) (fun {_ _} hk ↦ (hcompat hk j).1) M
  have hut_glued_eq : ∀ M j, (fun s ↦ u_t s j) =ᵐ[μ_M M] (fun s ↦ ut_loc M s j) := fun M j ↦
    glued_ae_eq_loc (f_loc := fun k s ↦ ut_loc k s j) (fun {_ _} hk ↦ (hcompat hk j).2) M
  have hu_mem_loc : ∀ M j, MemLp (fun s ↦ u s j) 2 (μ_M M) := fun M j ↦
    (hu_loc_mem M j).ae_eq (hu_glued_eq M j).symm
  have hut_mem_loc : ∀ M j, MemLp (fun s ↦ u_t s j) 2 (μ_M M) := fun M j ↦
    (hut_loc_mem M j).ae_eq (hut_glued_eq M j).symm
  have hu_mem_Ioi : ∀ j, MemLp (fun t ↦ u t j) 2 (volume.restrict (Ioi (0 : ℝ))) := fun j ↦
    memLp_two_Ioi_of_iUnion_Ioo (fun M ↦ hu_mem_loc M j) fun M ↦ by
      rw [eLpNorm_congr_ae (hu_glued_eq M j)]
      exact hu_loc_bd M j
  have hut_mem_Ioi : ∀ j, MemLp (fun t ↦ u_t t j) 2 (volume.restrict (Ioi (0 : ℝ))) := fun j ↦
    memLp_two_Ioi_of_iUnion_Ioo (fun M ↦ hut_mem_loc M j) fun M ↦ by
      rw [eLpNorm_congr_ae (hut_glued_eq M j)]
      exact hut_loc_bd M j
  have hu_wk_M : ∀ M j (ψ : ℝ → StrongDual ℝ W4),
      MemLp ψ (ENNReal.ofReal 2) (μ_M M) →
      Tendsto (fun m ↦ ∫ s in I_M M, ψ s (G.u_gal (φ m) s j)) atTop
        (𝓝 (∫ s in I_M M, ψ s (u s j))) := by
    intro M j ψ hψ
    have hcongr : ∫ s in I_M M, ψ s (u_loc M s j) = ∫ s in I_M M, ψ s (u s j) := by
      refine integral_congr_ae ?_
      filter_upwards [hu_glued_eq M j] with s hs
      rw [hs]
    simpa only [I_M, hcongr] using hu_loc_wk M j ψ hψ
  have hut_wk_M : ∀ M j (ψ : ℝ → StrongDual ℝ H),
      MemLp ψ (ENNReal.ofReal 2) (μ_M M) →
      Tendsto (fun m ↦ ∫ s in I_M M, ψ s (G.ut_gal (φ m) s j)) atTop
        (𝓝 (∫ s in I_M M, ψ s (u_t s j))) := by
    intro M j ψ hψ
    have hcongr : ∫ s in I_M M, ψ s (ut_loc M s j) = ∫ s in I_M M, ψ s (u_t s j) := by
      refine integral_congr_ae ?_
      filter_upwards [hut_glued_eq M j] with s hs
      rw [hs]
    simpa only [I_M, hcongr] using hut_loc_wk M j ψ hψ
  obtain ⟨hdir_u, hdir_lap⟩ := dirichlet_u_ae_of_weak_limit G hu_mem_loc hu_wk_M
  have hut_gal_mem : ∀ N M j, MemLp (fun s ↦ G.ut_gal N s j) 2 (μ_M M) := fun N M j ↦
    ((Continuous.comp (continuous_apply j)
      (G.ut_cont N)).continuousOn).memLp_restrict_of_subset_isCompact
      (isCompact_Icc (a := 0) (b := (M : ℝ) + 1)) measurableSet_Ioo Ioo_subset_Icc_self 2
  have hu_gal_mem : ∀ N M j, MemLp (fun s ↦ G.u_gal N s j) 2 (μ_M M) := fun N M j ↦
    ((Continuous.comp (continuous_apply j)
      (G.u_cont N)).continuousOn).memLp_restrict_of_subset_isCompact
      (isCompact_Icc (a := 0) (b := (M : ℝ) + 1)) measurableSet_Ioo Ioo_subset_Icc_self 2
  have hu_str_M : ∀ M j, Tendsto (fun m ↦ eLpNorm
      (fun s ↦ TauCeti.Wkp.value 4 (G.u_gal (φ m) s j) - TauCeti.Wkp.value 4 (u s j)) 2
      (μ_M M)) atTop (𝓝 0) := fun M j ↦ by
    refine (hu_loc_str M j).congr fun m ↦ eLpNorm_congr_ae ?_
    filter_upwards [hu_glued_eq M j] with s hs
    rw [hs]
  have hftc_ae := bochner_ftc_of_weak_limit D G hφ_mono hu_mem_loc hut_mem_loc hu_wk_M hut_wk_M
    hut_gal_mem
  have hpde_ae := pde_ae_of_weak_limit D G hφ_mono hu_mem_loc hut_mem_loc hu_wk_M hut_wk_M
    hu_str_M hu_gal_mem hut_gal_mem
  refine ⟨φ, u, u_t, hφ_mono, hu_mem_Ioi, hut_mem_Ioi, hdir_u, hdir_lap, hftc_ae, hpde_ae,
    hu_wk_M, hut_wk_M⟩

end GlobalLimitPassage

end Papers.arxiv_2203_14739

end
end
