module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enrico Casadio Tarabusi, Massimo A.
   Picardello, "Spherical functions and spectrum of the Laplacian on semi-homogeneous trees",
   arXiv:2208.00910, https://arxiv.org/abs/2208.00910, DOI:
   https://doi.org/10.1007/s11118-025-10244-x. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_00910.BandSpectrum
public import Papers.arxiv_2208_00910.GeneralizedHitting
public import Papers.arxiv_2208_00910.GeneralizedHittingAsymptotics
public import Papers.arxiv_2208_00910.GeneralizedPoissonKernel
public import Papers.arxiv_2208_00910.PoissonKernel
public import Papers.arxiv_2208_00910.RadialWalk
public import Papers.arxiv_2208_00910.Spectra
public import Papers.arxiv_2208_00910.SpectralGeometry
public import Papers.arxiv_2208_00910.SphericalLpBehavior
public import PaperLib.Combinatorics.SimpleGraph.SemiHomogeneousTree
public import PaperLib.Probability.TreeHeatKernel.SemiHomogeneousBoundary

import Mathlib.Analysis.Normed.Algebra.Spectrum

/-!
# Genuine-Carrier Counterexamples to Source Discrepancies in `arXiv:2208.00910v2`

Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), this module provides
concrete counterexamples on the infinite strictly semi-homogeneous trees
`semiHomogeneousTree 2 5`, `semiHomogeneousTree 5 2`, and `semiHomogeneousTree 2 3` (all
satisfying `1 < q_+`, `1 < q_-`, and `q_+ ≠ q_-`) refuting the typographical and mathematical
errata in `ArxiV-Semihomogeneous_spectra_2022-12-18.tex`.

## Source correspondence

`ArxiV-Semihomogeneous_spectra_2022-12-18.tex`:
- `L454–457` (`eq:recurrence_for_M1`): `erratum_recurrence_for_M1`
- `L700–704` (`prop:semihomogeneous_K^z_is_not_eigenfunction`):
  `erratum_poissonKernelPow_isEigenfunction_iff`
- `L888–901` (`eq:the_reversibility_weight`): `erratum_reversibility_weight_source`
- `L1687–1722` (`coro:generalized_semi-homogeneous_Poisson_kernel`,
  `eq:generalized_Poisson_kernel,non-extremal`):
  `erratum_genPoissonKernel_zero_even_source`, `erratum_altGenPoissonKernel_non_extremal_source`
- `L1902–1904` (`theo:computation_of_semi-homogeneous_spherical_functions_via_Poisson_kernel`):
  `erratum_bandInner_genHit_sign_source`
- `L2115`, `L2228`, `L2259`: `erratum_zero_spherical_limit_odd_vertex`,
  `erratum_memℓp_two_zero_spherical_direction`, `erratum_prop_spectra_no_modulus`
- `L2478–2480` (`eq:sum_of_spectra`) & `L2776`:
  `erratum_sum_of_spectra_source`, `erratum_spectrum_sq_plus_eq_minus_source`
- `L2579–2612`: `erratum_D_p_resolvent_source`
- `L2657–2660` (`prop:spectrum_of_M1^2`): `erratum_spectrum_M1_sq_source`
- `L2759–2761`, `L2872–2873` (`theo:the_spectrum_of_M1`, `prop:ellipses_and_their_squares`):
  `erratum_spectrum_M1_ell_p_prime_source`
- `L2878`, `L2887`: `erratum_centeredEllipse_sq_and_eccentricity_source`
-/

public section

namespace Papers.arxiv_2208_00910

open SimpleGraph Filter Topology
open scoped ENNReal NNReal

/-! ### 1. Non-Commutativity of `μ_1` and `μ_n` (`L454–457`) -/

/-- Counterexample refuting `eq:recurrence_for_M1` (`L454–457`): on `semiHomogeneousTree 2 5` with
the sphere indicator `f(w) = 1_{dist(o, w) = 1}`, `μ_1 (μ_2 f)(o) = 1/6 ≠ 1/3 = μ_2 (μ_1 f)(o)`
and `μ_1 (μ_2 f)(o)` does not equal the source RHS `(1/(q_o+1)) μ_1 f(o) + (q_o/(q_o+1)) μ_3 f(o)`.
-/
theorem erratum_recurrence_for_M1 :
    let G := semiHomogeneousTree 2 5
    let o : SemiHomogeneousVertex 2 5 := SphericallySymmetricVertex.root (semiHomogeneousDeg 2 5)
    let h := isSemiHomogeneousTree_two_five
    let f : SemiHomogeneousVertex 2 5 → ℂ := fun w ↦ if G.dist o w = 1 then 1 else 0
    laplacianAvg G (sphereAvg h.isTree 2 f) o = (1 / 6 : ℂ) ∧
      sphereAvg h.isTree 2 (laplacianAvg G f) o = (1 / 3 : ℂ) ∧
      laplacianAvg G (sphereAvg h.isTree 2 f) o ≠ sphereAvg h.isTree 2 (laplacianAvg G f) o ∧
      laplacianAvg G (sphereAvg h.isTree 2 f) o ≠
        (((h.degAt o + 1 : ℕ) : ℂ))⁻¹ * sphereAvg h.isTree 1 f o +
          (((h.degAt o : ℕ) : ℂ) / ((h.degAt o + 1 : ℕ) : ℂ)) *
            sphereAvg h.isTree 3 f o := by
  classical
  dsimp only
  let G := semiHomogeneousTree 2 5
  let o : SemiHomogeneousVertex 2 5 := SphericallySymmetricVertex.root (semiHomogeneousDeg 2 5)
  let h := isSemiHomogeneousTree_two_five
  let f : SemiHomogeneousVertex 2 5 → ℂ := fun w ↦ if G.dist o w = 1 then 1 else 0
  have hs1 : sphereAvg h.isTree 1 f o = 1 := by
    rw [sphereAvg_def]
    have hsum : (∑ w ∈ h.isTree.levelFinset o 1, f w) =
        ((h.isTree.levelFinset o 1).card : ℂ) := by
      rw [Finset.sum_congr rfl fun w hw ↦ ?_, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hd : G.dist o w = 1 := h.isTree.mem_levelFinset_iff.mp hw
      dsimp [f]; exact ite_eq_left hd
    have hc : ((h.isTree.levelFinset o 1).card : ℂ) ≠ 0 := by
      have hcard : (h.isTree.levelFinset o 1).card = 3 := by
        simpa using h.card_levelFinset_two_mul_add_one 0
      rw [hcard]; norm_num
    rw [hsum, inv_mul_cancel₀ hc]
  have hs3 : sphereAvg h.isTree 3 f o = 0 := by
    rw [sphereAvg_def]
    have hsum : (∑ w ∈ h.isTree.levelFinset o 3, f w) = 0 := by
      refine Finset.sum_eq_zero fun w hw ↦ ?_
      have hd : G.dist o w = 3 := h.isTree.mem_levelFinset_iff.mp hw
      dsimp [f]; exact ite_eq_right (by omega)
    rw [hsum, mul_zero]
  have hev0 : Even (G.dist o o) := by rw [G.dist_self]; exact Even.zero
  have hopp : h.oppDegAt o = 5 := h.oppDegAt_of_even hev0
  have hdeg : h.degAt o = 2 := h.degAt_of_even hev0
  have hlhs : laplacianAvg G (sphereAvg h.isTree 2 f) o = (1 / 6 : ℂ) := by
    rw [laplacianAvg_sphereAvg h (by decide) (by decide) (by decide : 1 ≤ 2) f o,
      hs1, hs3, hopp]
    norm_num
  have hrhs : sphereAvg h.isTree 2 (laplacianAvg G f) o = (1 / 3 : ℂ) := by
    have hrec := sphereAvg_laplacianAvg h (by decide) (by decide) (by decide : 1 ≤ 2) f o
    dsimp only at hrec
    rw [ite_eq_left even_two, hdeg, hs1, hs3] at hrec
    rw [hrec]
    norm_num
  have hsrc : (((h.degAt o + 1 : ℕ) : ℂ))⁻¹ * sphereAvg h.isTree 1 f o +
      (((h.degAt o : ℕ) : ℂ) / ((h.degAt o + 1 : ℕ) : ℂ)) * sphereAvg h.isTree 3 f o =
      (1 / 3 : ℂ) := by
    rw [hdeg, hs1, hs3]; norm_num
  refine ⟨hlhs, hrhs, ?_, ?_⟩
  · rw [hlhs, hrhs]; norm_num
  · rw [hlhs, hsrc]; norm_num

/-! ### 2. `K^z` Eigenfunction Characterization (`L700–704`) -/

/-- Counterexample refuting both directions of `prop:semihomogeneous_K^z_is_not_eigenfunction`
(`L700–704`) on `semiHomogeneousTree 2 5`:
- `(→)` fails at `z = 1/2`: `K^{1/2}` is a `bandOuter 2 5`-eigenfunction of `μ_1`, yet `1/2` is not
  of the form `i k π / ln 𝔮` or `1 - i k π / ln 𝔮` (`k : ℤ`);
- `(←)` fails at `z = i π / ln 𝔮` (`k = 1`): `K^{i π / ln 𝔮}` is not an eigenfunction of `μ_1`. -/
theorem erratum_poissonKernelPow_isEigenfunction_iff :
    let G := semiHomogeneousTree 2 5
    let o : SemiHomogeneousVertex 2 5 := SphericallySymmetricVertex.root (semiHomogeneousDeg 2 5)
    ∃ ω : TreeBoundary G,
      (∀ v : SemiHomogeneousVertex 2 5,
        laplacianAvg G (fun u ↦ poissonKernelPow 2 5 G o (1 / 2 : ℂ) u ω) v =
          (bandOuter 2 5 : ℂ) * poissonKernelPow 2 5 G o (1 / 2 : ℂ) v ω) ∧
      (∀ k : ℤ,
        (1 / 2 : ℂ) ≠ Complex.I * (k : ℂ) * Real.pi / Real.log (qmean 2 5) ∧
        (1 / 2 : ℂ) ≠ 1 - Complex.I * (k : ℂ) * Real.pi / Real.log (qmean 2 5)) ∧
      (¬ ∃ γ : ℂ, ∀ v : SemiHomogeneousVertex 2 5,
        laplacianAvg G (fun u ↦ poissonKernelPow 2 5 G o
          (Complex.I * Real.pi / Real.log (qmean 2 5)) u ω) v =
          γ * poissonKernelPow 2 5 G o
            (Complex.I * Real.pi / Real.log (qmean 2 5)) v ω) := by
  let G := semiHomogeneousTree 2 5
  let o : SemiHomogeneousVertex 2 5 := SphericallySymmetricVertex.root (semiHomogeneousDeg 2 5)
  let h := isSemiHomogeneousTree_two_five
  obtain ⟨ω⟩ := nonempty_treeBoundary_of_isSemiHomogeneousTree h (by decide) (by decide)
  refine ⟨ω, fun v ↦ poissonKernelPow_half_isEigenfunction h (by decide) (by decide) v ω,
    fun k ↦ ⟨?_, ?_⟩,
    poissonKernelPow_imag_pi_not_isEigenfunction h (by decide) (by decide) (by decide) ω⟩
  · intro heq
    have hre := congrArg Complex.re heq
    simp [Complex.div_ofReal_re] at hre
  · intro heq
    have hre := congrArg Complex.re heq
    simp [Complex.div_ofReal_re] at hre

/-! ### 3. Reversibility Weight Inversion (`L888–901`) -/

/-- Counterexample refuting the source reversibility weight `m_src(v) = √((q̃_v + 1) / (q_v + 1))`
and the odd-distance equality in `eq:the_reversibility_weight` (`L888–901`) on
`semiHomogeneousTree 2 5`: detailed balance fails on `(o, v₁)` (`√2 / 3 ≠ √(1/2) / 6`),
`laplacianCLM h 2` is not symmetric on `ℓ²(V, m_src)` on `δ_o` and `δ_{v₁}`, and the product
quotient at `n = 1` gives `2√2 ≠ √(1/2)`. -/
theorem erratum_reversibility_weight_source :
    let G := semiHomogeneousTree 2 5
    let o : SemiHomogeneousVertex 2 5 := SphericallySymmetricVertex.root (semiHomogeneousDeg 2 5)
    let h := isSemiHomogeneousTree_two_five
    let v₁ : SemiHomogeneousVertex 2 5 := o.snoc 0 (by decide)
    let mSrc : SemiHomogeneousVertex 2 5 → ℝ := fun v ↦
      Real.sqrt (((h.oppDegAt v + 1 : ℕ) : ℝ) / ((h.degAt v + 1 : ℕ) : ℝ))
    let f : lp (fun _ : SemiHomogeneousVertex 2 5 ↦ ℂ) 2 := lp.single 2 o 1
    let g : lp (fun _ : SemiHomogeneousVertex 2 5 ↦ ℂ) 2 := lp.single 2 v₁ 1
    G.Adj o v₁ ∧
      mSrc o * ((G.degree o : ℝ))⁻¹ ≠ mSrc v₁ * ((G.degree v₁ : ℝ))⁻¹ ∧
      (∑' v, laplacianCLM h 2 f v * starRingEnd ℂ (g v) * (mSrc v : ℂ)) ≠
        (∑' v, f v * starRingEnd ℂ (laplacianCLM h 2 g v) * (mSrc v : ℂ)) ∧
      mSrc o * (((G.degree o : ℝ))⁻¹ / ((G.degree v₁ : ℝ))⁻¹) ≠ mSrc v₁ := by
  let G := semiHomogeneousTree 2 5
  let o : SemiHomogeneousVertex 2 5 := SphericallySymmetricVertex.root (semiHomogeneousDeg 2 5)
  let h := isSemiHomogeneousTree_two_five
  let v₁ : SemiHomogeneousVertex 2 5 := o.snoc 0 (by decide)
  let mSrc : SemiHomogeneousVertex 2 5 → ℝ := fun v ↦
    Real.sqrt (((h.oppDegAt v + 1 : ℕ) : ℝ) / ((h.degAt v + 1 : ℕ) : ℝ))
  let f : lp (fun _ : SemiHomogeneousVertex 2 5 ↦ ℂ) 2 := lp.single 2 o 1
  let g : lp (fun _ : SemiHomogeneousVertex 2 5 ↦ ℂ) 2 := lp.single 2 v₁ 1
  have hd1 : G.dist o v₁ = 1 := dist_root_sphericallySymmetricTree (semiHomogeneousDeg 2 5) v₁
  have hadj : G.Adj o v₁ := dist_eq_one_iff_adj.mp hd1
  have hev0 : Even (G.dist o o) := by rw [G.dist_self]; exact Even.zero
  have hodd1 : Odd (G.dist o v₁) := by rw [hd1]; exact odd_one
  have hdo : G.degree o = 3 := h.degree_even hev0
  have hdv₁ : G.degree v₁ = 6 := h.degree_odd hodd1
  have hmo : mSrc o = Real.sqrt 2 := by
    dsimp [mSrc]
    rw [h.oppDegAt_of_even hev0, h.degAt_of_even hev0]
    norm_num
  have hmv₁ : mSrc v₁ = Real.sqrt (1 / 2) := by
    dsimp [mSrc]
    rw [h.oppDegAt_of_odd hodd1, h.degAt_of_odd hodd1]
    norm_num
  have hdb : mSrc o * ((G.degree o : ℝ))⁻¹ ≠ mSrc v₁ * ((G.degree v₁ : ℝ))⁻¹ := by
    intro heq
    have hsq := congrArg (· ^ 2) heq
    rw [hmo, hmv₁, hdo, hdv₁] at hsq
    simp only [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hsq
    norm_num at hsq
  have hl_ne : (∑' v, laplacianCLM h 2 f v * starRingEnd ℂ (g v) * (mSrc v : ℂ)) ≠
      (∑' v, f v * starRingEnd ℂ (laplacianCLM h 2 g v) * (mSrc v : ℂ)) := by
    have hf_eval : ∀ w, f w = if w = o then 1 else 0 := fun w ↦ by
      simp [f, Pi.single_apply]
    have hg_eval : ∀ w, g w = if w = v₁ then 1 else 0 := fun w ↦ by
      simp [g, Pi.single_apply]
    have hLf : laplacianCLM h 2 f v₁ = (6 : ℂ)⁻¹ := by
      classical
      rw [laplacianCLM_apply, laplacianAvg_def, hdv₁]
      have ho_mem : o ∈ G.neighborFinset v₁ := (mem_neighborFinset G v₁ o).mpr hadj.symm
      rw [Finset.sum_congr rfl fun w _ ↦ hf_eval w, Finset.sum_ite_eq', ite_eq_left ho_mem]
      norm_num
    have hLg : laplacianCLM h 2 g o = (3 : ℂ)⁻¹ := by
      classical
      rw [laplacianCLM_apply, laplacianAvg_def, hdo]
      have hv_mem : v₁ ∈ G.neighborFinset o := (mem_neighborFinset G o v₁).mpr hadj
      rw [Finset.sum_congr rfl fun w _ ↦ hg_eval w, Finset.sum_ite_eq', ite_eq_left hv_mem]
      norm_num
    have hlhs : (∑' v, laplacianCLM h 2 f v * starRingEnd ℂ (g v) * (mSrc v : ℂ)) =
        (6 : ℂ)⁻¹ * (mSrc v₁ : ℂ) := by
      rw [tsum_eq_single v₁ fun v hv ↦ by simp [hg_eval v, hv], hg_eval v₁, ite_eq_left rfl,
        map_one, mul_one, hLf]
    have hrhs : (∑' v, f v * starRingEnd ℂ (laplacianCLM h 2 g v) * (mSrc v : ℂ)) =
        (3 : ℂ)⁻¹ * (mSrc o : ℂ) := by
      rw [tsum_eq_single o fun v hv ↦ by simp [hf_eval v, hv], hf_eval o, ite_eq_left rfl,
        one_mul, hLg, show starRingEnd ℂ ((3 : ℂ)⁻¹) = (3 : ℂ)⁻¹ by rw [map_inv₀, map_ofNat]]
    intro heq
    rw [hlhs, hrhs] at heq
    have hreal : (6 : ℝ)⁻¹ * mSrc v₁ = (3 : ℝ)⁻¹ * mSrc o :=
      Complex.ofReal_injective (by simpa using heq)
    have hsq := congrArg (· ^ 2) hreal
    rw [hmo, hmv₁] at hsq
    simp only [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hsq
    norm_num at hsq
  have hmid : mSrc o * (((G.degree o : ℝ))⁻¹ / ((G.degree v₁ : ℝ))⁻¹) ≠ mSrc v₁ := by
    intro heq
    have hsq := congrArg (· ^ 2) heq
    rw [hmo, hmv₁, hdo, hdv₁] at hsq
    simp only [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hsq
    norm_num at hsq
  exact ⟨hadj, hdb, hl_ne, hmid⟩

/-! ### 4. Generalized Poisson Kernel Limits and Reciprocal (`L1687–1722`) -/

/-- Counterexample refuting `L1689` in `coro:generalized_semi-homogeneous_Poisson_kernel` on
`semiHomogeneousTree 2 5`: at `v₂ = rayFrom G o ω 2` (`h(v₂, o, ω) = 2`), the limit as `γ → 0`
is `(-5 : ℂ)`, not the source formula `(-1 / min{2, 5})^{-2/2} = (-2 : ℂ)`. -/
theorem erratum_genPoissonKernel_zero_even_source :
    let G := semiHomogeneousTree 2 5
    let o : SemiHomogeneousVertex 2 5 := SphericallySymmetricVertex.root (semiHomogeneousDeg 2 5)
    ∃ ω : TreeBoundary G,
      let v₂ := rayFrom G o ω 2
      Even (G.dist o v₂) ∧
        Tendsto (fun γ : ℂ ↦ genPoissonKernel 2 5 G o γ v₂ ω) (𝓝[≠] 0) (𝓝 (-5 : ℂ)) ∧
        (-(((min 2 5 : ℕ) : ℂ))⁻¹) ^ (-(treeBusemann G o ω v₂ / 2)) = (-2 : ℂ) ∧
        ¬ Tendsto (fun γ : ℂ ↦ genPoissonKernel 2 5 G o γ v₂ ω) (𝓝[≠] 0)
          (𝓝 ((-(((min 2 5 : ℕ) : ℂ))⁻¹) ^ (-(treeBusemann G o ω v₂ / 2)))) := by
  let G := semiHomogeneousTree 2 5
  let o : SemiHomogeneousVertex 2 5 := SphericallySymmetricVertex.root (semiHomogeneousDeg 2 5)
  let h := isSemiHomogeneousTree_two_five
  obtain ⟨ω⟩ := nonempty_treeBoundary_of_isSemiHomogeneousTree h (by decide) (by decide)
  let v₂ := rayFrom G o ω 2
  have hev : Even (G.dist o v₂) := by rw [dist_rayFrom h.isTree o ω 2]; exact even_two
  have hbus : treeBusemann G o ω v₂ = 2 := treeBusemann_rayFrom h.isTree o ω 2
  have hlim : Tendsto (fun γ : ℂ ↦ genPoissonKernel 2 5 G o γ v₂ ω) (𝓝[≠] 0) (𝓝 (-5 : ℂ)) := by
    have ht := tendsto_genPoissonKernel_zero_even (qPlus := 2) (qMinus := 5) (by decide) (by decide)
      G hev ω
    rw [hbus] at ht
    norm_num at ht
    exact ht
  have hsrc : (-(((min 2 5 : ℕ) : ℂ))⁻¹) ^ (-(treeBusemann G o ω v₂ / 2)) = (-2 : ℂ) := by
    rw [hbus]; norm_num
  refine ⟨ω, hev, hlim, hsrc, fun hbad ↦ ?_⟩
  have heq := tendsto_nhds_unique hlim hbad
  rw [hsrc] at heq
  norm_num at heq

/-- Counterexample refuting `eq:generalized_Poisson_kernel,non-extremal` (`L1710–1720`) on
`semiHomogeneousTree 2 5` at `γ = 1`: `K̃(v, o, ω | 1) = 1` everywhere, whereas the source
expressions evaluate to `100` at `v₂ = rayFrom G o ω 2` (`|v₂| = 2`) and `10` at
`v₁ = rayFrom G o ω 1` (`|v₁| = 1`). -/
theorem erratum_altGenPoissonKernel_non_extremal_source :
    let G := semiHomogeneousTree 2 5
    let o : SemiHomogeneousVertex 2 5 := SphericallySymmetricVertex.root (semiHomogeneousDeg 2 5)
    ∃ ω : TreeBoundary G,
      let v₂ := rayFrom G o ω 2
      let v₁ := rayFrom G o ω 1
      altGenPoissonKernel 2 5 G o 1 v₂ ω = 1 ∧
      altGenPoissonKernel 2 5 G o 1 v₁ ω = 1 ∧
      (qmean 2 5 : ℂ) ^ treeBusemann G o ω v₂ * genPoissonKernel 2 5 G o 1 v₂ ω = (100 : ℂ) ∧
      (qmean 2 5 : ℂ) ^ treeBusemann G o ω v₁ * genPoissonKernel 2 5 G o 1 v₁ ω *
        ((Real.sqrt 2 * ((5 : ℝ) + 1) / (Real.sqrt 5 * ((2 : ℝ) + 1)) : ℝ) : ℂ) = (10 : ℂ) ∧
      (qmean 2 5 : ℂ) ^ treeBusemann G o ω v₂ * genPoissonKernel 2 5 G o 1 v₂ ω ≠
        altGenPoissonKernel 2 5 G o 1 v₂ ω ∧
      (qmean 2 5 : ℂ) ^ treeBusemann G o ω v₁ * genPoissonKernel 2 5 G o 1 v₁ ω *
        ((Real.sqrt 2 * ((5 : ℝ) + 1) / (Real.sqrt 5 * ((2 : ℝ) + 1)) : ℝ) : ℂ) ≠
        altGenPoissonKernel 2 5 G o 1 v₁ ω := by
  let G := semiHomogeneousTree 2 5
  let o : SemiHomogeneousVertex 2 5 := SphericallySymmetricVertex.root (semiHomogeneousDeg 2 5)
  let h := isSemiHomogeneousTree_two_five
  obtain ⟨ω⟩ := nonempty_treeBoundary_of_isSemiHomogeneousTree h (by decide) (by decide)
  let v₂ := rayFrom G o ω 2
  let v₁ := rayFrom G o ω 1
  have h1₂ : altGenPoissonKernel 2 5 G o 1 v₂ ω = 1 :=
    altGenPoissonKernel_one (by decide) (by decide) G o v₂ ω
  have h1₁ : altGenPoissonKernel 2 5 G o 1 v₁ ω = 1 :=
    altGenPoissonKernel_one (by decide) (by decide) G o v₁ ω
  have hqm2 : (qmean 2 5 : ℂ) ^ (2 : ℤ) = 10 := by
    have hs := congrArg ((↑) : ℝ → ℂ) (qmean_sq 2 5)
    norm_num at hs; simpa using hs
  have hqm2' : (qmean 2 5 : ℂ) ^ 2 = 10 := by exact_mod_cast qmean_sq 2 5
  have hv₂ : (qmean 2 5 : ℂ) ^ treeBusemann G o ω v₂ * genPoissonKernel 2 5 G o 1 v₂ ω =
      (100 : ℂ) := by
    have hev2 : Even (G.dist o v₂) := by rw [dist_rayFrom h.isTree o ω 2]; exact even_two
    rw [genPoissonKernel_one (by decide) (by decide),
      semiHomogeneousPoissonKernel_eq_qmean_rpow (by decide) (by decide),
      ite_eq_left hev2, treeBusemann_rayFrom h.isTree o ω 2, one_mul]
    simp [hqm2, hqm2']; norm_num
  have hv₁ : (qmean 2 5 : ℂ) ^ treeBusemann G o ω v₁ * genPoissonKernel 2 5 G o 1 v₁ ω *
      ((Real.sqrt 2 * ((5 : ℝ) + 1) / (Real.sqrt 5 * ((2 : ℝ) + 1)) : ℝ) : ℂ) = (10 : ℂ) := by
    have hd1 : ¬ Even (G.dist o v₁) := by
      rw [dist_rayFrom h.isTree o ω 1, Nat.not_even_iff_odd]; exact odd_one
    rw [genPoissonKernel_one (by decide) (by decide),
      semiHomogeneousPoissonKernel_eq_qmean_rpow (by decide) (by decide),
      ite_eq_right hd1, treeBusemann_rayFrom h.isTree o ω 1, dissymmetrizationFactor_def]
    have hr : qmean 2 5 * ((((2 : ℕ) : ℝ) + 1) / (((5 : ℕ) : ℝ) + 1) *
        Real.sqrt ((5 : ℝ) / 2)) * qmean 2 5 *
        (Real.sqrt 2 * (5 + 1) / (Real.sqrt 5 * (2 + 1))) = 10 := by
      rw [Real.sqrt_div (by norm_num)]
      have h2ne : Real.sqrt 2 ≠ 0 := by positivity
      have h5ne : Real.sqrt 5 ≠ 0 := by positivity
      have hqm : qmean 2 5 ^ 2 = 10 := by rw [qmean_sq 2 5]; norm_num
      push_cast
      field_simp [h2ne, h5ne]
      linarith [hqm]
    have hc := congrArg ((↑) : ℝ → ℂ) hr
    push_cast at hc
    simpa [zpow_one, mul_assoc] using hc
  refine ⟨ω, h1₂, h1₁, hv₂, hv₁, ?_, ?_⟩
  · rw [hv₂, h1₂]; norm_num
  · rw [hv₁, h1₁]; norm_num

/-! ### 5. Endpoint Hitting-Probability Signs at `γ = a` (`L1902–1904`) -/

/-- Counterexample refuting the source sign formulas `F^-(±a) = F̃^-(±a) = ∓ √(...) sign(q_+ - q_-)`
and `F^+(±a) = F̃^+(±a) = ∓ √(...) sign(q_+ - q_-)` (`L1902–1904`) on `(2, 5)` at
`γ = +a = bandInner 2 5`: `genHitMinus 2 5 a = -1/2`, `genHitPlus 2 5 a = √(2/5)`, and
`qmean 2 5 * genHitPlus * genHitMinus = -1`, whereas the source `F^-(+a)` gives `+1/2` and the
source product gives `+1`. -/
theorem erratum_bandInner_genHit_sign_source :
    let a := bandInner 2 5
    let srcFm : ℂ := -Real.sqrt (((2 : ℝ) + 1) / (2 * (5 + 1))) * ((-1 : ℝ) : ℂ)
    let srcFp : ℂ := -Real.sqrt (((5 : ℝ) + 1) / (5 * (2 + 1))) * ((-1 : ℝ) : ℂ)
    genHitMinus 2 5 a = (-1 / 2 : ℂ) ∧
      srcFm = (1 / 2 : ℂ) ∧
      genHitMinus 2 5 a ≠ srcFm ∧
      (qmean 2 5 : ℂ) * srcFp * srcFm = 1 ∧
      hitProdB 2 5 a = -1 := by
  have hsq : Real.sqrt (((2 : ℝ) + 1) / (2 * (5 + 1))) = 1 / 2 := by
    rw [show ((2 : ℝ) + 1) / (2 * (5 + 1)) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hfm : genHitMinus 2 5 (bandInner 2 5) = (-1 / 2 : ℂ) := by
    rw [genHitMinus_bandInner (by decide) (by decide), ite_eq_right (by decide)]
    have hr : (-1 : ℝ) * Real.sqrt (((2 : ℝ) + 1) / (2 * (5 + 1))) = -1 / 2 := by
      rw [hsq]; norm_num
    have hc := congrArg ((↑) : ℝ → ℂ) hr
    push_cast at hc
    simpa [mul_assoc] using hc
  have hsrcm : -((Real.sqrt (((2 : ℝ) + 1) / (2 * (5 + 1))) : ℝ) : ℂ) * ((-1 : ℝ) : ℂ) =
      (1 / 2 : ℂ) := by
    have hr : -Real.sqrt (((2 : ℝ) + 1) / (2 * (5 + 1))) * (-1) = 1 / 2 := by
      rw [hsq]; norm_num
    have hc := congrArg ((↑) : ℝ → ℂ) hr
    push_cast at hc
    simpa using hc
  have hprod_src : (qmean 2 5 : ℂ) *
      (-((Real.sqrt (((5 : ℝ) + 1) / (5 * (2 + 1))) : ℝ) : ℂ) * ((-1 : ℝ) : ℂ)) *
      (-((Real.sqrt (((2 : ℝ) + 1) / (2 * (5 + 1))) : ℝ) : ℂ) * ((-1 : ℝ) : ℂ)) = 1 := by
    have hr : qmean 2 5 * (-Real.sqrt (((5 : ℝ) + 1) / (5 * (2 + 1))) * (-1)) *
        (-Real.sqrt (((2 : ℝ) + 1) / (2 * (5 + 1))) * (-1)) = 1 := by
      have h6 : (((5 : ℝ) + 1) / (5 * (2 + 1))) = 2 / 5 := by norm_num
      rw [hsq, h6, qmean_def]
      simp only [mul_neg, neg_neg, mul_one]
      refine (sq_eq_sq₀ (by positivity) (by norm_num)).mp ?_
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
      norm_num
    exact_mod_cast hr
  have hB : hitProdB 2 5 (bandInner 2 5) = -1 := by
    rw [hitProdB_eq_neg_one_iff (by decide) (by decide)]; left; rfl
  refine ⟨hfm, hsrcm, ?_, hprod_src, hB⟩
  rw [hfm, hsrcm]; norm_num

/-! ### 6. Zero-Eigenvalue Limit, `ℓ²` Direction & Unmodulused Inequality (`L2115`, `L2228`,
`L2259`) -/

/-- Counterexample refuting `L2115` in `theo:the_Lp_behavior_of_the_zero-spherical_function` ("For
`q_+ < q_-`, the limit `lim_{γ → 0} φ(v, v_0 | γ)` exists only for `v ∈ V_+`"): on
`semiHomogeneousTree 2 5` (`q_+ = 2 < q_- = 5`), at the odd neighbor `v₁ ∉ evenParitySet G o`,
`φ(v₁, o | γ) = γ → 0` as `γ → 0` (the `1/γ` poles of `κ` and `κ̃` cancel). -/
theorem erratum_zero_spherical_limit_odd_vertex :
    let G := semiHomogeneousTree 2 5
    let o : SemiHomogeneousVertex 2 5 := SphericallySymmetricVertex.root (semiHomogeneousDeg 2 5)
    let h := isSemiHomogeneousTree_two_five
    let v₁ : SemiHomogeneousVertex 2 5 := o.snoc 0 (by decide)
    2 < 5 ∧ v₁ ∉ evenParitySet G o ∧
      Tendsto (fun γ : ℂ ↦ sphericalFunc h γ v₁) (𝓝[≠] 0) (𝓝 0) := by
  let G := semiHomogeneousTree 2 5
  let o : SemiHomogeneousVertex 2 5 := SphericallySymmetricVertex.root (semiHomogeneousDeg 2 5)
  let h := isSemiHomogeneousTree_two_five
  let v₁ : SemiHomogeneousVertex 2 5 := o.snoc 0 (by decide)
  have hd1 : G.dist o v₁ = 1 := dist_root_sphericallySymmetricTree (semiHomogeneousDeg 2 5) v₁
  have hv₁ : v₁ ∉ evenParitySet G o := by rw [mem_evenParitySet_iff, hd1]; decide
  have hlim : Tendsto (fun γ : ℂ ↦ sphericalFunc h γ v₁) (𝓝[≠] 0) (𝓝 0) := by
    have h0 : 𝓝 (sphericalFunc h 0 v₁) = 𝓝 (0 : ℂ) := by
      rw [sphericalFunc_def, hd1, radialCoeff_one]
    exact Tendsto.mono_left (h0 ▸ tendsto_sphericalFunc_zero h v₁) nhdsWithin_le_nhds
  exact ⟨by decide, hv₁, hlim⟩

/-- Counterexample refuting `L2228` ("`ψ(·, v_0 | 0) ∈ ℓ²(V)` iff `q_+ > q_-`") on both
`semiHomogeneousTree 2 5` (`q_+ < q_-`, yet `φ(·|0) ∈ ℓ²`) and `semiHomogeneousTree 5 2`
(`q_+ > q_-`, yet `φ(·|0) ∉ ℓ²`). -/
theorem erratum_memℓp_two_zero_spherical_direction :
    let h₂₅ := isSemiHomogeneousTree_two_five
    let h₅₂ := isSemiHomogeneousTree_semiHomogeneousTree 5 2
    (2 < 5 ∧ Memℓp (sphericalFunc h₂₅ 0) 2) ∧
      (2 < 5 ∧ ¬ Memℓp (sphericalFunc h₅₂ 0) 2) := by
  have h1 : Memℓp (sphericalFunc isSemiHomogeneousTree_two_five 0) 2 :=
    (memℓp_two_sphericalFunc_zero_iff isSemiHomogeneousTree_two_five (by decide) (by decide)).mpr
      (by decide)
  have h2 : ¬ Memℓp (sphericalFunc (isSemiHomogeneousTree_semiHomogeneousTree 5 2) 0) 2 := by
    rw [memℓp_two_sphericalFunc_zero_iff (isSemiHomogeneousTree_semiHomogeneousTree 5 2)
      (by decide) (by decide)]
    decide
  exact ⟨⟨by decide, h1⟩, ⟨by decide, h2⟩⟩

/-- Counterexample refuting the unmodulused inequality `𝔮^{1 - 2/p} ≤ δ ± √(δ^2 - 1)` in the
proof of `prop:spectra` (`L2259`) on `(2, 5)` at `p = 2` and `γ = bandInner 2 5` (so `δ = -1` and
`δ ± √(δ^2 - 1) = -1`). -/
theorem erratum_prop_spectra_no_modulus :
    let a := bandInner 2 5
    deltaParam 2 5 ((a : ℂ) ^ 2) = -1 ∧
      hitProdB 2 5 a = -1 ∧
      (qmean 2 5 : ℝ) ^ (1 - 2 / (2 : ℝ)) ≤ ‖hitProdB 2 5 a‖ ∧
      ¬ ((qmean 2 5 : ℝ) ^ (1 - 2 / (2 : ℝ)) ≤ (-1 : ℝ)) := by
  have hB : hitProdB 2 5 (bandInner 2 5) = -1 :=
    (hitProdB_eq_neg_one_iff (by decide) (by decide)).mpr (Or.inl rfl)
  have hBt : hitProdBTilde 2 5 (bandInner 2 5) = -1 := by
    have hm := hitProdB_mul_tilde (by decide : 0 < 2) (by decide : 0 < 5) (bandInner 2 5)
    rw [hB] at hm
    linear_combination -hm
  have hδ : deltaParam 2 5 (((bandInner 2 5 : ℂ)) ^ 2) = -1 := by
    have hs := hitProdB_add_tilde 2 5 (bandInner 2 5)
    rw [hB, hBt] at hs
    linear_combination -hs / 2
  have hpow : (qmean 2 5 : ℝ) ^ (1 - 2 / (2 : ℝ)) = 1 := by norm_num
  exact ⟨hδ, hB, by rw [hpow, hB]; norm_num, by rw [hpow]; norm_num⟩

/-! ### 7. Bipartite Step-2 Spectrum Maps & Symmetry (`L2478–2480`, `L2776`, `L2579–2612`) -/

/-- Counterexample refuting the inverted affine identity `eq:sum_of_spectra` (`L2478–2480`) on
`semiHomogeneousTree 2 5` at `p = 2`: `(4 - 2√10)/15 ∈ spectrum ℂ (halvedLaplacianPlusCLM h 2)`,
yet `((5 + 1)/5) * w_- - 1/5 < 0` lies outside `spectrum ℂ (laplacianSqPlusCLM h 2)`; similarly
`(1 - 2√10)/12 ∈ spectrum ℂ (halvedLaplacianMinusCLM h 2)`, yet `((2 + 1)/2) * w_- - 1/2 < 0` lies
outside `spectrum ℂ (laplacianSqMinusCLM h 2)`. -/
theorem erratum_sum_of_spectra_source :
    let h := isSemiHomogeneousTree_two_five
    let wPlus : ℂ := (((bandInner 2 5 ^ 2 * 6 - 1) / 5 : ℝ) : ℂ)
    let wMinus : ℂ := (((bandInner 2 5 ^ 2 * 3 - 1) / 2 : ℝ) : ℂ)
    wPlus ∈ spectrum ℂ (halvedLaplacianPlusCLM h 2) ∧
      ((6 : ℂ) / 5 * wPlus - 1 / 5) ∉ spectrum ℂ (laplacianSqPlusCLM h 2) ∧
      wMinus ∈ spectrum ℂ (halvedLaplacianMinusCLM h 2) ∧
      ((3 : ℂ) / 2 * wMinus - 1 / 2) ∉ spectrum ℂ (laplacianSqMinusCLM h 2) := by
  let h := isSemiHomogeneousTree_two_five
  have ha_mem : ((bandInner 2 5 ^ 2 : ℝ) : ℂ) ∈ sigmaEllipse 2 5 2 := by
    rw [sigmaEllipse_two_eq (by decide) (by decide)]
    exact ⟨rfl, le_rfl, pow_le_pow_left₀ (bandInner_nonneg 2 5) (bandInner_le_bandOuter 2 5) 2⟩
  have ha_sq : bandInner 2 5 ^ 2 = (7 - 2 * Real.sqrt 10) / 18 := by
    rw [bandInner_sq, sub_sq, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num),
      mul_assoc (2 : ℝ), ← Real.sqrt_mul (by norm_num)]
    norm_num; ring
  have hwP : (((bandInner 2 5 ^ 2 * 6 - 1) / 5 : ℝ) : ℂ) ∈
      spectrum ℂ (halvedLaplacianPlusCLM h 2) := by
    rw [spectrum_halvedLaplacianPlusCLM_eq h (by decide) (by decide) 2]
    left; change ((5 : ℂ) * _ + 1) / (5 + 1) ∈ sigmaEllipse 2 5 2
    convert ha_mem using 2
    push_cast; ring
  have hwP_out : ((6 : ℂ) / 5 * (((bandInner 2 5 ^ 2 * 6 - 1) / 5 : ℝ) : ℂ) - 1 / 5) ∉
      spectrum ℂ (laplacianSqPlusCLM h 2) := by
    rw [spectrum_laplacianSqPlusCLM_eq h (by decide) (by decide) 2,
      sigmaEllipse_two_eq (by decide) (by decide)]
    have hval : (6 : ℝ) / 5 * ((bandInner 2 5 ^ 2 * 6 - 1) / 5) - 1 / 5 =
        (3 - 4 * Real.sqrt 10) / 25 := by rw [ha_sq]; ring
    have hvalc : ((6 : ℂ) / 5 * (((bandInner 2 5 ^ 2 * 6 - 1) / 5 : ℝ) : ℂ) - 1 / 5) =
        (((3 - 4 * Real.sqrt 10) / 25 : ℝ) : ℂ) := by
      have hc := congrArg ((↑) : ℝ → ℂ) hval
      push_cast at hc
      simpa using hc
    have hneg : (3 - 4 * Real.sqrt 10) / 25 < 0 := by
      have h10 : (1 : ℝ) < Real.sqrt 10 := Real.lt_sqrt_of_sq_lt (by norm_num)
      linarith
    rw [hvalc]
    intro hmem
    rcases hmem with ⟨_, hge, _⟩ | h0
    · simp only [Complex.ofReal_re] at hge; linarith
    · split_ifs at h0 with hcond
      · have hre := congrArg Complex.re (Set.mem_singleton_iff.mp h0)
        simp only [Complex.ofReal_re, Complex.zero_re] at hre
        linarith
      · exact False.elim h0
  have hwM : (((bandInner 2 5 ^ 2 * 3 - 1) / 2 : ℝ) : ℂ) ∈
      spectrum ℂ (halvedLaplacianMinusCLM h 2) := by
    rw [spectrum_halvedLaplacianMinusCLM_eq h (by decide) (by decide) 2]
    left; change ((2 : ℂ) * _ + 1) / (2 + 1) ∈ sigmaEllipse 2 5 2
    convert ha_mem using 2
    push_cast; ring
  have hwM_out : ((3 : ℂ) / 2 * (((bandInner 2 5 ^ 2 * 3 - 1) / 2 : ℝ) : ℂ) - 1 / 2) ∉
      spectrum ℂ (laplacianSqMinusCLM h 2) := by
    rw [spectrum_laplacianSqMinusCLM_eq h (by decide) (by decide) 2,
      sigmaEllipse_two_eq (by decide) (by decide)]
    have hval : (3 : ℝ) / 2 * ((bandInner 2 5 ^ 2 * 3 - 1) / 2) - 1 / 2 =
        (-3 - 2 * Real.sqrt 10) / 8 := by rw [ha_sq]; ring
    have hvalc : ((3 : ℂ) / 2 * (((bandInner 2 5 ^ 2 * 3 - 1) / 2 : ℝ) : ℂ) - 1 / 2) =
        (((-3 - 2 * Real.sqrt 10) / 8 : ℝ) : ℂ) := by
      have hc := congrArg ((↑) : ℝ → ℂ) hval
      push_cast at hc
      simpa using hc
    have hneg : (-3 - 2 * Real.sqrt 10) / 8 < 0 := by
      have h10 : 0 < Real.sqrt 10 := by positivity
      linarith
    rw [hvalc]
    intro hmem
    rcases hmem with ⟨_, hge, _⟩ | h0
    · simp only [Complex.ofReal_re] at hge; linarith
    · split_ifs at h0 with hcond
      · have hre := congrArg Complex.re (Set.mem_singleton_iff.mp h0)
        simp only [Complex.ofReal_re, Complex.zero_re] at hre
        linarith
      · exact False.elim h0
  exact ⟨hwP, hwP_out, hwM, hwM_out⟩

/-- Counterexample refuting `L2776` (`spec(μ_1^2; ℓ^p(V_+)) = spec(μ_1^2; ℓ^p(V_-))`) on
`semiHomogeneousTree 2 5` at `p = 2`: `0` belongs to `spectrum ℂ (laplacianSqPlusCLM h 2)` yet not
to `spectrum ℂ (laplacianSqMinusCLM h 2)`. -/
theorem erratum_spectrum_sq_plus_eq_minus_source :
    let h := isSemiHomogeneousTree_two_five
    (0 : ℂ) ∈ spectrum ℂ (laplacianSqPlusCLM h 2) ∧
      (0 : ℂ) ∉ spectrum ℂ (laplacianSqMinusCLM h 2) ∧
      spectrum ℂ (laplacianSqPlusCLM h 2) ≠ spectrum ℂ (laplacianSqMinusCLM h 2) := by
  let h := isSemiHomogeneousTree_two_five
  have hpc : pCrit 2 5 < 2 := by
    rw [pCrit_eq_one_add (by decide) (by decide)]
    have hlog := Real.log_lt_log (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) < 5)
    linarith [(div_lt_one (Real.log_pos (by norm_num : (1 : ℝ) < 5))).mpr hlog]
  have hpc_lt : ENNReal.ofReal (pCrit 2 5) < (2 : ℝ≥0∞) := by
    simpa using (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 2)).mpr hpc
  have h0P : (0 : ℂ) ∈ spectrum ℂ (laplacianSqPlusCLM h 2) := by
    rw [spectrum_laplacianSqPlusCLM_eq h (by decide) (by decide) 2]
    right; simp [hpc_lt]
  have h0M : (0 : ℂ) ∉ spectrum ℂ (laplacianSqMinusCLM h 2) := by
    rw [spectrum_laplacianSqMinusCLM_eq h (by decide) (by decide) 2,
      sigmaEllipse_two_eq (by decide) (by decide)]
    have hnot : ¬ (5 < 2 ∧ ENNReal.ofReal (pCrit 5 2) < 2) := by omega
    rw [ite_eq_right hnot, Set.union_empty]
    rintro ⟨_, hge, _⟩
    have ha_pos : 0 < bandInner 2 5 ^ 2 :=
      sq_pos_of_pos ((bandInner_pos_iff 2 5).mpr (by decide))
    simp only [Complex.zero_re] at hge
    linarith
  exact ⟨h0P, h0M, fun heq ↦ h0M (heq ▸ h0P)⟩

/-- Counterexample refuting the `D_p` resolvent claim (`L2579–2612`) on both
`semiHomogeneousTree 2 5` (`q_- = 5 > 3`) and `semiHomogeneousTree 2 3` (`q_- = 3`): in both cases
`pCrit q_+ q_- < 2`, and `-1 / q_- ∈ spectrum ℂ (halvedLaplacianPlusCLM h 2)`. -/
theorem erratum_D_p_resolvent_source :
    let h₂₅ := isSemiHomogeneousTree_two_five;
    let h₂₃ := isSemiHomogeneousTree_semiHomogeneousTree 2 3;
    -((5 : ℂ)⁻¹) ∈ spectrum ℂ (halvedLaplacianPlusCLM h₂₅ 2) ∧
      -((3 : ℂ)⁻¹) ∈ spectrum ℂ (halvedLaplacianPlusCLM h₂₃ 2) := by
  have h25 : ENNReal.ofReal (pCrit 2 5) < (2 : ℝ≥0∞) := by
    have hlt : pCrit 2 5 < 2 := by
      rw [pCrit_eq_one_add (by decide) (by decide)]
      have hlog := Real.log_lt_log (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) < 5)
      linarith [(div_lt_one (Real.log_pos (by norm_num : (1 : ℝ) < 5))).mpr hlog]
    simpa using (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 2)).mpr hlt
  have h23 : ENNReal.ofReal (pCrit 2 3) < (2 : ℝ≥0∞) := by
    have hlt : pCrit 2 3 < 2 := by
      rw [pCrit_eq_one_add (by decide) (by decide)]
      have hlog := Real.log_lt_log (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) < 3)
      linarith [(div_lt_one (Real.log_pos (by norm_num : (1 : ℝ) < 3))).mpr hlog]
    simpa using (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 2)).mpr hlt
  exact ⟨neg_inv_qMinus_mem_spectrum_halvedLaplacianPlusCLM isSemiHomogeneousTree_two_five
      (by decide) (by decide) (by decide) h25,
    neg_inv_qMinus_mem_spectrum_halvedLaplacianPlusCLM
      (isSemiHomogeneousTree_semiHomogeneousTree 2 3) (by decide) (by decide) (by decide) h23⟩

/-! ### 8. Spectra of `μ_1^2` and `μ_1`, and Ellipse Non-Equality (`L2657–2887`) -/

/-- Counterexample refuting `prop:spectrum_of_M1^2` (`L2657–2660`) on `semiHomogeneousTree 2 5`:
- at `p = 2`, `(7/18 : ℂ) ∈ spectrum ℂ (laplacianSqPlusCLM h 2)` and
  `(0 : ℂ) ∈ spectrum ℂ (laplacianSqPlusCLM h 2)`, yet the source endpoints with spurious `q_-`
  denominator satisfy `0 < η_src - α_src < η_src + α_src < 7/18`;
- at `p = 4`, the source semi-axis `β_src` is strictly negative (`10^{1/2} - 10^{3/2} < 0`). -/
theorem erratum_spectrum_M1_sq_source :
    let h := isSemiHomogeneousTree_two_five
    let etaSrc : ℝ := ((2 : ℝ) + 5) / ((2 + 1) * (5 + 1) * 5)
    let alphaSrc2 : ℝ := (qmean 2 5 ^ (1 : ℝ) + qmean 2 5 ^ (1 : ℝ)) / ((2 + 1) * (5 + 1) * 5)
    let betaSrc4 : ℝ :=
      (qmean 2 5 ^ (1 / 2 : ℝ) - qmean 2 5 ^ (3 / 2 : ℝ)) / ((2 + 1) * (5 + 1) * 5)
    ((7 / 18 : ℝ) : ℂ) ∈ spectrum ℂ (laplacianSqPlusCLM h 2) ∧
      (0 : ℂ) ∈ spectrum ℂ (laplacianSqPlusCLM h 2) ∧
      etaSrc + alphaSrc2 < 7 / 18 ∧
      0 < etaSrc - alphaSrc2 ∧
      betaSrc4 < 0 := by
  let h := isSemiHomogeneousTree_two_five
  have h10_lt : Real.sqrt 10 < 13 / 4 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h718_mem : ((7 / 18 : ℝ) : ℂ) ∈ spectrum ℂ (laplacianSqPlusCLM h 2) := by
    rw [spectrum_laplacianSqPlusCLM_eq h (by decide) (by decide) 2,
      sigmaEllipse_two_eq (by decide) (by decide)]
    left
    have ha_sq : bandInner 2 5 ^ 2 = (7 - 2 * Real.sqrt 10) / 18 := by
      rw [bandInner_sq, sub_sq, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num),
        mul_assoc (2 : ℝ), ← Real.sqrt_mul (by norm_num)]
      norm_num; ring
    have hb_sq : bandOuter 2 5 ^ 2 = (7 + 2 * Real.sqrt 10) / 18 := by
      rw [bandOuter_sq, add_sq, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num),
        mul_assoc (2 : ℝ), ← Real.sqrt_mul (by norm_num)]
      norm_num; ring
    have h10_pos : 0 ≤ Real.sqrt 10 := by positivity
    simp only [Set.mem_ofPred_eq, Complex.ofReal_im, Complex.ofReal_re, Set.mem_Icc, true_and]
    rw [ha_sq, hb_sq]; constructor <;> linarith
  have hsum_lt : ((2 : ℝ) + 5) / ((2 + 1) * (5 + 1) * 5) +
      (qmean 2 5 ^ (1 : ℝ) + qmean 2 5 ^ (1 : ℝ)) / ((2 + 1) * (5 + 1) * 5) < 7 / 18 := by
    rw [Real.rpow_one, qmean_def]; norm_num at *; linarith
  have hdiff_pos : 0 < ((2 : ℝ) + 5) / ((2 + 1) * (5 + 1) * 5) -
      (qmean 2 5 ^ (1 : ℝ) + qmean 2 5 ^ (1 : ℝ)) / ((2 + 1) * (5 + 1) * 5) := by
    rw [Real.rpow_one, qmean_def]; norm_num at *; linarith
  have hbeta4_neg : (qmean 2 5 ^ (1 / 2 : ℝ) - qmean 2 5 ^ (3 / 2 : ℝ)) /
      ((2 + 1) * (5 + 1) * 5) < 0 := by
    have hqm1 : 1 < qmean 2 5 := by
      rw [qmean_def]; exact Real.lt_sqrt_of_sq_lt (by norm_num)
    have hpow_lt : qmean 2 5 ^ (1 / 2 : ℝ) < qmean 2 5 ^ (3 / 2 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt hqm1 (by norm_num)
    exact div_neg_of_neg_of_pos (sub_neg.mpr hpow_lt) (by norm_num)
  exact ⟨h718_mem, erratum_spectrum_sq_plus_eq_minus_source.1, hsum_lt, hdiff_pos, hbeta4_neg⟩

/-- Counterexample refuting `theo:the_spectrum_of_M1` (`L2759–2761`):
- for `p = 4` (`p' = 4/3`) on `semiHomogeneousTree 2 5`,
  `(bandOuter 2 5 : ℂ) ∈ spectrum ℂ (laplacianCLM h 4)`, yet
  `¬ Memℓp (sphericalFunc h (bandOuter 2 5)) (4 / 3)`;
- for `p = 2` on `semiHomogeneousTree 5 2`, `(0 : ℂ) ∈ spectrum ℂ (laplacianCLM h₅₂ 2)`, yet
  `0 ∉ [-b, -a] ∪ [a, b]` and `¬ Memℓp (sphericalFunc h₅₂ 0) q` for every `q ≤ 2`. -/
theorem erratum_spectrum_M1_ell_p_prime_source :
    let h₂₅ := isSemiHomogeneousTree_two_five
    let h₅₂ := isSemiHomogeneousTree_semiHomogeneousTree 5 2
    ((∀ [Fact ((1 : ℝ≥0∞) ≤ 4)], (bandOuter 2 5 : ℂ) ∈ spectrum ℂ (laplacianCLM h₂₅ 4)) ∧
      ¬ Memℓp (sphericalFunc h₂₅ (bandOuter 2 5)) (4 / 3)) ∧
      ((0 : ℂ) ∈ spectrum ℂ (laplacianCLM h₅₂ 2) ∧
        ¬ (|((0 : ℂ)).re| ∈ Set.Icc (bandInner 5 2) (bandOuter 5 2)) ∧
        ∀ q : ℝ≥0∞, q ≤ 2 → ¬ Memℓp (sphericalFunc h₅₂ 0) q) := by
  let h₂₅ := isSemiHomogeneousTree_two_five
  let h₅₂ := isSemiHomogeneousTree_semiHomogeneousTree 5 2
  have hb_spec : ∀ [Fact ((1 : ℝ≥0∞) ≤ 4)],
      (bandOuter 2 5 : ℂ) ∈ spectrum ℂ (laplacianCLM h₂₅ 4) := by
    intro _
    rw [spectrum_laplacianCLM_eq h₂₅ (by decide) (by decide) 4]
    left; change (bandOuter 2 5 : ℂ) ^ 2 ∈ sigmaEllipse 2 5 4
    rw [sq_mem_sigmaEllipse_iff_norm_hitProdB (by decide) (by decide)]
    have hB1 : hitProdB 2 5 (bandOuter 2 5) = 1 :=
      (hitProdB_eq_one_iff (by decide) (by decide)).mpr (Or.inl rfl)
    rw [hB1, norm_one]
    have hqm1 : 1 ≤ qmean 2 5 := by
      rw [qmean_def, Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    exact Real.rpow_le_one_of_one_le_of_nonpos hqm1 (neg_nonpos.mpr (tauExp_nonneg 4))
  have hb_not_lp : ¬ Memℓp (sphericalFunc h₂₅ (bandOuter 2 5)) (4 / 3) := by
    intro hmem
    have hb_ne : (bandOuter 2 5 : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (bandOuter_pos (Or.inl (by decide))).ne'
    have h43 : (4 / 3 : ℝ≥0∞) ≤ 2 := by
      rw [show (4 / 3 : ℝ≥0∞) = ENNReal.ofReal (4 / 3) by
          rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat],
        ← ENNReal.ofReal_ofNat 2]
      exact ENNReal.ofReal_le_ofReal (by norm_num)
    exact sphericalFunc_not_memℓp_two_of_ne_zero h₂₅ (by decide) (by decide) hb_ne
      (hmem.of_exponent_ge h43)
  have h0_spec52 : (0 : ℂ) ∈ spectrum ℂ (laplacianCLM h₅₂ 2) := by
    rw [spectrum_laplacianCLM_eq h₅₂ (by decide) (by decide) 2]; exact Or.inr rfl
  have h0_not_band : ¬ (|((0 : ℂ)).re| ∈ Set.Icc (bandInner 5 2) (bandOuter 5 2)) := by
    simp only [Complex.zero_re, abs_zero, Set.mem_Icc, not_and]
    intro hle; exact absurd hle (not_le_of_gt ((bandInner_pos_iff 5 2).mpr (by decide)))
  have h0_not_lp : ∀ q : ℝ≥0∞, q ≤ 2 → ¬ Memℓp (sphericalFunc h₅₂ 0) q := fun q hq hmem ↦
    erratum_memℓp_two_zero_spherical_direction.2.2 (hmem.of_exponent_ge hq)
  exact ⟨⟨hb_spec, hb_not_lp⟩, ⟨h0_spec52, h0_not_band, h0_not_lp⟩⟩

/-- Counterexamples refuting `L2878` and `L2887` in the proof of `prop:ellipses_and_their_squares`:
- at `a = 2, b = 1, θ = 0`, `(a cos θ + i b sin θ)^2 = 4 ≠ 11/2 = (a^2 + b^2)/2 cos(2θ) +
  i a b sin(2θ) + (a^2 - b^2)` (missing factor `1/2` on `a^2 - b^2`);
- on `(2, 5)` at `p = 2`, `α^2 - η^2 - β^2 = -1/36 ≠ 9 = (2 - 5)^2`. -/
theorem erratum_centeredEllipse_sq_and_eccentricity_source :
    ((⟨2 * Real.cos 0, 1 * Real.sin 0⟩ : ℂ)) ^ 2 = (4 : ℂ) ∧
      ((⟨((2 ^ 2 + 1 ^ 2) / 2) * Real.cos (2 * 0) + (2 ^ 2 - 1 ^ 2),
          (2 * 1) * Real.sin (2 * 0)⟩ : ℂ)) = (11 / 2 : ℂ) ∧
      ((⟨2 * Real.cos 0, 1 * Real.sin 0⟩ : ℂ)) ^ 2 ≠
        ⟨((2 ^ 2 + 1 ^ 2) / 2) * Real.cos (2 * 0) + (2 ^ 2 - 1 ^ 2),
          (2 * 1) * Real.sin (2 * 0)⟩ ∧
      sigmaSemiMajor 2 5 2 ^ 2 - sigmaCenter 2 5 ^ 2 - sigmaSemiMinor 2 5 2 ^ 2 = -1 / 36 ∧
      ((2 : ℝ) - 5) ^ 2 = 9 ∧
      sigmaSemiMajor 2 5 2 ^ 2 - sigmaCenter 2 5 ^ 2 - sigmaSemiMinor 2 5 2 ^ 2 ≠
        ((2 : ℝ) - 5) ^ 2 := by
  have h1 : ((⟨2 * Real.cos 0, 1 * Real.sin 0⟩ : ℂ)) ^ 2 = (4 : ℂ) := by
    rw [centeredEllipse_sq_param 2 1 0]
    apply Complex.ext <;> simp; norm_num
  have h2 : ((⟨((2 ^ 2 + 1 ^ 2) / 2) * Real.cos (2 * 0) + (2 ^ 2 - 1 ^ 2),
      (2 * 1) * Real.sin (2 * 0)⟩ : ℂ)) = (11 / 2 : ℂ) := by
    apply Complex.ext <;> simp; norm_num
  have h3 : sigmaSemiMajor 2 5 2 ^ 2 - sigmaCenter 2 5 ^ 2 - sigmaSemiMinor 2 5 2 ^ 2 =
      -1 / 36 := by
    rw [sigmaSemiMajor_sq_sub_center_sq_sub_minor_sq 2 5 2 (by decide) (by decide)]
    norm_num
  have h4 : ((2 : ℝ) - 5) ^ 2 = 9 := by norm_num
  refine ⟨h1, h2, ?_, h3, h4, ?_⟩
  · rw [h1, h2]; norm_num
  · rw [h3, h4]; norm_num

end Papers.arxiv_2208_00910
