module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mateusz Krukowski, "Integral transforms characterized by convolution", arXiv:2208.09654 (v1),
https://arxiv.org/abs/2208.09654. Original paper copyright (c) 2022 Mateusz Krukowski, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import PaperLib.Analysis.Fourier.PontryaginTopology
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Papers.arxiv_2208_09654.Fourier
public import TauCeti.MeasureTheory.Function.Lp.LinftyAlgebra

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Measure-Theoretic $L^\infty$ Characterization of the Fourier Transform

This module formalizes the measure-theoretic $L^\infty(\widehat{G}, \nu)$ companion to the
convolution characterization of the Fourier transform on locally compact abelian groups with a
separable regular Haar measure $\mu$ (in particular covering Jaming's cases
$G = \mathbb{R}, S^1, \mathbb{Z}, \mathbb{Z}_n$).

## Main declarations

* `Papers.arxiv_2208_09654.lcaFourierTransformMeasLpTop`: the $L^1$ Fourier transform bundled as
  a continuous $\mathbb{C}$-linear contraction `Lp ℂ 1 μ →L[ℂ] Lp ℂ ∞ ν`, together with its
  almost-everywhere evaluation and convolution properties.
* `Papers.arxiv_2208_09654.characterization_of_fourierTransform_lpTop`: every bounded
  $\mathbb{C}$-linear operator `T : Lp ℂ 1 μ →L[ℂ] Lp ℂ ∞ ν` satisfying
  `T (fourierConv μ f g) = T f * T g` factors almost everywhere through
  `lcaFourierEvalWithZero μ` along a map
  `θ : PontryaginDual (Multiplicative G) → WithZero (PontryaginDual (Multiplicative G))`.
* `Papers.arxiv_2208_09654.ae_eq_of_forall_ae_eq_lcaFourierEvalWithZero`: almost-everywhere
  uniqueness of the representing map `θ`.
* `Papers.arxiv_2208_09654.ae_eq_zero_restrict_iff_of_lcaFourierEvalWithZero`:
  equivalence between `(ν.restrict s)`-almost-everywhere vanishing of `θ` and
  `(ν.restrict s)`-almost-everywhere vanishing of `T f` for all `f : Lp ℂ 1 μ`.
* `Papers.arxiv_2208_09654.exists_theta_real_lcaFourierTransform_lpTop`: concrete intended-domain
  non-vacuity witness on $\mathbb{R}$ equipped with Lebesgue measure and the pushforward measure of
  Lebesgue measure along `PontryaginDual.realExpChar`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2208.09654v1`, Section 2, lines 147–164), providing the
measure-theoretic
`Lp ℂ ∞ ν` counterpart to `Papers.arxiv_2208_09654.characterization_of_fourierTransform`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2208_09654

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal

section MeasurableLpTop

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [MeasurableSpace G] [BorelSpace G]

private lemma memLp_lcaFourierEval (μ : Measure G) [μ.InnerRegularCompactLTTop]
    [MeasurableSpace (PontryaginDual (Multiplicative G))]
    [OpensMeasurableSpace (PontryaginDual (Multiplicative G))]
    (ν : Measure (PontryaginDual (Multiplicative G))) (f : Lp ℂ 1 μ) :
    MemLp (lcaFourierEval μ f) ∞ ν :=
  memLp_top_of_bound (continuous_lcaFourierEval μ f).aestronglyMeasurable ‖f‖
    (.of_forall fun χ ↦ norm_lcaFourierEval_le μ f χ)

/-- The $L^1$ Fourier transform bundled as a continuous $\mathbb{C}$-linear contraction into the
measure-theoretic Banach algebra `Lp ℂ ∞ ν` for any measure `ν` on
`PontryaginDual (Multiplicative G)` with `OpensMeasurableSpace`. -/
def lcaFourierTransformMeasLpTop (μ : Measure G) [μ.InnerRegularCompactLTTop]
    [MeasurableSpace (PontryaginDual (Multiplicative G))]
    [OpensMeasurableSpace (PontryaginDual (Multiplicative G))]
    (ν : Measure (PontryaginDual (Multiplicative G))) :
    Lp ℂ 1 μ →L[ℂ] Lp ℂ ∞ ν :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (memLp_lcaFourierEval μ ν f).toLp (lcaFourierEval μ f)
      map_add' := fun f g ↦ by
        refine Lp.ext ?_
        filter_upwards [MemLp.coeFn_toLp (memLp_lcaFourierEval μ ν (f + g)),
          MemLp.coeFn_toLp (memLp_lcaFourierEval μ ν f),
          MemLp.coeFn_toLp (memLp_lcaFourierEval μ ν g),
          Lp.coeFn_add ((memLp_lcaFourierEval μ ν f).toLp (lcaFourierEval μ f))
            ((memLp_lcaFourierEval μ ν g).toLp (lcaFourierEval μ g))] with χ hfg hf hg hadd
        rw [hfg, hadd, Pi.add_apply, hf, hg, lcaFourierEval_add]
      map_smul' := fun c f ↦ by
        refine Lp.ext ?_
        filter_upwards [MemLp.coeFn_toLp (memLp_lcaFourierEval μ ν (c • f)),
          MemLp.coeFn_toLp (memLp_lcaFourierEval μ ν f),
          Lp.coeFn_smul c ((memLp_lcaFourierEval μ ν f).toLp (lcaFourierEval μ f))] with
          χ hcf hf hsmul
        rw [hcf, RingHom.id_apply, hsmul, Pi.smul_apply, hf, smul_eq_mul, lcaFourierEval_smul] }
    1 fun f ↦ by
      change ‖(memLp_lcaFourierEval μ ν f).toLp (lcaFourierEval μ f)‖ ≤ 1 * ‖f‖
      rw [one_mul, Lp.norm_toLp,
        eLpNorm_exponent_top (continuous_lcaFourierEval μ f).aestronglyMeasurable]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
        (eLpNormEssSup_le_of_ae_bound (.of_forall fun χ ↦ norm_lcaFourierEval_le μ f χ))).trans_eq
        (ENNReal.toReal_ofReal (norm_nonneg f))

/-- Almost-everywhere evaluation formula for `lcaFourierTransformMeasLpTop`. -/
theorem lcaFourierTransformMeasLpTop_ae_eq (μ : Measure G) [μ.InnerRegularCompactLTTop]
    [MeasurableSpace (PontryaginDual (Multiplicative G))]
    [OpensMeasurableSpace (PontryaginDual (Multiplicative G))]
    (ν : Measure (PontryaginDual (Multiplicative G))) (f : Lp ℂ 1 μ) :
    (lcaFourierTransformMeasLpTop μ ν f : PontryaginDual (Multiplicative G) → ℂ) =ᵐ[ν]
      lcaFourierEval μ f :=
  MemLp.coeFn_toLp (memLp_lcaFourierEval μ ν f)

/-- Fourier convolution property in measure-theoretic `Lp ℂ ∞ ν`. -/
theorem lcaFourierTransformMeasLpTop_fourierConv [LocallyCompactSpace G] (μ : Measure G)
    [μ.IsAddHaarMeasure] [μ.Regular]
    [MeasurableSpace (PontryaginDual (Multiplicative G))]
    [OpensMeasurableSpace (PontryaginDual (Multiplicative G))]
    (ν : Measure (PontryaginDual (Multiplicative G))) (f g : Lp ℂ 1 μ) :
    lcaFourierTransformMeasLpTop μ ν (fourierConv μ f g) =
      lcaFourierTransformMeasLpTop μ ν f * lcaFourierTransformMeasLpTop μ ν g := by
  refine Lp.ext ?_
  filter_upwards [lcaFourierTransformMeasLpTop_ae_eq μ ν (fourierConv μ f g),
    lcaFourierTransformMeasLpTop_ae_eq μ ν f, lcaFourierTransformMeasLpTop_ae_eq μ ν g,
    Lp.coeFn_mul (lcaFourierTransformMeasLpTop μ ν f) (lcaFourierTransformMeasLpTop μ ν g)] with
    χ hfg hf hg hmul
  rw [hfg, hmul, Pi.mul_apply, hf, hg, lcaFourierEval_fourierConv]

end MeasurableLpTop

section CharacterizationLpTop

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]

private lemma exists_countable_dense_fourierSubalgebra
    (μ : Measure G) [μ.IsAddHaarMeasure] [μ.Regular] [IsSeparable μ] :
    ∃ A : Set (Lp ℂ 1 μ), A.Countable ∧ Dense A ∧
      (∀ u ∈ A, ∀ v ∈ A, u + v ∈ A) ∧
      (∀ q₁ q₂ : ℚ, ∀ u ∈ A, ((q₁ : ℂ) + (q₂ : ℂ) * Complex.I) • u ∈ A) ∧
      (∀ u ∈ A, ∀ v ∈ A, fourierConv μ u v ∈ A) := by
  let _ : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.one_ne_top⟩
  obtain ⟨D₀, hD₀_count, hD₀_dense⟩ := TopologicalSpace.exists_countable_dense (Lp ℂ 1 μ)
  let step : Set (Lp ℂ 1 μ) → Set (Lp ℂ 1 μ) := fun S ↦
    S ∪ Set.image2 (· + ·) S S ∪
      (⋃ q : ℚ × ℚ, (fun u ↦ ((q.1 : ℂ) + (q.2 : ℂ) * Complex.I) • u) '' S) ∪
      Set.image2 (fun u v ↦ fourierConv μ u v) S S
  let level : ℕ → Set (Lp ℂ 1 μ) := Nat.rec (D₀ ∪ {0}) (fun _ S ↦ step S)
  have hlevel_count (n : ℕ) : (level n).Countable := by
    induction n with
    | zero => exact hD₀_count.union (Set.countable_singleton 0)
    | succ n ih =>
      exact ((ih.union (ih.image2 ih _)).union
        (Set.countable_iUnion fun _ ↦ ih.image _)).union (ih.image2 ih _)
  have hlevel_mono {m n : ℕ} (hmn : m ≤ n) : level m ⊆ level n := by
    induction hmn with
    | refl => exact Subset.rfl
    | @step k _ ih => intro x hx; exact Or.inl (Or.inl (Or.inl (ih hx)))
  refine ⟨⋃ n : ℕ, level n, Set.countable_iUnion hlevel_count,
    hD₀_dense.mono (fun x hx ↦ Set.mem_iUnion.mpr ⟨0, Or.inl hx⟩), ?_, ?_, ?_⟩
  · rintro u hu v hv
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hu
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hv
    exact Set.mem_iUnion.mpr ⟨max m n + 1, Or.inl (Or.inl (Or.inr (Set.mem_image2_of_mem
      (hlevel_mono (le_max_left m n) hm) (hlevel_mono (le_max_right m n) hn))))⟩
  · rintro q₁ q₂ u hu
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hu
    exact Set.mem_iUnion.mpr
      ⟨n + 1, Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨(q₁, q₂), u, hn, rfl⟩))⟩
  · rintro u hu v hv
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hu
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hv
    exact Set.mem_iUnion.mpr ⟨max m n + 1, Or.inr (Set.mem_image2_of_mem
      (hlevel_mono (le_max_left m n) hm) (hlevel_mono (le_max_right m n) hn))⟩

private lemma extend_dense_rat_fourierSubalgebra_clm
    (μ : Measure G) [μ.IsAddHaarMeasure] [μ.Regular]
    {A : Set (Lp ℂ 1 μ)} (hA_dense : Dense A)
    (hA_add : ∀ u ∈ A, ∀ v ∈ A, u + v ∈ A)
    (hA_smul : ∀ q₁ q₂ : ℚ, ∀ u ∈ A, ((q₁ : ℂ) + (q₂ : ℂ) * Complex.I) • u ∈ A)
    (hA_conv : ∀ u ∈ A, ∀ v ∈ A, fourierConv μ u v ∈ A)
    {C : ℝ} (hC : 0 ≤ C) (f₀ : Lp ℂ 1 μ → ℂ) (hnorm : ∀ u ∈ A, ‖f₀ u‖ ≤ C * ‖u‖)
    (hadd : ∀ u ∈ A, ∀ v ∈ A, f₀ (u + v) = f₀ u + f₀ v)
    (hsmul : ∀ q₁ q₂ : ℚ, ∀ u ∈ A,
      f₀ (((q₁ : ℂ) + (q₂ : ℂ) * Complex.I) • u) = ((q₁ : ℂ) + (q₂ : ℂ) * Complex.I) * f₀ u)
    (hmul : ∀ u ∈ A, ∀ v ∈ A, f₀ (fourierConv μ u v) = f₀ u * f₀ v) :
    ∃ Λ : Lp ℂ 1 μ →L[ℂ] ℂ,
      (∀ u ∈ A, Λ u = f₀ u) ∧ (∀ f g : Lp ℂ 1 μ, Λ (fourierConv μ f g) = Λ f * Λ g) := by
  have hA_neg {u : Lp ℂ 1 μ} (hu : u ∈ A) : -u ∈ A := by
    simpa only [Rat.cast_neg, Rat.cast_one, Rat.cast_zero, zero_mul, add_zero, neg_smul,
      one_smul] using hA_smul (-1) 0 u hu
  have hf₀_neg {u : Lp ℂ 1 μ} (hu : u ∈ A) : f₀ (-u) = -f₀ u := by
    simpa only [Rat.cast_neg, Rat.cast_one, Rat.cast_zero, zero_mul, add_zero, neg_smul,
      one_smul, neg_mul, one_mul] using hsmul (-1) 0 u hu
  let g₀ : A → ℂ := fun u ↦ f₀ u.1
  let Cnn : ℝ≥0 := ⟨C, hC⟩
  have hg₀_lip : LipschitzWith Cnn g₀ := LipschitzWith.of_dist_le_mul fun u v ↦ by
    rw [dist_eq_norm, Subtype.dist_eq, dist_eq_norm]
    have hsub_eq : g₀ u - g₀ v = f₀ (u.1 - v.1) := by
      change f₀ u.1 - f₀ v.1 = f₀ (u.1 - v.1)
      rw [sub_eq_add_neg, sub_eq_add_neg u.1, hadd u.1 u.2 (-v.1) (hA_neg v.2), hf₀_neg v.2]
    rw [hsub_eq]
    exact hnorm (u.1 - v.1)
      (by rw [sub_eq_add_neg]; exact hA_add u.1 u.2 (-v.1) (hA_neg v.2))
  let Λfun : Lp ℂ 1 μ → ℂ := hA_dense.extend g₀
  have hΛ_cont : Continuous Λfun :=
    (hA_dense.uniformContinuous_extend hg₀_lip.uniformContinuous).continuous
  have hΛ_eq_on : ∀ u ∈ A, Λfun u = f₀ u := fun u hu ↦
    hA_dense.extend_of_ind hg₀_lip.uniformContinuous ⟨u, hu⟩
  have hΛ_add : ∀ x y : Lp ℂ 1 μ, Λfun (x + y) = Λfun x + Λfun y := fun x y ↦
    congrFun (Continuous.ext_on (hA_dense.prod hA_dense) (hΛ_cont.comp continuous_add)
      ((hΛ_cont.comp continuous_fst).add (hΛ_cont.comp continuous_snd)) fun p ⟨hp1, hp2⟩ ↦ by
        simp only [Function.comp_apply, Pi.add_apply, hΛ_eq_on _ (hA_add p.1 hp1 p.2 hp2),
          hΛ_eq_on _ hp1, hΛ_eq_on _ hp2, hadd p.1 hp1 p.2 hp2]) (x, y)
  have hRatC_dense : Dense {c : ℂ | ∃ q₁ q₂ : ℚ, c = (q₁ : ℂ) + (q₂ : ℂ) * Complex.I} :=
    (Complex.equivRealProdCLM.symm.toHomeomorph.surjective.denseRange.comp
      (Rat.denseRange_cast.prodMap Rat.denseRange_cast)
      Complex.equivRealProdCLM.symm.continuous).mono (by
        rintro _ ⟨q, rfl⟩
        exact ⟨q.1, q.2, by simp [Complex.equivRealProdCLM_symm_apply]⟩)
  have hΛ_smul : ∀ (c : ℂ) (x : Lp ℂ 1 μ), Λfun (c • x) = c * Λfun x := fun c x ↦
    congrFun (Continuous.ext_on (hRatC_dense.prod hA_dense) (hΛ_cont.comp continuous_smul)
      (continuous_fst.mul (hΛ_cont.comp continuous_snd)) fun p ⟨⟨q₁, q₂, hq⟩, hu⟩ ↦ by
        simp only [Function.comp_apply, Pi.mul_apply]
        rw [hq, hΛ_eq_on _ (hA_smul q₁ q₂ p.2 hu), hΛ_eq_on _ hu, hsmul q₁ q₂ p.2 hu]) (c, x)
  have hΛ_norm : ∀ x : Lp ℂ 1 μ, ‖Λfun x‖ ≤ C * ‖x‖ := fun x ↦
    closure_minimal
      (fun u hu ↦ by simp only [Set.mem_ofPred_eq, hΛ_eq_on u hu]; exact hnorm u hu)
      (isClosed_le hΛ_cont.norm (continuous_const.mul continuous_norm))
      (hA_dense.closure_eq.symm ▸ Set.mem_univ x)
  let Λ : Lp ℂ 1 μ →L[ℂ] ℂ := LinearMap.mkContinuous
    { toFun := Λfun, map_add' := hΛ_add
      map_smul' := fun c x ↦ by simpa only [RingHom.id_apply, smul_eq_mul] using hΛ_smul c x }
    C hΛ_norm
  refine ⟨Λ, hΛ_eq_on, fun f g ↦ congrFun (Continuous.ext_on (hA_dense.prod hA_dense)
    (Λ.continuous.comp (fourierConv μ).continuous₂)
    ((Λ.continuous.comp continuous_fst).mul (Λ.continuous.comp continuous_snd))
    fun p ⟨hp1, hp2⟩ ↦ by
      change Λ (fourierConv μ p.1 p.2) = Λ p.1 * Λ p.2
      dsimp only [Λ, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
      rw [hΛ_eq_on _ (hA_conv p.1 hp1 p.2 hp2), hΛ_eq_on _ hp1, hΛ_eq_on _ hp2,
        hmul p.1 hp1 p.2 hp2]) (f, g)⟩

/-- **Characterization of the Fourier transform via convolution (measure-theoretic `L∞` codomain)**:
for any locally compact abelian group `G` with a separable regular Haar measure `μ` and any measure
`ν` on `PontryaginDual (Multiplicative G)`, every bounded $\mathbb{C}$-linear operator
`T : Lp ℂ 1 μ →L[ℂ] Lp ℂ ∞ ν` satisfying `T (fourierConv μ f g) = T f * T g` admits a map
`θ : PontryaginDual (Multiplicative G) → WithZero (PontryaginDual (Multiplicative G))` such that
for every `f : Lp ℂ 1 μ`, `T f φ = lcaFourierEvalWithZero μ f (θ φ)` for `ν`-a.e. `φ`. -/
theorem characterization_of_fourierTransform_lpTop
    (μ : Measure G) [μ.IsAddHaarMeasure] [μ.Regular] [IsSeparable μ]
    [MeasurableSpace (PontryaginDual (Multiplicative G))]
    (ν : Measure (PontryaginDual (Multiplicative G)))
    (T : Lp ℂ 1 μ →L[ℂ] Lp ℂ ∞ ν)
    (hconv : ∀ f g : Lp ℂ 1 μ, T (fourierConv μ f g) = T f * T g) :
    ∃ θ : PontryaginDual (Multiplicative G) → WithZero (PontryaginDual (Multiplicative G)),
      ∀ f : Lp ℂ 1 μ, ∀ᵐ φ ∂ν, T f φ = lcaFourierEvalWithZero μ f (θ φ) := by
  obtain ⟨A, hA_count, hA_dense, hA_add, hA_smul, hA_conv⟩ :=
    exists_countable_dense_fourierSubalgebra μ
  have h_norm : ∀ᵐ φ ∂ν, ∀ u ∈ A, ‖T u φ‖ ≤ ‖T‖ * ‖u‖ :=
    (ae_ball_iff hA_count).mpr fun u _ ↦
      (Lp.ae_norm_le_norm_top (T u)).mono fun φ hφ ↦ hφ.trans (T.le_opNorm u)
  have h_add : ∀ᵐ φ ∂ν, ∀ u ∈ A, ∀ v ∈ A, T (u + v) φ = T u φ + T v φ :=
    (ae_ball_iff hA_count).mpr fun u _ ↦ (ae_ball_iff hA_count).mpr fun v _ ↦ by
      rw [map_add]; exact Lp.coeFn_add (T u) (T v)
  have h_smul : ∀ᵐ φ ∂ν, ∀ q₁ q₂ : ℚ, ∀ u ∈ A,
      T (((q₁ : ℂ) + (q₂ : ℂ) * Complex.I) • u) φ =
        ((q₁ : ℂ) + (q₂ : ℂ) * Complex.I) * T u φ :=
    ae_all_iff.mpr fun q₁ ↦ ae_all_iff.mpr fun q₂ ↦ (ae_ball_iff hA_count).mpr fun u _ ↦ by
      rw [map_smul]; exact Lp.coeFn_smul ((q₁ : ℂ) + (q₂ : ℂ) * Complex.I) (T u)
  have h_conv : ∀ᵐ φ ∂ν, ∀ u ∈ A, ∀ v ∈ A, T (fourierConv μ u v) φ = T u φ * T v φ :=
    (ae_ball_iff hA_count).mpr fun u _ ↦ (ae_ball_iff hA_count).mpr fun v _ ↦ by
      rw [hconv u v]; exact Lp.coeFn_mul (T u) (T v)
  have hE := h_norm.and (h_add.and (h_smul.and h_conv))
  classical
  have h_ext (φ : PontryaginDual (Multiplicative G))
      (hφ : (∀ u ∈ A, ‖T u φ‖ ≤ ‖T‖ * ‖u‖) ∧
        (∀ u ∈ A, ∀ v ∈ A, T (u + v) φ = T u φ + T v φ) ∧
        (∀ q₁ q₂ : ℚ, ∀ u ∈ A,
          T (((q₁ : ℂ) + (q₂ : ℂ) * Complex.I) • u) φ =
            ((q₁ : ℂ) + (q₂ : ℂ) * Complex.I) * T u φ) ∧
        (∀ u ∈ A, ∀ v ∈ A, T (fourierConv μ u v) φ = T u φ * T v φ)) :=
    extend_dense_rat_fourierSubalgebra_clm μ hA_dense hA_add hA_smul hA_conv (norm_nonneg T)
      (fun u ↦ T u φ) hφ.1 hφ.2.1 hφ.2.2.1 hφ.2.2.2
  let θ : PontryaginDual (Multiplicative G) → WithZero (PontryaginDual (Multiplicative G)) :=
    fun φ ↦
      if hφ : (∀ u ∈ A, ‖T u φ‖ ≤ ‖T‖ * ‖u‖) ∧
          (∀ u ∈ A, ∀ v ∈ A, T (u + v) φ = T u φ + T v φ) ∧
          (∀ q₁ q₂ : ℚ, ∀ u ∈ A,
            T (((q₁ : ℂ) + (q₂ : ℂ) * Complex.I) • u) φ =
              ((q₁ : ℂ) + (q₂ : ℂ) * Complex.I) * T u φ) ∧
          (∀ u ∈ A, ∀ v ∈ A, T (fourierConv μ u v) φ = T u φ * T v φ)
      then
        let Λ := Classical.choose (h_ext φ hφ)
        if hne : Λ = 0 then 0
        else WithZero.coe (Classical.choose
          (exists_char_of_fourierConv_hom μ Λ hne (Classical.choose_spec (h_ext φ hφ)).2))
      else 0
  refine ⟨θ, fun f ↦ ?_⟩
  have hstep (n : ℕ) : ∃ u ∈ A, dist u f < 1 / ((n : ℝ) + 1) := by
    obtain ⟨u, hu, hdist⟩ := Metric.mem_closure_iff.mp (hA_dense.closure_eq.symm ▸ Set.mem_univ f)
      (1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨u, hu, (dist_comm u f).trans_lt hdist⟩
  choose u hu_mem hdist using hstep
  have hu_lim : Tendsto u atTop (𝓝 f) := tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ (hdist n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat)
  have h_ae_diff : ∀ᵐ φ ∂ν, ∀ n : ℕ, ‖T (u n) φ - T f φ‖ ≤ ‖T (u n) - T f‖ :=
    ae_all_iff.mpr fun n ↦ by
      filter_upwards [Lp.coeFn_sub (T (u n)) (T f), Lp.ae_norm_le_norm_top (T (u n) - T f)] with
        φ hsub hle
      simpa only [hsub, Pi.sub_apply] using hle
  filter_upwards [hE, h_ae_diff] with φ hφ hdiff
  have hT_lim : Tendsto (fun n ↦ T (u n) φ) atTop (𝓝 (T f φ)) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) hdiff
      (by simpa only [Function.comp_apply, sub_self, norm_zero] using
        (((T.continuous.tendsto f).comp hu_lim).sub (tendsto_const_nhds (x := T f))).norm))
  let Λ := Classical.choose (h_ext φ hφ)
  have hΛ_spec := Classical.choose_spec (h_ext φ hφ)
  have hΛ_lim : Tendsto (fun n ↦ T (u n) φ) atTop (𝓝 (Λ f)) := by
    rw [show (fun n ↦ T (u n) φ) = fun n ↦ Λ (u n) from funext fun n ↦
      (hΛ_spec.1 _ (hu_mem n)).symm]
    exact (Λ.continuous.tendsto f).comp hu_lim
  rw [tendsto_nhds_unique hT_lim hΛ_lim]
  dsimp only [θ]
  split_ifs with hne
  · simp only [lcaFourierEvalWithZero_zero]
    exact congrArg (fun ψ : Lp ℂ 1 μ →L[ℂ] ℂ ↦ ψ f) hne
  · simp only [lcaFourierEvalWithZero_coe]
    exact Classical.choose_spec
      (exists_char_of_fourierConv_hom μ Λ hne hΛ_spec.2) f

omit [IsTopologicalAddGroup G] in
private lemma exists_lcaFourierEval_ne_zero (μ : Measure G) [μ.IsAddHaarMeasure]
    (χ : PontryaginDual (Multiplicative G)) :
    ∃ f : Lp ℂ 1 μ, lcaFourierEval μ f χ ≠ 0 := by
  let U : Set G := {x : G | ‖(χ (Multiplicative.ofAdd x) : ℂ) - 1‖ < 1 / 2}
  have hU_open : IsOpen U :=
    isOpen_lt ((continuous_subtype_val.comp
      ((map_continuous χ).comp continuous_ofAdd)).sub continuous_const).norm continuous_const
  have h0U : (0 : G) ∈ U := by
    change ‖(χ (Multiplicative.ofAdd (0 : G)) : ℂ) - 1‖ < 1 / 2
    simp
  obtain ⟨K, hK_nhds, hK_sub, hK⟩ := local_compact_nhds (hU_open.mem_nhds h0U)
  let V : Set G := interior K
  have hV_open : IsOpen V := isOpen_interior
  have hV_meas : MeasurableSet V := hV_open.measurableSet
  have h0V : (0 : G) ∈ V := mem_interior_iff_mem_nhds.mpr hK_nhds
  have hV_pos : 0 < μ V := hV_open.measure_pos μ ⟨0, h0V⟩
  have hV_lt_top : μ V < ⊤ := (measure_mono interior_subset).trans_lt hK.measure_lt_top
  let f : Lp ℂ 1 μ := indicatorConstLp 1 hV_meas hV_lt_top.ne (1 : ℂ)
  refine ⟨f, fun hf0 ↦ ?_⟩
  have hae : (fun x : G ↦ f x * star (χ (Multiplicative.ofAdd x) : ℂ)) =ᵐ[μ]
      V.indicator (fun x : G ↦ star (χ (Multiplicative.ofAdd x) : ℂ)) :=
    (indicatorConstLp_coeFn (μ := μ) (p := 1) (hs := hV_meas) (hμs := hV_lt_top.ne)
      (c := (1 : ℂ))).mono fun x hx ↦ by
      dsimp only
      rw [hx]
      by_cases hxV : x ∈ V <;> simp [hxV]
  have hint : IntegrableOn (fun x : G ↦ star (χ (Multiplicative.ofAdd x) : ℂ)) V μ := by
    have hcont : Continuous (fun x : G ↦ star (χ (Multiplicative.ofAdd x) : ℂ)) :=
      continuous_star.comp (continuous_subtype_val.comp ((map_continuous χ).comp continuous_ofAdd))
    refine Integrable.mono' (integrableOn_const hV_lt_top.ne (C := (1 : ℝ)))
      hcont.aestronglyMeasurable.restrict (.of_forall fun x ↦ ?_)
    rw [norm_star, Circle.norm_coe]
  have hset0 : ∫ x in V, star (χ (Multiplicative.ofAdd x) : ℂ) ∂μ = 0 := by
    rw [lcaFourierEval_def, integral_congr_ae hae, integral_indicator hV_meas] at hf0
    exact hf0
  have hre0 : ∫ x in V, Complex.reCLM (star (χ (Multiplicative.ofAdd x) : ℂ)) ∂μ = 0 := by
    rw [Complex.reCLM.integral_comp_comm hint, Complex.reCLM_apply, hset0, Complex.zero_re]
  have hmono := setIntegral_mono_on
    (integrableOn_const hV_lt_top.ne (C := (1 / 2 : ℝ)))
    (Complex.reCLM.integrable_comp hint) hV_meas fun x hx ↦ by
      have hxU : ‖(χ (Multiplicative.ofAdd x) : ℂ) - 1‖ < 1 / 2 := hK_sub (interior_subset hx)
      have hre : ((1 : ℂ) - (χ (Multiplicative.ofAdd x) : ℂ)).re ≤
          ‖(1 : ℂ) - (χ (Multiplicative.ofAdd x) : ℂ)‖ := Complex.re_le_norm _
      rw [norm_sub_rev] at hre
      have hre' : 1 - (χ (Multiplicative.ofAdd x) : ℂ).re < 1 / 2 := hre.trans_lt hxU
      simpa only [Complex.reCLM_apply, Complex.star_def, Complex.conj_re] using
        show (1 / 2 : ℝ) ≤ (χ (Multiplicative.ofAdd x) : ℂ).re by linarith
  rw [setIntegral_const, smul_eq_mul, hre0] at hmono
  have hreal_pos : 0 < μ.real V := ENNReal.toReal_pos hV_pos.ne' hV_lt_top.ne
  linarith

/-- Almost-everywhere uniqueness of the representing map `θ` in
`characterization_of_fourierTransform_lpTop`. -/
theorem ae_eq_of_forall_ae_eq_lcaFourierEvalWithZero
    (μ : Measure G) [μ.IsAddHaarMeasure] [μ.Regular] [IsSeparable μ]
    [MeasurableSpace (PontryaginDual (Multiplicative G))]
    (ν : Measure (PontryaginDual (Multiplicative G)))
    {T : Lp ℂ 1 μ →L[ℂ] Lp ℂ ∞ ν}
    {θ₁ θ₂ : PontryaginDual (Multiplicative G) → WithZero (PontryaginDual (Multiplicative G))}
    (h₁ : ∀ f : Lp ℂ 1 μ, ∀ᵐ φ ∂ν, T f φ = lcaFourierEvalWithZero μ f (θ₁ φ))
    (h₂ : ∀ f : Lp ℂ 1 μ, ∀ᵐ φ ∂ν, T f φ = lcaFourierEvalWithZero μ f (θ₂ φ)) :
    θ₁ =ᵐ[ν] θ₂ := by
  let _ : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.one_ne_top⟩
  obtain ⟨D₀, hD₀_count, hD₀_dense⟩ := TopologicalSpace.exists_countable_dense (Lp ℂ 1 μ)
  have hae : ∀ᵐ φ ∂ν, ∀ u ∈ D₀,
      lcaFourierEvalWithZero μ u (θ₁ φ) = lcaFourierEvalWithZero μ u (θ₂ φ) :=
    (ae_ball_iff hD₀_count).mpr fun u _ ↦ by
      filter_upwards [h₁ u, h₂ u] with φ hφ1 hφ2
      rw [← hφ1, ← hφ2]
  have hcont_wz (o : WithZero (PontryaginDual (Multiplicative G))) :
      Continuous (fun f : Lp ℂ 1 μ ↦ lcaFourierEvalWithZero μ f o) := by
    rcases eq_or_ne o 0 with rfl | ho
    · simpa only [lcaFourierEvalWithZero_zero] using continuous_const
    · obtain ⟨χ, rfl⟩ := WithZero.ne_zero_iff_exists.mp ho
      let Λ : Lp ℂ 1 μ →L[ℂ] ℂ := LinearMap.mkContinuous
        { toFun := fun f ↦ lcaFourierEval μ f χ
          map_add' := fun f g ↦ lcaFourierEval_add μ f g χ
          map_smul' := fun c f ↦ lcaFourierEval_smul μ c f χ }
        1 fun f ↦ by
          dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
          simpa only [one_mul] using norm_lcaFourierEval_le μ f χ
      have hΛ_eq : (fun f : Lp ℂ 1 μ ↦ Λ f) = fun f ↦ lcaFourierEval μ f χ :=
        funext fun f ↦ LinearMap.mkContinuous_apply ..
      simpa only [lcaFourierEvalWithZero_coe, ← hΛ_eq] using Λ.continuous
  filter_upwards [hae] with φ hφ
  have hall (f : Lp ℂ 1 μ) :
      lcaFourierEvalWithZero μ f (θ₁ φ) = lcaFourierEvalWithZero μ f (θ₂ φ) :=
    congrFun (Continuous.ext_on hD₀_dense (hcont_wz (θ₁ φ)) (hcont_wz (θ₂ φ)) hφ) f
  rcases eq_or_ne (θ₁ φ) 0 with hθ₁ | hθ₁
  · rcases eq_or_ne (θ₂ φ) 0 with hθ₂ | hθ₂
    · exact hθ₁.trans hθ₂.symm
    · exfalso
      obtain ⟨χ, hχ⟩ := WithZero.ne_zero_iff_exists.mp hθ₂
      obtain ⟨f, hf_ne⟩ := exists_lcaFourierEval_ne_zero μ χ
      have hf := hall f
      rw [hθ₁, ← hχ, lcaFourierEvalWithZero_zero, lcaFourierEvalWithZero_coe] at hf
      exact hf_ne hf.symm
  · rcases eq_or_ne (θ₂ φ) 0 with hθ₂ | hθ₂
    · exfalso
      obtain ⟨χ, hχ⟩ := WithZero.ne_zero_iff_exists.mp hθ₁
      obtain ⟨f, hf_ne⟩ := exists_lcaFourierEval_ne_zero μ χ
      have hf := hall f
      rw [← hχ, hθ₂, lcaFourierEvalWithZero_coe, lcaFourierEvalWithZero_zero] at hf
      exact hf_ne hf
    · obtain ⟨χ₁, hχ₁⟩ := WithZero.ne_zero_iff_exists.mp hθ₁
      obtain ⟨χ₂, hχ₂⟩ := WithZero.ne_zero_iff_exists.mp hθ₂
      let Λ : Lp ℂ 1 μ →L[ℂ] ℂ := LinearMap.mkContinuous
        { toFun := fun f ↦ lcaFourierEval μ f χ₁
          map_add' := fun f g ↦ lcaFourierEval_add μ f g χ₁
          map_smul' := fun c f ↦ lcaFourierEval_smul μ c f χ₁ }
        1 fun f ↦ by
          dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
          simpa only [one_mul] using norm_lcaFourierEval_le μ f χ₁
      have hΛ_ne : Λ ≠ 0 := by
        obtain ⟨f, hf⟩ := exists_lcaFourierEval_ne_zero μ χ₁
        intro h0
        exact hf (congrArg (fun ψ : Lp ℂ 1 μ →L[ℂ] ℂ ↦ ψ f) h0)
      have hΛ_mul (f g : Lp ℂ 1 μ) : Λ (fourierConv μ f g) = Λ f * Λ g :=
        lcaFourierEval_fourierConv μ f g χ₁
      have huniq := existsUnique_char_of_fourierConv_hom μ Λ hΛ_ne hΛ_mul
      have hχ_eq : χ₁ = χ₂ := huniq.unique (fun _ ↦ rfl) fun f ↦ by
        have hf := hall f
        rw [← hχ₁, ← hχ₂, lcaFourierEvalWithZero_coe, lcaFourierEvalWithZero_coe] at hf
        exact hf
      rw [← hχ₁, ← hχ₂, hχ_eq]

/-- Zero-equivalence characterization on restrictions for `L∞`: for any map `θ` representing
`T : Lp ℂ 1 μ →L[ℂ] Lp ℂ ∞ ν` via `lcaFourierEvalWithZero`, `θ` vanishes `(ν.restrict s)`-a.e.
if and only if `T f` vanishes `(ν.restrict s)`-a.e. for every `f : Lp ℂ 1 μ`. -/
theorem ae_eq_zero_restrict_iff_of_lcaFourierEvalWithZero
    (μ : Measure G) [μ.IsAddHaarMeasure] [μ.Regular] [IsSeparable μ]
    [MeasurableSpace (PontryaginDual (Multiplicative G))]
    (ν : Measure (PontryaginDual (Multiplicative G)))
    (s : Set (PontryaginDual (Multiplicative G)))
    {T : Lp ℂ 1 μ →L[ℂ] Lp ℂ ∞ ν}
    {θ : PontryaginDual (Multiplicative G) → WithZero (PontryaginDual (Multiplicative G))}
    (hθ : ∀ f : Lp ℂ 1 μ, ∀ᵐ φ ∂ν, T f φ = lcaFourierEvalWithZero μ f (θ φ)) :
    (∀ᵐ φ ∂(ν.restrict s), θ φ = 0) ↔
      ∀ f : Lp ℂ 1 μ, ∀ᵐ φ ∂(ν.restrict s), T f φ = 0 := by
  refine ⟨fun h0 f ↦ ?_, fun hT ↦ ?_⟩
  · filter_upwards [ae_restrict_of_ae (hθ f), h0] with φ hφ hθφ
    rw [hφ, hθφ, lcaFourierEvalWithZero_zero]
  · refine ae_eq_of_forall_ae_eq_lcaFourierEvalWithZero μ (ν.restrict s)
      (T := (0 : Lp ℂ 1 μ →L[ℂ] Lp ℂ ∞ (ν.restrict s))) (θ₁ := θ) (θ₂ := fun _ ↦ 0)
      (fun f ↦ ?_) (fun f ↦ ?_)
    · filter_upwards [Lp.coeFn_zero ℂ ∞ (ν.restrict s), hT f, ae_restrict_of_ae (hθ f)] with
        φ h0 hTf hφ
      rw [zero_apply, h0, Pi.zero_apply, ← hTf, hφ]
    · filter_upwards [Lp.coeFn_zero ℂ ∞ (ν.restrict s)] with φ h0
      rw [zero_apply, h0, Pi.zero_apply, lcaFourierEvalWithZero_zero]

end CharacterizationLpTop

section Witness

private lemma continuous_realExpChar : Continuous PontryaginDual.realExpChar := by
  refine (ContinuousMonoidHom.isInducing_toContinuousMap
    (Multiplicative ℝ) Circle).continuous_iff.mpr ?_
  refine ContinuousMap.continuous_of_continuous_uncurry
    (fun t : ℝ ↦ (PontryaginDual.realExpChar t).toContinuousMap) ?_
  exact Circle.exp.continuous.comp (continuous_fst.mul (continuous_toAdd.comp continuous_snd))

/-- Concrete intended-domain non-vacuity witness for `characterization_of_fourierTransform_lpTop`:
on `ℝ` with Lebesgue measure, equipping `PontryaginDual (Multiplicative ℝ)` with its Borel
$\sigma$-algebra and the pushforward measure `ν = Measure.map PontryaginDual.realExpChar volume`,
the measure-theoretic Fourier transform `T = lcaFourierTransformMeasLpTop volume ν` is nonzero on
the indicator of `(0, 1)`, satisfies `T (fourierConv volume g h) = T g * T h`, and factors almost
everywhere through `lcaFourierEvalWithZero volume` along a map `θ` with `θ =ᵐ[ν] (↑)`. -/
theorem exists_theta_real_lcaFourierTransform_lpTop :
    let _ : MeasurableSpace (PontryaginDual (Multiplicative ℝ)) := borel _
    let _ : BorelSpace (PontryaginDual (Multiplicative ℝ)) := ⟨rfl⟩
    let ν : Measure (PontryaginDual (Multiplicative ℝ)) :=
      Measure.map PontryaginDual.realExpChar (volume : Measure ℝ)
    let T : Lp ℂ 1 (volume : Measure ℝ) →L[ℂ] Lp ℂ ∞ ν :=
      lcaFourierTransformMeasLpTop (volume : Measure ℝ) ν
    ∃ (θ : PontryaginDual (Multiplicative ℝ) → WithZero (PontryaginDual (Multiplicative ℝ)))
      (f : Lp ℂ 1 (volume : Measure ℝ)),
      T f ≠ 0 ∧
      (∀ g h : Lp ℂ 1 (volume : Measure ℝ), T (fourierConv volume g h) = T g * T h) ∧
      (∀ g : Lp ℂ 1 (volume : Measure ℝ),
        ∀ᵐ φ ∂ν, T g φ = lcaFourierEvalWithZero volume g (θ φ)) ∧
      θ =ᵐ[ν] fun φ ↦ (φ : WithZero (PontryaginDual (Multiplicative ℝ))) := by
  let _ : MeasurableSpace (PontryaginDual (Multiplicative ℝ)) := borel _
  let _ : BorelSpace (PontryaginDual (Multiplicative ℝ)) := ⟨rfl⟩
  let ν : Measure (PontryaginDual (Multiplicative ℝ)) :=
    Measure.map PontryaginDual.realExpChar (volume : Measure ℝ)
  let T : Lp ℂ 1 (volume : Measure ℝ) →L[ℂ] Lp ℂ ∞ ν :=
    lcaFourierTransformMeasLpTop (volume : Measure ℝ) ν
  let f : Lp ℂ 1 (volume : Measure ℝ) :=
    indicatorConstLp (μ := (volume : Measure ℝ)) (1 : ℝ≥0∞)
      (measurableSet_Ioo : MeasurableSet (Set.Ioo (0 : ℝ) 1)) (by simp) (1 : ℂ)
  have hconv : ∀ g h : Lp ℂ 1 (volume : Measure ℝ), T (fourierConv volume g h) = T g * T h :=
    lcaFourierTransformMeasLpTop_fourierConv (volume : Measure ℝ) ν
  obtain ⟨θ, hθ⟩ := characterization_of_fourierTransform_lpTop (volume : Measure ℝ) ν T hconv
  have hf_ne : T f ≠ 0 := by
    intro hTf0
    have hae0 : lcaFourierEval (volume : Measure ℝ) f =ᵐ[ν] fun _ ↦ (0 : ℂ) := by
      filter_upwards [lcaFourierTransformMeasLpTop_ae_eq (volume : Measure ℝ) ν f,
        hTf0 ▸ Lp.coeFn_zero ℂ ∞ ν] with φ h1 h2
      exact h1.symm.trans h2
    let S : Set (PontryaginDual (Multiplicative ℝ)) :=
      {φ | lcaFourierEval (volume : Measure ℝ) f φ = 0}
    have hS_closed : IsClosed S :=
      isClosed_eq (continuous_lcaFourierEval (volume : Measure ℝ) f) continuous_const
    have hνSc : ν Sᶜ = 0 := hae0
    have hpre_zero : (volume : Measure ℝ) (PontryaginDual.realExpChar ⁻¹' Sᶜ) = 0 := by
      rw [← Measure.map_apply continuous_realExpChar.measurable
        hS_closed.isOpen_compl.measurableSet]
      exact hνSc
    have hU_open : IsOpen (PontryaginDual.realExpChar ⁻¹' Sᶜ) :=
      hS_closed.isOpen_compl.preimage continuous_realExpChar
    have h0_mem : (0 : ℝ) ∈ PontryaginDual.realExpChar ⁻¹' Sᶜ := by
      change lcaFourierEval (volume : Measure ℝ) f (PontryaginDual.realExpChar 0) ≠ 0
      have h0_char : PontryaginDual.realExpChar 0 = 1 := by
        ext x
        simp
      rw [h0_char]
      have h1 : lcaFourierEval (volume : Measure ℝ) f 1 = 1 :=
        real_lcaFourierTransformLpTop_indicator_Ioo_apply_one
      rw [h1]
      exact one_ne_zero
    exact (hU_open.measure_pos (volume : Measure ℝ) ⟨0, h0_mem⟩).ne' hpre_zero
  have hθ_ae : θ =ᵐ[ν] fun φ ↦ (φ : WithZero (PontryaginDual (Multiplicative ℝ))) :=
    ae_eq_of_forall_ae_eq_lcaFourierEvalWithZero (volume : Measure ℝ) ν hθ fun g ↦ by
      filter_upwards [lcaFourierTransformMeasLpTop_ae_eq (volume : Measure ℝ) ν g] with φ hφ
      simpa only [lcaFourierEvalWithZero_coe] using hφ
  exact ⟨θ, f, hf_ne, hconv, hθ, hθ_ae⟩

end Witness

end Papers.arxiv_2208_09654
