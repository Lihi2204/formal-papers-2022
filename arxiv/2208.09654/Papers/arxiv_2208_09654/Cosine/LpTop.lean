module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mateusz Krukowski, "Integral transforms characterized by convolution", arXiv:2208.09654 (v1),
https://arxiv.org/abs/2208.09654. Original paper copyright (c) 2022 Mateusz Krukowski, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Papers.arxiv_2208_09654.Cosine
public import TauCeti.MeasureTheory.Function.Lp.LinftyAlgebra

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Measure-Theoretic $L^\infty$ Characterization of the Cosine Transform

This module formalizes the measure-theoretic $L^\infty(\mathcal{COS}(G), \nu)$ companion to the
convolution characterization of the cosine transform on locally compact abelian groups with a
separable regular Haar measure $\mu$.

## Main declarations

* `Papers.arxiv_2208_09654.exists_cosine_of_cosineConv_hom`: every nonzero bounded
  $\mathbb{C}$-linear functional `Λ : Lp ℂ 1 μ →L[ℂ] ℂ` satisfying
  `Λ (cosineConv μ f g) = Λ f * Λ g` is given by evaluation `cosineTransform μ · χ` at some
  `χ : CosineClass G`.
* `Papers.arxiv_2208_09654.eq_of_forall_cosineTransform_eq`,
  `Papers.arxiv_2208_09654.existsUnique_cosine_of_cosineConv_hom`: injectivity of the cosine
  transform on `CosineClass G` and uniqueness of the representing cosine function.
* `Papers.arxiv_2208_09654.characterization_of_cosineTransform_lpTop`: every bounded
  $\mathbb{C}$-linear operator `T : Lp ℂ 1 μ →L[ℂ] Lp ℂ ∞ ν` satisfying
  `T (cosineConv μ f g) = T f * T g` factors almost everywhere through `cosineEvalWithZero μ`
  along a map `θ : CosineClass G → WithZero (CosineClass G)`.
* `Papers.arxiv_2208_09654.ae_eq_of_forall_ae_eq_cosineEvalWithZero`,
  `Papers.arxiv_2208_09654.ae_eq_zero_restrict_iff_of_cosineEvalWithZero`: almost-everywhere
  uniqueness and restriction zero-equivalence of the representing map `θ`.
* `Papers.arxiv_2208_09654.exists_theta_real_cosineTransform_lpTop`: concrete intended-domain
  non-vacuity witness on $\mathbb{R}$ equipped with Lebesgue measure and the pushforward measure of
  Lebesgue measure along `CosineClass.realCosine`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2208.09654v1`, Section 2, lines 285–337), providing the
measure-theoretic `Lp ℂ ∞ ν`
counterpart to `Papers.arxiv_2208_09654.characterization_of_cosineTransform`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2208_09654

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal

section FunctionalCharacterization

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- Every nonzero multiplicative continuous linear functional `Λ : Lp ℂ 1 μ →L[ℂ] ℂ` with
respect to `cosineConv μ` is realized by `cosineTransform μ · χ` for some `χ : CosineClass G`. -/
theorem exists_cosine_of_cosineConv_hom
    (μ : Measure G) [μ.IsAddHaarMeasure] [μ.Regular]
    (Λ : Lp ℂ 1 μ →L[ℂ] ℂ) (hΛ_ne : Λ ≠ 0)
    (hΛ_mul : ∀ f g : Lp ℂ 1 μ, Λ (cosineConv μ f g) = Λ f * Λ g) :
    ∃ χ : CosineClass G, ∀ f : Lp ℂ 1 μ, Λ f = cosineTransform μ f χ := by
  classical
  let T : Lp ℂ 1 μ →L[ℂ] lp (fun _ : CosineClass G ↦ ℂ) ⊤ :=
    LinearMap.mkContinuous
      { toFun := fun f ↦
          ⟨fun _ : CosineClass G ↦ Λ f,
            memℓp_infty ⟨‖Λ f‖, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩⟩
        map_add' := fun f g ↦ by ext _; exact map_add Λ f g
        map_smul' := fun c f ↦ by ext _; exact map_smul Λ c f }
      ‖Λ‖ fun f ↦ by
        refine lp.norm_le_of_forall_le (mul_nonneg (norm_nonneg Λ) (norm_nonneg f)) fun _ ↦ ?_
        exact Λ.le_opNorm f
  have hT : ∀ f g : Lp ℂ 1 μ, T (cosineConv μ f g) = T f * T g := fun f g ↦ by
    ext _
    exact hΛ_mul f g
  obtain ⟨θ, hrep, hzero⟩ := characterization_of_cosineTransform μ T hT
  have hθ1 : θ (1 : CosineClass G) ≠ 0 := by
    intro h0
    apply hΛ_ne
    ext f
    have hf := (hzero (1 : CosineClass G)).mp h0 f
    exact hf
  obtain ⟨χ, hχ⟩ := WithZero.ne_zero_iff_exists.mp hθ1
  refine ⟨χ, fun f ↦ ?_⟩
  have hf := congrFun (hrep f) (1 : CosineClass G)
  change Λ f = cosineEvalWithZero μ f (θ (1 : CosineClass G)) at hf
  rw [hf, ← hχ, cosineEvalWithZero_coe]

omit [IsTopologicalAddGroup G] in
/-- Two cosine functions on `G` with identical cosine transforms on `Lp ℂ 1 μ` are equal. -/
theorem eq_of_forall_cosineTransform_eq
    (μ : Measure G) [μ.IsAddHaarMeasure]
    {χ₁ χ₂ : CosineClass G}
    (h : ∀ f : Lp ℂ 1 μ, cosineTransform μ f χ₁ = cosineTransform μ f χ₂) :
    χ₁ = χ₂ := by
  refine CosineClass.ext fun x₀ ↦ ?_
  by_contra hne
  let d : G → ℂ := fun x ↦ χ₁ x - χ₂ x
  let c : ℂ := star (d x₀)
  have hpos₀ : 0 < Complex.normSq (d x₀) := Complex.normSq_pos.mpr (sub_ne_zero.mpr hne)
  have hval₀ : (d x₀ * c).re = Complex.normSq (d x₀) := by
    have hmul : d x₀ * c = (Complex.normSq (d x₀) : ℂ) := Complex.mul_conj (d x₀)
    rw [hmul, Complex.ofReal_re]
  let U : Set G := {x : G | Complex.normSq (d x₀) / 2 < (d x * c).re}
  have hcont_re : Continuous fun x : G ↦ (d x * c).re :=
    Complex.continuous_re.comp ((χ₁.continuous.sub χ₂.continuous).mul continuous_const)
  have hU_open : IsOpen U := isOpen_lt continuous_const hcont_re
  have hx₀U : x₀ ∈ U := by
    change Complex.normSq (d x₀) / 2 < (d x₀ * c).re
    linarith
  obtain ⟨K, hK_nhds, hK_sub, hK⟩ := local_compact_nhds (hU_open.mem_nhds hx₀U)
  let V : Set G := interior K
  have hV_open : IsOpen V := isOpen_interior
  have hV_meas : MeasurableSet V := hV_open.measurableSet
  have hx₀V : x₀ ∈ V := mem_interior_iff_mem_nhds.mpr hK_nhds
  have hV_pos : 0 < μ V := hV_open.measure_pos μ ⟨x₀, hx₀V⟩
  have hV_lt_top : μ V < ⊤ := (measure_mono interior_subset).trans_lt hK.measure_lt_top
  let f : Lp ℂ 1 μ := indicatorConstLp 1 hV_meas hV_lt_top.ne (1 : ℂ)
  have hf0 : ∫ x : G, f x * d x ∂μ = 0 := by
    have hsub_eq : cosineTransform μ f χ₁ - cosineTransform μ f χ₂ = 0 := sub_eq_zero.mpr (h f)
    have hint1 : Integrable (fun x : G ↦ f x * χ₁ x) μ :=
      ((L1.integrable_coeFn f).norm.mul_const 1).mono'
        ((Lp.aestronglyMeasurable f).mul χ₁.continuous.aestronglyMeasurable)
        (.of_forall fun x ↦ by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (χ₁.norm_apply_le_one x) (norm_nonneg _))
    have hint2 : Integrable (fun x : G ↦ f x * χ₂ x) μ :=
      ((L1.integrable_coeFn f).norm.mul_const 1).mono'
        ((Lp.aestronglyMeasurable f).mul χ₂.continuous.aestronglyMeasurable)
        (.of_forall fun x ↦ by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (χ₂.norm_apply_le_one x) (norm_nonneg _))
    rw [cosineTransform_def, cosineTransform_def, ← integral_sub hint1 hint2] at hsub_eq
    refine (integral_congr_ae (.of_forall fun x ↦ ?_)).symm.trans hsub_eq
    dsimp only [d]
    ring
  have hae : (fun x : G ↦ f x * d x) =ᵐ[μ] V.indicator d :=
    (indicatorConstLp_coeFn (μ := μ) (p := 1) (hs := hV_meas) (hμs := hV_lt_top.ne)
      (c := (1 : ℂ))).mono fun x hx ↦ by
      dsimp only
      rw [hx]
      by_cases hxV : x ∈ V <;> simp [hxV]
  have hint_d : IntegrableOn d V μ :=
    (integrableOn_const hV_lt_top.ne (C := (2 : ℝ))).mono'
      (χ₁.continuous.sub χ₂.continuous).aestronglyMeasurable.restrict (.of_forall fun x ↦
        (norm_sub_le (χ₁ x) (χ₂ x)).trans
          (by linarith [χ₁.norm_apply_le_one x, χ₂.norm_apply_le_one x]))
  have hset0 : ∫ x in V, d x ∂μ = 0 := by
    rwa [integral_congr_ae hae, integral_indicator hV_meas] at hf0
  have hre0 : ∫ x in V, (d x * c).re ∂μ = 0 := by
    have hmul_c : ∫ x in V, d x * c ∂μ = 0 := by
      rw [integral_mul_const, hset0, zero_mul]
    calc
      ∫ x in V, (d x * c).re ∂μ = ∫ x in V, Complex.reCLM (d x * c) ∂μ := rfl
      _ = Complex.reCLM (∫ x in V, d x * c ∂μ) :=
          Complex.reCLM.integral_comp_comm (hint_d.mul_const c)
      _ = 0 := by rw [hmul_c, map_zero]
  have hmono : ∫ _ in V, Complex.normSq (d x₀) / 2 ∂μ ≤ ∫ x in V, (d x * c).re ∂μ :=
    setIntegral_mono_on
      (integrableOn_const hV_lt_top.ne (C := Complex.normSq (d x₀) / 2))
      (Complex.reCLM.integrable_comp (hint_d.mul_const c)) hV_meas fun x hx ↦
        (hK_sub (interior_subset hx)).le
  rw [setIntegral_const, smul_eq_mul, hre0] at hmono
  have hreal_pos : 0 < μ.real V := ENNReal.toReal_pos hV_pos.ne' hV_lt_top.ne
  have hprod_pos : 0 < μ.real V * (Complex.normSq (d x₀) / 2) :=
    mul_pos hreal_pos (half_pos hpos₀)
  linarith

/-- Unique representation of nonzero multiplicative continuous linear functionals on `Lp ℂ 1 μ`
via cosine functions in `CosineClass G`. -/
theorem existsUnique_cosine_of_cosineConv_hom
    (μ : Measure G) [μ.IsAddHaarMeasure] [μ.Regular]
    (Λ : Lp ℂ 1 μ →L[ℂ] ℂ) (hΛ_ne : Λ ≠ 0)
    (hΛ_mul : ∀ f g : Lp ℂ 1 μ, Λ (cosineConv μ f g) = Λ f * Λ g) :
    ∃! χ : CosineClass G, ∀ f : Lp ℂ 1 μ, Λ f = cosineTransform μ f χ := by
  obtain ⟨χ, hχ⟩ := exists_cosine_of_cosineConv_hom μ Λ hΛ_ne hΛ_mul
  exact ⟨χ, hχ, fun χ' hχ' ↦ eq_of_forall_cosineTransform_eq μ fun f ↦ (hχ' f).symm.trans (hχ f)⟩

end FunctionalCharacterization

section CharacterizationLpTop

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]

private lemma exists_countable_dense_cosineSubalgebra
    (μ : Measure G) [μ.IsAddHaarMeasure] [μ.Regular] [IsSeparable μ] :
    ∃ A : Set (Lp ℂ 1 μ), A.Countable ∧ Dense A ∧
      (∀ u ∈ A, ∀ v ∈ A, u + v ∈ A) ∧
      (∀ q₁ q₂ : ℚ, ∀ u ∈ A, ((q₁ : ℂ) + (q₂ : ℂ) * Complex.I) • u ∈ A) ∧
      (∀ u ∈ A, ∀ v ∈ A, cosineConv μ u v ∈ A) := by
  let _ : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.one_ne_top⟩
  obtain ⟨D₀, hD₀_count, hD₀_dense⟩ := TopologicalSpace.exists_countable_dense (Lp ℂ 1 μ)
  let step : Set (Lp ℂ 1 μ) → Set (Lp ℂ 1 μ) := fun S ↦
    S ∪ Set.image2 (· + ·) S S ∪
      (⋃ q : ℚ × ℚ, (fun u ↦ ((q.1 : ℂ) + (q.2 : ℂ) * Complex.I) • u) '' S) ∪
      Set.image2 (fun u v ↦ cosineConv μ u v) S S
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

private lemma extend_dense_rat_cosineSubalgebra_clm
    (μ : Measure G) [μ.IsAddHaarMeasure] [μ.Regular]
    {A : Set (Lp ℂ 1 μ)} (hA_dense : Dense A)
    (hA_add : ∀ u ∈ A, ∀ v ∈ A, u + v ∈ A)
    (hA_smul : ∀ q₁ q₂ : ℚ, ∀ u ∈ A, ((q₁ : ℂ) + (q₂ : ℂ) * Complex.I) • u ∈ A)
    (hA_conv : ∀ u ∈ A, ∀ v ∈ A, cosineConv μ u v ∈ A)
    {C : ℝ} (hC : 0 ≤ C) (f₀ : Lp ℂ 1 μ → ℂ) (hnorm : ∀ u ∈ A, ‖f₀ u‖ ≤ C * ‖u‖)
    (hadd : ∀ u ∈ A, ∀ v ∈ A, f₀ (u + v) = f₀ u + f₀ v)
    (hsmul : ∀ q₁ q₂ : ℚ, ∀ u ∈ A,
      f₀ (((q₁ : ℂ) + (q₂ : ℂ) * Complex.I) • u) = ((q₁ : ℂ) + (q₂ : ℂ) * Complex.I) * f₀ u)
    (hmul : ∀ u ∈ A, ∀ v ∈ A, f₀ (cosineConv μ u v) = f₀ u * f₀ v) :
    ∃ Λ : Lp ℂ 1 μ →L[ℂ] ℂ,
      (∀ u ∈ A, Λ u = f₀ u) ∧ (∀ f g : Lp ℂ 1 μ, Λ (cosineConv μ f g) = Λ f * Λ g) := by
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
    (Λ.continuous.comp (cosineConv μ).continuous₂)
    ((Λ.continuous.comp continuous_fst).mul (Λ.continuous.comp continuous_snd))
    fun p ⟨hp1, hp2⟩ ↦ by
      change Λ (cosineConv μ p.1 p.2) = Λ p.1 * Λ p.2
      dsimp only [Λ, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
      rw [hΛ_eq_on _ (hA_conv p.1 hp1 p.2 hp2), hΛ_eq_on _ hp1, hΛ_eq_on _ hp2,
        hmul p.1 hp1 p.2 hp2]) (f, g)⟩

/-- **Characterization of the cosine transform via convolution (measure-theoretic `L∞` codomain)**:
for any locally compact abelian group `G` with a separable regular Haar measure `μ` and any measure
`ν` on `CosineClass G`, every bounded $\mathbb{C}$-linear operator `T : Lp ℂ 1 μ →L[ℂ] Lp ℂ ∞ ν`
satisfying `T (cosineConv μ f g) = T f * T g` admits a map
`θ : CosineClass G → WithZero (CosineClass G)` such that for every `f : Lp ℂ 1 μ`,
`T f φ = cosineEvalWithZero μ f (θ φ)` for `ν`-a.e. `φ`. -/
theorem characterization_of_cosineTransform_lpTop
    (μ : Measure G) [μ.IsAddHaarMeasure] [μ.Regular] [IsSeparable μ]
    [MeasurableSpace (CosineClass G)] (ν : Measure (CosineClass G))
    (T : Lp ℂ 1 μ →L[ℂ] Lp ℂ ∞ ν)
    (hT : ∀ f g : Lp ℂ 1 μ, T (cosineConv μ f g) = T f * T g) :
    ∃ θ : CosineClass G → WithZero (CosineClass G),
      ∀ f : Lp ℂ 1 μ, ∀ᵐ φ ∂ν, T f φ = cosineEvalWithZero μ f (θ φ) := by
  obtain ⟨A, hA_count, hA_dense, hA_add, hA_smul, hA_conv⟩ :=
    exists_countable_dense_cosineSubalgebra μ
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
  have h_conv : ∀ᵐ φ ∂ν, ∀ u ∈ A, ∀ v ∈ A, T (cosineConv μ u v) φ = T u φ * T v φ :=
    (ae_ball_iff hA_count).mpr fun u _ ↦ (ae_ball_iff hA_count).mpr fun v _ ↦ by
      rw [hT u v]; exact Lp.coeFn_mul (T u) (T v)
  have hE := h_norm.and (h_add.and (h_smul.and h_conv))
  classical
  have h_ext (φ : CosineClass G)
      (hφ : (∀ u ∈ A, ‖T u φ‖ ≤ ‖T‖ * ‖u‖) ∧
        (∀ u ∈ A, ∀ v ∈ A, T (u + v) φ = T u φ + T v φ) ∧
        (∀ q₁ q₂ : ℚ, ∀ u ∈ A,
          T (((q₁ : ℂ) + (q₂ : ℂ) * Complex.I) • u) φ =
            ((q₁ : ℂ) + (q₂ : ℂ) * Complex.I) * T u φ) ∧
        (∀ u ∈ A, ∀ v ∈ A, T (cosineConv μ u v) φ = T u φ * T v φ)) :=
    extend_dense_rat_cosineSubalgebra_clm μ hA_dense hA_add hA_smul hA_conv (norm_nonneg T)
      (fun u ↦ T u φ) hφ.1 hφ.2.1 hφ.2.2.1 hφ.2.2.2
  let θ : CosineClass G → WithZero (CosineClass G) :=
    fun φ ↦
      if hφ : (∀ u ∈ A, ‖T u φ‖ ≤ ‖T‖ * ‖u‖) ∧
          (∀ u ∈ A, ∀ v ∈ A, T (u + v) φ = T u φ + T v φ) ∧
          (∀ q₁ q₂ : ℚ, ∀ u ∈ A,
            T (((q₁ : ℂ) + (q₂ : ℂ) * Complex.I) • u) φ =
              ((q₁ : ℂ) + (q₂ : ℂ) * Complex.I) * T u φ) ∧
          (∀ u ∈ A, ∀ v ∈ A, T (cosineConv μ u v) φ = T u φ * T v φ)
      then
        let Λ := Classical.choose (h_ext φ hφ)
        if hne : Λ = 0 then 0
        else WithZero.coe (Classical.choose
          (exists_cosine_of_cosineConv_hom μ Λ hne (Classical.choose_spec (h_ext φ hφ)).2))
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
  · simp only [cosineEvalWithZero_zero]
    exact congrArg (fun ψ : Lp ℂ 1 μ →L[ℂ] ℂ ↦ ψ f) hne
  · simp only [cosineEvalWithZero_coe]
    exact Classical.choose_spec
      (exists_cosine_of_cosineConv_hom μ Λ hne hΛ_spec.2) f

omit [IsTopologicalAddGroup G] in
private lemma exists_cosineTransform_ne_zero (μ : Measure G) [μ.IsAddHaarMeasure]
    (χ : CosineClass G) :
    ∃ f : Lp ℂ 1 μ, cosineTransform μ f χ ≠ 0 := by
  let U : Set G := {x : G | 1 / 2 < (χ x).re}
  have hU_open : IsOpen U := isOpen_lt continuous_const (Complex.continuous_re.comp χ.continuous)
  have h0U : (0 : G) ∈ U := by
    change 1 / 2 < (χ 0).re
    rw [χ.apply_zero, Complex.one_re]
    norm_num
  obtain ⟨K, hK_nhds, hK_sub, hK⟩ := local_compact_nhds (hU_open.mem_nhds h0U)
  let V : Set G := interior K
  have hV_open : IsOpen V := isOpen_interior
  have hV_meas : MeasurableSet V := hV_open.measurableSet
  have h0V : (0 : G) ∈ V := mem_interior_iff_mem_nhds.mpr hK_nhds
  have hV_pos : 0 < μ V := hV_open.measure_pos μ ⟨0, h0V⟩
  have hV_lt_top : μ V < ⊤ := (measure_mono interior_subset).trans_lt hK.measure_lt_top
  let f : Lp ℂ 1 μ := indicatorConstLp 1 hV_meas hV_lt_top.ne (1 : ℂ)
  refine ⟨f, fun hf0 ↦ ?_⟩
  have hae : (fun x : G ↦ f x * χ x) =ᵐ[μ] V.indicator χ :=
    (indicatorConstLp_coeFn (μ := μ) (p := 1) (hs := hV_meas) (hμs := hV_lt_top.ne)
      (c := (1 : ℂ))).mono fun x hx ↦ by
      dsimp only
      rw [hx]
      by_cases hxV : x ∈ V <;> simp [hxV]
  have hint : IntegrableOn χ V μ :=
    (integrableOn_const hV_lt_top.ne (C := (1 : ℝ))).mono'
      χ.continuous.aestronglyMeasurable.restrict (.of_forall χ.norm_apply_le_one)
  have hset0 : ∫ x in V, χ x ∂μ = 0 := by
    rw [cosineTransform_def, integral_congr_ae hae, integral_indicator hV_meas] at hf0
    exact hf0
  have hre0 : ∫ x in V, (χ x).re ∂μ = 0 :=
    calc
      ∫ x in V, (χ x).re ∂μ = ∫ x in V, Complex.reCLM (χ x) ∂μ := rfl
      _ = Complex.reCLM (∫ x in V, χ x ∂μ) := Complex.reCLM.integral_comp_comm hint
      _ = 0 := by rw [hset0, map_zero]
  have hmono : ∫ _ in V, (1 / 2 : ℝ) ∂μ ≤ ∫ x in V, (χ x).re ∂μ :=
    setIntegral_mono_on
      (integrableOn_const hV_lt_top.ne (C := (1 / 2 : ℝ)))
      (Complex.reCLM.integrable_comp hint) hV_meas fun x hx ↦
        (hK_sub (interior_subset hx)).le
  rw [setIntegral_const, smul_eq_mul, hre0] at hmono
  have hreal_pos : 0 < μ.real V := ENNReal.toReal_pos hV_pos.ne' hV_lt_top.ne
  linarith

omit [IsTopologicalAddGroup G] in
/-- Almost-everywhere uniqueness of the representing map `θ` in
`characterization_of_cosineTransform_lpTop`. -/
theorem ae_eq_of_forall_ae_eq_cosineEvalWithZero
    (μ : Measure G) [μ.IsAddHaarMeasure] [IsSeparable μ]
    [MeasurableSpace (CosineClass G)] (ν : Measure (CosineClass G))
    {T : Lp ℂ 1 μ →L[ℂ] Lp ℂ ∞ ν}
    {θ₁ θ₂ : CosineClass G → WithZero (CosineClass G)}
    (h₁ : ∀ f : Lp ℂ 1 μ, ∀ᵐ φ ∂ν, T f φ = cosineEvalWithZero μ f (θ₁ φ))
    (h₂ : ∀ f : Lp ℂ 1 μ, ∀ᵐ φ ∂ν, T f φ = cosineEvalWithZero μ f (θ₂ φ)) :
    θ₁ =ᵐ[ν] θ₂ := by
  let _ : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.one_ne_top⟩
  obtain ⟨D₀, hD₀_count, hD₀_dense⟩ := TopologicalSpace.exists_countable_dense (Lp ℂ 1 μ)
  have hae : ∀ᵐ φ ∂ν, ∀ u ∈ D₀,
      cosineEvalWithZero μ u (θ₁ φ) = cosineEvalWithZero μ u (θ₂ φ) :=
    (ae_ball_iff hD₀_count).mpr fun u _ ↦ by
      filter_upwards [h₁ u, h₂ u] with φ hφ1 hφ2
      rw [← hφ1, ← hφ2]
  have hcont_wz (o : WithZero (CosineClass G)) :
      Continuous (fun f : Lp ℂ 1 μ ↦ cosineEvalWithZero μ f o) := by
    rcases eq_or_ne o 0 with rfl | ho
    · simpa only [cosineEvalWithZero_zero] using continuous_const
    · obtain ⟨χ, rfl⟩ := WithZero.ne_zero_iff_exists.mp ho
      have heq :
          (fun f : Lp ℂ 1 μ ↦ cosineEvalWithZero μ f ↑χ) = ⇑(cosineTransformCLM μ χ) :=
        funext fun f ↦ (cosineEvalWithZero_coe μ f χ).trans (cosineTransformCLM_apply μ χ f).symm
      rw [heq]
      exact (cosineTransformCLM μ χ).continuous
  filter_upwards [hae] with φ hφ
  have hall (f : Lp ℂ 1 μ) :
      cosineEvalWithZero μ f (θ₁ φ) = cosineEvalWithZero μ f (θ₂ φ) :=
    congrFun (Continuous.ext_on hD₀_dense (hcont_wz (θ₁ φ)) (hcont_wz (θ₂ φ)) hφ) f
  rcases eq_or_ne (θ₁ φ) 0 with hθ₁ | hθ₁
  · rcases eq_or_ne (θ₂ φ) 0 with hθ₂ | hθ₂
    · exact hθ₁.trans hθ₂.symm
    · exfalso
      obtain ⟨χ, hχ⟩ := WithZero.ne_zero_iff_exists.mp hθ₂
      obtain ⟨f, hf_ne⟩ := exists_cosineTransform_ne_zero μ χ
      have hf := hall f
      rw [hθ₁, ← hχ, cosineEvalWithZero_zero, cosineEvalWithZero_coe] at hf
      exact hf_ne hf.symm
  · rcases eq_or_ne (θ₂ φ) 0 with hθ₂ | hθ₂
    · exfalso
      obtain ⟨χ, hχ⟩ := WithZero.ne_zero_iff_exists.mp hθ₁
      obtain ⟨f, hf_ne⟩ := exists_cosineTransform_ne_zero μ χ
      have hf := hall f
      rw [← hχ, hθ₂, cosineEvalWithZero_coe, cosineEvalWithZero_zero] at hf
      exact hf_ne hf
    · obtain ⟨χ₁, hχ₁⟩ := WithZero.ne_zero_iff_exists.mp hθ₁
      obtain ⟨χ₂, hχ₂⟩ := WithZero.ne_zero_iff_exists.mp hθ₂
      have hχ_eq : χ₁ = χ₂ := eq_of_forall_cosineTransform_eq μ fun f ↦ by
        have hf := hall f
        rw [← hχ₁, ← hχ₂, cosineEvalWithZero_coe, cosineEvalWithZero_coe] at hf
        exact hf
      rw [← hχ₁, ← hχ₂, hχ_eq]

omit [IsTopologicalAddGroup G] in
/-- Zero-equivalence characterization on restrictions for `L∞`: for any map `θ` representing
`T : Lp ℂ 1 μ →L[ℂ] Lp ℂ ∞ ν` via `cosineEvalWithZero`, `θ` vanishes `(ν.restrict s)`-a.e.
if and only if `T f` vanishes `(ν.restrict s)`-a.e. for every `f : Lp ℂ 1 μ`. -/
theorem ae_eq_zero_restrict_iff_of_cosineEvalWithZero
    (μ : Measure G) [μ.IsAddHaarMeasure] [IsSeparable μ]
    [MeasurableSpace (CosineClass G)] (ν : Measure (CosineClass G))
    (s : Set (CosineClass G))
    {T : Lp ℂ 1 μ →L[ℂ] Lp ℂ ∞ ν}
    {θ : CosineClass G → WithZero (CosineClass G)}
    (hθ : ∀ f : Lp ℂ 1 μ, ∀ᵐ φ ∂ν, T f φ = cosineEvalWithZero μ f (θ φ)) :
    (∀ᵐ φ ∂(ν.restrict s), θ φ = 0) ↔
      ∀ f : Lp ℂ 1 μ, ∀ᵐ φ ∂(ν.restrict s), T f φ = 0 := by
  refine ⟨fun hθ0 f ↦ ?_, fun hT0 ↦ ?_⟩
  · filter_upwards [ae_restrict_of_ae (hθ f), hθ0] with φ hTφ h0
    rw [hTφ, h0, cosineEvalWithZero_zero]
  · refine ae_eq_of_forall_ae_eq_cosineEvalWithZero μ (ν.restrict s)
      (T := (0 : Lp ℂ 1 μ →L[ℂ] Lp ℂ ∞ (ν.restrict s))) (θ₁ := θ) (θ₂ := fun _ ↦ 0)
      (fun f ↦ ?_) (fun f ↦ ?_)
    · filter_upwards [Lp.coeFn_zero ℂ ∞ (ν.restrict s), hT0 f, ae_restrict_of_ae (hθ f)] with
        φ h0 hTf hTφ
      exact h0.trans (hTf.symm.trans hTφ)
    · filter_upwards [Lp.coeFn_zero ℂ ∞ (ν.restrict s)] with φ h0
      exact h0.trans (cosineEvalWithZero_zero μ f).symm

end CharacterizationLpTop

section Witness

private lemma continuous_cosineTransform_realCosine (f : Lp ℂ 1 (volume : Measure ℝ)) :
    Continuous fun y : ℝ ↦ cosineTransform (volume : Measure ℝ) f (CosineClass.realCosine y) := by
  simp_rw [cosineTransform_def, CosineClass.realCosine_apply]
  refine continuous_of_dominated
    (bound := fun x : ℝ ↦ ‖f x‖)
    (fun y ↦ (Lp.aestronglyMeasurable f).mul
      (by fun_prop : Continuous fun x : ℝ ↦ (Real.cos (y * x) : ℂ)).aestronglyMeasurable)
    (fun y ↦ .of_forall fun x ↦ ?_)
    (L1.integrable_coeFn f).norm
    (.of_forall fun x ↦ by fun_prop)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one (y * x))

/-- Concrete intended-domain non-vacuity witness for `characterization_of_cosineTransform_lpTop`:
on `ℝ` with Lebesgue measure, equipping `CosineClass ℝ` with the measurable space induced by
`CosineClass.realCosine` and the pushforward measure
`ν = Measure.map CosineClass.realCosine volume`,
the measure-theoretic cosine transform `T` into `Lp ℂ ∞ ν` is nonzero on `realCosineIntervalL1`,
satisfies `T (cosineConv volume g h) = T g * T h`, and factors almost everywhere through
`cosineEvalWithZero volume` along a map `θ` with `θ =ᵐ[ν] (↑)`. -/
theorem exists_theta_real_cosineTransform_lpTop :
    let _ : MeasurableSpace (CosineClass ℝ) :=
      MeasurableSpace.map CosineClass.realCosine inferInstance
    let ν : Measure (CosineClass ℝ) :=
      Measure.map CosineClass.realCosine (volume : Measure ℝ)
    ∃ (T : Lp ℂ 1 (volume : Measure ℝ) →L[ℂ] Lp ℂ ∞ ν)
      (θ : CosineClass ℝ → WithZero (CosineClass ℝ)),
      T realCosineIntervalL1 ≠ 0 ∧
      (∀ g h : Lp ℂ 1 (volume : Measure ℝ), T (cosineConv volume g h) = T g * T h) ∧
      (∀ g : Lp ℂ 1 (volume : Measure ℝ),
        ∀ᵐ φ ∂ν, T g φ = cosineEvalWithZero volume g (θ φ)) ∧
      θ =ᵐ[ν] fun φ ↦ (φ : WithZero (CosineClass ℝ)) := by
  let _ : MeasurableSpace (CosineClass ℝ) :=
    MeasurableSpace.map CosineClass.realCosine inferInstance
  let ν : Measure (CosineClass ℝ) :=
    Measure.map CosineClass.realCosine (volume : Measure ℝ)
  have hmeas_real : Measurable CosineClass.realCosine := fun _ hs ↦ hs
  have hmemLp (f : Lp ℂ 1 (volume : Measure ℝ)) :
      MemLp (cosineTransform (volume : Measure ℝ) f) ∞ ν := by
    have hmeas : Measurable (cosineTransform (volume : Measure ℝ) f) :=
      (continuous_cosineTransform_realCosine f).measurable
    exact memLp_top_of_bound hmeas.aestronglyMeasurable ‖f‖
      (.of_forall fun χ ↦ norm_cosineTransform_le (volume : Measure ℝ) f χ)
  let T : Lp ℂ 1 (volume : Measure ℝ) →L[ℂ] Lp ℂ ∞ ν :=
    LinearMap.mkContinuous
      { toFun := fun f ↦ (hmemLp f).toLp (cosineTransform (volume : Measure ℝ) f)
        map_add' := fun f g ↦ by
          refine Lp.ext ?_
          filter_upwards [(hmemLp (f + g)).coeFn_toLp, (hmemLp f).coeFn_toLp,
            (hmemLp g).coeFn_toLp,
            Lp.coeFn_add ((hmemLp f).toLp _) ((hmemLp g).toLp _)] with χ hfg hf hg hadd
          rw [hfg, hadd, Pi.add_apply, hf, hg, cosineTransform_add]
        map_smul' := fun c f ↦ by
          refine Lp.ext ?_
          filter_upwards [(hmemLp (c • f)).coeFn_toLp, (hmemLp f).coeFn_toLp,
            Lp.coeFn_smul c ((hmemLp f).toLp _)] with χ hcf hf hsmul
          rw [hcf, RingHom.id_apply, hsmul, Pi.smul_apply, hf, smul_eq_mul, cosineTransform_smul] }
      1 fun f ↦ by
        change ‖(hmemLp f).toLp (cosineTransform (volume : Measure ℝ) f)‖ ≤ 1 * ‖f‖
        rw [one_mul, Lp.norm_toLp,
          eLpNorm_exponent_top (hmemLp f).aestronglyMeasurable]
        exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
          (eLpNormEssSup_le_of_ae_bound (.of_forall fun χ ↦
            norm_cosineTransform_le (volume : Measure ℝ) f χ))).trans_eq
          (ENNReal.toReal_ofReal (norm_nonneg f))
  have hT_ae (f : Lp ℂ 1 (volume : Measure ℝ)) :
      (T f : CosineClass ℝ → ℂ) =ᵐ[ν] cosineTransform (volume : Measure ℝ) f :=
    (hmemLp f).coeFn_toLp
  have hconv : ∀ g h : Lp ℂ 1 (volume : Measure ℝ), T (cosineConv volume g h) = T g * T h :=
    fun g h ↦ by
      refine Lp.ext ?_
      filter_upwards [hT_ae (cosineConv volume g h), hT_ae g, hT_ae h,
        Lp.coeFn_mul (T g) (T h)] with χ hgh hg hh hmul
      rw [hgh, hmul, Pi.mul_apply, hg, hh, cosineTransform_cosineConv]
  obtain ⟨θ, hθ⟩ := characterization_of_cosineTransform_lpTop (volume : Measure ℝ) ν T hconv
  have hf_ne : T realCosineIntervalL1 ≠ 0 := by
    intro hTf0
    have hae0 :
        cosineTransform (volume : Measure ℝ) realCosineIntervalL1 =ᵐ[ν] fun _ ↦ (0 : ℂ) := by
      filter_upwards [hT_ae realCosineIntervalL1, hTf0 ▸ Lp.coeFn_zero ℂ ∞ ν] with φ h1 h2
      exact h1.symm.trans h2
    let U : Set ℝ :=
      {y : ℝ |
        cosineTransform (volume : Measure ℝ) realCosineIntervalL1 (CosineClass.realCosine y) ≠ 0}
    have hU_open : IsOpen U :=
      isOpen_ne_fun (continuous_cosineTransform_realCosine realCosineIntervalL1) continuous_const
    have hpre_zero : (volume : Measure ℝ) U = 0 := by
      have hsc : ν {φ : CosineClass ℝ |
          cosineTransform (volume : Measure ℝ) realCosineIntervalL1 φ ≠ 0} = 0 := hae0
      have hmeas_set : MeasurableSet {φ : CosineClass ℝ |
          cosineTransform (volume : Measure ℝ) realCosineIntervalL1 φ ≠ 0} :=
        (isClosed_eq (continuous_cosineTransform_realCosine realCosineIntervalL1)
          continuous_const).isOpen_compl.measurableSet
      change (volume : Measure ℝ) (CosineClass.realCosine ⁻¹' {φ : CosineClass ℝ |
          cosineTransform (volume : Measure ℝ) realCosineIntervalL1 φ ≠ 0}) = 0
      rw [← Measure.map_apply hmeas_real hmeas_set]
      exact hsc
    have h1_mem : (1 : ℝ) ∈ U := by
      simpa only [U, Set.mem_ofPred_eq, cosineTransformLpTop_apply] using
        cosineTransformLpTop_realCosineIntervalL1_ne_zero
    exact (hU_open.measure_pos (volume : Measure ℝ) ⟨1, h1_mem⟩).ne' hpre_zero
  have hθ_ae : θ =ᵐ[ν] fun φ ↦ (φ : WithZero (CosineClass ℝ)) :=
    ae_eq_of_forall_ae_eq_cosineEvalWithZero (volume : Measure ℝ) ν hθ fun g ↦ by
      filter_upwards [hT_ae g] with φ hφ
      simpa only [cosineEvalWithZero_coe] using hφ
  exact ⟨T, θ, hf_ne, hconv, hθ, hθ_ae⟩

end Witness

end Papers.arxiv_2208_09654
