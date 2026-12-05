module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laya Ghodrati, Victor M. Panaretos,
   "Minimax Rate for Optimal Transport Regression Between Distributions", arXiv:2206.01447v1,
   https://arxiv.org/abs/2206.01447. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.ChannelCapacity
public import PaperLib.InformationTheory.KullbackLeibler.MixtureCovering

import PaperLib.Statistics.HighDimensional.MetricFano

/-!
# Appendix: Generalized Fano Inequality and Yang–Barron Mutual Information Bound

Formalization of Section 4 (`Appendix: Fano's Method`) of `arXiv:2206.01447v1`, following
Wainwright (2019), Proposition 15.2 and Lemma 15.5:
1. `generalMinimaxRisk`: the $\rho$-minimax risk
   $\inf_{\hat{\theta}} \sup_{\mathbb{P}} \mathbb{E}[\Phi(\rho(\hat{\theta}, \theta(\mathbb{P})))]$.
2. `IsUniformMixtureChannel` and `mutualInfoRV_uniformMixture_eq`: when $J$ is uniformly
   distributed over $\{1, \dots, M\}$ and $(Z \mid J = j) \sim Q_j$, the mutual information
   $I(Z; J)$ equals the average relative entropy $\frac{1}{M}\sum_{j=1}^M D(Q_j \Vert \bar{Q})$
   to the uniform mixture $\bar{Q} = \frac{1}{M}\sum_{j=1}^M Q_j$.
3. `generalized_fano_inequality`: for any $2\delta$-separated family
   $\{\theta^1, \dots, \theta^M\}$ in a semimetric $\rho$ and any non-decreasing function
   $\Phi : [0, \infty) \to [0, \infty)$,
   $$\mathfrak{M}(\theta(\mathcal{P}); \Phi \circ \rho) \ge
     \Phi(\delta)\left\{1 - \frac{I(Z; J) + \log 2}{\log M}\right\}.$$
4. `IsSqrtKLCover`, `sqrtKLCoveringNumber`, and `yang_barron_mutualInfo_le`: if $\mathcal{P}$
admits an $\epsilon$-cover of size $N_{KL}$ in
   square-root KL divergence, then $I(Z; J) \le \epsilon^2 + \log N_{KL}$.

## Main declarations

- `generalMinimaxRisk`: minimax risk $\mathfrak{M}(\theta(\mathcal{P}); \Phi \circ \rho)$.
- `IsUniformMixtureChannel`, `mutualInfoRV_uniformMixture_eq`: uniform-prior mixture channel and
  mutual information identity.
- `generalized_fano_inequality`: generalized Fano minimax lower bound.
- `IsSqrtKLCover`, `sqrtKLCoveringNumber`, `yang_barron_mutualInfo_le`: square-root KL covering
  and Yang–Barron mutual-information bound.

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2206.01447v1`), Section 4:
- Line 253: `generalMinimaxRisk`.
- Theorem  (lines 256–262): `generalized_fano_inequality`.
- Lemma  (lines 267–273): `IsSqrtKLCover`, `sqrtKLCoveringNumber`,
  `yang_barron_mutualInfo_le`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2206_01447

/-! ### 1. General Minimax Risk and Uniform Mixture Channels -/

section MinimaxAndMixture

variable {ι 𝒵 Θ Ω : Type*} [MeasurableSpace 𝒵] [MeasurableSpace Θ] [MeasurableSpace Ω]

/-- The $\rho$-minimax risk
$\inf_{\hat{\theta}} \sup_{\mathbb{P}}
  \mathbb{E}_{\mathbb{P}}[\Phi(\rho(\hat{\theta}(Z), \theta(\mathbb{P})))]$
over a family of probability distributions indexed by $i \in \iota$. -/
@[expose] def generalMinimaxRisk (P : ι → Measure 𝒵) (θ : ι → Θ) (ρ : Θ → Θ → ℝ)
    (Φ : ℝ → ℝ) : ℝ :=
  sInf {R : ℝ | ∃ (est : 𝒵 → Θ), Measurable est ∧
    (∀ i, Integrable (fun z ↦ Φ (ρ (est z) (θ i))) (P i)) ∧
    R = sSup {E : ℝ | ∃ i, E = ∫ z, Φ (ρ (est z) (θ i)) ∂(P i)}}

/-- Joint probability law specification for a uniform index $J \in \mathrm{Fin}\,M$ and observation
$Z \in \mathcal{Z}$ with conditional distribution $(Z \mid J = j) \sim Q_j$. -/
structure IsUniformMixtureChannel {M : ℕ} (P : Measure Ω) (J : Ω → Fin M) (Z : Ω → 𝒵)
    (Q : Fin M → Measure 𝒵) : Prop where
  /-- Measurability of the index variable $J$. -/
  measurable_J : Measurable J
  /-- Measurability of the observation variable $Z$. -/
  measurable_Z : Measurable Z
  /-- Each conditional law $Q_j$ is a probability measure. -/
  isProb_Q : ∀ j, IsProbabilityMeasure (Q j)
  /-- Joint rectangle probability $\mathbb{P}(J = j, Z \in B) = M^{-1} Q_j(B)$. -/
  prob_inter : ∀ (j : Fin M) {B : Set 𝒵}, MeasurableSet B →
    P (J ⁻¹' {j} ∩ Z ⁻¹' B) = (M : ℝ≥0∞)⁻¹ * Q j B

/-- The discrete uniform probability measure on `Fin M`. -/
def finUniformMeasure (M : ℕ) : Measure (Fin M) :=
  InformationTheory.uniformMixture Finset.univ (fun j : Fin M ↦ Measure.dirac j)

/-- Evaluation of `finUniformMeasure M` on any measurable set. -/
@[simp, grind =]
theorem finUniformMeasure_apply (M : ℕ) (A : Set (Fin M)) :
    finUniformMeasure M A = (M : ℝ≥0∞)⁻¹ * ∑ j : Fin M, Measure.dirac j A := by
  simp [finUniformMeasure, uniformMixture_apply]

/-- Singleton mass of `finUniformMeasure M`. -/
theorem finUniformMeasure_singleton (M : ℕ) (j : Fin M) :
    finUniformMeasure M {j} = (M : ℝ≥0∞)⁻¹ := by
  rw [finUniformMeasure_apply]
  have hsum : (∑ i : Fin M, Measure.dirac i ({j} : Set (Fin M))) = 1 := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij; simp [hij]
    · intro hj; exact False.elim (hj (Finset.mem_univ j))
  rw [hsum, mul_one]

/-- For $1 \le M$, `finUniformMeasure M` is a probability measure. -/
theorem isProbabilityMeasure_finUniformMeasure {M : ℕ} (hM : 1 ≤ M) :
    IsProbabilityMeasure (finUniformMeasure M) := by
  have : Nonempty (Fin M) := ⟨⟨0, by omega⟩⟩
  exact isProbabilityMeasure_uniformMixture Finset.univ_nonempty (fun _ _ ↦ inferInstance)

/-- The Markov kernel $j \mapsto Q_j$ on the discrete index space `Fin M`. -/
def finIndexKernel {M : ℕ} (Q : Fin M → Measure 𝒵) : Kernel (Fin M) 𝒵 where
  toFun := Q
  measurable' := measurable_of_countable Q

/-- Application of `finIndexKernel Q` to an index `j`. -/
@[simp, grind =]
theorem finIndexKernel_apply {M : ℕ} (Q : Fin M → Measure 𝒵) (j : Fin M) :
    finIndexKernel Q j = Q j := by
  rfl

/-- When each $Q_j$ is a probability measure, `finIndexKernel Q` is a Markov kernel. -/
theorem isMarkovKernel_finIndexKernel {M : ℕ} {Q : Fin M → Measure 𝒵}
    (hQ : ∀ j, IsProbabilityMeasure (Q j)) : IsMarkovKernel (finIndexKernel Q) :=
  ⟨fun j ↦ hQ j⟩

/-- Pushing `finUniformMeasure M` forward through `finIndexKernel Q` produces the uniform
mixture `uniformMixture Finset.univ Q`. -/
theorem finIndexKernel_comp_finUniformMeasure (M : ℕ) (Q : Fin M → Measure 𝒵) :
    finIndexKernel Q ∘ₘ finUniformMeasure M = uniformMixture Finset.univ Q := by
  ext B hB
  rw [Measure.bind_apply hB (finIndexKernel Q).aemeasurable, lintegral_fintype,
    uniformMixture_apply, Finset.card_univ, Fintype.card_fin, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [finUniformMeasure_singleton, mul_comm]
  rfl

/-- The joint pushforward law $P.\mathrm{map}\,(J, Z)$ of a uniform mixture channel equals the
semi-direct product `finUniformMeasure M ⊗ₘ finIndexKernel Q`. -/
theorem map_prod_eq_compProd {M : ℕ} (hM : 1 ≤ M) {P : Measure Ω} [IsProbabilityMeasure P]
    {J : Ω → Fin M} {Z : Ω → 𝒵} {Q : Fin M → Measure 𝒵}
    (hch : IsUniformMixtureChannel P J Z Q) :
    P.map (fun ω ↦ (J ω, Z ω)) = finUniformMeasure M ⊗ₘ finIndexKernel Q := by
  have h1 : IsProbabilityMeasure (finUniformMeasure M) := isProbabilityMeasure_finUniformMeasure hM
  have h2 : IsMarkovKernel (finIndexKernel Q) := isMarkovKernel_finIndexKernel hch.isProb_Q
  have h3 : IsProbabilityMeasure (P.map (fun ω ↦ (J ω, Z ω))) :=
    ⟨by rw [Measure.map_apply (hch.measurable_J.prodMk hch.measurable_Z) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  refine Measure.ext_prod fun {A B} hA hB ↦ ?_
  classical
  let sA : Finset (Fin M) := Finset.univ.filter fun j ↦ j ∈ A
  rw [Measure.compProd_apply (hA.prod hB), lintegral_fintype,
    Measure.map_apply (hch.measurable_J.prodMk hch.measurable_Z) (hA.prod hB)]
  have hpre : (fun ω ↦ (J ω, Z ω)) ⁻¹' (A ×ˢ B) =
      ⋃ j ∈ sA, (J ⁻¹' {j} ∩ Z ⁻¹' B) := by
    ext ω; simp [sA]
  have hdisj : (sA : Set (Fin M)).PairwiseDisjoint
      fun j ↦ J ⁻¹' {j} ∩ Z ⁻¹' B := by
    intro i _ j _ hij
    rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2
    exact hij (h1.1.symm.trans h2.1)
  rw [hpre, measure_biUnion_finset hdisj (fun j _ ↦
    (hch.measurable_J (measurableSet_singleton j)).inter (hch.measurable_Z hB))]
  simp_rw [hch.prob_inter _ hB]
  rw [← Finset.sum_subset (Finset.subset_univ sA)]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjA : j ∈ A := (Finset.mem_filter.mp hj).2
    have hmk : Prod.mk j ⁻¹' (A ×ˢ B) = B := by ext z; simp [hjA]
    rw [finUniformMeasure_singleton, mul_comm]
    simp [finIndexKernel, hmk]
  · intro j _ hj
    have hjA : j ∉ A := fun h ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
    have hmk : Prod.mk j ⁻¹' (A ×ˢ B) = ∅ := by ext z; simp [hjA]
    simp [finIndexKernel, hmk]

/-- **Mutual information identity for uniform mixture channels**: if $J$ is uniform on
$\{1, \dots, M\}$ and $(Z \mid J = j) \sim Q_j$, then
$$I(Z; J) = \frac{1}{M} \sum_{j=1}^M D(Q_j \Vert \bar{Q}),
  \qquad \bar{Q} = \frac{1}{M}\sum_{j=1}^M Q_j.$$ -/
theorem mutualInfoRV_uniformMixture_eq {M : ℕ} (hM : 1 ≤ M) {P : Measure Ω}
    [IsProbabilityMeasure P] {J : Ω → Fin M} {Z : Ω → 𝒵} {Q : Fin M → Measure 𝒵}
    (hch : IsUniformMixtureChannel P J Z Q) :
    mutualInfoRV Z J P =
      (M : ℝ≥0∞)⁻¹ * ∑ j : Fin M, klDiv (Q j) (uniformMixture Finset.univ Q) := by
  have h1 : IsProbabilityMeasure (finUniformMeasure M) := isProbabilityMeasure_finUniformMeasure hM
  have h2 : IsMarkovKernel (finIndexKernel Q) := isMarkovKernel_finIndexKernel hch.isProb_Q
  rw [mutualInfoRV_comm hch.measurable_Z.aemeasurable hch.measurable_J.aemeasurable,
    mutualInfoRV_def, map_prod_eq_compProd hM hch,
    ← channelMutualInfo_def,
    channelMutualInfo_eq_lintegral_klDiv (finUniformMeasure M) (finIndexKernel Q),
    finIndexKernel_comp_finUniformMeasure M Q, lintegral_fintype, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [finUniformMeasure_singleton, mul_comm]
  rfl

/-! ### 2. Generalized Fano Inequality and
Yang–Barron Method -/

/-- **Theorem (, Generalized Fano's inequality, Wainwright 2019, Prop. 15.2)**:
Let $\{\theta^1, \dots, \theta^M\}$ be a $2\delta$-separated family in a semimetric $\rho$, let $J$
be uniformly distributed on $\{1, \dots, M\}$, and let $(Z \mid J = j) \sim Q_j$. Then for any
non-decreasing function $\Phi : [0, \infty) \to [0, \infty)$, the minimax risk satisfies
$$\mathfrak{M}(\theta(\mathcal{P}); \Phi \circ \rho) \ge
  \Phi(\delta)\left\{1 - \frac{I(Z; J) + \log 2}{\log M}\right\}.$$ -/
theorem generalized_fano_inequality {M : ℕ} (hM : 2 ≤ M)
    {P : Measure Ω} [IsProbabilityMeasure P] {J : Ω → Fin M} {Z : Ω → 𝒵}
    {Q : Fin M → Measure 𝒵} (hch : IsUniformMixtureChannel P J Z Q)
    (θ : Fin M → Θ) (ρ : Θ → Θ → ℝ)
    (hρ_nn : ∀ x y, 0 ≤ ρ x y) (hρ_symm : ∀ x y, ρ x y = ρ y x)
    (hρ_tri : ∀ x y z, ρ x z ≤ ρ x y + ρ y z)
    (hρ_meas : ∀ j, Measurable fun y ↦ ρ (θ j) y)
    {δ : ℝ} (hδ : 0 < δ) (hsep : ∀ j k, j ≠ k → 2 * δ ≤ ρ (θ j) (θ k))
    {Φ : ℝ → ℝ} (hΦ_mono : Monotone Φ) (hΦ_nn : ∀ t, 0 ≤ t → 0 ≤ Φ t) :
    Φ δ * (1 - ((mutualInfoRV Z J P).toReal + Real.log 2) / Real.log M) ≤
      generalMinimaxRisk Q θ ρ Φ := by
  have hQ_prob := hch.isProb_Q
  have hne : Nonempty (Fin M) := ⟨⟨0, by omega⟩⟩
  let Qbar : Measure 𝒵 := uniformMixture Finset.univ Q
  have hQbar : IsProbabilityMeasure Qbar :=
    isProbabilityMeasure_uniformMixture Finset.univ_nonempty (fun j _ ↦ hQ_prob j)
  have hkl_fin : ∀ j : Fin M, klDiv (Q j) Qbar ≠ ∞ := fun j ↦
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (klDiv_uniformMixture_self_le (Finset.mem_univ j) (fun i _ ↦ hQ_prob i))
  have hMI_eq : (mutualInfoRV Z J P).toReal =
      (∑ j : Fin M, (klDiv (Q j) Qbar).toReal) / M := by
    rw [mutualInfoRV_uniformMixture_eq (by omega) hch,
      ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      ENNReal.toReal_sum (fun j _ ↦ hkl_fin j), inv_mul_eq_div]
  let ρₑ : Θ → Θ → ℝ≥0∞ := fun x y ↦ ENNReal.ofReal (ρ x y)
  have hρₑ_symm : ∀ x y, ρₑ x y = ρₑ y x := fun x y ↦ by simp [ρₑ, hρ_symm x y]
  have hρₑ_tri : ∀ x y z, ρₑ x z ≤ ρₑ x y + ρₑ y z := fun x y z ↦ by
    simp only [ρₑ]
    rw [← ENNReal.ofReal_add (hρ_nn x y) (hρ_nn y z)]
    exact ENNReal.ofReal_le_ofReal (hρ_tri x y z)
  have hρₑ_meas : ∀ j, Measurable fun y ↦ ρₑ (θ j) y := fun j ↦ (hρ_meas j).ennreal_ofReal
  have hsep' : ∀ j ∈ (Finset.univ : Finset (Fin M)), ∀ k ∈ (Finset.univ : Finset (Fin M)),
      j ≠ k → ENNReal.ofReal (2 * δ) ≤ ρₑ (θ j) (θ k) := fun j _ k _ hne ↦
    ENNReal.ofReal_le_ofReal (hsep j k hne)
  have hΦ_nonneg : 0 ≤ Φ δ := hΦ_nn δ hδ.le
  refine le_csInf ?_ ?_
  · refine ⟨sSup {E : ℝ | ∃ j : Fin M, E = ∫ z, Φ (ρ (θ ⟨0, by omega⟩) (θ j)) ∂(Q j)},
      fun _ ↦ θ ⟨0, by omega⟩, measurable_const, fun j ↦ integrable_const _, rfl⟩
  · rintro R ⟨est, hest, hint, rfl⟩
    let κ : Kernel 𝒵 Θ := Kernel.deterministic est hest
    have hball : 1 - (((∑ j : Fin M, (klDiv (Q j) Qbar).toReal) /
        (Finset.univ : Finset (Fin M)).card + Real.log 2) /
          Real.log (Finset.univ : Finset (Fin M)).card) ≤
        1 - (∑ j : Fin M, (κ ∘ₘ Q j).real {y : Θ | ρₑ (θ j) y < ENNReal.ofReal (2 * δ / 2)}) /
          (Finset.univ : Finset (Fin M)).card :=
      fano_finset_avg_ball_miss_ge (by simp; omega) (fun j _ ↦ hQ_prob j)
        hρₑ_symm hρₑ_tri (fun j _ ↦ hρₑ_meas j) hsep' Qbar (fun j _ ↦ hkl_fin j) κ
    have htwo : 2 * δ / 2 = δ := mul_div_cancel_left₀ δ two_ne_zero
    simp only [Finset.card_univ, Fintype.card_fin, htwo] at hball
    rw [← hMI_eq] at hball
    have hmarkov : ∀ j : Fin M,
        Φ δ * (1 - (κ ∘ₘ Q j).real {y : Θ | ρₑ (θ j) y < ENNReal.ofReal δ}) ≤
          ∫ z, Φ (ρ (est z) (θ j)) ∂(Q j) := by
      intro j
      have hcomp : κ ∘ₘ Q j = (Q j).map est := Measure.deterministic_comp_eq_map hest
      have hset : {y : Θ | ρₑ (θ j) y < ENNReal.ofReal δ} = {y : Θ | ρ y (θ j) < δ} := by
        ext y
        simp only [Set.mem_ofPred_eq, ρₑ, hρ_symm (θ j) y]
        exact ENNReal.ofReal_lt_ofReal_iff hδ
      rw [hcomp, hset]
      have hmeas_lt : MeasurableSet {y : Θ | ρ y (θ j) < δ} :=
        measurableSet_lt (by simpa only [hρ_symm] using hρ_meas j) measurable_const
      have hmap_prob : IsProbabilityMeasure ((Q j).map est) :=
        ⟨by rw [Measure.map_apply hest MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
      have hcompl : 1 - ((Q j).map est).real {y : Θ | ρ y (θ j) < δ} =
          ((Q j).map est).real {y : Θ | δ ≤ ρ y (θ j)} := by
        have hcompl_eq : {y : Θ | δ ≤ ρ y (θ j)} = {y : Θ | ρ y (θ j) < δ}ᶜ := by
          ext y; simp
        rw [hcompl_eq, Measure.real_def, Measure.real_def,
          measure_compl hmeas_lt (measure_ne_top _ _)]
        simp [ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top]
      rw [hcompl]
      have hmeas_ge : MeasurableSet {z : 𝒵 | δ ≤ ρ (est z) (θ j)} :=
        measurableSet_le measurable_const
          (Measurable.comp (g := fun y ↦ ρ y (θ j))
            (by simpa only [hρ_symm] using hρ_meas j) hest)
      have hmap_apply : ((Q j).map est).real {y : Θ | δ ≤ ρ y (θ j)} =
          (Q j).real {z : 𝒵 | δ ≤ ρ (est z) (θ j)} := by
        rw [Measure.real_def, Measure.map_apply hest
          (measurableSet_le measurable_const (by simpa only [hρ_symm] using hρ_meas j)),
          Measure.real_def]
        rfl
      rw [hmap_apply]
      calc Φ δ * (Q j).real {z : 𝒵 | δ ≤ ρ (est z) (θ j)}
          = ∫ z in {z : 𝒵 | δ ≤ ρ (est z) (θ j)}, Φ δ ∂(Q j) := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ z in {z : 𝒵 | δ ≤ ρ (est z) (θ j)}, Φ (ρ (est z) (θ j)) ∂(Q j) := by
            refine setIntegral_mono_on (integrableOn_const (hs := measure_ne_top _ _))
              (hint j).integrableOn hmeas_ge fun z hz ↦ hΦ_mono hz
        _ ≤ ∫ z, Φ (ρ (est z) (θ j)) ∂(Q j) :=
            setIntegral_le_integral (hint j)
              (Filter.Eventually.of_forall fun z ↦ hΦ_nn _ (hρ_nn _ _))
    have hbdd : BddAbove {E : ℝ | ∃ j : Fin M, E = ∫ z, Φ (ρ (est z) (θ j)) ∂(Q j)} :=
      (Set.finite_range fun j : Fin M ↦ ∫ z, Φ (ρ (est z) (θ j)) ∂(Q j)).bddAbove.mono
        (by rintro _ ⟨j, rfl⟩; exact ⟨j, rfl⟩)
    have havg_le_sup : (∑ j : Fin M, ∫ z, Φ (ρ (est z) (θ j)) ∂(Q j)) / M ≤
        sSup {E : ℝ | ∃ j : Fin M, E = ∫ z, Φ (ρ (est z) (θ j)) ∂(Q j)} := by
      rw [div_le_iff₀ (by exact_mod_cast (by omega : 0 < M))]
      calc ∑ j : Fin M, ∫ z, Φ (ρ (est z) (θ j)) ∂(Q j)
          ≤ ∑ _j : Fin M, sSup {E : ℝ | ∃ j : Fin M, E = ∫ z, Φ (ρ (est z) (θ j)) ∂(Q j)} :=
            Finset.sum_le_sum fun j _ ↦ le_csSup hbdd ⟨j, rfl⟩
        _ = sSup {E : ℝ | ∃ j : Fin M, E = ∫ z, Φ (ρ (est z) (θ j)) ∂(Q j)} * (M : ℝ) := by
            simp [mul_comm]
    have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    calc Φ δ * (1 - ((mutualInfoRV Z J P).toReal + Real.log 2) / Real.log M)
        ≤ Φ δ * (1 - (∑ j : Fin M, (κ ∘ₘ Q j).real {y : Θ | ρₑ (θ j) y < ENNReal.ofReal δ}) / M) :=
          mul_le_mul_of_nonneg_left hball hΦ_nonneg
      _ = (∑ j : Fin M,
          Φ δ * (1 - (κ ∘ₘ Q j).real {y : Θ | ρₑ (θ j) y < ENNReal.ofReal δ})) / M := by
          rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hMne]
      _ ≤ (∑ j : Fin M, ∫ z, Φ (ρ (est z) (θ j)) ∂(Q j)) / M :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum fun j _ ↦ hmarkov j) (Nat.cast_nonneg M)
      _ ≤ sSup {E : ℝ | ∃ j : Fin M, E = ∫ z, Φ (ρ (est z) (θ j)) ∂(Q j)} := havg_le_sup

/-- A finite $\epsilon$-cover of a family of probability measures $\{Q_j\}_{j \in \mathrm{Fin}\,M}$
in the square-root Kullback–Leibler divergence $\sqrt{D(Q_j \Vert R_l)} \le \epsilon$. -/
@[expose] def IsSqrtKLCover {M : ℕ} (Q : Fin M → Measure 𝒵) (ε : ℝ)
    (C : Finset (Measure 𝒵)) : Prop :=
  (∀ R ∈ C, IsProbabilityMeasure R) ∧
  ∀ j : Fin M, ∃ R ∈ C, klDiv (Q j) R ≠ ∞ ∧ Real.sqrt (klDiv (Q j) R).toReal ≤ ε

/-- The square-root KL covering number $N_{KL}(\epsilon; \{Q_j\})$ as the minimal cardinality of a
finite square-root KL $\epsilon$-cover. -/
@[expose] def sqrtKLCoveringNumber {M : ℕ} (Q : Fin M → Measure 𝒵) (ε : ℝ) : ℕ∞ :=
  sInf ((fun C : Finset (Measure 𝒵) ↦ (C.card : ℕ∞)) '' {C | IsSqrtKLCover Q ε C})

/-- **Lemma (, Yang–Barron method, Wainwright 2019, Lemma 15.5)**:
If $\{Q_j\}_{j \in \mathrm{Fin}\,M}$ admits a finite square-root KL $\epsilon$-cover $C$ with
$\epsilon \ge 0$, then the mutual information $I(Z; J)$ of the uniform mixture channel satisfies
$$I(Z; J) \le \epsilon^2 + \log |C|.$$ -/
theorem yang_barron_mutualInfo_le {M : ℕ} (hM : 1 ≤ M)
    {P : Measure Ω} [IsProbabilityMeasure P] {J : Ω → Fin M} {Z : Ω → 𝒵}
    {Q : Fin M → Measure 𝒵} (hch : IsUniformMixtureChannel P J Z Q)
    {ε : ℝ} (hε : 0 ≤ ε) {C : Finset (Measure 𝒵)} (hC : IsSqrtKLCover Q ε C) :
    (mutualInfoRV Z J P).toReal ≤ ε ^ 2 + Real.log C.card := by
  have hne : Nonempty (Fin M) := ⟨⟨0, by omega⟩⟩
  have hkl_fin : ∀ j : Fin M, klDiv (Q j) (uniformMixture Finset.univ Q) ≠ ∞ := fun j ↦
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (klDiv_uniformMixture_self_le (Finset.mem_univ j) (fun i _ ↦ hch.isProb_Q i))
  have hMI_eq : (mutualInfoRV Z J P).toReal =
      (∑ j ∈ (Finset.univ : Finset (Fin M)),
        (klDiv (Q j) (uniformMixture Finset.univ Q)).toReal) /
        (Finset.univ : Finset (Fin M)).card := by
    rw [mutualInfoRV_uniformMixture_eq hM hch,
      ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      ENNReal.toReal_sum (fun j _ ↦ hkl_fin j), inv_mul_eq_div,
      Finset.card_univ, Fintype.card_fin]
  have hcover_sq : ∀ j ∈ (Finset.univ : Finset (Fin M)), ∃ R ∈ C,
      klDiv (Q j) R ≠ ∞ ∧ (klDiv (Q j) R).toReal ≤ ε ^ 2 := by
    intro j _
    obtain ⟨R, hRC, hfin, hsqrt⟩ := hC.2 j
    refine ⟨R, hRC, hfin, ?_⟩
    have hnn : 0 ≤ (klDiv (Q j) R).toReal := ENNReal.toReal_nonneg
    calc (klDiv (Q j) R).toReal = Real.sqrt (klDiv (Q j) R).toReal ^ 2 :=
          (Real.sq_sqrt hnn).symm
      _ ≤ ε ^ 2 := sq_le_sq.mpr (by rwa [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg hε])
  rw [hMI_eq, add_comm]
  exact avg_klDiv_uniformMixture_self_le_log_add Finset.univ_nonempty
    (fun j _ ↦ hch.isProb_Q j) hC.1 hcover_sq

end MinimaxAndMixture

end Papers.arxiv_2206_01447
