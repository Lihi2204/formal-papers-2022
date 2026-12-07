module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John T. Griesmer, Anh N. Le, Thái Hoàng Lê,
   "Bohr sets in sumsets II: countable abelian groups", arXiv:2207.04150 (v3),
   https://arxiv.org/abs/2207.04150, DOI: https://doi.org/10.1017/fms.2023.49. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Amenable.CompactDensity
public import PaperLib.Topology.Algebra.Group.BohrCompactification
public import TauCeti.GroupTheory.Amenable.Discrete

import TauCeti.MeasureTheory.Integral.RieszMarkovKakutani.Compact

/-!
# Radon–Nikodym Densities of Invariant Means on Compact Closures

Formalization of Section 4 of Griesmer–Le–Lê, *Bohr sets in sumsets II: countable abelian groups*
(`arXiv:2207.04150v3`), associating to `f : G → [0, 1]` on a discrete abelian group `G`, an
invariant mean `ν`, and a dense-range homomorphism `τ : G →ₜ+ K` into a compact abelian group `K`
its Radon–Nikodym density `ρ_f^ν : K → [0, 1]`.

## Main declarations
* `IsRnDensityOf`, `isRnDensityOf_iff_real`, `isRnDensityOf_rnDensity`,
  `isRnDensityOf_setRnDensity`, `isRnDensityOf_iff_ae_eq_rnDensity`, `exists_unique_rnDensity`:
  Definition 4.1, existence, and `m_K`-a.e. uniqueness.
* `lem_uniqueness_Bohr`, `lem_uniqueness_Bohr_complex`, `eq_rnMeasure_of_integral_eq`,
  `lem_AbsCont`: Lemmas 4.2 and 4.3.
* `lem_supp_rho_A`, `cor_sum_rho_1`, `cor_sum_rho_1_cover`: Lemmas 4.4
  and 4.5.
* `conjCharComplexUCB`, `claim_PsiForm_discrete`, `claim_PsiForm_compact`, `claim_ChiForm`,
  `lem_SurjectiveRho`, `lem_SurjectiveRho_bohr`, `cor_right_containment`,
  `bohr_char_closure_endomorphism`, `bohr_char_closure_range`, `cor_right_containment_bohr`:
  Lemma 4.6, Claims 4.8 and
  4.9, Corollary 4.10, and Bohr
  specializations.
* `setRnDensity_even_int_zmodTwo`: concrete witness on `ℤ → ZMod 2`.

## Source correspondence
`main.tex` Section 4: `\label{def:rn}` through
`\label{cor:right_containment}`, and the Bohr character-closure verification (lines 2039–2040).
-/

public section
noncomputable section

namespace Papers.arxiv_2207_04150

open Complex Filter Function MeasureTheory Set Topology TauCeti TopologicalAddGroup
open scoped BoundedContinuousFunction BigOperators ENNReal Pointwise

/-! ### §4.1 Definition and Existence of Radon–Nikodym Densities -/

section DefSpecification

variable {G K : Type*} [AddCommGroup G] [TopologicalSpace G] [DiscreteTopology G]
  [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]

/-- Specification predicate for **Definition 4.1**: a Borel measurable function
`ρ : K → ℝ` taking values in `[0, 1]` is a Radon–Nikodym density associated with `f : G → [0, 1]`,
dense-range `τ : G →ₜ+ K`, and mean `ν` on `G` if
`ν ((h ∘ τ) · f) = ∫ x, h x * ρ x ∂m_K` for every continuous `h : K → ℂ`. -/
def IsRnDensityOf (τ : G →ₜ+ K) (ν : Mean (Multiplicative G))
    (f : G → ℝ) (hf : ∀ g : G, f g ∈ Set.Icc (0 : ℝ) 1) (ρ : K → ℝ) : Prop :=
  Measurable ρ ∧ (∀ x : K, ρ x ∈ Set.Icc (0 : ℝ) 1) ∧
    ∀ h : C(K, ℂ),
      ν.toComplexMean
          (ComplexUCB.compAddDenseHom τ h * ComplexUCB.ofReal (UCB.ofAddUnit f hf)) =
        ∫ x, h x * (ρ x : ℂ) ∂(addHaarProb K)

/-- Definitional expansion of `IsRnDensityOf`. -/
theorem isRnDensityOf_def (τ : G →ₜ+ K) (ν : Mean (Multiplicative G))
    (f : G → ℝ) (hf : ∀ g : G, f g ∈ Set.Icc (0 : ℝ) 1) (ρ : K → ℝ) :
    IsRnDensityOf τ ν f hf ρ ↔
      Measurable ρ ∧ (∀ x : K, ρ x ∈ Set.Icc (0 : ℝ) 1) ∧
        ∀ h : C(K, ℂ),
          ν.toComplexMean
              (ComplexUCB.compAddDenseHom τ h * ComplexUCB.ofReal (UCB.ofAddUnit f hf)) =
            ∫ x, h x * (ρ x : ℂ) ∂(addHaarProb K) :=
  Iff.rfl

private lemma memLp_of_measurable_Icc {ρ : K → ℝ} (hmeas : Measurable ρ)
    (hIcc : ∀ x : K, ρ x ∈ Set.Icc (0 : ℝ) 1) : MemLp ρ 2 (addHaarProb K) :=
  MemLp.of_bound hmeas.aestronglyMeasurable 1 <| Eventually.of_forall fun x ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (hIcc x).1]; exact (hIcc x).2

private lemma integral_complex_split_Icc {ρ : K → ℝ} (hmeas : Measurable ρ)
    (hIcc : ∀ x : K, ρ x ∈ Set.Icc (0 : ℝ) 1) (h : C(K, ℂ)) :
    ∫ x, h x * (ρ x : ℂ) ∂(addHaarProb K) =
      ((∫ x, (h x).re * ρ x ∂(addHaarProb K) : ℝ) : ℂ) +
        ((∫ x, (h x).im * ρ x ∂(addHaarProb K) : ℝ) : ℂ) * Complex.I := by
  let hre : C(K, ℝ) := ⟨fun x ↦ (h x).re, Complex.continuous_re.comp h.continuous⟩
  let him : C(K, ℝ) := ⟨fun x ↦ (h x).im, Complex.continuous_im.comp h.continuous⟩
  have hint : ∀ g : C(K, ℝ), Integrable (fun x ↦ g x * ρ x) (addHaarProb K) := fun g ↦
    ((memLp_of_measurable_Icc hmeas hIcc).integrable one_le_two).bdd_mul (c := ‖g‖)
      g.continuous.aestronglyMeasurable (Eventually.of_forall fun x ↦ g.norm_coe_le_norm x)
  have h1 : Integrable (fun x ↦ ((hre x * ρ x : ℝ) : ℂ)) (addHaarProb K) := (hint hre).ofReal
  have h2 : Integrable (fun x ↦ ((him x * ρ x : ℝ) : ℂ) * Complex.I) (addHaarProb K) :=
    (hint him).ofReal.mul_const Complex.I
  rw [show (fun x ↦ h x * (ρ x : ℂ)) = fun x ↦
      ((hre x * ρ x : ℝ) : ℂ) + ((him x * ρ x : ℝ) : ℂ) * Complex.I from
      funext fun x ↦ Complex.ext (by simp [hre, him]) (by simp [hre, him]),
    integral_add h1 h2, integral_mul_const,
    show (∫ x, ((hre x * ρ x : ℝ) : ℂ) ∂(addHaarProb K)) =
      ((∫ x, hre x * ρ x ∂(addHaarProb K) : ℝ) : ℂ) from integral_ofReal,
    show (∫ x, ((him x * ρ x : ℝ) : ℂ) ∂(addHaarProb K)) =
      ((∫ x, him x * ρ x ∂(addHaarProb K) : ℝ) : ℂ) from integral_ofReal]
  rfl

/-- Real test-function characterization of `IsRnDensityOf`: testing against all `h ∈ C(K, ℂ)` is
equivalent to testing against all real-valued `h ∈ C(K, ℝ)`. -/
theorem isRnDensityOf_iff_real (τ : G →ₜ+ K) (ν : Mean (Multiplicative G))
    (f : G → ℝ) (hf : ∀ g : G, f g ∈ Set.Icc (0 : ℝ) 1) (ρ : K → ℝ) :
    IsRnDensityOf τ ν f hf ρ ↔
      Measurable ρ ∧ (∀ x : K, ρ x ∈ Set.Icc (0 : ℝ) 1) ∧
        ∀ h : C(K, ℝ),
          ν (UCB.compAddDenseHom τ h * UCB.ofAddUnit f hf) =
            ∫ x, h x * ρ x ∂(addHaarProb K) := by
  refine ⟨fun ⟨hmeas, hIcc, hC⟩ ↦ ⟨hmeas, hIcc, fun h ↦ ?_⟩,
    fun ⟨hmeas, hIcc, hR⟩ ↦ ⟨hmeas, hIcc, fun h ↦ ?_⟩⟩
  · let h' : C(K, ℂ) := ⟨fun x ↦ (h x : ℂ), Complex.continuous_ofReal.comp h.continuous⟩
    have hprod : ComplexUCB.compAddDenseHom τ h' * ComplexUCB.ofReal (UCB.ofAddUnit f hf) =
        ComplexUCB.ofReal (UCB.compAddDenseHom τ h * UCB.ofAddUnit f hf) :=
      ComplexUCB.ext fun _ ↦ by simp [h']
    have hval := hC h'
    rw [hprod, Mean.toComplexMean_apply, ComplexUCB.re_ofReal, ComplexUCB.im_ofReal,
      map_zero, Complex.ofReal_zero, zero_mul, add_zero] at hval
    have hint : ∫ x, h' x * (ρ x : ℂ) ∂(addHaarProb K) =
        ((∫ x, h x * ρ x ∂(addHaarProb K) : ℝ) : ℂ) := by
      have h0 : (∫ x, ((h x * ρ x : ℝ) : ℂ) ∂(addHaarProb K)) =
          ((∫ x, h x * ρ x ∂(addHaarProb K) : ℝ) : ℂ) := integral_ofReal
      simpa [h', Complex.ofReal_mul] using h0
    exact Complex.ofReal_injective (hval.trans hint)
  · let hre : C(K, ℝ) := ⟨fun x ↦ (h x).re, Complex.continuous_re.comp h.continuous⟩
    let him : C(K, ℝ) := ⟨fun x ↦ (h x).im, Complex.continuous_im.comp h.continuous⟩
    have hre_ucb : ComplexUCB.re
        (ComplexUCB.compAddDenseHom τ h * ComplexUCB.ofReal (UCB.ofAddUnit f hf)) =
        UCB.compAddDenseHom τ hre * UCB.ofAddUnit f hf := UCB.ext fun _ ↦ by simp [hre]
    have him_ucb : ComplexUCB.im
        (ComplexUCB.compAddDenseHom τ h * ComplexUCB.ofReal (UCB.ofAddUnit f hf)) =
        UCB.compAddDenseHom τ him * UCB.ofAddUnit f hf := UCB.ext fun _ ↦ by simp [him]
    rw [Mean.toComplexMean_apply, hre_ucb, him_ucb, hR hre, hR him,
      integral_complex_split_Icc hmeas hIcc h]
    rfl

/-- Any two Radon–Nikodym densities for the same `(τ, ν, f)` agree `m_K`-almost everywhere. -/
theorem IsRnDensityOf.ae_eq {τ : G →ₜ+ K} {ν : Mean (Multiplicative G)}
    {f : G → ℝ} {hf : ∀ g : G, f g ∈ Set.Icc (0 : ℝ) 1} {ρ₁ ρ₂ : K → ℝ}
    (h₁ : IsRnDensityOf τ ν f hf ρ₁) (h₂ : IsRnDensityOf τ ν f hf ρ₂) :
    ρ₁ =ᵐ[addHaarProb K] ρ₂ := by
  rw [isRnDensityOf_iff_real] at h₁ h₂
  exact ae_eq_of_integral_continuous_mul_eq
    (memLp_of_measurable_Icc h₁.1 h₁.2.1) (memLp_of_measurable_Icc h₂.1 h₂.2.1)
    fun h ↦ (h₁.2.2 h).symm.trans (h₂.2.2 h)

end DefSpecification

section DefAndExistence

variable {G K : Type*} [AddCommGroup G] [TopologicalSpace G] [DiscreteTopology G]
  [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K] [CompactSpace K] [T2Space K]
  [MeasurableSpace K] [BorelSpace K]

/-- **Lemma 4.2**: for every
`h ∈ C(K, ℝ)`, `ν (h ∘ τ) = ∫ x, h x ∂m_K`. -/
theorem lem_uniqueness_Bohr {τ : G →ₜ+ K} (hτ : DenseRange τ)
    {ν : Mean (Multiplicative G)} (hν : ν.IsLeftInvariant) (h : C(K, ℝ)) :
    ν (UCB.compAddDenseHom τ h) = ∫ x, h x ∂(addHaarProb K) := by
  rw [hν.apply_compAddDenseHom hτ h,
    eq_addHaarProb_of_isAddLeftInvariant K (BohrCompactification.addHaarProb K)]

/-- Complex-valued version of **Lemma 4.2**: for every
`h ∈ C(K, ℂ)`, `ν.toComplexMean (h ∘ τ) = ∫ x, h x ∂m_K`. -/
theorem lem_uniqueness_Bohr_complex {τ : G →ₜ+ K} (hτ : DenseRange τ)
    {ν : Mean (Multiplicative G)} (hν : ν.IsLeftInvariant) (h : C(K, ℂ)) :
    ν.toComplexMean (ComplexUCB.compAddDenseHom τ h) = ∫ x, h x ∂(addHaarProb K) := by
  let hre : C(K, ℝ) := ⟨fun x ↦ (h x).re, Complex.continuous_re.comp h.continuous⟩
  let him : C(K, ℝ) := ⟨fun x ↦ (h x).im, Complex.continuous_im.comp h.continuous⟩
  have hre_ucb : ComplexUCB.re (ComplexUCB.compAddDenseHom τ h) = UCB.compAddDenseHom τ hre :=
    UCB.ext fun _ ↦ by simp [hre]
  have him_ucb : ComplexUCB.im (ComplexUCB.compAddDenseHom τ h) = UCB.compAddDenseHom τ him :=
    UCB.ext fun _ ↦ by simp [him]
  have hsplit := integral_complex_split_Icc (K := K) measurable_const
    (fun _ ↦ ⟨zero_le_one, le_rfl⟩) h
  simp only [mul_one, Complex.ofReal_one] at hsplit
  rw [Mean.toComplexMean_apply, hre_ucb, him_ucb,
    lem_uniqueness_Bohr hτ hν hre, lem_uniqueness_Bohr hτ hν him, hsplit]
  rfl

/-- Uniqueness of the Riesz–Markov–Kakutani measure `m` defined by `\eqref{eqn:Lambdafnu}`: any
regular Borel measure `m` on `K` representing `h ↦ ν ((h ∘ τ) · f)` equals `rnMeasure τ ν f hf`. -/
theorem eq_rnMeasure_of_integral_eq (τ : G →ₜ+ K) (ν : Mean (Multiplicative G))
    (f : G → ℝ) (hf : ∀ g : G, f g ∈ Set.Icc (0 : ℝ) 1) {m : Measure K} [m.Regular]
    (hm : ∀ h : C(K, ℝ), ∫ x, h x ∂m = ν (UCB.compAddDenseHom τ h * UCB.ofAddUnit f hf)) :
    m = rnMeasure τ ν f hf := by
  refine Measure.ext_of_integral_eq_on_compactlySupported fun g ↦ ?_
  exact (hm g.toContinuousMap).trans (integral_rnMeasure τ ν f hf g.toContinuousMap).symm

/-- **Lemma 4.3**: the Riesz measure `m = rnMeasure τ ν f hf` defined by
`\eqref{eqn:Lambdafnu}` is absolutely continuous with respect to `m_K`, and satisfies
`m(B) ≤ m_K(B)` for every Borel set `B ⊆ K`. -/
theorem lem_AbsCont {τ : G →ₜ+ K} (hτ : DenseRange τ)
    {ν : Mean (Multiplicative G)} (hν : ν.IsLeftInvariant)
    (f : G → ℝ) (hf : ∀ g : G, f g ∈ Set.Icc (0 : ℝ) 1) :
    (rnMeasure τ ν f hf ≪ addHaarProb K) ∧
      ∀ B : Set K, MeasurableSet B → rnMeasure τ ν f hf B ≤ addHaarProb K B :=
  ⟨rnMeasure_absolutelyContinuous hτ hν f hf, fun B _ ↦ rnMeasure_le_addHaarProb hτ hν f hf B⟩

/-- The canonical density `rnDensity τ ν f hf` satisfies **Definition 4.1** (`IsRnDensityOf`). -/
theorem isRnDensityOf_rnDensity {τ : G →ₜ+ K} (hτ : DenseRange τ)
    {ν : Mean (Multiplicative G)} (hν : ν.IsLeftInvariant)
    (f : G → ℝ) (hf : ∀ g : G, f g ∈ Set.Icc (0 : ℝ) 1) :
    IsRnDensityOf τ ν f hf (rnDensity τ ν f hf) :=
  ⟨measurable_rnDensity τ ν f hf, rnDensity_mem_Icc τ ν f hf,
    fun h ↦ (integral_mul_rnDensity_complex hτ hν f hf h).symm⟩

/-- The canonical set density `setRnDensity τ ν A` satisfies **Definition 4.1** for `f = 1_A`. -/
theorem isRnDensityOf_setRnDensity {τ : G →ₜ+ K} (hτ : DenseRange τ)
    {ν : Mean (Multiplicative G)} (hν : ν.IsLeftInvariant) (A : Set G) :
    IsRnDensityOf τ ν (A.indicator 1)
      (fun g ↦ by classical by_cases hg : g ∈ A <;> simp [Set.indicator, hg])
      (setRnDensity τ ν A) := by
  have heq : setRnDensity τ ν A = rnDensity τ ν (A.indicator 1)
      (fun g ↦ by classical by_cases hg : g ∈ A <;> simp [Set.indicator, hg]) :=
    funext (setRnDensity_def τ ν A)
  rw [heq]; exact isRnDensityOf_rnDensity hτ hν (A.indicator 1) _

/-- A measurable `[0, 1]`-valued function `ρ` satisfies `IsRnDensityOf τ ν f hf ρ` iff it agrees
`m_K`-almost everywhere with `rnDensity τ ν f hf`. -/
theorem isRnDensityOf_iff_ae_eq_rnDensity {τ : G →ₜ+ K} (hτ : DenseRange τ)
    {ν : Mean (Multiplicative G)} (hν : ν.IsLeftInvariant)
    (f : G → ℝ) (hf : ∀ g : G, f g ∈ Set.Icc (0 : ℝ) 1) {ρ : K → ℝ}
    (hmeas : Measurable ρ) (hIcc : ∀ x : K, ρ x ∈ Set.Icc (0 : ℝ) 1) :
    IsRnDensityOf τ ν f hf ρ ↔ ρ =ᵐ[addHaarProb K] rnDensity τ ν f hf := by
  refine ⟨fun hρ ↦ hρ.ae_eq (isRnDensityOf_rnDensity hτ hν f hf), fun hae ↦ ⟨hmeas, hIcc, ?_⟩⟩
  intro h; rw [← integral_mul_rnDensity_complex hτ hν f hf h]
  exact integral_congr_ae <| hae.symm.mono fun x hx ↦ by dsimp only; rw [hx]

/-- **Existence and `m_K`-a.e. uniqueness for Definition 4.1**: for every
`f : G → [0, 1]` and invariant mean `ν` on `G`, there exists a Borel measurable density
`ρ : K → [0, 1]` satisfying `\eqref{eqn:lambda_2}`, unique up to `m_K`-measure `0`. -/
theorem exists_unique_rnDensity {τ : G →ₜ+ K} (hτ : DenseRange τ)
    {ν : Mean (Multiplicative G)} (hν : ν.IsLeftInvariant)
    (f : G → ℝ) (hf : ∀ g : G, f g ∈ Set.Icc (0 : ℝ) 1) :
    ∃ ρ : K → ℝ, IsRnDensityOf τ ν f hf ρ ∧
      ∀ ρ' : K → ℝ, IsRnDensityOf τ ν f hf ρ' → ρ' =ᵐ[addHaarProb K] ρ :=
  ⟨rnDensity τ ν f hf, isRnDensityOf_rnDensity hτ hν f hf,
    fun _ hρ' ↦ hρ'.ae_eq (isRnDensityOf_rnDensity hτ hν f hf)⟩

/-! ### §4.2 Properties of `ρ_A^ν` -/

/-- **Lemma 4.4** (`\label{lem:supp_rho_A}` (i)–(ii)): for every `A ⊆ G` and invariant mean `ν`,
(i) `∫ x, ρ_A^ν x ∂m_K = ν(1_A)`, and (ii) `ρ_A^ν = 0` `m_K`-almost everywhere outside
`closure (τ '' A)`. -/
theorem lem_supp_rho_A {τ : G →ₜ+ K} (hτ : DenseRange τ)
    {ν : Mean (Multiplicative G)} (hν : ν.IsLeftInvariant) (A : Set G) :
    (∫ x, setRnDensity τ ν A x ∂(addHaarProb K) = ν (setIndicatorUCB A)) ∧
      (∀ᵐ x ∂(addHaarProb K), x ∉ closure (τ '' A) → setRnDensity τ ν A x = 0) :=
  ⟨integral_setRnDensity hτ hν A, setRnDensity_ae_eq_zero_compl_closure hτ hν A⟩

/-- **Lemma 4.5**: for any finite partition `G = ⋃ i, A i` into pairwise
disjoint sets and any invariant mean `ν`, `∑ i, ρ_{A i}^ν x = 1` for `m_K`-almost every `x`. -/
theorem cor_sum_rho_1 {ι : Type*} [Fintype ι] {τ : G →ₜ+ K} (hτ : DenseRange τ)
    {ν : Mean (Multiplicative G)} (hν : ν.IsLeftInvariant)
    {A : ι → Set G} (hcover : ⋃ i, A i = Set.univ) (hdisj : Pairwise (Disjoint on A)) :
    ∀ᵐ x ∂(addHaarProb K), ∑ i, setRnDensity τ ν (A i) x = 1 :=
  sum_setRnDensity_ae_eq_one hτ hν hcover hdisj

/-- Cover form of **Lemma 4.5**: for any finite cover `G = ⋃ i, A i`
(not necessarily pairwise disjoint), `1 ≤ ∑ i, ρ_{A i}^ν x` for `m_K`-almost every `x`. -/
theorem cor_sum_rho_1_cover {ι : Type*} [Fintype ι] {τ : G →ₜ+ K} (hτ : DenseRange τ)
    {ν : Mean (Multiplicative G)} (hν : ν.IsLeftInvariant)
    {A : ι → Set G} (hcover : ⋃ i, A i = Set.univ) :
    ∀ᵐ x ∂(addHaarProb K), 1 ≤ ∑ i, setRnDensity τ ν (A i) x :=
  one_le_sum_setRnDensity_ae hτ hν hcover

end DefAndExistence

/-! ### §4.3 Relation between `ρ_A` and `ρ_{φ(A)}` -/

section SurjectiveAndContainment

/-- The conjugated discrete character `x ↦ star (ψ x)` viewed in `ComplexUCB (Multiplicative G)`. -/
def conjCharComplexUCB {G : Type*} [AddCommGroup G] [TopologicalSpace G] [DiscreteTopology G]
    (ψ : PontryaginDual (Multiplicative G)) : ComplexUCB (Multiplicative G) :=
  ComplexUCB.ofReal (UCB.ofBounded (fun x ↦ (star (ψ x : ℂ)).re) 1 fun x ↦ by
      rw [Real.norm_eq_abs]
      exact (Complex.abs_re_le_norm _).trans_eq (by rw [norm_star, Circle.norm_coe])) +
    Complex.I • ComplexUCB.ofReal (UCB.ofBounded (fun x ↦ (star (ψ x : ℂ)).im) 1 fun x ↦ by
      rw [Real.norm_eq_abs]
      exact (Complex.abs_im_le_norm _).trans_eq (by rw [norm_star, Circle.norm_coe]))

/-- Definitional expansion of `conjCharComplexUCB`. -/
theorem conjCharComplexUCB_def {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [DiscreteTopology G] (ψ : PontryaginDual (Multiplicative G)) :
    conjCharComplexUCB ψ =
      ComplexUCB.ofReal (UCB.ofBounded (fun x ↦ (star (ψ x : ℂ)).re) 1 fun x ↦ by
          rw [Real.norm_eq_abs]
          exact (Complex.abs_re_le_norm _).trans_eq (by rw [norm_star, Circle.norm_coe])) +
        Complex.I • ComplexUCB.ofReal (UCB.ofBounded (fun x ↦ (star (ψ x : ℂ)).im) 1 fun x ↦ by
          rw [Real.norm_eq_abs]
          exact (Complex.abs_im_le_norm _).trans_eq (by rw [norm_star, Circle.norm_coe])) := by
  rfl

/-- Pointwise evaluation of `conjCharComplexUCB`. -/
@[simp] theorem conjCharComplexUCB_apply {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [DiscreteTopology G] (ψ : PontryaginDual (Multiplicative G)) (x : Multiplicative G) :
    (conjCharComplexUCB ψ : Multiplicative G →ᵇ ℂ) x = star (ψ x : ℂ) :=
  Complex.ext (by simp [conjCharComplexUCB_def]) (by simp [conjCharComplexUCB_def])

/-- Pulling back `conjCharCMap χ` along `τ : G →ₜ+ K` agrees with `conjCharComplexUCB` of
`compChar τ χ`. -/
theorem compAddDenseHom_conjCharCMap_eq_conjCharComplexUCB {G K : Type*}
    [AddCommGroup G] [TopologicalSpace G] [DiscreteTopology G]
    [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K] [CompactSpace K]
    (τ : G →ₜ+ K) (χ : PontryaginDual (Multiplicative K)) :
    ComplexUCB.compAddDenseHom τ (conjCharCMap χ) =
      conjCharComplexUCB (compChar τ.toAddMonoidHom τ.continuous χ) :=
  ComplexUCB.ext fun x ↦ by
    have hx : x = Multiplicative.ofAdd x.toAdd := rfl
    rw [ComplexUCB.compAddDenseHom_apply, conjCharComplexUCB_apply, conjCharCMap_apply]
    conv_rhs => rw [hx]
    rfl

private lemma descend_char_of_ker {A B : Type*} [AddCommGroup A] [TopologicalSpace A]
    [AddCommGroup B] {φ : A →+ B} (hφ : Surjective φ)
    {ψ : PontryaginDual (Multiplicative A)}
    (hker : ∀ a : A, φ a = 0 → ψ (Multiplicative.ofAdd a) = 1) :
    ∃ ψ' : Multiplicative B →* Circle,
      ∀ a : A, ψ' (Multiplicative.ofAdd (φ a)) = ψ (Multiplicative.ofAdd a) := by
  let f : B → Circle := fun b ↦ ψ (Multiplicative.ofAdd (Function.surjInv hφ b))
  have hf_comp : ∀ a : A, f (φ a) = ψ (Multiplicative.ofAdd a) := fun a ↦ by
    have h1 := hker (Function.surjInv hφ (φ a) - a)
      (by rw [map_sub, Function.surjInv_eq hφ, sub_self])
    rw [sub_eq_add_neg, ofAdd_add, ofAdd_neg, map_mul, map_inv, mul_inv_eq_one] at h1; exact h1
  refine ⟨{ toFun := fun y ↦ f y.toAdd
            map_one' := by
              have h1 : f 0 = ψ (Multiplicative.ofAdd 0) := by rw [← map_zero φ, hf_comp 0]
              change f 0 = 1; rw [h1]; exact map_one ψ
            map_mul' := fun y₁ y₂ ↦ by
              obtain ⟨a₁, ha₁⟩ := hφ y₁.toAdd; obtain ⟨a₂, ha₂⟩ := hφ y₂.toAdd
              have hadd : φ (a₁ + a₂) = (y₁ * y₂).toAdd := by rw [map_add, ha₁, ha₂]; rfl
              rw [← hadd, hf_comp, ofAdd_add, map_mul, ← hf_comp a₁, ← hf_comp a₂, ha₁, ha₂] },
    fun a ↦ hf_comp a⟩

/-- **Claim 4.8 (`\label{claim:PsiForm}`, discrete part)**: for surjective `φ : G →+ H`,
`f : H → [0, 1]`, left-invariant mean `ν` on `G`, and `ψ ∈ Ĝ`, if
`ν ((f ∘ φ) · star ψ) ≠ 0` then `ψ` factors through `φ` via some `ψ' ∈ Ĥ`. -/
theorem claim_PsiForm_discrete {G H : Type*}
    [AddCommGroup G] [TopologicalSpace G] [DiscreteTopology G]
    [AddCommGroup H] [TopologicalSpace H] [DiscreteTopology H]
    {φ : G →+ H} (hφ : Surjective φ) {ν : Mean (Multiplicative G)} (hν : ν.IsLeftInvariant)
    (f : H → ℝ) (hf : ∀ h : H, f h ∈ Set.Icc (0 : ℝ) 1) {ψ : PontryaginDual (Multiplicative G)}
    (hne : ν.toComplexMean
        (ComplexUCB.ofReal (UCB.ofAddUnit (f ∘ φ) fun g ↦ hf (φ g)) *
          conjCharComplexUCB ψ) ≠ 0) :
    ∃ ψ' : PontryaginDual (Multiplicative H),
      ∀ g : G, ψ (Multiplicative.ofAdd g) = ψ' (Multiplicative.ofAdd (φ g)) := by
  by_contra hnot
  have hker : ∃ g : G, φ g = 0 ∧ ψ (Multiplicative.ofAdd g) ≠ 1 := by
    by_contra hall; push Not at hall
    obtain ⟨ψ', hψ'⟩ := descend_char_of_ker hφ hall
    exact hnot ⟨⟨ψ', continuous_of_discreteTopology⟩, fun g ↦ (hψ' g).symm⟩
  obtain ⟨g, hg0, hψg⟩ := hker
  let F := ComplexUCB.ofReal (UCB.ofAddUnit (f ∘ φ) fun x ↦ hf (φ x)) * conjCharComplexUCB ψ
  have hL : ComplexUCB.leftTranslation (Multiplicative.ofAdd g) F =
      (ψ (Multiplicative.ofAdd g) : ℂ) • F := ComplexUCB.ext fun x ↦ by
    have hneg : ((Multiplicative.ofAdd g)⁻¹ * x).toAdd = x.toAdd - g := by
      simp [sub_eq_add_neg, add_comm]
    have hsub : φ (x.toAdd - g) = φ x.toAdd := by rw [map_sub, hg0, sub_zero]
    have hcm : star (ψ ((Multiplicative.ofAdd g)⁻¹ * x) : ℂ) =
        (ψ (Multiplicative.ofAdd g) : ℂ) * star (ψ x : ℂ) := by
      rw [map_mul, map_inv, Circle.coe_mul, Circle.coe_inv_eq_conj,
        ← RCLike.star_def, star_mul, star_star, mul_comm]
    rw [ComplexUCB.leftTranslation_apply]
    simp only [F, Subalgebra.coe_mul, Subalgebra.coe_smul, FunLike.coe_mul, FunLike.coe_smul,
      Pi.mul_apply, Pi.smul_apply, smul_eq_mul, ComplexUCB.ofReal_apply, UCB.ofAddUnit_apply,
      Function.comp_apply, conjCharComplexUCB_apply, hneg, hsub, hcm]
    ring
  have hinv : ν.toComplexMean F = (ψ (Multiplicative.ofAdd g) : ℂ) * ν.toComplexMean F := by
    have := (Mean.isLeftInvariant_toComplexMean_iff.2 hν).apply_leftTranslation
      (Multiplicative.ofAdd g) F
    rw [hL, map_smul, smul_eq_mul] at this; exact this.symm
  have hne1 : (ψ (Multiplicative.ofAdd g) : ℂ) ≠ 1 := fun h1 ↦ hψg (Circle.coe_injective h1)
  exact hne <| (mul_eq_zero.mp (show ν.toComplexMean F * (1 - (ψ (Multiplicative.ofAdd g) : ℂ)) = 0
    by linear_combination hinv)).resolve_right (sub_ne_zero.mpr hne1.symm)

/-- **Claim 4.8 (`\label{claim:PsiForm}`, compact part)**: for surjective `φtilde : K₁ →ₜ+ K₂`,
`h : K₂ → ℂ`, and `χ ∈ K̂₁`, if `haarFourierCoeff (h ∘ φtilde) χ ≠ 0` then
`χ = compChar φtilde χ'` for some `χ' ∈ K̂₂`. -/
theorem claim_PsiForm_compact {K₁ K₂ : Type*}
    [AddCommGroup K₁] [TopologicalSpace K₁] [IsTopologicalAddGroup K₁] [CompactSpace K₁]
    [MeasurableSpace K₁] [BorelSpace K₁]
    [AddCommGroup K₂] [TopologicalSpace K₂] [T2Space K₂]
    {φtilde : K₁ →ₜ+ K₂} (hφtilde : Surjective φtilde)
    (h : K₂ → ℂ) {χ : PontryaginDual (Multiplicative K₁)}
    (hne : haarFourierCoeff (h ∘ φtilde) χ ≠ 0) :
    ∃ χ' : PontryaginDual (Multiplicative K₂),
      χ = compChar φtilde.toAddMonoidHom φtilde.continuous χ' := by
  by_contra hnot
  have hker : ∃ k : K₁, φtilde k = 0 ∧ χ (Multiplicative.ofAdd k) ≠ 1 := by
    by_contra hall; push Not at hall
    obtain ⟨χ₀, hχ₀⟩ := descend_char_of_ker (φ := φtilde.toAddMonoidHom) hφtilde hall
    have hcont_add : Continuous fun y : K₂ ↦ χ₀ (Multiplicative.ofAdd y) := by
      rw [(φtilde.continuous.isClosedMap.isQuotientMap φtilde.continuous hφtilde).continuous_iff]
      change Continuous fun x : K₁ ↦ χ₀ (Multiplicative.ofAdd (φtilde x))
      rw [show (fun x : K₁ ↦ χ₀ (Multiplicative.ofAdd (φtilde x))) =
          fun x ↦ χ (Multiplicative.ofAdd x) from funext hχ₀]
      exact χ.continuous.comp continuous_ofAdd
    have hcont : Continuous (χ₀ : Multiplicative K₂ → Circle) := hcont_add.comp continuous_toAdd
    let χ' : PontryaginDual (Multiplicative K₂) := ⟨χ₀, hcont⟩
    refine hnot ⟨χ', PontryaginDual.ext fun y ↦ ?_⟩
    have hy : y = Multiplicative.ofAdd y.toAdd := rfl
    rw [hy, compChar_apply]; exact (hχ₀ y.toAdd).symm
  obtain ⟨k, hk0, hχk⟩ := hker
  have hrot : haarFourierCoeff (h ∘ φtilde) χ =
      haarFourierCoeff (h ∘ φtilde) χ * star (χ (Multiplicative.ofAdd k) : ℂ) := by
    rw [haarFourierCoeff_def, ← integral_mul_const]
    calc ∫ x, h (φtilde x) * star (χ (Multiplicative.ofAdd x) : ℂ) ∂(addHaarProb K₁)
        = ∫ x, h (φtilde (x + k)) * star (χ (Multiplicative.ofAdd (x + k)) : ℂ)
            ∂(addHaarProb K₁) := (integral_addHaarProb_add_right k _).symm
      _ = ∫ x, h (φtilde x) * star (χ (Multiplicative.ofAdd x) : ℂ) *
            star (χ (Multiplicative.ofAdd k) : ℂ) ∂(addHaarProb K₁) :=
          integral_congr_ae <| Eventually.of_forall fun x ↦ by
            dsimp only
            rw [map_add, hk0, add_zero, ofAdd_add, map_mul, Circle.coe_mul, star_mul]; ring
  have hne1 : star (χ (Multiplicative.ofAdd k) : ℂ) ≠ 1 := fun h1 ↦
    hχk <| Circle.coe_injective <| by simpa using congrArg star h1
  exact hne <| (mul_eq_zero.mp (show _ * (1 - star (χ (Multiplicative.ofAdd k) : ℂ)) = 0 by
    linear_combination hrot)).resolve_right (sub_ne_zero.mpr hne1.symm)

/-- **Claim 4.9**: under the hypotheses of Lemma 4.6, if `haarFourierCoeff (rnDensity τ₁ ν (f ∘
φ)) χ ≠ 0` then
`χ = compChar φtilde χ'` for some `χ' ∈ K̂₂`. -/
theorem claim_ChiForm {G H K₁ K₂ : Type*}
    [AddCommGroup G] [TopologicalSpace G] [DiscreteTopology G]
    [AddCommGroup H] [TopologicalSpace H] [DiscreteTopology H]
    [AddCommGroup K₁] [TopologicalSpace K₁] [IsTopologicalAddGroup K₁] [CompactSpace K₁]
    [T2Space K₁] [MeasurableSpace K₁] [BorelSpace K₁]
    [AddCommGroup K₂] [TopologicalSpace K₂]
    {φ : G →+ H} (hφ : Surjective φ) {τ₁ : G →ₜ+ K₁} (hτ₁ : DenseRange τ₁)
    {τ₂ : H →ₜ+ K₂} {φtilde : K₁ →ₜ+ K₂} (hcomm : ∀ g : G, φtilde (τ₁ g) = τ₂ (φ g))
    (hchar : ∀ (χ : PontryaginDual (Multiplicative K₁)) (ψ : PontryaginDual (Multiplicative H)),
      (∀ g : G, χ (Multiplicative.ofAdd (τ₁ g)) = ψ (Multiplicative.ofAdd (φ g))) →
        ∃ χ' : PontryaginDual (Multiplicative K₂),
          ∀ h : H, ψ (Multiplicative.ofAdd h) = χ' (Multiplicative.ofAdd (τ₂ h)))
    {ν : Mean (Multiplicative G)} (hν : ν.IsLeftInvariant)
    (f : H → ℝ) (hf : ∀ h : H, f h ∈ Set.Icc (0 : ℝ) 1) {χ : PontryaginDual (Multiplicative K₁)}
    (hne : haarFourierCoeff (fun x ↦ (rnDensity τ₁ ν (f ∘ φ) (fun g ↦ hf (φ g)) x : ℂ)) χ ≠ 0) :
    ∃ χ' : PontryaginDual (Multiplicative K₂),
      χ = compChar φtilde.toAddMonoidHom φtilde.continuous χ' := by
  have hmean_ne : ν.toComplexMean
      (ComplexUCB.ofReal (UCB.ofAddUnit (f ∘ φ) fun g ↦ hf (φ g)) *
        conjCharComplexUCB (compChar τ₁.toAddMonoidHom τ₁.continuous χ)) ≠ 0 := by
    rw [haarFourierCoeff_rnDensity hτ₁ hν _ _ χ] at hne
    have hprod : ComplexUCB.compAddDenseHom τ₁ (conjCharCMap χ) *
        ComplexUCB.ofReal (UCB.ofAddUnit (f ∘ φ) fun g ↦ hf (φ g)) =
        ComplexUCB.ofReal (UCB.ofAddUnit (f ∘ φ) fun g ↦ hf (φ g)) *
          conjCharComplexUCB (compChar τ₁.toAddMonoidHom τ₁.continuous χ) := by
      rw [compAddDenseHom_conjCharCMap_eq_conjCharComplexUCB]
      exact ComplexUCB.ext fun _ ↦ by simp [mul_comm]
    rwa [← hprod]
  obtain ⟨ψ, hψ⟩ := claim_PsiForm_discrete hφ hν f hf hmean_ne
  obtain ⟨χ', hχ'⟩ := hchar χ ψ fun g ↦ by simpa [compChar_apply] using hψ g
  refine ⟨χ', PontryaginDual.ext fun y ↦ ?_⟩
  have heq : (fun z : K₁ ↦ χ (Multiplicative.ofAdd z)) =
      fun z : K₁ ↦ χ' (Multiplicative.ofAdd (φtilde z)) :=
    hτ₁.equalizer (χ.continuous.comp continuous_ofAdd)
      (χ'.continuous.comp (continuous_ofAdd.comp φtilde.continuous)) <| funext fun g ↦ by
        change χ (Multiplicative.ofAdd (τ₁ g)) = χ' (Multiplicative.ofAdd (φtilde (τ₁ g)))
        rw [hcomm g, ← hχ' (φ g)]; simpa [compChar_apply] using hψ g
  have hy : y = Multiplicative.ofAdd y.toAdd := rfl
  rw [hy, compChar_apply]; exact congrFun heq y.toAdd

/-- **Lemma 4.6**: under compatible dense-range homomorphisms
`τ₁ : G →ₜ+ K₁`, `τ₂ : H →ₜ+ K₂`, surjections `φ : G →+ H`, `φtilde : K₁ →ₜ+ K₂` with
`φtilde ∘ τ₁ = τ₂ ∘ φ`, and the character-closure assumption,
`ρ_{f ∘ φ}^ν = (ρ_f^{φ_* ν}) ∘ φtilde` `m_{K₁}`-almost everywhere. -/
theorem lem_SurjectiveRho {G H K₁ K₂ : Type*}
    [AddCommGroup G] [TopologicalSpace G] [DiscreteTopology G]
    [AddCommGroup H] [TopologicalSpace H] [DiscreteTopology H]
    [AddCommGroup K₁] [TopologicalSpace K₁] [IsTopologicalAddGroup K₁] [CompactSpace K₁]
    [T2Space K₁] [MeasurableSpace K₁] [BorelSpace K₁]
    [AddCommGroup K₂] [TopologicalSpace K₂] [IsTopologicalAddGroup K₂] [CompactSpace K₂]
    [T2Space K₂] [MeasurableSpace K₂] [BorelSpace K₂]
    {φ : G →+ H} (hφ : Surjective φ) {τ₁ : G →ₜ+ K₁} (hτ₁ : DenseRange τ₁)
    {τ₂ : H →ₜ+ K₂} (hτ₂ : DenseRange τ₂) {φtilde : K₁ →ₜ+ K₂} (hφtilde : Surjective φtilde)
    (hcomm : ∀ g : G, φtilde (τ₁ g) = τ₂ (φ g))
    (hchar : ∀ (χ : PontryaginDual (Multiplicative K₁)) (ψ : PontryaginDual (Multiplicative H)),
      (∀ g : G, χ (Multiplicative.ofAdd (τ₁ g)) = ψ (Multiplicative.ofAdd (φ g))) →
        ∃ χ' : PontryaginDual (Multiplicative K₂),
          ∀ h : H, ψ (Multiplicative.ofAdd h) = χ' (Multiplicative.ofAdd (τ₂ h)))
    {ν : Mean (Multiplicative G)} (hν : ν.IsLeftInvariant)
    (f : H → ℝ) (hf : ∀ h : H, f h ∈ Set.Icc (0 : ℝ) 1) :
    rnDensity τ₁ ν (f ∘ φ) (fun g ↦ hf (φ g)) =ᵐ[addHaarProb K₁]
      fun x ↦ rnDensity τ₂ (pushforwardAddMean φ ν) f hf (φtilde x) := by
  let ρ₁ := rnDensity τ₁ ν (f ∘ φ) (fun g ↦ hf (φ g))
  let ρ₂ := rnDensity τ₂ (pushforwardAddMean φ ν) f hf
  have hν_push : (pushforwardAddMean φ ν).IsLeftInvariant := hν.pushforwardAddMean hφ
  have hmem₂ : MemLp (fun x ↦ (ρ₂ (φtilde x) : ℂ)) 2 (addHaarProb K₁) :=
    MemLp.of_bound ((Complex.continuous_ofReal.measurable.comp
      ((measurable_rnDensity τ₂ _ f hf).comp φtilde.continuous.measurable)).aestronglyMeasurable) 1
      <| Eventually.of_forall fun x ↦ by
        rw [Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (rnDensity_mem_Icc τ₂ _ f hf (φtilde x)).1]
        exact (rnDensity_mem_Icc τ₂ _ f hf (φtilde x)).2
  have hce : (fun x ↦ (ρ₁ x : ℂ)) =ᵐ[addHaarProb K₁] fun x ↦ (ρ₂ (φtilde x) : ℂ) := by
    refine ae_eq_of_haarFourierCoeff_eq
      (Complex.ofRealCLM.comp_memLp' (memLp_rnDensity τ₁ ν _ _ 2)) hmem₂ fun χ ↦ ?_
    by_cases hfac : ∃ χ' : PontryaginDual (Multiplicative K₂),
        χ = compChar φtilde.toAddMonoidHom φtilde.continuous χ'
    · -- Case 1: χ = χ' ∘ φtilde for some χ' ∈ K̂₂
      obtain ⟨χ', rfl⟩ := hfac
      have hlhs : haarFourierCoeff (fun x ↦ (ρ₁ x : ℂ))
            (compChar φtilde.toAddMonoidHom φtilde.continuous χ') =
          haarFourierCoeff (fun y ↦ (ρ₂ y : ℂ)) χ' := by
        rw [haarFourierCoeff_rnDensity hτ₁ hν _ _ _, haarFourierCoeff_rnDensity hτ₂ hν_push f hf χ',
          Mean.toComplexMean_apply, Mean.toComplexMean_apply,
          pushforwardAddMean_apply, pushforwardAddMean_apply]
        congr 1
        · exact congrArg (fun u ↦ (ν u : ℂ)) (UCB.ext fun x ↦ by simp [hcomm x.toAdd])
        · exact congrArg (fun u ↦ (ν u : ℂ) * Complex.I) (UCB.ext fun x ↦ by simp [hcomm x.toAdd])
      have hrhs : haarFourierCoeff (fun x ↦ (ρ₂ (φtilde x) : ℂ))
            (compChar φtilde.toAddMonoidHom φtilde.continuous χ') =
          haarFourierCoeff (fun y ↦ (ρ₂ y : ℂ)) χ' := by
        let g₂ : K₂ → ℂ := fun y ↦ (ρ₂ y : ℂ) * star (χ' (Multiplicative.ofAdd y) : ℂ)
        have hg₂m : Measurable g₂ :=
          (Complex.continuous_ofReal.measurable.comp (measurable_rnDensity τ₂ _ f hf)).mul
            (continuous_star.comp (continuous_subtype_val.comp
              (χ'.continuous.comp continuous_ofAdd))).measurable
        have himap : ∫ y, g₂ y ∂(addHaarProb K₂) = ∫ x, g₂ (φtilde x) ∂(addHaarProb K₁) := by
          rw [← map_addHaarProb_eq φtilde hφtilde]
          exact integral_map (φ := (φtilde : K₁ → K₂)) (map_continuous φtilde).aemeasurable
            hg₂m.aestronglyMeasurable
        rw [haarFourierCoeff_def, haarFourierCoeff_def]
        exact (integral_congr_ae <| Eventually.of_forall fun x ↦ by
          simp [g₂, compChar_apply]).trans himap.symm
      rw [hlhs, hrhs]
    · -- Case 2: χ does not factor through φtilde; both Fourier coefficients vanish by Claims
      have h1 : haarFourierCoeff (fun x ↦ (ρ₁ x : ℂ)) χ = 0 := by
        by_contra hne; exact hfac (claim_ChiForm hφ hτ₁ hcomm hchar hν f hf hne)
      have h2 : haarFourierCoeff (fun x ↦ (ρ₂ (φtilde x) : ℂ)) χ = 0 := by
        by_contra hne; exact hfac (claim_PsiForm_compact hφtilde (fun y ↦ (ρ₂ y : ℂ)) hne)
      rw [h1, h2]
  filter_upwards [hce] with x hx; exact Complex.ofReal_injective hx

/-- **Corollary 4.10**: for any endomorphism `φ : G →+ G`,
dense-range `τ : G →ₜ+ K`, continuous endomorphism `φtilde : K →ₜ+ K` with
`φtilde ∘ τ = τ ∘ φ`, and character-closure hypothesis, `0 ≤ ρ_A^ν ≤ ρ_{φ(A)}^{φ_* ν} ∘ φtilde`
`m_K`-almost everywhere. -/
theorem cor_right_containment {G K : Type*}
    [AddCommGroup G] [TopologicalSpace G] [DiscreteTopology G]
    [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K] [CompactSpace K] [T2Space K]
    [MeasurableSpace K] [BorelSpace K]
    {τ : G →ₜ+ K} (hτ : DenseRange τ)
    {φ : G →+ G} {φtilde : K →ₜ+ K} (hcomm : ∀ g : G, φtilde (τ g) = τ (φ g))
    (hchar : ∀ (χ : PontryaginDual (Multiplicative K)) (ψ : PontryaginDual (Multiplicative G)),
      (∀ g : G, χ (Multiplicative.ofAdd (τ g)) = ψ (Multiplicative.ofAdd (φ g))) →
        ∃ χ' : PontryaginDual (Multiplicative K),
          ∀ g : G, ψ (Multiplicative.ofAdd g) = χ' (Multiplicative.ofAdd (τ g)))
    {ν : Mean (Multiplicative G)} (hν : ν.IsLeftInvariant) (A : Set G) :
    ∀ᵐ x ∂(addHaarProb K),
      0 ≤ setRnDensity τ ν A x ∧
        setRnDensity τ ν A x ≤
          setRnDensity (restrictRangeDenseHom τ φ φtilde hcomm)
            (pushforwardAddMean φ.rangeRestrict ν) (Subtype.val ⁻¹' (φ '' A))
            ⟨φtilde x, (mem_rangeClosedAddSubgroup_iff φtilde (φtilde x)).mpr ⟨x, rfl⟩⟩ :=
  (setRnDensity_le_pushforward_comp_ae hτ hcomm hchar hν A).mono fun x hx ↦
    ⟨(setRnDensity_mem_Icc τ ν A x).1, hx⟩

/-! ### Bohr Compactification Specialization and Character-Closure Verification -/

private lemma exists_pontryaginDual_extend_of_injective {A B : Type*}
    [AddCommGroup A] [TopologicalSpace A]
    [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B]
    {ι : A →+ B} (hι : Injective ι) (ψ : PontryaginDual (Multiplicative A)) :
    ∃ ψ' : PontryaginDual (Multiplicative B),
      ∀ a : A, ψ' (Multiplicative.ofAdd (ι a)) = ψ (Multiplicative.ofAdd a) := by
  let e : UnitAddCircle ≃ₜ Circle := AddCircle.homeomorphCircle one_ne_zero
  have he_add : ∀ u v : UnitAddCircle, e (u + v) = e u * e v := fun u v ↦ by
    simpa [e, AddCircle.homeomorphCircle_apply] using AddCircle.toCircle_add u v
  let α : A →+ UnitAddCircle :=
    { toFun := fun a ↦ e.symm (ψ (Multiplicative.ofAdd a))
      map_zero' := e.injective <| by
        rw [e.apply_symm_apply]; simp [e, AddCircle.homeomorphCircle_apply]
      map_add' := fun a b ↦ e.injective <| by
        rw [he_add, e.apply_symm_apply, e.apply_symm_apply, e.apply_symm_apply, ofAdd_add,
          map_mul] }
  obtain ⟨β, hβ⟩ := AddCommGroup.exists_addMonoidHom_unitAddCircle_comp_eq hι α
  refine ⟨{ toFun := fun x ↦ e (β x.toAdd)
            map_one' := by simp [e, AddCircle.homeomorphCircle_apply]
            map_mul' := fun x y ↦ by
              change e (β (x.toAdd + y.toAdd)) = e (β x.toAdd) * e (β y.toAdd)
              rw [map_add, he_add]
            continuous_toFun := continuous_of_discreteTopology }, fun a ↦ ?_⟩
  have hba : β (ι a) = α a := DFunLike.congr_fun hβ a
  change e (β (ι a)) = ψ (Multiplicative.ofAdd a)
  rw [hba]; exact e.apply_symm_apply _

/-- Verification of the character-closure hypothesis on the
additive Bohr compactification `bG`: every continuous character `ψ` of `G` factors through
`AddBohrCompactification.of G`. -/
theorem bohr_char_closure_endomorphism {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    (ψ : PontryaginDual (Multiplicative G)) :
    ∃ χ' : PontryaginDual (Multiplicative (AddBohrCompactification G)),
      ∀ g : G, ψ (Multiplicative.ofAdd g) =
        χ' (Multiplicative.ofAdd (AddBohrCompactification.of G g)) :=
  ⟨(AddBohrCompactification.charEquiv G).symm ψ, fun g ↦ by
    have h1 := congrArg (fun ξ : PontryaginDual (Multiplicative G) ↦ ξ (Multiplicative.ofAdd g))
      ((AddBohrCompactification.charEquiv G).apply_symm_apply ψ)
    exact h1.symm.trans (AddBohrCompactification.charEquiv_apply _ _)⟩

/-- Verification of `\label{item:AnnoyingClosure}` on `bG → φtilde(bG)` (`main.tex` L2039–2040):
for any endomorphism `φ : G →+ G`, every character `ψ` of `φ(G)` extends to `G`, lifts to `bG`,
and restricts to a continuous character `χ'` of `φtilde(bG)` satisfying `χ' ∘ τ = ψ` on `φ(G)`. -/
theorem bohr_char_closure_range {G : Type*}
    [AddCommGroup G] [TopologicalSpace G] [DiscreteTopology G]
    (φ : G →+ G) (ψ : PontryaginDual (Multiplicative φ.range)) :
    ∃ χ' : PontryaginDual (Multiplicative
        (rangeClosedAddSubgroup (AddBohrCompactification.mapDiscrete φ))),
      ∀ y : φ.range, ψ (Multiplicative.ofAdd y) =
        χ' (Multiplicative.ofAdd
          (restrictRangeDenseHom (AddBohrCompactification.of G) φ
            (AddBohrCompactification.mapDiscrete φ)
            (AddBohrCompactification.mapDiscrete_of φ) y)) := by
  obtain ⟨ψ₀, hψ₀⟩ := exists_pontryaginDual_extend_of_injective φ.range.subtype_injective ψ
  obtain ⟨χ₀, hχ₀⟩ := bohr_char_closure_endomorphism ψ₀
  let K₂ := rangeClosedAddSubgroup (AddBohrCompactification.mapDiscrete φ)
  refine ⟨compChar K₂.toAddSubgroup.subtype
      (show Continuous (K₂.toAddSubgroup.subtype : K₂ → AddBohrCompactification G) from
        continuous_subtype_val) χ₀,
    fun y ↦ ?_⟩
  have hy : ψ₀ (Multiplicative.ofAdd y.1) = ψ (Multiplicative.ofAdd y) := hψ₀ y
  rw [← hy, hχ₀ y.1, compChar_apply]
  exact congrArg (fun z ↦ χ₀ (Multiplicative.ofAdd z)) (restrictRangeDenseHom_apply _ _ _ _ y).symm

/-- Specialization of **Lemma 4.6** to the additive Bohr
compactifications `bG` and `bH` of discrete abelian groups along any surjection `φ : G →+ H`. -/
theorem lem_SurjectiveRho_bohr {G H : Type*}
    [AddCommGroup G] [TopologicalSpace G] [DiscreteTopology G]
    [AddCommGroup H] [TopologicalSpace H] [DiscreteTopology H]
    {φ : G →+ H} (hφ : Surjective φ) {ν : Mean (Multiplicative G)} (hν : ν.IsLeftInvariant)
    (f : H → ℝ) (hf : ∀ h : H, f h ∈ Set.Icc (0 : ℝ) 1) :
    rnDensity (AddBohrCompactification.of G) ν (f ∘ φ) (fun g ↦ hf (φ g))
      =ᵐ[addHaarProb (AddBohrCompactification G)]
      fun x ↦ rnDensity (AddBohrCompactification.of H) (pushforwardAddMean φ ν) f hf
        (AddBohrCompactification.mapDiscrete φ x) := by
  have hmap_eq : AddBohrCompactification.mapDiscrete φ =
      AddBohrCompactification.map ⟨φ, continuous_of_discreteTopology⟩ :=
    AddBohrCompactification.hom_ext (ContinuousAddMonoidHom.ext fun g ↦ by simp; rfl)
  have hsurj : Surjective (AddBohrCompactification.mapDiscrete φ) := by
    rw [hmap_eq]
    exact AddBohrCompactification.surjective_map_of_surjective
      (f := (⟨φ, continuous_of_discreteTopology⟩ : G →ₜ+ H)) hφ
  exact lem_SurjectiveRho hφ (AddBohrCompactification.denseRange_of G)
    (AddBohrCompactification.denseRange_of H) hsurj (AddBohrCompactification.mapDiscrete_of φ)
    (fun _ ψ _ ↦ bohr_char_closure_endomorphism ψ) hν f hf

/-- Specialization of **Corollary 4.10** to the additive Bohr
compactification `AddBohrCompactification G` for an arbitrary endomorphism `φ : G →+ G`. -/
theorem cor_right_containment_bohr {G : Type*}
    [AddCommGroup G] [TopologicalSpace G] [DiscreteTopology G]
    (φ : G →+ G) {ν : Mean (Multiplicative G)} (hν : ν.IsLeftInvariant) (A : Set G) :
    ∀ᵐ x ∂(addHaarProb (AddBohrCompactification G)),
      0 ≤ setRnDensity (AddBohrCompactification.of G) ν A x ∧
        setRnDensity (AddBohrCompactification.of G) ν A x ≤
          setRnDensity (restrictRangeDenseHom (AddBohrCompactification.of G) φ
              (AddBohrCompactification.mapDiscrete φ) (AddBohrCompactification.mapDiscrete_of φ))
            (pushforwardAddMean φ.rangeRestrict ν) (Subtype.val ⁻¹' (φ '' A))
            ⟨AddBohrCompactification.mapDiscrete φ x,
              (mem_rangeClosedAddSubgroup_iff _ _).mpr ⟨x, rfl⟩⟩ :=
  (setRnDensity_le_pushforward_comp_ae_bohr φ hν A).mono fun x hx ↦
    ⟨(setRnDensity_mem_Icc (AddBohrCompactification.of G) ν A x).1, hx⟩

end SurjectiveAndContainment

/-! ### Concrete Non-Vacuity Witness on `ℤ → ZMod 2` -/

section ConcreteWitness

/-- Concrete Section 4 computation on the infinite discrete group `ℤ` with compact quotient
`ZMod 2`: for every invariant mean `ν` on `Multiplicative ℤ`, the Radon–Nikodym density of the
even integers equals `1` at `0 : ZMod 2` and `0` at `1 : ZMod 2`. -/
theorem setRnDensity_even_int_zmodTwo {ν : Mean (Multiplicative ℤ)} (hν : ν.IsLeftInvariant) :
    let τ : ℤ →ₜ+ ZMod 2 := ⟨Int.castAddHom (ZMod 2), continuous_of_discreteTopology⟩
    setRnDensity τ ν {n : ℤ | Even n} 0 = 1 ∧ setRnDensity τ ν {n : ℤ | Even n} 1 = 0 := by
  intro τ
  let E : Set ℤ := {n : ℤ | Even n}
  let μ := addHaarProb (ZMod 2)
  have hτ : DenseRange τ := Surjective.denseRange fun y ↦ by
    fin_cases y
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  have hae_pt : ∀ {p : ZMod 2 → Prop}, (∀ᵐ z ∂μ, p z) → ∀ z : ZMod 2, p z := fun h z ↦ by
    by_contra hz
    exact (addHaarProb_pos_of_isOpen (ZMod 2) (isOpen_discrete {z}) ⟨z, rfl⟩).ne'
      (measure_mono_null (Set.singleton_subset_iff.mpr hz) h)
  have h1_notMem : (1 : ZMod 2) ∉ closure (τ '' E) := by
    rw [(isClosed_discrete _).closure_eq]
    rintro ⟨n, ⟨k, rfl⟩, hkn⟩
    have h0 : τ (k + k) = 0 := by
      change ((k + k : ℤ) : ZMod 2) = 0; rw [Int.cast_add, ← two_mul]
      exact mul_eq_zero_of_left rfl _
    exact one_ne_zero (hkn.symm.trans h0)
  have hρ1 : setRnDensity τ ν E 1 = 0 := hae_pt (lem_supp_rho_A hτ hν E).2 1 h1_notMem
  have hmeanE : ν (setIndicatorUCB E) = 1 / 2 := by
    have hshift : setIndicatorUCB E +
        UCB.leftTranslation (Multiplicative.ofAdd (1 : ℤ)) (setIndicatorUCB E) = 1 :=
      UCB.ext fun x ↦ by
        have hneg : ((Multiplicative.ofAdd (1 : ℤ))⁻¹ * x).toAdd = x.toAdd - 1 := by
          simp [sub_eq_add_neg, add_comm]
        have hiff : Even (x.toAdd - 1) ↔ ¬ Even x.toAdd := by rw [Int.even_sub]; simp
        simp only [Subalgebra.coe_add, Subalgebra.coe_one, FunLike.coe_add, FunLike.coe_one,
          Pi.add_apply, Pi.one_apply, UCB.leftTranslation_apply, setIndicatorUCB_apply, hneg]
        by_cases hx : Even x.toAdd
        · have hx' : ¬ Even (x.toAdd - 1) := by rwa [hiff, not_not]
          simp [E, Set.indicator, hx, hx']
        · have hx' : Even (x.toAdd - 1) := hiff.mpr hx
          simp [E, Set.indicator, hx, hx']
    have hsum := congrArg ν hshift
    rw [map_add, hν.apply_leftTranslation, Mean.map_one] at hsum; linarith
  have hmeas_eq : μ {0} = μ {1} := by
    have hpre : ((1 : ZMod 2) + ·) ⁻¹' ({1} : Set (ZMod 2)) = {0} := by
      ext z; simp only [Set.mem_preimage, Set.mem_singleton_iff]
      exact ⟨fun h ↦ add_left_cancel (h.trans (add_zero 1).symm), fun h ↦ by rw [h, add_zero]⟩
    rw [← hpre, measure_preimage_add μ (1 : ZMod 2) {1}]
  have hμ0 : (addHaarProb (ZMod 2) {0}).toReal = 1 / 2 := by
    have huniv : ({0} : Set (ZMod 2)) ∪ {1} = Set.univ := by
      ext z; simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_univ, iff_true]
      fin_cases z
      · exact Or.inl rfl
      · exact Or.inr rfl
    have h1 : μ {0} + μ {1} = 1 := by
      rw [← measure_union (by simp) (measurableSet_singleton 1), huniv, measure_univ]
    have hto := congrArg ENNReal.toReal h1
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one,
      hmeas_eq] at hto
    change (μ {0}).toReal = 1 / 2; rw [hmeas_eq]; linarith
  have hρ0 : setRnDensity τ ν E 0 = 1 := by
    have htot := (lem_supp_rho_A hτ hν E).1
    rw [integral_fintype Integrable.of_finite,
      Fintype.sum_eq_add (0 : ZMod 2) 1 (by decide) fun z ⟨hz0, hz1⟩ ↦ by
        fin_cases z
        · exact (hz0 rfl).elim
        · exact (hz1 rfl).elim] at htot
    simp only [smul_eq_mul, measureReal_def, hρ1, mul_zero, add_zero, hμ0, hmeanE] at htot
    linarith
  exact ⟨hρ0, hρ1⟩

end ConcreteWitness

end Papers.arxiv_2207_04150
