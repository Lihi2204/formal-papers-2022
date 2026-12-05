module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charly Andral, Randal Douc, Hugo Marival,
   Christian P. Robert, "The importance Markov chain", arXiv:2207.08271,
   https://arxiv.org/abs/2207.08271, DOI: https://doi.org/10.1016/j.spa.2024.104316. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_08271.ExtendedChain.Basic

import PaperLib.Analysis.LectureErgodicTransformations.PointwiseErgodic

/-!
# The Extended Importance Markov Chain: Uniqueness, Strong Law, and Metropolis–Hastings Cast

Formalization of Sections 4.3–4.4, Appendix A.1, and Remark 4.2 of Charly Andral, Randal Douc,
Hugo Marival, and Christian P. Robert, *The Importance Markov Chain*
(`arxiv2_main.tex`, lines 555–719 and 1247–1327):
1. Uniqueness of the extended invariant probability measure
  `Papers.«arxiv-2207.08271».imcInvariantMeasure`
   under `SFinite` uniqueness for the instrumental kernel `Q`, via a subtraction-free excursion
   occupation measure on `X`, together with the stationary Birkhoff ergodic corollary.
2. Almost-sure termination of rejection excursions (`IsMarkovKernel`), constancy of bounded
   harmonic observables, and the universal strong law of large numbers for
   `Papers.«arxiv-2207.08271».imcKernel` (both under `IsUnbiasedRepKernel` and for general
   finite-mean
   replica kernels).
3. Casting Metropolis–Hastings chains into the Importance Markov Chain framework via the
   accepted-point kernel `Papers.«arxiv-2207.08271».mhAcceptedKernel`, tilted instrumental
   distribution
   `Papers.«arxiv-2207.08271».mhTiltedMeasure`, and one-shifted geometric replica kernel
   `Papers.«arxiv-2207.08271».mhGeomRepKernel`.
4. Concrete `[Nontrivial]` positive and negative witnesses on `Bool`.

## Main declarations

* `Papers.«arxiv-2207.08271».eq_imcInvariantMeasure_of_invariant`,
  `Papers.«arxiv-2207.08271».eq_imcInvariantMeasure_of_invariant'`,
  `Papers.«arxiv-2207.08271».ergodic_shift_markovChainLaw_imcKernel`,
  `Papers.«arxiv-2207.08271».ae_tendsto_cesaro_imcInvariantMeasure`.
* `Papers.«arxiv-2207.08271».isMarkovKernel_rejectionSubKernel_of_hasUniversalSLLN`,
  `Papers.«arxiv-2207.08271».isMarkovKernel_imcAcceptKernel_of_hasUniversalSLLN`,
  `Papers.«arxiv-2207.08271».isMarkovKernel_imcKernel_of_hasUniversalSLLN`,
  `Papers.«arxiv-2207.08271».hasConstBoundedHarmonic_imcKernel`,
  `Papers.«arxiv-2207.08271».hasUniversalSLLN_imcKernel`,
  `Papers.«arxiv-2207.08271».exists_isMarkovKernel_and_hasUniversalSLLN_imcKernel`,
  `Papers.«arxiv-2207.08271».ae_tendsto_cesaro_imcKernel`,
  `Papers.«arxiv-2207.08271».ae_tendsto_cesaro_fst_imcKernel`,
  `Papers.«arxiv-2207.08271».hasUniversalSLLN_imcKernel_of_lintegral_pos`.
* `Papers.«arxiv-2207.08271».mhIntegratedAcceptProb`, `Papers.«arxiv-2207.08271».mhAcceptedKernel`,
  `Papers.«arxiv-2207.08271».mhTiltedMeasure`, `Papers.«arxiv-2207.08271».mhGeomRepKernel`,
  `Papers.«arxiv-2207.08271».invariant_mhAcceptedKernel_mhTiltedMeasure`,
  `Papers.«arxiv-2207.08271».isUnbiasedRepKernel_mhGeomRepKernel`,
  `Papers.«arxiv-2207.08271».imcWeight_mhTiltedMeasure_ae_eq`.
* `Papers.«arxiv-2207.08271».exists_nontrivial_extendedChain_bool`,
  `Papers.«arxiv-2207.08271».exists_not_isUnbiasedRepKernel_bool`.

## Source correspondence

* `arxiv2_main.tex`:
  * `\label{prop:uniqueness}`, `\label{eq:recurr:pik}`, `\label{eq:uniq:zero}`,
    `\label{eq:uniq:two}`, `\label{eq:uniq:three}`:
    `eq_imcInvariantMeasure_of_invariant`, `eq_imcInvariantMeasure_of_invariant'`,
    `ergodic_shift_markovChainLaw_imcKernel`, `ae_tendsto_cesaro_imcInvariantMeasure`.
  * `\label{hyp:SLLN of Q}`, `\label{hyp: harmonic function}`, `\label{eq:def:h}`,
    `\label{thm: SLLN of P}`:
    `isMarkovKernel_imcAcceptKernel_of_hasUniversalSLLN`,
    `isMarkovKernel_imcKernel_of_hasUniversalSLLN`, `hasConstBoundedHarmonic_imcKernel`,
    `hasUniversalSLLN_imcKernel`, `exists_isMarkovKernel_and_hasUniversalSLLN_imcKernel`,
    `ae_tendsto_cesaro_imcKernel`, `ae_tendsto_cesaro_fst_imcKernel`,
    `hasUniversalSLLN_imcKernel_of_lintegral_pos`.
  * `\label{remark:MH}`: `mhIntegratedAcceptProb`, `mhAcceptedKernel`, `mhTiltedMeasure`,
    `mhGeomRepKernel`, `invariant_mhAcceptedKernel_mhTiltedMeasure`,
    `isUnbiasedRepKernel_mhGeomRepKernel`, `imcWeight_mhTiltedMeasure_ae_eq`.

## Formalization notes

In `arxiv2_main.tex` (line 679, `\label{thm: SLLN of P}`), the
statement explicitly lists `\label{hyp:Qinv}` and `\label{hyp:SLLN of Q}` while referring to the
unadjusted measure `\bar\pi` scaled by `\kappa^{-1}` from `\label{eq:def:pibar}` without repeating
the ambient unbiasedness hypothesis `\label{hyp:unbiased}` introduced in Section 4.1 (line 479).
Without `\label{hyp:unbiased}`, `\bar\pi` need not have total mass `1` (or can vanish identically
when `\tilde R(x, \{0\}) = 1`). In this module, `hasUniversalSLLN_imcKernel` includes
`IsUnbiasedRepKernel R₀ ϱ` (`\label{hyp:unbiased}`), while
`hasUniversalSLLN_imcKernel_of_lintegral_pos` establishes the general `R₀`-normalized strong law
without `IsUnbiasedRepKernel` whenever `0 < ∫⁻ x, ∫⁻ n, (n : ℝ≥0∞) ∂(R₀ x) ∂π₀ < ⊤`.
-/

public section

open Filter Function MeasureTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology ProbabilityTheory

open ProbabilityTheory

namespace Papers.arxiv_2207_08271

/-! ### 3. Uniqueness of the Invariant Probability Measure and Ergodic Corollary -/

section Uniqueness

variable {X : Type*} [MeasurableSpace X]

private noncomputable def sliceMeasure (μ : Measure (X × ℕ)) (k : ℕ) : Measure X :=
  (μ.restrict (Set.univ ×ˢ ({k} : Set ℕ))).map Prod.fst

private lemma sliceMeasure_apply (μ : Measure (X × ℕ)) (k : ℕ) {A : Set X} (hA : MeasurableSet A) :
    sliceMeasure μ k A = μ (A ×ˢ ({k} : Set ℕ)) := by
  rw [sliceMeasure, Measure.map_apply measurable_fst hA,
    Measure.restrict_apply (measurable_fst hA)]
  congr 1; ext ⟨x, n⟩; simp

private instance instIsFiniteMeasureSliceMeasure (μ : Measure (X × ℕ)) [IsFiniteMeasure μ]
    (k : ℕ) : IsFiniteMeasure (sliceMeasure μ k) :=
  ⟨by rw [sliceMeasure_apply μ k MeasurableSet.univ]; exact measure_lt_top μ _⟩

private lemma lintegral_sliceMeasure_eq (μ : Measure (X × ℕ)) {h : X × ℕ → ℝ≥0∞}
    (hh : Measurable h) :
    ∫⁻ p, h p ∂μ = ∑' k : ℕ, ∫⁻ x, h (x, k) ∂(sliceMeasure μ k) := by
  have hsplit : (fun p : X × ℕ ↦ h p) =
      fun p ↦ ∑' k : ℕ, (Set.univ ×ˢ ({k} : Set ℕ)).indicator h p := by
    ext ⟨x, n⟩
    symm
    refine (tsum_eq_single n fun k hk ↦ ?_).trans ?_
    · rw [indicator_of_notMem (by simp [Ne.symm hk])]
    · rw [indicator_of_mem (by simp)]
  have hm_term : ∀ k : ℕ, Measurable ((Set.univ ×ˢ ({k} : Set ℕ)).indicator h) := fun k ↦
    hh.indicator (MeasurableSet.univ.prod (measurableSet_singleton k))
  conv_lhs => rw [hsplit]
  rw [lintegral_tsum fun k ↦ (hm_term k).aemeasurable]
  refine tsum_congr fun k ↦ ?_
  rw [lintegral_indicator (MeasurableSet.univ.prod (measurableSet_singleton k)), sliceMeasure]
  rw [lintegral_map (f := fun x : X ↦ h (x, k))
    (hh.comp (measurable_id.prodMk measurable_const)) measurable_fst]
  exact setLIntegral_congr_fun (MeasurableSet.univ.prod (measurableSet_singleton k))
    fun ⟨x, n⟩ hxn ↦ by
      simp only [mem_prod, mem_univ, mem_singleton_iff, true_and] at hxn
      subst hxn; rfl

private lemma sliceMeasure_zero_invariant_imcAcceptKernel {Q : Kernel X X} [IsSubMarkovKernel Q]
    (R₀ : Kernel X ℕ) {ν : Measure (X × ℕ)} [IsFiniteMeasure ν]
    (hinv : (imcKernel Q R₀).Invariant ν) :
    (imcAcceptKernel Q R₀).Invariant (sliceMeasure ν 0) := by
  let S := imcAcceptKernel Q R₀
  let P := imcKernel Q R₀
  ext A hA
  have hfst : ν (A ×ˢ Set.univ) = (P ∘ₘ ν) (A ×ˢ Set.univ) := by rw [hinv.def]
  have hm_ind : Measurable ((A ×ˢ (Set.univ : Set ℕ)).indicator (1 : X × ℕ → ℝ≥0∞)) :=
    measurable_one.indicator (hA.prod MeasurableSet.univ)
  have hlhs : ν (A ×ˢ Set.univ) = ∑' k : ℕ, sliceMeasure ν k A := by
    rw [← lintegral_indicator_one (hA.prod MeasurableSet.univ),
      lintegral_sliceMeasure_eq ν hm_ind]
    refine tsum_congr fun k ↦ ?_
    rw [← lintegral_indicator_one hA]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : x ∈ A <;> simp [hx]
  have hrhs : (P ∘ₘ ν) (A ×ˢ Set.univ) =
      (S ∘ₘ sliceMeasure ν 0) A + ∑' k : ℕ, sliceMeasure ν (k + 1) A := by
    rw [Measure.bind_apply (hA.prod MeasurableSet.univ) P.aemeasurable,
      lintegral_sliceMeasure_eq ν (P.measurable_coe (hA.prod MeasurableSet.univ)),
      tsum_eq_zero_add' CompleteLattice.summable]
    congr 1
    · have h0 : ∀ x, P (x, 0) (A ×ˢ Set.univ) = S x A := fun x ↦ by
        rw [imcKernel_zero, Measure.compProd_apply_prod hA MeasurableSet.univ]
        simp [S]
      simp_rw [h0, ← Measure.bind_apply hA S.aemeasurable]
    · refine tsum_congr fun k ↦ ?_
      have hsucc : ∀ x, P (x, k + 1) (A ×ˢ Set.univ) = A.indicator 1 x := fun x ↦ by
        rw [imcKernel_succ, Measure.dirac_apply' _ (hA.prod MeasurableSet.univ)]
        by_cases hx : x ∈ A <;> simp [hx]
      simp_rw [hsucc, lintegral_indicator_one hA]
  rw [hlhs, tsum_eq_zero_add' CompleteLattice.summable, hrhs] at hfst
  have hfin : (∑' k : ℕ, sliceMeasure ν (k + 1) A) ≠ ⊤ := by
    have hle : (∑' k : ℕ, sliceMeasure ν (k + 1) A) ≤ ν Set.univ := by
      have hle' : (∑' k : ℕ, sliceMeasure ν (k + 1) A) ≤ ∑' k : ℕ, sliceMeasure ν k Set.univ := by
        calc (∑' k : ℕ, sliceMeasure ν (k + 1) A)
          _ ≤ ∑' k : ℕ, sliceMeasure ν (k + 1) Set.univ :=
              tsum_le_tsum (fun k ↦ measure_mono (subset_univ A))
          _ ≤ ∑' k : ℕ, sliceMeasure ν k Set.univ := by
              rw [tsum_eq_zero_add' (f := fun k : ℕ ↦ sliceMeasure ν k Set.univ)
                CompleteLattice.summable]
              exact le_add_self
      refine hle'.trans_eq ?_
      have h1 := lintegral_sliceMeasure_eq ν (h := fun _ ↦ (1 : ℝ≥0∞)) measurable_one
      simpa [lintegral_const] using h1.symm
    exact ne_top_of_le_ne_top (measure_ne_top ν Set.univ) hle
  have hfst' : sliceMeasure ν 0 A + ∑' k : ℕ, sliceMeasure ν (k + 1) A =
      (S ∘ₘ sliceMeasure ν 0) A + ∑' k : ℕ, sliceMeasure ν (k + 1) A := hfst
  exact ((ENNReal.add_left_inj hfin).mp hfst').symm

private lemma sliceMeasure_succ_add_eq {Q : Kernel X X} [IsSubMarkovKernel Q]
    (R₀ : Kernel X ℕ) {ν : Measure (X × ℕ)} [IsFiniteMeasure ν]
    (hinv : (imcKernel Q R₀).Invariant ν) (k : ℕ) {A : Set X} (hA : MeasurableSet A) :
    sliceMeasure ν k A =
      sliceMeasure ν (k + 1) A + ∫⁻ x in A, remRepKernel R₀ x {k} ∂(sliceMeasure ν 0) := by
  let S := imcAcceptKernel Q R₀
  let R := remRepKernel R₀
  let P := imcKernel Q R₀
  have hS_inv := sliceMeasure_zero_invariant_imcAcceptKernel R₀ hinv
  have hk_eq : ν (A ×ˢ ({k} : Set ℕ)) = (P ∘ₘ ν) (A ×ˢ ({k} : Set ℕ)) := by rw [hinv.def]
  rw [← sliceMeasure_apply ν k hA,
    Measure.bind_apply (hA.prod (measurableSet_singleton k)) P.aemeasurable,
    lintegral_sliceMeasure_eq ν (P.measurable_coe (hA.prod (measurableSet_singleton k))),
    tsum_eq_zero_add' CompleteLattice.summable] at hk_eq
  have h0 : ∫⁻ x, P (x, 0) (A ×ˢ {k}) ∂(sliceMeasure ν 0) =
      ∫⁻ x in A, R x {k} ∂(sliceMeasure ν 0) := by
    have hP0 : ∀ x, P (x, 0) (A ×ˢ {k}) =
        ∫⁻ x', A.indicator 1 x' * R x' {k} ∂(S x) := fun x ↦ by
      rw [imcKernel_zero, Measure.compProd_apply (hA.prod (measurableSet_singleton k))]
      refine lintegral_congr fun x' ↦ ?_
      by_cases hx' : x' ∈ A
      · have hpre : Prod.mk x' ⁻¹' (A ×ˢ ({k} : Set ℕ)) = {k} := by ext m; simp [hx']
        rw [hpre, indicator_of_mem hx', Pi.one_apply, one_mul]
      · have hpre : Prod.mk x' ⁻¹' (A ×ˢ ({k} : Set ℕ)) = ∅ := by ext m; simp [hx']
        simp [hx', hpre]
    have hm_AR : Measurable fun x' : X ↦ A.indicator (1 : X → ℝ≥0∞) x' * R x' {k} :=
      (measurable_one.indicator hA).mul (R.measurable_coe (measurableSet_singleton k))
    simp_rw [hP0]
    rw [← Measure.lintegral_bind S.aemeasurable hm_AR.aemeasurable, hS_inv.def,
      ← lintegral_indicator hA]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : x ∈ A <;> simp [hx]
  have htail : (∑' m : ℕ, ∫⁻ x, P (x, m + 1) (A ×ˢ {k}) ∂(sliceMeasure ν (m + 1))) =
      sliceMeasure ν (k + 1) A := by
    rw [tsum_eq_single k]
    · have hk1 : ∀ x, P (x, k + 1) (A ×ˢ {k}) = A.indicator 1 x := fun x ↦ by
        rw [imcKernel_succ, Measure.dirac_apply' _ (hA.prod (measurableSet_singleton k))]
        by_cases hx : x ∈ A <;> simp [hx]
      simp_rw [hk1, lintegral_indicator_one hA]
    · intro m hm
      have hm0 : ∀ x, P (x, m + 1) (A ×ˢ {k}) = 0 := fun x ↦ by
        rw [imcKernel_succ, Measure.dirac_apply' _ (hA.prod (measurableSet_singleton k))]
        simp [hm]
      simp [hm0]
  rw [hk_eq, h0, htail, add_comm]

private lemma sliceMeasure_eq_withDensity_Ici {Q : Kernel X X} [IsSubMarkovKernel Q]
    (R₀ : Kernel X ℕ) {ν : Measure (X × ℕ)} [IsFiniteMeasure ν]
    (hinv : (imcKernel Q R₀).Invariant ν) (k : ℕ) :
    sliceMeasure ν k = (sliceMeasure ν 0).withDensity (fun x ↦ remRepKernel R₀ x (Set.Ici k)) := by
  let R := remRepKernel R₀
  have hrec : ∀ m : ℕ, ∀ {A : Set X}, MeasurableSet A →
      sliceMeasure ν 0 A = sliceMeasure ν m A +
        ∫⁻ x in A, (∑ j ∈ Finset.range m, R x {j}) ∂(sliceMeasure ν 0) := fun m A hA ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      have hstep := sliceMeasure_succ_add_eq R₀ hinv m hA
      have hm_sum : Measurable fun x : X ↦ ∑ j ∈ Finset.range m, R x {j} :=
        Finset.measurable_sum _ fun j _ ↦ R.measurable_coe (measurableSet_singleton j)
      rw [ih, hstep, add_assoc, add_comm (∫⁻ x in A, R x {m} ∂sliceMeasure ν 0),
        ← lintegral_add_left hm_sum]
      congr 2; ext x; rw [Finset.sum_range_succ]
  ext A hA
  have hsum_tail : ∀ x, (∑ j ∈ Finset.range k, R x {j}) + R x (Set.Ici k) = 1 := fun x ↦ by
    have hdisj : Pairwise (Disjoint on fun j : ℕ ↦ ({j} : Set ℕ)) :=
      fun _ _ hne ↦ Set.disjoint_singleton.mpr hne
    have hfin : (⋃ j ∈ Finset.range k, ({j} : Set ℕ)) ∪ Set.Ici k = Set.univ := by
      ext m; simp only [mem_union, mem_iUnion, Finset.mem_range, mem_singleton_iff,
        mem_Ici, mem_univ, iff_true]
      by_cases hmk : m < k
      · exact Or.inl ⟨m, hmk, rfl⟩
      · exact Or.inr (le_of_not_gt hmk)
    have hdisj_union : Disjoint (⋃ j ∈ Finset.range k, ({j} : Set ℕ)) (Set.Ici k) := by
      simp only [disjoint_left, mem_iUnion, Finset.mem_range, mem_singleton_iff,
        mem_Ici, not_le]
      rintro _ ⟨j, hj, rfl⟩; exact hj
    have hrange_eq : R x (⋃ j ∈ Finset.range k, ({j} : Set ℕ)) = ∑ j ∈ Finset.range k, R x {j} := by
      rw [measure_biUnion_finset (fun a _ b _ hab ↦ hdisj hab)
        (fun j _ ↦ measurableSet_singleton j)]
    rw [← hrange_eq, ← measure_union hdisj_union measurableSet_Ici, hfin, measure_univ]
  have htotal : sliceMeasure ν 0 A =
      (∫⁻ x in A, (∑ j ∈ Finset.range k, R x {j}) ∂sliceMeasure ν 0) +
        (sliceMeasure ν 0).withDensity (fun x ↦ R x (Set.Ici k)) A := by
    rw [withDensity_apply _ hA, ← lintegral_add_left
      (Finset.measurable_sum _ fun j _ ↦ R.measurable_coe (measurableSet_singleton j))]
    simp_rw [hsum_tail, lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter,
      one_mul]
  have hrec_k := hrec k hA
  rw [htotal] at hrec_k
  have hfin : (∫⁻ x in A, ∑ j ∈ Finset.range k, R x {j} ∂sliceMeasure ν 0) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (measure_ne_top (sliceMeasure ν 0) A) ?_
    calc ∫⁻ x in A, ∑ j ∈ Finset.range k, R x {j} ∂sliceMeasure ν 0
      _ ≤ ∫⁻ _ in A, (1 : ℝ≥0∞) ∂sliceMeasure ν 0 :=
          lintegral_mono fun x ↦ by rw [← hsum_tail x]; exact le_self_add
      _ = sliceMeasure ν 0 A := by simp
  have hrec_k' : ((sliceMeasure ν 0).withDensity (fun x ↦ R x (Set.Ici k)) A) +
        ∫⁻ x in A, ∑ j ∈ Finset.range k, R x {j} ∂sliceMeasure ν 0 =
      sliceMeasure ν k A + ∫⁻ x in A, ∑ j ∈ Finset.range k, R x {j} ∂sliceMeasure ν 0 := by
    rw [add_comm ((sliceMeasure ν 0).withDensity (fun x ↦ R x (Set.Ici k)) A), hrec_k, add_comm]
  exact ((ENNReal.add_left_inj hfin).mp hrec_k').symm

private lemma lintegral_invariant_imcKernel_eq_slice_zero {Q : Kernel X X} [IsSubMarkovKernel Q]
    (R₀ : Kernel X ℕ) {ν : Measure (X × ℕ)} [IsFiniteMeasure ν]
    (hinv : (imcKernel Q R₀).Invariant ν) {h : X × ℕ → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ p, h p ∂ν =
      ∑' k : ℕ, ∫⁻ x, remRepKernel R₀ x (Set.Ici k) * h (x, k) ∂(sliceMeasure ν 0) := by
  rw [lintegral_sliceMeasure_eq ν hh]
  refine tsum_congr fun k ↦ ?_
  rw [sliceMeasure_eq_withDensity_Ici R₀ hinv k]
  exact lintegral_withDensity_eq_lintegral_mul (sliceMeasure ν 0)
    ((remRepKernel R₀).measurable_coe measurableSet_Ici)
    (hh.comp (measurable_id.prodMk measurable_const))

private lemma bind_rejectionAccept_add_rejectionReject (Q : Kernel X X) {ρ : X → ℝ}
    (hρ : Measurable ρ) (hIcc : ∀ x, ρ x ∈ Set.Icc 0 1) (μ : Measure X) :
    Q ∘ₘ μ = rejectionAcceptKernel Q ρ ∘ₘ μ + rejectionRejectKernel Q ρ ∘ₘ μ := by
  ext s hs
  rw [add_apply, Measure.bind_apply hs Q.aemeasurable,
    Measure.bind_apply hs (rejectionAcceptKernel Q ρ).aemeasurable,
    Measure.bind_apply hs (rejectionRejectKernel Q ρ).aemeasurable,
    ← lintegral_add_left ((rejectionAcceptKernel Q ρ).measurable_coe hs)]
  refine lintegral_congr fun x ↦ ?_
  rw [rejectionAcceptKernel_apply_of_le_one Q hρ (fun y ↦ (hIcc y).2) x,
    rejectionRejectKernel_apply_of_mem_Icc Q hρ hIcc x,
    withDensity_apply _ hs, withDensity_apply _ hs, ← lintegral_indicator hs,
    ← lintegral_indicator hs]
  have hind_add := lintegral_add_left (μ := Q x)
    ((ENNReal.measurable_ofReal.comp hρ).indicator hs)
    (s.indicator fun z ↦ ENNReal.ofReal (1 - ρ z))
  dsimp only [Function.comp_def] at hind_add
  rw [← hind_add]
  have hpt : (fun y ↦ s.indicator (fun z ↦ ENNReal.ofReal (ρ z)) y +
        s.indicator (fun z ↦ ENNReal.ofReal (1 - ρ z)) y) =
      s.indicator (1 : X → ℝ≥0∞) := by
    ext y
    by_cases hy : y ∈ s
    · simp [hy, ← ENNReal.ofReal_add (hIcc y).1 (sub_nonneg.mpr (hIcc y).2)]
    · simp [hy]
  rw [hpt, lintegral_indicator_one hs]

private lemma sfinite_excursion_measure_invariant {Q : Kernel X X} [IsMarkovKernel Q]
    (R₀ : Kernel X ℕ) [IsSubMarkovKernel R₀] {ν₀ : Measure X} [IsFiniteMeasure ν₀]
    (hS : (imcAcceptKernel Q R₀).Invariant ν₀) :
    let ρ := repAcceptProb R₀
    let Q_rej := rejectionRejectKernel Q ρ
    let μ₁ := Measure.sum fun m : ℕ ↦ (Q_rej ^ m) ∘ₘ ν₀
    SFinite μ₁ ∧ Q.Invariant μ₁ ∧
      (Q ∘ₘ μ₁).withDensity (fun x ↦ ENNReal.ofReal (ρ x)) = ν₀ := by
  intro ρ Q_rej μ₁
  have hρ_meas : Measurable ρ := measurable_repAcceptProb R₀
  have hρ_Icc : ∀ x, ρ x ∈ Set.Icc 0 1 := repAcceptProb_mem_Icc R₀
  have hS_eq : imcAcceptKernel Q R₀ =
      Kernel.sum fun m : ℕ ↦ rejectionAcceptKernel Q ρ ∘ₖ (Q_rej ^ m) := by
    rw [imcAcceptKernel_def, rejectionSubKernel_def]
  have hterm_fin : ∀ m : ℕ, IsFiniteMeasure ((Q_rej ^ m) ∘ₘ ν₀) := fun m ↦ by
    have : IsFiniteKernel (Q_rej ^ m) := inferInstance
    infer_instance
  have hμ₁_sf : SFinite μ₁ := inferInstance
  have hacc_μ₁ : rejectionAcceptKernel Q ρ ∘ₘ μ₁ = ν₀ := by
    calc rejectionAcceptKernel Q ρ ∘ₘ μ₁
      _ = Measure.sum fun m : ℕ ↦ rejectionAcceptKernel Q ρ ∘ₘ ((Q_rej ^ m) ∘ₘ ν₀) :=
          Measure.bind_sum _ _ (rejectionAcceptKernel Q ρ).aemeasurable
      _ = Measure.sum fun m : ℕ ↦ (rejectionAcceptKernel Q ρ ∘ₖ (Q_rej ^ m)) ∘ₘ ν₀ := by
          refine congrArg Measure.sum (funext fun m ↦ ?_); exact Measure.comp_assoc
      _ = (Kernel.sum fun m : ℕ ↦ rejectionAcceptKernel Q ρ ∘ₖ (Q_rej ^ m)) ∘ₘ ν₀ := by
          ext s hs
          rw [Measure.sum_apply _ hs, Measure.bind_apply hs (Kernel.aemeasurable _)]
          simp_rw [Kernel.sum_apply' _ _ hs, Measure.bind_apply hs (Kernel.aemeasurable _)]
          exact (lintegral_tsum fun m ↦ (Kernel.measurable_coe _ hs).aemeasurable).symm
      _ = imcAcceptKernel Q R₀ ∘ₘ ν₀ := by rw [← hS_eq]
      _ = ν₀ := hS.def
  have hrej_μ₁ : Q_rej ∘ₘ μ₁ = Measure.sum fun m : ℕ ↦ (Q_rej ^ (m + 1)) ∘ₘ ν₀ := by
    calc Q_rej ∘ₘ μ₁
      _ = Measure.sum fun m : ℕ ↦ Q_rej ∘ₘ ((Q_rej ^ m) ∘ₘ ν₀) :=
          Measure.bind_sum _ _ Q_rej.aemeasurable
      _ = Measure.sum fun m : ℕ ↦ (Q_rej ^ (m + 1)) ∘ₘ ν₀ := by
          refine congrArg Measure.sum (funext fun m ↦ ?_)
          have hpow : Q_rej ∘ₖ (Q_rej ^ m) = Q_rej ^ (m + 1) := (pow_succ' Q_rej m).symm
          rw [Measure.comp_assoc, hpow]
  have hQ_inv : Q.Invariant μ₁ := by
    rw [Kernel.Invariant, bind_rejectionAccept_add_rejectionReject Q hρ_meas hρ_Icc μ₁,
      hacc_μ₁, hrej_μ₁]
    ext s hs
    rw [add_apply, Measure.sum_apply _ hs, Measure.sum_apply _ hs]
    conv_rhs => rw [tsum_eq_zero_add' CompleteLattice.summable]
    simp only [pow_zero, Kernel.one_def, Measure.id_comp]
  have hwd_eq : (Q ∘ₘ μ₁).withDensity (fun x ↦ ENNReal.ofReal (ρ x)) = ν₀ := by
    rw [← hacc_μ₁]
    ext s hs
    rw [withDensity_apply _ hs, Measure.bind_apply hs (rejectionAcceptKernel Q ρ).aemeasurable,
      ← lintegral_indicator hs]
    have hbind := Measure.lintegral_bind Q.aemeasurable
      ((ENNReal.measurable_ofReal.comp hρ_meas).indicator hs).aemeasurable (m := μ₁)
    dsimp only [Function.comp_def] at hbind
    rw [hbind]
    refine lintegral_congr fun x ↦ ?_
    rw [rejectionAcceptKernel_apply_of_le_one Q hρ_meas (fun y ↦ (hρ_Icc y).2) x,
      withDensity_apply _ hs, lintegral_indicator hs]
  exact ⟨hμ₁_sf, hQ_inv, hwd_eq⟩

/-- **Uniqueness of the invariant probability measure**:
if every `SFinite` `Q`-invariant measure is `c • π₀` for some `c : ℝ≥0∞`, then under `(H1)` and
`(H2)`, `imcInvariantMeasure π₀ R₀ κ` is the unique invariant probability measure for
`imcKernel Q R₀`. -/
theorem eq_imcInvariantMeasure_of_invariant {π π₀ : Measure X} [IsProbabilityMeasure π]
    [IsProbabilityMeasure π₀] (habs : π ≪ π₀) {κ : ℝ} (hκ : 0 < κ) {ϱ : X → ℝ}
    (hϱ : ϱ =ᵐ[π₀] imcWeight π π₀ κ) {R₀ : Kernel X ℕ} (hunb : IsUnbiasedRepKernel R₀ ϱ)
    {Q : Kernel X X} [IsMarkovKernel Q]
    (huniq : ∀ μ : Measure X, SFinite μ → Q.Invariant μ → ∃ c : ℝ≥0∞, μ = c • π₀)
    {ν : Measure (X × ℕ)} [IsProbabilityMeasure ν] (hν : (imcKernel Q R₀).Invariant ν) :
    ν = imcInvariantMeasure π₀ R₀ κ := by
  have : IsMarkovKernel R₀ := hunb.isMarkovKernel
  let ρ := repAcceptProb R₀
  let ν₀ := sliceMeasure ν 0
  have hS_inv : (imcAcceptKernel Q R₀).Invariant ν₀ :=
    sliceMeasure_zero_invariant_imcAcceptKernel R₀ hν
  obtain ⟨hμ₁_sf, hQ_inv, hwd_eq⟩ := sfinite_excursion_measure_invariant R₀ hS_inv
  obtain ⟨c, hc⟩ := huniq _ hμ₁_sf hQ_inv
  have hν₀_eq : ν₀ = c • π₀.withDensity (fun x ↦ ENNReal.ofReal (ρ x)) := by
    rw [← hwd_eq, hQ_inv.def, hc, withDensity_smul_measure]
  have hm_of_ρ : Measurable (fun x : X ↦ ENNReal.ofReal (ρ x)) :=
    ENNReal.measurable_ofReal.comp (measurable_repAcceptProb R₀)
  have h1 : (1 : ℝ≥0∞) = c * ENNReal.ofReal κ := by
    calc (1 : ℝ≥0∞) = ν Set.univ := (measure_univ).symm
      _ = ∫⁻ _, (1 : ℝ≥0∞) ∂ν := by simp
      _ = ∑' k : ℕ, ∫⁻ x, remRepKernel R₀ x (Set.Ici k) ∂ν₀ := by
          simpa using lintegral_invariant_imcKernel_eq_slice_zero R₀ hν measurable_one
      _ = ∑' k : ℕ, c * ∫⁻ x, ENNReal.ofReal (ρ x) * remRepKernel R₀ x (Set.Ici k) ∂π₀ := by
          refine tsum_congr fun k ↦ ?_
          rw [hν₀_eq, lintegral_smul_measure]
          have hwd := lintegral_withDensity_eq_lintegral_mul π₀ hm_of_ρ
            ((remRepKernel R₀).measurable_coe (measurableSet_Ici (a := k)))
          simp only [Pi.mul_apply] at hwd
          rw [hwd]; rfl
      _ = c * ∑' k : ℕ, ∫⁻ x, R₀ x (Set.Ici (k + 1)) ∂π₀ := by
          rw [ENNReal.tsum_mul_left]
          congr 1
          refine tsum_congr fun k ↦ lintegral_congr fun x ↦ ?_
          exact ofReal_repAcceptProb_mul_remRepKernel_Ici R₀ x k
      _ = c * ∫⁻ x, ∑' k : ℕ, R₀ x (Set.Ici (k + 1)) ∂π₀ := by
          congr 1
          exact (lintegral_tsum fun k ↦ (R₀.measurable_coe measurableSet_Ici).aemeasurable).symm
      _ = c * ∫⁻ x, ∫⁻ n : ℕ, (n : ℝ≥0∞) ∂(R₀ x) ∂π₀ := by
          congr 2 with x; exact tsum_Ici_succ_eq_lintegral_nat (R₀ x)
      _ = c * ∫⁻ x, ENNReal.ofReal (imcWeight π π₀ κ x) ∂π₀ := by
          congr 1
          refine lintegral_congr_ae ?_
          filter_upwards [hϱ] with x hx
          rw [hunb.lintegral_eq x, hx]
      _ = c * ENNReal.ofReal κ := by
          rw [lintegral_imcWeight habs hκ.le, measure_univ, mul_one]
  have hc_eq : c = (ENNReal.ofReal κ)⁻¹ := by
    have hc' := congrArg (· * (ENNReal.ofReal κ)⁻¹) h1
    rw [one_mul, mul_assoc, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hκ).ne'
      ENNReal.ofReal_ne_top, mul_one] at hc'
    exact hc'.symm
  ext s hs
  rw [← lintegral_indicator_one hs,
    lintegral_invariant_imcKernel_eq_slice_zero R₀ hν (measurable_one.indicator hs),
    ← lintegral_indicator_one hs,
    lintegral_imcInvariantMeasure_tail π₀ R₀ κ (measurable_one.indicator hs)]
  change ∑' k : ℕ, ∫⁻ x, remRepKernel R₀ x (Set.Ici k) * s.indicator 1 (x, k) ∂ν₀ = _
  rw [hν₀_eq, hc_eq, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  have hm_rhs : Measurable fun x : X ↦
      remRepKernel R₀ x (Set.Ici k) * s.indicator (1 : X × ℕ → ℝ≥0∞) (x, k) :=
    ((remRepKernel R₀).measurable_coe measurableSet_Ici).mul
      ((measurable_one.indicator hs).comp (measurable_id.prodMk measurable_const))
  have hwd := lintegral_withDensity_eq_lintegral_mul π₀ hm_of_ρ hm_rhs
  simp only [Pi.mul_apply] at hwd
  rw [lintegral_smul_measure, hwd]
  congr 1
  refine lintegral_congr fun x ↦ ?_
  dsimp only [ρ]; ring

theorem eq_imcInvariantMeasure_of_invariant' {π π₀ : Measure X} [IsProbabilityMeasure π]
    [IsProbabilityMeasure π₀] (habs : π ≪ π₀) {κ : ℝ} (hκ : 0 < κ) {ϱ : X → ℝ}
    (hϱ : ϱ =ᵐ[π₀] imcWeight π π₀ κ) {R₀ : Kernel X ℕ} (hunb : IsUnbiasedRepKernel R₀ ϱ)
    {Q : Kernel X X} [IsMarkovKernel Q]
    (huniq : ∀ μ : Measure X, Q.Invariant μ → ∃ c : ℝ≥0∞, μ = c • π₀)
    {ν : Measure (X × ℕ)} [IsProbabilityMeasure ν] (hν : (imcKernel Q R₀).Invariant ν) :
    ν = imcInvariantMeasure π₀ R₀ κ :=
  eq_imcInvariantMeasure_of_invariant habs hκ hϱ hunb (fun μ _ hμ ↦ huniq μ hμ) hν

theorem ergodic_shift_markovChainLaw_imcKernel {π π₀ : Measure X} [IsProbabilityMeasure π]
    [IsProbabilityMeasure π₀] (habs : π ≪ π₀) {κ : ℝ} (hκ : 0 < κ) {ϱ : X → ℝ}
    (hϱ : ϱ =ᵐ[π₀] imcWeight π π₀ κ) {R₀ : Kernel X ℕ} (hunb : IsUnbiasedRepKernel R₀ ϱ)
    {Q : Kernel X X} [IsMarkovKernel Q] [IsMarkovKernel (imcKernel Q R₀)]
    (hQ : Q.Invariant π₀)
    (huniq : ∀ μ : Measure X, SFinite μ → Q.Invariant μ → ∃ c : ℝ≥0∞, μ = c • π₀) :
    Ergodic (shift (X × ℕ))
      (markovChainLaw (imcInvariantMeasure π₀ R₀ κ) (imcKernel Q R₀)) := by
  have : IsMarkovKernel R₀ := hunb.isMarkovKernel
  let barPi := imcInvariantMeasure π₀ R₀ κ
  have hprob : IsProbabilityMeasure barPi :=
    isProbabilityMeasure_imcInvariantMeasure habs hκ hϱ hunb
  have hinv : (imcKernel Q R₀).Invariant barPi := invariant_imcKernel_imcInvariantMeasure hQ κ
  rw [hinv.ergodic_shift_markovChainLaw_iff_extremal]
  intro ν₁ ν₂ _ _ hinv₁ hinv₂ _ _ _ _
  exact ⟨eq_imcInvariantMeasure_of_invariant habs hκ hϱ hunb huniq hinv₁,
    eq_imcInvariantMeasure_of_invariant habs hκ hϱ hunb huniq hinv₂⟩

theorem ae_tendsto_cesaro_imcInvariantMeasure {π π₀ : Measure X} [IsProbabilityMeasure π]
    [IsProbabilityMeasure π₀] (habs : π ≪ π₀) {κ : ℝ} (hκ : 0 < κ) {ϱ : X → ℝ}
    (hϱ : ϱ =ᵐ[π₀] imcWeight π π₀ κ) {R₀ : Kernel X ℕ} (hunb : IsUnbiasedRepKernel R₀ ϱ)
    {Q : Kernel X X} [IsMarkovKernel Q] [IsMarkovKernel (imcKernel Q R₀)]
    (hQ : Q.Invariant π₀)
    (huniq : ∀ μ : Measure X, SFinite μ → Q.Invariant μ → ∃ c : ℝ≥0∞, μ = c • π₀)
    {g : X × ℕ → ℝ} (hg : Integrable g (imcInvariantMeasure π₀ R₀ κ)) :
    ∀ᵐ ω ∂markovChainLaw (imcInvariantMeasure π₀ R₀ κ) (imcKernel Q R₀),
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, g (ω k)) atTop
        (𝓝 (∫ p, g p ∂(imcInvariantMeasure π₀ R₀ κ))) := by
  have : IsMarkovKernel R₀ := hunb.isMarkovKernel
  let barPi := imcInvariantMeasure π₀ R₀ κ
  let P := imcKernel Q R₀
  have hprob : IsProbabilityMeasure barPi :=
    isProbabilityMeasure_imcInvariantMeasure habs hκ hϱ hunb
  have herg := ergodic_shift_markovChainLaw_imcKernel habs hκ hϱ hunb hQ huniq
  have hmap0 : (markovChainLaw barPi P).map (fun ω ↦ ω 0) = barPi :=
    markovChainLaw_map_eval_zero barPi P
  have hF_int : Integrable (fun ω : ℕ → X × ℕ ↦ g (ω 0)) (markovChainLaw barPi P) :=
    (integrable_map_measure (g := g) (f := fun ω : ℕ → X × ℕ ↦ ω 0)
      (hmap0.symm ▸ hg.aestronglyMeasurable) (measurable_pi_apply 0).aemeasurable).mp
      (hmap0.symm ▸ hg)
  have hF_eq : ∫ ω, g (ω 0) ∂markovChainLaw barPi P = ∫ p, g p ∂barPi := by
    rw [← integral_map (measurable_pi_apply 0).aemeasurable
      (hmap0.symm ▸ hg.aestronglyMeasurable), hmap0]
  filter_upwards [herg.ae_tendsto_birkhoffAverage_integral hF_int] with ω hω
  rw [hF_eq] at hω
  exact hω.congr fun n ↦ by simp [birkhoffAverage, birkhoffSum, shift_iterate_apply]

end Uniqueness

/-! ### 4. Universal Strong Law of Large Numbers for `imcKernel` -/

section UniversalSLLN

variable {X : Type*} [MeasurableSpace X]

private lemma integrable_of_bdd_finite' {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {h : α → ℝ} (hh : Measurable h) {C : ℝ} (hC : ∀ x, |h x| ≤ C) :
    Integrable h μ :=
  (integrable_const C).mono' hh.aestronglyMeasurable
    (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hC x)

theorem isMarkovKernel_rejectionSubKernel_of_hasUniversalSLLN {Q : Kernel X X} [IsMarkovKernel Q]
    {π₀ : Measure X} [IsProbabilityMeasure π₀] (hlln : Q.HasUniversalSLLN π₀) {ρ : X → ℝ}
    (hρ : Measurable ρ) (hIcc : ∀ x, ρ x ∈ Set.Icc 0 1) (hpos : 0 < ∫ x, ρ x ∂π₀) :
    IsMarkovKernel (rejectionSubKernel Q ρ) := by
  refine isMarkovKernel_rejectionSubKernel Q hρ hIcc fun x ↦ ?_
  let Px := markovChainLaw (Measure.dirac x) Q
  let prodF : ℕ → (ℕ → X) → ℝ≥0∞ := fun K ω ↦ ∏ i ∈ Finset.Icc 1 K, ENNReal.ofReal (1 - ρ (ω i))
  have hm_prod : ∀ K : ℕ, Measurable (prodF K) := fun K ↦
    Finset.measurable_prod _ fun i _ ↦
      ENNReal.measurable_ofReal.comp ((measurable_const.sub hρ).comp (measurable_pi_apply i))
  have hle1 : ∀ K ω, prodF K ω ≤ 1 := fun K ω ↦
    Finset.prod_le_one fun i _ ↦ ENNReal.ofReal_le_one.mpr (by linarith [(hIcc (ω i)).1])
  have hint_ρ : Integrable ρ π₀ :=
    integrable_of_bdd_finite' hρ (C := 1) fun y ↦ by
      rw [abs_of_nonneg (hIcc y).1]; exact (hIcc y).2
  have hae_slln := hlln.ae_tendsto_cesaro_Icc (Measure.dirac x) hρ hint_ρ
  have hae_zero : ∀ᵐ ω ∂Px, Tendsto (fun K : ℕ ↦ prodF K ω) atTop (𝓝 0) := by
    filter_upwards [hae_slln] with ω hω
    have hsum_top : Tendsto (fun K : ℕ ↦ ∑ i ∈ Finset.Icc 1 K, ρ (ω i)) atTop atTop := by
      have hmul : Tendsto (fun K : ℕ ↦ (K : ℝ) * ((K : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 K, ρ (ω i)))
          atTop atTop := tendsto_natCast_atTop_atTop.atTop_mul_pos hpos hω
      refine hmul.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with K hK
      have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hK0]
    have hexp_zero : Tendsto (fun K : ℕ ↦ Real.exp (-∑ i ∈ Finset.Icc 1 K, ρ (ω i)))
        atTop (𝓝 0) := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hsum_top)
    have hreal_zero : Tendsto (fun K : ℕ ↦ ∏ i ∈ Finset.Icc 1 K, (1 - ρ (ω i))) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hexp_zero
        (fun K ↦ Finset.prod_nonneg fun i _ ↦ sub_nonneg.mpr (hIcc (ω i)).2) fun K ↦ ?_
      calc ∏ i ∈ Finset.Icc 1 K, (1 - ρ (ω i))
        _ ≤ ∏ i ∈ Finset.Icc 1 K, Real.exp (-ρ (ω i)) :=
            Finset.prod_le_prod₀ (fun i _ ↦ sub_nonneg.mpr (hIcc (ω i)).2)
              fun i _ ↦ by linarith [Real.add_one_le_exp (-ρ (ω i))]
        _ = Real.exp (-∑ i ∈ Finset.Icc 1 K, ρ (ω i)) := by
            rw [← Real.exp_sum, Finset.sum_neg_distrib]
    have hev : (fun K : ℕ ↦ prodF K ω) =
        fun K ↦ ENNReal.ofReal (∏ i ∈ Finset.Icc 1 K, (1 - ρ (ω i))) :=
      funext fun K ↦ (ENNReal.ofReal_prod_of_nonneg fun i _ ↦ sub_nonneg.mpr (hIcc (ω i)).2).symm
    rw [hev, ← ENNReal.ofReal_zero]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal_zero
  simpa using tendsto_lintegral_of_dominated_convergence (fun _ ↦ (1 : ℝ≥0∞))
    hm_prod (fun K ↦ ae_of_all _ (hle1 K)) (by simp) hae_zero

theorem isMarkovKernel_imcAcceptKernel_of_hasUniversalSLLN_pos {Q : Kernel X X} [IsMarkovKernel Q]
    {π₀ : Measure X} [IsProbabilityMeasure π₀] (hlln : Q.HasUniversalSLLN π₀)
    {R₀ : Kernel X ℕ} [IsSubMarkovKernel R₀] (hpos : 0 < ∫ x, repAcceptProb R₀ x ∂π₀) :
    IsMarkovKernel (imcAcceptKernel Q R₀) := by
  rw [imcAcceptKernel_def]
  exact isMarkovKernel_rejectionSubKernel_of_hasUniversalSLLN hlln
    (measurable_repAcceptProb R₀) (repAcceptProb_mem_Icc R₀) hpos

theorem isMarkovKernel_imcAcceptKernel_of_hasUniversalSLLN {π π₀ : Measure X}
    [IsProbabilityMeasure π] [IsProbabilityMeasure π₀] (habs : π ≪ π₀) {κ : ℝ} (hκ : 0 < κ)
    {ϱ : X → ℝ} (hϱ : ϱ =ᵐ[π₀] imcWeight π π₀ κ) {R₀ : Kernel X ℕ}
    (hunb : IsUnbiasedRepKernel R₀ ϱ) {Q : Kernel X X} [IsMarkovKernel Q]
    (hlln : Q.HasUniversalSLLN π₀) :
    IsMarkovKernel (imcAcceptKernel Q R₀) := by
  have : IsMarkovKernel R₀ := hunb.isMarkovKernel
  exact isMarkovKernel_imcAcceptKernel_of_hasUniversalSLLN_pos hlln
    (integral_repAcceptProb_pos habs hκ hϱ hunb)

theorem isMarkovKernel_imcKernel_of_hasUniversalSLLN_pos {Q : Kernel X X} [IsMarkovKernel Q]
    {π₀ : Measure X} [IsProbabilityMeasure π₀] (hlln : Q.HasUniversalSLLN π₀)
    {R₀ : Kernel X ℕ} [IsSubMarkovKernel R₀] (hpos : 0 < ∫ x, repAcceptProb R₀ x ∂π₀) :
    IsMarkovKernel (imcKernel Q R₀) :=
  (isMarkovKernel_imcKernel_iff Q R₀).mpr
    (isMarkovKernel_imcAcceptKernel_of_hasUniversalSLLN_pos hlln hpos)

theorem isMarkovKernel_imcKernel_of_hasUniversalSLLN {π π₀ : Measure X}
    [IsProbabilityMeasure π] [IsProbabilityMeasure π₀] (habs : π ≪ π₀) {κ : ℝ} (hκ : 0 < κ)
    {ϱ : X → ℝ} (hϱ : ϱ =ᵐ[π₀] imcWeight π π₀ κ) {R₀ : Kernel X ℕ}
    (hunb : IsUnbiasedRepKernel R₀ ϱ) {Q : Kernel X X} [IsMarkovKernel Q]
    (hlln : Q.HasUniversalSLLN π₀) :
    IsMarkovKernel (imcKernel Q R₀) :=
  (isMarkovKernel_imcKernel_iff Q R₀).mpr
    (isMarkovKernel_imcAcceptKernel_of_hasUniversalSLLN habs hκ hϱ hunb hlln)

theorem hasConstBoundedHarmonic_imcKernel {Q : Kernel X X} [IsMarkovKernel Q]
    (R₀ : Kernel X ℕ) [IsSubMarkovKernel R₀] [IsMarkovKernel (imcAcceptKernel Q R₀)]
    (hconst : Q.HasConstBoundedHarmonic) :
    (imcKernel Q R₀).HasConstBoundedHarmonic := by
  rw [Kernel.hasConstBoundedHarmonic_iff]
  intro hbar hbar_hrm
  have hdrop : ∀ (x : X) (n : ℕ), hbar (x, n) = hbar (x, 0) := fun x n ↦ by
    induction n with
    | zero => rfl
    | succ n ih =>
      have hstep := hbar_hrm.integral_eq (x, n + 1)
      rw [integral_imcKernel_succ Q R₀ hbar_hrm.measurable x n] at hstep
      exact hstep.symm.trans ih
  let h : X → ℝ := fun x ↦ hbar (x, 0)
  have hh_meas : Measurable h := hbar_hrm.measurable.comp (measurable_id.prodMk measurable_const)
  obtain ⟨C, hC⟩ := hbar_hrm.bdd
  have hh_bdd : ∀ x, |h x| ≤ C := fun x ↦ hC (x, 0)
  have hh_S : ∀ x, ∫ y, h y ∂(imcAcceptKernel Q R₀ x) = h x := fun x ↦ by
    have h0 := hbar_hrm.integral_eq (x, 0)
    have hint0 : Integrable hbar (imcKernel Q R₀ (x, 0)) := by
      have : IsMarkovKernel (imcKernel Q R₀) :=
        (isMarkovKernel_imcKernel_iff Q R₀).mpr inferInstance
      exact hbar_hrm.integrable (imcKernel Q R₀ (x, 0))
    rw [integral_imcKernel_zero Q R₀ hint0] at h0
    have hinner : ∀ x', (∫ n', hbar (x', n') ∂remRepKernel R₀ x') = h x' := fun x' ↦ by
      simp_rw [hdrop x']; simp [h, probReal_univ]
    simpa only [hinner] using h0
  have hh_Q : Q.IsBoundedHarmonic h := by
    rw [Kernel.isBoundedHarmonic_iff]
    refine ⟨hh_meas, ⟨C, hh_bdd⟩, fun x ↦ ?_⟩
    have hbell := integral_imcAcceptKernel_eq_add Q R₀ hh_meas ⟨C, hh_bdd⟩ x
    simp_rw [hh_S] at hbell
    have hint_1 : Integrable (fun y ↦ repAcceptProb R₀ y * h y) (Q x) :=
      integrable_of_bdd_finite' ((measurable_repAcceptProb R₀).mul hh_meas)
        (C := C) fun y ↦ by
          rw [abs_mul, abs_of_nonneg (repAcceptProb_nonneg R₀ y)]
          exact (mul_le_of_le_one_left (abs_nonneg _) (repAcceptProb_le_one R₀ y)).trans (hh_bdd y)
    have hint_2 : Integrable (fun y ↦ (1 - repAcceptProb R₀ y) * h y) (Q x) :=
      integrable_of_bdd_finite' ((measurable_const.sub (measurable_repAcceptProb R₀)).mul hh_meas)
        (C := C) fun y ↦ by
          rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (repAcceptProb_le_one R₀ y))]
          exact (mul_le_of_le_one_left (abs_nonneg _)
            (by linarith [repAcceptProb_nonneg R₀ y])).trans (hh_bdd y)
    have hadd_f : h = fun y ↦ repAcceptProb R₀ y * h y + (1 - repAcceptProb R₀ y) * h y :=
      funext fun y ↦ by ring
    have hsum_q : (∫ y, repAcceptProb R₀ y * h y ∂(Q x)) +
          ∫ y, (1 - repAcceptProb R₀ y) * h y ∂(Q x) = ∫ y, h y ∂(Q x) := by
      rw [← integral_add hint_1 hint_2]; congr 1; exact hadd_f.symm
    rw [← hsum_q, ← hbell]
  obtain ⟨c, hc⟩ := hconst.exists_eq_const hh_Q
  exact ⟨c, fun ⟨x, n⟩ ↦ (hdrop x n).trans (hc x)⟩

theorem hasUniversalSLLN_imcKernel {π π₀ : Measure X} [IsProbabilityMeasure π]
    [IsProbabilityMeasure π₀] (habs : π ≪ π₀) {κ : ℝ} (hκ : 0 < κ) {ϱ : X → ℝ}
    (hϱ : ϱ =ᵐ[π₀] imcWeight π π₀ κ) {R₀ : Kernel X ℕ} (hunb : IsUnbiasedRepKernel R₀ ϱ)
    {Q : Kernel X X} [IsMarkovKernel Q] (hQ : Q.Invariant π₀)
    (hlln : Q.HasUniversalSLLN π₀) :
    let _ : IsMarkovKernel (imcKernel Q R₀) :=
      isMarkovKernel_imcKernel_of_hasUniversalSLLN habs hκ hϱ hunb hlln
    (imcKernel Q R₀).HasUniversalSLLN (imcInvariantMeasure π₀ R₀ κ) := by
  have : IsMarkovKernel R₀ := hunb.isMarkovKernel
  have hM_P : IsMarkovKernel (imcKernel Q R₀) :=
    isMarkovKernel_imcKernel_of_hasUniversalSLLN habs hκ hϱ hunb hlln
  have hM_S : IsMarkovKernel (imcAcceptKernel Q R₀) :=
    (isMarkovKernel_imcKernel_iff Q R₀).mp hM_P
  have hprob : IsProbabilityMeasure (imcInvariantMeasure π₀ R₀ κ) :=
    isProbabilityMeasure_imcInvariantMeasure habs hκ hϱ hunb
  have hinv : (imcKernel Q R₀).Invariant (imcInvariantMeasure π₀ R₀ κ) :=
    invariant_imcKernel_imcInvariantMeasure hQ κ
  exact (hinv.hasUniversalSLLN_iff_hasConstBoundedHarmonic).mpr
    (hasConstBoundedHarmonic_imcKernel R₀ hlln.hasConstBoundedHarmonic)

theorem exists_isMarkovKernel_and_hasUniversalSLLN_imcKernel {π π₀ : Measure X}
    [IsProbabilityMeasure π] [IsProbabilityMeasure π₀] (habs : π ≪ π₀) {κ : ℝ} (hκ : 0 < κ)
    {ϱ : X → ℝ} (hϱ : ϱ =ᵐ[π₀] imcWeight π π₀ κ) {R₀ : Kernel X ℕ}
    (hunb : IsUnbiasedRepKernel R₀ ϱ) {Q : Kernel X X} [IsMarkovKernel Q]
    (hQ : Q.Invariant π₀) (hlln : Q.HasUniversalSLLN π₀) :
    ∃ hM : IsMarkovKernel (imcKernel Q R₀),
      @Kernel.HasUniversalSLLN (X × ℕ) _ (imcKernel Q R₀) hM
        (imcInvariantMeasure π₀ R₀ κ) :=
  ⟨isMarkovKernel_imcKernel_of_hasUniversalSLLN habs hκ hϱ hunb hlln,
    hasUniversalSLLN_imcKernel habs hκ hϱ hunb hQ hlln⟩

theorem ae_tendsto_cesaro_imcKernel {π π₀ : Measure X} [IsProbabilityMeasure π]
    [IsProbabilityMeasure π₀] (habs : π ≪ π₀) {κ : ℝ} (hκ : 0 < κ) {ϱ : X → ℝ}
    (hϱ : ϱ =ᵐ[π₀] imcWeight π π₀ κ) {R₀ : Kernel X ℕ} (hunb : IsUnbiasedRepKernel R₀ ϱ)
    {Q : Kernel X X} [IsMarkovKernel Q] [IsMarkovKernel (imcKernel Q R₀)]
    (hQ : Q.Invariant π₀) (hlln : Q.HasUniversalSLLN π₀) (ξ : Measure (X × ℕ))
    [IsProbabilityMeasure ξ] {g : X × ℕ → ℝ} (hg : Measurable g)
    (hint : Integrable g (imcInvariantMeasure π₀ R₀ κ)) :
    ∀ᵐ ω ∂markovChainLaw ξ (imcKernel Q R₀),
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, g (ω k)) atTop
        (𝓝 (∫ p, g p ∂(imcInvariantMeasure π₀ R₀ κ))) := by
  have : IsMarkovKernel R₀ := hunb.isMarkovKernel
  have hM_S : IsMarkovKernel (imcAcceptKernel Q R₀) :=
    (isMarkovKernel_imcKernel_iff Q R₀).mp inferInstance
  have hprob : IsProbabilityMeasure (imcInvariantMeasure π₀ R₀ κ) :=
    isProbabilityMeasure_imcInvariantMeasure habs hκ hϱ hunb
  have hinv : (imcKernel Q R₀).Invariant (imcInvariantMeasure π₀ R₀ κ) :=
    invariant_imcKernel_imcInvariantMeasure hQ κ
  have hslln : (imcKernel Q R₀).HasUniversalSLLN (imcInvariantMeasure π₀ R₀ κ) :=
    (hinv.hasUniversalSLLN_iff_hasConstBoundedHarmonic).mpr
      (hasConstBoundedHarmonic_imcKernel R₀ hlln.hasConstBoundedHarmonic)
  exact hslln.ae_tendsto_cesaro ξ hg hint

theorem ae_tendsto_cesaro_fst_imcKernel {π π₀ : Measure X} [IsProbabilityMeasure π]
    [IsProbabilityMeasure π₀] (habs : π ≪ π₀) {κ : ℝ} (hκ : 0 < κ) {ϱ : X → ℝ}
    (hϱ : ϱ =ᵐ[π₀] imcWeight π π₀ κ) {R₀ : Kernel X ℕ} (hunb : IsUnbiasedRepKernel R₀ ϱ)
    {Q : Kernel X X} [IsMarkovKernel Q] [IsMarkovKernel (imcKernel Q R₀)]
    (hQ : Q.Invariant π₀) (hlln : Q.HasUniversalSLLN π₀) (ξ : Measure (X × ℕ))
    [IsProbabilityMeasure ξ] {f : X → ℝ} (hf : Measurable f) (hint : Integrable f π) :
    ∀ᵐ ω ∂markovChainLaw ξ (imcKernel Q R₀),
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (ω k).1) atTop
        (𝓝 (∫ x, f x ∂π)) := by
  have hmap : (imcInvariantMeasure π₀ R₀ κ).map Prod.fst = π :=
    map_fst_imcInvariantMeasure habs hκ hϱ hunb
  have hg_int : Integrable (f ∘ Prod.fst) (imcInvariantMeasure π₀ R₀ κ) :=
    (integrable_map_measure (hmap.symm ▸ hint.aestronglyMeasurable)
      measurable_fst.aemeasurable).mp (hmap.symm ▸ hint)
  have hint_eq : ∫ p, f p.1 ∂(imcInvariantMeasure π₀ R₀ κ) = ∫ x, f x ∂π := by
    rw [← integral_map measurable_fst.aemeasurable (hmap.symm ▸ hint.aestronglyMeasurable), hmap]
  simpa only [Function.comp_apply, hint_eq] using
    ae_tendsto_cesaro_imcKernel habs hκ hϱ hunb hQ hlln ξ (hf.comp measurable_fst) hg_int

lemma repAcceptProb_integral_pos_of_lintegral_pos {π₀ : Measure X}
    [IsProbabilityMeasure π₀] (R₀ : Kernel X ℕ) [IsMarkovKernel R₀]
    (hpos : 0 < ∫⁻ x, ∫⁻ n : ℕ, (n : ℝ≥0∞) ∂(R₀ x) ∂π₀) :
    0 < ∫ x, repAcceptProb R₀ x ∂π₀ := by
  have hint_prob : Integrable (repAcceptProb R₀) π₀ :=
    integrable_of_bdd_finite' (measurable_repAcceptProb R₀) (C := 1) fun y ↦ by
      rw [abs_of_nonneg (repAcceptProb_nonneg R₀ y)]; exact repAcceptProb_le_one R₀ y
  have hnn : 0 ≤ ∫ x, repAcceptProb R₀ x ∂π₀ := integral_nonneg (repAcceptProb_nonneg R₀)
  rcases eq_or_lt_of_le hnn with h0 | hgt
  · exfalso
    have hae := (integral_eq_zero_iff_of_nonneg (repAcceptProb_nonneg R₀) hint_prob).mp h0.symm
    have hae0 : (fun x ↦ ∫⁻ n : ℕ, (n : ℝ≥0∞) ∂(R₀ x)) =ᵐ[π₀] fun _ ↦ 0 := by
      filter_upwards [hae] with x hx
      have hIci : R₀ x (Set.Ici 1) = 0 := (repAcceptProb_eq_zero_iff R₀ x).mp hx
      have hae_n : (fun n : ℕ ↦ (n : ℝ≥0∞)) =ᵐ[R₀ x] fun _ ↦ 0 := by
        rw [Filter.EventuallyEq, ae_iff]
        refine measure_mono_null (fun n (hn : (n : ℝ≥0∞) ≠ 0) ↦ ?_) hIci
        have hn0 : n ≠ 0 := fun h ↦ hn (by simp [h])
        exact mem_Ici.mpr (Nat.one_le_iff_ne_zero.mpr hn0)
      rw [lintegral_congr_ae hae_n, lintegral_const, zero_mul]
    rw [lintegral_congr_ae hae0, lintegral_const, zero_mul] at hpos
    exact lt_irrefl 0 hpos
  · exact hgt

/-- Generalized `R₀`-normalized universal SLLN without `(H2)`. -/
theorem hasUniversalSLLN_imcKernel_of_lintegral_pos {Q : Kernel X X} [IsMarkovKernel Q]
    {π₀ : Measure X} [IsProbabilityMeasure π₀] (hQ : Q.Invariant π₀)
    (hlln : Q.HasUniversalSLLN π₀) (R₀ : Kernel X ℕ) [IsMarkovKernel R₀]
    (hpos : 0 < ∫⁻ x, ∫⁻ n : ℕ, (n : ℝ≥0∞) ∂(R₀ x) ∂π₀)
    (htop : ∫⁻ x, ∫⁻ n : ℕ, (n : ℝ≥0∞) ∂(R₀ x) ∂π₀ < ⊤) :
    let κ₀ := (∫⁻ x, ∫⁻ n : ℕ, (n : ℝ≥0∞) ∂(R₀ x) ∂π₀).toReal
    let _ : IsMarkovKernel (imcKernel Q R₀) :=
      isMarkovKernel_imcKernel_of_hasUniversalSLLN_pos hlln
        (repAcceptProb_integral_pos_of_lintegral_pos R₀ hpos)
    (imcKernel Q R₀).HasUniversalSLLN (imcInvariantMeasure π₀ R₀ κ₀) := by
  intro κ₀
  have hM_P : IsMarkovKernel (imcKernel Q R₀) :=
    isMarkovKernel_imcKernel_of_hasUniversalSLLN_pos hlln
      (repAcceptProb_integral_pos_of_lintegral_pos R₀ hpos)
  have hM_S : IsMarkovKernel (imcAcceptKernel Q R₀) :=
    (isMarkovKernel_imcKernel_iff Q R₀).mp hM_P
  have hprob : IsProbabilityMeasure (imcInvariantMeasure π₀ R₀ κ₀) := ⟨by
    have hmap := congrArg (fun ν : Measure X ↦ ν Set.univ)
      (map_fst_imcInvariantMeasure_eq_withDensity π₀ R₀ κ₀)
    rw [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ, smul_apply,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, smul_eq_mul] at hmap
    rw [hmap, ENNReal.ofReal_toReal htop.ne]
    exact ENNReal.inv_mul_cancel hpos.ne' htop.ne⟩
  have hinv : (imcKernel Q R₀).Invariant (imcInvariantMeasure π₀ R₀ κ₀) :=
    invariant_imcKernel_imcInvariantMeasure hQ κ₀
  exact (hinv.hasUniversalSLLN_iff_hasConstBoundedHarmonic).mpr
    (hasConstBoundedHarmonic_imcKernel R₀ hlln.hasConstBoundedHarmonic)

end UniversalSLLN

/-! ### 5. Metropolis–Hastings Cast into the Importance Markov Chain Framework -/

section MetropolisHastingsCast

variable {X : Type*} [MeasurableSpace X]

/-- Integrated Metropolis–Hastings acceptance probability
`p(x) = (∫⁻ y, α x y ∂(A x)).toReal` at state `x : X`. -/
noncomputable def mhIntegratedAcceptProb (A : Kernel X X) (α : X → X → ℝ≥0∞) (x : X) : ℝ :=
  (∫⁻ y, α x y ∂(A x)).toReal

theorem mhIntegratedAcceptProb_def (A : Kernel X X) (α : X → X → ℝ≥0∞) (x : X) :
    mhIntegratedAcceptProb A α x = (∫⁻ y, α x y ∂(A x)).toReal := by rfl

@[simp, grind =]
theorem mhIntegratedAcceptProb_apply (A : Kernel X X) (α : X → X → ℝ≥0∞) (x : X) :
    mhIntegratedAcceptProb A α x = (∫⁻ y, α x y ∂(A x)).toReal := by rfl

theorem measurable_mhIntegratedAcceptProb (A : Kernel X X) [IsSFiniteKernel A]
    {α : X → X → ℝ≥0∞} (hα : Measurable (Function.uncurry α)) :
    Measurable (mhIntegratedAcceptProb A α) :=
  hα.lintegral_kernel_prod_right.ennreal_toReal

theorem mhIntegratedAcceptProb_nonneg (A : Kernel X X) (α : X → X → ℝ≥0∞) (x : X) :
    0 ≤ mhIntegratedAcceptProb A α x := ENNReal.toReal_nonneg

theorem mhIntegratedAcceptProb_le_one (A : Kernel X X) [IsSubMarkovKernel A]
    {α : X → X → ℝ≥0∞} (hle : ∀ x y, α x y ≤ 1) (x : X) :
    mhIntegratedAcceptProb A α x ≤ 1 := by
  rw [mhIntegratedAcceptProb_apply]
  refine ENNReal.toReal_le_of_le_ofReal zero_le_one ?_
  rw [ENNReal.ofReal_one]
  exact (lintegral_mono (hle x)).trans
    ((by simp : ∫⁻ _, (1 : ℝ≥0∞) ∂(A x) = A x Set.univ).le.trans
      (measure_le_one_of_isSubMarkovKernel A x Set.univ))

theorem ofReal_mhIntegratedAcceptProb (A : Kernel X X) [IsSubMarkovKernel A]
    {α : X → X → ℝ≥0∞} (hle : ∀ x y, α x y ≤ 1) (x : X) :
    ENNReal.ofReal (mhIntegratedAcceptProb A α x) = ∫⁻ y, α x y ∂(A x) := by
  have hlt : (∫⁻ y, α x y ∂(A x)) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top
      ((lintegral_mono (hle x)).trans
        ((by simp : ∫⁻ _, (1 : ℝ≥0∞) ∂(A x) = A x Set.univ).le.trans
          (measure_le_one_of_isSubMarkovKernel A x Set.univ)))
  exact ENNReal.ofReal_toReal hlt

private theorem measurable_mhAcceptedMeasure (A : Kernel X X) [IsSFiniteKernel A]
    {α : X → X → ℝ≥0∞} (hα : Measurable (Function.uncurry α)) :
    Measurable fun x : X ↦ (∫⁻ y, α x y ∂(A x))⁻¹ • (A x).withDensity (α x) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  simp_rw [smul_apply, withDensity_apply _ hs, smul_eq_mul]
  have hm_num : Measurable fun x : X ↦ ∫⁻ y in s, α x y ∂(A x) := by
    have heq : (fun x : X ↦ ∫⁻ y in s, α x y ∂(A x)) =
        fun x : X ↦ ∫⁻ y, s.indicator (α x) y ∂(A x) :=
      funext fun x ↦ by rw [lintegral_indicator hs]
    rw [heq]
    have hm_ind : Measurable (Function.uncurry fun x y ↦ s.indicator (α x) y) := by
      have : (Function.uncurry fun x y ↦ s.indicator (α x) y) =
          (Set.univ ×ˢ s).indicator (Function.uncurry α) := by
        ext ⟨x, y⟩; by_cases hy : y ∈ s <;> simp [hy]
      rw [this]; exact hα.indicator (MeasurableSet.univ.prod hs)
    exact hm_ind.lintegral_kernel_prod_right
  exact hα.lintegral_kernel_prod_right.inv.mul hm_num

private lemma measurable_mhAcceptedFun (A : Kernel X X) [IsMarkovKernel A]
    {α : X → X → ℝ≥0∞} (hα : Measurable (Function.uncurry α)) :
    Measurable fun x : X ↦
      if ∫⁻ y, α x y ∂(A x) = 0 ∨ ∫⁻ y, α x y ∂(A x) = ⊤ then Measure.dirac x
      else (∫⁻ y, α x y ∂(A x))⁻¹ • (A x).withDensity (α x) :=
  Measurable.ite
    (((hα.lintegral_kernel_prod_right) (measurableSet_singleton 0)).union
      ((hα.lintegral_kernel_prod_right) (measurableSet_singleton ⊤)))
    Kernel.id.measurable (measurable_mhAcceptedMeasure A hα)

/-- Accepted-point Markov transition kernel `Q(x, dy) ∝ α(x, y) A(x, dy)`. -/
noncomputable def mhAcceptedKernel (A : Kernel X X) (α : X → X → ℝ≥0∞) : Kernel X X :=
  @dite _ (IsMarkovKernel A ∧ Measurable (Function.uncurry α)) (Classical.propDecidable _)
    (fun h ↦
      let _ := h.1
      { toFun := fun x ↦
          if ∫⁻ y, α x y ∂(A x) = 0 ∨ ∫⁻ y, α x y ∂(A x) = ⊤ then Measure.dirac x
          else (∫⁻ y, α x y ∂(A x))⁻¹ • (A x).withDensity (α x)
        measurable' := measurable_mhAcceptedFun A h.2 })
    (fun _ ↦ Kernel.id)

instance instIsMarkovKernelMhAcceptedKernel (A : Kernel X X) (α : X → X → ℝ≥0∞) :
    IsMarkovKernel (mhAcceptedKernel A α) := by
  by_cases h : IsMarkovKernel A ∧ Measurable (Function.uncurry α)
  · have := h.1
    rw [mhAcceptedKernel, dite_eq_left h]
    refine ⟨fun x ↦ ⟨?_⟩⟩
    change (if ∫⁻ y, α x y ∂(A x) = 0 ∨ ∫⁻ y, α x y ∂(A x) = ⊤ then Measure.dirac x
      else (∫⁻ y, α x y ∂(A x))⁻¹ • (A x).withDensity (α x)) Set.univ = 1
    split_ifs with h0
    · simp
    · push Not at h0
      rw [smul_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, smul_eq_mul,
        ENNReal.inv_mul_cancel h0.1 h0.2]
  · rw [mhAcceptedKernel, dite_eq_right h]; infer_instance

theorem mhAcceptedKernel_apply_of_pos (A : Kernel X X) [hA : IsMarkovKernel A]
    {α : X → X → ℝ≥0∞} (hα : Measurable (Function.uncurry α)) (hle : ∀ x y, α x y ≤ 1)
    {x : X} (hpos : 0 < mhIntegratedAcceptProb A α x) :
    mhAcceptedKernel A α x =
      (∫⁻ y, α x y ∂(A x))⁻¹ • (A x).withDensity (α x) := by
  have hne0 : (∫⁻ y, α x y ∂(A x)) ≠ 0 := by
    intro h0
    rw [mhIntegratedAcceptProb_apply, h0, ENNReal.toReal_zero] at hpos
    exact lt_irrefl 0 hpos
  have hntop : (∫⁻ y, α x y ∂(A x)) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top
      ((lintegral_mono (hle x)).trans
        ((by simp : ∫⁻ _, (1 : ℝ≥0∞) ∂(A x) = A x Set.univ).le.trans
          (measure_le_one_of_isSubMarkovKernel A x Set.univ)))
  rw [mhAcceptedKernel, dite_eq_left ⟨hA, hα⟩]
  exact ite_eq_right_iff.mpr fun hc ↦ (hc.elim hne0 hntop).elim

/-- Tilted instrumental probability measure `π̃(dx) ∝ p(x) π(dx)`. -/
noncomputable def mhTiltedMeasure (π : Measure X) (A : Kernel X X) (α : X → X → ℝ≥0∞) :
    Measure X :=
  normalizedDensityMeasure π (fun x ↦ ENNReal.ofReal (mhIntegratedAcceptProb A α x))

theorem mhTiltedMeasure_def (π : Measure X) (A : Kernel X X) (α : X → X → ℝ≥0∞) :
    mhTiltedMeasure π A α =
      normalizedDensityMeasure π (fun x ↦ ENNReal.ofReal (mhIntegratedAcceptProb A α x)) := by rfl

theorem isProbabilityMeasure_mhTiltedMeasure {π : Measure X} [IsProbabilityMeasure π]
    (A : Kernel X X) [IsMarkovKernel A] {α : X → X → ℝ≥0∞}
    (hα : Measurable (Function.uncurry α)) (hle : ∀ x y, α x y ≤ 1)
    (hpos : 0 < ∫ x, mhIntegratedAcceptProb A α x ∂π) :
    IsProbabilityMeasure (mhTiltedMeasure π A α) := by
  have hp_meas : Measurable (mhIntegratedAcceptProb A α) := measurable_mhIntegratedAcceptProb A hα
  have hint : Integrable (mhIntegratedAcceptProb A α) π :=
    integrable_of_bdd_finite' hp_meas (C := 1) fun x ↦ by
      rw [abs_of_nonneg (mhIntegratedAcceptProb_nonneg A α x)]
      exact mhIntegratedAcceptProb_le_one A hle x
  have hlint : ∫⁻ x, ENNReal.ofReal (mhIntegratedAcceptProb A α x) ∂π =
      ENNReal.ofReal (∫ x, mhIntegratedAcceptProb A α x ∂π) :=
    (ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ (mhIntegratedAcceptProb_nonneg A α))).symm
  rw [mhTiltedMeasure_def]
  exact isProbabilityMeasure_normalizedDensityMeasure
    (hlint ▸ ENNReal.ofReal_pos.mpr hpos) (hlint ▸ ENNReal.ofReal_ne_top)

theorem invariant_mhAcceptedKernel_mhTiltedMeasure {π : Measure X} [IsProbabilityMeasure π]
    (A : Kernel X X) [IsMarkovKernel A] {α : X → X → ℝ≥0∞}
    (hα : Measurable (Function.uncurry α)) (hle : ∀ x y, α x y ≤ 1)
    (hflux : (π.compProd (A.withDensity α)).map Prod.swap = π.compProd (A.withDensity α))
    (hpos_pt : ∀ x, 0 < mhIntegratedAcceptProb A α x) :
    (mhAcceptedKernel A α).Invariant (mhTiltedMeasure π A α) := by
  have hS_aw : IsSFiniteKernel (A.withDensity α) :=
    Kernel.isSFiniteKernel_withDensity_of_isFiniteKernel A fun x y ↦
      ne_top_of_le_ne_top ENNReal.one_ne_top (hle x y)
  let p := mhIntegratedAcceptProb A α
  have hp_meas : Measurable p := measurable_mhIntegratedAcceptProb A hα
  have hof_p : ∀ x, ENNReal.ofReal (p x) = ∫⁻ y, α x y ∂(A x) :=
    ofReal_mhIntegratedAcceptProb A hle
  ext B hB
  rw [Measure.bind_apply hB (mhAcceptedKernel A α).aemeasurable, mhTiltedMeasure_def,
    normalizedDensityMeasure_def, lintegral_smul_measure]
  have hwd := lintegral_withDensity_eq_lintegral_mul π
    (f := fun x ↦ ENNReal.ofReal (p x))
    (ENNReal.measurable_ofReal.comp hp_meas) ((mhAcceptedKernel A α).measurable_coe hB)
  simp only [Pi.mul_apply] at hwd
  rw [hwd, smul_apply, withDensity_apply _ hB, smul_eq_mul]
  congr 1
  have hlhs_simp : ∫⁻ x, (ENNReal.ofReal (p x) * mhAcceptedKernel A α x B) ∂π =
      ∫⁻ x, ∫⁻ y in B, α x y ∂(A x) ∂π := by
    refine lintegral_congr fun x ↦ ?_
    rw [mhAcceptedKernel_apply_of_pos A hα hle (hpos_pt x), smul_apply, withDensity_apply _ hB,
      smul_eq_mul, hof_p x, ← mul_assoc,
      ENNReal.mul_inv_cancel (by
        rw [← hof_p x]; exact (ENNReal.ofReal_pos.mpr (hpos_pt x)).ne') (by
        rw [← hof_p x]; exact ENNReal.ofReal_ne_top),
      one_mul]
  rw [hlhs_simp]
  have hrhs_simp : (∫⁻ y in B, ENNReal.ofReal (p y) ∂π) =
      (π.compProd (A.withDensity α)) (B ×ˢ Set.univ) := by
    rw [Measure.compProd_apply_prod hB MeasurableSet.univ]
    refine setLIntegral_congr_fun hB fun y _ ↦ ?_
    rw [Kernel.withDensity_apply A hα y, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ, hof_p y]
  have hlhs_prod : (∫⁻ x, ∫⁻ y in B, α x y ∂(A x) ∂π) =
      (π.compProd (A.withDensity α)) (Set.univ ×ˢ B) := by
    rw [Measure.compProd_apply_prod MeasurableSet.univ hB, Measure.restrict_univ]
    refine lintegral_congr fun x ↦ ?_
    rw [Kernel.withDensity_apply A hα x, withDensity_apply _ hB]
  rw [hlhs_prod, hrhs_simp]
  conv_lhs => rw [← hflux]
  rw [Measure.map_apply measurable_swap (MeasurableSet.univ.prod hB), preimage_swap_prod]

private noncomputable def mhGeomRepMeasure (p : ℝ) : Measure ℕ :=
  if 0 < p ∧ p ≤ 1 then
    Measure.sum fun n : ℕ ↦
      if n = 0 then 0 else ENNReal.ofReal (p * (1 - p) ^ (n - 1)) • Measure.dirac n
  else Measure.dirac 1

private theorem mhGeomRepMeasure_isProbabilityMeasure (p : ℝ) :
    IsProbabilityMeasure (mhGeomRepMeasure p) := by
  rw [mhGeomRepMeasure]
  split_ifs with hp
  · refine ⟨?_⟩
    rw [Measure.sum_apply _ MeasurableSet.univ, tsum_eq_zero_add' CompleteLattice.summable]
    simp only [ite_true, zero_apply, zero_add]
    have hterm : ∀ m : ℕ, (if m + 1 = 0 then (0 : Measure ℕ) else
          ENNReal.ofReal (p * (1 - p) ^ (m + 1 - 1)) • Measure.dirac (m + 1)) Set.univ =
        ENNReal.ofReal (p * (1 - p) ^ m) := fun m ↦ by simp
    simp_rw [hterm]
    have hnorm : ‖(1 - p : ℝ)‖ < 1 := by
      rw [Real.norm_of_nonneg (sub_nonneg.mpr hp.2)]; linarith [hp.1]
    have hsum : HasSum (fun m : ℕ ↦ p * (1 - p) ^ m) 1 := by
      have hg := (hasSum_geometric_of_norm_lt_one hnorm).mul_left p
      have hmul : p * (1 - (1 - p))⁻¹ = 1 := by
        rw [sub_sub_cancel]; exact mul_inv_cancel₀ hp.1.ne'
      rwa [hmul] at hg
    rw [← ENNReal.ofReal_tsum_of_nonneg
        (fun m ↦ mul_nonneg hp.1.le (pow_nonneg (sub_nonneg.mpr hp.2) m)) hsum.summable,
      hsum.tsum_eq, ENNReal.ofReal_one]
  · infer_instance

private lemma measurable_mhGeomRepMeasure {p : X → ℝ} (hp : Measurable p) :
    Measurable fun x ↦ mhGeomRepMeasure (p x) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  have heq : (fun x : X ↦ mhGeomRepMeasure (p x) s) = fun x : X ↦
      if 0 < p x ∧ p x ≤ 1 then
        ∑' n : ℕ, if n = 0 then 0 else
          ENNReal.ofReal (p x * (1 - p x) ^ (n - 1)) * Measure.dirac n s
      else Measure.dirac 1 s := by
    ext x; rw [mhGeomRepMeasure]
    split_ifs with hx
    · rw [Measure.sum_apply _ hs]; exact tsum_congr fun n ↦ by split_ifs <;> simp
    · rfl
  rw [heq]
  refine Measurable.ite
    ((measurableSet_lt measurable_const hp).inter (measurableSet_le hp measurable_const))
    (Measurable.tsum fun n ↦ ?_) measurable_const
  by_cases hn : n = 0
  · simp [hn]
  · simp only [hn, ite_false]
    exact (ENNReal.measurable_ofReal.comp
      (hp.mul ((measurable_const.sub hp).pow_const (n - 1)))).mul measurable_const

/-- One-shifted geometric replica Markov kernel `mhGeomRepKernel p : Kernel X ℕ`. -/
noncomputable def mhGeomRepKernel (p : X → ℝ) : Kernel X ℕ :=
  @dite _ (Measurable p) (Classical.propDecidable _)
    (fun hp ↦ ⟨fun x ↦ mhGeomRepMeasure (p x), measurable_mhGeomRepMeasure hp⟩)
    (fun _ ↦ Kernel.const X (Measure.dirac 1))

private theorem mhGeomRepKernel_apply_of_measurable {p : X → ℝ} (hp : Measurable p) (x : X) :
    mhGeomRepKernel p x = mhGeomRepMeasure (p x) := by
  rw [mhGeomRepKernel, dite_eq_left hp]; rfl

instance instIsMarkovKernelMhGeomRepKernel (p : X → ℝ) : IsMarkovKernel (mhGeomRepKernel p) := by
  by_cases hp : Measurable p
  · exact ⟨fun x ↦ by rw [mhGeomRepKernel_apply_of_measurable hp]; exact
      mhGeomRepMeasure_isProbabilityMeasure (p x)⟩
  · rw [mhGeomRepKernel, dite_eq_right hp]; infer_instance

@[simp]
theorem mhGeomRepKernel_apply_zero {p : X → ℝ} (hp : Measurable p) {x : X}
    (hx : 0 < p x ∧ p x ≤ 1) : mhGeomRepKernel p x {0} = 0 := by
  rw [mhGeomRepKernel_apply_of_measurable hp, mhGeomRepMeasure,
    ite_eq_left_iff.mpr fun hc ↦ absurd hx hc,
    Measure.sum_apply _ (measurableSet_singleton 0), tsum_eq_single 0]
  · simp
  · intro n hn; simp [hn]

@[simp]
theorem mhGeomRepKernel_apply_succ {p : X → ℝ} (hp : Measurable p) {x : X}
    (hx : 0 < p x ∧ p x ≤ 1) (n : ℕ) :
    mhGeomRepKernel p x {n + 1} = ENNReal.ofReal (p x * (1 - p x) ^ n) := by
  rw [mhGeomRepKernel_apply_of_measurable hp, mhGeomRepMeasure,
    ite_eq_left_iff.mpr fun hc ↦ absurd hx hc,
    Measure.sum_apply _ (measurableSet_singleton (n + 1)), tsum_eq_single (n + 1)]
  · simp
  · intro m hm
    by_cases hm0 : m = 0
    · simp [hm0]
    · simp [hm0, smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton (n + 1)),
        Ne.symm hm]

theorem isUnbiasedRepKernel_mhGeomRepKernel {p : X → ℝ} (hp : Measurable p)
    (hp_Ioc : ∀ x, 0 < p x ∧ p x ≤ 1) :
    IsUnbiasedRepKernel (mhGeomRepKernel p) (fun x ↦ (p x)⁻¹) := by
  rw [isUnbiasedRepKernel_iff]
  refine ⟨inferInstance, fun x ↦ inv_nonneg.mpr (hp_Ioc x).1.le, fun x ↦ ?_⟩
  rw [lintegral_countable' (fun n : ℕ ↦ (n : ℝ≥0∞)), tsum_eq_zero_add' CompleteLattice.summable,
    mhGeomRepKernel_apply_zero hp (hp_Ioc x)]
  simp only [Nat.cast_zero, zero_mul, zero_add]
  have hterm : ∀ n : ℕ, ((n + 1 : ℕ) : ℝ≥0∞) * mhGeomRepKernel p x {n + 1} =
      ENNReal.ofReal ((n + 1 : ℝ) * (p x * (1 - p x) ^ n)) := fun n ↦ by
    rw [mhGeomRepKernel_apply_succ hp (hp_Ioc x) n, ← ENNReal.ofReal_natCast (n + 1),
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), Nat.cast_add, Nat.cast_one]
  simp_rw [hterm]
  have hnorm : ‖1 - p x‖ < 1 := by
    rw [Real.norm_of_nonneg (sub_nonneg.mpr (hp_Ioc x).2)]; linarith [(hp_Ioc x).1]
  have hsum1 : HasSum (fun n : ℕ ↦ (n : ℝ) * (1 - p x) ^ n)
      ((1 - p x) / (1 - (1 - p x)) ^ 2) := hasSum_coe_mul_geometric_of_norm_lt_one hnorm
  have hsum0 : HasSum (fun n : ℕ ↦ (1 - p x) ^ n) (1 - (1 - p x))⁻¹ :=
    hasSum_geometric_of_norm_lt_one hnorm
  have hsum_add : HasSum (fun n : ℕ ↦ ((n : ℝ) + 1) * (p x * (1 - p x) ^ n)) (p x)⁻¹ := by
    have hcomb := (hsum1.add hsum0).mul_left (p x)
    have hfn : (fun n : ℕ ↦ p x * ((n : ℝ) * (1 - p x) ^ n + (1 - p x) ^ n)) =
        fun n : ℕ ↦ ((n : ℝ) + 1) * (p x * (1 - p x) ^ n) := funext fun n ↦ by ring
    have hval : p x * ((1 - p x) / (1 - (1 - p x)) ^ 2 + (1 - (1 - p x))⁻¹) = (p x)⁻¹ := by
      have hp0 : p x ≠ 0 := (hp_Ioc x).1.ne'
      have h1p : 1 - (1 - p x) = p x := by ring
      rw [h1p]; field_simp [hp0]; ring
    rwa [hfn, hval] at hcomb
  rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun n ↦ mul_nonneg (by positivity) (mul_nonneg (hp_Ioc x).1.le
        (pow_nonneg (sub_nonneg.mpr (hp_Ioc x).2) n))) hsum_add.summable,
    hsum_add.tsum_eq]

theorem imcWeight_mhTiltedMeasure_ae_eq {π : Measure X} [IsProbabilityMeasure π]
    (A : Kernel X X) [IsMarkovKernel A] {α : X → X → ℝ≥0∞}
    (hα : Measurable (Function.uncurry α)) (hle : ∀ x y, α x y ≤ 1)
    (hpos_pt : ∀ x, 0 < mhIntegratedAcceptProb A α x) :
    let p := mhIntegratedAcceptProb A α
    let m := mhTiltedMeasure π A α
    let κ := (∫ x, p x ∂π)⁻¹
    imcWeight π m κ =ᵐ[m] fun x ↦ (p x)⁻¹ := by
  intro p m κ
  have hp_meas : Measurable p := measurable_mhIntegratedAcceptProb A hα
  have hint_p : Integrable p π :=
    integrable_of_bdd_finite' hp_meas (C := 1) fun x ↦ by
      rw [abs_of_nonneg (hpos_pt x).le]; exact mhIntegratedAcceptProb_le_one A hle x
  have hpos_int : 0 < ∫ x, p x ∂π := by
    have hnn : 0 ≤ ∫ x, p x ∂π := integral_nonneg fun x ↦ (hpos_pt x).le
    rcases eq_or_lt_of_le hnn with h0 | hgt
    · exfalso
      have hae := (integral_eq_zero_iff_of_nonneg (fun x ↦ (hpos_pt x).le) hint_p).mp h0.symm
      have hzero : ∀ᵐ x ∂π, False := hae.mono fun x hx ↦ (hpos_pt x).ne' hx
      have hAE0 : π Set.univ = 0 := by
        rw [ae_iff] at hzero
        exact measure_mono_null (fun x _ ↦ by simp) hzero
      exact absurd hAE0 (by simp)
    · exact hgt
  have hZ : (∫⁻ x, ENNReal.ofReal (p x) ∂π) = ENNReal.ofReal (∫ x, p x ∂π) :=
    (ofReal_integral_eq_lintegral_ofReal hint_p (ae_of_all _ fun x ↦ (hpos_pt x).le)).symm
  have hm_eq : m = π.withDensity
      (fun x ↦ (ENNReal.ofReal (∫ y, p y ∂π))⁻¹ * ENNReal.ofReal (p x)) := by
    change normalizedDensityMeasure π (fun x ↦ ENNReal.ofReal (p x)) = _
    rw [normalizedDensityMeasure_def, hZ]
    have hsm := withDensity_smul (μ := π) ((ENNReal.ofReal (∫ y, p y ∂π))⁻¹)
      (ENNReal.measurable_ofReal.comp hp_meas)
    exact hsm.symm
  have hπ_eq_wd : π = m.withDensity
      (fun x ↦ ENNReal.ofReal (∫ y, p y ∂π) * (ENNReal.ofReal (p x))⁻¹) := by
    rw [hm_eq, ← withDensity_mul π
      (f := fun x ↦ (ENNReal.ofReal (∫ y, p y ∂π))⁻¹ * ENNReal.ofReal (p x))
      (g := fun x ↦ ENNReal.ofReal (∫ y, p y ∂π) * (ENNReal.ofReal (p x))⁻¹)
      (measurable_const.mul (ENNReal.measurable_ofReal.comp hp_meas))
      (measurable_const.mul (ENNReal.measurable_ofReal.comp hp_meas).inv)]
    conv_lhs => rw [← withDensity_one (μ := π)]
    refine withDensity_congr_ae (ae_of_all _ fun x ↦ ?_)
    have hZ_ne0 : ENNReal.ofReal (∫ y, p y ∂π) ≠ 0 := (ENNReal.ofReal_pos.mpr hpos_int).ne'
    have hp_ne0 : ENNReal.ofReal (p x) ≠ 0 := (ENNReal.ofReal_pos.mpr (hpos_pt x)).ne'
    rw [Pi.one_apply, Pi.mul_apply]
    symm
    calc (ENNReal.ofReal (∫ y, p y ∂π))⁻¹ * ENNReal.ofReal (p x) *
          (ENNReal.ofReal (∫ y, p y ∂π) * (ENNReal.ofReal (p x))⁻¹)
      _ = ((ENNReal.ofReal (∫ y, p y ∂π))⁻¹ * ENNReal.ofReal (∫ y, p y ∂π)) *
            (ENNReal.ofReal (p x) * (ENNReal.ofReal (p x))⁻¹) := by ring
      _ = 1 := by
          rw [ENNReal.inv_mul_cancel hZ_ne0 ENNReal.ofReal_ne_top,
            ENNReal.mul_inv_cancel hp_ne0 ENNReal.ofReal_ne_top, one_mul]
  have hprob_m : IsProbabilityMeasure m := isProbabilityMeasure_mhTiltedMeasure A hα hle hpos_int
  have hrn : π.rnDeriv m =ᵐ[m]
      fun x ↦ ENNReal.ofReal (∫ y, p y ∂π) * (ENNReal.ofReal (p x))⁻¹ := by
    conv_lhs => rw [hπ_eq_wd]
    exact Measure.rnDeriv_withDensity m
      (measurable_const.mul (ENNReal.measurable_ofReal.comp hp_meas).inv)
  filter_upwards [hrn] with x hx
  rw [imcWeight_apply, hx, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal hpos_int.le, ENNReal.toReal_ofReal (hpos_pt x).le]
  dsimp only [κ]
  rw [← mul_assoc, inv_mul_cancel₀ hpos_int.ne', one_mul]

end MetropolisHastingsCast

/-! ### 6. `[Nontrivial]` Witnesses on `Bool` -/

section Witnesses

private lemma uniq_sfinite_swapBoolKernel (μ : Measure Bool) (hμ : swapBoolKernel.Invariant μ) :
    ∃ c : ℝ≥0∞, μ = c • uniformBoolMeasure := by
  refine ⟨μ Set.univ, ?_⟩
  have hswap : μ {true} = μ {false} := by
    have h := congrArg (fun ν : Measure Bool ↦ ν {true}) hμ.def
    rw [Measure.bind_apply (measurableSet_singleton true) swapBoolKernel.aemeasurable,
      lintegral_fintype] at h
    have hsum : (∑ b : Bool, swapBoolKernel b {true} * μ {b}) = μ {false} := by
      simp [swapBoolKernel_apply]
    simpa [hsum] using h.symm
  have huniv : μ Set.univ = 2 * μ {false} := by
    have hpart : μ Set.univ = μ {false} + μ {true} := by
      rw [show (Set.univ : Set Bool) = {false} ∪ {true} by ext b; cases b <;> simp]
      exact measure_union (by simp) (measurableSet_singleton true)
    rw [hpart, hswap, two_mul]
  refine Measure.ext_iff_singleton.mpr fun b ↦ ?_
  rw [smul_apply, smul_eq_mul, huniv, uniformBoolMeasure_singleton, mul_comm (2 : ℝ≥0∞),
    mul_assoc, ENNReal.mul_inv_cancel (by norm_num) ENNReal.ofNat_ne_top, mul_one]
  cases b
  · rfl
  · exact hswap

/-- Concrete `[Nontrivial]` positive witness on `Bool` exercising `IsUnbiasedRepKernel`,
`invariant_imcKernel_imcInvariantMeasure`, `eq_imcInvariantMeasure_of_invariant`, and
`hasUniversalSLLN_imcKernel`. -/
theorem exists_nontrivial_extendedChain_bool :
    ∃ (π π₀ : Measure Bool) (Q : Kernel Bool Bool) (hQ : IsMarkovKernel Q)
      (R₀ : Kernel Bool ℕ) (κ : ℝ),
      Nontrivial Bool ∧ IsProbabilityMeasure π ∧ IsProbabilityMeasure π₀ ∧ π ≪ π₀ ∧ 0 < κ ∧
      Q.Invariant π₀ ∧ @Kernel.HasUniversalSLLN Bool _ Q hQ π₀ ∧
      IsUnbiasedRepKernel R₀ (imcWeight π π₀ κ) ∧
      IsProbabilityMeasure (imcInvariantMeasure π₀ R₀ κ) ∧
      ∃ hP : IsMarkovKernel (imcKernel Q R₀),
        (imcKernel Q R₀).Invariant (imcInvariantMeasure π₀ R₀ κ) ∧
        (∀ ν : Measure (Bool × ℕ), IsProbabilityMeasure ν →
          (imcKernel Q R₀).Invariant ν → ν = imcInvariantMeasure π₀ R₀ κ) ∧
        @Kernel.HasUniversalSLLN (Bool × ℕ) _ (imcKernel Q R₀) hP
          (imcInvariantMeasure π₀ R₀ κ) := by
  let π₀ : Measure Bool := uniformBoolMeasure
  let π : Measure Bool := (3⁻¹ : ℝ≥0∞) • Measure.dirac false +
    (2 / 3 : ℝ≥0∞) • Measure.dirac true
  have hπ_prob : IsProbabilityMeasure π := ⟨by
    have h13 : (3⁻¹ : ℝ≥0∞) + 2 / 3 = 1 := by
      rw [show (3⁻¹ : ℝ≥0∞) = ENNReal.ofReal (1 / 3) by
        rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num,
        show (2 : ℝ≥0∞) / 3 = ENNReal.ofReal (2 / 3) by
        rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num,
        ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num
    simpa [π] using h13⟩
  let Q : Kernel Bool Bool := swapBoolKernel
  have hQ_inv : Q.Invariant π₀ := invariant_swapBoolKernel_uniformBoolMeasure
  have hQ_lln : Q.HasUniversalSLLN π₀ := hasUniversalSLLN_swapBoolKernel_uniformBoolMeasure
  let κ : ℝ := 3 / 2
  have hκ : 0 < κ := by norm_num
  have habs : π ≪ π₀ := Measure.AbsolutelyContinuous.mk fun s _ hs ↦ by
    have hft : ∀ b : Bool, π₀ {b} ≠ 0 := fun b ↦ by
      rw [uniformBoolMeasure_singleton]; exact ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top
    have hs_empty : s = ∅ := by
      by_contra hne
      obtain ⟨b, hb⟩ := Set.nonempty_iff_ne_empty.mpr hne
      exact hft b (measure_mono_null (singleton_subset_iff.mpr hb) hs)
    rw [hs_empty, measure_empty]
  let R₀ : Kernel Bool ℕ :=
    { toFun := fun b ↦ if b then Measure.dirac 2 else Measure.dirac 1
      measurable' := measurable_of_countable _ }
  have hR₀_markov : IsMarkovKernel R₀ := ⟨fun b ↦ by cases b <;> dsimp [R₀] <;> infer_instance⟩
  let d : Bool → ℝ≥0∞ := fun b ↦ if b then 4 / 3 else 2 / 3
  have hπ_wd : π = π₀.withDensity d := by
    refine Measure.ext_iff_singleton.mpr fun b ↦ ?_
    rw [withDensity_apply _ (measurableSet_singleton b), Measure.restrict_singleton,
      lintegral_smul_measure, lintegral_dirac, smul_eq_mul, mul_comm (π₀ {b})]
    have hpi_b : π {b} = if b then 2 / 3 else 3⁻¹ := by cases b <;> simp [π]
    rw [hpi_b, uniformBoolMeasure_singleton]
    cases b
    · dsimp [d]
      rw [show (2 : ℝ≥0∞) / 3 * 2⁻¹ = 3⁻¹ from by
        rw [show (2 : ℝ≥0∞) / 3 = ENNReal.ofReal (2 / 3) by
          rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num,
          show (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) by
          rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num,
          show (3⁻¹ : ℝ≥0∞) = ENNReal.ofReal (1 / 3) by
          rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num,
          ← ENNReal.ofReal_mul (by norm_num)]
        norm_num]
    · dsimp [d]
      rw [show (4 : ℝ≥0∞) / 3 * 2⁻¹ = 2 / 3 from by
        rw [show (4 : ℝ≥0∞) / 3 = ENNReal.ofReal (4 / 3) by
          rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num,
          show (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) by
          rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num,
          show (2 : ℝ≥0∞) / 3 = ENNReal.ofReal (2 / 3) by
          rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num,
          ← ENNReal.ofReal_mul (by norm_num)]
        norm_num]
  have hrn_ae : π.rnDeriv π₀ =ᵐ[π₀] d := by
    conv_lhs => rw [hπ_wd]
    exact Measure.rnDeriv_withDensity π₀ (measurable_of_countable d)
  have hrn_pt : ∀ b : Bool, π.rnDeriv π₀ b = d b := fun b ↦ by
    have hpt := hrn_ae
    rw [Filter.EventuallyEq, ae_iff] at hpt
    by_contra hne
    have h0 := measure_mono_null (singleton_subset_iff.mpr hne) hpt
    rw [uniformBoolMeasure_singleton] at h0
    exact (ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top) h0
  have hrn_eq : ∀ b : Bool, imcWeight π π₀ κ b = if b then 2 else 1 := fun b ↦ by
    rw [imcWeight_apply, hrn_pt b]
    cases b
    · have h23 : (d false).toReal = 2 / 3 := by dsimp [d]; simp [ENNReal.toReal_div]
      rw [ite_eq_right_iff.mpr (by decide), h23]; norm_num [κ]
    · have h43 : (d true).toReal = 4 / 3 := by dsimp [d]; simp [ENNReal.toReal_div]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), h43]; norm_num [κ]
  have hunb : IsUnbiasedRepKernel R₀ (imcWeight π π₀ κ) := by
    rw [isUnbiasedRepKernel_iff]
    refine ⟨hR₀_markov, fun b ↦ by rw [hrn_eq]; cases b <;> norm_num, fun b ↦ ?_⟩
    rw [hrn_eq]
    cases b <;> simp [R₀]
  have huniq : ∀ μ : Measure Bool, SFinite μ → Q.Invariant μ → ∃ c : ℝ≥0∞, μ = c • π₀ :=
    fun μ _ hμ ↦ uniq_sfinite_swapBoolKernel μ hμ
  exact ⟨π, π₀, swapBoolKernel, inferInstance, R₀, κ, inferInstance, hπ_prob, inferInstance,
    habs, hκ, hQ_inv, hQ_lln, hunb,
    isProbabilityMeasure_imcInvariantMeasure habs hκ (ae_of_all _ fun _ ↦ rfl) hunb,
    ⟨isMarkovKernel_imcKernel_of_hasUniversalSLLN habs hκ (ae_of_all _ fun _ ↦ rfl) hunb hQ_lln,
      invariant_imcKernel_imcInvariantMeasure hQ_inv κ,
      fun ν _ hν ↦ eq_imcInvariantMeasure_of_invariant habs hκ (ae_of_all _ fun _ ↦ rfl) hunb
        huniq hν,
      hasUniversalSLLN_imcKernel habs hκ (ae_of_all _ fun _ ↦ rfl) hunb hQ_inv hQ_lln⟩⟩

/-- Concrete `[Nontrivial]` negative witness on `Bool` refuting `IsUnbiasedRepKernel`. -/
theorem exists_not_isUnbiasedRepKernel_bool :
    ∃ (R₀ : Kernel Bool ℕ) (ϱ : Bool → ℝ),
      Nontrivial Bool ∧ IsMarkovKernel R₀ ∧ (∀ b, 0 ≤ ϱ b) ∧ ¬ IsUnbiasedRepKernel R₀ ϱ := by
  refine ⟨Kernel.const Bool (Measure.dirac 0), fun _ ↦ 1, inferInstance, inferInstance,
    fun _ ↦ zero_le_one, fun h ↦ ?_⟩
  have h0 := h.lintegral_eq true
  simp at h0

end Witnesses

end Papers.arxiv_2207_08271
