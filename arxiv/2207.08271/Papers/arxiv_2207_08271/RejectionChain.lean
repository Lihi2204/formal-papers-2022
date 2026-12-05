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

public import TauCeti.Probability.Distributions.Uniform.Basic
public import TauCeti.Probability.Kernel.Composition.Power
public import Papers.arxiv_2207_08271.RejectionChain.Basic

/-!
# The Rejection Markov Chain

Formalization of Section 3 of Charly Andral, Randal Douc, Hugo Marival, and Christian P. Robert,
*The Importance Markov Chain* (`arxiv2_main.tex`, lines 335–439):
1. `Papers.«arxiv-2207.08271».IsSubMarkovKernel`, step kernels
  `Papers.«arxiv-2207.08271».rejectionAcceptKernel`
   and `Papers.«arxiv-2207.08271».rejectionRejectKernel`, and
   `Papers.«arxiv-2207.08271».rejectionSubKernel` with
   trajectory series, telescoping mass, `IsMarkovKernel` criteria, and Bellman equations.
2. `Papers.«arxiv-2207.08271».rejectionAugKernel` and first-return expectations via
   `MeasureTheory.hittingAfter`.
3. `Papers.«arxiv-2207.08271».rejectionWeightedMeasure` and Proposition 1 (`withDensity` and
  normalized
   stationarity under `Papers.«arxiv-2207.08271».rejectionSubKernel`).
4. `Papers.«arxiv-2207.08271».rejectionRatioProb`, Markov and independent rejection-sampling
  exactness, and
   `[Nontrivial]` witnesses on `Bool` and `ℝ`.

## Main declarations

* `Papers.«arxiv-2207.08271».IsSubMarkovKernel`, `Papers.«arxiv-2207.08271».isSubMarkovKernel_iff`,
  `Papers.«arxiv-2207.08271».rejectionAcceptKernel`,
  `Papers.«arxiv-2207.08271».rejectionRejectKernel`,
  `Papers.«arxiv-2207.08271».rejectionSubKernel`.
* `Papers.«arxiv-2207.08271».lintegral_rejectionSubKernel`,
  `Papers.«arxiv-2207.08271».integral_rejectionSubKernel_of_integrable`,
  `Papers.«arxiv-2207.08271».integral_rejectionSubKernel_of_bdd`,
  `Papers.«arxiv-2207.08271».rejectionSubKernel_univ_eq_sub_iInf`,
  `Papers.«arxiv-2207.08271».isMarkovKernel_rejectionSubKernel`,
  `Papers.«arxiv-2207.08271».lintegral_rejectionSubKernel_eq_add`,
  `Papers.«arxiv-2207.08271».integral_rejectionSubKernel_eq_add`.
* `Papers.«arxiv-2207.08271».rejectionAugKernel`,
  `Papers.«arxiv-2207.08271».lintegral_rejectionSubKernel_eq_hittingAfter`,
  `Papers.«arxiv-2207.08271».integral_rejectionSubKernel_eq_hittingAfter`,
  `Papers.«arxiv-2207.08271».rejectionSubKernel_univ_eq_hittingAfter_ne_top`.
* `Papers.«arxiv-2207.08271».rejectionWeightedMeasure`,
  `Papers.«arxiv-2207.08271».isProbabilityMeasure_rejectionWeightedMeasure`,
  `Papers.«arxiv-2207.08271».invariant_rejectionSubKernel_withDensity`,
  `Papers.«arxiv-2207.08271».invariant_rejectionSubKernel_rejectionWeightedMeasure`,
  `Papers.«arxiv-2207.08271».rejectionRatioProb`,
  `Papers.«arxiv-2207.08271».invariant_rejectionSubKernel_of_ae_eq_rnDeriv`,
  `Papers.«arxiv-2207.08271».invariant_rejectionSubKernel_rejectionRatioProb`,
  `Papers.«arxiv-2207.08271».rejectionSubKernel_const_of_ae_eq_rnDeriv`,
  `Papers.«arxiv-2207.08271».rejectionSubKernel_const_rejectionRatioProb`.

## Source correspondence

* `arxiv2_main.tex`:
  * `\label{eq:def:rej}`: `rejectionSubKernel`, `lintegral_rejectionSubKernel`,
    `integral_rejectionSubKernel_of_integrable`, `integral_rejectionSubKernel_of_bdd`,
    `rejectionSubKernel_univ_eq_sub_iInf`, `isMarkovKernel_rejectionSubKernel`.
  * `\label{eq:kernelG}`: `rejectionAugKernel`, `lintegral_rejectionSubKernel_eq_hittingAfter`,
    `integral_rejectionSubKernel_eq_hittingAfter`, `rejectionSubKernel_univ_eq_hittingAfter_ne_top`.
  * `\label{eq:def:nu:mu}`, `\label{prop:rejection}`, `\label{eq:S recursive}`:
    `rejectionWeightedMeasure`, `invariant_rejectionSubKernel_withDensity`,
    `invariant_rejectionSubKernel_rejectionWeightedMeasure`,
    `lintegral_rejectionSubKernel_eq_add`, `integral_rejectionSubKernel_eq_add`.
  * `\label{hyp:Qinv}`, `\label{hyp:condition:rejet}`, `\label{eq:rho_rejection}`:
    `rejectionRatioProb`, `invariant_rejectionSubKernel_of_ae_eq_rnDeriv`,
    `invariant_rejectionSubKernel_rejectionRatioProb`, `rejectionSubKernel_const_of_ae_eq_rnDeriv`,
    `rejectionSubKernel_const_rejectionRatioProb`.

## Formalization notes

None.
-/

public section

open Filter MeasureTheory Set TauCeti.Probability
open scoped ENNReal Topology ProbabilityTheory

open ProbabilityTheory

namespace Papers.arxiv_2207_08271

/-! ### Augmented Uniform-Draw Kernel `G` and First-Return Representation -/

section RejectionAugKernel

variable {X : Type*} [MeasurableSpace X]

private theorem integrable_of_bdd_finite {μ : Measure X} [IsFiniteMeasure μ] {h : X → ℝ}
    (hh : Measurable h) {C : ℝ} (hC : ∀ y, |h y| ≤ C) : Integrable h μ :=
  (integrable_const C).mono' hh.aestronglyMeasurable
    (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact hC y)

private theorem prod_Icc_one_eq_prod_range {M : Type*} [CommMonoid M] (f : ℕ → M) (k : ℕ) :
    (∏ i ∈ Finset.Icc 1 k, f i) = ∏ m ∈ Finset.range k, f (m + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hins : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hins, Finset.prod_insert (by simp), ih, Finset.prod_range_succ, mul_comm]

private theorem prod_Icc_one_succ {M : Type*} [CommMonoid M] (f : ℕ → M) (k : ℕ) :
    (∏ i ∈ Finset.Icc 1 (k + 1), f i) = (∏ i ∈ Finset.Icc 1 k, f i) * f (k + 1) := by
  rw [prod_Icc_one_eq_prod_range, Finset.prod_range_succ, ← prod_Icc_one_eq_prod_range]

private theorem prefix_prod_eq_prod_Icc {α M : Type*} [CommMonoid M] (g : α → M) (k : ℕ)
    (ω : ℕ → α) :
    (∏ j : Fin k, g ((fun i : Fin (k + 1) ↦ ω i.1) j.succ)) = ∏ i ∈ Finset.Icc 1 k, g (ω i) := by
  rw [prod_Icc_one_eq_prod_range, ← Fin.prod_univ_eq_prod_range (fun m ↦ g (ω (m + 1))) k]; rfl

private theorem lintegral_eval_succ_mul_prod_Icc_markovChainLaw
    {α : Type*} [MeasurableSpace α] (ν : Measure α) [IsFiniteMeasure ν] (κ : Kernel α α)
    [IsMarkovKernel κ] (k : ℕ) {ψ g : α → ℝ≥0∞} (hψ : Measurable ψ) (hg : Measurable g) :
    ∫⁻ ω, ψ (ω (k + 1)) * (∏ i ∈ Finset.Icc 1 k, g (ω i)) ∂markovChainLaw ν κ =
      ∫⁻ ω, (∫⁻ z, ψ z ∂κ (ω k)) * (∏ i ∈ Finset.Icc 1 k, g (ω i)) ∂markovChainLaw ν κ := by
  let Φ : (Fin (k + 1) → α) → ℝ≥0∞ := fun w ↦ ∏ j : Fin k, g (w j.succ)
  have hΦ : Measurable Φ := Finset.measurable_prod _ fun j _ ↦ hg.comp (measurable_pi_apply j.succ)
  have hpre : Measurable fun (ω : ℕ → α) (i : Fin (k + 1)) ↦ ω i.1 :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
  have hm_pair : Measurable fun p : (Fin (k + 1) → α) × α ↦ ψ p.2 * Φ p.1 :=
    (hψ.comp measurable_snd).mul (hΦ.comp measurable_fst)
  have hm_κ : Measurable fun w : Fin (k + 1) → α ↦ (∫⁻ z, ψ z ∂κ (w (Fin.last k))) * Φ w :=
    ((Measure.measurable_lintegral hψ).comp (κ.measurable.comp
      (measurable_pi_apply (Fin.last k)))).mul hΦ
  simp_rw [fun ω ↦ (prefix_prod_eq_prod_Icc g k ω).symm]
  calc ∫⁻ ω, ψ (ω (k + 1)) * Φ (fun i : Fin (k + 1) ↦ ω i.1) ∂markovChainLaw ν κ
    _ = ∫⁻ p, ψ p.2 * Φ p.1 ∂
          ((markovChainLaw ν κ).map fun ω ↦ ((fun i : Fin (k + 1) ↦ ω i.1), ω (k + 1))) :=
        (lintegral_map hm_pair (hpre.prodMk (measurable_pi_apply (k + 1)))).symm
    _ = ∫⁻ w, (∫⁻ z, ψ z ∂κ (w (Fin.last k))) * Φ w ∂
          ((markovChainLaw ν κ).map fun ω (i : Fin (k + 1)) ↦ ω i.1) := by
        rw [markovChainLaw_map_prefix_succ_eq_compProd ν κ k, Measure.lintegral_compProd hm_pair]
        exact lintegral_congr fun w ↦ by rw [Kernel.comap_apply, lintegral_mul_const (Φ w) hψ]
    _ = ∫⁻ ω, (∫⁻ z, ψ z ∂κ (ω k)) * Φ (fun i : Fin (k + 1) ↦ ω i.1) ∂markovChainLaw ν κ := by
        simpa [Fin.val_last] using lintegral_map hm_κ hpre

/-- The *augmented uniform-draw transition kernel* `G : Kernel (X × ℝ) (X × ℝ)` mapping `(x, u)` to
`(Q x).prod (TauCeti.Probability.uniformMeasure 0 1)` when `Q` is s-finite (and `0` otherwise). -/
@[expose] noncomputable def rejectionAugKernel (Q : Kernel X X) : Kernel (X × ℝ) (X × ℝ) :=
  (Q.comap Prod.fst measurable_fst) ×ₖ Kernel.const (X × ℝ) (TauCeti.Probability.uniformMeasure 0 1)

theorem rejectionAugKernel_def (Q : Kernel X X) : rejectionAugKernel Q =
    (Q.comap Prod.fst measurable_fst) ×ₖ
      Kernel.const (X × ℝ) (TauCeti.Probability.uniformMeasure 0 1) := rfl

@[simp, grind =] theorem rejectionAugKernel_apply (Q : Kernel X X) [IsSFiniteKernel Q]
    (p : X × ℝ) : rejectionAugKernel Q p = (Q p.1).prod (TauCeti.Probability.uniformMeasure 0 1) :=
  by rw [rejectionAugKernel_def, Kernel.prod_apply, Kernel.comap_apply, Kernel.const_apply]

/-- Equivalence of `rejectionAugKernel Q p` with `(Q p.1).prod (volume.restrict (Set.Icc 0 1))`. -/
theorem rejectionAugKernel_eq_prod_restrict_Icc (Q : Kernel X X) [IsSFiniteKernel Q] (p : X × ℝ) :
    rejectionAugKernel Q p = (Q p.1).prod (volume.restrict (Icc (0 : ℝ) 1)) := by
  rw [rejectionAugKernel_apply]; congr 1
  rw [TauCeti.Probability.uniformMeasure_eq_smul, sub_zero, ENNReal.ofReal_one, inv_one, one_smul]
  exact Measure.restrict_congr_set Ioc_ae_eq_Icc

/-- When `Q` is a Markov kernel, `rejectionAugKernel Q` is a Markov kernel. -/
instance instIsMarkovKernelRejectionAugKernel (Q : Kernel X X) [IsMarkovKernel Q] :
    IsMarkovKernel (rejectionAugKernel Q) := by rw [rejectionAugKernel_def]; infer_instance

/-- When `Q` is a sub-Markov kernel, `rejectionAugKernel Q` is a sub-Markov kernel. -/
instance instIsSubMarkovKernelRejectionAugKernel (Q : Kernel X X) [IsSubMarkovKernel Q] :
    IsSubMarkovKernel (rejectionAugKernel Q) where
  measure_univ_le_one p := by
    have huniv : (univ : Set (X × ℝ)) = univ ×ˢ univ := by ext; simp
    rw [rejectionAugKernel_apply, huniv, Measure.prod_prod,
      measure_univ (μ := TauCeti.Probability.uniformMeasure 0 1), mul_one]
    exact measure_le_one_of_isSubMarkovKernel Q p.1 univ

private theorem uniformMeasure_zero_one_Iic {r : ℝ} (hr : r ∈ Icc 0 1) :
    TauCeti.Probability.uniformMeasure 0 1 (Iic r) = ENNReal.ofReal r := by
  rw [TauCeti.Probability.uniformMeasure_apply, sub_zero, ENNReal.ofReal_one, inv_one, one_mul]
  have hinter : Iic r ∩ Ioc 0 1 = Ioc 0 r := by
    ext u; simp only [mem_inter_iff, mem_Iic, mem_Ioc]
    exact ⟨fun h ↦ ⟨h.2.1, h.1⟩, fun h ↦ ⟨h.2, h.1, h.2.trans hr.2⟩⟩
  rw [hinter, Real.volume_Ioc, sub_zero]
private theorem uniformMeasure_zero_one_Ioi {r : ℝ} (hr : r ∈ Icc 0 1) :
    TauCeti.Probability.uniformMeasure 0 1 (Ioi r) = ENNReal.ofReal (1 - r) := by
  rw [TauCeti.Probability.uniformMeasure_apply, sub_zero, ENNReal.ofReal_one, inv_one, one_mul]
  have hinter : Ioi r ∩ Ioc 0 1 = Ioc r 1 := by
    ext u; simp only [mem_inter_iff, mem_Ioi, mem_Ioc]
    exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, hr.1.trans_lt h.1, h.2⟩⟩
  rw [hinter, Real.volume_Ioc]
omit [MeasurableSpace X] in
private theorem hittingAfter_eq_some_succ_iff {s : Set (X × ℝ)} (ω : ℕ → X × ℝ) (k : ℕ) :
    hittingAfter (fun m w ↦ w m) s 1 ω = WithTop.some (k + 1) ↔
      ω (k + 1) ∈ s ∧ ∀ i ∈ Finset.Icc 1 k, ω i ∉ s := by
  constructor
  · intro h
    have hmem := hittingAfter_mem_set_of_ne_top (by rw [h]; exact WithTop.coe_ne_top)
    rw [h] at hmem; refine ⟨hmem, fun i hi ↦ ?_⟩
    rw [Finset.mem_Icc] at hi
    exact notMem_of_lt_hittingAfter
      (by rw [h]; exact WithTop.coe_lt_coe.mpr (Nat.lt_succ_of_le hi.2)) hi.1
  · rintro ⟨hmem, hnot⟩
    refine le_antisymm (hittingAfter_le_of_mem (Nat.le_add_left 1 k) hmem) ?_
    by_contra! hlt
    obtain ⟨j, hjIco, hjs⟩ := (hittingAfter_lt_iff (i := k + 1)).mp hlt
    rw [mem_Ico] at hjIco; exact hnot j (Finset.mem_Icc.mpr ⟨hjIco.1, by omega⟩) hjs
omit [MeasurableSpace X] in
private theorem recTopCoe_hittingAfter_eq_tsum (s : Set (X × ℝ)) (f : X → ℝ≥0∞)
    (ω : ℕ → X × ℝ) :
    ((hittingAfter (fun m w ↦ w m) s 1 ω).recTopCoe 0 (fun m ↦ f (ω m).1) : ℝ≥0∞) =
      ∑' k : ℕ, {w : ℕ → X × ℝ |
        hittingAfter (fun m u ↦ u m) s 1 w = WithTop.some (k + 1)}.indicator
          (fun w ↦ f (w (k + 1)).1) ω := by
  cases hτ : hittingAfter (fun m w ↦ w m) s 1 ω with
  | top =>
    have hnot : ∀ k : ℕ,
        ω ∉ {w : ℕ → X × ℝ | hittingAfter (fun m u ↦ u m) s 1 w = WithTop.some (k + 1)} :=
      fun k hk ↦ by rw [mem_ofPred_eq, hτ] at hk; exact WithTop.top_ne_coe hk
    simp_rw [indicator_of_notMem (hnot _), tsum_zero]; rfl
  | coe m =>
    have hm1 : 1 ≤ m := by
      have hle := le_hittingAfter (u := fun m w ↦ w m) (s := s) (n := 1) ω
      rw [hτ] at hle; exact WithTop.coe_le_coe.mp hle
    obtain ⟨k₀, rfl⟩ : ∃ k₀, m = k₀ + 1 := ⟨m - 1, by omega⟩
    rw [WithTop.recTopCoe_coe]; symm
    refine (tsum_eq_single k₀ fun k hk ↦ indicator_of_notMem (fun hk_mem ↦ hk ?_) _).trans
      (indicator_of_mem hτ _)
    have hnat : k₀ + 1 = k + 1 := WithTop.coe_inj.mp (hτ.symm.trans hk_mem); omega
private theorem lintegral_aug_reject_pow (Q : Kernel X X) [IsMarkovKernel Q]
    (γ : Measure ℝ) [IsProbabilityMeasure γ] {ρ : X → ℝ} (hρ : Measurable ρ)
    (hIcc : ∀ y, ρ y ∈ Icc 0 1) (k : ℕ) {f : X → ℝ≥0∞} (hf : Measurable f) (x : X) :
    ∫⁻ ω, f (ω k).1 *
        (∏ i ∈ Finset.Icc 1 k, ({p : X × ℝ | p.2 ≤ ρ p.1}ᶜ.indicator 1 (ω i))) ∂
        markovChainLaw ((Measure.dirac x).prod γ) (rejectionAugKernel Q) =
      ∫⁻ y, f y ∂((rejectionRejectKernel Q ρ ^ k) x) := by
  let D : Set (X × ℝ) := {p | p.2 ≤ ρ p.1}
  have hD : MeasurableSet D := measurableSet_le measurable_snd (hρ.comp measurable_fst)
  induction k generalizing f with
  | zero =>
    have hmap := lintegral_map (hf.comp measurable_fst) (measurable_pi_apply (0 : ℕ))
      (μ := markovChainLaw ((Measure.dirac x).prod γ) (rejectionAugKernel Q))
    rw [markovChainLaw_map_eval_zero,
      MeasureTheory.lintegral_prod _ (hf.comp measurable_fst).aemeasurable] at hmap
    dsimp only [Function.comp_def] at hmap
    rw [lintegral_dirac' x (by fun_prop), lintegral_const, measure_univ, mul_one] at hmap
    simp only [Finset.Icc_eq_empty_of_lt Nat.zero_lt_one, Finset.prod_empty, mul_one,
      pow_zero, Kernel.one_def, Kernel.lintegral_id' hf x]
    exact hmap.symm
  | succ k ih =>
    have hm_ind : Measurable (Dᶜ.indicator (1 : X × ℝ → ℝ≥0∞)) := measurable_one.indicator hD.compl
    have hm_psi : Measurable fun q : X × ℝ ↦ f q.1 * Dᶜ.indicator 1 q :=
      (hf.comp measurable_fst).mul hm_ind
    have hslice : ∀ q : X × ℝ, ∫⁻ r, f r.1 * Dᶜ.indicator 1 r ∂rejectionAugKernel Q q =
        ∫⁻ z, f z * ENNReal.ofReal (1 - ρ z) ∂Q q.1 := fun q ↦ by
      rw [rejectionAugKernel_apply, MeasureTheory.lintegral_prod _ hm_psi.aemeasurable]
      refine lintegral_congr fun z ↦ ?_
      have h_u : (fun u : ℝ ↦ f z * Dᶜ.indicator 1 (z, u)) =
          (Ioi (ρ z)).indicator (fun _ ↦ f z) := by
        ext u; by_cases hu : ρ z < u
        · have hDc : (z, u) ∈ Dᶜ := by simp [D, not_le.mpr hu]
          rw [indicator_of_mem hDc, indicator_of_mem hu, Pi.one_apply, mul_one]
        · have hnotDc : (z, u) ∉ Dᶜ := by simp [D, not_lt.mp hu]
          rw [indicator_of_notMem hnotDc, indicator_of_notMem hu, mul_zero]
      rw [h_u, lintegral_indicator_const measurableSet_Ioi, uniformMeasure_zero_one_Ioi (hIcc z)]
    have hm_rej : Measurable fun z ↦ ENNReal.ofReal (1 - ρ z) :=
      ENNReal.measurable_ofReal.comp (measurable_const.sub hρ)
    have hm_int : Measurable fun y ↦ ∫⁻ z, f z * ENNReal.ofReal (1 - ρ z) ∂Q y :=
      (Measure.measurable_lintegral (hf.mul hm_rej)).comp Q.measurable
    have hlhs_split : ∀ ω : ℕ → X × ℝ,
        f (ω (k + 1)).1 * (∏ i ∈ Finset.Icc 1 (k + 1), Dᶜ.indicator 1 (ω i)) =
          (f (ω (k + 1)).1 * Dᶜ.indicator 1 (ω (k + 1))) *
            ∏ i ∈ Finset.Icc 1 k, Dᶜ.indicator 1 (ω i) := fun ω ↦ by rw [prod_Icc_one_succ]; ring
    have hpow : rejectionRejectKernel Q ρ ^ (k + 1) =
        rejectionRejectKernel Q ρ ∘ₖ (rejectionRejectKernel Q ρ ^ k) := pow_succ' _ k
    rw [lintegral_congr hlhs_split,
      lintegral_eval_succ_mul_prod_Icc_markovChainLaw ((Measure.dirac x).prod γ)
        (rejectionAugKernel Q) k hm_psi hm_ind,
      lintegral_congr fun ω ↦ by rw [hslice], ih hm_int, hpow, Kernel.lintegral_comp _ _ x hf]
    refine lintegral_congr fun y ↦ ?_
    rw [rejectionRejectKernel_apply_of_mem_Icc Q hρ hIcc y,
      lintegral_withDensity_eq_lintegral_mul _ hm_rej hf]
    exact lintegral_congr fun z ↦ mul_comm _ _
private theorem measurableSet_hittingAfter_eq_some_succ {s : Set (X × ℝ)} (hs : MeasurableSet s)
    (k : ℕ) : MeasurableSet
      {ω : ℕ → X × ℝ | hittingAfter (fun m w ↦ w m) s 1 ω = WithTop.some (k + 1)} := by
  have hm_ev : ∀ i : ℕ, Measurable fun ω : ℕ → X × ℝ ↦ ω i := measurable_pi_apply
  have hE_eq : {ω : ℕ → X × ℝ | hittingAfter (fun m w ↦ w m) s 1 ω = WithTop.some (k + 1)} =
      ((fun ω : ℕ → X × ℝ ↦ ω (k + 1)) ⁻¹' s) ∩
        ⋂ i ∈ (↑(Finset.Icc 1 k) : Set ℕ), (fun ω : ℕ → X × ℝ ↦ ω i) ⁻¹' sᶜ := by
    ext ω; rw [mem_ofPred_eq, hittingAfter_eq_some_succ_iff ω k]; simp
  rw [hE_eq]; exact (hs.preimage (hm_ev (k + 1))).inter
    (MeasurableSet.biInter (Finset.Icc 1 k).countable_toSet fun i _ ↦ hs.compl.preimage (hm_ev i))

/-- First-return representation of `rejectionSubKernel` in `ℝ≥0∞` via the augmented uniform-draw
kernel `rejectionAugKernel Q` and `hittingAfter`. -/
theorem lintegral_rejectionSubKernel_eq_hittingAfter (Q : Kernel X X) [IsMarkovKernel Q]
    (γ : Measure ℝ) [IsProbabilityMeasure γ] {ρ : X → ℝ} (hρ : Measurable ρ)
    (hIcc : ∀ y, ρ y ∈ Icc 0 1) {h : X → ℝ≥0∞} (hh : Measurable h) (x : X) :
    ∫⁻ y, h y ∂(rejectionSubKernel Q ρ x) =
      ∫⁻ ω, (hittingAfter (fun k w ↦ w k) {p : X × ℝ | p.2 ≤ ρ p.1} 1 ω).recTopCoe 0
        (fun k ↦ h (ω k).1) ∂markovChainLaw ((Measure.dirac x).prod γ) (rejectionAugKernel Q) := by
  let D : Set (X × ℝ) := {p | p.2 ≤ ρ p.1}
  have hD : MeasurableSet D := measurableSet_le measurable_snd (hρ.comp measurable_fst)
  let E : ℕ → Set (ℕ → X × ℝ) :=
    fun k ↦ {ω | hittingAfter (fun m w ↦ w m) D 1 ω = WithTop.some (k + 1)}
  have hE_eq : ∀ k, E k = {ω | ω (k + 1) ∈ D ∧ ∀ i ∈ Finset.Icc 1 k, ω i ∉ D} := fun k ↦ by
    ext ω; exact hittingAfter_eq_some_succ_iff ω k
  have hm_ev : ∀ i : ℕ, Measurable fun ω : ℕ → X × ℝ ↦ ω i := measurable_pi_apply
  have hm_term : ∀ k, Measurable ((E k).indicator fun w : ℕ → X × ℝ ↦ h (w (k + 1)).1) :=
    fun k ↦ (hh.comp (measurable_fst.comp (hm_ev (k + 1)))).indicator
      (measurableSet_hittingAfter_eq_some_succ hD k)
  rw [lintegral_congr (recTopCoe_hittingAfter_eq_tsum D h),
    lintegral_tsum fun k ↦ (hm_term k).aemeasurable,
    rejectionSubKernel_def, Kernel.sum_apply, lintegral_sum_measure]
  refine tsum_congr fun k ↦ ?_; symm
  have hm_ind_c : Measurable (Dᶜ.indicator (1 : X × ℝ → ℝ≥0∞)) := measurable_one.indicator hD.compl
  have hm_acc_D : Measurable (D.indicator (fun q : X × ℝ ↦ h q.1)) :=
    (hh.comp measurable_fst).indicator hD
  have hind_prod : ∀ ω : ℕ → X × ℝ, (E k).indicator (fun w ↦ h (w (k + 1)).1) ω =
      D.indicator (fun q ↦ h q.1) (ω (k + 1)) * ∏ i ∈ Finset.Icc 1 k, Dᶜ.indicator 1 (ω i) := by
    intro ω; by_cases hω : ω ∈ E k
    · rw [indicator_of_mem hω]; rw [hE_eq k] at hω
      have hp1 : (∏ i ∈ Finset.Icc 1 k, Dᶜ.indicator (1 : X × ℝ → ℝ≥0∞) (ω i)) = 1 :=
        Finset.prod_eq_one fun i hi ↦ by rw [indicator_of_mem (hω.2 i hi), Pi.one_apply]
      rw [indicator_of_mem hω.1, hp1, mul_one]
    · rw [indicator_of_notMem hω]; rw [hE_eq k, mem_ofPred_eq, not_and_or] at hω
      rcases hω with hnotD | hnotAll
      · rw [indicator_of_notMem hnotD, zero_mul]
      · push Not at hnotAll; obtain ⟨i, hi, hiD⟩ := hnotAll
        rw [Finset.prod_eq_zero hi (indicator_of_notMem (s := Dᶜ) (fun hc ↦ hc hiD) _), mul_zero]
  have hslice_acc : ∀ q : X × ℝ, ∫⁻ r, D.indicator (fun r ↦ h r.1) r ∂rejectionAugKernel Q q =
      ∫⁻ z, h z * ENNReal.ofReal (ρ z) ∂Q q.1 := fun q ↦ by
    rw [rejectionAugKernel_apply, MeasureTheory.lintegral_prod _ hm_acc_D.aemeasurable]
    refine lintegral_congr fun z ↦ ?_
    have h_u : (fun u : ℝ ↦ D.indicator (fun r : X × ℝ ↦ h r.1) (z, u)) =
        (Iic (ρ z)).indicator (fun _ ↦ h z) := by ext u; by_cases hu : u ≤ ρ z <;> simp [D, hu]
    rw [h_u, lintegral_indicator_const measurableSet_Iic, uniformMeasure_zero_one_Iic (hIcc z)]
  have hm_acc : Measurable fun z ↦ ENNReal.ofReal (ρ z) := ENNReal.measurable_ofReal.comp hρ
  have hm_int : Measurable fun y ↦ ∫⁻ z, h z * ENNReal.ofReal (ρ z) ∂Q y :=
    (Measure.measurable_lintegral (hh.mul hm_acc)).comp Q.measurable
  rw [lintegral_congr hind_prod,
    lintegral_eval_succ_mul_prod_Icc_markovChainLaw ((Measure.dirac x).prod γ)
      (rejectionAugKernel Q) k hm_acc_D hm_ind_c,
    lintegral_congr fun ω ↦ by rw [hslice_acc],
    lintegral_aug_reject_pow Q γ hρ hIcc k hm_int x, Kernel.lintegral_comp _ _ x hh]
  refine lintegral_congr fun y ↦ ?_
  rw [rejectionAcceptKernel_apply_of_le_one Q hρ (fun z ↦ (hIcc z).2) y,
    lintegral_withDensity_eq_lintegral_mul _ hm_acc hh]
  exact lintegral_congr fun z ↦ mul_comm _ _

private theorem measurableSet_hittingAfter_ne_top {s : Set (X × ℝ)} (hs : MeasurableSet s) :
    MeasurableSet {ω : ℕ → X × ℝ | hittingAfter (fun k w ↦ w k) s 1 ω ≠ ⊤} := by
  have hm_ev : ∀ j : ℕ, Measurable fun ω : ℕ → X × ℝ ↦ ω j := measurable_pi_apply
  have heq : {ω : ℕ → X × ℝ | hittingAfter (fun k w ↦ w k) s 1 ω ≠ ⊤} =
      ⋃ j ∈ Ici 1, (fun ω : ℕ → X × ℝ ↦ ω j) ⁻¹' s := by ext ω; simp [hittingAfter_eq_top_iff]
  rw [heq]; exact MeasurableSet.biUnion (Set.to_countable _) fun j _ ↦ hs.preimage (hm_ev j)

/-- Total-mass identity expressing `(rejectionSubKernel Q ρ x) Set.univ` as the first-return
probability `{ω | hittingAfter ... ≠ ⊤}` under the augmented Markov chain. -/
theorem rejectionSubKernel_univ_eq_hittingAfter_ne_top (Q : Kernel X X) [IsMarkovKernel Q]
    (γ : Measure ℝ) [IsProbabilityMeasure γ] {ρ : X → ℝ} (hρ : Measurable ρ)
    (hIcc : ∀ y, ρ y ∈ Icc 0 1) (x : X) : rejectionSubKernel Q ρ x univ =
      markovChainLaw ((Measure.dirac x).prod γ) (rejectionAugKernel Q)
        {ω | hittingAfter (fun k w ↦ w k) {p : X × ℝ | p.2 ≤ ρ p.1} 1 ω ≠ ⊤} := by
  let D : Set (X × ℝ) := {p | p.2 ≤ ρ p.1}
  have hD : MeasurableSet D := measurableSet_le measurable_snd (hρ.comp measurable_fst)
  have h1 := lintegral_rejectionSubKernel_eq_hittingAfter Q γ hρ hIcc
    (h := fun _ : X ↦ (1 : ℝ≥0∞)) measurable_const x
  simp only [lintegral_const, one_mul] at h1
  rw [h1, ← lintegral_indicator_one (measurableSet_hittingAfter_ne_top hD)]
  refine lintegral_congr fun ω ↦ ?_
  cases hτ : hittingAfter (fun k w ↦ w k) D 1 ω with
  | top => simp [hτ]
  | coe _ =>
    have hmem : ω ∈ {w : ℕ → X × ℝ | hittingAfter (fun k u ↦ u k) D 1 w ≠ ⊤} := by simp [hτ]
    rw [WithTop.recTopCoe_coe, indicator_of_mem hmem, Pi.one_apply]

private noncomputable def hittingAfterValue (s : Set (X × ℝ)) (g : X → ℝ) (ω : ℕ → X × ℝ) : ℝ :=
  (hittingAfter (fun k w ↦ w k) s 1 ω).recTopCoe 0 (fun k ↦ g (ω k).1)
private theorem measurable_hittingAfterValue {s : Set (X × ℝ)} (hs : MeasurableSet s)
    {g : X → ℝ} (hg : Measurable g) : Measurable (hittingAfterValue s g) := by
  intro B hB; let τ : (ℕ → X × ℝ) → WithTop ℕ := hittingAfter (fun m w ↦ w m) s 1
  have hm_ev : ∀ i : ℕ, Measurable fun ω : ℕ → X × ℝ ↦ ω i := measurable_pi_apply
  have htop : MeasurableSet {ω : ℕ → X × ℝ | τ ω = ⊤} := by
    convert (measurableSet_hittingAfter_ne_top hs).compl using 1; ext ω; simp [τ]
  have hpre : hittingAfterValue s g ⁻¹' B =
      (⋃ k : ℕ, {ω | τ ω = WithTop.some (k + 1)} ∩ (fun ω ↦ g (ω (k + 1)).1) ⁻¹' B) ∪
        ({ω | τ ω = ⊤} ∩ (fun _ ↦ (0 : ℝ)) ⁻¹' B) := by
    ext ω; cases h : τ ω with
    | top =>
      simp only [mem_preimage, hittingAfterValue, τ, h, WithTop.recTopCoe_top, mem_union,
        mem_iUnion, mem_inter_iff, mem_ofPred_eq, true_and]
      exact ⟨Or.inr, fun h_or ↦ h_or.elim (fun ⟨_, hk, _⟩ ↦ (WithTop.top_ne_coe hk).elim) id⟩
    | coe m =>
      have hm1 : 1 ≤ m := WithTop.coe_le_coe.mp (h ▸ le_hittingAfter ω)
      obtain ⟨k₀, rfl⟩ : ∃ k₀, m = k₀ + 1 := ⟨m - 1, by omega⟩
      simp only [mem_preimage, hittingAfterValue, τ, h, WithTop.recTopCoe_coe, mem_union,
        mem_iUnion, mem_inter_iff, mem_ofPred_eq, WithTop.coe_ne_top, false_and, or_false]
      refine ⟨fun hB' ↦ ⟨k₀, rfl, hB'⟩, fun ⟨k, hk, hB'⟩ ↦ ?_⟩
      obtain rfl : k₀ = k := by have := WithTop.coe_inj.mp hk; omega
      exact hB'
  rw [hpre]
  exact (MeasurableSet.iUnion fun k ↦ (measurableSet_hittingAfter_eq_some_succ hs k).inter
    (hB.preimage (hg.comp (measurable_fst.comp (hm_ev (k + 1)))))).union
    (htop.inter (hB.preimage measurable_const))

/-- First-return representation of `rejectionSubKernel` in `ℝ` for bounded measurable `h : X → ℝ`
via `rejectionAugKernel Q` and `hittingAfter`. -/
theorem integral_rejectionSubKernel_eq_hittingAfter (Q : Kernel X X) [IsMarkovKernel Q]
    (γ : Measure ℝ) [IsProbabilityMeasure γ] {ρ : X → ℝ} (hρ : Measurable ρ)
    (hIcc : ∀ y, ρ y ∈ Icc 0 1) {h : X → ℝ} (hh : Measurable h) (hbdd : ∃ C, ∀ y, |h y| ≤ C)
    (x : X) : ∫ y, h y ∂(rejectionSubKernel Q ρ x) =
      ∫ ω, (hittingAfter (fun k w ↦ w k) {p : X × ℝ | p.2 ≤ ρ p.1} 1 ω).recTopCoe 0
        (fun k ↦ h (ω k).1) ∂markovChainLaw ((Measure.dirac x).prod γ) (rejectionAugKernel Q) := by
  let D : Set (X × ℝ) := {p | p.2 ≤ ρ p.1}
  have hD : MeasurableSet D := measurableSet_le measurable_snd (hρ.comp measurable_fst)
  let Paug := markovChainLaw ((Measure.dirac x).prod γ) (rejectionAugKernel Q)
  obtain ⟨C, hC⟩ := hbdd; let B := max C 0; let g : X → ℝ := fun y ↦ h y + B
  have hgn : ∀ y, 0 ≤ g y := fun y ↦ by
    have := neg_abs_le (h y); have := (hC y).trans (le_max_left C 0); linarith
  have hg_meas : Measurable g := hh.add measurable_const
  have hm_enn : Measurable fun y ↦ ENNReal.ofReal (g y) := ENNReal.measurable_ofReal.comp hg_meas
  have hnn_eq : ∫ y, g y ∂rejectionSubKernel Q ρ x = ∫ ω, hittingAfterValue D g ω ∂Paug := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hgn) hg_meas.aestronglyMeasurable,
      lintegral_rejectionSubKernel_eq_hittingAfter Q γ hρ hIcc hm_enn x,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω ↦ by
        dsimp only [hittingAfterValue]
        cases hittingAfter (fun k w ↦ w k) D 1 ω with | top => exact le_rfl | coe _ => exact hgn _)
        (measurable_hittingAfterValue hD hg_meas).aestronglyMeasurable]
    congr 1; refine lintegral_congr fun ω ↦ ?_; dsimp only [hittingAfterValue]
    cases hittingAfter (fun k w ↦ w k) D 1 ω with | top => simp | coe _ => rfl
  have hint_h_aug : Integrable (hittingAfterValue D h) Paug :=
    (integrable_const B).mono' (measurable_hittingAfterValue hD hh).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        dsimp only [hittingAfterValue]
        cases hittingAfter (fun k w ↦ w k) D 1 ω with
        | top => rw [WithTop.recTopCoe_top, norm_zero]; exact le_max_right C 0
        | coe k =>
          rw [WithTop.recTopCoe_coe, Real.norm_eq_abs]; exact (hC (ω k).1).trans (le_max_left C 0))
  let F : Set (ℕ → X × ℝ) := {ω | hittingAfter (fun k w ↦ w k) D 1 ω ≠ ⊤}
  have hF : MeasurableSet F := measurableSet_hittingAfter_ne_top hD
  have hsplit_aug : hittingAfterValue D g =
      fun ω ↦ hittingAfterValue D h ω + F.indicator (fun _ ↦ B) ω := funext fun ω ↦ by
    dsimp only [hittingAfterValue, F]
    cases hτ : hittingAfter (fun k w ↦ w k) D 1 ω with
    | top => simp [hτ]
    | coe _ =>
      have hmF : ω ∈ {w : ℕ → X × ℝ | hittingAfter (fun k u ↦ u k) D 1 w ≠ ⊤} := by simp [hτ]
      rw [WithTop.recTopCoe_coe, WithTop.recTopCoe_coe, indicator_of_mem hmF]
  rw [show g = fun y ↦ h y + B from rfl, integral_add (integrable_of_bdd_finite hh hC)
      (integrable_const B), integral_const, smul_eq_mul, hsplit_aug,
    integral_add hint_h_aug ((integrable_const B).indicator hF),
    integral_indicator_const B hF, smul_eq_mul, measureReal_def, measureReal_def,
    rejectionSubKernel_univ_eq_hittingAfter_ne_top Q γ hρ hIcc x] at hnn_eq
  exact add_right_cancel hnn_eq

end RejectionAugKernel

/-! ### Invariance of the Rejection-Weighted Measure -/

section RejectionWeightedMeasure

variable {X : Type*} [MeasurableSpace X]

/-- The *rejection-weighted probability measure*
`ν(d x) = (∫⁻ y, ENNReal.ofReal (ρ y) ∂μ)⁻¹ • μ.withDensity (fun x ↦ ENNReal.ofReal (ρ x))`. -/
@[expose] noncomputable def rejectionWeightedMeasure (μ : Measure X) (ρ : X → ℝ) : Measure X :=
  (∫⁻ x, ENNReal.ofReal (ρ x) ∂μ)⁻¹ • μ.withDensity (fun x ↦ ENNReal.ofReal (ρ x))

theorem rejectionWeightedMeasure_def (μ : Measure X) (ρ : X → ℝ) : rejectionWeightedMeasure μ ρ =
    (∫⁻ x, ENNReal.ofReal (ρ x) ∂μ)⁻¹ • μ.withDensity (fun x ↦ ENNReal.ofReal (ρ x)) := rfl

@[simp, grind =] theorem rejectionWeightedMeasure_apply (μ : Measure X) (ρ : X → ℝ) {s : Set X}
    (hs : MeasurableSet s) : rejectionWeightedMeasure μ ρ s =
      (∫⁻ x, ENNReal.ofReal (ρ x) ∂μ)⁻¹ * ∫⁻ x in s, ENNReal.ofReal (ρ x) ∂μ := by
  rw [rejectionWeightedMeasure_def, smul_apply, withDensity_apply _ hs, smul_eq_mul]

@[simp] theorem rejectionWeightedMeasure_real_apply (μ : Measure X) (ρ : X → ℝ) {s : Set X}
    (hs : MeasurableSet s) : (rejectionWeightedMeasure μ ρ).real s =
      (∫⁻ x in s, ENNReal.ofReal (ρ x) ∂μ).toReal /
        (∫⁻ x, ENNReal.ofReal (ρ x) ∂μ).toReal := by
  rw [measureReal_def, rejectionWeightedMeasure_apply μ ρ hs, ENNReal.toReal_mul,
    ENNReal.toReal_inv, div_eq_inv_mul]

/-- Real-valued set evaluation of `rejectionWeightedMeasure` for nonnegative integrable `ρ`. -/
theorem rejectionWeightedMeasure_real_apply_of_nonneg {μ : Measure X} {ρ : X → ℝ}
    (hnn : ∀ x, 0 ≤ ρ x) (hint : Integrable ρ μ) {s : Set X} (hs : MeasurableSet s) :
    (rejectionWeightedMeasure μ ρ).real s = (∫ x in s, ρ x ∂μ) / ∫ x, ρ x ∂μ := by
  rw [rejectionWeightedMeasure_real_apply μ ρ hs,
    ← ofReal_integral_eq_lintegral_ofReal hint.integrableOn (ae_of_all _ hnn),
    ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnn),
    ENNReal.toReal_ofReal (integral_nonneg hnn), ENNReal.toReal_ofReal (integral_nonneg hnn)]

@[simp, grind =] theorem lintegral_rejectionWeightedMeasure (μ : Measure X) {ρ : X → ℝ}
    (hρ : Measurable ρ) {f : X → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂(rejectionWeightedMeasure μ ρ) =
      (∫⁻ x, ENNReal.ofReal (ρ x) ∂μ)⁻¹ * ∫⁻ x, ENNReal.ofReal (ρ x) * f x ∂μ := by
  have hm : Measurable fun x ↦ ENNReal.ofReal (ρ x) := ENNReal.measurable_ofReal.comp hρ
  rw [rejectionWeightedMeasure_def, lintegral_smul_measure,
    lintegral_withDensity_eq_lintegral_mul μ hm hf, smul_eq_mul]; simp only [Pi.mul_apply]

@[simp] theorem integral_rejectionWeightedMeasure (μ : Measure X) {ρ : X → ℝ} (hρ : Measurable ρ)
    (f : X → ℝ) : ∫ x, f x ∂(rejectionWeightedMeasure μ ρ) =
      (∫ x, max (ρ x) 0 * f x ∂μ) / (∫⁻ x, ENNReal.ofReal (ρ x) ∂μ).toReal := by
  have hm : Measurable fun x ↦ ENNReal.ofReal (ρ x) := ENNReal.measurable_ofReal.comp hρ
  rw [rejectionWeightedMeasure_def, integral_smul_measure,
    integral_withDensity_eq_integral_toReal_smul hm (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    ENNReal.toReal_inv, smul_eq_mul, inv_mul_eq_div]
  simp_rw [smul_eq_mul, ENNReal.toReal_ofReal']

/-- Bochner integral formula under `rejectionWeightedMeasure` for nonnegative integrable `ρ`. -/
theorem integral_rejectionWeightedMeasure_of_nonneg {μ : Measure X} {ρ : X → ℝ}
    (hρ : Measurable ρ) (hnn : ∀ x, 0 ≤ ρ x) (hint : Integrable ρ μ) (f : X → ℝ) :
    ∫ x, f x ∂(rejectionWeightedMeasure μ ρ) = (∫ x, ρ x * f x ∂μ) / ∫ x, ρ x ∂μ := by
  rw [integral_rejectionWeightedMeasure μ hρ f,
    ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnn),
    ENNReal.toReal_ofReal (integral_nonneg hnn)]
  congr 1; exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [max_eq_left (hnn x)])

/-- Whenever `ρ` is measurable and `0 < ∫ x, ρ x ∂μ`, `rejectionWeightedMeasure μ ρ` is a
probability measure. -/
theorem isProbabilityMeasure_rejectionWeightedMeasure {μ : Measure X} {ρ : X → ℝ}
    (hρ : Measurable ρ) (hpos : 0 < ∫ x, ρ x ∂μ) :
    IsProbabilityMeasure (rejectionWeightedMeasure μ ρ) := by
  have hint : Integrable ρ μ := by
    by_contra hni; rw [integral_undef hni] at hpos; exact lt_irrefl 0 hpos
  have htop : (∫⁻ x, ENNReal.ofReal (ρ x) ∂μ) ≠ ⊤ :=
    ne_top_of_le_ne_top hint.2.ne (lintegral_mono fun x ↦ by
      rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (le_abs_self (ρ x)))
  have hne0 : (∫⁻ x, ENNReal.ofReal (ρ x) ∂μ) ≠ 0 := fun h0 ↦ by
    have hae := (lintegral_eq_zero_iff (ENNReal.measurable_ofReal.comp hρ)).mp h0
    linarith [integral_nonpos_of_ae (hae.mono fun _ hx ↦ ENNReal.ofReal_eq_zero.mp hx)]
  exact ⟨by rw [rejectionWeightedMeasure_apply μ ρ .univ, Measure.restrict_univ,
    ENNReal.inv_mul_cancel hne0 htop]⟩

private theorem kernel_invariant_smul {κ : Kernel X X} {ν : Measure X} (h : κ.Invariant ν)
    (c : ℝ≥0∞) : κ.Invariant (c • ν) := by
  ext A hA; rw [Measure.bind_apply hA κ.aemeasurable, lintegral_smul_measure, smul_apply,
    ← Measure.bind_apply hA κ.aemeasurable, h.def]

/-- Unnormalized rejection invariance: for any Markov kernel `Q` with finite invariant measure `μ`
and any measurable `ρ : X → [0, 1]`, `μ.withDensity (fun x ↦ ENNReal.ofReal (ρ x))` is invariant
with respect to `rejectionSubKernel Q ρ`. -/
theorem invariant_rejectionSubKernel_withDensity {Q : Kernel X X} [IsMarkovKernel Q]
    {μ : Measure X} [IsFiniteMeasure μ] (hQ : Q.Invariant μ) {ρ : X → ℝ} (hρ : Measurable ρ)
    (hIcc : ∀ x, ρ x ∈ Icc 0 1) :
    (rejectionSubKernel Q ρ).Invariant (μ.withDensity (fun x ↦ ENNReal.ofReal (ρ x))) := by
  let S := rejectionSubKernel Q ρ
  have hm_acc : Measurable fun x ↦ ENNReal.ofReal (ρ x) := ENNReal.measurable_ofReal.comp hρ
  have hm_rej : Measurable fun x ↦ ENNReal.ofReal (1 - ρ x) :=
    ENNReal.measurable_ofReal.comp (measurable_const.sub hρ)
  ext A hA; have hmSA : Measurable fun x ↦ S x A := S.measurable_coe hA
  have hm1 : Measurable fun y ↦ ENNReal.ofReal (ρ y) * A.indicator 1 y :=
    hm_acc.mul (measurable_one.indicator hA)
  have hm2 : Measurable fun y ↦ ENNReal.ofReal (1 - ρ y) * S y A := hm_rej.mul hmSA
  have hm3 : Measurable fun x ↦ ENNReal.ofReal (ρ x) * S x A := hm_acc.mul hmSA
  have hm_Q1 : Measurable fun x ↦ ∫⁻ y, ENNReal.ofReal (ρ y) * A.indicator 1 y ∂Q x :=
    (Measure.measurable_lintegral hm1).comp Q.measurable
  have hbellman : ∀ x, S x A = (∫⁻ y, ENNReal.ofReal (ρ y) * A.indicator 1 y ∂Q x) +
      ∫⁻ y, ENNReal.ofReal (1 - ρ y) * S y A ∂Q x := fun x ↦ by
    simpa only [lintegral_indicator_one hA] using
      lintegral_rejectionSubKernel_eq_add Q hρ hIcc (measurable_one.indicator hA) x
  have hint_Q : ∀ {g : X → ℝ≥0∞}, Measurable g →
      ∫⁻ x, (∫⁻ y, g y ∂Q x) ∂μ = ∫⁻ x, g x ∂μ := fun {g} hg ↦ by
    rw [← Measure.lintegral_bind Q.aemeasurable hg.aemeasurable, hQ.def]
  have hrhs_eq : ∫⁻ x, S x A ∂μ = (∫⁻ x, ENNReal.ofReal (ρ x) * A.indicator 1 x ∂μ) +
      ∫⁻ x, ENNReal.ofReal (1 - ρ x) * S x A ∂μ := by
    rw [lintegral_congr hbellman, lintegral_add_left hm_Q1 _, hint_Q hm1, hint_Q hm2]
  have hlhs_split : ∫⁻ x, S x A ∂μ = (∫⁻ x, ENNReal.ofReal (ρ x) * S x A ∂μ) +
      ∫⁻ x, ENNReal.ofReal (1 - ρ x) * S x A ∂μ := by
    rw [← lintegral_add_left hm3]; refine lintegral_congr fun x ↦ ?_
    rw [← add_mul, ← ENNReal.ofReal_add (hIcc x).1 (sub_nonneg.mpr (hIcc x).2),
      add_sub_cancel, ENNReal.ofReal_one, one_mul]
  have hfin : (∫⁻ x, ENNReal.ofReal (1 - ρ x) * S x A ∂μ) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (measure_ne_top μ univ) ?_
    refine (lintegral_mono fun x ↦ ?_).trans_eq (by rw [lintegral_const, one_mul])
    exact (mul_le_mul (ENNReal.ofReal_le_one.mpr (by linarith [(hIcc x).1]))
      (measure_le_one_of_isSubMarkovKernel S x A) zero_le zero_le).trans_eq (one_mul 1)
  have hcancel := (ENNReal.add_left_inj hfin).mp (hlhs_split.symm.trans hrhs_eq)
  rw [Measure.bind_apply hA S.aemeasurable, lintegral_withDensity_eq_lintegral_mul μ hm_acc hmSA,
    Pi.mul_def, hcancel, withDensity_apply _ hA, ← lintegral_indicator hA]
  exact lintegral_congr fun x ↦ by by_cases hx : x ∈ A <;> simp [hx]

/-- Normalized rejection invariance: for any Markov kernel `Q` with finite invariant measure `μ`
and measurable `ρ : X → [0, 1]`, `rejectionWeightedMeasure μ ρ` is invariant under
`rejectionSubKernel Q ρ`. -/
theorem invariant_rejectionSubKernel_rejectionWeightedMeasure {Q : Kernel X X} [IsMarkovKernel Q]
    {μ : Measure X} [IsFiniteMeasure μ] (hQ : Q.Invariant μ) {ρ : X → ℝ} (hρ : Measurable ρ)
    (hIcc : ∀ x, ρ x ∈ Icc 0 1) :
    (rejectionSubKernel Q ρ).Invariant (rejectionWeightedMeasure μ ρ) :=
  kernel_invariant_smul (invariant_rejectionSubKernel_withDensity hQ hρ hIcc) _

/-- When `Q` is a Markov kernel with invariant measure `μ`, `ρ : X → [0, 1]` is measurable, and
`0 < ∫ x, ρ x ∂μ`, `rejectionWeightedMeasure μ ρ` is an invariant probability measure for
`rejectionSubKernel Q ρ`. -/
theorem isProbabilityMeasure_and_invariant_rejectionWeightedMeasure {Q : Kernel X X}
    [IsMarkovKernel Q] {μ : Measure X} [IsFiniteMeasure μ] (hQ : Q.Invariant μ) {ρ : X → ℝ}
    (hρ : Measurable ρ) (hIcc : ∀ x, ρ x ∈ Icc 0 1) (hpos : 0 < ∫ x, ρ x ∂μ) :
    IsProbabilityMeasure (rejectionWeightedMeasure μ ρ) ∧
      (rejectionSubKernel Q ρ).Invariant (rejectionWeightedMeasure μ ρ) :=
  ⟨isProbabilityMeasure_rejectionWeightedMeasure hρ hpos,
    invariant_rejectionSubKernel_rejectionWeightedMeasure hQ hρ hIcc⟩

/-- For an independent-proposal kernel `Kernel.const X μ` with `[IsProbabilityMeasure μ]` and
measurable `ρ : X → [0, 1]`, every slice of `rejectionSubKernel` equals
`rejectionWeightedMeasure μ ρ`. -/
theorem rejectionSubKernel_const_apply (μ : Measure X) [IsProbabilityMeasure μ] {ρ : X → ℝ}
    (hρ : Measurable ρ) (hIcc : ∀ x, ρ x ∈ Icc 0 1) (x : X) :
    rejectionSubKernel (Kernel.const X μ) ρ x = rejectionWeightedMeasure μ ρ := by
  let ν_acc := μ.withDensity (fun y ↦ ENNReal.ofReal (ρ y))
  let p : ℝ≥0∞ := ∫⁻ y, ENNReal.ofReal (ρ y) ∂μ; let q : ℝ≥0∞ := ∫⁻ y, ENNReal.ofReal (1 - ρ y) ∂μ
  have hm_acc : Measurable fun y ↦ ENNReal.ofReal (ρ y) := ENNReal.measurable_ofReal.comp hρ
  have hk : ∀ (k : ℕ) (z : X) {A : Set X}, MeasurableSet A →
      (rejectionAcceptKernel (Kernel.const X μ) ρ ∘ₖ
        (rejectionRejectKernel (Kernel.const X μ) ρ ^ k)) z A = q ^ k * ν_acc A := by
    intro k; induction k with
    | zero =>
      intro z A _; rw [pow_zero, Kernel.one_def, Kernel.comp_id,
        rejectionAcceptKernel_apply_of_le_one _ hρ (fun y ↦ (hIcc y).2) z, Kernel.const_apply,
        pow_zero, one_mul]
    | succ k ih =>
      intro z A hA; rw [pow_succ (rejectionRejectKernel (Kernel.const X μ) ρ) k]
      change ((rejectionAcceptKernel (Kernel.const X μ) ρ ∘ₖ
        ((rejectionRejectKernel (Kernel.const X μ) ρ ^ k) ∘ₖ
          rejectionRejectKernel (Kernel.const X μ) ρ)) z) A = _
      rw [← Kernel.comp_assoc, Kernel.comp_apply' _ _ z hA, lintegral_congr fun y ↦ ih y hA,
        lintegral_const, rejectionRejectKernel_apply_of_mem_Icc _ hρ hIcc z, Kernel.const_apply,
        withDensity_apply _ .univ, Measure.restrict_univ, pow_succ]; ring
  have hpq : p + q = 1 := by
    change (∫⁻ y, ENNReal.ofReal (ρ y) ∂μ) + ∫⁻ y, ENNReal.ofReal (1 - ρ y) ∂μ = 1
    rw [← lintegral_add_left hm_acc]
    have hpt : (fun y ↦ ENNReal.ofReal (ρ y) + ENNReal.ofReal (1 - ρ y)) = fun _ ↦ (1 : ℝ≥0∞) :=
      funext fun y ↦ by rw [← ENNReal.ofReal_add (hIcc y).1 (sub_nonneg.mpr (hIcc y).2),
        add_sub_cancel, ENNReal.ofReal_one]
    rw [hpt, lintegral_const, measure_univ, one_mul]
  have hp_le : p ≤ 1 := hpq ▸ le_add_right le_rfl
  have h1_sub_q : 1 - q = p := by
    have hq_eq : q = 1 - p :=
      ENNReal.eq_sub_of_add_eq (ne_top_of_le_ne_top ENNReal.one_ne_top hp_le) (add_comm p q ▸ hpq)
    rw [hq_eq]; exact ENNReal.sub_sub_cancel ENNReal.one_ne_top hp_le
  ext A hA; rw [rejectionSubKernel_def, Kernel.sum_apply' _ x hA]; simp_rw [hk _ x hA]
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric, h1_sub_q,
    rejectionWeightedMeasure_apply μ ρ hA, withDensity_apply _ hA]

end RejectionWeightedMeasure

/-! ### Application to Markov and Independent Rejection Sampling -/

section RejectionSamplingApplication

variable {X : Type*} [MeasurableSpace X]

/-- Canonical `[0, 1]`-valued rejection-sampling acceptance probability
`ρ(x) = min(1, (dπ / dπ₀)(x) / M)` for target `π`, instrumental measure `π₀`, and envelope `M`. -/
@[expose] noncomputable def rejectionRatioProb (π π₀ : Measure X) (M : ℝ) (x : X) : ℝ :=
  min 1 ((π.rnDeriv π₀ x).toReal / M)

theorem rejectionRatioProb_def (π π₀ : Measure X) (M : ℝ) (x : X) :
    rejectionRatioProb π π₀ M x = min 1 ((π.rnDeriv π₀ x).toReal / M) := rfl

@[simp, grind =] theorem rejectionRatioProb_apply (π π₀ : Measure X) (M : ℝ) (x : X) :
    rejectionRatioProb π π₀ M x = min 1 ((π.rnDeriv π₀ x).toReal / M) := rfl

/-- Measurability of `rejectionRatioProb π π₀ M`. -/
theorem measurable_rejectionRatioProb (π π₀ : Measure X) (M : ℝ) :
    Measurable (rejectionRatioProb π π₀ M) :=
  measurable_const.min ((π.measurable_rnDeriv π₀).ennreal_toReal.div_const M)

/-- Whenever `0 ≤ M`, `rejectionRatioProb π π₀ M` takes values in `Set.Icc 0 1`. -/
theorem rejectionRatioProb_mem_Icc (π π₀ : Measure X) {M : ℝ} (hM : 0 ≤ M) (x : X) :
    rejectionRatioProb π π₀ M x ∈ Icc 0 1 :=
  ⟨le_min zero_le_one (div_nonneg ENNReal.toReal_nonneg hM), min_le_left 1 _⟩

private theorem absolutelyContinuous_of_le_smul {π π₀ : Measure X} {c : ℝ≥0∞}
    (hdom : π ≤ c • π₀) : π ≪ π₀ :=
  Measure.AbsolutelyContinuous.mk fun s _ hs ↦
    nonpos_iff_eq_zero.mp ((hdom s).trans_eq (by simp [hs]))

/-- Under `0 < M` and `π ≤ ENNReal.ofReal M • π₀`, `rejectionRatioProb π π₀ M` agrees `π₀`-almost
everywhere with `x ↦ M⁻¹ * (π.rnDeriv π₀ x).toReal`. -/
theorem rejectionRatioProb_ae_eq {π π₀ : Measure X} [SigmaFinite π] [SigmaFinite π₀] {M : ℝ}
    (hM : 0 < M) (hdom : π ≤ ENNReal.ofReal M • π₀) :
    rejectionRatioProb π π₀ M =ᵐ[π₀] fun x ↦ M⁻¹ * (π.rnDeriv π₀ x).toReal := by
  have hrn_le : π.rnDeriv π₀ ≤ᵐ[π₀] fun _ ↦ ENNReal.ofReal M :=
    ae_le_of_forall_setLIntegral_le_of_sigmaFinite (π.measurable_rnDeriv π₀) fun s _ _ ↦ by
      simpa [MeasureTheory.setLIntegral_const, mul_comm] using
        (Measure.setLIntegral_rnDeriv_le s).trans (hdom s)
  filter_upwards [hrn_le, π.rnDeriv_ne_top π₀] with x hx htop
  rw [rejectionRatioProb_apply]
  have hx_real : (π.rnDeriv π₀ x).toReal ≤ M :=
    ((ENNReal.toReal_le_toReal htop ENNReal.ofReal_ne_top).mpr hx).trans_eq
      (ENNReal.toReal_ofReal hM.le)
  rw [min_eq_right ((div_le_one hM).mpr hx_real), div_eq_inv_mul]

private theorem withDensity_eq_smul_of_ae_eq_rnDeriv {π π₀ : Measure X} [SigmaFinite π]
    [SigmaFinite π₀] {M : ℝ} (hM : 0 < M) (hdom : π ≤ ENNReal.ofReal M • π₀) {ρ : X → ℝ}
    (hρ_ae : ρ =ᵐ[π₀] fun x ↦ M⁻¹ * (π.rnDeriv π₀ x).toReal) :
    π₀.withDensity (fun x ↦ ENNReal.ofReal (ρ x)) = (ENNReal.ofReal M)⁻¹ • π := by
  have hae_enn : (fun x ↦ ENNReal.ofReal (ρ x)) =ᵐ[π₀]
      fun x ↦ (ENNReal.ofReal M)⁻¹ * π.rnDeriv π₀ x := by
    filter_upwards [hρ_ae, π.rnDeriv_ne_top π₀] with x hx htop
    rw [hx, ENNReal.ofReal_mul (inv_nonneg.mpr hM.le), ENNReal.ofReal_inv_of_pos hM,
      ENNReal.ofReal_toReal htop]
  rw [withDensity_congr_ae hae_enn]
  conv_rhs => rw [← Measure.withDensity_rnDeriv_eq π π₀ (absolutelyContinuous_of_le_smul hdom)]
  ext s hs; rw [withDensity_apply _ hs, smul_apply, withDensity_apply _ hs, smul_eq_mul,
    lintegral_const_mul _ (π.measurable_rnDeriv π₀)]

/-- Markov rejection-sampling theorem: if `Q` is `π₀`-invariant, `0 < M`,
`π ≤ ENNReal.ofReal M • π₀`, and `ρ : X → [0, 1]` is measurable with
`ρ =ᵐ[π₀] fun x ↦ M⁻¹ * (π.rnDeriv π₀ x).toReal`, then `rejectionSubKernel Q ρ` is `π`-invariant. -/
theorem invariant_rejectionSubKernel_of_ae_eq_rnDeriv {π π₀ : Measure X} [IsProbabilityMeasure π]
    [IsProbabilityMeasure π₀] {Q : Kernel X X} [IsMarkovKernel Q] (hQ : Q.Invariant π₀) {M : ℝ}
    (hM : 0 < M) (hdom : π ≤ ENNReal.ofReal M • π₀) {ρ : X → ℝ} (hρ : Measurable ρ)
    (hIcc : ∀ x, ρ x ∈ Icc 0 1) (hρ_ae : ρ =ᵐ[π₀] fun x ↦ M⁻¹ * (π.rnDeriv π₀ x).toReal) :
    (rejectionSubKernel Q ρ).Invariant π := by
  have hinv := invariant_rejectionSubKernel_withDensity hQ hρ hIcc
  rw [withDensity_eq_smul_of_ae_eq_rnDeriv hM hdom hρ_ae] at hinv
  have hscaled := kernel_invariant_smul hinv (ENNReal.ofReal M)
  rwa [smul_smul, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hM).ne' ENNReal.ofReal_ne_top,
    one_smul] at hscaled

/-- Markov rejection-sampling theorem specialized to `ρ = rejectionRatioProb π π₀ M`. -/
theorem invariant_rejectionSubKernel_rejectionRatioProb {π π₀ : Measure X}
    [IsProbabilityMeasure π] [IsProbabilityMeasure π₀] {Q : Kernel X X} [IsMarkovKernel Q]
    (hQ : Q.Invariant π₀) {M : ℝ} (hM : 0 < M) (hdom : π ≤ ENNReal.ofReal M • π₀) :
    (rejectionSubKernel Q (rejectionRatioProb π π₀ M)).Invariant π :=
  invariant_rejectionSubKernel_of_ae_eq_rnDeriv hQ hM hdom
    (measurable_rejectionRatioProb π π₀ M) (rejectionRatioProb_mem_Icc π π₀ hM.le)
    (rejectionRatioProb_ae_eq hM hdom)

/-- Classical independent rejection sampling as a special case `Q = Kernel.const X π₀`: under
`0 < M`, `π ≤ ENNReal.ofReal M • π₀`, and `ρ =ᵐ[π₀] fun x ↦ M⁻¹ * (π.rnDeriv π₀ x).toReal`,
every slice of `rejectionSubKernel (Kernel.const X π₀) ρ` equals `π`. -/
theorem rejectionSubKernel_const_of_ae_eq_rnDeriv {π π₀ : Measure X} [IsProbabilityMeasure π]
    [IsProbabilityMeasure π₀] {M : ℝ} (hM : 0 < M) (hdom : π ≤ ENNReal.ofReal M • π₀)
    {ρ : X → ℝ} (hρ : Measurable ρ) (hIcc : ∀ x, ρ x ∈ Icc 0 1)
    (hρ_ae : ρ =ᵐ[π₀] fun x ↦ M⁻¹ * (π.rnDeriv π₀ x).toReal) (x : X) :
    rejectionSubKernel (Kernel.const X π₀) ρ x = π := by
  rw [rejectionSubKernel_const_apply π₀ hρ hIcc x, rejectionWeightedMeasure_def,
    withDensity_eq_smul_of_ae_eq_rnDeriv hM hdom hρ_ae]
  have hZ : ∫⁻ y, ENNReal.ofReal (ρ y) ∂π₀ = (ENNReal.ofReal M)⁻¹ := by
    simpa [withDensity_apply _ .univ] using congrArg (fun ν : Measure X ↦ ν univ)
      (withDensity_eq_smul_of_ae_eq_rnDeriv hM hdom hρ_ae)
  rw [hZ, smul_smul, inv_inv,
    ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hM).ne' ENNReal.ofReal_ne_top, one_smul]

/-- Classical independent rejection sampling for `ρ = rejectionRatioProb π π₀ M`. -/
theorem rejectionSubKernel_const_rejectionRatioProb {π π₀ : Measure X} [IsProbabilityMeasure π]
    [IsProbabilityMeasure π₀] {M : ℝ} (hM : 0 < M) (hdom : π ≤ ENNReal.ofReal M • π₀) (x : X) :
    rejectionSubKernel (Kernel.const X π₀) (rejectionRatioProb π π₀ M) x = π :=
  rejectionSubKernel_const_of_ae_eq_rnDeriv hM hdom
    (measurable_rejectionRatioProb π π₀ M) (rejectionRatioProb_mem_Icc π π₀ hM.le)
    (rejectionRatioProb_ae_eq hM hdom) x

end RejectionSamplingApplication

/-! ### `[Nontrivial]` Witnesses for Sub-Markovianity, Markovianity, and Invariance -/

section Witnesses

/-- Concrete `[Nontrivial]` witness on `Bool` showing that `rejectionSubKernel` can be nonzero and
strictly sub-Markovian (`IsSubMarkovKernel` holds while `IsMarkovKernel` fails). -/
theorem exists_strictSubMarkov_rejectionSubKernel_bool :
    ∃ (Q : Kernel Bool Bool) (ρ : Bool → ℝ),
      IsMarkovKernel Q ∧ Measurable ρ ∧ (∀ b, ρ b ∈ Icc 0 1) ∧
        IsSubMarkovKernel (rejectionSubKernel Q ρ) ∧ rejectionSubKernel Q ρ ≠ 0 ∧
        ¬ IsMarkovKernel (rejectionSubKernel Q ρ) := by
  let ρ : Bool → ℝ := fun b ↦ if b then 1 else 0
  have hρ : Measurable ρ := measurable_of_countable ρ
  have hIcc : ∀ b, ρ b ∈ Icc 0 1 := by rintro (_ | _) <;> simp [ρ]
  refine ⟨Kernel.id, ρ, inferInstance, hρ, hIcc, inferInstance, ?_, ?_⟩
  · intro hzero
    have htrue : (0 : ℝ≥0∞) < rejectionSubKernel (Kernel.id : Kernel Bool Bool) ρ true univ := by
      have h1 := setLIntegral_le_rejectionSubKernel_apply Kernel.id hρ
        (fun b ↦ (hIcc b).2) true univ
      rw [Measure.restrict_univ, Kernel.id_apply, lintegral_dirac] at h1
      exact lt_of_lt_of_le zero_lt_one (by simpa [ρ] using h1)
    rw [hzero] at htrue; simp at htrue
  · intro hM
    have hR_false : rejectionRejectKernel (Kernel.id : Kernel Bool Bool) ρ false =
        Measure.dirac false := by
      rw [rejectionRejectKernel_apply_of_mem_Icc _ hρ hIcc false, Kernel.id_apply]
      ext s hs; rw [withDensity_apply _ hs]
      classical
      rw [setLIntegral_dirac]; by_cases hfs : false ∈ s <;> simp [hfs, ρ]
    have hA_false : rejectionAcceptKernel (Kernel.id : Kernel Bool Bool) ρ false = 0 := by
      rw [rejectionAcceptKernel_apply_of_le_one _ hρ (fun b ↦ (hIcc b).2) false, Kernel.id_apply]
      ext s hs; rw [withDensity_apply _ hs]
      classical
      rw [setLIntegral_dirac]; simp [ρ]
    have hk_false : ∀ k : ℕ, (rejectionRejectKernel (Kernel.id : Kernel Bool Bool) ρ ^ k) false =
        Measure.dirac false := fun k ↦ by
      induction k with
      | zero => simp [Kernel.one_def, Kernel.id_apply]
      | succ k ih =>
        rw [pow_succ']
        change (rejectionRejectKernel Kernel.id ρ ∘ₖ
          (rejectionRejectKernel Kernel.id ρ ^ k)) false = _
        rw [Kernel.comp_apply, ih, Measure.dirac_bind (Kernel.measurable _), hR_false]
    have hfalse : rejectionSubKernel (Kernel.id : Kernel Bool Bool) ρ false univ = 0 := by
      rw [rejectionSubKernel_def, Kernel.sum_apply' _ false .univ]
      have h0 : ∀ k : ℕ, (rejectionAcceptKernel (Kernel.id : Kernel Bool Bool) ρ ∘ₖ
          (rejectionRejectKernel (Kernel.id : Kernel Bool Bool) ρ ^ k)) false univ = 0 := fun k ↦ by
        rw [Kernel.comp_apply, hk_false k, Measure.dirac_bind (Kernel.measurable _), hA_false,
          FunLike.coe_zero, Pi.zero_apply]
      simp_rw [h0]; simp
    have h1 := (hM.isProbabilityMeasure false).measure_univ
    rw [hfalse] at h1; exact zero_ne_one h1

/-- Concrete `[Nontrivial]` negative witness on `Bool` refuting `IsSubMarkovKernel`. -/
theorem exists_not_isSubMarkovKernel_bool : ∃ κ : Kernel Bool Bool, ¬ IsSubMarkovKernel κ :=
  ⟨Kernel.const Bool ((2 : ℝ≥0∞) • Measure.dirac true),
    by rw [isSubMarkovKernel_iff, not_forall]; exact ⟨true, by simp⟩⟩

/-- Concrete `[Nontrivial]` non-independent Markov chain witness on `Bool` (`Bool.not` flip chain)
where `rejectionSubKernel` is a Markov kernel shifting the invariant distribution. -/
theorem exists_markov_and_invariant_rejectionSubKernel_bool :
    ∃ (Q : Kernel Bool Bool) (μ : Measure Bool) (ρ : Bool → ℝ),
      IsMarkovKernel Q ∧ IsProbabilityMeasure μ ∧ Q.Invariant μ ∧
      Measurable ρ ∧ (∀ b, ρ b ∈ Icc 0 1) ∧ IsMarkovKernel (rejectionSubKernel Q ρ) ∧
      IsProbabilityMeasure (rejectionWeightedMeasure μ ρ) ∧
      (rejectionSubKernel Q ρ).Invariant (rejectionWeightedMeasure μ ρ) ∧
      rejectionWeightedMeasure μ ρ ≠ μ := by
  let Q : Kernel Bool Bool := Kernel.deterministic Bool.not (measurable_of_countable Bool.not)
  let μ : Measure Bool := (2⁻¹ : ℝ≥0∞) • Measure.dirac false + (2⁻¹ : ℝ≥0∞) • Measure.dirac true
  let ρ : Bool → ℝ := fun b ↦ if b then 1 else (1 / 2 : ℝ)
  have hμ_prob : IsProbabilityMeasure μ := ⟨by simp [μ, ENNReal.inv_two_add_inv_two]⟩
  have hQ_inv : Q.Invariant μ := by
    ext s hs; rw [Measure.bind_apply hs Q.aemeasurable]
    simp only [μ, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac,
      Q, Kernel.deterministic_apply, Bool.not_false, Bool.not_true, add_apply, smul_apply,
      smul_eq_mul]; exact add_comm _ _
  have hρ : Measurable ρ := measurable_of_countable ρ
  have hlo : ∀ b, (1 / 2 : ℝ) ≤ ρ b := by rintro (_ | _) <;> norm_num [ρ]
  have hhi : ∀ b, ρ b ≤ 1 := by rintro (_ | _) <;> norm_num [ρ]
  have hIcc : ∀ b, ρ b ∈ Icc 0 1 := fun b ↦ ⟨by linarith [hlo b], hhi b⟩
  have hint_ρ : Integrable ρ μ := Integrable.of_finite
  have hint_val : ∫ b, ρ b ∂μ = 3 / 4 := by
    rw [integral_fintype hint_ρ]; simp [μ, measureReal_def, ρ]; norm_num
  have hpos : 0 < ∫ b, ρ b ∂μ := by rw [hint_val]; norm_num
  refine ⟨Q, μ, ρ, inferInstance, hμ_prob, hQ_inv, hρ, hIcc,
    isMarkovKernel_rejectionSubKernel_of_forall_le Q hρ (by norm_num) hlo hhi,
    isProbabilityMeasure_rejectionWeightedMeasure hρ hpos,
    invariant_rejectionSubKernel_rejectionWeightedMeasure hQ_inv hρ hIcc, ?_⟩
  intro heq; have hval := congrArg (fun ν : Measure Bool ↦ ν.real {true}) heq
  rw [rejectionWeightedMeasure_real_apply_of_nonneg (fun b ↦ (hIcc b).1) hint_ρ
    (measurableSet_singleton true), hint_val] at hval
  have hnum : ∫ b in ({true} : Set Bool), ρ b ∂μ = 1 / 2 := by
    rw [integral_singleton]; simp [μ, measureReal_def, ρ]
  have hmu_true : μ.real {true} = 1 / 2 := by simp [μ, measureReal_def]
  rw [hnum, hmu_true] at hval; norm_num at hval

/-- Continuum `[Nontrivial]` witness on `ℝ` using `TauCeti.Probability.uniformMeasure 0 1` and
`ρ(x) = x` on `[0, 1]`, demonstrating `IsMarkovKernel` and stationarity even when `inf ρ = 0`. -/
theorem exists_markov_and_invariant_rejectionSubKernel_real :
    ∃ (Q : Kernel ℝ ℝ) (μ : Measure ℝ) (ρ : ℝ → ℝ),
      IsMarkovKernel Q ∧ IsProbabilityMeasure μ ∧ Q.Invariant μ ∧
      Measurable ρ ∧ (∀ x, ρ x ∈ Icc 0 1) ∧ IsMarkovKernel (rejectionSubKernel Q ρ) ∧
      IsProbabilityMeasure (rejectionWeightedMeasure μ ρ) ∧
      (rejectionSubKernel Q ρ).Invariant (rejectionWeightedMeasure μ ρ) := by
  let μ : Measure ℝ := TauCeti.Probability.uniformMeasure 0 1
  let Q : Kernel ℝ ℝ := Kernel.const ℝ μ; let ρ : ℝ → ℝ := (Icc (0 : ℝ) 1).indicator id
  have hQ_inv : Q.Invariant μ := by ext s hs; simp [Q]
  have hρ : Measurable ρ := measurable_id.indicator measurableSet_Icc
  have hIcc : ∀ x, ρ x ∈ Icc 0 1 := fun x ↦ by by_cases hx : x ∈ Icc (0 : ℝ) 1 <;> simp [ρ, hx]
  have hpos : 0 < ∫ x, ρ x ∂μ := by
    have hae : ρ =ᵐ[μ] id := by
      filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure (a := 0) (b := 1)] with x hx
      exact indicator_of_mem (Ioc_subset_Icc_self hx) id
    rw [integral_congr_ae hae]; dsimp only [id]
    rw [TauCeti.Probability.integral_id_uniformMeasure zero_lt_one]; norm_num
  have hprob_w := isProbabilityMeasure_rejectionWeightedMeasure hρ hpos
  have hmarkov_S : IsMarkovKernel (rejectionSubKernel Q ρ) :=
    ⟨fun x ↦ by rw [rejectionSubKernel_const_apply μ hρ hIcc x]; exact hprob_w⟩
  exact ⟨Q, μ, ρ, inferInstance, inferInstance, hQ_inv, hρ, hIcc, hmarkov_S, hprob_w,
    invariant_rejectionSubKernel_rejectionWeightedMeasure hQ_inv hρ hIcc⟩

end Witnesses

end Papers.arxiv_2207_08271
