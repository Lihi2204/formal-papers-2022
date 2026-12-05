module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongwu Liu, Kyeong Jin Kim, Theodoros A.
   Tsiftsis, Bruno Clerckx, Kyung Sup Kwak, and H. Vincent Poor, "Cognitive Radio-Inspired
   Rate-Splitting Multiple Access for Semi-Grant-Free Transmissions", arXiv:2208.07155 (v1),
   https://arxiv.org/abs/2208.07155. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Exponential
public import Papers.arxiv_2208_07155.NonOutageZone
public import TauCeti.Probability.Distributions.Exponential.Basic
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Independence.Basic
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Modulus

/-!
# Rayleigh Channel Law and Finite-Sample Order-Statistic Probabilities (`arXiv:2208.07155v1`)

This module formalizes the stochastic Rayleigh fading channel law and exact finite-sample i.i.d.
order-statistic interval probabilities used in Section II-A, Section III, and Appendix A of
Hongwu Liu, Kyeong Jin Kim, Theodoros A. Tsiftsis, Bruno Clerckx, Kyung Sup Kwak, and H. Vincent
Poor, *"Cognitive Radio-Inspired Rate-Splitting Multiple Access for Semi-Grant-Free Transmissions"*
(`arXiv:2208.07155v1`).

## Main declarations
* `hasLaw_gbuChannelGain`, `hasLaw_gfuChannelGain`, `iIndepFun_gfuChannelGain`,
  `indepFun_gbu_gfuChannelGains`, `hasLaw_prod_gbu_gfuChannelGains` — extraction of mutually
  independent unit-rate exponential channel power gains `|h_0|^2` and `|h_{\tilde k}|^2` from
  `TauCeti.Probability.properComplexGaussianMeasure 0 1`.
* `caseIIIntervalEvent` — the Case II order-statistic interval event (`|h_k|^2 < a < |h_{k+1}|^2`
  and `|h_K|^2 < b`, with `a < |h_1|^2` and `|h_K|^2 < b` when `k = 0`).
* `measureReal_orderedChannelGain_last_lt_iid`, `measureReal_caseIIIntervalEvent_iid`,
  `measureReal_orderedChannelGain_last_lt_exp`, `measureReal_caseIIIntervalEvent_exp` — exact
  finite-sample i.i.d. order-statistic probabilities via combinatorial `Finset` partitioning and
  `TauCeti.orderStatistic`.

## Source correspondence
* `SGF_NOMA_RS_v4.2_-_Arxiv.tex` §II-A (`eq:h_order`), §III, and Appendix A (`ap:S_0`, `ap:S_k_0`,
  `ap:S_K11`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ComplexOrder Topology

namespace Papers.arxiv_2208_07155

section ChannelLaw

private def boolPairIdx {ι : Type*} (i : ι) (b : Bool) : ι ⊕ ι :=
  if b then Sum.inr i else Sum.inl i

private def splitComplexCLE (ι : Type*) [Fintype ι] :
    EuclideanSpace ℝ (ι ⊕ ι) ≃L[ℝ] (ι → Bool → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x i b ↦ x (boolPairIdx i b)
      invFun := fun y ↦ WithLp.toLp 2 (Sum.elim (fun i ↦ y i false) (fun i ↦ y i true))
      left_inv := by
        intro x
        ext k
        cases k with
        | inl i => rfl
        | inr i => rfl
      right_inv := by
        intro y
        ext i b
        cases b <;> rfl
      map_add' := by
        intro x y
        ext i b
        rfl
      map_smul' := by
        intro r x
        ext i b
        rfl }

private lemma iIndepFun_of_properComplexGaussian_one {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → ι → ℂ}
    (hZ : HasLaw Z (TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix ι ι ℂ)) P) :
    iIndepFun (fun i ω ↦ Z ω i) P := by
  have hS : (TauCeti.Probability.complexGaussianRealCovariance (1 : Matrix ι ι ℂ)).PosSemidef := by
    rw [TauCeti.Probability.posSemidef_complexGaussianRealCovariance_iff]
    exact Matrix.PosSemidef.one
  have hreal := hZ.complexToRealEuclidean_properComplexGaussianMeasure
  have hg : HasGaussianLaw (fun ω ↦ TauCeti.complexToRealEuclidean ι (Z ω)) P :=
    hreal.hasGaussianLaw
  have hg_bool : HasGaussianLaw
      (fun ω i b ↦ (TauCeti.complexToRealEuclidean ι (Z ω)) (boolPairIdx i b)) P :=
    hg.map_equiv_fun (splitComplexCLE ι)
  have hcov : ∀ i j : ι, i ≠ j → ∀ b₁ b₂ : Bool,
      cov[fun ω ↦ (TauCeti.complexToRealEuclidean ι (Z ω)) (boolPairIdx i b₁),
        fun ω ↦ (TauCeti.complexToRealEuclidean ι (Z ω)) (boolPairIdx j b₂); P] = 0 := by
    intro i j hij b₁ b₂
    have hcomp := hreal.covariance_fun_comp
      (f := fun x : EuclideanSpace ℝ (ι ⊕ ι) ↦ x (boolPairIdx i b₁))
      (g := fun x : EuclideanSpace ℝ (ι ⊕ ι) ↦ x (boolPairIdx j b₂))
      (by fun_prop) (by fun_prop)
    rw [hcomp, covariance_eval_multivariateGaussian hS]
    cases b₁ <;> cases b₂ <;>
      simp [boolPairIdx, TauCeti.Probability.complexGaussianRealCovariance_inl_inl,
        TauCeti.Probability.complexGaussianRealCovariance_inl_inr,
        TauCeti.Probability.complexGaussianRealCovariance_inr_inl,
        TauCeti.Probability.complexGaussianRealCovariance_inr_inr, hij]
  have hind_bool : iIndepFun
      (fun i ω b ↦ (TauCeti.complexToRealEuclidean ι (Z ω)) (boolPairIdx i b)) P :=
    hg_bool.iIndepFun_of_covariance_eval hcov
  have hrec : ∀ i : ι, (fun ω ↦ Z ω i) =
      (fun v : Bool → ℝ ↦ (v false : ℂ) + (v true : ℂ) * Complex.I) ∘
        (fun ω b ↦ (TauCeti.complexToRealEuclidean ι (Z ω)) (boolPairIdx i b)) := by
    intro i
    funext ω
    simp [boolPairIdx, TauCeti.complexToRealEuclidean_apply, Complex.re_add_im]
  have hmeas : ∀ i : ι,
      Measurable (fun v : Bool → ℝ ↦ (v false : ℂ) + (v true : ℂ) * Complex.I) := by
    intro i
    fun_prop
  convert hind_bool.comp _ hmeas with i ω
  exact congrFun (hrec i) ω

/-- From joint standard circularly symmetric complex Gaussian channel coefficients `(h_0, hGFU)`
with law `properComplexGaussianMeasure 0 1`, the GBU channel power gain `‖h_0‖^2` has unit-rate
exponential law `expMeasure 1`. -/
theorem hasLaw_gbuChannelGain {K : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {h₀ : Ω → ℂ} {hGFU : Ω → Fin K → ℂ}
    (hh : HasLaw (fun ω ↦ Option.elim' (h₀ ω) (hGFU ω))
      (TauCeti.Probability.properComplexGaussianMeasure 0
        (1 : Matrix (Option (Fin K)) (Option (Fin K)) ℂ)) P) :
    HasLaw (fun ω ↦ ‖h₀ ω‖ ^ 2) (expMeasure 1) P := by
  have hnorm := hh.norm_sq_sub_eval_properComplexGaussianMeasure Matrix.PosSemidef.one none
  simpa using hnorm

/-- From joint standard circularly symmetric complex Gaussian channel coefficients `(h_0, hGFU)`
with law `properComplexGaussianMeasure 0 1`, each GFU channel power gain `‖hGFU i‖^2` has
unit-rate exponential law `expMeasure 1`. -/
theorem hasLaw_gfuChannelGain {K : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {h₀ : Ω → ℂ} {hGFU : Ω → Fin K → ℂ}
    (hh : HasLaw (fun ω ↦ Option.elim' (h₀ ω) (hGFU ω))
      (TauCeti.Probability.properComplexGaussianMeasure 0
        (1 : Matrix (Option (Fin K)) (Option (Fin K)) ℂ)) P) (i : Fin K) :
    HasLaw (fun ω ↦ ‖hGFU ω i‖ ^ 2) (expMeasure 1) P := by
  have hnorm := hh.norm_sq_sub_eval_properComplexGaussianMeasure Matrix.PosSemidef.one (some i)
  simpa using hnorm

/-- The `K` GFU channel power gains `‖hGFU i‖^2` are mutually independent. -/
theorem iIndepFun_gfuChannelGain {K : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {h₀ : Ω → ℂ} {hGFU : Ω → Fin K → ℂ}
    (hh : HasLaw (fun ω ↦ Option.elim' (h₀ ω) (hGFU ω))
      (TauCeti.Probability.properComplexGaussianMeasure 0
        (1 : Matrix (Option (Fin K)) (Option (Fin K)) ℂ)) P) :
    iIndepFun (fun i ω ↦ ‖hGFU ω i‖ ^ 2) P := by
  have hind := iIndepFun_of_properComplexGaussian_one hh
  have hind_norm : iIndepFun (fun idx ω ↦ ‖Option.elim' (h₀ ω) (hGFU ω) idx‖ ^ 2) P :=
    hind.comp (fun _ z ↦ ‖z‖ ^ 2) (fun _ ↦ by fun_prop)
  exact hind_norm.precomp (Option.some_injective (Fin K))

/-- The GBU channel power gain `‖h_0‖^2` is independent of the tuple of `K` GFU channel power
gains `i ↦ ‖hGFU i‖^2`. -/
theorem indepFun_gbu_gfuChannelGains {K : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {h₀ : Ω → ℂ} {hGFU : Ω → Fin K → ℂ}
    (hh : HasLaw (fun ω ↦ Option.elim' (h₀ ω) (hGFU ω))
      (TauCeti.Probability.properComplexGaussianMeasure 0
        (1 : Matrix (Option (Fin K)) (Option (Fin K)) ℂ)) P) :
    IndepFun (fun ω ↦ ‖h₀ ω‖ ^ 2) (fun ω i ↦ ‖hGFU ω i‖ ^ 2) P := by
  have hind := iIndepFun_of_properComplexGaussian_one hh
  have hind_norm : iIndepFun (fun idx ω ↦ ‖Option.elim' (h₀ ω) (hGFU ω) idx‖ ^ 2) P :=
    hind.comp (fun _ z ↦ ‖z‖ ^ 2) (fun _ ↦ by fun_prop)
  have haemeas : ∀ idx : Option (Fin K),
      AEMeasurable (fun ω ↦ ‖Option.elim' (h₀ ω) (hGFU ω) idx‖ ^ 2) P := by
    intro idx
    simpa using
      (hh.norm_sq_sub_eval_properComplexGaussianMeasure Matrix.PosSemidef.one idx).aemeasurable
  let S₀ : Finset (Option (Fin K)) := {none}
  let S₁ : Finset (Option (Fin K)) := Finset.univ.image some
  have hdisj : Disjoint S₀ S₁ := by
    rw [Finset.disjoint_left]
    intro x hx₀ hx₁
    rw [Finset.mem_singleton] at hx₀
    rw [Finset.mem_image] at hx₁
    obtain ⟨i, _, hi⟩ := hx₁
    exact Option.some_ne_none i (hi.trans hx₀)
  have hind_sets := hind_norm.indepFun_finset₀ S₀ S₁ hdisj haemeas
  let φ : (S₀ → ℝ) → ℝ := fun f ↦ f ⟨none, Finset.mem_singleton_self none⟩
  let ψ : (S₁ → ℝ) → (Fin K → ℝ) :=
    fun f i ↦ f ⟨some i, Finset.mem_image_of_mem some (Finset.mem_univ i)⟩
  have hφ : Measurable φ := measurable_pi_apply _
  have hψ : Measurable ψ := Measurable.of_eval (fun i ↦ measurable_pi_apply _)
  exact hind_sets.comp hφ hψ

/-- Joint law of the GBU channel power gain and the `K`-tuple of GFU channel power gains:
the product of `expMeasure 1` with `Measure.pi (fun _ : Fin K ↦ expMeasure 1)`. -/
theorem hasLaw_prod_gbu_gfuChannelGains {K : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {h₀ : Ω → ℂ} {hGFU : Ω → Fin K → ℂ}
    (hh : HasLaw (fun ω ↦ Option.elim' (h₀ ω) (hGFU ω))
      (TauCeti.Probability.properComplexGaussianMeasure 0
        (1 : Matrix (Option (Fin K)) (Option (Fin K)) ℂ)) P) :
    HasLaw (fun ω ↦ (‖h₀ ω‖ ^ 2, fun i ↦ ‖hGFU ω i‖ ^ 2))
      ((expMeasure 1).prod (Measure.pi (fun _ : Fin K ↦ expMeasure 1))) P := by
  have hbu := hasLaw_gbuChannelGain hh
  have hgfu := (iIndepFun_gfuChannelGain hh).hasLaw_pi (hasLaw_gfuChannelGain hh)
  have hind := indepFun_gbu_gfuChannelGains hh
  have := hh.isProbabilityMeasure
  exact (indepFun_iff_hasLaw_prodMk_prod hbu hgfu).mp hind

end ChannelLaw

section OrderStatisticProbabilities

/-- The Case II order-statistic interval event on channel gains `g : Fin K → ℝ` for index
`k : Fin K` and thresholds `a, b`:
- for `k = 0`: `a < |h_1|^2` and `|h_K|^2 < b`;
- for `k ≥ 1`: `|h_k|^2 < a`, `a < |h_{k+1}|^2`, and `|h_K|^2 < b`. -/
def caseIIIntervalEvent {K : ℕ} (k : Fin K) (a b : ℝ) (g : Fin K → ℝ) : Prop :=
  if hk0 : k.1 = 0 then
    a < orderedChannelGain g 1 (by omega) (by omega) ∧
      orderedChannelGain g K (by omega) le_rfl < b
  else
    orderedChannelGain g k.1 (by omega) (by omega) < a ∧
      a < orderedChannelGain g (k.1 + 1) (by omega) (by omega) ∧
      orderedChannelGain g K (by omega) le_rfl < b

theorem caseIIIntervalEvent_def {K : ℕ} (k : Fin K) (a b : ℝ) (g : Fin K → ℝ) :
    caseIIIntervalEvent k a b g =
      (if hk0 : k.1 = 0 then
        a < orderedChannelGain g 1 (by omega) (by omega) ∧
          orderedChannelGain g K (by omega) le_rfl < b
      else
        orderedChannelGain g k.1 (by omega) (by omega) < a ∧
          a < orderedChannelGain g (k.1 + 1) (by omega) (by omega) ∧
          orderedChannelGain g K (by omega) le_rfl < b) := (rfl)

private lemma measurableSet_orderedChannelGain_lt {K : ℕ} (j : ℕ) (hj1 : 1 ≤ j) (hjK : j ≤ K)
    (c : ℝ) : MeasurableSet {g : Fin K → ℝ | orderedChannelGain g j hj1 hjK < c} := by
  simp only [orderedChannelGain_def]
  exact (TauCeti.measurable_orderStatistic ⟨j - 1, by omega⟩) measurableSet_Iio

private lemma measurableSet_lt_orderedChannelGain {K : ℕ} (j : ℕ) (hj1 : 1 ≤ j) (hjK : j ≤ K)
    (c : ℝ) : MeasurableSet {g : Fin K → ℝ | c < orderedChannelGain g j hj1 hjK} := by
  simp only [orderedChannelGain_def]
  exact (TauCeti.measurable_orderStatistic ⟨j - 1, by omega⟩) measurableSet_Ioi

private lemma measurableSet_caseIIIntervalEvent {K : ℕ} (k : Fin K) (a b : ℝ) :
    MeasurableSet {g : Fin K → ℝ | caseIIIntervalEvent k a b g} := by
  simp only [caseIIIntervalEvent_def]
  split_ifs
  · exact (measurableSet_lt_orderedChannelGain 1 _ _ a).inter
      (measurableSet_orderedChannelGain_lt K _ _ b)
  · exact (measurableSet_orderedChannelGain_lt k.1 _ _ a).inter
      ((measurableSet_lt_orderedChannelGain (k.1 + 1) _ _ a).inter
        (measurableSet_orderedChannelGain_lt K _ _ b))

private lemma pi_null_coord_eq {K : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (i : Fin K) (c : ℝ) :
    (Measure.pi (fun _ : Fin K ↦ μ)) {g : Fin K → ℝ | g i = c} = 0 := by
  have heq : {g : Fin K → ℝ | g i = c} = Set.univ.pi (fun j ↦ if j = i then {c} else Set.univ) := by
    ext g
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left]
    constructor
    · intro h j
      split_ifs with hji
      · subst hji; exact Set.mem_singleton_iff.mpr h
      · trivial
    · intro h
      simpa using h i
  rw [heq, Measure.pi_pi]
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  simp

private lemma pi_null_exists_coord_eq {K : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (c : ℝ) :
    (Measure.pi (fun _ : Fin K ↦ μ)) {g : Fin K → ℝ | ∃ i : Fin K, g i = c} = 0 := by
  have heq : {g : Fin K → ℝ | ∃ i : Fin K, g i = c} = ⋃ i : Fin K, {g | g i = c} := by
    ext g; simp
  rw [heq]
  exact measure_iUnion_null (fun i ↦ pi_null_coord_eq μ i c)

private lemma measureReal_congr_null {α : Type*} [MeasurableSpace α] (ν : Measure α)
    {A B N : Set α} (hN : ν N = 0)
    (hAB : ∀ x, x ∉ N → (x ∈ A ↔ x ∈ B)) : ν.real A = ν.real B := by
  refine measureReal_congr ?_
  have hN_ae : ∀ᵐ x ∂ν, x ∉ N := by
    rw [ae_iff, show {x | ¬x ∉ N} = N from by ext x; simp]
    exact hN
  filter_upwards [hN_ae] with x hx
  exact hAB x hx

private lemma orderedChannelGain_last_lt_iff {K : ℕ} (hK : 1 ≤ K) (g : Fin K → ℝ) (b : ℝ) :
    orderedChannelGain g K hK le_rfl < b ↔ ∀ i : Fin K, g i < b := by
  obtain ⟨m, hm⟩ := K.exists_eq_succ_of_ne_zero (by omega)
  subst hm
  have hlast : (⟨m + 1 - 1, by omega⟩ : Fin (m + 1)) = Fin.last m := by
    ext; simp
  rw [orderedChannelGain_def, hlast, TauCeti.orderStatistic_last]
  have hsup := Finset.sup'_lt_iff (s := (Finset.univ : Finset (Fin (m + 1))))
    (f := g) (a := b) Finset.univ_nonempty
  simp only [Finset.mem_univ, forall_true_left] at hsup
  exact hsup

/-- For `K ≥ 1` i.i.d. real random variables `Y` with atomless probability law `μ`, the largest
order statistic satisfies `Pr(Y_{(K)} < b) = (cdf μ b) ^ K`. -/
theorem measureReal_orderedChannelGain_last_lt_iid {K : ℕ} (hK : 1 ≤ K) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] {Y : Fin K → Ω → ℝ} (hindep : iIndepFun Y P)
    (hlaw : ∀ i, HasLaw (Y i) μ P) (b : ℝ) :
    P.real {ω | orderedChannelGain (fun i ↦ Y i ω) K hK le_rfl < b} = (cdf μ b) ^ K := by
  let ρ : Measure (Fin K → ℝ) := Measure.pi (fun _ ↦ μ)
  have hpi := hindep.hasLaw_pi hlaw
  rw [hpi.measureReal_eq (measurableSet_orderedChannelGain_lt K hK le_rfl b)]
  change ρ.real {g : Fin K → ℝ | orderedChannelGain g K hK le_rfl < b} = (cdf μ b) ^ K
  have hcongr : ρ.real {g : Fin K → ℝ | orderedChannelGain g K hK le_rfl < b} =
      ρ.real {g : Fin K → ℝ | ∀ i : Fin K, g i ≤ b} := by
    refine measureReal_congr_null ρ (pi_null_exists_coord_eq μ b) (fun g hg ↦ ?_)
    simp only [Set.mem_ofPred_eq, orderedChannelGain_last_lt_iff]
    constructor
    · intro h i; exact (h i).le
    · intro h i
      have hne : g i ≠ b := fun heq ↦ hg ⟨i, heq⟩
      exact lt_of_le_of_ne (h i) hne
  have heq_pi : {g : Fin K → ℝ | ∀ i : Fin K, g i ≤ b} =
      Set.univ.pi (fun _ : Fin K ↦ Set.Iic b) := by
    ext g
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, Set.mem_Iic, forall_true_left]
  rw [hcongr, heq_pi, measureReal_def, Measure.pi_pi]
  simp only [Finset.prod_const, Finset.card_fin]
  rw [ENNReal.toReal_pow, ← measureReal_def, ← cdf_eq_real]

private lemma measureReal_Ioc_eq_cdf_sub {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {a b : ℝ} (hab : a ≤ b) : μ.real (Set.Ioc a b) = cdf μ b - cdf μ a := by
  rw [cdf_eq_real, cdf_eq_real, measureReal_def, measureReal_def, measureReal_def]
  have hsub : Set.Iic a ⊆ Set.Iic b := Set.Iic_subset_Iic.mpr hab
  have hdiff : Set.Iic b \ Set.Iic a = Set.Ioc a b := by
    ext x; simp
  rw [← hdiff, measure_sdiff hsub nullMeasurableSet_Iic (measure_ne_top μ _)]
  rw [ENNReal.toReal_sub_of_le (measure_mono hsub) (measure_ne_top μ _)]

/-- Exact finite-sample i.i.d. order-statistic interval probability: for `k : Fin K` and `a ≤ b`,
`Pr(caseIIIntervalEvent k a b Y) = C(K, k) * (cdf μ a) ^ k * (cdf μ b - cdf μ a) ^ (K - k)`. -/
theorem measureReal_caseIIIntervalEvent_iid {K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {Y : Fin K → Ω → ℝ} (hindep : iIndepFun Y P) (hlaw : ∀ i, HasLaw (Y i) μ P)
    (k : Fin K) {a b : ℝ} (hab : a ≤ b) :
    P.real {ω | caseIIIntervalEvent k a b (fun i ↦ Y i ω)} =
      (Nat.choose K k.1 : ℝ) * (cdf μ a) ^ k.1 * (cdf μ b - cdf μ a) ^ (K - k.1) := by
  have hK1 : 1 ≤ K := Nat.one_le_of_lt k.isLt
  let ρ : Measure (Fin K → ℝ) := Measure.pi (fun _ ↦ μ)
  have hpi := hindep.hasLaw_pi hlaw
  rw [hpi.measureReal_eq (measurableSet_caseIIIntervalEvent k a b)]
  change ρ.real {g : Fin K → ℝ | caseIIIntervalEvent k a b g} = _
  let N : Set (Fin K → ℝ) :=
    {g | ∃ i : Fin K, g i = a} ∪ {g | ∃ i : Fin K, g i = b}
  have hN : ρ N = 0 :=
    measure_union_null (pi_null_exists_coord_eq μ a) (pi_null_exists_coord_eq μ b)
  let A_count : Set (Fin K → ℝ) :=
    {g | (Finset.univ.filter (fun i : Fin K ↦ g i ≤ a)).card = k.1 ∧ ∀ i : Fin K, g i ≤ b}
  have hcongr : ρ.real {g : Fin K → ℝ | caseIIIntervalEvent k a b g} = ρ.real A_count := by
    refine measureReal_congr_null ρ hN (fun g hg ↦ ?_)
    have hna : ∀ i, g i ≠ a := fun i heq ↦ hg (Or.inl ⟨i, heq⟩)
    have hnb : ∀ i, g i ≠ b := fun i heq ↦ hg (Or.inr ⟨i, heq⟩)
    have hK_iff : orderedChannelGain g K hK1 le_rfl < b ↔ ∀ i, g i ≤ b := by
      rw [orderedChannelGain_last_lt_iff]
      exact forall_congr' (fun i ↦ ⟨fun h ↦ h.le, fun h ↦ lt_of_le_of_ne h (hnb i)⟩)
    simp only [Set.mem_ofPred_eq, caseIIIntervalEvent_def, A_count]
    split_ifs with hk0
    · rw [hk0, hK_iff]
      simp only [orderedChannelGain_def, Nat.sub_self]
      rw [← not_le, TauCeti.orderStatistic_le_iff]
      simp
    · have hkpos : 0 < k.1 := Nat.pos_of_ne_zero hk0
      rw [hK_iff]
      have h1 : orderedChannelGain g k.1 (by omega) (by omega) < a ↔
          k.1 ≤ (Finset.univ.filter (fun i : Fin K ↦ g i ≤ a)).card := by
        simp only [orderedChannelGain_def]
        have hlt_le : TauCeti.orderStatistic ⟨k.1 - 1, by omega⟩ g < a ↔
            TauCeti.orderStatistic ⟨k.1 - 1, by omega⟩ g ≤ a := by
          constructor
          · exact le_of_lt
          · intro hle
            refine lt_of_le_of_ne hle ?_
            rw [TauCeti.orderStatistic_def]
            exact hna _
        rw [hlt_le, TauCeti.orderStatistic_le_iff]
        change k.1 - 1 < (Finset.univ.filter (fun i : Fin K ↦ g i ≤ a)).card ↔ _
        omega
      have h2 : a < orderedChannelGain g (k.1 + 1) (by omega) (by omega) ↔
          (Finset.univ.filter (fun i : Fin K ↦ g i ≤ a)).card ≤ k.1 := by
        simp only [orderedChannelGain_def]
        have hmk : (⟨k.1 + 1 - 1, by omega⟩ : Fin K) = k := by ext; simp
        rw [hmk, ← not_le, TauCeti.orderStatistic_le_iff, not_lt]
      rw [h1, h2]
      constructor
      · intro h
        exact ⟨le_antisymm h.2.1 h.1, h.2.2⟩
      · intro h
        exact ⟨h.1.ge, h.1.le, h.2⟩
  have hpart : A_count = ⋃ S ∈ Finset.univ.powersetCard k.1,
      Set.univ.pi (fun i : Fin K ↦ if i ∈ S then Set.Iic a else Set.Ioc a b) := by
    ext g
    simp only [A_count, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_powersetCard,
      Finset.subset_univ, true_and, Set.mem_pi, Set.mem_univ, forall_true_left]
    constructor
    · rintro ⟨hcard, hb⟩
      refine ⟨Finset.univ.filter (fun i : Fin K ↦ g i ≤ a), hcard, fun i ↦ ?_⟩
      split_ifs with hi
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact hi
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact ⟨lt_of_not_ge hi, hb i⟩
    · rintro ⟨S, hcard, hpiS⟩
      have hfilt : Finset.univ.filter (fun i : Fin K ↦ g i ≤ a) = S := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hi := hpiS i
        split_ifs at hi with his
        · exact ⟨fun _ ↦ his, fun _ ↦ hi⟩
        · exact ⟨fun hle ↦ absurd hle (not_le.mpr hi.1), fun h ↦ absurd h his⟩
      refine ⟨hfilt ▸ hcard, fun i ↦ ?_⟩
      have hi := hpiS i
      split_ifs at hi with his
      · exact hi.trans hab
      · exact hi.2
  rw [hcongr, hpart, measureReal_def, measure_biUnion_finset]
  · rw [ENNReal.toReal_sum]
    · have hterm : ∀ S ∈ (Finset.univ : Finset (Fin K)).powersetCard k.1,
          (ρ (Set.univ.pi fun i ↦ if i ∈ S then Set.Iic a else Set.Ioc a b)).toReal =
            (cdf μ a) ^ k.1 * (cdf μ b - cdf μ a) ^ (K - k.1) := by
        intro S hS
        rw [Finset.mem_powersetCard] at hS
        rw [Measure.pi_pi, ENNReal.toReal_prod]
        have hif : ∀ i : Fin K,
            (μ (if i ∈ S then Set.Iic a else Set.Ioc a b)).toReal =
              if i ∈ S then cdf μ a else cdf μ b - cdf μ a := by
          intro i
          split_ifs
          · rw [← measureReal_def, ← cdf_eq_real]
          · rw [← measureReal_def, measureReal_Ioc_eq_cdf_sub hab]
        simp_rw [hif, Finset.prod_ite, Finset.filter_mem_eq_inter, Finset.univ_inter]
        have hc1 : (Finset.univ.filter (fun i : Fin K ↦ i ∉ S)).card = K - k.1 := by
          have hcomp : Finset.univ.filter (fun i : Fin K ↦ i ∉ S) = Finset.univ \ S := by
            ext i; simp
          rw [hcomp, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hS.2]
        rw [Finset.prod_const, Finset.prod_const, hS.2, hc1]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    · intro S _
      exact measure_ne_top ρ _
  · intro S₁ _ S₂ _ hne
    rw [Function.onFun, Set.disjoint_iff]
    intro g ⟨hg₁, hg₂⟩
    simp only [Set.mem_pi, Set.mem_univ, forall_true_left] at hg₁ hg₂
    have hex : ∃ i, (i ∈ S₁ ∧ i ∉ S₂) ∨ (i ∈ S₂ ∧ i ∉ S₁) := by
      by_contra hno
      apply hne
      ext i
      constructor
      · intro hi1
        by_contra hi2
        exact hno ⟨i, Or.inl ⟨hi1, hi2⟩⟩
      · intro hi2
        by_contra hi1
        exact hno ⟨i, Or.inr ⟨hi2, hi1⟩⟩
    rcases hex with ⟨i, ⟨hi1, hi2⟩ | ⟨hi2, hi1⟩⟩
    · have h1 := hg₁ i; have h2 := hg₂ i
      simp only [hi1, ↓reduceIte, hi2] at h1 h2
      exact absurd h1 (not_le.mpr h2.1)
    · have h1 := hg₁ i; have h2 := hg₂ i
      simp only [hi1, ↓reduceIte, hi2] at h1 h2
      exact absurd h2 (not_le.mpr h1.1)
  · intro S _
    refine MeasurableSet.univ_pi (fun i ↦ ?_)
    split_ifs
    · exact measurableSet_Iic
    · exact measurableSet_Ioc

/-- Unit-rate exponential specialization of `measureReal_orderedChannelGain_last_lt_iid`. -/
theorem measureReal_orderedChannelGain_last_lt_exp {K : ℕ} (hK : 1 ≤ K) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {Y : Fin K → Ω → ℝ} (hindep : iIndepFun Y P)
    (hlaw : ∀ i, HasLaw (Y i) (expMeasure 1) P) {b : ℝ} (hb : 0 ≤ b) :
    P.real {ω | orderedChannelGain (fun i ↦ Y i ω) K hK le_rfl < b} =
      (1 - Real.exp (-b)) ^ K := by
  have := isProbabilityMeasure_expMeasure one_pos
  rw [measureReal_orderedChannelGain_last_lt_iid hK hindep hlaw b, cdf_expMeasure_eq one_pos]
  simp [hb]

/-- Unit-rate exponential specialization of `measureReal_caseIIIntervalEvent_iid`. -/
theorem measureReal_caseIIIntervalEvent_exp {K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : Fin K → Ω → ℝ} (hindep : iIndepFun Y P)
    (hlaw : ∀ i, HasLaw (Y i) (expMeasure 1) P) (k : Fin K) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) :
    P.real {ω | caseIIIntervalEvent k a b (fun i ↦ Y i ω)} =
      (Nat.choose K k.1 : ℝ) * (1 - Real.exp (-a)) ^ k.1 *
        (Real.exp (-a) - Real.exp (-b)) ^ (K - k.1) := by
  have := isProbabilityMeasure_expMeasure one_pos
  rw [measureReal_caseIIIntervalEvent_iid hindep hlaw k hab,
    cdf_expMeasure_eq one_pos, cdf_expMeasure_eq one_pos]
  simp only [ha, ha.trans hab, ↓reduceIte, one_mul]
  ring

end OrderStatisticProbabilities

end Papers.arxiv_2208_07155
