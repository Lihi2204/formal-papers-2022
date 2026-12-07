module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcel Mross, Pin-Hsun Lin, Eduard A.
   Jorswieck, "New Inner and Outer Bounds for Gaussian Broadcast Channels with Heterogeneous
   Blocklength Constraints", arXiv:2202.02110 (v2), https://arxiv.org/abs/2202.02110. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.Rate
public import Papers.arxiv_2202_02110.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Information-Spectrum Converse, Modified Dependence Testing Bound, and Berry–Esseen Tail Bounds

This module formalizes the finite-blocklength point-to-point channel primitives, base-2
information density, Hayashi's information-spectrum converse (`\eqref{eq:info_spec_converse}`),
Molavian-Jazi and Laneman's modified dependence testing (DT) bound (,
`\eqref{eq:dt_mod}`), the general threshold/RCU random-coding bound, and the Berry–Esseen
Gaussian and exponential tail bounds from Appendices B and C of Marcel Mross, Pin-Hsun Lin, and
Eduard A. Jorswieck, *New Inner and Outer Bounds for Gaussian Broadcast Channels with Heterogeneous
Blocklength Constraints* (`arXiv:2202.02110v2`).

## Main declarations

- **Point-to-point channel & code definitions**: `p2pChannelKernel`, `P2PCode`, `p2pErrProb`,
  `infoDensityBase2`.
- **Change-of-measure identities**: `withDensity_real_eq_setIntegral_ratio`,
  `setIntegral_inv_rpow_two_eq_withDensity_real`.
- **Converse & achievability bounds**: `hayashi_info_spectrum_converse`,
  `rcu_threshold_bound`, `modified_dt_bound`.
- **Berry–Esseen Gaussian & exponential tail bounds**: `berryEsseen_sum_le_bounds`,
  `berryEsseen_exponential_tail_bound`.

## Source correspondence

`main.tex` (`arXiv:2202.02110v2`):
- Appendix B (`\eqref{eq:info_spec_converse}`, line 423): `hayashi_info_spectrum_converse`,
  `berryEsseen_sum_le_bounds`.
- Appendix C.1 (, `\eqref{eq:dt_mod}`, lines 491–500 & 595–598):
  `modified_dt_bound`, `rcu_threshold_bound`, `berryEsseen_exponential_tail_bound`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2202_02110

/-! ### Point-to-point memoryless channel kernel, codes, and base-2 information density -/

/-- Memoryless `n`-use point-to-point channel kernel induced by single-letter Markov kernel
`W : Kernel ℝ ℝ` along coordinate projection `g : Fin m → Fin n`. -/
@[expose] def p2pChannelKernel {n m : ℕ} (W : Kernel ℝ ℝ) [IsMarkovKernel W]
    (g : Fin m → Fin n) : Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m)) :=
  (kernelPi fun j : Fin m ↦
    W.comap (fun x : EuclideanSpace ℝ (Fin n) ↦ x (g j))
      ((measurable_pi_apply (g j)).comp (WithLp.measurable_ofLp 2 _))).map
    (WithLp.toLp 2)

/-- Defining formula for `p2pChannelKernel`. -/
theorem p2pChannelKernel_def {n m : ℕ} (W : Kernel ℝ ℝ) [IsMarkovKernel W]
    (g : Fin m → Fin n) :
    p2pChannelKernel W g =
      (kernelPi fun j : Fin m ↦
        W.comap (fun x : EuclideanSpace ℝ (Fin n) ↦ x (g j))
          ((measurable_pi_apply (g j)).comp (WithLp.measurable_ofLp 2 _))).map
        (WithLp.toLp 2) := rfl

/-- `p2pChannelKernel W g` is a Markov kernel. -/
instance instIsMarkovKernelP2pChannelKernel {n m : ℕ} (W : Kernel ℝ ℝ) [IsMarkovKernel W]
    (g : Fin m → Fin n) : IsMarkovKernel (p2pChannelKernel W g) := by
  rw [p2pChannelKernel_def]
  exact Kernel.IsMarkovKernel.map _ (WithLp.measurable_toLp 2 _)

/-- An `(n, M, F)` point-to-point block code with encoder into `F` and measurable decoder. -/
@[ext]
public structure P2PCode (n M : ℕ) (F : Set (EuclideanSpace ℝ (Fin n))) where
  /-- Encoder mapping messages `m : Fin M` to feasible codewords in `F`. -/
  enc : Fin M → EuclideanSpace ℝ (Fin n)
  /-- Feasibility of every codeword. -/
  enc_mem : ∀ m, enc m ∈ F
  /-- Measurable decoder mapping received vectors to `Fin M`. -/
  dec : EuclideanSpace ℝ (Fin n) → Fin M
  /-- Measurability of the decoder. -/
  dec_measurable : Measurable dec

/-- Average error probability of a point-to-point code `code` over channel kernel `κ`. -/
@[expose] def p2pErrProb {n M : ℕ}
    (κ : Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    {F : Set (EuclideanSpace ℝ (Fin n))} (code : P2PCode n M F) : ℝ :=
  (∑ m : Fin M, (κ (code.enc m)).real {y | code.dec y ≠ m}) / (M : ℝ)

/-- Defining formula for `p2pErrProb`. -/
theorem p2pErrProb_def {n M : ℕ}
    (κ : Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    {F : Set (EuclideanSpace ℝ (Fin n))} (code : P2PCode n M F) :
    p2pErrProb κ code =
      (∑ m : Fin M, (κ (code.enc m)).real {y | code.dec y ≠ m}) / (M : ℝ) := rfl

/-- Base-2 modified information density
$\tilde{i}(x; y) = \log_2 \frac{p(x, y)}{q(y)}$ (`\eqref{eq:modified_information_density}`). -/
@[expose] def infoDensityBase2 {α β : Type*} (p : α → β → ℝ) (q : β → ℝ) (x : α) (y : β) : ℝ :=
  Real.logb 2 (p x y / q y)

/-- Defining formula for `infoDensityBase2`. -/
theorem infoDensityBase2_def {α β : Type*} (p : α → β → ℝ) (q : β → ℝ) (x : α) (y : β) :
    infoDensityBase2 p q x y = Real.logb 2 (p x y / q y) := rfl

/-! ### Density ratio change-of-measure lemmas -/

/-- When `P = μ.withDensity (fun y ↦ ENNReal.ofReal (p y))` (`p ≥ 0`) and
`Q = μ.withDensity (fun y ↦ ENNReal.ofReal (q y))` (`q > 0`), the `P`-measure of any measurable
set `E` equals `∫ y in E, p y / q y ∂Q`. -/
theorem withDensity_real_eq_setIntegral_ratio {β : Type*} [MeasurableSpace β]
    {μ : Measure β} {p q : β → ℝ}
    (hp_meas : Measurable p) (hq_meas : Measurable q)
    (hp_nonneg : ∀ y, 0 ≤ p y) (hq_pos : ∀ y, 0 < q y)
    {P Q : Measure β}
    (hP : P = μ.withDensity fun y ↦ ENNReal.ofReal (p y))
    (hQ : Q = μ.withDensity fun y ↦ ENNReal.ofReal (q y))
    {E : Set β} (hE : MeasurableSet E) :
    P.real E = ∫ y in E, (p y / q y) ∂Q := by
  have hQ_set : Q.restrict E = (μ.restrict E).withDensity (ENNReal.ofReal ∘ q) := by
    rw [hQ, restrict_withDensity hE]; rfl
  have hP_set : P E = ∫⁻ y in E, ENNReal.ofReal (p y) ∂μ := by
    rw [hP, withDensity_apply _ hE]
  have hlint : ∫⁻ y in E, ENNReal.ofReal (p y) ∂μ =
      ∫⁻ y in E, ENNReal.ofReal (p y / q y) ∂Q := by
    change ∫⁻ y in E, ENNReal.ofReal (p y) ∂μ =
      ∫⁻ y in E, (ENNReal.ofReal ∘ (p / q)) y ∂Q
    rw [hQ_set, lintegral_withDensity_eq_lintegral_mul (μ.restrict E)
      (ENNReal.measurable_ofReal.comp hq_meas)
      (ENNReal.measurable_ofReal.comp (hp_meas.div hq_meas))]
    refine lintegral_congr fun y ↦ ?_
    simp only [Pi.mul_apply, Function.comp_apply, Pi.div_apply]
    rw [← ENNReal.ofReal_mul (hq_pos y).le, mul_div_cancel₀ _ (hq_pos y).ne']
  rw [measureReal_def, hP_set, hlint,
    integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun y ↦ div_nonneg (hp_nonneg y) (hq_pos y).le)
      (hp_meas.div hq_meas).aestronglyMeasurable]

/-- For `p y > 0` and `q y > 0`, integrating `2 ^ (-infoDensityBase2 p q x y)` over `E` against `P`
equals `Q.real E`. -/
theorem setIntegral_two_rpow_neg_infoDensityBase2 {α β : Type*} [MeasurableSpace β]
    {μ : Measure β} {p : α → β → ℝ} {q : β → ℝ}
    (hp_meas : ∀ x, Measurable (p x)) (hq_meas : Measurable q)
    (hp_pos : ∀ x y, 0 < p x y) (hq_pos : ∀ y, 0 < q y)
    {P : α → Measure β} {Q : Measure β}
    (hP : ∀ x, P x = μ.withDensity fun y ↦ ENNReal.ofReal (p x y))
    (hQ : Q = μ.withDensity fun y ↦ ENNReal.ofReal (q y))
    (x : α) {E : Set β} (hE : MeasurableSet E) :
    ∫ y in E, (2 : ℝ) ^ (-infoDensityBase2 p q x y) ∂(P x) = Q.real E := by
  have hQ_set : Q E = ∫⁻ y in E, ENNReal.ofReal (q y) ∂μ := by
    rw [hQ, withDensity_apply _ hE]
  have hP_set : (P x).restrict E =
      (μ.restrict E).withDensity (ENNReal.ofReal ∘ p x) := by
    rw [hP x, restrict_withDensity hE]; rfl
  have hrpow : ∀ y, (2 : ℝ) ^ (-infoDensityBase2 p q x y) = q y / p x y := fun y ↦ by
    have hpos : 0 < p x y / q y := div_pos (hp_pos x y) (hq_pos y)
    rw [infoDensityBase2_def, Real.rpow_neg zero_le_two,
      Real.rpow_logb zero_lt_two one_lt_two.ne' hpos, inv_div]
  simp_rw [hrpow]
  rw [integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun y ↦ div_nonneg (hq_pos y).le (hp_pos x y).le)
      (hq_meas.div (hp_meas x)).aestronglyMeasurable]
  change (∫⁻ a in E, (ENNReal.ofReal ∘ (q / p x)) a ∂(P x)).toReal = Q.real E
  rw [hP_set, lintegral_withDensity_eq_lintegral_mul (μ.restrict E)
      (ENNReal.measurable_ofReal.comp (hp_meas x))
      (ENNReal.measurable_ofReal.comp (hq_meas.div (hp_meas x)))]
  have hcongr : ∫⁻ y in E, (ENNReal.ofReal ∘ p x) y * (ENNReal.ofReal ∘ (q / p x)) y ∂μ =
      ∫⁻ y in E, ENNReal.ofReal (q y) ∂μ := by
    refine lintegral_congr fun y ↦ ?_
    simp only [Function.comp_apply, Pi.div_apply]
    rw [← ENNReal.ofReal_mul (hp_pos x y).le, mul_div_cancel₀ _ (hp_pos x y).ne']
  simp only [Pi.mul_apply]
  rw [hcongr, ← hQ_set, measureReal_def]

/-! ### Hayashi's information-spectrum converse (`\eqref{eq:info_spec_converse}`) -/

/-- **Hayashi's Information-Spectrum Converse (`\eqref{eq:info_spec_converse}`)**:
for any channel kernel `κ` with densities `p x y ≥ 0`, reference probability measure `Q` with
densities `q y > 0`, encoder `enc : Fin M → α` (`0 < M`), measurable decoder `dec : β → Fin M`,
and threshold `γ > 0`, the average error probability satisfies
$$\epsilon \ge \frac{1}{\mathsf{M}} \sum_{m} P_{Y|X=\mathrm{enc}(m)}
\left[\tilde{i}(\mathrm{enc}(m); Y) \le \log_2 \gamma\right] - \frac{\gamma}{\mathsf{M}}.$$ -/
theorem hayashi_info_spectrum_converse {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure β} {p : α → β → ℝ} {q : β → ℝ}
    (hp_meas : ∀ x, Measurable (p x)) (hq_meas : Measurable q)
    (hp_nonneg : ∀ x y, 0 ≤ p x y) (hq_pos : ∀ y, 0 < q y)
    {κ : Kernel α β} [IsMarkovKernel κ] {Q : Measure β} [IsProbabilityMeasure Q]
    (hκ : ∀ x, κ x = μ.withDensity fun y ↦ ENNReal.ofReal (p x y))
    (hQ : Q = μ.withDensity fun y ↦ ENNReal.ofReal (q y))
    {M : ℕ} (hM : 0 < M) (enc : Fin M → α) {dec : β → Fin M} (hdec : Measurable dec)
    {γ : ℝ} (hγ : 0 < γ) :
    ((∑ m : Fin M, (κ (enc m)).real
      {y | infoDensityBase2 p q (enc m) y ≤ Real.logb 2 γ}) / (M : ℝ)) - γ / (M : ℝ) ≤
      (∑ m : Fin M, (κ (enc m)).real {y | dec y ≠ m}) / (M : ℝ) := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  rw [← sub_div]
  refine div_le_div_of_nonneg_right ?_ hM_pos.le
  rw [sub_le_iff_le_add]
  let D : Fin M → Set β := fun m ↦ {y | dec y = m}
  let L : Fin M → Set β := fun m ↦ {y | infoDensityBase2 p q (enc m) y ≤ Real.logb 2 γ}
  have hD_meas : ∀ m, MeasurableSet (D m) := fun m ↦
    (MeasurableSet.singleton m).preimage hdec
  have hL_meas : ∀ m, MeasurableSet (L m) := fun m ↦
    measurableSet_le
      ((Real.measurable_log.comp ((hp_meas (enc m)).div hq_meas)).div_const (Real.log 2))
      measurable_const
  have hsplit : ∀ m, (κ (enc m)).real (L m) ≤
      (κ (enc m)).real {y | dec y ≠ m} + (κ (enc m)).real (D m ∩ L m) := fun m ↦ by
    have hsub : L m ⊆ {y | dec y ≠ m} ∪ (D m ∩ L m) := by
      intro y hy
      by_cases hdm : dec y = m
      · exact Or.inr ⟨hdm, hy⟩
      · exact Or.inl hdm
    exact (measureReal_mono hsub).trans (measureReal_union_le _ _)
  have hterm : ∀ m, (κ (enc m)).real (D m ∩ L m) ≤ γ * Q.real (D m) := by
    intro m
    rw [withDensity_real_eq_setIntegral_ratio (hp_meas (enc m)) hq_meas (hp_nonneg (enc m)) hq_pos
      (hκ (enc m)) hQ ((hD_meas m).inter (hL_meas m))]
    have hbound : ∀ y ∈ D m ∩ L m, p (enc m) y / q y ≤ γ := by
      intro y hy
      have hpos_or_zero : p (enc m) y / q y ≤ 0 ∨ 0 < p (enc m) y / q y := le_or_gt _ _
      rcases hpos_or_zero with hle0 | hpos
      · exact hle0.trans hγ.le
      · have hlog : Real.logb 2 (p (enc m) y / q y) ≤ Real.logb 2 γ := hy.2
        exact (Real.logb_le_logb one_lt_two hpos hγ).mp hlog
    calc ∫ y in D m ∩ L m, p (enc m) y / q y ∂Q
        ≤ ∫ _y in D m ∩ L m, γ ∂Q := by
          refine setIntegral_mono_on
            (IntegrableOn.mono_set ?_ Set.inter_subset_left)
            (integrableOn_const (hs := measure_ne_top Q _))
            ((hD_meas m).inter (hL_meas m)) hbound
          refine Integrable.integrableOn ?_
          have hint_all : Integrable (fun y ↦ p (enc m) y / q y) Q := by
            have h1 : (κ (enc m)).real univ = ∫ y in univ, p (enc m) y / q y ∂Q :=
              withDensity_real_eq_setIntegral_ratio (hp_meas (enc m)) hq_meas
                (hp_nonneg (enc m)) hq_pos (hκ (enc m)) hQ MeasurableSet.univ
            rw [setIntegral_univ] at h1
            by_contra hnot
            rw [integral_undef hnot] at h1
            have : (κ (enc m)).real univ = 1 := by simp [measureReal_def]
            linarith
          exact hint_all
      _ = γ * Q.real (D m ∩ L m) := by
          rw [setIntegral_const, smul_eq_mul, mul_comm, measureReal_def]
      _ ≤ γ * Q.real (D m) :=
          mul_le_mul_of_nonneg_left (measureReal_mono Set.inter_subset_left) hγ.le
  have hsum_D : ∑ m : Fin M, Q.real (D m) ≤ 1 := by
    have hdisj : Pairwise fun i j ↦ Disjoint (D i) (D j) := fun i j hij ↦
      Set.disjoint_left.mpr fun y hyi hyj ↦ hij (Eq.trans (Eq.symm hyi) hyj)
    rw [← measureReal_biUnion_finset (s := Finset.univ)
      (fun i _ j _ hij ↦ hdisj hij) (fun i _ ↦ hD_meas i)]
    exact measureReal_le_one
  calc ∑ m : Fin M, (κ (enc m)).real (L m)
      ≤ ∑ m : Fin M, ((κ (enc m)).real {y | dec y ≠ m} + (κ (enc m)).real (D m ∩ L m)) :=
        Finset.sum_le_sum fun m _ ↦ hsplit m
    _ = (∑ m : Fin M, (κ (enc m)).real {y | dec y ≠ m}) +
          ∑ m : Fin M, (κ (enc m)).real (D m ∩ L m) := Finset.sum_add_distrib
    _ ≤ (∑ m : Fin M, (κ (enc m)).real {y | dec y ≠ m}) +
          ∑ m : Fin M, γ * Q.real (D m) :=
        add_le_add_right (Finset.sum_le_sum fun m _ ↦ hterm m) _
    _ = (∑ m : Fin M, (κ (enc m)).real {y | dec y ≠ m}) +
          γ * ∑ m : Fin M, Q.real (D m) := by
        rw [← Finset.mul_sum]
    _ ≤ (∑ m : Fin M, (κ (enc m)).real {y | dec y ≠ m}) + γ := by
        nlinarith

/-! ### General threshold / RCU bound and Modified Dependence Testing bound
(`theorem:dt-modified`) -/

private noncomputable def thresholdDecoder {α β : Type*} {M : ℕ} [NeZero M]
    (U : α → β → Prop) [∀ x y, Decidable (U x y)] (c : Fin M → α) (y : β) : Fin M :=
  if h : ∃ m : Fin M, U (c m) y then
    (Finset.univ.filter fun m : Fin M ↦ U (c m) y).min'
      (Finset.filter_nonempty_iff.mpr
        (by rcases h with ⟨m, hm⟩; exact ⟨m, Finset.mem_univ m, hm⟩))
  else 0

private lemma thresholdDecoder_spec {α β : Type*} {M : ℕ} [NeZero M]
    (U : α → β → Prop) [∀ x y, Decidable (U x y)] (c : Fin M → α) (y : β)
    (h : ∃ m : Fin M, U (c m) y) :
    U (c (thresholdDecoder U c y)) y := by
  simp only [thresholdDecoder, h, ↓reduceDIte]
  have hmem := Finset.min'_mem (Finset.univ.filter fun m : Fin M ↦ U (c m) y)
    (Finset.filter_nonempty_iff.mpr
      (by rcases h with ⟨m, hm⟩; exact ⟨m, Finset.mem_univ m, hm⟩))
  exact (Finset.mem_filter.mp hmem).2

private lemma measurable_thresholdDecoder {α β : Type*} [MeasurableSpace β] {M : ℕ} [NeZero M]
    (U : α → β → Prop) [∀ x y, Decidable (U x y)]
    (hU : ∀ x, MeasurableSet {y | U x y}) (c : Fin M → α) :
    Measurable (thresholdDecoder U c) := by
  classical
  refine measurable_to_countable fun y₀ ↦ ?_
  generalize thresholdDecoder U c y₀ = m
  have hset1 : ∀ m' : Fin M, MeasurableSet
      ({y | U (c m') y} ∩ ⋂ k ∈ Finset.univ.filter (· < m'), {y | U (c k) y}ᶜ) := fun m' ↦
    (hU (c m')).inter (Finset.measurableSet_biInter _ fun k _ ↦ (hU (c k)).compl)
  by_cases hm0 : m = (0 : Fin M)
  · subst hm0
    have heq : thresholdDecoder U c ⁻¹' {(0 : Fin M)} =
        ({y | U (c 0) y} ∩ ⋂ k ∈ Finset.univ.filter (· < (0 : Fin M)), {y | U (c k) y}ᶜ) ∪
          ⋂ k : Fin M, {y | U (c k) y}ᶜ := by
      ext y
      simp only [Set.mem_preimage, thresholdDecoder, Set.mem_singleton_iff, Set.mem_union,
        Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_filter, Finset.mem_univ,
        true_and, Set.mem_compl_iff]
      split_ifs with hex
      · constructor
        · intro h
          left
          refine ⟨?_, fun k hk ↦ absurd hk (Fin.not_lt_zero k)⟩
          have hmem := Finset.min'_mem (Finset.univ.filter fun k : Fin M ↦ U (c k) y)
            (Finset.filter_nonempty_iff.mpr
              (by rcases hex with ⟨k, hk⟩; exact ⟨k, Finset.mem_univ k, hk⟩))
          rw [h] at hmem
          exact (Finset.mem_filter.mp hmem).2
        · rintro (⟨h0, _⟩ | hnone)
          · exact le_antisymm
              (Finset.min'_le _ 0 (Finset.mem_filter.mpr ⟨Finset.mem_univ 0, h0⟩))
              (Fin.zero_le _)
          · exfalso; rcases hex with ⟨k, hk⟩; exact hnone k hk
      · exact ⟨fun _ ↦ Or.inr (by push Not at hex; exact hex), fun _ ↦ rfl⟩
    rw [heq]
    exact (hset1 0).union (MeasurableSet.iInter fun k ↦ (hU (c k)).compl)
  · have heq : thresholdDecoder U c ⁻¹' {m} =
        {y | U (c m) y} ∩ ⋂ k ∈ Finset.univ.filter (· < m), {y | U (c k) y}ᶜ := by
      ext y
      simp only [Set.mem_preimage, thresholdDecoder, Set.mem_singleton_iff, Set.mem_inter_iff,
        Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_filter, Finset.mem_univ, true_and,
        Set.mem_compl_iff]
      split_ifs with hex
      · constructor
        · intro h
          have hmem := Finset.min'_mem (Finset.univ.filter fun k : Fin M ↦ U (c k) y)
            (Finset.filter_nonempty_iff.mpr
              (by rcases hex with ⟨k, hk⟩; exact ⟨k, Finset.mem_univ k, hk⟩))
          rw [h] at hmem
          refine ⟨(Finset.mem_filter.mp hmem).2, fun k hkm hUk ↦ ?_⟩
          have hle := Finset.min'_le (Finset.univ.filter fun k : Fin M ↦ U (c k) y) k
            (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hUk⟩)
          rw [h] at hle
          exact not_lt.mpr hle hkm
        · rintro ⟨hm, hprev⟩
          refine le_antisymm
            (Finset.min'_le _ m (Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm⟩)) ?_
          by_contra hlt
          push Not at hlt
          have hmem := Finset.min'_mem (Finset.univ.filter fun k : Fin M ↦ U (c k) y)
            (Finset.filter_nonempty_iff.mpr
              (by rcases hex with ⟨k, hk⟩; exact ⟨k, Finset.mem_univ k, hk⟩))
          exact hprev _ hlt (Finset.mem_filter.mp hmem).2
      · exact ⟨fun h ↦ absurd h.symm hm0, fun ⟨hm, _⟩ ↦ absurd ⟨m, hm⟩ hex⟩
    rw [heq]
    exact hset1 m

private noncomputable def rcuUpperBound {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {M : ℕ} (κ : Kernel α β) (U : α → β → Prop) (F : Set α) (c : Fin M → α) : ℝ :=
  (∑ m : Fin M,
    ((κ (c m)).real {y | ¬ U (c m) y} +
      (∑ m' ∈ Finset.univ.erase m, (κ (c m)).real {y | U (c m') y}) +
      Fᶜ.indicator (fun _ ↦ (1 : ℝ)) (c m))) / (M : ℝ)

private lemma rcu_pairwise_confusion {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure β} {p : α → β → ℝ} {q : β → ℝ}
    (hp_meas : Measurable (Function.uncurry p)) (hq_meas : Measurable q)
    (hp_nonneg : ∀ x y, 0 ≤ p x y) (hq_pos : ∀ y, 0 < q y)
    {κ : Kernel α β} [IsMarkovKernel κ] {Q : Measure β} [IsProbabilityMeasure Q]
    (hκ : ∀ x, κ x = μ.withDensity fun y ↦ ENNReal.ofReal (p x y))
    (hQ : Q = μ.withDensity fun y ↦ ENNReal.ofReal (q y))
    {P_X : Measure α} [IsProbabilityMeasure P_X]
    {U : α → β → Prop} (hU : MeasurableSet {z : α × β | U z.1 z.2})
    {K_n : ℝ} (hK_bound : ∀ y, (∫ x, p x y ∂P_X) ≤ K_n * q y) (x' : α) :
    (∫ x, (κ x).real {y | U x' y} ∂P_X) ≤ K_n * Q.real {y | U x' y} := by
  have hp_meas_x : ∀ x, Measurable (p x) := fun x ↦
    hp_meas.comp (measurable_const.prodMk measurable_id)
  have hU_x : ∀ x, MeasurableSet {y | U x y} := fun x ↦
    hU.preimage (measurable_const.prodMk measurable_id)
  have hPair_meas : Measurable (fun z : α × α ↦ (κ z.1).real {y | U z.2 y}) := by
    have hU' : MeasurableSet {w : (α × α) × β | U w.1.2 w.2} :=
      hU.preimage ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
    exact ENNReal.measurable_toReal.comp
      ((κ.comap Prod.fst measurable_fst).measurable_kernel_prodMk_left hU')
  have hrew : ∀ x, (κ x).real {y | U x' y} = ∫ y in {y | U x' y}, p x y / q y ∂Q := fun x ↦
    withDensity_real_eq_setIntegral_ratio (hp_meas_x x) hq_meas (hp_nonneg x) hq_pos
      (hκ x) hQ (hU_x x')
  simp_rw [hrew]
  have hint_prod : Integrable (fun z : α × β ↦ p z.1 z.2 / q z.2)
      (P_X.prod (Q.restrict {y | U x' y})) := by
    have haes : AEStronglyMeasurable (fun z : α × β ↦ p z.1 z.2 / q z.2)
        (P_X.prod (Q.restrict {y | U x' y})) :=
      (hp_meas.div (hq_meas.comp measurable_snd)).aestronglyMeasurable
    have hprod_eq : (fun z : α × β ↦ p z.1 z.2 / q z.2) =
        Function.uncurry p / (q ∘ Prod.snd) := rfl
    rw [hprod_eq, integrable_prod_iff (hprod_eq ▸ haes)]
    refine ⟨Eventually.of_forall fun x ↦ ?_, ?_⟩
    · refine IntegrableOn.mono_set ?_ (Set.subset_univ _)
      rw [integrableOn_univ]
      by_contra hnot
      have h1 := withDensity_real_eq_setIntegral_ratio (hp_meas_x x) hq_meas
        (hp_nonneg x) hq_pos (hκ x) hQ MeasurableSet.univ
      have hnot' : ¬ Integrable (fun y ↦ p x y / q y) Q := hnot
      have huniv : (κ x).real univ = 1 := by simp [measureReal_def]
      rw [setIntegral_univ, integral_undef hnot', huniv] at h1
      linarith
    · have heq_norm : (fun x ↦ ∫ y in {y | U x' y}, ‖p x y / q y‖ ∂Q) =
          fun x ↦ (κ x).real {y | U x' y} := by
        ext x
        simp_rw [Real.norm_of_nonneg (div_nonneg (hp_nonneg x _) (hq_pos _).le)]
        exact (hrew x).symm
      change Integrable (fun x ↦ ∫ y in {y | U x' y}, ‖p x y / q y‖ ∂Q) P_X
      simp_rw [heq_norm]
      have hm' : Measurable (fun x : α ↦ (κ x).real {y | U x' y}) :=
        hPair_meas.comp (measurable_id.prodMk measurable_const)
      exact Integrable.of_bound hm'.aestronglyMeasurable 1
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  have hfub : (∫ x, ∫ y in {y | U x' y}, p x y / q y ∂Q ∂P_X) =
      ∫ y in {y | U x' y}, ∫ x, p x y / q y ∂P_X ∂Q :=
    integral_integral_swap hint_prod
  rw [hfub]
  calc ∫ y in {y | U x' y}, ∫ x, p x y / q y ∂P_X ∂Q
      = ∫ y in {y | U x' y}, (∫ x, p x y ∂P_X) / q y ∂Q := by
        refine setIntegral_congr_fun (hU_x x') fun y _ ↦ ?_
        exact integral_div (q y) (fun x ↦ p x y)
    _ ≤ ∫ y in {y | U x' y}, K_n ∂Q := by
        refine setIntegral_mono_on ?_
          (integrableOn_const (hs := measure_ne_top Q _)) (hU_x x') fun y _ ↦ ?_
        · exact hint_prod.integral_prod_right.congr
            (Eventually.of_forall fun y ↦ integral_div (q y) (fun x ↦ p x y))
        · exact (div_le_iff₀ (hq_pos y)).mpr (hK_bound y)
    _ = K_n * Q.real {y | U x' y} := by
        rw [setIntegral_const, smul_eq_mul, mul_comm, measureReal_def]

/-- **General Threshold / RCU Random-Coding Bound**:
given a Markov kernel `κ : Kernel α β` with measurable densities `p x y ≥ 0` w.r.t. `μ`,
a reference probability measure `Q` with measurable density `q y > 0` w.r.t. `μ`,
an input probability distribution `P_X` on `α`, a measurable feasible set `F : Set α` with
`x₀ ∈ F`, a measurable decoding region `U : α → β → Prop`, and a density-ratio bound
`K_n ≥ 0` satisfying `∫ x, p x y ∂P_X ≤ K_n * q y` for all `y`, for every `M ≥ 1` there exists
a deterministic codebook `enc : Fin M → α` with `∀ m, enc m ∈ F` and a measurable decoder
`dec : β → Fin M` such that
$$\frac{1}{\mathsf{M}} \sum_{m=1}^{\mathsf{M}} P_{Y|X=\mathrm{enc}(m)}[\mathrm{dec}(Y) \neq m]
\le \mathbb{E}_{P_X}[P_{Y|X}[Y \notin U(X)]]
+ \mathsf{K}_n \mathsf{M}\, \mathbb{E}_{P_X}[Q[Y \in U(X)]] + P_X(\mathcal{F}^c).$$ -/
theorem rcu_threshold_bound {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure β} {p : α → β → ℝ} {q : β → ℝ}
    (hp_meas : Measurable (Function.uncurry p)) (hq_meas : Measurable q)
    (hp_nonneg : ∀ x y, 0 ≤ p x y) (hq_pos : ∀ y, 0 < q y)
    {κ : Kernel α β} [IsMarkovKernel κ] {Q : Measure β} [IsProbabilityMeasure Q]
    (hκ : ∀ x, κ x = μ.withDensity fun y ↦ ENNReal.ofReal (p x y))
    (hQ : Q = μ.withDensity fun y ↦ ENNReal.ofReal (q y))
    {P_X : Measure α} [IsProbabilityMeasure P_X]
    {F : Set α} (hF : MeasurableSet F) {x₀ : α} (hx₀ : x₀ ∈ F)
    {U : α → β → Prop} (hU : MeasurableSet {z : α × β | U z.1 z.2})
    {K_n : ℝ} (hK_nonneg : 0 ≤ K_n)
    (hK_bound : ∀ y, (∫ x, p x y ∂P_X) ≤ K_n * q y)
    {M : ℕ} (hM : 0 < M) :
    ∃ (enc : Fin M → α) (dec : β → Fin M),
      (∀ m, enc m ∈ F) ∧ Measurable dec ∧
      ((∑ m : Fin M, (κ (enc m)).real {y | dec y ≠ m}) / (M : ℝ)) ≤
        (∫ x, (κ x).real {y | ¬ U x y} ∂P_X) +
          K_n * (M : ℝ) * (∫ x, Q.real {y | U x y} ∂P_X) + P_X.real Fᶜ := by
  classical
  have : NeZero M := ⟨hM.ne'⟩
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hU_x : ∀ x, MeasurableSet {y | U x y} := fun x ↦
    hU.preimage (measurable_const.prodMk measurable_id)
  let patchEnc : (Fin M → α) → Fin M → α := fun c m ↦ if c m ∈ F then c m else x₀
  let errCodebook : (Fin M → α) → ℝ := fun c ↦
    (∑ m : Fin M, (κ (patchEnc c m)).real {y | thresholdDecoder U c y ≠ m}) / (M : ℝ)
  let μ_Pi : Measure (Fin M → α) := Measure.pi (fun _ : Fin M ↦ P_X)
  have hUx_meas : Measurable (fun x : α ↦ (κ x).real {y | ¬ U x y}) := by
    have h1 := κ.measurable_kernel_prodMk_left hU.compl
    exact ENNReal.measurable_toReal.comp h1
  have hUQ_meas : Measurable (fun x : α ↦ Q.real {y | U x y}) := by
    have h1 := (Kernel.const α Q).measurable_kernel_prodMk_left hU
    exact ENNReal.measurable_toReal.comp h1
  have hPair_meas : Measurable (fun z : α × α ↦ (κ z.1).real {y | U z.2 y}) := by
    have hU' : MeasurableSet {w : (α × α) × β | U w.1.2 w.2} :=
      hU.preimage ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
    have h1 := (κ.comap Prod.fst measurable_fst).measurable_kernel_prodMk_left hU'
    exact ENNReal.measurable_toReal.comp h1
  have hconf : ∀ x' : α,
      (∫ x, (κ x).real {y | U x' y} ∂P_X) ≤ K_n * Q.real {y | U x' y} :=
    rcu_pairwise_confusion hp_meas hq_meas hp_nonneg hq_pos hκ hQ hU hK_bound
  -- Pointwise bound on errCodebook c for every codebook c : Fin M → α
  have hpoint : ∀ c : Fin M → α, errCodebook c ≤ rcuUpperBound κ U F c := by
    intro c
    dsimp only [errCodebook, rcuUpperBound]
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun m _ ↦ ?_) hM_pos.le
    by_cases hcm : c m ∈ F
    · have hpatch : patchEnc c m = c m := by simp [patchEnc, hcm]
      have hind : Fᶜ.indicator (fun _ ↦ (1 : ℝ)) (c m) = 0 :=
        Set.indicator_of_notMem (by simpa using hcm) _
      rw [hpatch, hind, add_zero]
      have hsub : {y | thresholdDecoder U c y ≠ m} ⊆
          {y | ¬ U (c m) y} ∪ ⋃ m' ∈ Finset.univ.erase m, {y | U (c m') y} := by
        intro y hy
        by_cases hUm : U (c m) y
        · right
          simp only [Set.mem_iUnion, Finset.mem_erase, Finset.mem_univ, and_true, Set.mem_ofPred_eq]
          exact ⟨thresholdDecoder U c y, hy, thresholdDecoder_spec U c y ⟨m, hUm⟩⟩
        · exact Or.inl hUm
      calc (κ (c m)).real {y | thresholdDecoder U c y ≠ m}
          ≤ (κ (c m)).real ({y | ¬ U (c m) y} ∪
              ⋃ m' ∈ Finset.univ.erase m, {y | U (c m') y}) := measureReal_mono hsub
        _ ≤ (κ (c m)).real {y | ¬ U (c m) y} +
              (κ (c m)).real (⋃ m' ∈ Finset.univ.erase m, {y | U (c m') y}) :=
            measureReal_union_le _ _
        _ ≤ (κ (c m)).real {y | ¬ U (c m) y} +
              ∑ m' ∈ Finset.univ.erase m, (κ (c m)).real {y | U (c m') y} := by
            gcongr
            exact measureReal_biUnion_finset_le _ _
    · have hpatch : patchEnc c m = x₀ := by simp [patchEnc, hcm]
      have hind : Fᶜ.indicator (fun _ ↦ (1 : ℝ)) (c m) = 1 :=
        Set.indicator_of_mem (by simpa using hcm) _
      rw [hpatch, hind]
      have h1 : (κ x₀).real {y | thresholdDecoder U c y ≠ m} ≤ 1 := measureReal_le_one
      exact le_add_of_nonneg_of_le
        (add_nonneg measureReal_nonneg (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg)) h1
  -- Integrate the upper bound over μ_Pi using coordinate marginals
  let B : ℝ := (∫ x, (κ x).real {y | ¬ U x y} ∂P_X) +
      K_n * (M : ℝ) * (∫ x, Q.real {y | U x y} ∂P_X) + P_X.real Fᶜ
  have h_outage_int : ∀ m : Fin M,
      (∫ c, (κ (c m)).real {y | ¬ U (c m) y} ∂μ_Pi) =
        ∫ x, (κ x).real {y | ¬ U x y} ∂P_X := fun m ↦ by
    dsimp only [μ_Pi]
    have hmp := measurePreserving_eval (fun _ : Fin M ↦ P_X) m
    calc ∫ c, (κ (c m)).real {y | ¬ U (c m) y} ∂Measure.pi (fun _ : Fin M ↦ P_X)
        = ∫ x, (κ x).real {y | ¬ U x y}
            ∂(Measure.pi (fun _ : Fin M ↦ P_X)).map (Function.eval m) :=
          (integral_map hmp.measurable.aemeasurable hUx_meas.aestronglyMeasurable).symm
      _ = ∫ x, (κ x).real {y | ¬ U x y} ∂P_X := by rw [hmp.map_eq]
  have h_viol_int : ∀ m : Fin M,
      (∫ c, Fᶜ.indicator (fun _ ↦ (1 : ℝ)) (c m) ∂μ_Pi) = P_X.real Fᶜ := fun m ↦ by
    dsimp only [μ_Pi]
    have hmp := measurePreserving_eval (fun _ : Fin M ↦ P_X) m
    calc ∫ c, Fᶜ.indicator (fun _ ↦ (1 : ℝ)) (c m) ∂Measure.pi (fun _ : Fin M ↦ P_X)
        = ∫ x, Fᶜ.indicator (fun _ ↦ (1 : ℝ)) x
            ∂(Measure.pi (fun _ : Fin M ↦ P_X)).map (Function.eval m) :=
          (integral_map hmp.measurable.aemeasurable
            (measurable_const.indicator hF.compl).aestronglyMeasurable).symm
      _ = ∫ x, Fᶜ.indicator (fun _ ↦ (1 : ℝ)) x ∂P_X := by rw [hmp.map_eq]
      _ = P_X.real Fᶜ := by
          rw [integral_indicator hF.compl, setIntegral_const, smul_eq_mul, mul_one, measureReal_def]
  have h_pair_int : ∀ (m m' : Fin M) (hne : m' ≠ m),
      (∫ c, (κ (c m)).real {y | U (c m') y} ∂μ_Pi) ≤
        K_n * (∫ x, Q.real {y | U x y} ∂P_X) := by
    intro m m' hne
    let g : Fin 2 → Fin M := fun i ↦ if i = 0 then m else m'
    have hg : Function.Injective g := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [g, hne.symm]
    have hmap_pi : μ_Pi.map (fun c : Fin M → α ↦ fun i : Fin 2 ↦ c (g i)) =
        Measure.pi (fun _ : Fin 2 ↦ P_X) := by
      have hk := kernelPi_map_comp (fun _ : Fin M ↦ Kernel.const Unit P_X) hg
      have hk0 := Kernel.ext_iff.mp hk ()
      rw [Kernel.map_apply _ (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (g i))] at hk0
      simpa only [μ_Pi, kernelPi_apply, Kernel.const_apply] using hk0
    have hmp : MeasurePreserving (fun c : Fin M → α ↦ fun i : Fin 2 ↦ c (g i))
        μ_Pi (Measure.pi fun _ : Fin 2 ↦ P_X) :=
      ⟨measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (g i), hmap_pi⟩
    have hPair_pi_meas : Measurable (fun w : Fin 2 → α ↦ (κ (w 0)).real {y | U (w 1) y}) :=
      hPair_meas.comp ((measurable_pi_apply (X := fun _ : Fin 2 ↦ α) 0).prodMk
        (measurable_pi_apply (X := fun _ : Fin 2 ↦ α) 1))
    let e2 : (Fin 2 → α) ≃ᵐ α × α := MeasurableEquiv.finTwoArrow
    have hmap2 : (Measure.pi fun _ : Fin 2 ↦ P_X).map e2 = P_X.prod P_X := by
      refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
      rw [Measure.map_apply e2.measurable (hs.prod ht)]
      have hpre :
          e2 ⁻¹' (s ×ˢ t) = Set.pi Set.univ (fun i : Fin 2 ↦ if i = 0 then s else t) := by
        ext w
        simp only [Set.mem_preimage, MeasurableEquiv.finTwoArrow_apply, Set.mem_prod,
          Set.mem_pi, Set.mem_univ, forall_true_left, e2]
        refine ⟨fun h i ↦ ?_, fun h ↦ ⟨by simpa using h 0, by simpa using h 1⟩⟩
        fin_cases i <;> simp [h]
      rw [hpre, Measure.pi_pi, Fin.prod_univ_two]
      simp
    have hmp2 : MeasurePreserving e2 (Measure.pi fun _ : Fin 2 ↦ P_X) (P_X.prod P_X) :=
      ⟨e2.measurable, hmap2⟩
    have hstep1 : (∫ c, (κ (c m)).real {y | U (c m') y} ∂μ_Pi) =
        ∫ z : α × α, (κ z.1).real {y | U z.2 y} ∂(P_X.prod P_X) := by
      calc ∫ c, (κ (c m)).real {y | U (c m') y} ∂μ_Pi
          = ∫ w : Fin 2 → α, (κ (w 0)).real {y | U (w 1) y}
              ∂(μ_Pi.map (fun c i ↦ c (g i))) := by
            have := (integral_map (μ := μ_Pi) hmp.measurable.aemeasurable
              hPair_pi_meas.aestronglyMeasurable).symm
            simpa only [Function.comp_apply, g, ↓reduceIte, one_ne_zero] using this
        _ = ∫ w : Fin 2 → α, (κ (w 0)).real {y | U (w 1) y} ∂(Measure.pi fun _ : Fin 2 ↦ P_X) := by
            rw [hmp.map_eq]
        _ = ∫ z : α × α, (κ z.1).real {y | U z.2 y}
              ∂((Measure.pi fun _ : Fin 2 ↦ P_X).map e2) := by
            have := (integral_map (μ := Measure.pi fun _ : Fin 2 ↦ P_X)
              hmp2.measurable.aemeasurable hPair_meas.aestronglyMeasurable).symm
            simpa only [Function.comp_apply, e2, MeasurableEquiv.finTwoArrow_apply] using this
        _ = ∫ z : α × α, (κ z.1).real {y | U z.2 y} ∂(P_X.prod P_X) := by rw [hmp2.map_eq]
    rw [hstep1]
    have hint_prod2 : Integrable (fun z : α × α ↦ (κ z.1).real {y | U z.2 y}) (P_X.prod P_X) :=
      Integrable.of_bound hPair_meas.aestronglyMeasurable 1
        (Eventually.of_forall fun z ↦ by
          rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
    rw [integral_prod_symm _ hint_prod2]
    calc ∫ x', ∫ x, (κ x).real {y | U x' y} ∂P_X ∂P_X
        ≤ ∫ x', K_n * Q.real {y | U x' y} ∂P_X := by
          refine integral_mono ?_
            ((Integrable.of_bound hUQ_meas.aestronglyMeasurable 1
              (Eventually.of_forall fun x' ↦ by
                rw [Real.norm_of_nonneg measureReal_nonneg]
                exact measureReal_le_one)).const_mul K_n)
            hconf
          simpa only [] using hint_prod2.integral_prod_right
      _ = K_n * ∫ x', Q.real {y | U x' y} ∂P_X := integral_const_mul _ _
  -- Show ∫ c, rcuUpperBound κ U F c ∂μ_Pi ≤ B, hence ∃ c, errCodebook c ≤ B
  have h_out_int_c : ∀ m : Fin M,
      Integrable (fun c : Fin M → α ↦ (κ (c m)).real {y | ¬ U (c m) y}) μ_Pi := fun m ↦
    Integrable.of_bound (hUx_meas.comp (measurable_pi_apply m)).aestronglyMeasurable 1
      (Eventually.of_forall fun c ↦ by
        rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  have h_pair_int_c : ∀ m m' : Fin M,
      Integrable (fun c : Fin M → α ↦ (κ (c m)).real {y | U (c m') y}) μ_Pi := fun m m' ↦
    Integrable.of_bound
      ((hPair_meas.comp ((measurable_pi_apply (X := fun _ : Fin M ↦ α) m).prodMk
        (measurable_pi_apply (X := fun _ : Fin M ↦ α) m'))).aestronglyMeasurable)
      1 (Eventually.of_forall fun c ↦ by
        rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  have h_viol_int_c : ∀ m : Fin M,
      Integrable (fun c : Fin M → α ↦ Fᶜ.indicator (fun _ ↦ (1 : ℝ)) (c m)) μ_Pi := fun m ↦
    Integrable.of_bound
      ((measurable_const.indicator hF.compl).comp
        (measurable_pi_apply (X := fun _ : Fin M ↦ α) m)).aestronglyMeasurable
      1 (Eventually.of_forall fun c ↦ by
        rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)]
        by_cases hcm : c m ∈ Fᶜ <;> simp [hcm])
  have h_int_fsum : ∀ {ι : Type} (s : Finset ι) (f : ι → (Fin M → α) → ℝ),
      (∀ i ∈ s, Integrable (f i) μ_Pi) → Integrable (fun c ↦ ∑ i ∈ s, f i c) μ_Pi := by
    intro ι s f hf
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
  have h_val_fsum : ∀ {ι : Type} (s : Finset ι) (f : ι → (Fin M → α) → ℝ),
      (∀ i ∈ s, Integrable (f i) μ_Pi) →
      (∫ c, ∑ i ∈ s, f i c ∂μ_Pi) = ∑ i ∈ s, ∫ c, f i c ∂μ_Pi := by
    intro ι s f hf
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      calc ∫ c, f a c + ∑ i ∈ s, f i c ∂μ_Pi
          = (∫ c, f a c ∂μ_Pi) + ∫ c, ∑ i ∈ s, f i c ∂μ_Pi :=
            integral_add (hf a (Finset.mem_insert_self a s))
              (h_int_fsum s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        _ = (∫ c, f a c ∂μ_Pi) + ∑ i ∈ s, ∫ c, f i c ∂μ_Pi := by
            rw [ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]
  have hterm_int (m : Fin M) : Integrable
      (fun c : Fin M → α ↦ (κ (c m)).real {y | ¬ U (c m) y} +
        (∑ m' ∈ Finset.univ.erase m, (κ (c m)).real {y | U (c m') y}) +
        Fᶜ.indicator (fun _ ↦ (1 : ℝ)) (c m)) μ_Pi := by
    have hpair_sum_int : Integrable
        (fun c : Fin M → α ↦ ∑ m' ∈ Finset.univ.erase m, (κ (c m)).real {y | U (c m') y}) μ_Pi :=
      h_int_fsum (Finset.univ.erase m) (fun m' c ↦ (κ (c m)).real {y | U (c m') y})
        fun m' _ ↦ h_pair_int_c m m'
    exact ((h_out_int_c m).add hpair_sum_int).add (h_viol_int_c m)
  have hub_int : Integrable (rcuUpperBound κ U F) μ_Pi :=
    Integrable.div_const
      (h_int_fsum Finset.univ
        (fun m c ↦ (κ (c m)).real {y | ¬ U (c m) y} +
          (∑ m' ∈ Finset.univ.erase m, (κ (c m)).real {y | U (c m') y}) +
          Fᶜ.indicator (fun _ ↦ (1 : ℝ)) (c m))
        fun m _ ↦ hterm_int m) _
  have hub_le : (∫ c, rcuUpperBound κ U F c ∂μ_Pi) ≤ B := by
    simp only [rcuUpperBound]
    rw [integral_div, h_val_fsum _ _ fun m _ ↦ hterm_int m]
    refine div_le_of_le_mul₀ hM_pos.le (by positivity) ?_
    have hterm_le : ∀ m : Fin M,
        (∫ c, ((κ (c m)).real {y | ¬ U (c m) y} +
          (∑ m' ∈ Finset.univ.erase m, (κ (c m)).real {y | U (c m') y}) +
          Fᶜ.indicator (fun _ ↦ (1 : ℝ)) (c m)) ∂μ_Pi) ≤ B := by
      intro m
      have hpair_sum_int : Integrable
          (fun c : Fin M → α ↦ ∑ m' ∈ Finset.univ.erase m, (κ (c m)).real {y | U (c m') y}) μ_Pi :=
        h_int_fsum (Finset.univ.erase m) (fun m' c ↦ (κ (c m)).real {y | U (c m') y})
          fun m' _ ↦ h_pair_int_c m m'
      have h1 := integral_add ((h_out_int_c m).add hpair_sum_int) (h_viol_int_c m)
      simp only [Pi.add_apply] at h1
      have h2 := integral_add (h_out_int_c m) hpair_sum_int
      rw [h1, h2, h_val_fsum _ _ fun m' _ ↦ h_pair_int_c m m', h_outage_int m, h_viol_int m]
      have hsum_erase : (∑ m' ∈ Finset.univ.erase m,
          ∫ c, (κ (c m)).real {y | U (c m') y} ∂μ_Pi) ≤
          K_n * (M : ℝ) * (∫ x, Q.real {y | U x y} ∂P_X) := by
        calc ∑ m' ∈ Finset.univ.erase m, ∫ c, (κ (c m)).real {y | U (c m') y} ∂μ_Pi
            ≤ ∑ _m' ∈ Finset.univ.erase m, (K_n * ∫ x, Q.real {y | U x y} ∂P_X) :=
              Finset.sum_le_sum fun m' hm' ↦
                h_pair_int m m' (Finset.ne_of_mem_erase hm')
          _ = ((Finset.univ.erase m).card : ℝ) * (K_n * ∫ x, Q.real {y | U x y} ∂P_X) := by
              simp
          _ ≤ (M : ℝ) * (K_n * ∫ x, Q.real {y | U x y} ∂P_X) := by
              refine mul_le_mul_of_nonneg_right ?_
                (mul_nonneg hK_nonneg (integral_nonneg fun _ ↦ measureReal_nonneg))
              exact_mod_cast (Finset.card_erase_le.trans (by simp))
          _ = K_n * (M : ℝ) * (∫ x, Q.real {y | U x y} ∂P_X) := by ring
      dsimp only [B]
      linarith
    calc ∑ m : Fin M, ∫ c, ((κ (c m)).real {y | ¬ U (c m) y} +
          (∑ m' ∈ Finset.univ.erase m, (κ (c m)).real {y | U (c m') y}) +
          Fᶜ.indicator (fun _ ↦ (1 : ℝ)) (c m)) ∂μ_Pi
        ≤ ∑ _m : Fin M, B := Finset.sum_le_sum fun m _ ↦ hterm_le m
      _ = B * (M : ℝ) := by simp [mul_comm]
  have hex_c : ∃ c : Fin M → α, rcuUpperBound κ U F c ≤ B := by
    by_contra hnot
    push Not at hnot
    have hdiff_pos : 0 < ∫ c, (rcuUpperBound κ U F c - B) ∂μ_Pi := by
      rw [MeasureTheory.integral_pos_iff_support_of_nonneg_ae
        (Eventually.of_forall fun c ↦ sub_nonneg.mpr (hnot c).le)
        (hub_int.sub (integrable_const B))]
      have hsupp : Function.support (fun c : Fin M → α ↦ rcuUpperBound κ U F c - B) = Set.univ := by
        ext c
        simp only [Function.mem_support, ne_eq, sub_eq_zero, Set.mem_univ, iff_true]
        linarith [hnot c]
      rw [hsupp, measure_univ]
      exact zero_lt_one
    rw [integral_sub hub_int (integrable_const B), integral_const] at hdiff_pos
    have huniv : μ_Pi.real univ = 1 := by simp [measureReal_def]
    rw [huniv, one_smul] at hdiff_pos
    linarith
  rcases hex_c with ⟨c, hc⟩
  refine ⟨patchEnc c, thresholdDecoder U c, ?_, measurable_thresholdDecoder U hU_x c,
    (hpoint c).trans hc⟩
  intro m
  dsimp only [patchEnc]
  split_ifs with hcm
  · exact hcm
  · exact hx₀

/-- **Modified Dependence Testing (DT) Bound (`theorem:dt-modified`, `\eqref{eq:dt_mod}`)**:
specializing `rcu_threshold_bound` to the information-density threshold
`U x y := infoDensityBase2 p q x y > Real.logb 2 γ_n`. -/
theorem modified_dt_bound {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure β} {p : α → β → ℝ} {q : β → ℝ}
    (hp_meas : Measurable (Function.uncurry p)) (hq_meas : Measurable q)
    (hp_nonneg : ∀ x y, 0 ≤ p x y) (hq_pos : ∀ y, 0 < q y)
    {κ : Kernel α β} [IsMarkovKernel κ] {Q : Measure β} [IsProbabilityMeasure Q]
    (hκ : ∀ x, κ x = μ.withDensity fun y ↦ ENNReal.ofReal (p x y))
    (hQ : Q = μ.withDensity fun y ↦ ENNReal.ofReal (q y))
    {P_X : Measure α} [IsProbabilityMeasure P_X]
    {F : Set α} (hF : MeasurableSet F) {x₀ : α} (hx₀ : x₀ ∈ F)
    {K_n : ℝ} (hK_nonneg : 0 ≤ K_n)
    (hK_bound : ∀ y, (∫ x, p x y ∂P_X) ≤ K_n * q y)
    {M : ℕ} (hM : 0 < M) (γ_n : ℝ) :
    ∃ (enc : Fin M → α) (dec : β → Fin M),
      (∀ m, enc m ∈ F) ∧ Measurable dec ∧
      ((∑ m : Fin M, (κ (enc m)).real {y | dec y ≠ m}) / (M : ℝ)) ≤
        (∫ x, (κ x).real {y | infoDensityBase2 p q x y ≤ Real.logb 2 γ_n} ∂P_X) +
          K_n * (M : ℝ) * (∫ x, Q.real {y | infoDensityBase2 p q x y > Real.logb 2 γ_n} ∂P_X) +
          P_X.real Fᶜ := by
  have hU : MeasurableSet
      {z : α × β | Real.logb 2 γ_n < infoDensityBase2 p q z.1 z.2} :=
    measurableSet_lt measurable_const
      ((Real.measurable_log.comp (hp_meas.div (hq_meas.comp measurable_snd))).div_const
        (Real.log 2))
  simpa only [not_lt] using
    rcu_threshold_bound (U := fun x y ↦ Real.logb 2 γ_n < infoDensityBase2 p q x y)
      hp_meas hq_meas hp_nonneg hq_pos hκ hQ hF hx₀ hU hK_nonneg hK_bound hM

/-! ### Berry–Esseen Gaussian and exponential tail bounds -/

/-- Two-sided Berry–Esseen bound for a sum of `n` independent random variables
$S_n = \sum_{j=0}^{n-1} Z_j$ with means $\mu_j$, variances $\sigma_j^2$, and absolute centered
third moments $\rho_j = \mathbb{E}[|Z_j - \mu_j|^3]$ (`[Polyanskiy.2010, Theorem 44]`):
$$\left|\Pr\left[\sum_{j=0}^{n-1} Z_j \le t\right] -
Q\left(\frac{\sum_{j=0}^{n-1} \mu_j - t}{\sqrt{\sum_{j=0}^{n-1} \sigma_j^2}}\right)\right|
\le \frac{27 \sum_{j=0}^{n-1} \rho_j}{\left(\sum_{j=0}^{n-1} \sigma_j^2\right)^{3/2}}.$$ -/
theorem berryEsseen_sum_le_bounds {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} (Z : ℕ → Ω → ℝ)
    (hZ : ∀ j < n, Measurable (Z j))
    (hind : iIndepFun ((Finset.range n).restrict Z) P)
    (hint3 : ∀ j < n, Integrable (fun ω ↦ |Z j ω - ∫ ω', Z j ω' ∂P| ^ 3) P)
    (hV : 0 < ∑ j ∈ Finset.range n, ∫ ω, (Z j ω - ∫ ω', Z j ω' ∂P) ^ 2 ∂P)
    (t : ℝ) :
    |P.real {ω | ∑ j ∈ Finset.range n, Z j ω ≤ t} -
      gaussianQ (((∑ j ∈ Finset.range n, ∫ ω', Z j ω' ∂P) - t) /
        Real.sqrt (∑ j ∈ Finset.range n, ∫ ω, (Z j ω - ∫ ω', Z j ω' ∂P) ^ 2 ∂P))| ≤
      27 * (∑ j ∈ Finset.range n, ∫ ω, |Z j ω - ∫ ω', Z j ω' ∂P| ^ 3 ∂P) /
        (Real.sqrt (∑ j ∈ Finset.range n, ∫ ω, (Z j ω - ∫ ω', Z j ω' ∂P) ^ 2 ∂P)) ^ 3 := by
  let μ_j : ℕ → ℝ := fun j ↦ ∫ ω', Z j ω' ∂P
  let W : ℕ → Ω → ℝ := fun j ω ↦ Z j ω - μ_j j
  have hW_aem : ∀ j < n, AEMeasurable (W j) P := fun j hj ↦
    (hZ j hj).sub_const _ |>.aemeasurable
  have hindW : iIndepFun ((Finset.range n).restrict W) P := by
    have heq : (Finset.range n).restrict W =
        fun i : Finset.range n ↦ (fun x ↦ x - μ_j i.1) ∘ ((Finset.range n).restrict Z i) := by
      ext i ω; rfl
    rw [heq]
    exact hind.comp (fun i x ↦ x - μ_j i.1) (fun i ↦ measurable_id.sub_const _)
  have hint3W : ∀ j < n, Integrable (fun ω ↦ |W j ω| ^ 3) P := hint3
  have hmeanW : ∀ j < n, ∫ ω, W j ω ∂P = 0 := fun j hj ↦ by
    have hintW1 : Integrable (W j) P := by
      refine Integrable.mono' ((integrable_const (1 : ℝ)).add (hint3W j hj))
        (hW_aem j hj).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
      simp only [Pi.add_apply, Real.norm_eq_abs]
      nlinarith [abs_nonneg (W j ω), sq_nonneg (W j ω), sq_nonneg (|W j ω| - 1)]
    have heqZ : Z j = fun ω ↦ W j ω + μ_j j := by ext ω; simp [W]
    have hint1 : Integrable (Z j) P := by
      rw [heqZ]; exact hintW1.add (integrable_const _)
    simp [W, μ_j, integral_sub hint1 (integrable_const _)]
  have hBE := sSup_abs_measureReal_sum_le_sub_cdf_gaussianReal_le_div
    hW_aem hindW hint3W hmeanW hV
  let μ_sum : ℝ := ∑ j ∈ Finset.range n, μ_j j
  let V : ℝ := ∑ j ∈ Finset.range n, ∫ ω, (W j ω) ^ 2 ∂P
  let x : ℝ := t - μ_sum
  have hsV : 0 < Real.sqrt V := Real.sqrt_pos.mpr hV
  have hevent : {ω | ∑ j ∈ Finset.range n, Z j ω ≤ t} =
      {ω | (Real.sqrt V)⁻¹ * ∑ j ∈ Finset.range n, W j ω ≤ x / Real.sqrt V} := by
    ext ω
    simp only [Set.mem_ofPred_eq, W, μ_sum, x, Finset.sum_sub_distrib, div_eq_inv_mul]
    rw [mul_le_mul_iff_of_pos_left (inv_pos.mpr hsV)]
    constructor <;> intro h <;> linarith
  have hcdf : cdf (gaussianReal 0 1) (x / Real.sqrt V) =
      gaussianQ ((μ_sum - t) / Real.sqrt V) := by
    have hneg : x / Real.sqrt V = -((μ_sum - t) / Real.sqrt V) := by
      dsimp only [x]; ring
    rw [hneg, ← gaussianQ_eq_cdf_neg]
  rw [hevent, ← hcdf]
  exact (le_csSup (s := Set.range fun u ↦
      |P.real {ω | (Real.sqrt V)⁻¹ * ∑ j ∈ Finset.range n, W j ω ≤ u} -
        cdf (gaussianReal 0 1) u|)
    ⟨2, by
      rintro _ ⟨u, rfl⟩
      dsimp only
      exact abs_le.mpr
        ⟨by linarith [measureReal_nonneg (μ := P)
              (s := {ω | (Real.sqrt V)⁻¹ * ∑ j ∈ Finset.range n, W j ω ≤ u}),
            cdf_le_one (gaussianReal 0 1) u],
         by linarith [measureReal_le_one (μ := P)
              (s := {ω | (Real.sqrt V)⁻¹ * ∑ j ∈ Finset.range n, W j ω ≤ u}),
            cdf_nonneg (gaussianReal 0 1) u]⟩⟩
    ⟨x / Real.sqrt V, rfl⟩).trans hBE

/-- **Exponential Tail Bound via Berry–Esseen (`[Polyanskiy.2010, Lemma 47]`, `main.tex:597`)**:
if a random variable $I$ satisfies the uniform Gaussian CDF approximation
$$|\Pr[I \le u] - (1 - Q((u - μ)/\sigma))| \le \eta \quad (\forall u \in \mathbb{R})$$
with $\sigma > 0$ and $\eta \ge 0$, then for every $t \in \mathbb{R}$ and every measurable set
$E \subseteq \{I > t\}$,
$$\int_E 2^{-I}\,d\mathbb{P} \le 2^{-t} \left(\frac{2}{\sqrt{2\pi}\,\sigma} + 4\eta\right).$$ -/
theorem berryEsseen_exponential_tail_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {I : Ω → ℝ} (hI : Measurable I)
    {μ σ η : ℝ} (hσ : 0 < σ) (hη : 0 ≤ η)
    (hCDF : ∀ u : ℝ, |P.real {ω | I ω ≤ u} - (1 - gaussianQ ((u - μ) / σ))| ≤ η)
    (t : ℝ) :
    ∫ ω in {ω | t < I ω}, (2 : ℝ) ^ (-I ω) ∂P ≤
      (2 : ℝ) ^ (-t) * (2 / (Real.sqrt (2 * Real.pi) * σ) + 4 * η) := by
  let S : ℕ → Set Ω := fun k ↦ {ω | t + (k : ℝ) < I ω ∧ I ω ≤ t + ((k + 1 : ℕ) : ℝ)}
  have hS_meas : ∀ k, MeasurableSet (S k) := fun k ↦
    (measurableSet_lt measurable_const hI).inter (measurableSet_le hI measurable_const)
  have hS_disj : Pairwise fun i j ↦ Disjoint (S i) (S j) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro ω hωi hωj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have : (i + 1 : ℕ) ≤ j := hlt
      have : ((i + 1 : ℕ) : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr this
      linarith [hωi.2, hωj.1]
    · have : (j + 1 : ℕ) ≤ i := hgt
      have : ((j + 1 : ℕ) : ℝ) ≤ (i : ℝ) := Nat.cast_le.mpr this
      linarith [hωj.2, hωi.1]
  have hunion : {ω | t < I ω} = ⋃ k : ℕ, S k := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, S]
    constructor
    · intro hlt
      let m : ℕ := ⌊I ω - t⌋₊
      have hm_le : (m : ℝ) ≤ I ω - t := Nat.floor_le (by linarith)
      have hm_lt : I ω - t < (m : ℝ) + 1 := Nat.lt_floor_add_one (I ω - t)
      by_cases hgt : t + (m : ℝ) < I ω
      · refine ⟨m, hgt, ?_⟩
        have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
        linarith
      · have heq : I ω = t + (m : ℝ) := by linarith
        have hm_pos : 0 < m := by
          have : (0 : ℝ) < (m : ℝ) := by linarith
          exact_mod_cast this
        refine ⟨m - 1, ?_, ?_⟩
        · have hsub : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
            rw [Nat.cast_sub (Nat.succ_le_of_lt hm_pos)]; push_cast; ring
          linarith
        · have hadd : ((m - 1 + 1 : ℕ) : ℝ) = (m : ℝ) := by
            rw [Nat.sub_add_cancel (Nat.succ_le_of_lt hm_pos)]
          linarith
    · rintro ⟨k, h1, _⟩
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      linarith
  have hE_meas : MeasurableSet {ω | t < I ω} := measurableSet_lt measurable_const hI
  have hint_all : IntegrableOn (fun ω ↦ (2 : ℝ) ^ (-I ω)) {ω | t < I ω} P := by
    refine IntegrableOn.of_bound (measure_lt_top P _)
      (Measurable.aestronglyMeasurable (by fun_prop))
      ((2 : ℝ) ^ (-t)) ?_
    rw [ae_restrict_iff' hE_meas]
    refine Eventually.of_forall fun ω hω ↦ ?_
    rw [Real.norm_of_nonneg (Real.rpow_nonneg zero_le_two _)]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg (le_of_lt hω))
  have hSk_le : ∀ k : ℕ, P.real (S k) ≤ 1 / (Real.sqrt (2 * Real.pi) * σ) + 2 * η := by
    intro k
    let u₁ : ℝ := t + (k : ℝ)
    let u₂ : ℝ := t + ((k + 1 : ℕ) : ℝ)
    have hsub_eq : S k = {ω | I ω ≤ u₂} \ {ω | I ω ≤ u₁} := by
      ext ω; simp [S, u₁, u₂, not_le, and_comm]
    have hsub_ss : {ω | I ω ≤ u₁} ⊆ {ω | I ω ≤ u₂} := fun ω hω ↦ by
      have : u₁ ≤ u₂ := by dsimp only [u₁, u₂]; push_cast; linarith
      exact hω.trans this
    rw [hsub_eq, measureReal_sdiff (μ := P) hsub_ss (measurableSet_le hI measurable_const)]
    have h1 := (abs_le.mp (hCDF u₂)).2
    have h2 := (abs_le.mp (hCDF u₁)).1
    let a : ℝ := (u₁ - μ) / σ
    let b : ℝ := (u₂ - μ) / σ
    have hab : a < b := by
      apply div_lt_div_of_pos_right _ hσ
      dsimp only [u₁, u₂]; push_cast; linarith
    have hmvt : gaussianQ a - gaussianQ b ≤ 1 / (Real.sqrt (2 * Real.pi) * σ) := by
      obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope gaussianQ
        (fun x ↦ -gaussianPDFReal 0 1 x) hab continuous_gaussianQ.continuousOn
        (fun x _ ↦ hasDerivAt_gaussianQ x)
      have hba : b - a = 1 / σ := by
        dsimp only [a, b, u₁, u₂]; push_cast; field_simp [hσ.ne']; ring
      have hdiff : gaussianQ a - gaussianQ b = gaussianPDFReal 0 1 c * (1 / σ) := by
        have hmul : -gaussianPDFReal 0 1 c * (b - a) = gaussianQ b - gaussianQ a := by
          rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hab.ne')]
        rw [← hba]; linarith
      have hpdf_le : gaussianPDFReal 0 1 c ≤ 1 / Real.sqrt (2 * Real.pi) := by
        simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
        have hexp : Real.exp (-c ^ 2 / 2) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg c])
        calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-c ^ 2 / 2)
            ≤ (Real.sqrt (2 * Real.pi))⁻¹ * 1 :=
              mul_le_mul_of_nonneg_left hexp (by positivity)
          _ = 1 / Real.sqrt (2 * Real.pi) := by ring
      rw [hdiff]
      calc gaussianPDFReal 0 1 c * (1 / σ)
          ≤ (1 / Real.sqrt (2 * Real.pi)) * (1 / σ) :=
            mul_le_mul_of_nonneg_right hpdf_le (by positivity)
        _ = 1 / (Real.sqrt (2 * Real.pi) * σ) := by ring
    linarith
  let C : ℝ := 1 / (Real.sqrt (2 * Real.pi) * σ) + 2 * η
  have hC_nonneg : 0 ≤ C := by positivity
  have hterm : ∀ k : ℕ, ∫ ω in S k, (2 : ℝ) ^ (-I ω) ∂P ≤
      (2 : ℝ) ^ (-t) * C * ((1 / 2 : ℝ) ^ k) := by
    intro k
    have hint_k : IntegrableOn (fun ω ↦ (2 : ℝ) ^ (-I ω)) (S k) P :=
      hint_all.mono_set (by rw [hunion]; exact Set.subset_iUnion S k)
    calc ∫ ω in S k, (2 : ℝ) ^ (-I ω) ∂P
        ≤ ∫ _ω in S k, (2 : ℝ) ^ (-(t + (k : ℝ))) ∂P := by
          refine setIntegral_mono_on hint_k
            (integrableOn_const (hs := measure_ne_top P _)) (hS_meas k) fun ω hω ↦ ?_
          exact Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg hω.1.le)
      _ = (2 : ℝ) ^ (-(t + (k : ℝ))) * P.real (S k) := by
          rw [setIntegral_const, smul_eq_mul, mul_comm, measureReal_def]
      _ ≤ (2 : ℝ) ^ (-(t + (k : ℝ))) * C :=
          mul_le_mul_of_nonneg_left (hSk_le k) (Real.rpow_nonneg zero_le_two _)
      _ = (2 : ℝ) ^ (-t) * C * ((1 / 2 : ℝ) ^ k) := by
          rw [show -(t + (k : ℝ)) = -t - (k : ℝ) by ring,
            Real.rpow_sub zero_lt_two, Real.rpow_natCast, div_eq_mul_inv, ← inv_pow,
            show (1 / 2 : ℝ) = 2⁻¹ from one_div 2]
          exact mul_right_comm ((2 : ℝ) ^ (-t)) ((2⁻¹ : ℝ) ^ k) C
  have hsum_eq : ∫ ω in {ω | t < I ω}, (2 : ℝ) ^ (-I ω) ∂P =
      ∑' k : ℕ, ∫ ω in S k, (2 : ℝ) ^ (-I ω) ∂P := by
    rw [hunion] at hint_all ⊢
    exact integral_iUnion hS_meas hS_disj hint_all
  have hsummable_rhs : Summable (fun k : ℕ ↦ (2 : ℝ) ^ (-t) * C * ((1 / 2 : ℝ) ^ k)) :=
    (summable_geometric_two).mul_left _
  have hsummable_lhs : Summable (fun k : ℕ ↦ ∫ ω in S k, (2 : ℝ) ^ (-I ω) ∂P) :=
    Summable.of_nonneg_of_le
      (fun k ↦ setIntegral_nonneg (hS_meas k) fun _ _ ↦ Real.rpow_nonneg zero_le_two _)
      hterm hsummable_rhs
  rw [hsum_eq]
  calc ∑' k : ℕ, ∫ ω in S k, (2 : ℝ) ^ (-I ω) ∂P
      ≤ ∑' k : ℕ, (2 : ℝ) ^ (-t) * C * ((1 / 2 : ℝ) ^ k) :=
        Summable.tsum_le_tsum hterm hsummable_lhs hsummable_rhs
    _ = (2 : ℝ) ^ (-t) * C * ∑' k : ℕ, (1 / 2 : ℝ) ^ k := tsum_mul_left
    _ = (2 : ℝ) ^ (-t) * C * 2 := by rw [tsum_geometric_two]
    _ = (2 : ℝ) ^ (-t) * (2 / (Real.sqrt (2 * Real.pi) * σ) + 4 * η) := by
        dsimp only [C]; ring

end Papers.arxiv_2202_02110
