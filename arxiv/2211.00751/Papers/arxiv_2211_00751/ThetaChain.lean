module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rinaldo B. Schinazi, "Collective behavior
   under catastrophes", arXiv:2211.00751 (v1), https://arxiv.org/abs/2211.00751. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Kernel.Basic
public import Mathlib.Probability.Kernel.Composition.Comp
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Probability.Kernel.Invariance
public import Papers.arxiv_2211_00751.Model
public import Papers.arxiv_2211_00751.Renewal

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Moments.Determinacy

/-!
# Markov transition kernel, weak convergence, generating functions, and step c.d.f. of $\Theta_t(u)$

Formalization of Section 5 of Rinaldo B. Schinazi, *Collective evolution under catastrophes*
(`arXiv:2211.00751`, `main.tex`, lines 420–477 and 498–500):

* `thetaKernel`, `map_thetaProcess_eq_kernel_pow`, and `thetaKernel_comp_map_thetaProcess`:
  one-step Markov kernel $\theta \mapsto p\,\delta_{u\theta} + (1 - p)\,\delta_u$ and $t$-step
  Chapman–Kolmogorov law.
* `thetaLimitLaw`, `tendsto_cdf_thetaProcess`, `tendsto_probabilityMeasure_thetaProcess`, and
  `tendsto_probabilityMeasure_thetaProcess_general`:
  limiting law of $u^G$ ($G$ shifted geometric with parameter $1 - p$), pointwise c.d.f.
  convergence, and weak convergence in `MeasureTheory.ProbabilityMeasure ℝ`.
* `integral_rpow_thetaStep`, `integral_rpow_thetaProcess_one`, `integral_rpow_thetaLimitLaw`,
  `integral_rpow_thetaLimitLaw_eq_step`, `integral_rpow_thetaProcess_one_eq_thetaLimitLaw`,
  `thetaKernel_invariant_thetaLimitLaw`, `thetaProcess_stationary_of_thetaLimitLaw`, and
  `map_thetaProcess_one_eq_thetaLimitLaw_of_pgf`:
  generating-function stationarity and invariance of the law of $u^G$.
* `existsUnique_thetaStepIndex`, `thetaStepIndex`, `cdf_thetaLimitLaw_eq_pow`,
  `differentiableAt_cdf_thetaLimitLaw`, `differentiableAt_cdf_thetaLimitLaw_zero_iff`,
  `not_differentiableAt_cdf_thetaLimitLaw_zero_of_le`,
  `not_differentiableAt_cdf_thetaLimitLaw_zero_counterexample`,
  `not_differentiableAt_cdf_thetaLimitLaw_pow`, and `differentiableAt_cdf_thetaLimitLaw_iff`:
  step c.d.f. $F(x) = p^{k(x) - 1}$ on $(0, 1)$, differentiability with derivative $0$ away from
  $\{0\} \cup \{u^k : k \ge 1\}$, differentiability at $0$ if and only if $p < u$ (including
  non-differentiability at $0$ when $u \le p$ and the $p = u = 1/2$ witness), jump
  discontinuities at every $u^k$ ($k \ge 1$), and the complete sharp differentiability
  biconditional.
* `thetaProcess_nonvacuity`: unconditional joint-hypothesis witness on $\mathbb{R} \times
  (\mathbb{N} \to \mathrm{Bool})$.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2211_00751

/-! ### Markov transition kernel and $t$-step distribution of $\Theta_t(u)$ -/

/-- One-step Markov transition kernel of $(\Theta_t(u))_{t \ge 0}$, mapping $\theta \in \mathbb{R}$
to the Bernoulli measure $p\,\delta_{u\theta} + (1 - p)\,\delta_u$. -/
noncomputable def thetaKernel (p : unitInterval) (u : ℝ) : ProbabilityTheory.Kernel ℝ ℝ where
  toFun θ := ProbabilityTheory.bernoulliMeasure (u * θ) u p
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    simp only [ProbabilityTheory.bernoulliMeasure_def, add_apply, smul_apply,
      Measure.dirac_apply' _ hs]
    exact ((measurable_one.indicator ((measurable_const.mul measurable_id) hs)).const_smul
      (unitInterval.toNNReal p)).add measurable_const

/-- Evaluation of `thetaKernel p u` at a state `θ : ℝ`. -/
@[simp] theorem thetaKernel_apply (p : unitInterval) (u θ : ℝ) :
    thetaKernel p u θ = ProbabilityTheory.bernoulliMeasure (u * θ) u p := by
  rw [thetaKernel]; rfl

instance isMarkovKernel_thetaKernel (p : unitInterval) (u : ℝ) :
    IsMarkovKernel (thetaKernel p u) := ⟨fun θ => by rw [thetaKernel_apply]; infer_instance⟩

/-- Pathwise representation of $\Theta_t(u)$ from an arbitrary initial state $\theta_0$:
if no catastrophe occurred up to time $t$ then $\Theta_t(u) = u^t \theta_0$, and otherwise
$\Theta_t(u) = u^{t + 1 - T_{N(t)}}$. -/
theorem thetaProcess_eq_ite_pow (u θ₀ : ℝ) (B : ℕ → Bool) (t : ℕ) :
    thetaProcess u θ₀ B t =
      if lastCatastropheTime B t = 0 then u ^ t * θ₀
      else u ^ (t + 1 - lastCatastropheTime B t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hle := lastCatastropheTime_le B t
    cases hBt : B t
    · simp [thetaProcess_succ, lastCatastropheTime_succ, hBt]
    · simp only [thetaProcess_succ, lastCatastropheTime_succ, hBt, ↓reduceIte,
        Bool.true_eq_false, ih]
      split_ifs <;> [rw [pow_succ', mul_assoc]; (rw [← pow_succ']; congr 1; omega)]

private theorem measurable_thetaProcess_seq (u θ₀ : ℝ) (t : ℕ) :
    Measurable fun B : ℕ → Bool => thetaProcess u θ₀ B t := by
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
    simp only [thetaProcess_succ]
    exact Measurable.ite ((measurableSet_singleton true).preimage (measurable_pi_apply t))
      (measurable_const.mul ih) measurable_const

private noncomputable def thetaLawMixture (p : unitInterval) (u θ₀ : ℝ) (t : ℕ) : Measure ℝ :=
  ENNReal.ofReal ((p : ℝ) ^ t) • Measure.dirac (u ^ t * θ₀) +
    ∑ k ∈ Finset.Icc 1 t, ENNReal.ofReal ((1 - (p : ℝ)) * (p : ℝ) ^ (k - 1)) • Measure.dirac (u ^ k)

private lemma pow_add_sum_Icc_geometric (r : ℝ) (t : ℕ) :
    r ^ t + ∑ k ∈ Finset.Icc 1 t, (1 - r) * r ^ (k - 1) = 1 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le t)), Nat.add_sub_cancel]
    linarith [show r ^ (t + 1) + (1 - r) * r ^ t = r ^ t by ring]

private lemma coe_toNNReal_unitInterval (p : unitInterval) :
    (unitInterval.toNNReal p : ℝ≥0∞) = ENNReal.ofReal (p : ℝ) := by rw [ENNReal.coe_nnreal_eq]; rfl

private lemma thetaKernel_comp_dirac (p : unitInterval) (u x : ℝ) :
    (thetaKernel p u) ∘ₘ Measure.dirac x =
      ENNReal.ofReal (p : ℝ) • Measure.dirac (u * x) +
        ENNReal.ofReal (1 - (p : ℝ)) • Measure.dirac u := by
  rw [Measure.dirac_bind (thetaKernel p u).measurable x, thetaKernel_apply,
    ProbabilityTheory.bernoulliMeasure_def]
  ext s _; simp only [add_apply, smul_apply, ENNReal.smul_def, smul_eq_mul,
    coe_toNNReal_unitInterval, unitInterval.coe_symm_eq]

private lemma thetaKernel_comp_finset_sum {ι : Type*} (p : unitInterval) (u : ℝ) (s : Finset ι)
    (f : ι → Measure ℝ) :
    (thetaKernel p u) ∘ₘ (∑ i ∈ s, f i) = ∑ i ∈ s, (thetaKernel p u) ∘ₘ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Measure.bind_zero_left]
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Measure.comp_add, ih]

private lemma sum_Icc_dirac_shift (p : unitInterval) (u : ℝ) (m : ℕ) :
    ENNReal.ofReal ((1 - (p : ℝ)) * (p : ℝ) ^ (1 - 1)) • Measure.dirac (u ^ 1) +
      (∑ k ∈ Finset.Icc 1 m,
        ENNReal.ofReal ((1 - (p : ℝ)) * (p : ℝ) ^ k) • Measure.dirac (u ^ (k + 1))) =
    ∑ j ∈ Finset.Icc 1 (m + 1),
      ENNReal.ofReal ((1 - (p : ℝ)) * (p : ℝ) ^ (j - 1)) • Measure.dirac (u ^ j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le m)),
      Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le (m + 1))), ← add_assoc, ih]; simp

private lemma kernel_pow_comp_dirac_eq_mixture (p : unitInterval) (u θ₀ : ℝ) (t : ℕ) :
    ((thetaKernel p u ^ t : ProbabilityTheory.Kernel ℝ ℝ) ∘ₘ Measure.dirac θ₀) =
      thetaLawMixture p u θ₀ t := by
  induction t with
  | zero => change Kernel.id ∘ₘ Measure.dirac θ₀ = thetaLawMixture p u θ₀ 0; simp [thetaLawMixture]
  | succ t ih =>
    rw [pow_succ']; change (thetaKernel p u ∘ₖ (thetaKernel p u ^ t)) ∘ₘ Measure.dirac θ₀ = _
    rw [← Measure.comp_assoc, ih]; unfold thetaLawMixture
    rw [Measure.comp_add, Measure.comp_smul, thetaKernel_comp_finset_sum]
    simp_rw [Measure.comp_smul, thetaKernel_comp_dirac]
    have hp0 : 0 ≤ (p : ℝ) := p.2.1
    have h1p0 : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
    have hhead : ENNReal.ofReal ((p : ℝ) ^ t) •
        (ENNReal.ofReal (p : ℝ) • Measure.dirac (u * (u ^ t * θ₀)) +
          ENNReal.ofReal (1 - (p : ℝ)) • Measure.dirac u) =
        ENNReal.ofReal ((p : ℝ) ^ (t + 1)) • Measure.dirac (u ^ (t + 1) * θ₀) +
          ENNReal.ofReal ((p : ℝ) ^ t * (1 - (p : ℝ))) • Measure.dirac u := by
      rw [smul_add, smul_smul, smul_smul, ← ENNReal.ofReal_mul (pow_nonneg hp0 t),
        ← pow_succ, ← mul_assoc, ← pow_succ', ← ENNReal.ofReal_mul (pow_nonneg hp0 t)]
    have htail_term : ∀ k ∈ Finset.Icc 1 t,
        ENNReal.ofReal ((1 - (p : ℝ)) * (p : ℝ) ^ (k - 1)) •
          (ENNReal.ofReal (p : ℝ) • Measure.dirac (u * u ^ k) +
            ENNReal.ofReal (1 - (p : ℝ)) • Measure.dirac u) =
        ENNReal.ofReal ((1 - (p : ℝ)) * (p : ℝ) ^ k) • Measure.dirac (u ^ (k + 1)) +
          ENNReal.ofReal ((1 - (p : ℝ)) * ((1 - (p : ℝ)) * (p : ℝ) ^ (k - 1))) •
            Measure.dirac u := by
      intro k hk; rcases Finset.mem_Icc.mp hk with ⟨hk1, _⟩
      have hnn : 0 ≤ (1 - (p : ℝ)) * (p : ℝ) ^ (k - 1) := mul_nonneg h1p0 (pow_nonneg hp0 _)
      have hpk : (p : ℝ) ^ (k - 1) * (p : ℝ) = (p : ℝ) ^ k := by
        cases k with | zero => omega | succ m => simp [pow_succ]
      rw [smul_add, smul_smul, smul_smul, ← ENNReal.ofReal_mul hnn,
        mul_assoc, hpk, ← pow_succ', ← ENNReal.ofReal_mul hnn, mul_comm _ (1 - (p : ℝ))]
    have hu_coeff :
        ENNReal.ofReal ((p : ℝ) ^ t * (1 - (p : ℝ))) • Measure.dirac u +
          (∑ k ∈ Finset.Icc 1 t,
            ENNReal.ofReal ((1 - (p : ℝ)) * ((1 - (p : ℝ)) * (p : ℝ) ^ (k - 1))) •
              Measure.dirac u) =
        ENNReal.ofReal ((1 - (p : ℝ)) * (p : ℝ) ^ (1 - 1)) • Measure.dirac (u ^ 1) := by
      have hnn_sum : ∀ k ∈ Finset.Icc 1 t,
          0 ≤ (1 - (p : ℝ)) * ((1 - (p : ℝ)) * (p : ℝ) ^ (k - 1)) :=
        fun k _ => mul_nonneg h1p0 (mul_nonneg h1p0 (pow_nonneg hp0 _))
      rw [← Finset.sum_smul, ← add_smul, ← ENNReal.ofReal_sum_of_nonneg hnn_sum,
        ← ENNReal.ofReal_add (mul_nonneg (pow_nonneg hp0 t) h1p0) (Finset.sum_nonneg hnn_sum),
        ← Finset.mul_sum, mul_comm ((p : ℝ) ^ t), ← mul_add,
        pow_add_sum_Icc_geometric (p : ℝ) t]; simp
    rw [hhead, Finset.sum_congr rfl htail_term, Finset.sum_add_distrib, ← add_assoc,
      add_assoc _ _ (∑ k ∈ Finset.Icc 1 t, _), add_comm (∑ k ∈ Finset.Icc 1 t, _) _, ← add_assoc,
      add_assoc _ (ENNReal.ofReal ((p : ℝ) ^ t * _) • _), hu_coeff, add_assoc, sum_Icc_dirac_shift]

private lemma thetaProcess_of_age_eq {u θ₀ : ℝ} {B : ℕ → Bool} {t k : ℕ}
    (hA : t + 1 - lastCatastropheTime B t = k) :
    thetaProcess u θ₀ B t = if k ≤ t then u ^ k else u ^ t * θ₀ := by
  have hle := lastCatastropheTime_le B t
  rw [thetaProcess_eq_ite_pow]; split_ifs with h0 hk hk
  · omega
  · rfl
  · rw [hA]
  · omega

private lemma map_thetaProcess_eq_mixture (p : unitInterval) (u θ₀ : ℝ) (t : ℕ) :
    (bernoulliSeqMeasure p).map (fun B => thetaProcess u θ₀ B t) =
      thetaLawMixture p u θ₀ t := by
  classical
  ext s hs
  rw [Measure.map_apply (measurable_thetaProcess_seq u θ₀ t) hs]
  let A : (ℕ → Bool) → ℕ := fun B => t + 1 - lastCatastropheTime B t
  have hA_meas : Measurable A := Measurable.of_discrete.comp (measurable_lastCatastropheTime t)
  have hpart : (fun B : ℕ → Bool => thetaProcess u θ₀ B t) ⁻¹' s =
      ⋃ k : Finset.Icc 1 (t + 1), (A ⁻¹' {(k : ℕ)} ∩ (fun B => thetaProcess u θ₀ B t) ⁻¹' s) := by
    ext B; simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_singleton_iff, A]
    have hle := lastCatastropheTime_le B t
    exact ⟨fun hB => ⟨⟨t + 1 - lastCatastropheTime B t, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩,
      rfl, hB⟩, fun ⟨_, _, hB⟩ => hB⟩
  have hdisj : Pairwise (Function.onFun Disjoint fun k : Finset.Icc 1 (t + 1) =>
      A ⁻¹' {(k : ℕ)} ∩ (fun B => thetaProcess u θ₀ B t) ⁻¹' s) := fun i j hij =>
    Set.disjoint_left.mpr fun B hBi hBj => hij (Subtype.ext (hBi.1.symm.trans hBj.1))
  have hm_piece : ∀ k : Finset.Icc 1 (t + 1), MeasurableSet
      (A ⁻¹' {(k : ℕ)} ∩ (fun B => thetaProcess u θ₀ B t) ⁻¹' s) := fun k =>
    (hA_meas (measurableSet_singleton _)).inter ((measurable_thetaProcess_seq u θ₀ t) hs)
  have hpiece_val : ∀ k ∈ Finset.Icc 1 (t + 1),
      bernoulliSeqMeasure p (A ⁻¹' {k} ∩ (fun B => thetaProcess u θ₀ B t) ⁻¹' s) =
        ENNReal.ofReal (if k ≤ t then (1 - (p : ℝ)) * (p : ℝ) ^ (k - 1) else (p : ℝ) ^ t) *
          Measure.dirac (if k ≤ t then u ^ k else u ^ t * θ₀) s := by
    intro k hk; rcases Finset.mem_Icc.mp hk with ⟨hk1, hkt1⟩
    let v := if k ≤ t then u ^ k else u ^ t * θ₀
    have hset : A ⁻¹' {k} ∩ (fun B => thetaProcess u θ₀ B t) ⁻¹' s =
        if v ∈ s then A ⁻¹' {k} else ∅ := by
      ext B; by_cases hx : v ∈ s
      · simp only [hx, ↓reduceIte, mem_inter_iff, mem_preimage, mem_singleton_iff,
          and_iff_left_iff_imp]; intro hA; rw [thetaProcess_of_age_eq hA]; exact hx
      · simp only [hx, ↓reduceIte, mem_inter_iff, mem_preimage, mem_singleton_iff,
          mem_empty_iff_false, iff_false, not_and]; intro hA hmem
        rw [thetaProcess_of_age_eq hA] at hmem; exact hx hmem
    have hA_mass : bernoulliSeqMeasure p (A ⁻¹' {k}) =
        ENNReal.ofReal (if k ≤ t then (1 - (p : ℝ)) * (p : ℝ) ^ (k - 1) else (p : ℝ) ^ t) := by
      have hreal := bernoulliSeqMeasure_age_singleton p hk1 hkt1
      rw [measureReal_def] at hreal
      rw [show A ⁻¹' {k} = {B | t + 1 - lastCatastropheTime B t = k} from rfl,
        ← ENNReal.ofReal_toReal (measure_ne_top (bernoulliSeqMeasure p) _), hreal]
    rw [hset, Measure.dirac_apply' _ hs]; by_cases hx : v ∈ s <;> simp [hx, hA_mass, v]
  rw [hpart, measure_iUnion hdisj hm_piece, tsum_fintype,
    Finset.sum_coe_sort (Finset.Icc 1 (t + 1))
      (fun k => bernoulliSeqMeasure p (A ⁻¹' {k} ∩ (fun B => thetaProcess u θ₀ B t) ⁻¹' s)),
    Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le t)), add_comm,
    hpiece_val (t + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)]
  simp only [Nat.not_succ_le_self, ↓reduceIte, thetaLawMixture, add_apply, smul_apply, sum_apply,
    smul_eq_mul]
  congr 1; refine Finset.sum_congr rfl fun k hk => ?_
  rw [hpiece_val k (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1,
    (Finset.mem_Icc.mp hk).2.trans (Nat.le_succ t)⟩)]
  simp [(Finset.mem_Icc.mp hk).2]

/-- The pushforward of `bernoulliSeqMeasure p` under `fun B => thetaProcess u θ₀ B t` equals the
$t$-step transition kernel law `((thetaKernel p u ^ t : Kernel ℝ ℝ) ∘ₘ Measure.dirac θ₀)`. -/
theorem map_thetaProcess_eq_kernel_pow (p : unitInterval) (u θ₀ : ℝ) (t : ℕ) :
    (bernoulliSeqMeasure p).map (fun B => thetaProcess u θ₀ B t) =
      ((thetaKernel p u ^ t : ProbabilityTheory.Kernel ℝ ℝ) ∘ₘ Measure.dirac θ₀) := by
  rw [map_thetaProcess_eq_mixture, kernel_pow_comp_dirac_eq_mixture]

/-- One-step Chapman–Kolmogorov propagation for the marginal distribution of `thetaProcess`. -/
theorem thetaKernel_comp_map_thetaProcess (p : unitInterval) (u θ₀ : ℝ) (t : ℕ) :
    (thetaKernel p u) ∘ₘ ((bernoulliSeqMeasure p).map (fun B => thetaProcess u θ₀ B t)) =
      (bernoulliSeqMeasure p).map (fun B => thetaProcess u θ₀ B (t + 1)) := by
  rw [map_thetaProcess_eq_kernel_pow, map_thetaProcess_eq_kernel_pow, pow_succ']
  exact Measure.comp_assoc (η := thetaKernel p u) (κ := thetaKernel p u ^ t) (μ := Measure.dirac θ₀)

/-! ### Limiting distribution of $u^G$ and weak convergence of $\Theta_t(u)$ -/

/-- The limiting distribution of $(\Theta_t(u))_{t \ge 0}$, defined as the law of $u^G$ where
$G \sim \mathrm{shiftedGeometricMeasure}\ (\mathrm{symm}\ p)$ takes values in $\{1, 2, \dots\}$. -/
noncomputable def thetaLimitLaw (p : unitInterval) (u : ℝ) : Measure ℝ :=
  (ProbabilityTheory.shiftedGeometricMeasure (unitInterval.symm p)).map (fun k : ℕ => u ^ k)

/-- Unfolding lemma for `thetaLimitLaw`. -/
theorem thetaLimitLaw_def (p : unitInterval) (u : ℝ) :
    thetaLimitLaw p u =
      (ProbabilityTheory.shiftedGeometricMeasure (unitInterval.symm p)).map
        (fun k : ℕ => u ^ k) := by
  rw [thetaLimitLaw]

instance isProbabilityMeasure_thetaLimitLaw (p : unitInterval) (u : ℝ) :
    IsProbabilityMeasure (thetaLimitLaw p u) := by unfold thetaLimitLaw; infer_instance

private lemma unitInterval_symm_ne_zero {p : unitInterval} (hp : p ≠ 1) :
    unitInterval.symm p ≠ 0 := by
  intro h
  apply hp
  ext
  have h0 : (1 : ℝ) - (p : ℝ) = 0 := congrArg Subtype.val h
  change (p : ℝ) = (1 : ℝ)
  linarith

private lemma shiftedGeometricMeasure_symm_singleton {p : unitInterval} (hp : p ≠ 1) (n : ℕ) :
    ProbabilityTheory.shiftedGeometricMeasure (unitInterval.symm p) {n + 1} =
      ENNReal.ofReal ((p : ℝ) ^ n * (1 - (p : ℝ))) := by
  rw [ProbabilityTheory.shiftedGeometricMeasure_singleton (unitInterval_symm_ne_zero hp) n,
    unitInterval.coe_symm_eq, sub_sub_cancel]

private lemma map_thetaProcess_eq_map_pow_min {p : unitInterval} (hp : p ≠ 1) (u : ℝ) (t : ℕ) :
    (bernoulliSeqMeasure p).map (fun B => thetaProcess u u B t) =
      (ProbabilityTheory.shiftedGeometricMeasure (unitInterval.symm p)).map
        (fun k : ℕ => u ^ min k (t + 1)) := by
  rw [show (fun B : ℕ → Bool => thetaProcess u u B t) =
      (fun m : ℕ => u ^ m) ∘ (fun B => t + 1 - lastCatastropheTime B t) from
      funext fun B => thetaProcess_eq_pow u B t,
    ← Measure.map_map (g := fun m : ℕ => u ^ m) (f := fun B => t + 1 - lastCatastropheTime B t)
      Measurable.of_discrete (Measurable.of_discrete.comp (measurable_lastCatastropheTime t)),
    (identDistrib_ageSinceCatastrophe_min_geometric hp t).map_eq,
    Measure.map_map Measurable.of_discrete Measurable.of_discrete]; rfl

private lemma cdf_map_pow_eq (μ : Measure ℕ) [IsProbabilityMeasure μ] (f : ℕ → ℕ) (u x : ℝ) :
    ProbabilityTheory.cdf (μ.map fun k : ℕ => u ^ f k) x =
      μ.real ((fun k : ℕ => u ^ f k) ⁻¹' Set.Iic x) := by
  rw [ProbabilityTheory.cdf_eq_real, measureReal_def,
    Measure.map_apply Measurable.of_discrete measurableSet_Iic]; rfl

/-- For $u > 0$ and $x \le 0$, the c.d.f. of `thetaLimitLaw p u` vanishes at $x$. -/
theorem cdf_thetaLimitLaw_of_le_zero (p : unitInterval) {u x : ℝ} (hu0 : 0 < u) (hx : x ≤ 0) :
    ProbabilityTheory.cdf (thetaLimitLaw p u) x = 0 := by
  rw [thetaLimitLaw, cdf_map_pow_eq, show (fun k : ℕ => u ^ k) ⁻¹' Set.Iic x = ∅ from (by
    ext k; simp [not_le.mpr (hx.trans_lt (pow_pos hu0 k))]), measureReal_empty]

/-- For $u \in [0, 1]$ and $x \ge 1$, the c.d.f. of `thetaLimitLaw p u` equals $1$. -/
theorem cdf_thetaLimitLaw_of_one_le (p : unitInterval) {u x : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hx : 1 ≤ x) :
    ProbabilityTheory.cdf (thetaLimitLaw p u) x = 1 := by
  rw [thetaLimitLaw, cdf_map_pow_eq, show (fun k : ℕ => u ^ k) ⁻¹' Set.Iic x = Set.univ from (by
    ext k; simp [(pow_le_one₀ hu0 hu1).trans hx]), probReal_univ]

/-! ### Step-function characterization and differentiability of the limiting c.d.f. -/

/-- For $u \in (0, 1)$ and $x \in (0, 1)$, there exists a unique positive integer $k \ge 1$
such that $u^k \le x < u^{k - 1}$. -/
theorem existsUnique_thetaStepIndex {u x : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    (hx0 : 0 < x) (hx1 : x < 1) :
    ∃! k : ℕ, 1 ≤ k ∧ u ^ k ≤ x ∧ x < u ^ (k - 1) := by
  classical
  have hex : ∃ n : ℕ, u ^ n ≤ x :=
    let ⟨N, hN⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one hu0.le hu1).eventually
      (Iio_mem_nhds hx0)).exists
    ⟨N, hN.le⟩
  let k := Nat.find hex
  have hkl : u ^ k ≤ x := Nat.find_spec hex
  have hk1 : 1 ≤ k := by
    by_contra hk0; have hkeq : k = 0 := by omega
    rw [hkeq, pow_zero] at hkl; linarith
  have hku : x < u ^ (k - 1) := lt_of_not_ge (Nat.find_min hex (m := k - 1) (by omega))
  refine ⟨k, ⟨hk1, hkl, hku⟩, fun m ⟨hm1, hml, hmu⟩ => ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · linarith [pow_le_pow_of_le_one hu0.le hu1.le (m := m) (n := k - 1) (by omega)]
  · linarith [pow_le_pow_of_le_one hu0.le hu1.le (m := k) (n := m - 1) (by omega)]

/-- The unique step index $k(x) \ge 1$ satisfying $u^{k(x)} \le x < u^{k(x) - 1}$ for
$u, x \in (0, 1)$. -/
noncomputable def thetaStepIndex {u x : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    (hx0 : 0 < x) (hx1 : x < 1) : ℕ :=
  (existsUnique_thetaStepIndex hu0 hu1 hx0 hx1).choose

/-- Defining bracket inequalities $1 \le k(x)$ and $u^{k(x)} \le x < u^{k(x) - 1}$. -/
theorem thetaStepIndex_spec {u x : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    (hx0 : 0 < x) (hx1 : x < 1) :
    1 ≤ thetaStepIndex hu0 hu1 hx0 hx1 ∧
      u ^ thetaStepIndex hu0 hu1 hx0 hx1 ≤ x ∧
      x < u ^ (thetaStepIndex hu0 hu1 hx0 hx1 - 1) :=
  (existsUnique_thetaStepIndex hu0 hu1 hx0 hx1).choose_spec.1

/-- Uniqueness characterization of `thetaStepIndex`. -/
theorem thetaStepIndex_unique {u x : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    (hx0 : 0 < x) (hx1 : x < 1) {k : ℕ}
    (hk1 : 1 ≤ k) (hkl : u ^ k ≤ x) (hku : x < u ^ (k - 1)) :
    k = thetaStepIndex hu0 hu1 hx0 hx1 :=
  (existsUnique_thetaStepIndex hu0 hu1 hx0 hx1).choose_spec.2 k ⟨hk1, hkl, hku⟩

private lemma pow_le_iff_thetaStepIndex_le {u x : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    (hx0 : 0 < x) (hx1 : x < 1) (j : ℕ) :
    u ^ j ≤ x ↔ thetaStepIndex hu0 hu1 hx0 hx1 ≤ j := by
  obtain ⟨hk1, hkl, hku⟩ := thetaStepIndex_spec hu0 hu1 hx0 hx1
  refine ⟨fun hj => ?_, fun hkj => (pow_le_pow_of_le_one hu0.le hu1.le hkj).trans hkl⟩
  by_contra hlt; linarith [pow_le_pow_of_le_one hu0.le hu1.le
    (m := j) (n := thetaStepIndex hu0 hu1 hx0 hx1 - 1) (by omega)]

/-- Explicit step-function formula $F(x) = p^{k(x) - 1}$ for the c.d.f. of $u^G$ on $(0, 1)$. -/
theorem cdf_thetaLimitLaw_eq_pow {p : unitInterval} (hp : p ≠ 1) {u x : ℝ}
    (hu0 : 0 < u) (hu1 : u < 1) (hx0 : 0 < x) (hx1 : x < 1) :
    ProbabilityTheory.cdf (thetaLimitLaw p u) x =
      (p : ℝ) ^ (thetaStepIndex hu0 hu1 hx0 hx1 - 1) := by
  obtain ⟨hk1, _, _⟩ := thetaStepIndex_spec hu0 hu1 hx0 hx1
  rw [thetaLimitLaw, cdf_map_pow_eq,
    show (fun j : ℕ => u ^ j) ⁻¹' Set.Iic x = Set.Ici (thetaStepIndex hu0 hu1 hx0 hx1) from (by
      ext j; simp [pow_le_iff_thetaStepIndex_le hu0 hu1 hx0 hx1 j]),
    shiftedGeometricMeasure_symm_real_Ici hp hk1]

/-- Pointwise convergence of the c.d.f. of $\Theta_t(u)$ (started at $\Theta_0(u) = u$) to the
c.d.f. of `thetaLimitLaw p u` at every $x \in \mathbb{R}$. -/
theorem tendsto_cdf_thetaProcess {p : unitInterval} (hp : p ≠ 1) {u : ℝ}
    (hu0 : 0 < u) (hu1 : u < 1) (x : ℝ) :
    Tendsto
      (fun t => ProbabilityTheory.cdf
        ((bernoulliSeqMeasure p).map fun B => thetaProcess u u B t) x)
      atTop (nhds (ProbabilityTheory.cdf (thetaLimitLaw p u) x)) := by
  refine tendsto_const_nhds.congr' ?_
  rcases le_or_gt x 0 with hx0 | hx0
  · refine eventually_atTop.mpr ⟨1, fun t _ => ?_⟩
    dsimp only; rw [cdf_thetaLimitLaw_of_le_zero p hu0 hx0,
      map_thetaProcess_eq_map_pow_min hp u t, cdf_map_pow_eq,
      show (fun k : ℕ => u ^ min k (t + 1)) ⁻¹' Set.Iic x = ∅ from (by
        ext k; simp [not_le.mpr (hx0.trans_lt (pow_pos hu0 _))]), measureReal_empty]
  · rcases le_or_gt 1 x with hx1 | hx1
    · refine eventually_atTop.mpr ⟨1, fun t _ => ?_⟩
      dsimp only; rw [cdf_thetaLimitLaw_of_one_le p hu0.le hu1.le hx1,
        map_thetaProcess_eq_map_pow_min hp u t, cdf_map_pow_eq,
        show (fun k : ℕ => u ^ min k (t + 1)) ⁻¹' Set.Iic x = Set.univ from (by
          ext k; simp [(pow_le_one₀ hu0.le hu1.le).trans hx1]), probReal_univ]
    · let k₀ := thetaStepIndex hu0 hu1 hx0 hx1
      obtain ⟨hk1, _, _⟩ := thetaStepIndex_spec hu0 hu1 hx0 hx1
      refine eventually_atTop.mpr ⟨k₀, fun t ht => ?_⟩
      dsimp only; rw [cdf_thetaLimitLaw_eq_pow hp hu0 hu1 hx0 hx1,
        map_thetaProcess_eq_map_pow_min hp u t, cdf_map_pow_eq,
        show (fun k : ℕ => u ^ min k (t + 1)) ⁻¹' Set.Iic x = Set.Ici k₀ from (by
          ext k; simp only [mem_preimage, mem_Iic, mem_Ici,
            pow_le_iff_thetaStepIndex_le hu0 hu1 hx0 hx1 (min k (t + 1)), le_min_iff]
          exact ⟨fun h => h.1, fun h => ⟨h, ht.trans (Nat.le_succ t)⟩⟩),
        shiftedGeometricMeasure_symm_real_Ici hp hk1]

/-- Weak convergence (convergence in distribution in `MeasureTheory.ProbabilityMeasure ℝ`) of
$\Theta_t(u)$ started from $\Theta_0(u) = u$ to `thetaLimitLaw p u` as $t \to \infty$. -/
theorem tendsto_probabilityMeasure_thetaProcess {p : unitInterval} (hp : p ≠ 1) {u : ℝ}
    (_hu0 : 0 < u) (_hu1 : u < 1) :
    Tendsto
      (fun t => ((bernoulliSeqMeasure p).map fun B => thetaProcess u u B t).toProbabilityMeasure)
      atTop (nhds (thetaLimitLaw p u).toProbabilityMeasure) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  rw [Measure.coe_toProbabilityMeasure, thetaLimitLaw,
    integral_map Measurable.of_discrete.aemeasurable f.continuous.aestronglyMeasurable]
  have hdct : Tendsto
      (fun t : ℕ => ∫ k : ℕ, f (u ^ min k (t + 1))
        ∂(ProbabilityTheory.shiftedGeometricMeasure (unitInterval.symm p)))
      atTop (nhds (∫ k : ℕ, f (u ^ k)
        ∂(ProbabilityTheory.shiftedGeometricMeasure (unitInterval.symm p)))) := by
    refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
      (fun _ => (f.continuous.comp (by fun_prop)).aestronglyMeasurable)
      (integrable_const ‖f‖) (fun _ => ae_of_all _ fun k => f.norm_coe_le_norm _)
      (ae_of_all _ fun k => tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨k, fun t ht => by
        simp [Nat.min_eq_left (ht.trans (Nat.le_succ t))]⟩))
  refine hdct.congr' (eventually_atTop.mpr ⟨1, fun t _ => ?_⟩)
  dsimp only
  rw [Measure.coe_toProbabilityMeasure, map_thetaProcess_eq_map_pow_min hp u t,
    integral_map Measurable.of_discrete.aemeasurable f.continuous.aestronglyMeasurable]

/-- Weak convergence (convergence in distribution in `MeasureTheory.ProbabilityMeasure ℝ`) of
$\Theta_t(u)$ started from $\Theta_0(u) = u$ on an arbitrary probability space $(\Omega, P)$ to
`thetaLimitLaw p u` as $t \to \infty$. -/
theorem tendsto_probabilityMeasure_thetaProcess_general {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p : unitInterval} (hp : p ≠ 1) {u : ℝ}
    (hu0 : 0 < u) (hu1 : u < 1) {B : Ω → ℕ → Bool} (hB : Measurable B)
    (hB_law : P.map B = bernoulliSeqMeasure p) :
    Tendsto (fun t => (P.map fun ω => thetaProcess u u (B ω) t).toProbabilityMeasure)
      atTop (nhds (thetaLimitLaw p u).toProbabilityMeasure) := by
  have h_eq : ∀ t : ℕ,
      (P.map fun ω => thetaProcess u u (B ω) t).toProbabilityMeasure =
        ((bernoulliSeqMeasure p).map fun b => thetaProcess u u b t).toProbabilityMeasure := by
    intro t
    refine ProbabilityMeasure.toMeasure_injective ?_
    change P.map (fun ω => thetaProcess u u (B ω) t) =
      (bernoulliSeqMeasure p).map (fun b => thetaProcess u u b t)
    rw [show (fun ω => thetaProcess u u (B ω) t) =
        (fun b => thetaProcess u u b t) ∘ B from rfl,
      ← Measure.map_map (measurable_thetaProcess_seq u u t) hB, hB_law]
  simpa only [h_eq] using tendsto_probabilityMeasure_thetaProcess hp hu0 hu1

/-! ### Probability generating functions and stationarity of $u^G$ -/

private lemma thetaStep_true (u θ : ℝ) : thetaStep u true θ = u * θ :=
  thetaProcess_succ u θ (fun _ => true) 0
private lemma thetaStep_false (u θ : ℝ) : thetaStep u false θ = u :=
  thetaProcess_succ u θ (fun _ => false) 0

/-- One-step generating function identity
$\mathbb{E}[s^{\Theta_1(u)} \mid \Theta_0(u) = \theta_0] = (1 - p) s^u + p s^{u\theta_0}$. -/
theorem integral_rpow_thetaStep (p : unitInterval) (u θ₀ s : ℝ) :
    ∫ b, s ^ thetaStep u b θ₀ ∂(catastropheBernoulli p) =
      (1 - (p : ℝ)) * s ^ u + (p : ℝ) * s ^ (u * θ₀) := by
  rw [MeasureTheory.integral_fintype Integrable.of_finite, Fintype.sum_bool]
  simp only [measureReal_def, catastropheBernoulli_singleton_true,
    catastropheBernoulli_singleton_false, ENNReal.toReal_ofReal p.2.1,
    ENNReal.toReal_ofReal (sub_nonneg.mpr p.2.2), thetaStep_true, thetaStep_false, smul_eq_mul]
  ring

private lemma rpow_mul_le_max_one {u s x : ℝ} (hs : 0 < s) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ‖s ^ (u * x)‖ ≤ max 1 (s ^ u) := by
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hs.le _)]
  rcases le_or_gt 1 s with hs1 | hs1 <;> rcases le_or_gt 0 u with hu0 | hu0
  · exact (Real.rpow_le_rpow_of_exponent_le hs1 (mul_le_of_le_one_right hu0 hx1)).trans
      (le_max_right _ _)
  · exact (Real.rpow_le_rpow_of_exponent_le hs1
      (mul_nonpos_of_nonpos_of_nonneg hu0.le hx0)).trans (by simp)
  · exact (Real.rpow_le_rpow_of_exponent_ge hs hs1.le (mul_nonneg hu0 hx0)).trans (by simp)
  · exact (Real.rpow_le_rpow_of_exponent_ge hs hs1.le (by nlinarith)).trans (le_max_right _ _)

/-- General one-step generating function identity
$\mathbb{E}[s^{\Theta_1(u)}] = (1 - p) s^u + p\,\mathbb{E}[s^{u \Theta_0(u)}]$ for an arbitrary
bounded initial state $\theta_0 \in [0, 1]$ independent of $B$ (Section 5 of `arXiv:2211.00751`). -/
theorem integral_rpow_thetaProcess_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p : unitInterval} {u s : ℝ} (hs : 0 < s)
    {θ₀ : Ω → ℝ} {B : Ω → ℕ → Bool} (hθ₀_meas : Measurable θ₀) (hB_meas : Measurable B)
    (hθ₀_bounds : ∀ ω, 0 ≤ θ₀ ω ∧ θ₀ ω ≤ 1) (hB_law : P.map B = bernoulliSeqMeasure p)
    (hindep : IndepFun θ₀ B P) :
    ∫ ω, s ^ thetaProcess u (θ₀ ω) (B ω) 1 ∂P =
      (1 - (p : ℝ)) * s ^ u + (p : ℝ) * ∫ ω, s ^ (u * θ₀ ω) ∂P := by
  let E_true : Set (ℕ → Bool) := {b : ℕ → Bool | b 0 = true}
  let E_false : Set (ℕ → Bool) := {b : ℕ → Bool | b 0 = false}
  have hE_true_meas : MeasurableSet E_true :=
    (measurableSet_singleton true).preimage (measurable_pi_apply (X := fun _ : ℕ => Bool) 0)
  have hE_false_meas : MeasurableSet E_false :=
    (measurableSet_singleton false).preimage (measurable_pi_apply (X := fun _ : ℕ => Bool) 0)
  have hP_true : P.real (B ⁻¹' E_true) = (p : ℝ) := by
    rw [measureReal_def, ← Measure.map_apply hB_meas hE_true_meas, hB_law, bernoulliSeqMeasure_def,
      show E_true = (↑({0} : Finset ℕ) : Set ℕ).pi fun _ => ({true} : Set Bool) from by
        ext b; simp [E_true],
      Measure.infinitePi_pi (fun _ : ℕ => catastropheBernoulli p)
        (fun _ _ => measurableSet_singleton true),
      Finset.prod_singleton, catastropheBernoulli_singleton_true,
      ENNReal.toReal_ofReal (unitInterval.nonneg p)]
  have hP_false : P.real (B ⁻¹' E_false) = 1 - (p : ℝ) := by
    rw [measureReal_def, ← Measure.map_apply hB_meas hE_false_meas, hB_law, bernoulliSeqMeasure_def,
      show E_false = (↑({0} : Finset ℕ) : Set ℕ).pi fun _ => ({false} : Set Bool) from by
        ext b; simp [E_false],
      Measure.infinitePi_pi (fun _ : ℕ => catastropheBernoulli p)
        (fun _ _ => measurableSet_singleton false),
      Finset.prod_singleton, catastropheBernoulli_singleton_false,
      ENNReal.toReal_ofReal (sub_nonneg.mpr p.2.2)]
  let X₁ : Ω → ℝ := (B ⁻¹' E_true).indicator 1
  let X₀ : Ω → ℝ := (B ⁻¹' E_false).indicator 1
  let Y : Ω → ℝ := fun ω => s ^ (u * θ₀ ω)
  have hpt : (fun ω => s ^ thetaProcess u (θ₀ ω) (B ω) 1) =
      fun ω => X₁ ω * Y ω + X₀ ω * s ^ u := by
    ext ω
    simp only [X₁, X₀, Y, E_true, E_false, thetaProcess_succ, thetaProcess_zero]
    cases hB0 : B ω 0 <;> simp [hB0]
  have hX₁_meas : Measurable X₁ := measurable_one.indicator (hB_meas hE_true_meas)
  have hX₀_meas : Measurable X₀ := measurable_one.indicator (hB_meas hE_false_meas)
  have hY_meas : Measurable Y :=
    (Real.continuous_const_rpow hs.ne').measurable.comp (measurable_const.mul hθ₀_meas)
  have hindep_XY : IndepFun X₁ Y P :=
    hindep.symm.comp (measurable_one.indicator hE_true_meas)
      ((Real.continuous_const_rpow hs.ne').measurable.comp (measurable_const.mul measurable_id))
  have hX₁Y_int : Integrable (fun ω => X₁ ω * Y ω) P := by
    refine Integrable.of_bound (hX₁_meas.mul hY_meas).aestronglyMeasurable (max 1 (s ^ u))
      (ae_of_all _ fun ω => ?_)
    have h1 : ‖X₁ ω‖ ≤ 1 := by
      by_cases h : ω ∈ B ⁻¹' E_true <;> simp [X₁, h]
    have h2 : ‖Y ω‖ ≤ max 1 (s ^ u) :=
      rpow_mul_le_max_one hs (hθ₀_bounds ω).1 (hθ₀_bounds ω).2
    simpa [norm_mul] using mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
  have hX₀_int : Integrable X₀ P :=
    Integrable.of_bound hX₀_meas.aestronglyMeasurable 1 (ae_of_all _ fun ω => by
      by_cases h : ω ∈ B ⁻¹' E_false <;> simp [X₀, h])
  rw [hpt, integral_add hX₁Y_int (hX₀_int.mul_const (s ^ u)),
    hindep_XY.integral_fun_mul_eq_mul_integral hX₁_meas.aestronglyMeasurable
      hY_meas.aestronglyMeasurable,
    integral_indicator_one (hB_meas hE_true_meas), hP_true,
    integral_mul_const, integral_indicator_one (hB_meas hE_false_meas), hP_false]
  ring

private lemma rpow_pow_le_max_one {u s : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (hs : 0 < s) (m : ℕ) :
    ‖s ^ (u ^ m)‖ ≤ max 1 s := by
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hs.le _)]
  rcases le_or_gt 1 s with hs1 | hs1
  · exact (Real.rpow_le_rpow_of_exponent_le hs1 (pow_le_one₀ hu0.le hu1.le)).trans (by simp)
  · exact (Real.rpow_le_rpow_of_exponent_ge hs hs1.le (pow_nonneg hu0.le m)).trans (by simp)

private lemma integral_shiftedGeometricMeasure_of_bound {p : unitInterval} (hp : p ≠ 1)
    {g : ℕ → ℝ} {C : ℝ} (hC : ∀ k, ‖g k‖ ≤ C) :
    ∫ k : ℕ, g k ∂(ProbabilityTheory.shiftedGeometricMeasure (unitInterval.symm p)) =
      ∑' k : ℕ, (1 - (p : ℝ)) * (p : ℝ) ^ k * g (k + 1) := by
  let μ := ProbabilityTheory.shiftedGeometricMeasure (unitInterval.symm p)
  have hint : Integrable g μ :=
    Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable C (ae_of_all _ hC)
  have h1p : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
  have hp_lt : (p : ℝ) < 1 := lt_of_le_of_ne p.2.2 (Subtype.coe_ne_coe.mpr hp)
  have hsumm_shift : Summable fun n : ℕ => (1 - (p : ℝ)) * (p : ℝ) ^ (n - 1) * max C 0 :=
    (summable_nat_add_iff 1).mp (by
      simpa using ((summable_geometric_of_lt_one p.2.1 hp_lt).mul_left (1 - (p : ℝ))).mul_right
        (max C 0))
  have hsumm : Summable fun n : ℕ => μ.real {n} * g n := by
    refine Summable.of_norm_bounded hsumm_shift fun n => ?_
    cases n with
    | zero =>
      simp only [μ, measureReal_def, ProbabilityTheory.shiftedGeometricMeasure_singleton_zero,
        ENNReal.toReal_zero, zero_mul, norm_zero, zero_tsub, pow_zero, mul_one]; positivity
    | succ k =>
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg measureReal_nonneg, measureReal_def]
      dsimp only [μ]
      rw [shiftedGeometricMeasure_symm_singleton hp k,
        ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg p.2.1 k) h1p), ← Real.norm_eq_abs,
        Nat.add_sub_cancel]
      nlinarith [hC (k + 1), le_max_left C 0, mul_nonneg (pow_nonneg p.2.1 k) h1p]
  rw [MeasureTheory.integral_countable hint]
  simp_rw [smul_eq_mul]; rw [hsumm.tsum_eq_zero_add]
  simp only [μ, measureReal_def, ProbabilityTheory.shiftedGeometricMeasure_singleton_zero,
    ENNReal.toReal_zero, zero_mul, zero_add]
  refine tsum_congr fun k => ?_
  rw [shiftedGeometricMeasure_symm_singleton hp k,
    ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg p.2.1 k) h1p)]; ring

/-- Series expansion of the expectation $\mathbb{E}[s^{u^G}]$ under `thetaLimitLaw p u` for
$p \ne 1$, $u \in (0, 1)$, and $s > 0$. -/
theorem integral_rpow_thetaLimitLaw {p : unitInterval} (hp : p ≠ 1) {u s : ℝ}
    (hu0 : 0 < u) (hu1 : u < 1) (hs : 0 < s) :
    ∫ θ, s ^ θ ∂(thetaLimitLaw p u) =
      ∑' k : ℕ, (1 - (p : ℝ)) * (p : ℝ) ^ k * s ^ (u ^ (k + 1)) := by
  rw [thetaLimitLaw, integral_map Measurable.of_discrete.aemeasurable
      (Real.continuous_const_rpow hs.ne').measurable.aestronglyMeasurable,
    integral_shiftedGeometricMeasure_of_bound hp (rpow_pow_le_max_one hu0 hu1 hs)]

/-- Generating-function stationarity equation
$\mathbb{E}[s^{u^G}] = (1 - p) s^u + p\,\mathbb{E}[s^{u \cdot u^G}]$ for $p \ne 1$,
$u \in (0, 1)$, and $s > 0$. -/
theorem integral_rpow_thetaLimitLaw_eq_step {p : unitInterval} (hp : p ≠ 1) {u s : ℝ}
    (hu0 : 0 < u) (hu1 : u < 1) (hs : 0 < s) :
    ∫ θ, s ^ θ ∂(thetaLimitLaw p u) =
      (1 - (p : ℝ)) * s ^ u + (p : ℝ) * ∫ θ, s ^ (u * θ) ∂(thetaLimitLaw p u) := by
  have hp_lt : (p : ℝ) < 1 := lt_of_le_of_ne p.2.2 (Subtype.coe_ne_coe.mpr hp)
  have h1p : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
  have hsumm : Summable fun k : ℕ => (1 - (p : ℝ)) * (p : ℝ) ^ k * s ^ (u ^ (k + 1)) := by
    refine Summable.of_norm_bounded
      ((summable_geometric_of_lt_one p.2.1 hp_lt).mul_left ((1 - (p : ℝ)) * max 1 s)) fun k => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg h1p,
      abs_of_nonneg (pow_nonneg p.2.1 k), ← Real.norm_eq_abs]
    nlinarith [rpow_pow_le_max_one hu0 hu1 hs (k + 1), mul_nonneg h1p (pow_nonneg p.2.1 k)]
  have hmul_eq : ∫ θ, s ^ (u * θ) ∂(thetaLimitLaw p u) =
      ∑' k : ℕ, (1 - (p : ℝ)) * (p : ℝ) ^ k * s ^ (u ^ (k + 2)) := by
    rw [thetaLimitLaw, integral_map (f := fun θ : ℝ => s ^ (u * θ))
        Measurable.of_discrete.aemeasurable
        ((Real.continuous_const_rpow hs.ne').measurable.comp
          (measurable_const.mul measurable_id)).aestronglyMeasurable,
      integral_shiftedGeometricMeasure_of_bound hp fun k => by
        rw [← pow_succ']; exact rpow_pow_le_max_one hu0 hu1 hs (k + 1)]
    exact tsum_congr fun k => by rw [← pow_succ']
  rw [integral_rpow_thetaLimitLaw hp hu0 hu1 hs, hsumm.tsum_eq_zero_add, hmul_eq, ← tsum_mul_left]
  simp only [pow_zero, mul_one, zero_add, pow_one]
  congr 1; exact tsum_congr fun k => by rw [pow_succ']; ring

/-- Generating-function stationarity identity
$\mathbb{E}[s^{\Theta_1(u)}] = \mathbb{E}[s^{\Theta_0(u)}]$ when $\Theta_0(u)$ has law
`thetaLimitLaw p u` independently of $B$, obtained by chaining `integral_rpow_thetaProcess_one`
with `integral_rpow_thetaLimitLaw_eq_step` (`main.tex`, lines 445–452). -/
theorem integral_rpow_thetaProcess_one_eq_thetaLimitLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p : unitInterval} (hp : p ≠ 1) {u s : ℝ}
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) (hs : 0 < s) {θ₀ : Ω → ℝ} {B : Ω → ℕ → Bool}
    (hθ₀_meas : Measurable θ₀) (hB_meas : Measurable B)
    (hθ₀_law : P.map θ₀ = thetaLimitLaw p u) (hB_law : P.map B = bernoulliSeqMeasure p)
    (hindep : IndepFun θ₀ B P) :
    ∫ ω, s ^ thetaProcess u (θ₀ ω) (B ω) 1 ∂P = ∫ ω, s ^ θ₀ ω ∂P := by
  have hu0 : 0 < u := hu.1
  have hu1 : u < 1 := hu.2
  have hθ₀_ae : ∀ᵐ ω ∂P, θ₀ ω ∈ Set.Icc (0 : ℝ) 1 := by
    refine (MeasureTheory.ae_map_iff hθ₀_meas.aemeasurable measurableSet_Icc).mp ?_
    rw [hθ₀_law, thetaLimitLaw_def]
    refine (MeasureTheory.ae_map_iff Measurable.of_discrete.aemeasurable
      measurableSet_Icc).mpr ?_
    exact MeasureTheory.ae_of_all _ fun k => ⟨pow_nonneg hu0.le k, pow_le_one₀ hu0.le hu1.le⟩
  let θ₀' : Ω → ℝ := fun ω => max 0 (min 1 (θ₀ ω))
  have hθ₀'_meas : Measurable θ₀' :=
    measurable_const.max (measurable_const.min hθ₀_meas)
  have hθ₀'_bounds : ∀ ω, 0 ≤ θ₀' ω ∧ θ₀' ω ≤ 1 := fun ω =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have h_ae_eq : θ₀' =ᵐ[P] θ₀ := hθ₀_ae.mono fun ω hω => by
    simp only [θ₀', min_eq_right hω.2, max_eq_right hω.1]
  have hindep' : IndepFun θ₀' B P :=
    hindep.congr h_ae_eq.symm EventuallyEq.rfl
  have hproc_ae :
      (fun ω => s ^ thetaProcess u (θ₀ ω) (B ω) 1) =ᵐ[P]
        (fun ω => s ^ thetaProcess u (θ₀' ω) (B ω) 1) :=
    h_ae_eq.mono fun ω hω => by simp only [thetaProcess_succ, thetaProcess_zero, hω]
  have hmul_ae :
      (fun ω => s ^ (u * θ₀' ω)) =ᵐ[P] (fun ω => s ^ (u * θ₀ ω)) :=
    h_ae_eq.mono fun ω hω => by dsimp only; rw [hω]
  have hmap_id : ∫ θ, s ^ θ ∂(thetaLimitLaw p u) = ∫ ω, s ^ θ₀ ω ∂P := by
    rw [← hθ₀_law, MeasureTheory.integral_map hθ₀_meas.aemeasurable
      (Real.continuous_const_rpow hs.ne').measurable.aestronglyMeasurable]
  have hmap_mul : ∫ θ, s ^ (u * θ) ∂(thetaLimitLaw p u) = ∫ ω, s ^ (u * θ₀ ω) ∂P := by
    rw [← hθ₀_law, MeasureTheory.integral_map (f := fun θ : ℝ => s ^ (u * θ))
      hθ₀_meas.aemeasurable
      ((Real.continuous_const_rpow hs.ne').measurable.comp
        (measurable_const.mul measurable_id)).aestronglyMeasurable]
  rw [MeasureTheory.integral_congr_ae hproc_ae,
    integral_rpow_thetaProcess_one hs hθ₀'_meas hB_meas hθ₀'_bounds hB_law hindep',
    MeasureTheory.integral_congr_ae hmul_ae, ← hmap_mul,
    ← integral_rpow_thetaLimitLaw_eq_step hp hu0 hu1 hs, hmap_id]

private lemma ennreal_tsum_zero_add (f : ℕ → ℝ≥0∞) :
    (∑' k : ℕ, f k) = f 0 + ∑' k : ℕ, f (k + 1) := by
  rw [ENNReal.tsum_eq_iSup_nat, ENNReal.tsum_eq_iSup_nat]
  refine le_antisymm (iSup_le fun n => ?_) (by
    rw [ENNReal.add_iSup]; refine iSup_le fun m => ?_
    rw [add_comm, ← Finset.sum_range_succ']; exact le_iSup (fun n => ∑ i ∈ Finset.range n, f i) _)
  cases n with
  | zero => simp
  | succ m =>
    rw [Finset.sum_range_succ', add_comm]
    exact add_le_add_right (le_iSup (fun k => ∑ i ∈ Finset.range k, f (i + 1)) m) _

private lemma shiftedGeometricMeasure_symm_tsum_succ (p : unitInterval) :
    (∑' k : ℕ, ProbabilityTheory.shiftedGeometricMeasure (unitInterval.symm p) {k + 1}) = 1 := by
  let μ := ProbabilityTheory.shiftedGeometricMeasure (unitInterval.symm p)
  rw [← measure_univ (μ := μ), ← lintegral_indicator_one MeasurableSet.univ,
    lintegral_countable', ennreal_tsum_zero_add (fun k => Set.univ.indicator 1 k * μ {k})]
  simp [μ]

/-- Invariance of `thetaLimitLaw p u` under the Markov transition kernel `thetaKernel p u`
for every $p \ne 1$ and $u \in \mathbb{R}$. -/
theorem thetaKernel_invariant_thetaLimitLaw {p : unitInterval} (hp : p ≠ 1) (u : ℝ) :
    (thetaKernel p u) ∘ₘ thetaLimitLaw p u = thetaLimitLaw p u := by
  ext s hs
  have hlim_eval : thetaLimitLaw p u s =
      ∑' k : ℕ, ENNReal.ofReal ((p : ℝ) ^ k * (1 - (p : ℝ))) * Measure.dirac (u ^ (k + 1)) s := by
    rw [thetaLimitLaw, Measure.map_apply Measurable.of_discrete hs,
      ← lintegral_indicator_one MeasurableSet.of_discrete, lintegral_countable',
      ennreal_tsum_zero_add]
    simp only [ProbabilityTheory.shiftedGeometricMeasure_singleton_zero, mul_zero, zero_add]
    refine tsum_congr fun k => ?_
    rw [shiftedGeometricMeasure_symm_singleton hp k, Measure.dirac_apply' _ hs, mul_comm]
    by_cases hk : u ^ (k + 1) ∈ s <;> simp [hk]
  rw [hlim_eval, Measure.bind_apply hs (thetaKernel p u).aemeasurable, thetaLimitLaw,
    lintegral_map ((thetaKernel p u).measurable_coe hs) Measurable.of_discrete,
    lintegral_countable', ennreal_tsum_zero_add]
  simp only [ProbabilityTheory.shiftedGeometricMeasure_singleton_zero, mul_zero, zero_add]
  have hterm : ∀ k : ℕ,
      thetaKernel p u (u ^ (k + 1)) s *
        ProbabilityTheory.shiftedGeometricMeasure (unitInterval.symm p) {k + 1} =
      ENNReal.ofReal ((p : ℝ) ^ (k + 1) * (1 - (p : ℝ))) * Measure.dirac (u ^ (k + 2)) s +
        ProbabilityTheory.shiftedGeometricMeasure (unitInterval.symm p) {k + 1} *
          (ENNReal.ofReal (1 - (p : ℝ)) * Measure.dirac u s) := fun k => by
    rw [thetaKernel_apply, ProbabilityTheory.bernoulliMeasure_def, add_apply, smul_apply,
      smul_apply, ENNReal.smul_def, ENNReal.smul_def, smul_eq_mul, smul_eq_mul,
      coe_toNNReal_unitInterval, coe_toNNReal_unitInterval, unitInterval.coe_symm_eq,
      shiftedGeometricMeasure_symm_singleton hp k]
    have hpow : (p : ℝ) ^ (k + 1) * (1 - (p : ℝ)) = (p : ℝ) * ((p : ℝ) ^ k * (1 - (p : ℝ))) := by
      rw [pow_succ']; ring
    rw [← pow_succ', add_mul, mul_comm (ENNReal.ofReal (p : ℝ) * _), ← mul_assoc,
      ← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg p.2.1 k) (sub_nonneg.mpr p.2.2)),
      mul_comm ((p : ℝ) ^ k * _), ← hpow, mul_comm (ENNReal.ofReal (1 - (p : ℝ)) * _)]
  simp_rw [hterm]
  rw [tsum_add, ENNReal.tsum_mul_right, shiftedGeometricMeasure_symm_tsum_succ p, one_mul, add_comm,
    ennreal_tsum_zero_add
      (fun k => ENNReal.ofReal ((p : ℝ) ^ k * (1 - (p : ℝ))) * Measure.dirac (u ^ (k + 1)) s)]
  simp only [pow_zero, one_mul, zero_add, pow_one]

private lemma measurable_thetaProcess_prod (u : ℝ) (t : ℕ) :
    Measurable fun z : ℝ × (ℕ → Bool) => thetaProcess u z.1 z.2 t := by
  induction t with
  | zero => exact measurable_fst
  | succ t ih =>
    simp only [thetaProcess_succ]
    exact Measurable.ite ((measurableSet_singleton true).preimage
      ((measurable_pi_apply t).comp measurable_snd)) (measurable_const.mul ih) measurable_const

/-- Stationarity of `thetaProcess`: if the initial state $\theta_0$ has distribution
`thetaLimitLaw p u` independently of the Bernoulli environment sequence $B$, then $\Theta_t(u)$
has distribution `thetaLimitLaw p u` for every $t \ge 0$. -/
theorem thetaProcess_stationary_of_thetaLimitLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p : unitInterval} (hp : p ≠ 1) (u : ℝ)
    {θ₀ : Ω → ℝ} {B : Ω → ℕ → Bool} (hθ₀_meas : Measurable θ₀) (hB_meas : Measurable B)
    (hθ₀_law : P.map θ₀ = thetaLimitLaw p u) (hB_law : P.map B = bernoulliSeqMeasure p)
    (hindep : IndepFun θ₀ B P) (t : ℕ) :
    P.map (fun ω => thetaProcess u (θ₀ ω) (B ω) t) = thetaLimitLaw p u := by
  have hm := measurable_thetaProcess_prod u t
  rw [show (fun ω => thetaProcess u (θ₀ ω) (B ω) t) =
      (fun z : ℝ × (ℕ → Bool) => thetaProcess u z.1 z.2 t) ∘ (fun ω => (θ₀ ω, B ω)) from rfl,
    ← Measure.map_map hm (hθ₀_meas.prodMk hB_meas),
    (indepFun_iff_map_prod_eq_prod_map_map hθ₀_meas.aemeasurable hB_meas.aemeasurable).mp hindep,
    hθ₀_law, hB_law,
    show ((thetaLimitLaw p u).prod (bernoulliSeqMeasure p)).map
        (fun z : ℝ × (ℕ → Bool) => thetaProcess u z.1 z.2 t) =
        ((thetaKernel p u ^ t : ProbabilityTheory.Kernel ℝ ℝ) ∘ₘ thetaLimitLaw p u) from (by
      ext s hs; rw [Measure.map_apply hm hs, Measure.prod_apply (hm hs),
        Measure.bind_apply hs ((thetaKernel p u ^ t).aemeasurable)]
      congr 1 with x; change (bernoulliSeqMeasure p) ((fun B => thetaProcess u x B t) ⁻¹' s) = _
      rw [← Measure.map_apply (measurable_thetaProcess_seq u x t) hs,
        map_thetaProcess_eq_kernel_pow, Measure.dirac_bind (thetaKernel p u ^ t).measurable x])]
  clear hm
  induction t with
  | zero => change Kernel.id ∘ₘ thetaLimitLaw p u = thetaLimitLaw p u; simp
  | succ t ih =>
    rw [pow_succ']; change (thetaKernel p u ∘ₖ (thetaKernel p u ^ t)) ∘ₘ thetaLimitLaw p u = _
    rw [← Measure.comp_assoc, ih, thetaKernel_invariant_thetaLimitLaw hp u]

/-- Distributional invariance of `thetaLimitLaw p u` under one step of `thetaProcess` proved
directly from the probability generating function identity
`integral_rpow_thetaProcess_one_eq_thetaLimitLaw` and moment-generating-function determinacy
(`TauCeti.Measure.ext_of_mgf`; `main.tex`, lines 441–455). -/
theorem map_thetaProcess_one_eq_thetaLimitLaw_of_pgf {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p : unitInterval} (hp : p ≠ 1) {u : ℝ}
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) {θ₀ : Ω → ℝ} {B : Ω → ℕ → Bool}
    (hθ₀_meas : Measurable θ₀) (hB_meas : Measurable B)
    (hθ₀_law : P.map θ₀ = thetaLimitLaw p u) (hB_law : P.map B = bernoulliSeqMeasure p)
    (hindep : IndepFun θ₀ B P) :
    P.map (fun ω => thetaProcess u (θ₀ ω) (B ω) 1) = thetaLimitLaw p u := by
  have hm : Measurable (fun ω => thetaProcess u (θ₀ ω) (B ω) 1) :=
    (measurable_thetaProcess_prod u 1).comp (hθ₀_meas.prodMk hB_meas)
  have : IsFiniteMeasure (P.map fun ω => thetaProcess u (θ₀ ω) (B ω) 1) :=
    Measure.isFiniteMeasure_map P (fun ω => thetaProcess u (θ₀ ω) (B ω) 1)
  have hint_exp : (0 : ℝ) ∈ interior (integrableExpSet id (thetaLimitLaw p u)) := by
    have huniv : integrableExpSet id (thetaLimitLaw p u) = Set.univ := by
      ext t
      simp only [integrableExpSet, mem_ofPred_eq, id_eq, mem_univ, iff_true]
      have hbd : ∀ k : ℕ, ‖Real.exp (t * u ^ k)‖ ≤ Real.exp |t| := fun k => by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
        have hu_pow : u ^ k ≤ 1 := pow_le_one₀ hu.1.le hu.2.le
        have hu_nn : 0 ≤ u ^ k := pow_nonneg hu.1.le k
        calc
          t * u ^ k ≤ |t * u ^ k| := le_abs_self _
          _ = |t| * |u ^ k| := abs_mul _ _
          _ = |t| * u ^ k := by rw [abs_of_nonneg hu_nn]
          _ ≤ |t| * 1 := mul_le_mul_of_nonneg_left hu_pow (abs_nonneg t)
          _ = |t| := mul_one _
      have hint_geom : Integrable (fun k : ℕ => Real.exp (t * u ^ k))
          (ProbabilityTheory.shiftedGeometricMeasure (unitInterval.symm p)) :=
        Integrable.of_bound
          (Real.continuous_exp.measurable.comp
            (measurable_const.mul Measurable.of_discrete)).aestronglyMeasurable
          (Real.exp |t|) (ae_of_all _ hbd)
      rw [thetaLimitLaw]
      exact (integrable_map_measure
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
        Measurable.of_discrete.aemeasurable).mpr hint_geom
    rw [huniv, interior_univ]
    exact mem_univ 0
  have hmgf : mgf id (thetaLimitLaw p u) =ᶠ[𝓝 0]
      mgf id (P.map fun ω => thetaProcess u (θ₀ ω) (B ω) 1) := by
    refine Filter.Eventually.of_forall fun t => ?_
    have hcont : Continuous fun x : ℝ => Real.exp (t * x) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_id)
    have hLHS : mgf id (thetaLimitLaw p u) t = ∫ ω, (Real.exp t) ^ θ₀ ω ∂P := by
      rw [mgf, ← hθ₀_law]
      dsimp only [id_eq]
      rw [integral_map hθ₀_meas.aemeasurable hcont.aestronglyMeasurable]
      simp_rw [Real.exp_mul]
    have hRHS : mgf id (P.map fun ω => thetaProcess u (θ₀ ω) (B ω) 1) t =
        ∫ ω, (Real.exp t) ^ thetaProcess u (θ₀ ω) (B ω) 1 ∂P := by
      rw [mgf]
      dsimp only [id_eq]
      rw [integral_map hm.aemeasurable hcont.aestronglyMeasurable]
      simp_rw [Real.exp_mul]
    rw [hLHS, hRHS]
    exact (integral_rpow_thetaProcess_one_eq_thetaLimitLaw hp hu (Real.exp_pos t)
      hθ₀_meas hB_meas hθ₀_law hB_law hindep).symm
  exact (TauCeti.Measure.ext_of_mgf hint_exp hmgf).symm

/-! ### Differentiability away from $u^k$, at $0$, and jump discontinuities at $u^k$ -/

/-- The limiting c.d.f. $F(x) = \mathbb{P}(u^G \le x)$ is differentiable (with derivative $0$) at
every $x \in \mathbb{R} \setminus (\{0\} \cup \{u^k : k \ge 1\})$ when $p \ne 1$ and
$u \in (0, 1)$. -/
theorem differentiableAt_cdf_thetaLimitLaw {p : unitInterval} (hp : p ≠ 1) {u x : ℝ}
    (hu0 : 0 < u) (hu1 : u < 1) (hx0 : x ≠ 0) (hxpow : ∀ k : ℕ, 1 ≤ k → x ≠ u ^ k) :
    DifferentiableAt ℝ (ProbabilityTheory.cdf (thetaLimitLaw p u)) x := by
  refine (HasDerivAt.differentiableAt
    ((hasDerivAt_const x (ProbabilityTheory.cdf (thetaLimitLaw p u) x)).congr_of_eventuallyEq ?_))
  rcases lt_trichotomy x 0 with hlt0 | rfl | hgt0
  · filter_upwards [Iio_mem_nhds hlt0] with y hy
    rw [cdf_thetaLimitLaw_of_le_zero p hu0 hy.le, cdf_thetaLimitLaw_of_le_zero p hu0 hlt0.le]
  · exact absurd rfl hx0
  · rcases lt_trichotomy x 1 with hlt1 | rfl | hgt1
    · obtain ⟨hk1, hkl, hku⟩ := thetaStepIndex_spec hu0 hu1 hgt0 hlt1
      filter_upwards [Ioo_mem_nhds (lt_of_le_of_ne hkl
        (hxpow (thetaStepIndex hu0 hu1 hgt0 hlt1) hk1).symm) hku] with y hy
      have hy0 : 0 < y := (pow_pos hu0 _).trans hy.1
      have hy1 : y < 1 := hy.2.trans_le (pow_le_one₀ hu0.le hu1.le)
      rw [cdf_thetaLimitLaw_eq_pow hp hu0 hu1 hy0 hy1,
        cdf_thetaLimitLaw_eq_pow hp hu0 hu1 hgt0 hlt1,
        (thetaStepIndex_unique hu0 hu1 hy0 hy1 hk1 hy.1.le hy.2).symm]
    · filter_upwards [Ioi_mem_nhds hu1] with y hy
      rw [cdf_thetaLimitLaw_of_one_le p hu0.le hu1.le le_rfl]
      rcases le_or_gt 1 y with h1y | hy1
      · exact cdf_thetaLimitLaw_of_one_le p hu0.le hu1.le h1y
      · rw [cdf_thetaLimitLaw_eq_pow hp hu0 hu1 (hu0.trans hy) hy1, (thetaStepIndex_unique hu0 hu1
          (hu0.trans hy) hy1 le_rfl (by simpa using hy.le) (by simpa using hy1)).symm]; simp
    · filter_upwards [Ioi_mem_nhds hgt1] with y hy
      rw [cdf_thetaLimitLaw_of_one_le p hu0.le hu1.le hy.le,
        cdf_thetaLimitLaw_of_one_le p hu0.le hu1.le hgt1.le]

/-- The limiting c.d.f. $F(x) = \mathbb{P}(u^G \le x)$ is differentiable at $x = 0$ if and only
if $p < u$ (when $0 < p < 1$ and $u \in (0, 1)$). -/
theorem differentiableAt_cdf_thetaLimitLaw_zero_iff {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : p ≠ 1) {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    DifferentiableAt ℝ (ProbabilityTheory.cdf (thetaLimitLaw p u)) 0 ↔ (p : ℝ) < u := by
  let F := ProbabilityTheory.cdf (thetaLimitLaw p u)
  have hF0 : F 0 = 0 := cdf_thetaLimitLaw_of_le_zero p hu0 le_rfl
  constructor
  · intro hdiff
    by_contra hle
    have hup : u ≤ (p : ℝ) := not_lt.mp hle
    have hf : HasDerivAt F (deriv F 0) 0 := hdiff.hasDerivAt
    have htend := hasDerivAt_iff_tendsto.mp hf
    simp only [sub_zero, hF0, smul_eq_mul, Real.norm_eq_abs] at htend
    have hderiv0 : deriv F 0 = 0 := by
      let x : ℕ → ℝ := fun n => -((n : ℝ) + 1)⁻¹
      have hx_neg : ∀ n, x n < 0 := fun n => neg_lt_zero.mpr (inv_pos.mpr (by positivity))
      have hx_tend : Tendsto x atTop (nhds 0) := by
        simpa [x] using (tendsto_inv_atTop_zero.comp
          ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)).neg
      have hconst : (fun n => |x n|⁻¹ * |F (x n) - x n * deriv F 0|) =
          fun _ => |deriv F 0| := by
        ext n
        rw [cdf_thetaLimitLaw_of_le_zero p hu0 (hx_neg n).le, zero_sub, abs_neg, abs_neg,
          abs_mul, ← mul_assoc]
        simp only [x, abs_neg, abs_inv, inv_inv]
        rw [mul_inv_cancel₀ (abs_ne_zero.mpr (by positivity : (n : ℝ) + 1 ≠ 0)), one_mul]
      have hlim := htend.comp hx_tend
      rw [show (fun x' => |x'|⁻¹ * |F x' - x' * deriv F 0|) ∘ x = fun _ => |deriv F 0| from
        hconst] at hlim
      exact abs_eq_zero.mp (tendsto_nhds_unique (f := fun _ : ℕ => |deriv F 0|)
        tendsto_const_nhds hlim)
    rw [hderiv0] at htend
    simp only [mul_zero, sub_zero] at htend
    let y : ℕ → ℝ := fun n => u ^ (n + 1)
    have hy_tend : Tendsto y atTop (nhds 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hu0.le hu1).comp (tendsto_add_atTop_nat 1)
    have hbound : ∀ n : ℕ, u⁻¹ ≤ |y n|⁻¹ * |F (y n)| := fun n => by
      have hy0 : 0 < y n := pow_pos hu0 (n + 1)
      have hy1 : y n < 1 := pow_lt_one₀ hu0.le hu1 (Nat.succ_ne_zero n)
      have hk_eq : n + 1 = thetaStepIndex hu0 hu1 hy0 hy1 :=
        thetaStepIndex_unique hu0 hu1 hy0 hy1 (by omega) le_rfl
          (pow_lt_pow_right_of_lt_one₀ hu0 hu1 (Nat.lt_succ_self n))
      rw [cdf_thetaLimitLaw_eq_pow hp1 hu0 hu1 hy0 hy1, ← hk_eq, Nat.add_sub_cancel,
        abs_of_pos hy0, abs_of_nonneg (pow_nonneg p.2.1 n)]
      have h1pu : 1 ≤ (p : ℝ) / u := (one_le_div hu0).mpr hup
      have hpow_ge : 1 ≤ ((p : ℝ) / u) ^ n := one_le_pow₀ h1pu
      have hcalc : (u ^ (n + 1))⁻¹ * (p : ℝ) ^ n = u⁻¹ * ((p : ℝ) / u) ^ n := by
        rw [pow_succ', mul_inv, div_eq_mul_inv, mul_pow]
        ring
      rw [hcalc]
      exact le_mul_of_one_le_right (inv_pos.mpr hu0).le hpow_ge
    have hu_inv_le : u⁻¹ ≤ 0 :=
      ge_of_tendsto (htend.comp hy_tend) (Eventually.of_forall hbound)
    linarith [inv_pos.mpr hu0]
  · intro hpu
    refine HasDerivAt.differentiableAt (hasDerivAt_iff_tendsto (f' := 0).mpr ?_)
    have hF0' : ProbabilityTheory.cdf (thetaLimitLaw p u) 0 = 0 := hF0
    simp only [sub_zero, hF0', smul_eq_mul, mul_zero, Real.norm_eq_abs]
    rw [Metric.tendsto_nhds_nhds]
    intro ε hε
    have hr0 : 0 ≤ (p : ℝ) / u := (div_pos hp0 hu0).le
    have hr1 : (p : ℝ) / u < 1 := (div_lt_one hu0).mpr hpu
    have hpow_tend : Tendsto (fun n : ℕ => u⁻¹ * ((p : ℝ) / u) ^ n) atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul u⁻¹
    obtain ⟨N, hN⟩ := (hpow_tend.eventually (Iio_mem_nhds hε)).exists
    refine ⟨u ^ (N + 1), pow_pos hu0 (N + 1), fun y hy => ?_⟩
    rw [Real.dist_eq, sub_zero] at hy ⊢
    rcases le_or_gt y 0 with hy0 | hy0
    · rw [cdf_thetaLimitLaw_of_le_zero p hu0 hy0, abs_zero, mul_zero, abs_zero]
      exact hε
    · have hy_lt_pow : y < u ^ (N + 1) := (abs_lt.mp hy).2
      have hy1 : y < 1 := hy_lt_pow.trans (pow_lt_one₀ hu0.le hu1 (Nat.succ_ne_zero N))
      let k := thetaStepIndex hu0 hu1 hy0 hy1
      obtain ⟨hk1, hkl, _⟩ := thetaStepIndex_spec hu0 hu1 hy0 hy1
      have hNk : N + 1 < k := by
        by_contra hle
        exact absurd
          ((pow_le_pow_of_le_one hu0.le hu1.le (not_lt.mp hle)).trans hkl)
          (not_le_of_gt hy_lt_pow)
      have hNk1 : N ≤ k - 1 := by omega
      have hpow_le : ((p : ℝ) / u) ^ (k - 1) ≤ ((p : ℝ) / u) ^ N :=
        pow_le_pow_of_le_one hr0 hr1.le hNk1
      rw [cdf_thetaLimitLaw_eq_pow hp1 hu0 hu1 hy0 hy1]
      change |(|y|⁻¹ * |(p : ℝ) ^ (k - 1)|)| < ε
      have hnn : 0 ≤ |y|⁻¹ * |(p : ℝ) ^ (k - 1)| := by positivity
      rw [abs_of_nonneg hnn, abs_of_pos hy0, abs_of_nonneg (pow_nonneg p.2.1 _)]
      have huk_pos : 0 < u ^ k := pow_pos hu0 k
      have hy_inv_le : y⁻¹ ≤ (u ^ k)⁻¹ := (inv_le_inv₀ hy0 huk_pos).mpr hkl
      have hk_eq : k = (k - 1) + 1 := by omega
      have hcalc : (u ^ k)⁻¹ * (p : ℝ) ^ (k - 1) = u⁻¹ * ((p : ℝ) / u) ^ (k - 1) := by
        conv_lhs => rw [hk_eq, pow_succ']
        rw [mul_inv, div_eq_mul_inv, mul_pow]
        simp only [Nat.add_sub_cancel]
        ring
      calc
        y⁻¹ * (p : ℝ) ^ (k - 1) ≤ (u ^ k)⁻¹ * (p : ℝ) ^ (k - 1) :=
          mul_le_mul_of_nonneg_right hy_inv_le (pow_nonneg p.2.1 _)
        _ = u⁻¹ * ((p : ℝ) / u) ^ (k - 1) := hcalc
        _ ≤ u⁻¹ * ((p : ℝ) / u) ^ N :=
          mul_le_mul_of_nonneg_left hpow_le (inv_pos.mpr hu0).le
        _ < ε := hN

/-- At every atom $x = u^k$ ($k \ge 1$), the limiting c.d.f. $F$ has a positive jump
$(1 - p) p^{k - 1} > 0$ when $0 < p < 1$ and $u \in (0, 1)$, so $F$ is not differentiable at
$u^k$. -/
theorem not_differentiableAt_cdf_thetaLimitLaw_pow {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : p ≠ 1) {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) {k : ℕ} (hk : 1 ≤ k) :
    ¬ DifferentiableAt ℝ (ProbabilityTheory.cdf (thetaLimitLaw p u)) (u ^ k) := by
  intro hdiff
  have hx0 : 0 < u ^ k := pow_pos hu0 k
  have hx1 : u ^ k < 1 := pow_lt_one₀ hu0.le hu1 (by omega)
  have hgap : 0 < u ^ k - u ^ (k + 1) :=
    sub_pos.mpr (pow_lt_pow_right_of_lt_one₀ hu0 hu1 (Nat.lt_succ_self k))
  let y : ℕ → ℝ := fun n => u ^ k - (u ^ k - u ^ (k + 1)) / ((n : ℝ) + 2)
  have hy_val : ∀ n : ℕ,
      ProbabilityTheory.cdf (thetaLimitLaw p u) (y n) = (p : ℝ) ^ k := fun n => by
    have hlt := div_lt_self hgap (by linarith [Nat.cast_nonneg (α := ℝ) n] : (1 : ℝ) < (n : ℝ) + 2)
    have hy_gt : u ^ (k + 1) < y n := by dsimp [y]; linarith
    have hy_lt : y n < u ^ k := sub_lt_self _ (div_pos hgap (by positivity))
    rw [cdf_thetaLimitLaw_eq_pow hp1 hu0 hu1 ((pow_pos hu0 (k + 1)).trans hy_gt) (hy_lt.trans hx1),
      (thetaStepIndex_unique hu0 hu1 ((pow_pos hu0 (k + 1)).trans hy_gt) (hy_lt.trans hx1)
        (by omega) hy_gt.le (by simpa using hy_lt)).symm, Nat.add_sub_cancel]
  have heq : (p : ℝ) ^ (k - 1) = (p : ℝ) ^ k := tendsto_nhds_unique
    (by rw [thetaStepIndex_unique hu0 hu1 hx0 hx1 hk le_rfl
          (pow_lt_pow_right_of_lt_one₀ hu0 hu1 (by omega)),
          ← cdf_thetaLimitLaw_eq_pow hp1 hu0 hu1 hx0 hx1]
        exact hdiff.continuousAt.tendsto.comp (by
          simpa [y] using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
            ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds))))
    (tendsto_const_nhds.congr fun n => (hy_val n).symm)
  linarith [pow_lt_pow_right_of_lt_one₀ hp0
    (lt_of_le_of_ne p.2.2 (Subtype.coe_ne_coe.mpr hp1)) (by omega : k - 1 < k)]

/-- Whenever $u \le p$ (with $0 < p < 1$ and $u \in (0, 1)$), the limiting c.d.f. $F$ fails to be
differentiable at $x = 0$ (even though $0 \notin \{u^k : k \ge 1\}$), refining the remark in
`main.tex`, line 499. -/
theorem not_differentiableAt_cdf_thetaLimitLaw_zero_of_le {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : p ≠ 1) {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (hup : u ≤ (p : ℝ)) :
    ¬ DifferentiableAt ℝ (ProbabilityTheory.cdf (thetaLimitLaw p u)) 0 := by
  rw [differentiableAt_cdf_thetaLimitLaw_zero_iff hp0 hp1 hu0 hu1]
  exact not_lt.mpr hup

/-- Concrete counterexample witness (`p = 1 / 2`, `u = 1 / 2`) showing that the limiting c.d.f.
of `thetaLimitLaw p u` can fail to be differentiable at $x = 0 \notin \{u^k : k \ge 1\}$,
refining `main.tex`, line 499. -/
theorem not_differentiableAt_cdf_thetaLimitLaw_zero_counterexample :
    let p : unitInterval := ⟨1 / 2, by norm_num⟩
    let u : ℝ := 1 / 2
    0 < (p : ℝ) ∧ p ≠ 1 ∧ 0 < u ∧ u < 1 ∧ (∀ k : ℕ, 1 ≤ k → (0 : ℝ) ≠ u ^ k) ∧
      ¬ DifferentiableAt ℝ (ProbabilityTheory.cdf (thetaLimitLaw p u)) 0 := by
  intro p u
  have hp0 : 0 < (p : ℝ) := by norm_num [p]
  have hp1 : p ≠ 1 := by
    intro h
    have hval : (p : ℝ) = (1 : ℝ) := congrArg Subtype.val h
    norm_num [p] at hval
  have hu0 : 0 < u := by norm_num [u]
  have hu1 : u < 1 := by norm_num [u]
  refine ⟨hp0, hp1, hu0, hu1, fun k _ => (pow_pos hu0 k).ne, ?_⟩
  exact not_differentiableAt_cdf_thetaLimitLaw_zero_of_le hp0 hp1 hu0 hu1 le_rfl

/-- Complete sharp differentiability characterization for the limiting c.d.f.
$F(x) = \mathbb{P}(u^G \le x)$ when $0 < p < 1$ and $u \in (0, 1)$: $F$ is differentiable at
$x \in \mathbb{R}$ if and only if $(x \ne 0 \lor p < u)$ and $x \notin \{u^k : k \ge 1\}$. -/
theorem differentiableAt_cdf_thetaLimitLaw_iff {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : p ≠ 1) {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (x : ℝ) :
    DifferentiableAt ℝ (ProbabilityTheory.cdf (thetaLimitLaw p u)) x ↔
      (x ≠ 0 ∨ (p : ℝ) < u) ∧ ∀ k : ℕ, 1 ≤ k → x ≠ u ^ k := by
  constructor
  · intro hdiff
    refine ⟨?_, fun k hk hxk => ?_⟩
    · by_cases hx0 : x = 0
      · right
        rw [hx0] at hdiff
        exact (differentiableAt_cdf_thetaLimitLaw_zero_iff hp0 hp1 hu0 hu1).mp hdiff
      · exact Or.inl hx0
    · rw [hxk] at hdiff
      exact not_differentiableAt_cdf_thetaLimitLaw_pow hp0 hp1 hu0 hu1 hk hdiff
  · rintro ⟨hx0_or, hxpow⟩
    by_cases hx0 : x = 0
    · rw [hx0]
      refine (differentiableAt_cdf_thetaLimitLaw_zero_iff hp0 hp1 hu0 hu1).mpr ?_
      rcases hx0_or with hne | hpu
      · exact absurd hx0 hne
      · exact hpu
    · exact differentiableAt_cdf_thetaLimitLaw hp1 hu0 hu1 hx0 hxpow

private lemma prod_map_fst_thetaLimitLaw (p : unitInterval) (u : ℝ) :
    ((thetaLimitLaw p u).prod (bernoulliSeqMeasure p)).map Prod.fst = thetaLimitLaw p u := by
  rw [Measure.map_fst_prod, measure_univ, one_smul]

private lemma prod_map_snd_bernoulliSeqMeasure (p : unitInterval) (u : ℝ) :
    ((thetaLimitLaw p u).prod (bernoulliSeqMeasure p)).map Prod.snd = bernoulliSeqMeasure p := by
  rw [Measure.map_snd_prod, measure_univ, one_smul]

private lemma indepFun_fst_snd_thetaProd (p : unitInterval) (u : ℝ) :
    IndepFun (Prod.fst : ℝ × (ℕ → Bool) → ℝ) Prod.snd
      ((thetaLimitLaw p u).prod (bernoulliSeqMeasure p)) :=
  (indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
    measurable_snd.aemeasurable).mpr (by
      rw [show (fun ω : ℝ × (ℕ → Bool) => (ω.1, ω.2)) = id from rfl, Measure.map_id,
        prod_map_fst_thetaLimitLaw, prod_map_snd_bernoulliSeqMeasure])

/-- Unconditional non-degenerate joint-hypothesis witness instantiating all hypotheses and
conclusions of `integral_rpow_thetaProcess_one_eq_thetaLimitLaw`,
`map_thetaProcess_one_eq_thetaLimitLaw_of_pgf`, `thetaProcess_stationary_of_thetaLimitLaw`,
`tendsto_probabilityMeasure_thetaProcess_general`, and `differentiableAt_cdf_thetaLimitLaw_iff`
on `ℝ × (ℕ → Bool)` with product measure `(thetaLimitLaw p u).prod (bernoulliSeqMeasure p)`
at `p = 1 / 2`, `u₁ = 1 / 3` (non-differentiable at `0`), and `u₂ = 2 / 3` (differentiable at
`0`). -/
theorem thetaProcess_nonvacuity :
    let p : unitInterval := ⟨1 / 2, by norm_num⟩
    let u₁ : ℝ := 1 / 3
    let u₂ : ℝ := 2 / 3
    let P₁ : Measure (ℝ × (ℕ → Bool)) := (thetaLimitLaw p u₁).prod (bernoulliSeqMeasure p)
    let P₂ : Measure (ℝ × (ℕ → Bool)) := (thetaLimitLaw p u₂).prod (bernoulliSeqMeasure p)
    0 < (p : ℝ) ∧ p ≠ 1 ∧ u₁ ∈ Set.Ioo (0 : ℝ) 1 ∧ u₂ ∈ Set.Ioo (0 : ℝ) 1 ∧
      IsProbabilityMeasure P₁ ∧ IsProbabilityMeasure P₂ ∧
      Measurable (Prod.fst : ℝ × (ℕ → Bool) → ℝ) ∧
      Measurable (Prod.snd : ℝ × (ℕ → Bool) → ℕ → Bool) ∧
      P₁.map Prod.fst = thetaLimitLaw p u₁ ∧ P₁.map Prod.snd = bernoulliSeqMeasure p ∧
      P₂.map Prod.fst = thetaLimitLaw p u₂ ∧ P₂.map Prod.snd = bernoulliSeqMeasure p ∧
      IndepFun (Prod.fst : ℝ × (ℕ → Bool) → ℝ) Prod.snd P₁ ∧
      IndepFun (Prod.fst : ℝ × (ℕ → Bool) → ℝ) Prod.snd P₂ ∧
      (∀ s : ℝ, 0 < s →
        ∫ ω, s ^ thetaProcess u₁ ω.1 ω.2 1 ∂P₁ = ∫ ω, s ^ ω.1 ∂P₁) ∧
      (P₁.map (fun ω => thetaProcess u₁ ω.1 ω.2 1) = thetaLimitLaw p u₁) ∧
      (∀ t : ℕ, P₁.map (fun ω => thetaProcess u₁ ω.1 ω.2 t) = thetaLimitLaw p u₁) ∧
      Tendsto (fun t => (P₁.map fun ω => thetaProcess u₁ u₁ ω.2 t).toProbabilityMeasure)
        atTop (nhds (thetaLimitLaw p u₁).toProbabilityMeasure) ∧
      ¬ DifferentiableAt ℝ (ProbabilityTheory.cdf (thetaLimitLaw p u₁)) 0 ∧
      (∀ s : ℝ, 0 < s →
        ∫ ω, s ^ thetaProcess u₂ ω.1 ω.2 1 ∂P₂ = ∫ ω, s ^ ω.1 ∂P₂) ∧
      (P₂.map (fun ω => thetaProcess u₂ ω.1 ω.2 1) = thetaLimitLaw p u₂) ∧
      (∀ t : ℕ, P₂.map (fun ω => thetaProcess u₂ ω.1 ω.2 t) = thetaLimitLaw p u₂) ∧
      Tendsto (fun t => (P₂.map fun ω => thetaProcess u₂ u₂ ω.2 t).toProbabilityMeasure)
        atTop (nhds (thetaLimitLaw p u₂).toProbabilityMeasure) ∧
      DifferentiableAt ℝ (ProbabilityTheory.cdf (thetaLimitLaw p u₂)) 0 := by
  intro p u₁ u₂ P₁ P₂
  have hp0 : 0 < (p : ℝ) := by norm_num [p]
  have hp1 : p ≠ 1 := by
    intro h
    have hval : (p : ℝ) = (1 : ℝ) := congrArg Subtype.val h
    norm_num [p] at hval
  have hu₁ : u₁ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num [u₁], by norm_num [u₁]⟩
  have hu₂ : u₂ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num [u₂], by norm_num [u₂]⟩
  have hP₁ : IsProbabilityMeasure P₁ := inferInstance
  have hP₂ : IsProbabilityMeasure P₂ := inferInstance
  have hfst : Measurable (Prod.fst : ℝ × (ℕ → Bool) → ℝ) := measurable_fst
  have hsnd : Measurable (Prod.snd : ℝ × (ℕ → Bool) → ℕ → Bool) := measurable_snd
  have hfst₁ : P₁.map Prod.fst = thetaLimitLaw p u₁ := prod_map_fst_thetaLimitLaw p u₁
  have hsnd₁ : P₁.map Prod.snd = bernoulliSeqMeasure p := prod_map_snd_bernoulliSeqMeasure p u₁
  have hfst₂ : P₂.map Prod.fst = thetaLimitLaw p u₂ := prod_map_fst_thetaLimitLaw p u₂
  have hsnd₂ : P₂.map Prod.snd = bernoulliSeqMeasure p := prod_map_snd_bernoulliSeqMeasure p u₂
  have hindep₁ : IndepFun (Prod.fst : ℝ × (ℕ → Bool) → ℝ) Prod.snd P₁ :=
    indepFun_fst_snd_thetaProd p u₁
  have hindep₂ : IndepFun (Prod.fst : ℝ × (ℕ → Bool) → ℝ) Prod.snd P₂ :=
    indepFun_fst_snd_thetaProd p u₂
  refine ⟨hp0, hp1, hu₁, hu₂, hP₁, hP₂, hfst, hsnd, hfst₁, hsnd₁, hfst₂, hsnd₂, hindep₁, hindep₂,
    fun s hs => integral_rpow_thetaProcess_one_eq_thetaLimitLaw hp1 hu₁ hs hfst hsnd hfst₁ hsnd₁
      hindep₁,
    map_thetaProcess_one_eq_thetaLimitLaw_of_pgf hp1 hu₁ hfst hsnd hfst₁ hsnd₁ hindep₁,
    fun t => thetaProcess_stationary_of_thetaLimitLaw hp1 u₁ hfst hsnd hfst₁ hsnd₁ hindep₁ t,
    tendsto_probabilityMeasure_thetaProcess_general hp1 hu₁.1 hu₁.2 hsnd hsnd₁,
    ?_,
    fun s hs => integral_rpow_thetaProcess_one_eq_thetaLimitLaw hp1 hu₂ hs hfst hsnd hfst₂ hsnd₂
      hindep₂,
    map_thetaProcess_one_eq_thetaLimitLaw_of_pgf hp1 hu₂ hfst hsnd hfst₂ hsnd₂ hindep₂,
    fun t => thetaProcess_stationary_of_thetaLimitLaw hp1 u₂ hfst hsnd hfst₂ hsnd₂ hindep₂ t,
    tendsto_probabilityMeasure_thetaProcess_general hp1 hu₂.1 hu₂.2 hsnd hsnd₂,
    ?_⟩
  · rw [differentiableAt_cdf_thetaLimitLaw_iff hp0 hp1 hu₁.1 hu₁.2 0]
    rintro ⟨h0 | hlt, _⟩
    · exact h0 rfl
    · norm_num [p, u₁] at hlt
  · rw [differentiableAt_cdf_thetaLimitLaw_iff hp0 hp1 hu₂.1 hu₂.2 0]
    exact ⟨Or.inr (by norm_num [p, u₂]), fun k _ => (pow_pos hu₂.1 k).ne⟩

end Papers.arxiv_2211_00751
