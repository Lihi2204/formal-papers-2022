module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takuo Matsubara, Jeremias Knoblauch,
   François-Xavier Briol, Chris. J. Oates, "Generalised Bayesian Inference for Discrete
   Intractable Likelihood", arXiv:2206.08420 (v2), https://arxiv.org/abs/2206.08420. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_08420.DiscreteOperators
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Discrete Fisher Divergence and Score Injectivity

Formalizes positive discrete probability distributions, the $L^2(q, \mathbb{R}^d)$ bridge,
the unnormalized-function counterexample and positive-PMF repair for injectivity of
$\mu_p = (\nabla^- p)/p$ (`prop: injection`), the discrete Fisher divergence (`def: dif_sd`),
the integration-by-parts expansion (`prop: dif_sd_1`, `eq:ssd`), the empirical DFD loss
(`eq:dfd_model`, `eq: our fn`), and order-preserving transformation invariance for
`arXiv:2206.08420v2`.
-/

public section

namespace Papers.arxiv_2206_08420

open MeasureTheory Order

universe u v

/-! ### Positive Probability Distributions and $L^2(q, \mathbb{R}^d)$ Bridge -/

section PosProb

variable {d : ℕ} {S : Fin d → Type u}

/-- A strictly positive probability mass function on $\mathcal{X}$. -/
def IsPosProbDist (p : X S → ℝ) : Prop :=
  (∀ x, 0 < p x) ∧ Summable p ∧ ∑' x, p x = 1
/-- Unfolding equation for `IsPosProbDist`. -/
theorem isPosProbDist_def :
    (IsPosProbDist : (X S → ℝ) → Prop) =
      fun p ↦ (∀ x, 0 < p x) ∧ Summable p ∧ ∑' x, p x = 1 := by rfl
/-- Characterization of `IsPosProbDist`. -/
@[simp] theorem isPosProbDist_iff (p : X S → ℝ) :
    IsPosProbDist p ↔ (∀ x, 0 < p x) ∧ Summable p ∧ ∑' x, p x = 1 := by rfl
/-- Strict positivity of a positive probability mass function. -/
theorem IsPosProbDist.pos {p : X S → ℝ} (hp : IsPosProbDist p) (x : X S) : 0 < p x := hp.1 x
/-- Nonnegativity of a positive probability mass function. -/
theorem IsPosProbDist.nonneg {p : X S → ℝ} (hp : IsPosProbDist p) (x : X S) : 0 ≤ p x :=
  (hp.pos x).le
/-- Nonvanishing of a positive probability mass function. -/
theorem IsPosProbDist.ne_zero {p : X S → ℝ} (hp : IsPosProbDist p) (x : X S) : p x ≠ 0 :=
  (hp.pos x).ne'
/-- Summability of a positive probability mass function. -/
theorem IsPosProbDist.summable {p : X S → ℝ} (hp : IsPosProbDist p) : Summable p := hp.2.1
/-- Normalization of a positive probability mass function. -/
theorem IsPosProbDist.tsum_eq_one {p : X S → ℝ} (hp : IsPosProbDist p) : ∑' x, p x = 1 := hp.2.2

/-- A positive probability mass function forces $\mathcal{X}$ to be nonempty. -/
theorem IsPosProbDist.nonempty {p : X S → ℝ} (hp : IsPosProbDist p) : Nonempty (X S) := by
  by_contra h
  have : IsEmpty (X S) := not_nonempty_iff.mp h
  have h0 : (∑' x : X S, p x) = 0 := tsum_empty
  linarith [hp.tsum_eq_one]

/-- The discrete measure on $\mathcal{X}$ with density `p` relative to counting measure. -/
noncomputable def posProbMeasure [MeasurableSpace (X S)] (p : X S → ℝ) : Measure (X S) :=
  Measure.count.withDensity (fun x ↦ ENNReal.ofReal (p x))
/-- Unfolding equation for `posProbMeasure`. -/
theorem posProbMeasure_def [MeasurableSpace (X S)] :
    (posProbMeasure : (X S → ℝ) → Measure (X S)) =
      fun p ↦ Measure.count.withDensity (fun x ↦ ENNReal.ofReal (p x)) := by rfl
/-- Evaluation of `posProbMeasure p` on a measurable set. -/
theorem posProbMeasure_apply [MeasurableSpace (X S)] (p : X S → ℝ) {s : Set (X S)}
    (hs : MeasurableSet s) :
    posProbMeasure p s = ∫⁻ x in s, ENNReal.ofReal (p x) ∂Measure.count := by
  rw [posProbMeasure_def, withDensity_apply _ hs]
/-- Singleton mass under `posProbMeasure p`. -/
@[simp] theorem posProbMeasure_singleton [MeasurableSpace (X S)] [MeasurableSingletonClass (X S)]
    (p : X S → ℝ) (x : X S) : posProbMeasure p {x} = ENNReal.ofReal (p x) := by
  rw [posProbMeasure_apply p (MeasurableSet.singleton x), lintegral_singleton]
  simp

/-- A positive probability mass function induces a probability measure `posProbMeasure p`. -/
theorem isProbabilityMeasure_posProbMeasure [MeasurableSpace (X S)]
    [MeasurableSingletonClass (X S)] {p : X S → ℝ} (hp : IsPosProbDist p) :
    IsProbabilityMeasure (posProbMeasure p) := by
  refine ⟨?_⟩
  rw [posProbMeasure_apply p MeasurableSet.univ, setLIntegral_univ, lintegral_count,
    ← ENNReal.ofReal_tsum_of_nonneg hp.nonneg hp.summable, hp.tsum_eq_one, ENNReal.ofReal_one]

/-- Integrability with respect to `posProbMeasure p` reduces to summability weighted by `p`. -/
theorem integrable_posProbMeasure_iff [MeasurableSpace (X S)] [Countable (X S)]
    [MeasurableSingletonClass (X S)] {p : X S → ℝ} (hp : ∀ x, 0 ≤ p x)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : X S → E} :
    Integrable g (posProbMeasure p) ↔ Summable (fun x ↦ p x * ‖g x‖) := by
  rw [posProbMeasure_def, integrable_withDensity_iff_integrable_smul' (measurable_of_countable _)
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top), integrable_count_iff]
  refine summable_congr fun x ↦ ?_
  rw [ENNReal.toReal_ofReal (hp x), norm_smul, Real.norm_of_nonneg (hp x)]

/-- Bochner integral with respect to `posProbMeasure p` equals the weighted `tsum`. -/
theorem integral_posProbMeasure_eq_tsum [MeasurableSpace (X S)] [Countable (X S)]
    [MeasurableSingletonClass (X S)] {p : X S → ℝ} (hp : ∀ x, 0 ≤ p x)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {g : X S → E}
    (hg : Integrable g (posProbMeasure p)) :
    (∫ x, g x ∂posProbMeasure p) = ∑' x, p x • g x := by
  have hmeas : Measurable (fun x : X S ↦ ENNReal.ofReal (p x)) := measurable_of_countable _
  have hlt : ∀ᵐ x ∂Measure.count, ENNReal.ofReal (p x) < ⊤ :=
    Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  have hint : Integrable (fun x ↦ (ENNReal.ofReal (p x)).toReal • g x) Measure.count :=
    (integrable_withDensity_iff_integrable_smul' hmeas hlt).mp hg
  rw [posProbMeasure_def, integral_withDensity_eq_integral_toReal_smul hmeas hlt,
    integral_countable hint]
  refine tsum_congr fun x ↦ ?_
  rw [ENNReal.toReal_ofReal (hp x)]
  simp

/-- Membership of a vector field $h : \mathcal{X} \to \mathbb{R}^d$ in $L^2(q, \mathbb{R}^d)$. -/
def InL2Vec (q : X S → ℝ) (h : X S → Fin d → ℝ) : Prop :=
  ∀ i : Fin d, Summable (fun x : X S ↦ q x * h x i ^ 2)
/-- Unfolding equation for `InL2Vec`. -/
theorem inL2Vec_def :
    (InL2Vec (S := S)) = fun q h ↦ ∀ i : Fin d, Summable (fun x : X S ↦ q x * h x i ^ 2) := by
  rfl
/-- Characterization of `InL2Vec`. -/
@[simp] theorem inL2Vec_iff (q : X S → ℝ) (h : X S → Fin d → ℝ) :
    InL2Vec q h ↔ ∀ i : Fin d, Summable (fun x : X S ↦ q x * h x i ^ 2) := by rfl

/-- For nonnegative $q$, `InL2Vec q h` means summability of $q(\bm{x}) \|h(\bm{x})\|^2$. -/
theorem inL2Vec_iff_summable_sum {q : X S → ℝ} (hq : ∀ x, 0 ≤ q x) (h : X S → Fin d → ℝ) :
    InL2Vec q h ↔ Summable (fun x : X S ↦ q x * ∑ i : Fin d, h x i ^ 2) := by
  simp only [inL2Vec_iff, Finset.mul_sum]
  refine ⟨fun hi ↦ summable_sum fun i _ ↦ hi i, fun hsum i ↦ ?_⟩
  exact Summable.of_nonneg_of_le (fun x ↦ mul_nonneg (hq x) (sq_nonneg _))
    (fun x ↦ Finset.single_le_sum (f := fun j ↦ q x * h x j ^ 2)
      (fun j _ ↦ mul_nonneg (hq x) (sq_nonneg _)) (Finset.mem_univ i)) hsum

/-- Equivalence between `InL2Vec q h` and `MeasureTheory.MemLp` in `EuclideanSpace ℝ (Fin d)`. -/
theorem inL2Vec_iff_memLp [MeasurableSpace (X S)] [Countable (X S)]
    [MeasurableSingletonClass (X S)] {q : X S → ℝ} (hq : ∀ x, 0 ≤ q x)
    (h : X S → Fin d → ℝ) :
    InL2Vec q h ↔ MemLp (fun x ↦ WithLp.toLp 2 (h x)) 2 (posProbMeasure q) := by
  have hae : AEStronglyMeasurable (fun x : X S ↦ WithLp.toLp 2 (h x)) (posProbMeasure q) :=
    AEStronglyMeasurable.of_discrete
  rw [memLp_two_iff_integrable_sq_norm hae, integrable_posProbMeasure_iff hq,
    inL2Vec_iff_summable_sum hq]
  refine summable_congr fun x ↦ ?_
  rw [Real.norm_of_nonneg (sq_nonneg _), EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs, sq_abs]

private lemma extZero_const_mul (c : ℝ) (p : X S → ℝ) (y : XStar S) :
    extZero (fun x ↦ c * p x) y = c * extZero p y := by
  by_cases hall : ∀ i, (y i).isSome <;> simp [extZero_def, hall]

private lemma tsum_finset_sum_comm {ι : Type*} (s : Finset ι) (f : ι → X S → ℝ)
    (hf : ∀ i ∈ s, Summable (f i)) :
    (∑' x : X S, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∑' x : X S, f i x :=
  (hasSum_sum fun i hi ↦ (hf i hi).hasSum).tsum_eq

private lemma eq_zero_of_tsum_eq_zero_of_nonneg {f : X S → ℝ}
    (hnn : ∀ x, 0 ≤ f x) (hsum : Summable f) (hzero : ∑' x, f x = 0) (x : X S) :
    f x = 0 := by
  have hle : f x ≤ ∑' y, f y := by
    simpa only [Finset.sum_singleton] using hsum.sum_le_tsum {x} fun y _ ↦ hnn y
  linarith [hnn x]

end PosProb

section ScoreRatio

variable {d : ℕ} {S : Fin d → Type u}
variable [∀ i, LinearOrder (S i)] [∀ i, LocallyFiniteOrder (S i)]

/-- Discrete score ratio $(\nabla^- p(\bm{x}))_i / p(\bm{x})$. -/
noncomputable def scoreRatio (p : X S → ℝ) (x : X S) (i : Fin d) : ℝ := bwdDiff p x i / p x
/-- Unfolding equation for `scoreRatio`. -/
theorem scoreRatio_def : (scoreRatio (S := S)) = fun p x i ↦ bwdDiff p x i / p x := by rfl
/-- Evaluation formula for `scoreRatio`. -/
@[simp] theorem scoreRatio_apply (p : X S → ℝ) (x : X S) (i : Fin d) :
    scoreRatio p x i = bwdDiff p x i / p x := by rfl

/-- When $p(\bm{x}) \neq 0$, `scoreRatio p x i` equals $1 - p(\bm{x}^{i-}) / p(\bm{x})$. -/
theorem scoreRatio_eq_one_sub {p : X S → ℝ} {x : X S} (hx : p x ≠ 0) (i : Fin d) :
    scoreRatio p x i = 1 - extZero p (coordMinus i (embedX x)) / p x := by
  rw [scoreRatio_apply, bwdDiff_apply, sub_div, div_self hx]

/-- Complementary ratio formula $1 - \mu_p(\bm{x})_i = p(\bm{x}^{i-}) / p(\bm{x})$. -/
theorem one_sub_scoreRatio {p : X S → ℝ} {x : X S} (hx : p x ≠ 0) (i : Fin d) :
    1 - scoreRatio p x i = extZero p (coordMinus i (embedX x)) / p x := by
  rw [scoreRatio_eq_one_sub hx, sub_sub_cancel]

/-- Forward-shifted ratio formula using $(\bm{x}^{i+})^{i-} = \bm{x}$. -/
theorem one_sub_scoreRatio_coordPlusX {p : X S → ℝ} {x : X S} (i : Fin d)
    (hx : p (coordPlusX i x) ≠ 0) :
    1 - scoreRatio p (coordPlusX i x) i = p x / p (coordPlusX i x) := by
  rw [one_sub_scoreRatio hx, coordMinus_embedX_coordPlusX, extZero_embedX]

end ScoreRatio

/-! ### Lemma 3 (`prop: injection`): Counterexample & Positive-PMF Injectivity -/

section Injectivity

variable {d : ℕ} {S : Fin d → Type u}
variable [∀ i, LinearOrder (S i)] [∀ i, LocallyFiniteOrder (S i)]

/-- Multiplying $p$ by a nonzero scalar leaves `scoreRatio p` unchanged. -/
theorem scoreRatio_const_mul {c : ℝ} (hc : c ≠ 0) (p : X S → ℝ) :
    scoreRatio (fun x ↦ c * p x) = scoreRatio p := by
  funext x i
  rw [scoreRatio_apply, scoreRatio_apply, bwdDiff_apply, bwdDiff_apply, extZero_const_mul,
    ← mul_sub, mul_div_mul_left _ _ hc]

/-- Scalar-multiple form of `scoreRatio_const_mul`. -/
theorem scoreRatio_smul {c : ℝ} (hc : c ≠ 0) (p : X S → ℝ) :
    scoreRatio (c • p) = scoreRatio p := scoreRatio_const_mul hc p

/-- Formalization note (`## Formalization Notes` Item 1, `prop: injection`,
`supplement_text.tex:278-280`): on any nonempty $\mathcal{X}$, $p \mapsto (\nabla^- p)/p$ is not
injective on all of $F(\mathcal{X}, (0,\infty))$ without restricting to normalized PMFs. -/
theorem scoreRatio_not_injective_on_pos_functions [∀ i, Nontrivial (S i)] :
    ∃ p q : X S → ℝ, (∀ x, 0 < p x) ∧ (∀ x, 0 < q x) ∧ p ≠ q ∧ scoreRatio p = scoreRatio q := by
  obtain ⟨x₀⟩ := nonempty_X_of_nontrivial (S := S)
  refine ⟨fun _ ↦ 1, (2 : ℝ) • (fun _ ↦ 1), fun _ ↦ one_pos, fun _ ↦ by norm_num, ?_, ?_⟩
  · intro h; have h0 := congr_fun h x₀; norm_num at h0
  · exact (scoreRatio_smul (c := (2 : ℝ)) (by norm_num) (fun _ ↦ (1 : ℝ))).symm

private lemma iterate_const {α : Type*} (f : α → α) (φ : α → ℝ) (hf : ∀ s, φ (f s) = φ s) :
    ∀ (k : ℕ) (u : α), φ (f^[k] u) = φ u
  | 0, _ => rfl
  | k + 1, u => by rw [Function.iterate_succ_apply', hf, iterate_const f φ hf k u]

private lemma ratio_coordPlusX_eq {p q : X S → ℝ}
    (hp : ∀ x, 0 < p x) (hq : ∀ x, 0 < q x) (hmu : scoreRatio p = scoreRatio q)
    (i : Fin d) (z : X S) :
    p (coordPlusX i z) / q (coordPlusX i z) = p z / q z := by
  have h1 : scoreRatio p (coordPlusX i z) i = scoreRatio q (coordPlusX i z) i :=
    congr_fun (congr_fun hmu (coordPlusX i z)) i
  have hp1 : p (coordPlusX i z) ≠ 0 := (hp _).ne'
  have hq1 : q (coordPlusX i z) ≠ 0 := (hq _).ne'
  have h2 : 1 - scoreRatio p (coordPlusX i z) i = 1 - scoreRatio q (coordPlusX i z) i := by
    rw [h1]
  rw [one_sub_scoreRatio_coordPlusX i hp1, one_sub_scoreRatio_coordPlusX i hq1,
    div_eq_div_iff hp1 hq1] at h2
  rw [div_eq_div_iff hq1 (hq z).ne']
  linarith

private lemma ratio_axis_eq_of_le {p q : X S → ℝ}
    (hp : ∀ x, 0 < p x) (hq : ∀ x, 0 < q x) (hmu : scoreRatio p = scoreRatio q)
    (i : Fin d) (y : X S) {u v : S i} (huv : u ≤ v) :
    p (Function.update y i u) / q (Function.update y i u) =
      p (Function.update y i v) / q (Function.update y i v) := by
  classical
  let φ : S i → ℝ := fun s ↦ p (Function.update y i s) / q (Function.update y i s)
  change φ u = φ v
  have hstep : ∀ s : S i, φ (axisPlusX s) = φ s := fun s ↦ by
    have h := ratio_coordPlusX_eq hp hq hmu i (Function.update y i s)
    have hupd : coordPlusX i (Function.update y i s) = Function.update y i (axisPlusX s) := by
      rw [coordPlusX_def]; simp [Function.update_idem]
    rwa [hupd] at h
  let _ : SuccOrder (S i) := LinearLocallyFiniteOrder.succOrder (S i)
  let _ : PredOrder (S i) := LinearLocallyFiniteOrder.predOrder (S i)
  by_cases hmax : ∃ b : S i, IsMax b
  · by_cases hmin : ∃ a : S i, IsMin a
    · obtain ⟨smin, hsmin⟩ := hmin; obtain ⟨smax, hsmax⟩ := hmax
      have hsucc : ∀ s : S i, φ (Order.succ s) = φ s := fun s ↦ by
        by_cases hs : IsMax s
        · rw [Order.succ_eq_iff_isMax.mpr hs]
        · rw [← axisPlusX_of_isMin_isMax_of_not_isMax hsmin hsmax hs, hstep]
      obtain ⟨k, hk⟩ := exists_succ_iterate_of_le huv
      rw [← hk, iterate_const Order.succ φ hsucc k u]
    · have : NoMinOrder (S i) := ⟨fun a ↦ not_isMin_iff.mp fun ha ↦ hmin ⟨a, ha⟩⟩
      have hpred : ∀ s : S i, φ (Order.pred s) = φ s := fun s ↦ by
        rw [← axisPlusX_of_noMin_isMax hmax s, hstep]
      obtain ⟨k, hk⟩ := exists_pred_iterate_of_le huv
      rw [← hk, iterate_const Order.pred φ hpred k v]
  · have : NoMaxOrder (S i) := ⟨fun b ↦ not_isMax_iff.mp fun hb ↦ hmax ⟨b, hb⟩⟩
    have hsucc : ∀ s : S i, φ (Order.succ s) = φ s := fun s ↦ by
      rw [← axisPlusX_of_noMax s, hstep]
    obtain ⟨k, hk⟩ := exists_succ_iterate_of_le huv
    rw [← hk, iterate_const Order.succ φ hsucc k u]

private lemma ratio_axis_eq {p q : X S → ℝ}
    (hp : ∀ x, 0 < p x) (hq : ∀ x, 0 < q x) (hmu : scoreRatio p = scoreRatio q)
    (i : Fin d) (y : X S) (u v : S i) :
    p (Function.update y i u) / q (Function.update y i u) =
      p (Function.update y i v) / q (Function.update y i v) :=
  (le_total u v).elim (ratio_axis_eq_of_le hp hq hmu i y)
    (fun h ↦ (ratio_axis_eq_of_le hp hq hmu i y h).symm)

/-- On positive functions $p, q : \mathcal{X} \to (0, \infty)$, equality of `scoreRatio p`
and `scoreRatio q` implies the pointwise ratio $p(\bm{x})/q(\bm{x})$ is constant. -/
theorem ratio_eq_of_scoreRatio_eq {p q : X S → ℝ}
    (hp : ∀ x, 0 < p x) (hq : ∀ x, 0 < q x) (hmu : scoreRatio p = scoreRatio q)
    (x y : X S) : p x / q x = p y / q y := by
  let blend : ℕ → X S := fun k i ↦ if i.val < k then x i else y i
  have hblend : ∀ k : ℕ, p (blend k) / q (blend k) = p y / q y := fun k ↦ by
    induction k with
    | zero => exact congrArg (fun z ↦ p z / q z) (funext fun i ↦ by simp [blend])
    | succ k ih =>
      by_cases hk : k < d
      · let j : Fin d := ⟨k, hk⟩
        have hstep1 : blend (k + 1) = Function.update (blend k) j (x j) := by
          funext i
          by_cases hi : i = j
          · subst hi; simp [blend, j]
          · have hlt : i.val < k + 1 ↔ i.val < k := by
              have hne : i.val ≠ k := fun hval ↦ hi (Fin.ext hval); omega
            simp [blend, j, hi, hlt]
        have hstep0 : blend k = Function.update (blend k) j (blend k j) :=
          (Function.update_eq_self j (blend k)).symm
        rw [hstep1, ratio_axis_eq hp hq hmu j (blend k) (x j) (blend k j), ← hstep0, ih]
      · have hbeq : blend (k + 1) = blend k := funext fun i ↦ by
          have hk1 : i.val < k + 1 ↔ i.val < k := by
            have hne : i.val ≠ k := fun h ↦ hk (h ▸ i.isLt); omega
          simp [blend, hk1]
        rw [hbeq, ih]
  rw [show x = blend d from funext fun i ↦ by simp [blend, i.isLt]]
  exact hblend d

/-- Up-to-scaling injectivity of `scoreRatio` on strictly positive functions when
$\mathcal{X}$ is nonempty. -/
theorem scoreRatio_eq_iff_exists_pos_const_mul [Nonempty (X S)] {p q : X S → ℝ}
    (hp : ∀ x, 0 < p x) (hq : ∀ x, 0 < q x) :
    scoreRatio p = scoreRatio q ↔ ∃ c : ℝ, 0 < c ∧ p = fun x ↦ c * q x := by
  constructor
  · intro hmu
    obtain ⟨x₀⟩ := ‹Nonempty (X S)›
    refine ⟨p x₀ / q x₀, div_pos (hp x₀) (hq x₀), funext fun x ↦ ?_⟩
    exact (div_eq_iff (hq x).ne').mp (ratio_eq_of_scoreRatio_eq hp hq hmu x x₀)
  · rintro ⟨c, hc, rfl⟩
    exact scoreRatio_const_mul hc.ne' q

/-- Repaired Lemma 3 (`prop: injection`): `scoreRatio` is injective on positive probability
distributions (`IsPosProbDist`). -/
theorem scoreRatio_injective_on_isPosProbDist {p q : X S → ℝ}
    (hp : IsPosProbDist p) (hq : IsPosProbDist q) (hmu : scoreRatio p = scoreRatio q) :
    p = q := by
  have : Nonempty (X S) := hp.nonempty
  obtain ⟨c, _, hpc⟩ := (scoreRatio_eq_iff_exists_pos_const_mul hp.pos hq.pos).mp hmu
  have hc1 : c = 1 := by
    have hsum : (∑' x, p x) = c * ∑' x, q x := by rw [hpc, tsum_mul_left]
    rw [hp.tsum_eq_one, hq.tsum_eq_one, mul_one] at hsum
    exact hsum.symm
  funext x
  simp [hpc, hc1]

end Injectivity

/-! ### Definition 3 (`def: dif_sd`) & Proposition 1 (`prop: dif_sd_1`) -/

section DiscreteFisherDiv

variable {d : ℕ} {S : Fin d → Type u}
variable [∀ i, LinearOrder (S i)] [∀ i, LocallyFiniteOrder (S i)]

/-- Discrete Fisher divergence
$\mathrm{DFD}(p \| q) = \mathbb{E}_{X \sim q}[\| \mu_p(X) - \mu_q(X) \|^2]$ (`def: dif_sd`). -/
noncomputable def discreteFisherDiv (p q : X S → ℝ) : ℝ :=
  ∑' x : X S, q x * ∑ i : Fin d, (scoreRatio p x i - scoreRatio q x i) ^ 2
/-- Unfolding equation for `discreteFisherDiv`. -/
theorem discreteFisherDiv_def : (discreteFisherDiv (S := S)) =
    fun p q ↦ ∑' x : X S, q x * ∑ i : Fin d, (scoreRatio p x i - scoreRatio q x i) ^ 2 := by rfl
/-- Evaluation formula for `discreteFisherDiv`. -/
@[simp] theorem discreteFisherDiv_apply (p q : X S → ℝ) : discreteFisherDiv p q =
    ∑' x : X S, q x * ∑ i : Fin d, (scoreRatio p x i - scoreRatio q x i) ^ 2 := by rfl

/-- Summability of the defining series of `discreteFisherDiv p q` under $L^2(q)$ hypotheses. -/
theorem summable_discreteFisherDiv {p q : X S → ℝ} (hq : ∀ x, 0 ≤ q x)
    (hpL2 : InL2Vec q (scoreRatio p)) (hqL2 : InL2Vec q (scoreRatio q)) :
    Summable (fun x : X S ↦ q x * ∑ i : Fin d, (scoreRatio p x i - scoreRatio q x i) ^ 2) := by
  have hsumP := (inL2Vec_iff_summable_sum hq (scoreRatio p)).mp hpL2
  have hsumQ := (inL2Vec_iff_summable_sum hq (scoreRatio q)).mp hqL2
  refine Summable.of_nonneg_of_le
    (fun x ↦ mul_nonneg (hq x) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    (fun x ↦ ?_) ((hsumP.add hsumQ).mul_left 2)
  have hle : ∑ i : Fin d, (scoreRatio p x i - scoreRatio q x i) ^ 2 ≤
      2 * (∑ i : Fin d, scoreRatio p x i ^ 2 + ∑ i : Fin d, scoreRatio q x i ^ 2) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ by
      nlinarith [sq_nonneg (scoreRatio p x i + scoreRatio q x i)]
  linarith [mul_le_mul_of_nonneg_left hle (hq x)]

/-- Measure-theoretic integral representation of `discreteFisherDiv p q` over
`posProbMeasure q`. -/
theorem discreteFisherDiv_eq_integral [MeasurableSpace (X S)] [Countable (X S)]
    [MeasurableSingletonClass (X S)] {p q : X S → ℝ} (hq : ∀ x, 0 ≤ q x) :
    discreteFisherDiv p q =
      ∫ x : X S, ‖WithLp.toLp 2 (scoreRatio p x) - WithLp.toLp 2 (scoreRatio q x)‖ ^ 2
        ∂posProbMeasure q := by
  have hpt : ∀ x : X S,
      ‖WithLp.toLp 2 (scoreRatio p x) - WithLp.toLp 2 (scoreRatio q x)‖ ^ 2 =
        ∑ i : Fin d, (scoreRatio p x i - scoreRatio q x i) ^ 2 := fun x ↦ by
    rw [← WithLp.toLp_sub, EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
  have hint_iff : Integrable
      (fun x : X S ↦ ‖WithLp.toLp 2 (scoreRatio p x) - WithLp.toLp 2 (scoreRatio q x)‖ ^ 2)
      (posProbMeasure q) ↔
      Summable (fun x : X S ↦ q x * ∑ i : Fin d, (scoreRatio p x i - scoreRatio q x i) ^ 2) := by
    rw [integrable_posProbMeasure_iff hq]
    refine summable_congr fun x ↦ ?_
    rw [hpt x, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  by_cases hsum : Summable
      (fun x : X S ↦ q x * ∑ i : Fin d, (scoreRatio p x i - scoreRatio q x i) ^ 2)
  · rw [integral_posProbMeasure_eq_tsum hq (hint_iff.mpr hsum), discreteFisherDiv_apply]
    exact tsum_congr fun x ↦ by rw [smul_eq_mul, hpt x]
  · rw [integral_undef (mt hint_iff.mp hsum), discreteFisherDiv_apply,
      tsum_eq_zero_of_not_summable hsum]

/-- Nonnegativity of `discreteFisherDiv` (`prop: dif_sd_1`). -/
theorem discreteFisherDiv_nonneg {p q : X S → ℝ} (hq : ∀ x, 0 ≤ q x) :
    0 ≤ discreteFisherDiv p q := by
  rw [discreteFisherDiv_apply]
  exact tsum_nonneg fun x ↦ mul_nonneg (hq x) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Divergence characterization `DFD(p \| q) = 0 ↔ p = q` (`prop: dif_sd_1`). -/
theorem discreteFisherDiv_eq_zero_iff {p q : X S → ℝ}
    (hp : IsPosProbDist p) (hq : IsPosProbDist q)
    (hpL2 : InL2Vec q (scoreRatio p)) (hqL2 : InL2Vec q (scoreRatio q)) :
    discreteFisherDiv p q = 0 ↔ p = q := by
  constructor
  · intro hzero
    rw [discreteFisherDiv_apply] at hzero
    have hsum := summable_discreteFisherDiv hq.nonneg hpL2 hqL2
    have hnn : ∀ x : X S, 0 ≤ q x * ∑ i : Fin d, (scoreRatio p x i - scoreRatio q x i) ^ 2 :=
      fun x ↦ mul_nonneg (hq.nonneg x) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hmu : scoreRatio p = scoreRatio q := by
      funext x i
      rcases mul_eq_zero.mp (eq_zero_of_tsum_eq_zero_of_nonneg hnn hsum hzero x) with hqx | hsumx
      · exact absurd hqx (hq.ne_zero x)
      · have hsq := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg _)).mp hsumx i
          (Finset.mem_univ i)
        linarith [sq_eq_zero_iff.mp hsq]
    exact scoreRatio_injective_on_isPosProbDist hp hq hmu
  · rintro rfl; simp [discreteFisherDiv_apply]

/-- Absolute summability of `scoreRatio p x i * extZero q (coordMinus i (embedX x))`,
enabling summation by parts (`prop:sumbypart`) in `prop: dif_sd_1`. -/
theorem summable_abs_scoreRatio_mul_extZero_coordMinus {p q : X S → ℝ}
    (hq : IsPosProbDist q) (hpL2 : InL2Vec q (scoreRatio p)) (hqL2 : InL2Vec q (scoreRatio q))
    (i : Fin d) :
    Summable (fun x : X S ↦ |scoreRatio p x i * extZero q (coordMinus i (embedX x))|) := by
  have h1sq : Summable (fun x : X S ↦ q x * (1 - scoreRatio q x i) ^ 2) := by
    refine Summable.of_nonneg_of_le (fun x ↦ mul_nonneg (hq.nonneg x) (sq_nonneg _))
      (fun x ↦ ?_) ((hq.summable.mul_left 2).add ((hqL2 i).mul_left 2))
    have hsq : (1 - scoreRatio q x i) ^ 2 ≤ 2 + 2 * scoreRatio q x i ^ 2 := by
      nlinarith [sq_nonneg (1 + scoreRatio q x i)]
    linarith [mul_le_mul_of_nonneg_left hsq (hq.nonneg x)]
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun x ↦ ?_)
    (((hpL2 i).mul_left (1 / 2 : ℝ)).add (h1sq.mul_left (1 / 2 : ℝ)))
  have hqx_pos : 0 < q x := hq.pos x
  have hid : scoreRatio p x i * extZero q (coordMinus i (embedX x)) =
      q x * (scoreRatio p x i * (1 - scoreRatio q x i)) := by
    rw [one_sub_scoreRatio hqx_pos.ne' i]; field_simp [hqx_pos.ne']
  rw [hid, abs_mul, abs_of_pos hqx_pos]
  have hle : |scoreRatio p x i * (1 - scoreRatio q x i)| ≤
      (scoreRatio p x i ^ 2 + (1 - scoreRatio q x i) ^ 2) / 2 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (scoreRatio p x i + (1 - scoreRatio q x i)),
      sq_nonneg (scoreRatio p x i - (1 - scoreRatio q x i))]
  linarith [mul_le_mul_of_nonneg_left hle hqx_pos.le]

private lemma summable_q_mul_scoreRatio {p q : X S → ℝ}
    (hq : IsPosProbDist q) (hpL2 : InL2Vec q (scoreRatio p)) (i : Fin d) :
    Summable (fun x : X S ↦ q x * scoreRatio p x i) := by
  have habs : Summable (fun x : X S ↦ q x * |scoreRatio p x i|) := by
    refine Summable.of_nonneg_of_le (fun x ↦ mul_nonneg (hq.nonneg x) (abs_nonneg _))
      (fun x ↦ ?_) (((hpL2 i).mul_left (1 / 2 : ℝ)).add (hq.summable.mul_left (1 / 2 : ℝ)))
    have hle : |scoreRatio p x i| ≤ (scoreRatio p x i ^ 2 + 1) / 2 := by
      rw [abs_le]
      constructor <;>
        nlinarith [sq_nonneg (scoreRatio p x i - 1), sq_nonneg (scoreRatio p x i + 1)]
    linarith [mul_le_mul_of_nonneg_left hle (hq.nonneg x)]
  refine Summable.of_norm (habs.congr fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hq.nonneg x)]

private lemma summable_q_mul_fwdDiff_scoreRatio {p q : X S → ℝ}
    (hq : IsPosProbDist q) (hpL2 : InL2Vec q (scoreRatio p)) (hqL2 : InL2Vec q (scoreRatio q))
    (i : Fin d) :
    Summable (fun x : X S ↦ q x * (scoreRatio p (coordPlusX i x) i - scoreRatio p x i)) := by
  have hshift := summable_coordPlusX_mul (fun x ↦ scoreRatio p x i) q i
    (summable_abs_scoreRatio_mul_extZero_coordMinus hq hpL2 hqL2 i)
  exact (hshift.sub (summable_q_mul_scoreRatio hq hpL2 i)).congr fun x ↦ by ring

/-- Summability of $q(\bm{x}) (\nabla^+ \cdot \mu_p)(\bm{x})$ under $L^2(q)$ hypotheses. -/
theorem summable_q_mul_fwdDiv_scoreRatio {p q : X S → ℝ}
    (hq : IsPosProbDist q) (hpL2 : InL2Vec q (scoreRatio p)) (hqL2 : InL2Vec q (scoreRatio q)) :
    Summable (fun x : X S ↦ q x * fwdDiv (scoreRatio p) x) :=
  (summable_sum fun i _ ↦ summable_q_mul_fwdDiff_scoreRatio hq hpL2 hqL2 i).congr
    fun x ↦ by rw [fwdDiv_apply, Finset.mul_sum]

private lemma summable_q_mul_cross_coord {p q : X S → ℝ}
    (hq : IsPosProbDist q) (hpL2 : InL2Vec q (scoreRatio p)) (hqL2 : InL2Vec q (scoreRatio q))
    (i : Fin d) :
    Summable (fun x : X S ↦ q x * (scoreRatio p x i * scoreRatio q x i)) := by
  have hm := summable_mul_extZero_coordMinus (fun x ↦ scoreRatio p x i) q i
    (summable_abs_scoreRatio_mul_extZero_coordMinus hq hpL2 hqL2 i)
  refine ((summable_q_mul_scoreRatio hq hpL2 i).sub hm).congr fun x ↦ ?_
  have hqx : q x ≠ 0 := hq.ne_zero x
  rw [scoreRatio_eq_one_sub hqx i]; field_simp [hqx]

private lemma tsum_q_mul_scoreRatio_mul_scoreRatio {p q : X S → ℝ}
    (hq : IsPosProbDist q) (hpL2 : InL2Vec q (scoreRatio p)) (hqL2 : InL2Vec q (scoreRatio q))
    (i : Fin d) :
    (∑' x : X S, q x * (scoreRatio p x i * scoreRatio q x i)) =
      - ∑' x : X S, q x * (scoreRatio p (coordPlusX i x) i - scoreRatio p x i) := by
  have habs := summable_abs_scoreRatio_mul_extZero_coordMinus hq hpL2 hqL2 i
  have hm := summable_mul_extZero_coordMinus (fun x ↦ scoreRatio p x i) q i habs
  have hshift := summable_coordPlusX_mul (fun x ↦ scoreRatio p x i) q i habs
  have hself := summable_q_mul_scoreRatio hq hpL2 i
  have hdecomp : (fun x : X S ↦ q x * (scoreRatio p x i * scoreRatio q x i)) =
      fun x ↦ q x * scoreRatio p x i -
        scoreRatio p x i * extZero q (coordMinus i (embedX x)) := funext fun x ↦ by
    have hqx : q x ≠ 0 := hq.ne_zero x
    rw [scoreRatio_eq_one_sub hqx i]; field_simp [hqx]
  have hneg : (fun x : X S ↦ q x * (scoreRatio p (coordPlusX i x) i - scoreRatio p x i)) =
      fun x ↦ scoreRatio p (coordPlusX i x) i * q x - q x * scoreRatio p x i :=
    funext fun x ↦ by ring
  rw [hdecomp, hself.tsum_sub hm, tsum_mul_extZero_coordMinus, hneg, hshift.tsum_sub hself]; ring

/-- Proposition 1 (`prop: dif_sd_1`, `eq:ssd`): computable expansion of `discreteFisherDiv p q`
eliminating $\nabla^- q / q$ from the cross term. -/
theorem discreteFisherDiv_eq_expansion {p q : X S → ℝ}
    (hq : IsPosProbDist q) (hpL2 : InL2Vec q (scoreRatio p)) (hqL2 : InL2Vec q (scoreRatio q)) :
    discreteFisherDiv p q =
      ∑' x : X S, q x * ((∑ i : Fin d, scoreRatio p x i ^ 2) +
        2 * fwdDiv (scoreRatio p) x + ∑ i : Fin d, scoreRatio q x i ^ 2) := by
  let A : X S → ℝ := fun x ↦ q x * ∑ i : Fin d, scoreRatio p x i ^ 2
  let B : X S → ℝ := fun x ↦ q x * ∑ i : Fin d, scoreRatio q x i ^ 2
  let C : X S → ℝ := fun x ↦ q x * ∑ i : Fin d, scoreRatio p x i * scoreRatio q x i
  let D : X S → ℝ := fun x ↦ q x * fwdDiv (scoreRatio p) x
  have hA : Summable A := (inL2Vec_iff_summable_sum hq.nonneg (scoreRatio p)).mp hpL2
  have hB : Summable B := (inL2Vec_iff_summable_sum hq.nonneg (scoreRatio q)).mp hqL2
  have hD : Summable D := summable_q_mul_fwdDiv_scoreRatio hq hpL2 hqL2
  have hcross : ∀ i : Fin d,
      Summable (fun x : X S ↦ q x * (scoreRatio p x i * scoreRatio q x i)) :=
    fun i ↦ summable_q_mul_cross_coord hq hpL2 hqL2 i
  have hC : Summable C :=
    (summable_sum fun i _ ↦ hcross i).congr fun x ↦ (Finset.mul_sum _ _ _).symm
  have hlhs : discreteFisherDiv p q = (∑' x, A x) - 2 * (∑' x, C x) + ∑' x, B x := by
    have hpt : (fun x : X S ↦ q x * ∑ i : Fin d, (scoreRatio p x i - scoreRatio q x i) ^ 2) =
        fun x ↦ (A x - 2 * C x) + B x := funext fun x ↦ by
      have hs := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) ↦
        show (scoreRatio p x i - scoreRatio q x i) ^ 2 = scoreRatio p x i ^ 2 -
          2 * (scoreRatio p x i * scoreRatio q x i) + scoreRatio q x i ^ 2 by ring
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hs
      dsimp only [A, B, C]; rw [hs]; ring
    rw [discreteFisherDiv_apply, hpt, (hA.sub (hC.mul_left 2)).tsum_add hB,
      hA.tsum_sub (hC.mul_left 2), tsum_mul_left]
  have hCD : (∑' x, C x) = - ∑' x, D x := by
    have hCeq : (∑' x, C x) = ∑' x, ∑ i : Fin d, q x * (scoreRatio p x i * scoreRatio q x i) :=
      tsum_congr fun x ↦ Finset.mul_sum _ _ _
    have hDeq : (∑' x, D x) =
        ∑' x, ∑ i : Fin d, q x * (scoreRatio p (coordPlusX i x) i - scoreRatio p x i) :=
      tsum_congr fun x ↦ by dsimp only [D]; rw [fwdDiv_apply, Finset.mul_sum]
    have hfwd_i := fun i : Fin d ↦ summable_q_mul_fwdDiff_scoreRatio hq hpL2 hqL2 i
    rw [hCeq, hDeq, tsum_finset_sum_comm Finset.univ _ fun i _ ↦ hcross i,
      tsum_finset_sum_comm Finset.univ _ fun i _ ↦ hfwd_i i, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ tsum_q_mul_scoreRatio_mul_scoreRatio hq hpL2 hqL2 i
  have hrhs :
      (∑' x : X S, q x * ((∑ i : Fin d, scoreRatio p x i ^ 2) +
        2 * fwdDiv (scoreRatio p) x + ∑ i : Fin d, scoreRatio q x i ^ 2)) =
        (∑' x, A x) + 2 * (∑' x, D x) + ∑' x, B x := by
    have hpt : (fun x : X S ↦ q x * ((∑ i : Fin d, scoreRatio p x i ^ 2) +
        2 * fwdDiv (scoreRatio p) x + ∑ i : Fin d, scoreRatio q x i ^ 2)) =
        fun x ↦ (A x + 2 * D x) + B x := funext fun x ↦ by dsimp only [A, B, D]; ring
    rw [hpt, (hA.add (hD.mul_left 2)).tsum_add hB, hA.tsum_add (hD.mul_left 2), tsum_mul_left]
  linarith

end DiscreteFisherDiv

/-! ### Empirical DFD Loss (`eq:dfd_model`, `eq: our fn`) & Order Invariance -/

section EmpiricalLoss

variable {d : ℕ} {S : Fin d → Type u}
variable [∀ i, LinearOrder (S i)] [∀ i, LocallyFiniteOrder (S i)]

/-- Pointwise empirical DFD integrand (`eq:dfd_model`):
$\sum_{i=1}^d (1 - 2 p(\bm{x})/p(\bm{x}^{i+}) + (p(\bm{x}^{i-})/p(\bm{x}))^2)$. -/
noncomputable def empiricalDFDIntegrand (p : X S → ℝ) (x : X S) : ℝ :=
  ∑ i : Fin d,
    (1 - 2 * (p x / p (coordPlusX i x)) + (extZero p (coordMinus i (embedX x)) / p x) ^ 2)
/-- Unfolding equation for `empiricalDFDIntegrand`. -/
theorem empiricalDFDIntegrand_def :
    (empiricalDFDIntegrand (S := S)) = fun p x ↦ ∑ i : Fin d,
      (1 - 2 * (p x / p (coordPlusX i x)) + (extZero p (coordMinus i (embedX x)) / p x) ^ 2) := by
  rfl
/-- Evaluation formula for `empiricalDFDIntegrand`. -/
@[simp] theorem empiricalDFDIntegrand_apply (p : X S → ℝ) (x : X S) :
    empiricalDFDIntegrand p x = ∑ i : Fin d,
      (1 - 2 * (p x / p (coordPlusX i x)) + (extZero p (coordMinus i (embedX x)) / p x) ^ 2) := by
  rfl

/-- Multiplication of $p$ by a nonzero scalar leaves `empiricalDFDIntegrand` unchanged. -/
theorem empiricalDFDIntegrand_const_mul {c : ℝ} (hc : c ≠ 0) (p : X S → ℝ) (x : X S) :
    empiricalDFDIntegrand (fun y ↦ c * p y) x = empiricalDFDIntegrand p x := by
  simp only [empiricalDFDIntegrand_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [extZero_const_mul, mul_div_mul_left _ _ hc, mul_div_mul_left _ _ hc]

/-- Equivalence between `empiricalDFDIntegrand p x` and the score-ratio expansion
$\|\mu_p(\bm{x})\|^2 + 2 (\nabla^+ \cdot \mu_p)(\bm{x})$. -/
theorem empiricalDFDIntegrand_eq {p : X S → ℝ} {x : X S}
    (hx : p x ≠ 0) (hxp : ∀ i : Fin d, p (coordPlusX i x) ≠ 0) :
    empiricalDFDIntegrand p x =
      (∑ i : Fin d, scoreRatio p x i ^ 2) + 2 * fwdDiv (scoreRatio p) x := by
  rw [empiricalDFDIntegrand_apply, fwdDiv_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hs0 := scoreRatio_eq_one_sub hx i
  have hs1 : scoreRatio p (coordPlusX i x) i = 1 - p x / p (coordPlusX i x) := by
    have h := scoreRatio_eq_one_sub (hxp i) i
    rwa [coordMinus_embedX_coordPlusX, extZero_embedX] at h
  rw [hs0, hs1]; ring

/-- Bridge from `discreteFisherDiv p q` to the expectation of `empiricalDFDIntegrand p`. -/
theorem discreteFisherDiv_eq_tsum_empiricalDFDIntegrand_add {p q : X S → ℝ}
    (hp : ∀ x, p x ≠ 0) (hq : IsPosProbDist q)
    (hpL2 : InL2Vec q (scoreRatio p)) (hqL2 : InL2Vec q (scoreRatio q)) :
    discreteFisherDiv p q =
      (∑' x : X S, q x * empiricalDFDIntegrand p x) +
        ∑' x : X S, q x * ∑ i : Fin d, scoreRatio q x i ^ 2 := by
  have hP := (inL2Vec_iff_summable_sum hq.nonneg (scoreRatio p)).mp hpL2
  have hQ := (inL2Vec_iff_summable_sum hq.nonneg (scoreRatio q)).mp hqL2
  have hfwd := summable_q_mul_fwdDiv_scoreRatio hq hpL2 hqL2
  have hemp_sum : Summable (fun x : X S ↦ q x * empiricalDFDIntegrand p x) :=
    (hP.add (hfwd.mul_left 2)).congr fun x ↦ by
      rw [empiricalDFDIntegrand_eq (hp x) (fun i ↦ hp (coordPlusX i x))]; ring
  rw [discreteFisherDiv_eq_expansion hq hpL2 hqL2]
  have hsplit : (fun x : X S ↦ q x * ((∑ i : Fin d, scoreRatio p x i ^ 2) +
      2 * fwdDiv (scoreRatio p) x + ∑ i : Fin d, scoreRatio q x i ^ 2)) =
      fun x ↦ q x * empiricalDFDIntegrand p x + q x * ∑ i : Fin d, scoreRatio q x i ^ 2 :=
    funext fun x ↦ by rw [empiricalDFDIntegrand_eq (hp x) (fun i ↦ hp (coordPlusX i x))]; ring
  rw [hsplit, hemp_sum.tsum_add hQ]

/-- Empirical DFD loss $\frac{1}{n} \sum_{k=0}^{n-1} \mathrm{empiricalDFDIntegrand}(p, x_k)$. -/
noncomputable def empiricalDFDLoss (p : X S → ℝ) (data : ℕ → X S) (n : ℕ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, empiricalDFDIntegrand p (data k)
/-- Unfolding equation for `empiricalDFDLoss`. -/
theorem empiricalDFDLoss_def :
    (empiricalDFDLoss (d := d) (S := S)) =
      fun (p : X S → ℝ) (data : ℕ → X S) (n : ℕ) ↦
        (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, empiricalDFDIntegrand p (data k) := by rfl
/-- Evaluation formula for `empiricalDFDLoss`. -/
@[simp] theorem empiricalDFDLoss_apply (p : X S → ℝ) (data : ℕ → X S) (n : ℕ) :
    empiricalDFDLoss p data n =
      (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, empiricalDFDIntegrand p (data k) := by rfl

/-- Multiplication of $p$ by a nonzero scalar leaves `empiricalDFDLoss` unchanged. -/
theorem empiricalDFDLoss_const_mul {c : ℝ} (hc : c ≠ 0) (p : X S → ℝ) (data : ℕ → X S) (n : ℕ) :
    empiricalDFDLoss (fun y ↦ c * p y) data n = empiricalDFDLoss p data n := by
  simp only [empiricalDFDLoss_apply]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ empiricalDFDIntegrand_const_mul hc p (data k)

/-- Score-ratio form (`eq: our fn`) of `empiricalDFDLoss`. -/
theorem empiricalDFDLoss_eq_scoreRatio {p : X S → ℝ} (hp : ∀ y, p y ≠ 0)
    (data : ℕ → X S) (n : ℕ) :
    empiricalDFDLoss p data n = (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
      ((∑ i : Fin d, scoreRatio p (data k) i ^ 2) + 2 * fwdDiv (scoreRatio p) (data k)) := by
  rw [empiricalDFDLoss_apply]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦
    empiricalDFDIntegrand_eq (hp (data k)) (fun i ↦ hp (coordPlusX i (data k)))

/-- Explicit ratio form (`eq:dfd_model`) of `empiricalDFDLoss`, differing from the paper's
$\stackrel{\theta}{=}$ display only by the additive constant $d$. -/
theorem empiricalDFDLoss_eq_sub_add_dim (p : X S → ℝ) (data : ℕ → X S) {n : ℕ} (hn : n ≠ 0) :
    empiricalDFDLoss p data n =
      (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
        (∑ i : Fin d, ((extZero p (coordMinus i (embedX (data k))) / p (data k)) ^ 2 -
          2 * (p (data k) / p (coordPlusX i (data k))))) + (d : ℝ) := by
  have hpt : ∀ x : X S, empiricalDFDIntegrand p x =
      (∑ i : Fin d, ((extZero p (coordMinus i (embedX x)) / p x) ^ 2 -
        2 * (p x / p (coordPlusX i x)))) + (d : ℝ) := fun x ↦ by
    have hs := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) ↦
      show (1 - 2 * (p x / p (coordPlusX i x)) + (extZero p (coordMinus i (embedX x)) / p x) ^ 2)
        = ((extZero p (coordMinus i (embedX x)) / p x) ^ 2 - 2 * (p x / p (coordPlusX i x))) + 1
        by ring
    rw [empiricalDFDIntegrand_apply, hs, Finset.sum_add_distrib]
    simp
  rw [empiricalDFDLoss_apply]
  simp only [hpt, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hn_real : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hn_real, one_mul]

end EmpiricalLoss

/-! ### Invariance Under Order-Preserving Transformations -/

section OrderIsoInvariance

private noncomputable def orderIsoX {d : ℕ} {S : Fin d → Type u} {S' : Fin d → Type v}
    [∀ i, Preorder (S i)] [∀ i, Preorder (S' i)] (e : ∀ i, S i ≃o S' i) : X S ≃ X S' where
  toFun x j := e j (x j)
  invFun y j := (e j).symm (y j)
  left_inv x := funext fun j ↦ (e j).symm_apply_apply (x j)
  right_inv y := funext fun j ↦ (e j).apply_symm_apply (y j)

section PreorderOnly

variable {d : ℕ} {S : Fin d → Type u} {S' : Fin d → Type v}
variable [∀ i, Preorder (S i)] [∀ i, Preorder (S' i)]

/-- `IsPosProbDist` is invariant under coordinatewise order isomorphisms. -/
theorem isPosProbDist_comp_orderIso (e : ∀ i, S i ≃o S' i) (p : X S' → ℝ) :
    IsPosProbDist (fun y ↦ p (fun j ↦ e j (y j))) ↔ IsPosProbDist p := by
  let eqv := orderIsoX e
  simp only [isPosProbDist_iff]
  constructor
  · rintro ⟨hpos, hsum, h1⟩
    refine ⟨fun y ↦ ?_, (eqv.summable_iff (f := p)).mp hsum, ?_⟩
    · simpa [eqv, orderIsoX] using hpos (eqv.symm y)
    · rwa [← eqv.tsum_eq p]
  · rintro ⟨hpos, hsum, h1⟩
    exact ⟨fun x ↦ hpos _, (eqv.summable_iff (f := p)).mpr hsum, (eqv.tsum_eq p).trans h1⟩

/-- `InL2Vec` is invariant under coordinatewise order isomorphisms. -/
theorem inL2Vec_comp_orderIso (e : ∀ i, S i ≃o S' i) (q : X S' → ℝ) (h : X S' → Fin d → ℝ) :
    InL2Vec (fun y ↦ q (fun j ↦ e j (y j))) (fun y ↦ h (fun j ↦ e j (y j))) ↔ InL2Vec q h := by
  let eqv := orderIsoX e
  simp only [inL2Vec_iff]
  refine forall_congr' fun i ↦ ?_
  have heqv : (fun y : X S ↦ q (fun j ↦ e j (y j)) * h (fun j ↦ e j (y j)) i ^ 2) =
      (fun y : X S' ↦ q y * h y i ^ 2) ∘ eqv := rfl
  rw [heqv]
  exact eqv.summable_iff

end PreorderOnly

variable {d : ℕ} {S : Fin d → Type u} {S' : Fin d → Type v}
variable [∀ i, LinearOrder (S i)] [∀ i, LocallyFiniteOrder (S i)]
variable [∀ i, LinearOrder (S' i)] [∀ i, LocallyFiniteOrder (S' i)]

/-- `scoreRatio` is invariant under coordinatewise order-preserving transformations. -/
theorem scoreRatio_comp_orderIso (e : ∀ i, S i ≃o S' i) (p : X S' → ℝ) (x : X S) (i : Fin d) :
    scoreRatio (fun y ↦ p (fun j ↦ e j (y j))) x i = scoreRatio p (fun j ↦ e j (x j)) i := by
  rw [scoreRatio_apply, scoreRatio_apply, bwdDiff_comp_orderIso]

/-- `discreteFisherDiv` is invariant under coordinatewise order-preserving transformations. -/
theorem discreteFisherDiv_comp_orderIso (e : ∀ i, S i ≃o S' i) (p q : X S' → ℝ) :
    discreteFisherDiv (fun y ↦ p (fun j ↦ e j (y j))) (fun y ↦ q (fun j ↦ e j (y j))) =
      discreteFisherDiv p q := by
  let eqv := orderIsoX e
  rw [discreteFisherDiv_apply, discreteFisherDiv_apply]
  have hfun : (fun x : X S ↦ q (fun j ↦ e j (x j)) * ∑ i : Fin d,
      (scoreRatio (fun y ↦ p (fun j ↦ e j (y j))) x i -
        scoreRatio (fun y ↦ q (fun j ↦ e j (y j))) x i) ^ 2) =
      fun x : X S ↦ q (eqv x) * ∑ i : Fin d,
        (scoreRatio p (eqv x) i - scoreRatio q (eqv x) i) ^ 2 := funext fun x ↦ by
    simp only [scoreRatio_comp_orderIso, eqv, orderIsoX]; rfl
  rw [hfun]
  exact eqv.tsum_eq (fun y ↦ q y * ∑ i : Fin d, (scoreRatio p y i - scoreRatio q y i) ^ 2)

/-- `empiricalDFDIntegrand` is invariant under coordinatewise order-preserving transformations. -/
theorem empiricalDFDIntegrand_comp_orderIso (e : ∀ i, S i ≃o S' i) (p : X S' → ℝ) (x : X S) :
    empiricalDFDIntegrand (fun y ↦ p (fun j ↦ e j (y j))) x =
      empiricalDFDIntegrand p (fun j ↦ e j (x j)) := by
  simp only [empiricalDFDIntegrand_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [coordPlusX_orderIso, extZero_comp_orderIso]
  have hcm : (fun j ↦ Option.map (e j) (coordMinus i (embedX x) j)) =
      coordMinus i (embedX (fun j ↦ e j (x j))) := by
    rw [← coordMinus_orderIso e i (embedX x)]
    congr 1; funext j; simp [embedX_apply]
  rw [hcm]

/-- `empiricalDFDLoss` is invariant under coordinatewise order-preserving transformations. -/
theorem empiricalDFDLoss_comp_orderIso (e : ∀ i, S i ≃o S' i) (p : X S' → ℝ)
    (data : ℕ → X S) (n : ℕ) :
    empiricalDFDLoss (fun y ↦ p (fun j ↦ e j (y j))) data n =
      empiricalDFDLoss p (fun k j ↦ e j (data k j)) n := by
  simp only [empiricalDFDLoss_apply]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ empiricalDFDIntegrand_comp_orderIso e p (data k)

end OrderIsoInvariance

end Papers.arxiv_2206_08420
