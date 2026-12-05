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

public import Papers.arxiv_2206_08420.DiscreteFisherDivergence
public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Stein Discrepancies, Discrete Fisher Divergence, and Kernel Stein Discrepancies

Formalizes Appendix D (`app: ksd connection`, `supplement_text.tex:657-823`) of
`arXiv:2206.08420v2`:
- General Stein operators and Stein discrepancies (`eq:SD`), and the discrete Stein operator
  (`prop: dif_sp_1`, `eq: dif_sp_2`, `eq:SO_s`);
- Characterization of `discreteFisherDiv` as the $L^2(q, \mathbb{R}^d)$ Stein discrepancy
  (`prop: dif_sp_2`);
- Embedding of the product RKHS unit ball into $L^2(q, \mathbb{R}^d)$ (`prop: dif_sp_pre3`) and
  domination of the discrete KSD by $\sqrt{\mathrm{DFD}}$ (`prop: dif_sp_3`);
- Continuous Langevin Stein operator, Barp et al. (2019) Theorem 2 via coordinatewise
  integration by parts and Fubini, and domination of the continuous KSD by
  $\sqrt{\mathrm{FD}}$ (`prop: dif_sp_4`).
-/

public section

namespace Papers.arxiv_2206_08420

open MeasureTheory Order InnerProductSpace

universe u

/-! ### General Stein Operators and Stein Discrepancy (`eq:SD`) -/

section GeneralStein

/-- A map $S : F \to X \to \mathbb{R}$ is a Stein operator for $(\mu, H)$ if every $S(h)$ is
$\mu$-integrable with expectation zero. -/
def IsSteinOperator {X F : Type*} [MeasurableSpace X] (μ : Measure X) (H : Set F)
    (S : F → X → ℝ) : Prop :=
  ∀ h ∈ H, Integrable (S h) μ ∧ ∫ x, S h x ∂μ = 0

/-- Unfolding equation for `IsSteinOperator`. -/
theorem isSteinOperator_def {X F : Type*} [MeasurableSpace X] (μ : Measure X) (H : Set F)
    (S : F → X → ℝ) :
    IsSteinOperator μ H S ↔ ∀ h ∈ H, Integrable (S h) μ ∧ ∫ x, S h x ∂μ = 0 := by rfl

/-- Characterization of `IsSteinOperator`. -/
@[simp] theorem isSteinOperator_iff {X F : Type*} [MeasurableSpace X] (μ : Measure X)
    (H : Set F) (S : F → X → ℝ) :
    IsSteinOperator μ H S ↔ ∀ h ∈ H, Integrable (S h) μ ∧ ∫ x, S h x ∂μ = 0 := by rfl

/-- The Stein discrepancy $\sup_{h \in H} |\mathbb{E}_{X \sim \mu}[S(h)(X)]|$ (`eq:SD`). -/
noncomputable def steinDiscrepancy {X F : Type*} [MeasurableSpace X] (μ : Measure X)
    (H : Set F) (S : F → X → ℝ) : ℝ :=
  ⨆ h : H, |∫ x, S h.1 x ∂μ|

/-- Unfolding equation for `steinDiscrepancy`. -/
theorem steinDiscrepancy_def {X F : Type*} [MeasurableSpace X] (μ : Measure X) (H : Set F)
    (S : F → X → ℝ) :
    steinDiscrepancy μ H S = ⨆ h : H, |∫ x, S h.1 x ∂μ| := by rfl

/-- Evaluation formula for `steinDiscrepancy`. -/
@[simp] theorem steinDiscrepancy_apply {X F : Type*} [MeasurableSpace X] (μ : Measure X)
    (H : Set F) (S : F → X → ℝ) :
    steinDiscrepancy μ H S = ⨆ h : H, |∫ x, S h.1 x ∂μ| := by rfl

/-- `steinDiscrepancy` is always nonnegative. -/
theorem steinDiscrepancy_nonneg {X F : Type*} [MeasurableSpace X] (μ : Measure X) (H : Set F)
    (S : F → X → ℝ) : 0 ≤ steinDiscrepancy μ H S :=
  Real.iSup_nonneg fun _ ↦ abs_nonneg _

/-- Pointwise upper bound on `steinDiscrepancy`. -/
theorem steinDiscrepancy_le {X F : Type*} [MeasurableSpace X] {μ : Measure X} {H : Set F}
    {S : F → X → ℝ} {C : ℝ} (hC : 0 ≤ C) (hle : ∀ h ∈ H, |∫ x, S h x ∂μ| ≤ C) :
    steinDiscrepancy μ H S ≤ C :=
  Real.iSup_le (fun h ↦ hle h.1 h.2) hC

/-- Monotonicity of `steinDiscrepancy` with respect to enlarging the Stein set. -/
theorem steinDiscrepancy_mono {X F : Type*} [MeasurableSpace X] {μ : Measure X}
    {H₁ H₂ : Set F} {S : F → X → ℝ} (hsub : H₁ ⊆ H₂)
    (hbdd : BddAbove (Set.range fun h : H₂ ↦ |∫ x, S h.1 x ∂μ|)) :
    steinDiscrepancy μ H₁ S ≤ steinDiscrepancy μ H₂ S :=
  steinDiscrepancy_le (steinDiscrepancy_nonneg μ H₂ S) fun h hh ↦
    le_ciSup hbdd ⟨h, hsub hh⟩

/-- When `S` is a Stein operator for `(ν, H)`, the two-measure Stein discrepancy coincides with
`steinDiscrepancy μ H S` (`eq:SD`). -/
theorem iSup_abs_integral_sub_eq_steinDiscrepancy {X F : Type*} [MeasurableSpace X]
    {μ ν : Measure X} {H : Set F} {S : F → X → ℝ} (hS : IsSteinOperator ν H S) :
    (⨆ h : H, |∫ x, S h.1 x ∂μ - ∫ x, S h.1 x ∂ν|) = steinDiscrepancy μ H S := by
  rw [steinDiscrepancy_apply]
  refine iSup_congr fun h ↦ ?_
  rw [(hS h.1 h.2).2, sub_zero]

end GeneralStein

/-! ### Discrete Stein Operator (`prop: dif_sp_1`, `eq: dif_sp_2`, `eq:SO_s`) -/

section DiscreteStein

variable {d : ℕ} {S : Fin d → Type u}
variable [∀ i, LinearOrder (S i)] [∀ i, LocallyFiniteOrder (S i)]

/-- Discrete Stein operator $S_p[h](\bm{x}) = \mu_p(\bm{x}) \cdot h(\bm{x}) +
(\nabla^+ \cdot h)(\bm{x})$ (`eq: dif_sp_2`). -/
noncomputable def discreteSteinOp (p : X S → ℝ) (h : X S → Fin d → ℝ) (x : X S) : ℝ :=
  (∑ i : Fin d, scoreRatio p x i * h x i) + fwdDiv h x

/-- Unfolding equation for `discreteSteinOp`. -/
theorem discreteSteinOp_def (p : X S → ℝ) (h : X S → Fin d → ℝ) :
    discreteSteinOp p h = fun x ↦ (∑ i : Fin d, scoreRatio p x i * h x i) + fwdDiv h x := by
  rfl

/-- Evaluation formula for `discreteSteinOp`. -/
@[simp] theorem discreteSteinOp_apply (p : X S → ℝ) (h : X S → Fin d → ℝ) (x : X S) :
    discreteSteinOp p h x = (∑ i : Fin d, scoreRatio p x i * h x i) + fwdDiv h x := by rfl

/-- `discreteSteinOp` is invariant under multiplying `p` by a nonzero constant. -/
theorem discreteSteinOp_const_mul {c : ℝ} (hc : c ≠ 0) (p : X S → ℝ) (h : X S → Fin d → ℝ) :
    discreteSteinOp (fun x ↦ c * p x) h = discreteSteinOp p h := by
  funext x
  rw [discreteSteinOp_apply, discreteSteinOp_apply, scoreRatio_const_mul hc p]

/-- Shifted-sum form `eq:SO_s` of the discrete Stein operator at any point with `p x ≠ 0`. -/
theorem discreteSteinOp_eq_shifted_sum {p : X S → ℝ} {h : X S → Fin d → ℝ} {x : X S}
    (hx : p x ≠ 0) :
    discreteSteinOp p h x =
      ∑ i : Fin d,
        (h (coordPlusX i x) i - (extZero p (coordMinus i (embedX x)) / p x) * h x i) := by
  rw [discreteSteinOp_apply, fwdDiv_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [scoreRatio_eq_one_sub hx i]
  ring

private lemma summable_abs_extZero_coordMinus_mul {q : X S → ℝ} (hq : IsPosProbDist q)
    (hqL2 : InL2Vec q (scoreRatio q)) {h : X S → Fin d → ℝ} (hhL2 : InL2Vec q h) (i : Fin d) :
    Summable (fun x : X S ↦ |extZero q (coordMinus i (embedX x)) * h x i|) := by
  have h1sq : Summable (fun x : X S ↦ q x * (1 - scoreRatio q x i) ^ 2) := by
    refine Summable.of_nonneg_of_le (fun x ↦ mul_nonneg (hq.nonneg x) (sq_nonneg _))
      (fun x ↦ ?_) ((hq.summable.mul_left 2).add (((inL2Vec_iff _ _).mp hqL2 i).mul_left 2))
    have hsq : (1 - scoreRatio q x i) ^ 2 ≤ 2 + 2 * scoreRatio q x i ^ 2 := by
      nlinarith [sq_nonneg (1 + scoreRatio q x i)]
    linarith [mul_le_mul_of_nonneg_left hsq (hq.nonneg x)]
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun x ↦ ?_)
    ((h1sq.mul_left (1 / 2 : ℝ)).add (((inL2Vec_iff _ _).mp hhL2 i).mul_left (1 / 2 : ℝ)))
  have hqx_pos : 0 < q x := hq.pos x
  have hid : extZero q (coordMinus i (embedX x)) * h x i =
      q x * ((1 - scoreRatio q x i) * h x i) := by
    rw [one_sub_scoreRatio hqx_pos.ne' i]; field_simp [hqx_pos.ne']
  rw [hid, abs_mul, abs_of_pos hqx_pos]
  have hle : |(1 - scoreRatio q x i) * h x i| ≤
      ((1 - scoreRatio q x i) ^ 2 + h x i ^ 2) / 2 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg ((1 - scoreRatio q x i) + h x i),
      sq_nonneg ((1 - scoreRatio q x i) - h x i)]
  linarith [mul_le_mul_of_nonneg_left hle hqx_pos.le]

omit [∀ i, LinearOrder (S i)] [∀ i, LocallyFiniteOrder (S i)] in
private lemma summable_q_mul_vec_coord {q : X S → ℝ} (hq : IsPosProbDist q)
    {g : X S → Fin d → ℝ} (hgL2 : InL2Vec q g) (i : Fin d) :
    Summable (fun x : X S ↦ |q x * g x i|) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun x ↦ ?_)
    ((((inL2Vec_iff _ _).mp hgL2 i).mul_left (1 / 2 : ℝ)).add (hq.summable.mul_left (1 / 2 : ℝ)))
  rw [abs_mul, abs_of_nonneg (hq.nonneg x)]
  have hle : |g x i| ≤ (g x i ^ 2 + 1) / 2 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (g x i - 1), sq_nonneg (g x i + 1)]
  linarith [mul_le_mul_of_nonneg_left hle (hq.nonneg x)]

omit [∀ i, LinearOrder (S i)] [∀ i, LocallyFiniteOrder (S i)] in
private lemma summable_q_mul_coord_prod {q : X S → ℝ} (hq : ∀ x, 0 ≤ q x)
    {u v : X S → Fin d → ℝ} (huL2 : InL2Vec q u) (hvL2 : InL2Vec q v) (i : Fin d) :
    Summable (fun x : X S ↦ q x * |u x i * v x i|) := by
  refine Summable.of_nonneg_of_le (fun x ↦ mul_nonneg (hq x) (abs_nonneg _)) (fun x ↦ ?_)
    ((((inL2Vec_iff _ _).mp huL2 i).mul_left (1 / 2 : ℝ)).add
      (((inL2Vec_iff _ _).mp hvL2 i).mul_left (1 / 2 : ℝ)))
  have hle : |u x i * v x i| ≤ (u x i ^ 2 + v x i ^ 2) / 2 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (u x i - v x i), sq_nonneg (u x i + v x i)]
  linarith [mul_le_mul_of_nonneg_left hle (hq x)]

omit [∀ i, LinearOrder (S i)] [∀ i, LocallyFiniteOrder (S i)] in
private lemma summable_q_mul_coord_prod_signed {q : X S → ℝ} (hq : ∀ x, 0 ≤ q x)
    {u v : X S → Fin d → ℝ} (huL2 : InL2Vec q u) (hvL2 : InL2Vec q v) (i : Fin d) :
    Summable (fun x : X S ↦ q x * (u x i * v x i)) := by
  refine Summable.of_norm ((summable_q_mul_coord_prod hq huL2 hvL2 i).congr fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul (q x), abs_of_nonneg (hq x)]

omit [∀ i, LinearOrder (S i)] [∀ i, LocallyFiniteOrder (S i)] in
private lemma summable_q_mul_dot_abs {q : X S → ℝ} (hq : ∀ x, 0 ≤ q x)
    {u v : X S → Fin d → ℝ} (huL2 : InL2Vec q u) (hvL2 : InL2Vec q v) :
    Summable (fun x : X S ↦ q x * |∑ i : Fin d, u x i * v x i|) := by
  have hsum := summable_sum (s := Finset.univ) fun i _ ↦ summable_q_mul_coord_prod hq huL2 hvL2 i
  refine Summable.of_nonneg_of_le (fun x ↦ mul_nonneg (hq x) (abs_nonneg _)) (fun x ↦ ?_) hsum
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (hq x)

/-- Integrability of `fwdDiv h` with respect to `posProbMeasure q` for $h \in L^2(q, \mathbb{R}^d)$
when $(\nabla^- q)/q \in L^2(q, \mathbb{R}^d)$. -/
theorem integrable_fwdDiv [MeasurableSpace (X S)] [MeasurableSingletonClass (X S)]
    {q : X S → ℝ} (hq : IsPosProbDist q) (hqL2 : InL2Vec q (scoreRatio q))
    {h : X S → Fin d → ℝ} (hhL2 : InL2Vec q h) :
    Integrable (fwdDiv h) (posProbMeasure q) := by
  have hsum_i : ∀ i : Fin d,
      Summable (fun x : X S ↦ |q x * (h (coordPlusX i x) i - h x i)|) := fun i ↦ by
    have habs_m : Summable (fun x : X S ↦ |h x i * extZero q (coordMinus i (embedX x))|) :=
      (summable_abs_extZero_coordMinus_mul hq hqL2 hhL2 i).congr fun x ↦ by rw [mul_comm]
    have hshift := (summable_abs_coordPlusX_mul (fun y ↦ h y i) q i habs_m).congr fun x ↦ by
      rw [mul_comm]
    have hself := summable_q_mul_vec_coord hq hhL2 i
    refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun x ↦ ?_) (hshift.add hself)
    rw [mul_sub]
    exact abs_sub _ _
  have hsum : Summable (fun x : X S ↦ q x * ‖fwdDiv h x‖) := by
    have hsum_d := summable_sum (s := Finset.univ) fun i _ ↦ hsum_i i
    refine Summable.of_nonneg_of_le (fun x ↦ mul_nonneg (hq.nonneg x) (norm_nonneg _))
      (fun x ↦ ?_) hsum_d
    rw [Real.norm_eq_abs, fwdDiv_apply]
    calc q x * |∑ i : Fin d, (h (coordPlusX i x) i - h x i)|
        ≤ q x * ∑ i : Fin d, |h (coordPlusX i x) i - h x i| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (hq.nonneg x)
      _ = ∑ i : Fin d, |q x * (h (coordPlusX i x) i - h x i)| := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (hq.nonneg x)]
  exact (integrable_posProbMeasure_iff hq.nonneg).mpr hsum

/-- Integration by parts for `fwdDiv h` against `posProbMeasure q`. -/
theorem integral_fwdDiv_posProbMeasure [MeasurableSpace (X S)] [MeasurableSingletonClass (X S)]
    {q : X S → ℝ} (hq : IsPosProbDist q) (hqL2 : InL2Vec q (scoreRatio q))
    {h : X S → Fin d → ℝ} (hhL2 : InL2Vec q h) :
    (∫ x, fwdDiv h x ∂posProbMeasure q) =
      - ∑' x : X S, q x * ∑ i : Fin d, scoreRatio q x i * h x i := by
  have hint := integrable_fwdDiv hq hqL2 hhL2
  rw [integral_posProbMeasure_eq_tsum hq.nonneg hint]
  have hcoord : ∀ i : Fin d,
      Summable (fun x : X S ↦ q x * (h (coordPlusX i x) i - h x i)) := fun i ↦ by
    have habs_m : Summable (fun x : X S ↦ |h x i * extZero q (coordMinus i (embedX x))|) :=
      (summable_abs_extZero_coordMinus_mul hq hqL2 hhL2 i).congr fun x ↦ by rw [mul_comm]
    have hshift := summable_coordPlusX_mul (fun y ↦ h y i) q i habs_m
    have hself := Summable.of_norm
      ((summable_q_mul_vec_coord hq hhL2 i).congr fun x ↦ (Real.norm_eq_abs _).symm)
    exact (hshift.sub hself).congr fun x ↦ by ring
  have hLHS : (∑' x : X S, q x • fwdDiv h x) =
      ∑ i : Fin d, ∑' x : X S, q x * (h (coordPlusX i x) i - h x i) := by
    have hpt : (fun x : X S ↦ q x • fwdDiv h x) =
        fun x ↦ ∑ i : Fin d, q x * (h (coordPlusX i x) i - h x i) := funext fun x ↦ by
      rw [smul_eq_mul, fwdDiv_apply, Finset.mul_sum]
    rw [hpt]
    exact (hasSum_sum fun i _ ↦ (hcoord i).hasSum).tsum_eq
  have hterm : ∀ i : Fin d,
      (∑' x : X S, q x * (h (coordPlusX i x) i - h x i)) =
        - ∑' x : X S, q x * (scoreRatio q x i * h x i) := fun i ↦ by
    have habs_m : Summable (fun x : X S ↦ |h x i * extZero q (coordMinus i (embedX x))|) :=
      (summable_abs_extZero_coordMinus_mul hq hqL2 hhL2 i).congr fun x ↦ by rw [mul_comm]
    have hshift := summable_coordPlusX_mul (fun y ↦ h y i) q i habs_m
    have hm := summable_mul_extZero_coordMinus (fun y ↦ h y i) q i habs_m
    have hself := Summable.of_norm
      ((summable_q_mul_vec_coord hq hhL2 i).congr fun x ↦ (Real.norm_eq_abs _).symm)
    have h1 : (fun x : X S ↦ q x * (h (coordPlusX i x) i - h x i)) =
        fun x ↦ h (coordPlusX i x) i * q x - q x * h x i := funext fun x ↦ by ring
    have h2 : (fun x : X S ↦ - (q x * (scoreRatio q x i * h x i))) =
        fun x ↦ h x i * extZero q (coordMinus i (embedX x)) - q x * h x i := funext fun x ↦ by
      have hqx : q x ≠ 0 := hq.ne_zero x
      rw [scoreRatio_eq_one_sub hqx i]; field_simp [hqx]; ring
    rw [h1, hshift.tsum_sub hself, ← tsum_mul_extZero_coordMinus (fun y ↦ h y i) q i,
      ← hm.tsum_sub hself, ← h2, tsum_neg]
  have hRHS : (∑' x : X S, q x * ∑ i : Fin d, scoreRatio q x i * h x i) =
      ∑ i : Fin d, ∑' x : X S, q x * (scoreRatio q x i * h x i) := by
    have hpt : (fun x : X S ↦ q x * ∑ i : Fin d, scoreRatio q x i * h x i) =
        fun x ↦ ∑ i : Fin d, q x * (scoreRatio q x i * h x i) := funext fun x ↦ Finset.mul_sum _ _ _
    rw [hpt]
    exact (hasSum_sum fun i _ ↦
      (summable_q_mul_coord_prod_signed hq.nonneg hqL2 hhL2 i).hasSum).tsum_eq
  rw [hLHS, hRHS, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ hterm i

/-- Integrability of `discreteSteinOp p h` with respect to `posProbMeasure q` under $L^2(q)$
assumptions on `scoreRatio p`, `scoreRatio q`, and `h`. -/
theorem integrable_discreteSteinOp_posProbMeasure [MeasurableSpace (X S)]
    [MeasurableSingletonClass (X S)] {p q : X S → ℝ} (hq : IsPosProbDist q)
    (hpL2 : InL2Vec q (scoreRatio p)) (hqL2 : InL2Vec q (scoreRatio q))
    {h : X S → Fin d → ℝ} (hhL2 : InL2Vec q h) :
    Integrable (discreteSteinOp p h) (posProbMeasure q) := by
  have hdot : Integrable (fun x ↦ ∑ i : Fin d, scoreRatio p x i * h x i) (posProbMeasure q) := by
    rw [integrable_posProbMeasure_iff hq.nonneg]
    simpa only [Real.norm_eq_abs] using summable_q_mul_dot_abs hq.nonneg hpL2 hhL2
  exact (hdot.add (integrable_fwdDiv hq hqL2 hhL2)).congr
    (Filter.Eventually.of_forall fun x ↦ (discreteSteinOp_apply p h x).symm)

/-- Integrability of `discreteSteinOp p h` under `posProbMeasure p` (`prop: dif_sp_1`). -/
theorem integrable_discreteSteinOp [MeasurableSpace (X S)] [MeasurableSingletonClass (X S)]
    {p : X S → ℝ} (hp : IsPosProbDist p) (hpL2 : InL2Vec p (scoreRatio p))
    {h : X S → Fin d → ℝ} (hhL2 : InL2Vec p h) :
    Integrable (discreteSteinOp p h) (posProbMeasure p) :=
  integrable_discreteSteinOp_posProbMeasure hp hpL2 hpL2 hhL2

/-- Expectation of `discreteSteinOp p h` under `posProbMeasure q` (`prop: dif_sp_2`). -/
theorem integral_discreteSteinOp_posProbMeasure [MeasurableSpace (X S)]
    [MeasurableSingletonClass (X S)] {p q : X S → ℝ} (hq : IsPosProbDist q)
    (hpL2 : InL2Vec q (scoreRatio p)) (hqL2 : InL2Vec q (scoreRatio q))
    {h : X S → Fin d → ℝ} (hhL2 : InL2Vec q h) :
    (∫ x, discreteSteinOp p h x ∂posProbMeasure q) =
      ∑' x : X S, q x * ∑ i : Fin d, (scoreRatio p x i - scoreRatio q x i) * h x i := by
  have hdot : Integrable (fun x ↦ ∑ i : Fin d, scoreRatio p x i * h x i) (posProbMeasure q) := by
    rw [integrable_posProbMeasure_iff hq.nonneg]
    simpa only [Real.norm_eq_abs] using summable_q_mul_dot_abs hq.nonneg hpL2 hhL2
  have hfwd := integrable_fwdDiv hq hqL2 hhL2
  have hdot_int : (∫ x, ∑ i : Fin d, scoreRatio p x i * h x i ∂posProbMeasure q) =
      ∑' x : X S, q x * ∑ i : Fin d, scoreRatio p x i * h x i := by
    rw [integral_posProbMeasure_eq_tsum hq.nonneg hdot]
    simp only [smul_eq_mul]
  have hsumP : Summable (fun x : X S ↦ q x * ∑ i : Fin d, scoreRatio p x i * h x i) := by
    refine Summable.of_norm ((summable_q_mul_dot_abs hq.nonneg hpL2 hhL2).congr fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hq.nonneg x)]
  have hsumQ : Summable (fun x : X S ↦ q x * ∑ i : Fin d, scoreRatio q x i * h x i) := by
    refine Summable.of_norm ((summable_q_mul_dot_abs hq.nonneg hqL2 hhL2).congr fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hq.nonneg x)]
  have hsplit :
      discreteSteinOp p h = fun x ↦ (∑ i : Fin d, scoreRatio p x i * h x i) + fwdDiv h x :=
    funext (discreteSteinOp_apply p h)
  rw [hsplit, integral_add hdot hfwd, hdot_int, integral_fwdDiv_posProbMeasure hq hqL2 hhL2,
    ← sub_eq_add_neg, ← hsumP.tsum_sub hsumQ]
  refine tsum_congr fun x ↦ ?_
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Proposition (`prop: dif_sp_1`): $\mathbb{E}_{X \sim p}[S_p[h](X)] = 0$ for any
$h \in L^2(p, \mathbb{R}^d)$. -/
theorem integral_discreteSteinOp_eq_zero [MeasurableSpace (X S)] [MeasurableSingletonClass (X S)]
    {p : X S → ℝ} (hp : IsPosProbDist p) (hpL2 : InL2Vec p (scoreRatio p))
    {h : X S → Fin d → ℝ} (hhL2 : InL2Vec p h) :
    (∫ x, discreteSteinOp p h x ∂posProbMeasure p) = 0 := by
  rw [integral_discreteSteinOp_posProbMeasure hp hpL2 hpL2 hhL2]
  simp

/-- `discreteSteinOp p` is a Stein operator for `(posProbMeasure p, { h | InL2Vec p h })`
(`prop: dif_sp_1`). -/
theorem isSteinOperator_discreteSteinOp [MeasurableSpace (X S)] [MeasurableSingletonClass (X S)]
    {p : X S → ℝ} (hp : IsPosProbDist p) (hpL2 : InL2Vec p (scoreRatio p)) :
    IsSteinOperator (posProbMeasure p) { h : X S → Fin d → ℝ | InL2Vec p h } (discreteSteinOp p) :=
  fun _ hh ↦ ⟨integrable_discreteSteinOp hp hpL2 hh, integral_discreteSteinOp_eq_zero hp hpL2 hh⟩

end DiscreteStein

/-! ### DFD as an $L^2(q, \mathbb{R}^d)$ Stein Discrepancy (`prop: dif_sp_2`) -/

section DiscreteSteinDFD

section BallDef

variable {d : ℕ} {S : Fin d → Type u}

/-- Unit ball $\{ h \in L^2(q, \mathbb{R}^d) \mid \sum_{i=1}^d \mathbb{E}_q[h_i^2] \le 1 \}$. -/
def L2VecUnitBall (q : X S → ℝ) : Set (X S → Fin d → ℝ) :=
  { h | InL2Vec q h ∧ ∑' x : X S, q x * ∑ i : Fin d, h x i ^ 2 ≤ 1 }

/-- Unfolding equation for `L2VecUnitBall`. -/
theorem L2VecUnitBall_def (q : X S → ℝ) :
    L2VecUnitBall q = { h | InL2Vec q h ∧ ∑' x : X S, q x * ∑ i : Fin d, h x i ^ 2 ≤ 1 } := by
  rfl

/-- Membership characterization for `L2VecUnitBall`. -/
@[simp] theorem L2VecUnitBall_iff (q : X S → ℝ) (h : X S → Fin d → ℝ) :
    h ∈ L2VecUnitBall q ↔ InL2Vec q h ∧ ∑' x : X S, q x * ∑ i : Fin d, h x i ^ 2 ≤ 1 := by
  rfl

/-- The zero vector field always belongs to `L2VecUnitBall q`. -/
theorem zero_mem_L2VecUnitBall (q : X S → ℝ) : (0 : X S → Fin d → ℝ) ∈ L2VecUnitBall q := by
  rw [L2VecUnitBall_iff, inL2Vec_iff]
  exact ⟨fun _ ↦ by simp, by simp⟩

end BallDef

variable {d : ℕ} {S : Fin d → Type u}
variable [∀ i, LinearOrder (S i)] [∀ i, LocallyFiniteOrder (S i)]

private lemma abs_integral_discreteSteinOp_le [MeasurableSpace (X S)]
    [MeasurableSingletonClass (X S)] {p q : X S → ℝ} (hq : IsPosProbDist q)
    (hpL2 : InL2Vec q (scoreRatio p)) (hqL2 : InL2Vec q (scoreRatio q))
    {h : X S → Fin d → ℝ} (hhL2 : InL2Vec q h) :
    |∫ x, discreteSteinOp p h x ∂posProbMeasure q| ≤
      √(discreteFisherDiv p q) * √(∑' x : X S, q x * ∑ i : Fin d, h x i ^ 2) := by
  let u : X S → EuclideanSpace ℝ (Fin d) :=
    fun x ↦ WithLp.toLp 2 (fun i ↦ scoreRatio p x i - scoreRatio q x i)
  let v : X S → EuclideanSpace ℝ (Fin d) := fun x ↦ WithLp.toLp 2 (h x)
  have huL2 : MemLp u 2 (posProbMeasure q) :=
    ((inL2Vec_iff_memLp hq.nonneg (scoreRatio p)).mp hpL2).sub
      ((inL2Vec_iff_memLp hq.nonneg (scoreRatio q)).mp hqL2)
  have hvL2 : MemLp v 2 (posProbMeasure q) := (inL2Vec_iff_memLp hq.nonneg h).mp hhL2
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq huL2.norm hvL2.norm
  have hnorm_u : (∫ x, ‖u x‖ ^ 2 ∂posProbMeasure q) = discreteFisherDiv p q := by
    rw [discreteFisherDiv_eq_integral hq.nonneg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only [u]; rw [← WithLp.toLp_sub]; rfl
  have hnorm_v : (∫ x, ‖v x‖ ^ 2 ∂posProbMeasure q) =
      ∑' x : X S, q x * ∑ i : Fin d, h x i ^ 2 := by
    have hv_int : Integrable (fun x : X S ↦ ‖v x‖ ^ 2) (posProbMeasure q) := by
      rw [integrable_posProbMeasure_iff hq.nonneg]
      have hpt : (fun x : X S ↦ q x * ‖‖v x‖ ^ 2‖) = fun x ↦ q x * ∑ i : Fin d, h x i ^ 2 :=
        funext fun x ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _), EuclideanSpace.norm_sq_eq]
          simp [v, Real.norm_eq_abs, sq_abs]
      rw [hpt]
      exact (inL2Vec_iff_summable_sum hq.nonneg h).mp hhL2
    rw [integral_posProbMeasure_eq_tsum hq.nonneg hv_int]
    refine tsum_congr fun x ↦ ?_
    rw [smul_eq_mul, EuclideanSpace.norm_sq_eq]
    simp [v, Real.norm_eq_abs, sq_abs]
  have hint_eq : (∫ x, discreteSteinOp p h x ∂posProbMeasure q) =
      ∫ x, ⟪u x, v x⟫_ℝ ∂posProbMeasure q := by
    have hsum_diff : InL2Vec q (fun x i ↦ scoreRatio p x i - scoreRatio q x i) := by
      rw [inL2Vec_iff]
      intro i
      refine Summable.of_nonneg_of_le (fun x ↦ mul_nonneg (hq.nonneg x) (sq_nonneg _))
        (fun x ↦ ?_)
        ((((inL2Vec_iff _ _).mp hpL2 i).mul_left 2).add
          (((inL2Vec_iff _ _).mp hqL2 i).mul_left 2))
      have hsq : (scoreRatio p x i - scoreRatio q x i) ^ 2 ≤
          2 * scoreRatio p x i ^ 2 + 2 * scoreRatio q x i ^ 2 := by
        nlinarith [sq_nonneg (scoreRatio p x i + scoreRatio q x i)]
      linarith [mul_le_mul_of_nonneg_left hsq (hq.nonneg x)]
    have hin : Integrable (fun x ↦ ⟪u x, v x⟫_ℝ) (posProbMeasure q) := by
      rw [integrable_posProbMeasure_iff hq.nonneg]
      have hdot_le : ∀ x : X S, q x * ‖⟪u x, v x⟫_ℝ‖ ≤
          q x * ∑ i : Fin d, |(scoreRatio p x i - scoreRatio q x i) * h x i| := fun x ↦ by
        refine mul_le_mul_of_nonneg_left ?_ (hq.nonneg x)
        rw [Real.norm_eq_abs, PiLp.inner_apply]
        simpa [u, v, mul_comm] using
          Finset.abs_sum_le_sum_abs
            (fun i : Fin d ↦ (scoreRatio p x i - scoreRatio q x i) * h x i) Finset.univ
      have hbound : Summable
          (fun x : X S ↦ q x * ∑ i : Fin d, |(scoreRatio p x i - scoreRatio q x i) * h x i|) :=
        (summable_sum (s := Finset.univ)
          fun i _ ↦ summable_q_mul_coord_prod hq.nonneg hsum_diff hhL2 i).congr fun x ↦ by
            rw [← Finset.mul_sum]
      exact Summable.of_nonneg_of_le (fun x ↦ mul_nonneg (hq.nonneg x) (norm_nonneg _)) hdot_le
        hbound
    rw [integral_discreteSteinOp_posProbMeasure hq hpL2 hqL2 hhL2,
      integral_posProbMeasure_eq_tsum hq.nonneg hin]
    refine tsum_congr fun x ↦ ?_
    rw [smul_eq_mul, PiLp.inner_apply]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [u, v, mul_comm]
  have hin_norm : Integrable (fun x ↦ ‖u x‖ * ‖v x‖) (posProbMeasure q) :=
    huL2.norm.integrable_mul hvL2.norm
  have hle_cs : |∫ x, discreteSteinOp p h x ∂posProbMeasure q| ≤
      ∫ x, ‖u x‖ * ‖v x‖ ∂posProbMeasure q := by
    rw [hint_eq]
    calc |∫ x, ⟪u x, v x⟫_ℝ ∂posProbMeasure q|
        ≤ ∫ x, |⟪u x, v x⟫_ℝ| ∂posProbMeasure q := abs_integral_le_integral_abs
      _ ≤ ∫ x, ‖u x‖ * ‖v x‖ ∂posProbMeasure q := by
          refine integral_mono ?_ hin_norm fun x ↦ abs_real_inner_le_norm (u x) (v x)
          exact hin_norm.mono' AEStronglyMeasurable.of_discrete
            (Filter.Eventually.of_forall fun x ↦ by
              rw [Real.norm_eq_abs, abs_abs]
              exact abs_real_inner_le_norm (u x) (v x))
  have hsq : |∫ x, discreteSteinOp p h x ∂posProbMeasure q| ^ 2 ≤
      discreteFisherDiv p q * ∑' x : X S, q x * ∑ i : Fin d, h x i ^ 2 := by
    calc |∫ x, discreteSteinOp p h x ∂posProbMeasure q| ^ 2
        ≤ (∫ x, ‖u x‖ * ‖v x‖ ∂posProbMeasure q) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hle_cs 2
      _ ≤ (∫ x, ‖u x‖ ^ 2 ∂posProbMeasure q) * ∫ x, ‖v x‖ ^ 2 ∂posProbMeasure q := hcs
      _ = discreteFisherDiv p q * ∑' x : X S, q x * ∑ i : Fin d, h x i ^ 2 := by
          rw [hnorm_u, hnorm_v]
  have hsqrt := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq (abs_nonneg _), Real.sqrt_mul (discreteFisherDiv_nonneg hq.nonneg)] at hsqrt
  exact hsqrt

/-- Proposition (`prop: dif_sp_2`): the discrete Fisher divergence equals the square of the
Stein discrepancy over the $L^2(q, \mathbb{R}^d)$ unit ball. -/
theorem steinDiscrepancy_L2VecUnitBall_eq_sqrt_DFD [MeasurableSpace (X S)]
    [MeasurableSingletonClass (X S)] {p q : X S → ℝ} (hq : IsPosProbDist q)
    (hpL2 : InL2Vec q (scoreRatio p)) (hqL2 : InL2Vec q (scoreRatio q)) :
    steinDiscrepancy (posProbMeasure q) (L2VecUnitBall q) (discreteSteinOp p) =
      √(discreteFisherDiv p q) := by
  have hle : ∀ h ∈ L2VecUnitBall q,
      |∫ x, discreteSteinOp p h x ∂posProbMeasure q| ≤ √(discreteFisherDiv p q) := by
    intro h hh
    calc |∫ x, discreteSteinOp p h x ∂posProbMeasure q|
        ≤ √(discreteFisherDiv p q) * √(∑' x : X S, q x * ∑ i : Fin d, h x i ^ 2) :=
          abs_integral_discreteSteinOp_le hq hpL2 hqL2 hh.1
      _ ≤ √(discreteFisherDiv p q) * √1 :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hh.2) (Real.sqrt_nonneg _)
      _ = √(discreteFisherDiv p q) := by simp
  refine le_antisymm (steinDiscrepancy_le (Real.sqrt_nonneg _) hle) ?_
  by_cases hD : discreteFisherDiv p q = 0
  · rw [hD, Real.sqrt_zero]
    exact steinDiscrepancy_nonneg _ _ _
  · have hD_pos : 0 < discreteFisherDiv p q :=
      lt_of_le_of_ne (discreteFisherDiv_nonneg hq.nonneg) (Ne.symm hD)
    set c : ℝ := (√(discreteFisherDiv p q))⁻¹
    let h₀ : X S → Fin d → ℝ := fun x i ↦ c * (scoreRatio p x i - scoreRatio q x i)
    have hh₀_L2 : InL2Vec q h₀ := by
      rw [inL2Vec_iff]
      intro i
      have hdiff : Summable (fun x : X S ↦ q x * (scoreRatio p x i - scoreRatio q x i) ^ 2) := by
        refine Summable.of_nonneg_of_le (fun x ↦ mul_nonneg (hq.nonneg x) (sq_nonneg _))
          (fun x ↦ ?_)
          ((((inL2Vec_iff _ _).mp hpL2 i).mul_left 2).add
            (((inL2Vec_iff _ _).mp hqL2 i).mul_left 2))
        have hsq : (scoreRatio p x i - scoreRatio q x i) ^ 2 ≤
            2 * scoreRatio p x i ^ 2 + 2 * scoreRatio q x i ^ 2 := by
          nlinarith [sq_nonneg (scoreRatio p x i + scoreRatio q x i)]
        linarith [mul_le_mul_of_nonneg_left hsq (hq.nonneg x)]
      exact (hdiff.mul_left (c ^ 2)).congr fun x ↦ by dsimp only [h₀]; ring
    have hnorm_sq : (∑' x : X S, q x * ∑ i : Fin d, h₀ x i ^ 2) = 1 := by
      have hpt : (fun x : X S ↦ q x * ∑ i : Fin d, h₀ x i ^ 2) =
          fun x ↦ c ^ 2 * (q x * ∑ i : Fin d, (scoreRatio p x i - scoreRatio q x i) ^ 2) := by
        ext x; dsimp only [h₀]
        simp_rw [mul_pow, ← Finset.mul_sum]; ring
      rw [hpt, tsum_mul_left, ← discreteFisherDiv_apply]
      have hsqc : c ^ 2 = (discreteFisherDiv p q)⁻¹ := by
        dsimp only [c]; rw [inv_pow, Real.sq_sqrt hD_pos.le]
      rw [hsqc, inv_mul_cancel₀ hD]
    have hh₀_mem : h₀ ∈ L2VecUnitBall q := ⟨hh₀_L2, hnorm_sq.le⟩
    have hint_h₀ : |∫ x, discreteSteinOp p h₀ x ∂posProbMeasure q| =
        √(discreteFisherDiv p q) := by
      rw [integral_discreteSteinOp_posProbMeasure hq hpL2 hqL2 hh₀_L2]
      have hpt :
          (fun x : X S ↦ q x * ∑ i : Fin d, (scoreRatio p x i - scoreRatio q x i) * h₀ x i) =
          fun x ↦ c * (q x * ∑ i : Fin d, (scoreRatio p x i - scoreRatio q x i) ^ 2) := by
        ext x; dsimp only [h₀]
        have hs : ∑ i : Fin d, (scoreRatio p x i - scoreRatio q x i) *
              (c * (scoreRatio p x i - scoreRatio q x i)) =
            c * ∑ i : Fin d, (scoreRatio p x i - scoreRatio q x i) ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
        rw [hs]; ring
      rw [hpt, tsum_mul_left, ← discreteFisherDiv_apply]
      have hval : c * discreteFisherDiv p q = √(discreteFisherDiv p q) := by
        dsimp only [c]
        calc (√(discreteFisherDiv p q))⁻¹ * discreteFisherDiv p q
            = (√(discreteFisherDiv p q))⁻¹ *
                (√(discreteFisherDiv p q) * √(discreteFisherDiv p q)) := by
                rw [Real.mul_self_sqrt hD_pos.le]
          _ = √(discreteFisherDiv p q) := by
              rw [← mul_assoc, inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr hD_pos), one_mul]
      rw [hval, abs_of_nonneg (Real.sqrt_nonneg _)]
    have hbdd : BddAbove
        (Set.range fun h : L2VecUnitBall q ↦ |∫ x, discreteSteinOp p h.1 x ∂posProbMeasure q|) :=
      ⟨√(discreteFisherDiv p q), by rintro _ ⟨h, rfl⟩; exact hle h.1 h.2⟩
    rw [steinDiscrepancy_apply, ← hint_h₀]
    exact le_ciSup hbdd ⟨h₀, hh₀_mem⟩

end DiscreteSteinDFD

/-! ### RKHS Product Unit Ball Embedding (`prop: dif_sp_pre3`) & Discrete KSD (`prop: dif_sp_3`) -/

section RKHSEmbedding

/-- Squared norm $\sum_{i=1}^d \|f_i\|_{\mathcal{H}_k}^2$ on $\mathcal{H}_k^d$. -/
def rkhsProductNormSq {H : Type*} [NormedAddCommGroup H] {d : ℕ} (f : Fin d → H) : ℝ :=
  ∑ i : Fin d, ‖f i‖ ^ 2

/-- Unfolding equation for `rkhsProductNormSq`. -/
theorem rkhsProductNormSq_def {H : Type*} [NormedAddCommGroup H] {d : ℕ} :
    (rkhsProductNormSq : (Fin d → H) → ℝ) = fun f ↦ ∑ i : Fin d, ‖f i‖ ^ 2 := by rfl

/-- Evaluation formula for `rkhsProductNormSq`. -/
@[simp] theorem rkhsProductNormSq_apply {H : Type*} [NormedAddCommGroup H] {d : ℕ}
    (f : Fin d → H) :
    rkhsProductNormSq f = ∑ i : Fin d, ‖f i‖ ^ 2 := by rfl

/-- `rkhsProductNormSq` is nonnegative. -/
theorem rkhsProductNormSq_nonneg {H : Type*} [NormedAddCommGroup H] {d : ℕ} (f : Fin d → H) :
    0 ≤ rkhsProductNormSq f :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- `rkhsProductNormSq` vanishes at `0`. -/
theorem rkhsProductNormSq_zero {H : Type*} [NormedAddCommGroup H] {d : ℕ} :
    rkhsProductNormSq (0 : Fin d → H) = 0 := by
  simp [rkhsProductNormSq_apply]

/-- Unit ball $\{ f \in \mathcal{H}_k^d \mid \sum_{i=1}^d \|f_i\|_{\mathcal{H}_k}^2 \le 1 \}$. -/
def rkhsProductBall (H : Type*) [NormedAddCommGroup H] (d : ℕ) : Set (Fin d → H) :=
  { f | rkhsProductNormSq f ≤ 1 }

/-- Unfolding equation for `rkhsProductBall`. -/
theorem rkhsProductBall_def (H : Type*) [NormedAddCommGroup H] (d : ℕ) :
    rkhsProductBall H d = { f | rkhsProductNormSq f ≤ 1 } := by rfl

/-- Membership characterization for `rkhsProductBall`. -/
@[simp] theorem rkhsProductBall_iff {H : Type*} [NormedAddCommGroup H] {d : ℕ}
    (f : Fin d → H) :
    f ∈ rkhsProductBall H d ↔ rkhsProductNormSq f ≤ 1 := by rfl

/-- `0` always belongs to `rkhsProductBall H d`. -/
theorem zero_mem_rkhsProductBall (H : Type*) [NormedAddCommGroup H] (d : ℕ) :
    (0 : Fin d → H) ∈ rkhsProductBall H d := by
  simp

/-- Pointwise bound $(g(x))^2 \le \|g\|_{\mathcal{H}}^2 \|k(x, x)\|$ in an RKHS. -/
theorem rkhs_apply_sq_le {X : Type*} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] (g : H) (x : X) :
    (g x) ^ 2 ≤ ‖g‖ ^ 2 * ‖RKHS.kernel H x x‖ := by
  have h1 : |g x| ≤ ‖g‖ * √‖RKHS.kernel H x x‖ := by
    simpa [Real.norm_eq_abs] using RKHS.norm_apply_le g x
  have hsq : (g x) ^ 2 ≤ (‖g‖ * √‖RKHS.kernel H x x‖) ^ 2 := by
    rw [← sq_abs (g x)]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  calc (g x) ^ 2 ≤ (‖g‖ * √‖RKHS.kernel H x x‖) ^ 2 := hsq
    _ = ‖g‖ ^ 2 * (√‖RKHS.kernel H x x‖) ^ 2 := mul_pow _ _ 2
    _ = ‖g‖ ^ 2 * ‖RKHS.kernel H x x‖ := by rw [Real.sq_sqrt (norm_nonneg _)]

/-- For a bounded diagonal kernel `‖RKHS.kernel H x x‖ ≤ 1`, every measurable $g \in \mathcal{H}$
satisfies $\int (g(x))^2 \, d\mu \le \|g\|_{\mathcal{H}}^2$ under any probability measure `μ`. -/
theorem rkhs_sq_integrable_and_integral_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H X ℝ] (hk : ∀ x : X, ‖RKHS.kernel H x x‖ ≤ 1)
    {g : H} (hg : Measurable (fun x ↦ g x)) :
    Integrable (fun x ↦ (g x) ^ 2) μ ∧ ∫ x, (g x) ^ 2 ∂μ ≤ ‖g‖ ^ 2 := by
  have hbd : ∀ x : X, ‖(g x) ^ 2‖ ≤ ‖g‖ ^ 2 := fun x ↦ by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    calc (g x) ^ 2 ≤ ‖g‖ ^ 2 * ‖RKHS.kernel H x x‖ := rkhs_apply_sq_le g x
      _ ≤ ‖g‖ ^ 2 * 1 := mul_le_mul_of_nonneg_left (hk x) (sq_nonneg _)
      _ = ‖g‖ ^ 2 := mul_one _
  have hint : Integrable (fun x ↦ (g x) ^ 2) μ :=
    Integrable.of_bound (hg.pow_const 2).aestronglyMeasurable (‖g‖ ^ 2)
      (Filter.Eventually.of_forall hbd)
  have hle : (∫ x, (g x) ^ 2 ∂μ) ≤ ‖g‖ ^ 2 := by
    calc (∫ x, (g x) ^ 2 ∂μ) ≤ ∫ _ : X, ‖g‖ ^ 2 ∂μ :=
          integral_mono hint (integrable_const _) fun x ↦ by
            simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hbd x
      _ = ‖g‖ ^ 2 := by simp
  exact ⟨hint, hle⟩

/-- Proposition (`prop: dif_sp_pre3`): for any probability measure `μ` on a measurable space `X`
and RKHS with `∀ x, ‖RKHS.kernel H x x‖ ≤ 1`, any `f ∈ rkhsProductBall H d` with measurable
coordinates lies in $L^2(\mu, \mathbb{R}^d)$ with squared $L^2$-norm at most `1`. -/
theorem rkhs_unit_ball_subset_L2 {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H X ℝ] (hk : ∀ x : X, ‖RKHS.kernel H x x‖ ≤ 1)
    {d : ℕ} {f : Fin d → H} (hf : f ∈ rkhsProductBall H d)
    (hmeas : ∀ i : Fin d, Measurable (fun x ↦ f i x)) :
    MemLp (fun x ↦ WithLp.toLp 2 fun i ↦ f i x) 2 μ ∧
      (∫ x, ‖WithLp.toLp 2 fun i ↦ f i x‖ ^ 2 ∂μ) ≤ 1 := by
  have hcoord : ∀ i : Fin d,
      Integrable (fun x ↦ (f i x) ^ 2) μ ∧ ∫ x, (f i x) ^ 2 ∂μ ≤ ‖f i‖ ^ 2 :=
    fun i ↦ rkhs_sq_integrable_and_integral_le hk (hmeas i)
  have hint_sum : Integrable (fun x ↦ ∑ i : Fin d, (f i x) ^ 2) μ :=
    integrable_finsetSum Finset.univ fun i _ ↦ (hcoord i).1
  have hnorm_eq : (fun x : X ↦ ‖WithLp.toLp 2 fun i ↦ f i x‖ ^ 2) =
      fun x ↦ ∑ i : Fin d, (f i x) ^ 2 := funext fun x ↦ by
    rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
  have hae : AEStronglyMeasurable (fun x : X ↦ WithLp.toLp 2 fun i ↦ f i x) μ :=
    ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm.continuous.measurable.comp
      (measurable_pi_iff.mpr hmeas)).aestronglyMeasurable
  have hmem : MemLp (fun x ↦ WithLp.toLp 2 fun i ↦ f i x) 2 μ :=
    (memLp_two_iff_integrable_sq_norm hae).mpr (hnorm_eq ▸ hint_sum)
  have hle : (∫ x, ‖WithLp.toLp 2 fun i ↦ f i x‖ ^ 2 ∂μ) ≤ 1 := by
    rw [hnorm_eq, integral_finsetSum Finset.univ fun i _ ↦ (hcoord i).1]
    calc (∑ i : Fin d, ∫ x, (f i x) ^ 2 ∂μ)
        ≤ ∑ i : Fin d, ‖f i‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ (hcoord i).2
      _ = rkhsProductNormSq f := rfl
      _ ≤ 1 := hf
  exact ⟨hmem, hle⟩

/-- Continuous-kernel specialization of `rkhs_unit_ball_subset_L2`, where coordinate measurability
is automatic from `RKHS.continuous_of_continuous_kernel`. -/
theorem rkhs_unit_ball_subset_L2_of_continuous_kernel {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H X ℝ] (hk : ∀ x : X, ‖RKHS.kernel H x x‖ ≤ 1)
    (hcont : Continuous (fun p : X × X ↦ RKHS.kernel H p.1 p.2))
    {d : ℕ} {f : Fin d → H} (hf : f ∈ rkhsProductBall H d) :
    MemLp (fun x ↦ WithLp.toLp 2 fun i ↦ f i x) 2 μ ∧
      (∫ x, ‖WithLp.toLp 2 fun i ↦ f i x‖ ^ 2 ∂μ) ≤ 1 :=
  rkhs_unit_ball_subset_L2 hk hf fun i ↦
    (RKHS.continuous_of_continuous_kernel hcont (f i)).measurable

/-- Discrete specialization of `prop: dif_sp_pre3`: the unit ball of $\mathcal{H}_k^d$ embeds
into `L2VecUnitBall q`. -/
theorem rkhs_unit_ball_discrete_subset_L2VecUnitBall {d : ℕ} {S : Fin d → Type u}
    [∀ i, LinearOrder (S i)] [∀ i, LocallyFiniteOrder (S i)]
    [MeasurableSpace (X S)] [MeasurableSingletonClass (X S)]
    {q : X S → ℝ} (hq : IsPosProbDist q) {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H (X S) ℝ]
    (hk : ∀ x : X S, ‖RKHS.kernel H x x‖ ≤ 1) {f : Fin d → H} (hf : f ∈ rkhsProductBall H d) :
    (fun x i ↦ f i x) ∈ L2VecUnitBall q := by
  have : IsProbabilityMeasure (posProbMeasure q) := isProbabilityMeasure_posProbMeasure hq
  have hL2 := rkhs_unit_ball_subset_L2 (μ := posProbMeasure q) hk hf fun _ ↦
    measurable_of_countable _
  rw [L2VecUnitBall_iff]
  refine ⟨(inL2Vec_iff_memLp hq.nonneg _).mpr hL2.1, ?_⟩
  have hint_sq : Integrable (fun x : X S ↦ ‖WithLp.toLp 2 fun i ↦ f i x‖ ^ 2) (posProbMeasure q) :=
    (memLp_two_iff_integrable_sq_norm hL2.1.aestronglyMeasurable).mp hL2.1
  have htsum : (∑' x : X S, q x * ∑ i : Fin d, (f i x) ^ 2) =
      ∫ x, ‖WithLp.toLp 2 fun i ↦ f i x‖ ^ 2 ∂posProbMeasure q := by
    rw [integral_posProbMeasure_eq_tsum hq.nonneg hint_sq]
    refine tsum_congr fun x ↦ ?_
    rw [smul_eq_mul, EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
  rw [htsum]
  exact hL2.2

/-- Proposition (`prop: dif_sp_3`): discrete Fisher divergence dominates the discrete kernel
Stein discrepancy whenever `‖RKHS.kernel H x x‖ ≤ 1`. -/
theorem kernelSteinDiscrepancy_discrete_le_sqrt_DFD {d : ℕ} {S : Fin d → Type u}
    [∀ i, LinearOrder (S i)] [∀ i, LocallyFiniteOrder (S i)]
    [MeasurableSpace (X S)] [MeasurableSingletonClass (X S)]
    {p q : X S → ℝ} (hq : IsPosProbDist q) (hpL2 : InL2Vec q (scoreRatio p))
    (hqL2 : InL2Vec q (scoreRatio q)) {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H (X S) ℝ]
    (hk : ∀ x : X S, ‖RKHS.kernel H x x‖ ≤ 1) :
    steinDiscrepancy (posProbMeasure q) (rkhsProductBall H d)
        (fun f ↦ discreteSteinOp p (fun x i ↦ f i x)) ≤
      √(discreteFisherDiv p q) := by
  refine steinDiscrepancy_le (Real.sqrt_nonneg _) fun f hf ↦ ?_
  have hmem := (L2VecUnitBall_iff _ _).mp (rkhs_unit_ball_discrete_subset_L2VecUnitBall hq hk hf)
  calc |∫ x, discreteSteinOp p (fun x i ↦ f i x) x ∂posProbMeasure q|
      ≤ √(discreteFisherDiv p q) * √(∑' x : X S, q x * ∑ i : Fin d, (f i x) ^ 2) :=
        abs_integral_discreteSteinOp_le hq hpL2 hqL2 hmem.1
    _ ≤ √(discreteFisherDiv p q) * √1 :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hmem.2) (Real.sqrt_nonneg _)
    _ = √(discreteFisherDiv p q) := by simp

end RKHSEmbedding

/-! ### Continuous Langevin Stein Operator, Barp et al. Theorem 2 & `prop: dif_sp_4` -/

section ContinuousLangevin

/-- Coordinate gradient $\nabla f(x) \in \mathbb{R}^d$ formed from directional derivatives
along the standard basis vectors `EuclideanSpace.single i 1`. -/
noncomputable def contGradVec {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ fderiv ℝ f x (EuclideanSpace.single i 1)

/-- Unfolding equation for `contGradVec`. -/
theorem contGradVec_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    contGradVec f = fun x ↦ WithLp.toLp 2 fun i ↦ fderiv ℝ f x (EuclideanSpace.single i 1) := by
  rfl

/-- Coordinate evaluation formula for `contGradVec`. -/
@[simp] theorem contGradVec_apply {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    contGradVec f x i = fderiv ℝ f x (EuclideanSpace.single i 1) := by rfl

/-- Divergence $\nabla \cdot h(x) = \sum_{i=1}^d \partial_i h_i(x)$ on
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def contDiv {d : ℕ}
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, fderiv ℝ (fun y ↦ h y i) x (EuclideanSpace.single i 1)

/-- Unfolding equation for `contDiv`. -/
theorem contDiv_def {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    contDiv h = fun x ↦ ∑ i : Fin d, fderiv ℝ (fun y ↦ h y i) x (EuclideanSpace.single i 1) := by
  rfl

/-- Evaluation formula for `contDiv`. -/
@[simp] theorem contDiv_apply {d : ℕ}
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    contDiv h x = ∑ i : Fin d, fderiv ℝ (fun y ↦ h y i) x (EuclideanSpace.single i 1) := by rfl

/-- Continuous Langevin Stein operator
$S_p[h](x) = \langle \nabla \log p(x), h(x) \rangle + (\nabla \cdot h)(x)$
(`eq:lagevin_stein`). -/
noncomputable def langevinSteinOp {d : ℕ} (p : EuclideanSpace ℝ (Fin d) → ℝ)
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⟪contGradVec (Real.log ∘ p) x, h x⟫_ℝ + contDiv h x

/-- Unfolding equation for `langevinSteinOp`. -/
theorem langevinSteinOp_def {d : ℕ} (p : EuclideanSpace ℝ (Fin d) → ℝ)
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    langevinSteinOp p h = fun x ↦ ⟪contGradVec (Real.log ∘ p) x, h x⟫_ℝ + contDiv h x := by rfl

/-- Evaluation formula for `langevinSteinOp`. -/
@[simp] theorem langevinSteinOp_apply {d : ℕ} (p : EuclideanSpace ℝ (Fin d) → ℝ)
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    langevinSteinOp p h x = ⟪contGradVec (Real.log ∘ p) x, h x⟫_ℝ + contDiv h x := by rfl

/-- Continuous Fisher divergence
$\mathrm{FD}(p \| q) = \mathbb{E}_{X \sim q}[\|\nabla \log p(X) - \nabla \log q(X)\|^2]$. -/
noncomputable def contFisherDiv {d : ℕ} (p q : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∫ x, ‖contGradVec (Real.log ∘ p) x - contGradVec (Real.log ∘ q) x‖ ^ 2
    ∂(volume.withDensity (fun x ↦ ENNReal.ofReal (q x)))

/-- Unfolding equation for `contFisherDiv`. -/
theorem contFisherDiv_def {d : ℕ} (p q : EuclideanSpace ℝ (Fin d) → ℝ) :
    contFisherDiv p q =
      ∫ x, ‖contGradVec (Real.log ∘ p) x - contGradVec (Real.log ∘ q) x‖ ^ 2
        ∂(volume.withDensity (fun x ↦ ENNReal.ofReal (q x))) := by rfl

/-- Evaluation formula for `contFisherDiv`. -/
@[simp] theorem contFisherDiv_apply {d : ℕ} (p q : EuclideanSpace ℝ (Fin d) → ℝ) :
    contFisherDiv p q =
      ∫ x, ‖contGradVec (Real.log ∘ p) x - contGradVec (Real.log ∘ q) x‖ ^ 2
        ∂(volume.withDensity (fun x ↦ ENNReal.ofReal (q x))) := by rfl

/-- `contFisherDiv` is nonnegative. -/
theorem contFisherDiv_nonneg {d : ℕ} (p q : EuclideanSpace ℝ (Fin d) → ℝ) :
    0 ≤ contFisherDiv p q :=
  integral_nonneg fun _ ↦ sq_nonneg _

private lemma isProbabilityMeasure_withDensity_of_pos_integral_one {d : ℕ}
    {q : EuclideanSpace ℝ (Fin d) → ℝ} (hqpos : ∀ x, 0 < q x)
    (hq1 : (∫ x, q x) = 1) :
    IsProbabilityMeasure (volume.withDensity (fun x ↦ ENNReal.ofReal (q x))) := by
  have hqint : Integrable q := integrable_of_integral_eq_one hq1
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal hqint (Filter.Eventually.of_forall fun x ↦ (hqpos x).le),
    hq1, ENNReal.ofReal_one]

private lemma integrable_mul_fderiv_single_eq_neg {m : ℕ} (i : Fin (m + 1))
    {u v : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hu : ∀ x, DifferentiableAt ℝ u x) (hv : ∀ x, DifferentiableAt ℝ v x)
    (huv' : Integrable (fun x ↦ u x * fderiv ℝ v x (EuclideanSpace.single i 1)))
    (hu'v : Integrable (fun x ↦ fderiv ℝ u x (EuclideanSpace.single i 1) * v x))
    (huv : Integrable (fun x ↦ u x * v x)) :
    (∫ x : EuclideanSpace ℝ (Fin (m + 1)),
        u x * fderiv ℝ v x (EuclideanSpace.single i 1)) =
      - ∫ x : EuclideanSpace ℝ (Fin (m + 1)),
        fderiv ℝ u x (EuclideanSpace.single i 1) * v x := by
  let e₁ : EuclideanSpace ℝ (Fin (m + 1)) ≃ᵐ (Fin (m + 1) → ℝ) :=
    (MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ)).symm
  let e₂ : (Fin (m + 1) → ℝ) ≃ᵐ ℝ × (Fin m → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) i
  let e : EuclideanSpace ℝ (Fin (m + 1)) ≃ᵐ ℝ × (Fin m → ℝ) := e₁.trans e₂
  have he₁ : MeasurePreserving e₁ volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (m + 1))
  have he₂ : MeasurePreserving e₂ volume volume :=
    MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) i
  have he : MeasurePreserving e volume volume := he₂.comp he₁
  have hslice_eq : ∀ (y : Fin m → ℝ) (t : ℝ),
      e.symm (t, y) = e.symm (0, y) + t • EuclideanSpace.single i (1 : ℝ) := fun y t ↦ by
    apply PiLp.ext
    intro j
    have he_symm : ∀ s : ℝ, e.symm (s, y) = WithLp.toLp 2 (i.insertNth s y) := fun s ↦ rfl
    rw [he_symm t, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, he_symm 0]
    by_cases hj : j = i
    · subst hj
      simp [EuclideanSpace.single]
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
      simp [EuclideanSpace.single, Fin.insertNth_apply_succAbove, Fin.succAbove_ne]
  have hz : ∀ (y : Fin m → ℝ) (t : ℝ),
      HasDerivAt (fun s : ℝ ↦ e.symm (s, y)) (EuclideanSpace.single i (1 : ℝ)) t := fun y t ↦ by
    have hlin : (fun s : ℝ ↦ e.symm (s, y)) =
        fun s : ℝ ↦ e.symm (0, y) + s • EuclideanSpace.single i (1 : ℝ) :=
      funext (hslice_eq y)
    rw [hlin]
    have haux :=
      ((hasDerivAt_id t).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add (e.symm (0, y))
    simpa only [id_eq, one_smul] using haux
  have hcomp_uv : Integrable (fun p : ℝ × (Fin m → ℝ) ↦ u (e.symm p) * v (e.symm p)) :=
    he.symm.integrable_comp_of_integrable huv
  have hcomp_uv' : Integrable (fun p : ℝ × (Fin m → ℝ) ↦
      u (e.symm p) * fderiv ℝ v (e.symm p) (EuclideanSpace.single i 1)) :=
    he.symm.integrable_comp_of_integrable huv'
  have hcomp_u'v : Integrable (fun p : ℝ × (Fin m → ℝ) ↦
      fderiv ℝ u (e.symm p) (EuclideanSpace.single i 1) * v (e.symm p)) :=
    he.symm.integrable_comp_of_integrable hu'v
  have hae : ∀ᵐ y : Fin m → ℝ ∂volume,
      (∫ t : ℝ, u (e.symm (t, y)) * fderiv ℝ v (e.symm (t, y)) (EuclideanSpace.single i 1)) =
        - ∫ t : ℝ, fderiv ℝ u (e.symm (t, y)) (EuclideanSpace.single i 1) * v (e.symm (t, y)) := by
    filter_upwards [hcomp_uv.prod_left_ae, hcomp_uv'.prod_left_ae, hcomp_u'v.prod_left_ae]
      with y hy1 hy2 hy3
    exact MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable
      (fun t _ ↦ (hu (e.symm (t, y))).hasFDerivAt.comp_hasDerivAt t (hz y t))
      (fun t _ ↦ (hv (e.symm (t, y))).hasFDerivAt.comp_hasDerivAt t (hz y t))
      hy2 hy3 hy1
  have hvol_prod : (volume : Measure (ℝ × (Fin m → ℝ))) = volume.prod volume :=
    Measure.volume_eq_prod ℝ (Fin m → ℝ)
  calc (∫ x : EuclideanSpace ℝ (Fin (m + 1)),
          u x * fderiv ℝ v x (EuclideanSpace.single i 1))
      = ∫ p : ℝ × (Fin m → ℝ),
          u (e.symm p) * fderiv ℝ v (e.symm p) (EuclideanSpace.single i 1) :=
          (he.symm.integral_comp' _).symm
    _ = ∫ y : Fin m → ℝ, ∫ t : ℝ,
          u (e.symm (t, y)) * fderiv ℝ v (e.symm (t, y)) (EuclideanSpace.single i 1) := by
          rw [hvol_prod]
          exact integral_prod_symm _ (hvol_prod ▸ hcomp_uv')
    _ = ∫ y : Fin m → ℝ, - ∫ t : ℝ,
          fderiv ℝ u (e.symm (t, y)) (EuclideanSpace.single i 1) * v (e.symm (t, y)) :=
          integral_congr_ae hae
    _ = - ∫ y : Fin m → ℝ, ∫ t : ℝ,
          fderiv ℝ u (e.symm (t, y)) (EuclideanSpace.single i 1) * v (e.symm (t, y)) :=
          integral_neg _
    _ = - ∫ p : ℝ × (Fin m → ℝ),
          fderiv ℝ u (e.symm p) (EuclideanSpace.single i 1) * v (e.symm p) := by
          congr 1
          rw [hvol_prod]
          exact (integral_prod_symm (fun p : ℝ × (Fin m → ℝ) ↦
            fderiv ℝ u (e.symm p) (EuclideanSpace.single i 1) * v (e.symm p))
            (hvol_prod ▸ hcomp_u'v)).symm
    _ = - ∫ x : EuclideanSpace ℝ (Fin (m + 1)),
          fderiv ℝ u x (EuclideanSpace.single i 1) * v x := by
          congr 1
          exact he.symm.integral_comp' (fun x ↦ fderiv ℝ u x (EuclideanSpace.single i 1) * v x)

private lemma q_mul_contGradVec_log_eq_fderiv {d : ℕ}
    {q : EuclideanSpace ℝ (Fin d) → ℝ} (hqpos : ∀ x, 0 < q x)
    (hqdiff : ∀ x, DifferentiableAt ℝ q x) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    q x * contGradVec (Real.log ∘ q) x i = fderiv ℝ q x (EuclideanSpace.single i 1) := by
  have hlog : HasFDerivAt (Real.log ∘ q) ((q x)⁻¹ • fderiv ℝ q x) x :=
    ((hqdiff x).hasFDerivAt).log (hqpos x).ne'
  rw [contGradVec_apply, hlog.fderiv]
  simp only [smul_apply, smul_eq_mul]
  rw [← mul_assoc, mul_inv_cancel₀ (hqpos x).ne', one_mul]

/-- Coordinatewise integration by parts on $\mathbb{R}^d$:
$\int_{\mathbb{R}^d} q(\bm{x}) (\nabla \cdot h)(\bm{x})\,d\bm{x} =
-\int_{\mathbb{R}^d} q(\bm{x}) \langle \nabla \log q(\bm{x}), h(\bm{x})\rangle\,d\bm{x}$. -/
theorem integral_mul_div_eq_neg_integral_grad {d : ℕ}
    {q : EuclideanSpace ℝ (Fin d) → ℝ} (hqpos : ∀ x, 0 < q x) (hq1 : (∫ x, q x) = 1)
    (hqdiff : ∀ x, DifferentiableAt ℝ q x)
    (hqL2 : MemLp (contGradVec (Real.log ∘ q)) 2
      (volume.withDensity (fun x ↦ ENNReal.ofReal (q x))))
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hhL2 : MemLp h 2 (volume.withDensity (fun x ↦ ENNReal.ofReal (q x))))
    (hhdiff : ∀ x, DifferentiableAt ℝ h x)
    (hhdiv : ∀ i : Fin d,
      Integrable (fun x ↦ q x * fderiv ℝ (fun y ↦ h y i) x (EuclideanSpace.single i 1))) :
    (∫ x, q x * contDiv h x) = - ∫ x, q x * ⟪contGradVec (Real.log ∘ q) x, h x⟫_ℝ := by
  cases d with
  | zero =>
    have h1 : ∀ x : EuclideanSpace ℝ (Fin 0), contGradVec (Real.log ∘ q) x = 0 := fun x ↦ by
      apply PiLp.ext; intro i; exact i.elim0
    simp [h1]
  | succ m =>
    let μq := volume.withDensity (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦ ENNReal.ofReal (q x))
    have hqmeas : Measurable q := (Differentiable.continuous hqdiff).measurable
    have : IsProbabilityMeasure μq := isProbabilityMeasure_withDensity_of_pos_integral_one hqpos hq1
    have hq_meas_ofReal : Measurable (fun x ↦ ENNReal.ofReal (q x)) :=
      ENNReal.measurable_ofReal.comp hqmeas
    have hq_lt : ∀ᵐ x ∂volume, ENNReal.ofReal (q x) < ⊤ :=
      Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
    have hh_int_μq : Integrable h μq := hhL2.integrable one_le_two
    have hh_cont : Continuous h := Differentiable.continuous hhdiff
    have hlog_ae : AEStronglyMeasurable (contGradVec (Real.log ∘ q)) μq := hqL2.aestronglyMeasurable
    have hcross_int_μq : Integrable (fun x ↦ ‖contGradVec (Real.log ∘ q) x‖ * ‖h x‖) μq :=
      hqL2.norm.integrable_mul hhL2.norm
    let coordProj := (EuclideanSpace.equiv (Fin (m + 1)) ℝ).continuous
    have hgrad_int_μq : ∀ i : Fin (m + 1),
        Integrable (fun x ↦ contGradVec (Real.log ∘ q) x i * h x i) μq := fun i ↦ by
      have hi_log_ae : AEStronglyMeasurable (fun x ↦ contGradVec (Real.log ∘ q) x i) μq :=
        ((continuous_apply i).comp coordProj).comp_aestronglyMeasurable hlog_ae
      have hi_h_ae : AEStronglyMeasurable (fun x ↦ h x i) μq :=
        ((continuous_apply i).comp (coordProj.comp hh_cont)).aestronglyMeasurable
      refine hcross_int_μq.mono' (hi_log_ae.mul hi_h_ae) (Filter.Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (PiLp.norm_apply_le (contGradVec (Real.log ∘ q) x) i)
        (PiLp.norm_apply_le (h x) i) (abs_nonneg _) (norm_nonneg _)
    have hcoord : ∀ i : Fin (m + 1),
        (∫ x : EuclideanSpace ℝ (Fin (m + 1)),
          q x * fderiv ℝ (fun y ↦ h y i) x (EuclideanSpace.single i 1)) =
        - ∫ x : EuclideanSpace ℝ (Fin (m + 1)),
          q x * (contGradVec (Real.log ∘ q) x i * h x i) := fun i ↦ by
      have hi_diff : ∀ x, DifferentiableAt ℝ (fun y ↦ h y i) x := fun x ↦ by
        have hpi : DifferentiableAt ℝ (fun y ↦ (EuclideanSpace.equiv (Fin (m + 1)) ℝ) (h y)) x :=
          (EuclideanSpace.equiv (Fin (m + 1)) ℝ).differentiableAt.comp x (hhdiff x)
        exact (differentiableAt_pi.mp hpi) i
      have hi_int_μq : Integrable (fun x ↦ h x i) μq := by
        have hi_ae : AEStronglyMeasurable (fun x ↦ h x i) μq :=
          ((continuous_apply i).comp (coordProj.comp hh_cont)).aestronglyMeasurable
        refine hh_int_μq.norm.mono' hi_ae (Filter.Eventually.of_forall fun x ↦ ?_)
        rw [Real.norm_eq_abs]
        exact PiLp.norm_apply_le (h x) i
      have hi_int : Integrable (fun x ↦ q x * h x i) volume := by
        have hsm := (integrable_withDensity_iff_integrable_smul' hq_meas_ofReal hq_lt).mp hi_int_μq
        refine hsm.congr (Filter.Eventually.of_forall fun x ↦ ?_)
        dsimp only
        rw [smul_eq_mul, ENNReal.toReal_ofReal (hqpos x).le]
      have hi_grad_int : Integrable
          (fun x ↦ fderiv ℝ q x (EuclideanSpace.single i 1) * h x i) volume := by
        have hsm :=
          (integrable_withDensity_iff_integrable_smul' hq_meas_ofReal hq_lt).mp (hgrad_int_μq i)
        refine hsm.congr (Filter.Eventually.of_forall fun x ↦ ?_)
        dsimp only
        rw [smul_eq_mul, ENNReal.toReal_ofReal (hqpos x).le, ← mul_assoc,
          q_mul_contGradVec_log_eq_fderiv hqpos hqdiff x i]
      have hsub := integrable_mul_fderiv_single_eq_neg i hqdiff hi_diff (hhdiv i) hi_grad_int hi_int
      rw [hsub]
      congr 1
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [← mul_assoc, q_mul_contGradVec_log_eq_fderiv hqpos hqdiff x i]
    have hL : (∫ x, q x * contDiv h x) =
        ∑ i : Fin (m + 1),
          ∫ x, q x * fderiv ℝ (fun y ↦ h y i) x (EuclideanSpace.single i 1) := by
      have hpt : (fun x ↦ q x * contDiv h x) =
          fun x ↦ ∑ i : Fin (m + 1), q x * fderiv ℝ (fun y ↦ h y i) x (EuclideanSpace.single i 1) :=
        funext fun x ↦ by rw [contDiv_apply, Finset.mul_sum]
      rw [hpt]
      exact integral_finsetSum Finset.univ fun i _ ↦ hhdiv i
    have hgrad_int : ∀ i : Fin (m + 1),
        Integrable (fun x ↦ q x * (contGradVec (Real.log ∘ q) x i * h x i)) volume := fun i ↦ by
      have hsm :=
        (integrable_withDensity_iff_integrable_smul' hq_meas_ofReal hq_lt).mp (hgrad_int_μq i)
      exact hsm.congr (Filter.Eventually.of_forall fun x ↦ by
        dsimp only
        rw [smul_eq_mul, ENNReal.toReal_ofReal (hqpos x).le])
    have hR : (∫ x, q x * ⟪contGradVec (Real.log ∘ q) x, h x⟫_ℝ) =
        ∑ i : Fin (m + 1), ∫ x, q x * (contGradVec (Real.log ∘ q) x i * h x i) := by
      have hpt : (fun x ↦ q x * ⟪contGradVec (Real.log ∘ q) x, h x⟫_ℝ) =
          fun x ↦ ∑ i : Fin (m + 1), q x * (contGradVec (Real.log ∘ q) x i * h x i) :=
        funext fun x ↦ by
          rw [PiLp.inner_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Real.inner_apply]
      rw [hpt]
      exact integral_finsetSum Finset.univ fun i _ ↦ hgrad_int i
    rw [hL, hR, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ hcoord i

/-- Integration-by-parts identity for the continuous Langevin Stein operator (Barp et al., 2019,
Theorem 2): $\mathbb{E}_{X \sim q}[S_p[h](X)] =
\mathbb{E}_{X \sim q}[\langle \nabla \log p(X) - \nabla \log q(X), h(X) \rangle]$. -/
theorem integral_langevinSteinOp_eq {d : ℕ}
    {p q : EuclideanSpace ℝ (Fin d) → ℝ} (hqpos : ∀ x, 0 < q x) (hq1 : (∫ x, q x) = 1)
    (hqdiff : ∀ x, DifferentiableAt ℝ q x)
    (hpL2 : MemLp (contGradVec (Real.log ∘ p)) 2
      (volume.withDensity (fun x ↦ ENNReal.ofReal (q x))))
    (hqL2 : MemLp (contGradVec (Real.log ∘ q)) 2
      (volume.withDensity (fun x ↦ ENNReal.ofReal (q x))))
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hhL2 : MemLp h 2 (volume.withDensity (fun x ↦ ENNReal.ofReal (q x))))
    (hhdiff : ∀ x, DifferentiableAt ℝ h x)
    (hhdiv : ∀ i : Fin d,
      Integrable (fun x ↦ q x * fderiv ℝ (fun y ↦ h y i) x (EuclideanSpace.single i 1))) :
    Integrable (langevinSteinOp p h) (volume.withDensity (fun x ↦ ENNReal.ofReal (q x))) ∧
      (∫ x, langevinSteinOp p h x ∂(volume.withDensity (fun x ↦ ENNReal.ofReal (q x)))) =
        ∫ x, ⟪contGradVec (Real.log ∘ p) x - contGradVec (Real.log ∘ q) x, h x⟫_ℝ
          ∂(volume.withDensity (fun x ↦ ENNReal.ofReal (q x))) := by
  let μq := volume.withDensity (fun x : EuclideanSpace ℝ (Fin d) ↦ ENNReal.ofReal (q x))
  have hqmeas : Measurable q := (Differentiable.continuous hqdiff).measurable
  have hq_meas_ofReal : Measurable (fun x ↦ ENNReal.ofReal (q x)) :=
    ENNReal.measurable_ofReal.comp hqmeas
  have hq_lt : ∀ᵐ x ∂volume, ENNReal.ofReal (q x) < ⊤ :=
    Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  have hinner_int : ∀ {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)},
      MemLp g 2 μq → Integrable (fun x ↦ ⟪g x, h x⟫_ℝ) μq := fun {g} hgL2 ↦ by
    refine (hgL2.norm.integrable_mul hhL2.norm).mono'
      (hgL2.aestronglyMeasurable.inner hhL2.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs]
    exact abs_real_inner_le_norm (g x) (h x)
  have hdiv_int_vol : Integrable (fun x ↦ q x * contDiv h x) volume := by
    have hpt : (fun x ↦ q x * contDiv h x) =
        fun x ↦ ∑ i : Fin d, q x * fderiv ℝ (fun y ↦ h y i) x (EuclideanSpace.single i 1) :=
      funext fun x ↦ by rw [contDiv_apply, Finset.mul_sum]
    rw [hpt]
    exact integrable_finsetSum Finset.univ fun i _ ↦ hhdiv i
  have hdiv_int_μq : Integrable (contDiv h) μq := by
    rw [integrable_withDensity_iff_integrable_smul' hq_meas_ofReal hq_lt]
    exact hdiv_int_vol.congr (Filter.Eventually.of_forall fun x ↦ by
      dsimp only
      rw [smul_eq_mul, ENNReal.toReal_ofReal (hqpos x).le])
  have hp_int := hinner_int hpL2
  have hq_int := hinner_int hqL2
  have hop_int : Integrable (langevinSteinOp p h) μq :=
    (hp_int.add hdiv_int_μq).congr
      (Filter.Eventually.of_forall fun x ↦ (langevinSteinOp_apply p h x).symm)
  refine ⟨hop_int, ?_⟩
  have hdiv_eq : (∫ x, contDiv h x ∂μq) = ∫ x, q x * contDiv h x := by
    rw [integral_withDensity_eq_integral_toReal_smul hq_meas_ofReal hq_lt]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [smul_eq_mul, ENNReal.toReal_ofReal (hqpos x).le]
  have hq_eq : (∫ x, ⟪contGradVec (Real.log ∘ q) x, h x⟫_ℝ ∂μq) =
      ∫ x, q x * ⟪contGradVec (Real.log ∘ q) x, h x⟫_ℝ := by
    rw [integral_withDensity_eq_integral_toReal_smul hq_meas_ofReal hq_lt]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [smul_eq_mul, ENNReal.toReal_ofReal (hqpos x).le]
  have hibp := integral_mul_div_eq_neg_integral_grad hqpos hq1 hqdiff hqL2 hhL2 hhdiff hhdiv
  have hsplit_op :
      langevinSteinOp p h = fun x ↦ ⟪contGradVec (Real.log ∘ p) x, h x⟫_ℝ + contDiv h x :=
    funext (langevinSteinOp_apply p h)
  have hsplit_diff :
      (fun x ↦ ⟪contGradVec (Real.log ∘ p) x - contGradVec (Real.log ∘ q) x, h x⟫_ℝ) =
      fun x ↦ ⟪contGradVec (Real.log ∘ p) x, h x⟫_ℝ - ⟪contGradVec (Real.log ∘ q) x, h x⟫_ℝ :=
    funext fun x ↦ inner_sub_left _ _ _
  rw [hsplit_op, integral_add hp_int hdiv_int_μq, hdiv_eq, hibp, ← hq_eq, ← sub_eq_add_neg,
    ← integral_sub hp_int hq_int, hsplit_diff]

/-- Expectation-zero property of the continuous Langevin Stein operator:
$\mathbb{E}_{X \sim q}[S_q[h](X)] = 0$. -/
theorem integral_langevinSteinOp_eq_zero {d : ℕ}
    {q : EuclideanSpace ℝ (Fin d) → ℝ} (hqpos : ∀ x, 0 < q x) (hq1 : (∫ x, q x) = 1)
    (hqdiff : ∀ x, DifferentiableAt ℝ q x)
    (hqL2 : MemLp (contGradVec (Real.log ∘ q)) 2
      (volume.withDensity (fun x ↦ ENNReal.ofReal (q x))))
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hhL2 : MemLp h 2 (volume.withDensity (fun x ↦ ENNReal.ofReal (q x))))
    (hhdiff : ∀ x, DifferentiableAt ℝ h x)
    (hhdiv : ∀ i : Fin d,
      Integrable (fun x ↦ q x * fderiv ℝ (fun y ↦ h y i) x (EuclideanSpace.single i 1))) :
    (∫ x, langevinSteinOp q h x ∂(volume.withDensity (fun x ↦ ENNReal.ofReal (q x)))) = 0 := by
  rw [(integral_langevinSteinOp_eq hqpos hq1 hqdiff hqL2 hqL2 hhL2 hhdiff hhdiv).2]
  simp

/-- Proposition (`prop: dif_sp_4`): continuous Fisher divergence dominates the continuous kernel
Stein discrepancy over the product RKHS unit ball `rkhsProductBall H d`. -/
theorem kernelSteinDiscrepancy_cont_le_sqrt_FD {d : ℕ}
    {p q : EuclideanSpace ℝ (Fin d) → ℝ} (hqpos : ∀ x, 0 < q x) (hq1 : (∫ x, q x) = 1)
    (hqdiff : ∀ x, DifferentiableAt ℝ q x)
    (hpL2 : MemLp (contGradVec (Real.log ∘ p)) 2
      (volume.withDensity (fun x ↦ ENNReal.ofReal (q x))))
    (hqL2 : MemLp (contGradVec (Real.log ∘ q)) 2
      (volume.withDensity (fun x ↦ ENNReal.ofReal (q x))))
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H (EuclideanSpace ℝ (Fin d)) ℝ]
    (hk : ∀ x : EuclideanSpace ℝ (Fin d), ‖RKHS.kernel H x x‖ ≤ 1)
    (hHdiff : ∀ (g : H) (x : EuclideanSpace ℝ (Fin d)), DifferentiableAt ℝ g x)
    (hHint : ∀ (g : H) (i : Fin d),
      Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
        q x * fderiv ℝ g x (EuclideanSpace.single i 1))) :
    steinDiscrepancy (volume.withDensity (fun x ↦ ENNReal.ofReal (q x)))
        (rkhsProductBall H d)
        (fun f ↦ langevinSteinOp p (fun x ↦ WithLp.toLp 2 fun i ↦ f i x)) ≤
      √(contFisherDiv p q) := by
  let μq := volume.withDensity (fun x : EuclideanSpace ℝ (Fin d) ↦ ENNReal.ofReal (q x))
  have : IsProbabilityMeasure μq := isProbabilityMeasure_withDensity_of_pos_integral_one hqpos hq1
  refine steinDiscrepancy_le (Real.sqrt_nonneg _) fun f hf ↦ ?_
  let h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun x ↦ WithLp.toLp 2 fun i ↦ f i x
  have hmeas : ∀ i : Fin d, Measurable (fun x ↦ f i x) := fun i ↦
    (Differentiable.continuous fun x ↦ hHdiff (f i) x).measurable
  have hL2 := rkhs_unit_ball_subset_L2 (μ := μq) hk hf hmeas
  have hhdiff : ∀ x, DifferentiableAt ℝ h x := fun x ↦ by
    have hpi : DifferentiableAt ℝ (fun y i ↦ f i y) x :=
      differentiableAt_pi.mpr fun i ↦ hHdiff (f i) x
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm.differentiableAt.comp x hpi
  have hhdiv : ∀ i : Fin d,
      Integrable (fun x ↦ q x * fderiv ℝ (fun y ↦ h y i) x (EuclideanSpace.single i 1)) :=
    fun i ↦ hHint (f i) i
  have hint_eq := (integral_langevinSteinOp_eq hqpos hq1 hqdiff hpL2 hqL2 hL2.1 hhdiff hhdiv).2
  let u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun x ↦ contGradVec (Real.log ∘ p) x - contGradVec (Real.log ∘ q) x
  have huL2 : MemLp u 2 μq := hpL2.sub hqL2
  have hin_norm : Integrable (fun x ↦ ‖u x‖ * ‖h x‖) μq :=
    huL2.norm.integrable_mul hL2.1.norm
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq huL2.norm hL2.1.norm
  have hle_cs : |∫ x, langevinSteinOp p h x ∂μq| ≤ ∫ x, ‖u x‖ * ‖h x‖ ∂μq := by
    rw [hint_eq]
    calc |∫ x, ⟪u x, h x⟫_ℝ ∂μq|
        ≤ ∫ x, |⟪u x, h x⟫_ℝ| ∂μq := abs_integral_le_integral_abs
      _ ≤ ∫ x, ‖u x‖ * ‖h x‖ ∂μq := by
          refine integral_mono ?_ hin_norm fun x ↦ abs_real_inner_le_norm (u x) (h x)
          exact hin_norm.mono'
            (continuous_abs.comp_aestronglyMeasurable
              (huL2.aestronglyMeasurable.inner hL2.1.aestronglyMeasurable))
            (Filter.Eventually.of_forall fun x ↦ by
              rw [Real.norm_eq_abs, abs_abs]
              exact abs_real_inner_le_norm (u x) (h x))
  have hsq : |∫ x, langevinSteinOp p h x ∂μq| ^ 2 ≤
      contFisherDiv p q * ∫ x, ‖h x‖ ^ 2 ∂μq := by
    calc |∫ x, langevinSteinOp p h x ∂μq| ^ 2
        ≤ (∫ x, ‖u x‖ * ‖h x‖ ∂μq) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hle_cs 2
      _ ≤ (∫ x, ‖u x‖ ^ 2 ∂μq) * ∫ x, ‖h x‖ ^ 2 ∂μq := hcs
      _ = contFisherDiv p q * ∫ x, ‖h x‖ ^ 2 ∂μq := rfl
  have hsqrt : |∫ x, langevinSteinOp p h x ∂μq| ≤
      √(contFisherDiv p q) * √(∫ x, ‖h x‖ ^ 2 ∂μq) := by
    have hs := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq (abs_nonneg _), Real.sqrt_mul (contFisherDiv_nonneg p q)] at hs
    exact hs
  calc |∫ x, langevinSteinOp p h x ∂μq|
      ≤ √(contFisherDiv p q) * √(∫ x, ‖h x‖ ^ 2 ∂μq) := hsqrt
    _ ≤ √(contFisherDiv p q) * √1 :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hL2.2) (Real.sqrt_nonneg _)
    _ = √(contFisherDiv p q) := by simp

end ContinuousLangevin

end Papers.arxiv_2206_08420
