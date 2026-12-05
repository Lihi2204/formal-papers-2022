module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chen Dun, Mirian Hipolito, Chris Jermaine,
   Dimitrios Dimitriadis, Anastasios Kyrillidis, "Efficient and Light-Weight Federated Learning
   via Asynchronous Distributed Dropout", arXiv:2210.16105 (v1),
   https://arxiv.org/abs/2210.16105. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_16105.HoeffdingStability

import PaperLib.Analysis.Matrix.RayleighBound
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Good Initialization Event and Joint Width Convergence (`AsyncDrop`)

This module formalizes the random initialization good-event predicate `GoodInitCond`, proves its
high-probability lower bound combining Lemmas D.1–D.5 and Laurent–Massart per-row concentration,
and establishes the joint initialization-and-trajectory convergence theorem over $(\mathbf{W}_0,
\mathbf{a}, \{\mathbf{M}_t\}_{t<T})$ in Lean with standard Lean axioms.

## Main declarations

* `Papers.arxiv_2210_16105.GoodInitCond`: combined good-initialization predicate bundling fixed
  second-layer weights, activation-flip sparsity, uniform ball NTK lower bound, Frobenius norm,
  patched inner-product bound, per-filter squared norm bound $B_{\mathrm{row}}$, and initial MSE
  bound $M_{0,\mathrm{ub}}$.
* `Papers.arxiv_2210_16105.prob_goodInitCond_ge`: explicit high-probability lower bound on
  `GoodInitCond` over `(weightInitMeasure m d κ).prod (secondLayerInitMeasure m p)`.
* `Papers.arxiv_2210_16105.asyncDrop_convergence_of_goodInitCond`: Theorem 4.1 / D.1
  convergence bound directly from `GoodInitCond` and radius condition
  $R \le \kappa \lambda_0 / (144 n \sqrt{n})$.
* `Papers.arxiv_2210_16105.prob_joint_init_and_traj_convergence_of_width`: joint
  high-probability initialization-and-trajectory convergence theorem on the product probability
  space over $(\mathbf{W}_0, \mathbf{a}, \{\mathbf{M}_t\}_{t<T})$.

## Source correspondence

* Section 4 (`AsyncDrop.tex`, lines 407–428) and Appendix D (`AsyncDrop.tex`, lines 1055–1071):
  Theorem 4.1 / D.1 combined with Appendices D.1–D.6 width thresholds.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set WithLp Finset TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace BigOperators unitInterval

namespace Papers.arxiv_2210_16105

noncomputable section

/-- Good random initialization predicate combining fixed Rademacher second-layer weights,
uniform activation-flip sparsity, uniform NTK lower bound inside the $R$-ball, Frobenius norm
bound, patched inner-product bound, per-filter squared norm bound $B_{\mathrm{row}}$, and
initial MSE bound $M_{0,\mathrm{ub}}$. -/
def GoodInitCond {n m p d : ℕ} (hn : 0 < n) (ξ : I)
    (X : Fin n → Fin p → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin n))
    (κ R Brow lam0 M₀_ub : ℝ) (W₀ : Fin m → EuclideanSpace ℝ (Fin d))
    (a : Fin m → Fin p → ℝ) : Prop :=
  IsSecondLayerWeight a ∧
    (∀ (i : Fin n) (j : Fin p), ((actFlipSet (X i j) R W₀).card : ℝ) ≤ 3 * (m : ℝ) * κ⁻¹ * R) ∧
    (∀ W : Fin m → EuclideanSpace ℝ (Fin d), (∀ r : Fin m, ‖W r - W₀ r‖ ≤ R) →
      lam0 / 2 ≤ (ntkMatrix_isHermitian a X W).eigenvalues₀
        ⟨n - 1, by rw [Fintype.card_fin]; exact Nat.sub_lt hn Nat.one_pos⟩) ∧
    weightsFrobNorm W₀ ≤ κ * Real.sqrt (2 * m * d) - Real.sqrt m * R ∧
    (∑ r : Fin m, ∑ i : Fin n, ∑ j : Fin p, ⟪X i j, W₀ r⟫ ^ 2 ≤
      2 * m * n * p * κ ^ 2 - m * n * p * R ^ 2) ∧
    (∀ r : Fin m, ‖W₀ r‖ ^ 2 ≤ Brow) ∧
    mseLoss (ξ : ℝ) a X y W₀ ≤ M₀_ub

theorem goodInitCond_iff {n m p d : ℕ} (hn : 0 < n) (ξ : I)
    (X : Fin n → Fin p → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin n))
    (κ R Brow lam0 M₀_ub : ℝ) (W₀ : Fin m → EuclideanSpace ℝ (Fin d))
    (a : Fin m → Fin p → ℝ) :
    GoodInitCond hn ξ X y κ R Brow lam0 M₀_ub W₀ a ↔
      IsSecondLayerWeight a ∧
        (∀ (i : Fin n) (j : Fin p),
          ((actFlipSet (X i j) R W₀).card : ℝ) ≤ 3 * (m : ℝ) * κ⁻¹ * R) ∧
        (∀ W : Fin m → EuclideanSpace ℝ (Fin d), (∀ r : Fin m, ‖W r - W₀ r‖ ≤ R) →
          lam0 / 2 ≤ (ntkMatrix_isHermitian a X W).eigenvalues₀
            ⟨n - 1, by rw [Fintype.card_fin]; exact Nat.sub_lt hn Nat.one_pos⟩) ∧
        weightsFrobNorm W₀ ≤ κ * Real.sqrt (2 * m * d) - Real.sqrt m * R ∧
        (∑ r : Fin m, ∑ i : Fin n, ∑ j : Fin p, ⟪X i j, W₀ r⟫ ^ 2 ≤
          2 * m * n * p * κ ^ 2 - m * n * p * R ^ 2) ∧
        (∀ r : Fin m, ‖W₀ r‖ ^ 2 ≤ Brow) ∧
        mseLoss (ξ : ℝ) a X y W₀ ≤ M₀_ub := Iff.rfl

private lemma measurable_ntkMatrix_entry' {n m p d : ℕ}
    (X : Fin n → Fin p → EuclideanSpace ℝ (Fin d)) (i i' : Fin n) :
    Measurable (fun ω : (Fin m → EuclideanSpace ℝ (Fin d)) × (Fin m → Fin p → ℝ) ↦
      ntkMatrix ω.2 X ω.1 i i') := by
  have heq : (fun ω : (Fin m → EuclideanSpace ℝ (Fin d)) × (Fin m → Fin p → ℝ) ↦
        ntkMatrix ω.2 X ω.1 i i') =
      fun ω ↦ ∑ r : Fin m, ∑ j : Fin p, ∑ j' : Fin p,
        ω.2 r j * ω.2 r j' * ⟪X i j, X i' j'⟫ *
          actInd (X i j) (ω.1 r) * actInd (X i' j') (ω.1 r) := by
    funext ω; exact ntkMatrix_apply ω.2 X ω.1 i i'
  rw [heq]
  refine Finset.measurable_sum Finset.univ fun r _ ↦
    Finset.measurable_sum Finset.univ fun j _ ↦ Finset.measurable_sum Finset.univ fun j' _ ↦ ?_
  have hm_a : ∀ k : Fin p,
      Measurable (fun ω : (Fin m → EuclideanSpace ℝ (Fin d)) × (Fin m → Fin p → ℝ) ↦
        ω.2 r k) := fun k ↦
    (measurable_pi_apply k).comp ((measurable_pi_apply r).comp measurable_snd)
  have hm_act : ∀ x : EuclideanSpace ℝ (Fin d),
      Measurable (fun ω : (Fin m → EuclideanSpace ℝ (Fin d)) × (Fin m → Fin p → ℝ) ↦
        actInd x (ω.1 r)) := fun x ↦ by
    simp only [actInd_def]
    exact Measurable.ite
      (measurableSet_le measurable_const ((Continuous.inner continuous_const
        continuous_id).measurable.comp ((measurable_pi_apply r).comp measurable_fst)))
      measurable_const measurable_const
  exact ((((hm_a j).mul (hm_a j')).mul_const _).mul (hm_act (X i j))).mul (hm_act (X i' j'))

private lemma integrable_mseLoss_init {n m p d : ℕ} (ξ κ : ℝ)
    (X : Fin n → Fin p → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun ω : (Fin m → EuclideanSpace ℝ (Fin d)) × (Fin m → Fin p → ℝ) ↦
        mseLoss ξ ω.2 X y ω.1)
      ((weightInitMeasure m d κ).prod (secondLayerInitMeasure m p)) := by
  set μW := weightInitMeasure m d κ
  set μa := secondLayerInitMeasure m p
  have heq : (fun ω : (Fin m → EuclideanSpace ℝ (Fin d)) × (Fin m → Fin p → ℝ) ↦
        mseLoss ξ ω.2 X y ω.1) =
      fun ω ↦ ∑ i : Fin n, (predVec ξ ω.2 X ω.1 i - y i) ^ 2 := by
    funext ω; exact mseLoss_eq_sum_sq ξ ω.2 X y ω.1
  rw [heq]
  refine integrable_finsetSum Finset.univ fun i _ ↦ ?_
  have hcont_i : Continuous (fun ω : (Fin m → EuclideanSpace ℝ (Fin d)) × (Fin m → Fin p → ℝ) ↦
      (predVec ξ ω.2 X ω.1 i - y i) ^ 2) := by
    simp only [predVec_apply, scaledCnnOutput_def, cnnOutput_def, relu_def]
    refine ((continuous_const.mul (continuous_finsetSum Finset.univ fun r _ ↦
      continuous_finsetSum Finset.univ fun j _ ↦ ?_)).sub continuous_const).pow 2
    have ha_rj : Continuous (fun ω : (Fin m → EuclideanSpace ℝ (Fin d)) × (Fin m → Fin p → ℝ) ↦
        ω.2 r j) :=
      (continuous_apply j : Continuous fun f : Fin p → ℝ ↦ f j).comp
        ((continuous_apply r : Continuous fun g : Fin m → Fin p → ℝ ↦ g r).comp continuous_snd)
    have hact : Continuous (fun ω : (Fin m → EuclideanSpace ℝ (Fin d)) × (Fin m → Fin p → ℝ) ↦
        max ⟪X i j, ω.1 r⟫ 0) :=
      (Continuous.inner continuous_const ((continuous_apply r).comp continuous_fst)).max
        continuous_const
    exact ha_rj.mul hact
  set ccoef : ℝ := 2 * (ξ ^ 2 * (m * p : ℝ) * ((p : ℝ) ^ 2 * m)⁻¹)
  have hdom_sq : ∀ (r : Fin m) (j : Fin p), Integrable
      (fun ω : (Fin m → EuclideanSpace ℝ (Fin d)) × (Fin m → Fin p → ℝ) ↦
        ccoef * ⟪X i j, ω.1 r⟫ ^ 2) (μW.prod μa) := fun r j ↦ by
    have hfilter_int : Integrable (fun w₀ : EuclideanSpace ℝ (Fin d) ↦ ⟪X i j, w₀⟫ ^ 2)
        (filterInitMeasure d κ) :=
      (hasLaw_inner_filterInitMeasure κ (X i j)).integrable_comp (f := fun t : ℝ ↦ t ^ 2)
        (memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top).integrable_sq
    exact ((integrable_eval_weightInitMeasure κ r hfilter_int).comp_fst μa).const_mul ccoef
  have hdom_sum : Integrable (fun ω : (Fin m → EuclideanSpace ℝ (Fin d)) × (Fin m → Fin p → ℝ) ↦
      (∑ r : Fin m, ∑ j : Fin p, ccoef * ⟪X i j, ω.1 r⟫ ^ 2) + 2 * (y i) ^ 2) (μW.prod μa) :=
    (integrable_finsetSum Finset.univ fun r _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hdom_sq r j).add (integrable_const _)
  refine hdom_sum.mono hcont_i.aestronglyMeasurable ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae
    (ae_isSecondLayerWeight_secondLayerInitMeasure m p)] with ω hω
  rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (add_nonneg
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity))]
  have hpred : (predVec ξ ω.2 X ω.1 i) ^ 2 ≤ ∑ r : Fin m, ∑ j : Fin p,
      (ξ ^ 2 * (m * p : ℝ) * ((p : ℝ) ^ 2 * m)⁻¹) * ⟪X i j, ω.1 r⟫ ^ 2 := by
    have hsq_u : (predVec ξ ω.2 X ω.1 i) ^ 2 =
        ξ ^ 2 * (∑ q : Fin m × Fin p, ω.2 q.1 q.2 * relu ⟪X i q.2, ω.1 q.1⟫) ^ 2 := by
      simp [predVec_apply, scaledCnnOutput_def, cnnOutput_def, Fintype.sum_prod_type, mul_pow]
    have hcs : (∑ q : Fin m × Fin p, ω.2 q.1 q.2 * relu ⟪X i q.2, ω.1 q.1⟫) ^ 2 ≤
        ((Finset.univ : Finset (Fin m × Fin p)).card : ℝ) *
          ∑ q : Fin m × Fin p, (ω.2 q.1 q.2 * relu ⟪X i q.2, ω.1 q.1⟫) ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    rw [hsq_u]
    calc
      ξ ^ 2 * (∑ q : Fin m × Fin p, ω.2 q.1 q.2 * relu ⟪X i q.2, ω.1 q.1⟫) ^ 2
        ≤ ξ ^ 2 * ((m * p : ℝ) *
            ∑ q : Fin m × Fin p, (ω.2 q.1 q.2 * relu ⟪X i q.2, ω.1 q.1⟫) ^ 2) := by
            gcongr; simpa [Fintype.card_prod] using hcs
      _ = ∑ q : Fin m × Fin p,
            ξ ^ 2 * (m * p : ℝ) * ((ω.2 q.1 q.2) ^ 2 * (relu ⟪X i q.2, ω.1 q.1⟫) ^ 2) := by
            rw [Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ ∑ q : Fin m × Fin p,
            ξ ^ 2 * (m * p : ℝ) * (((p : ℝ) ^ 2 * m)⁻¹ * ⟪X i q.2, ω.1 q.1⟫ ^ 2) := by
            refine Finset.sum_le_sum fun q _ ↦ ?_
            rw [hω.sq_eq q.1 q.2, one_div]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (relu_sq_le_sq _) (inv_nonneg.mpr (by positivity)))
              (by positivity)
      _ = ∑ r : Fin m, ∑ j : Fin p,
            (ξ ^ 2 * (m * p : ℝ) * ((p : ℝ) ^ 2 * m)⁻¹) * ⟪X i j, ω.1 r⟫ ^ 2 := by
            rw [Fintype.sum_prod_type]
            exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have h2sq : (predVec ξ ω.2 X ω.1 i - y i) ^ 2 ≤
      2 * (predVec ξ ω.2 X ω.1 i) ^ 2 + 2 * (y i) ^ 2 := by
    nlinarith [sq_nonneg (predVec ξ ω.2 X ω.1 i + y i)]
  have h2sum : 2 * ∑ r : Fin m, ∑ j : Fin p,
        (ξ ^ 2 * (m * p : ℝ) * ((p : ℝ) ^ 2 * m)⁻¹) * ⟪X i j, ω.1 r⟫ ^ 2 =
      ∑ r : Fin m, ∑ j : Fin p, ccoef * ⟪X i j, ω.1 r⟫ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by dsimp [ccoef]; ring
  linarith [hpred, h2sq, h2sum]

private lemma measurable_asyncDropFreshTrajectory_joint {n S m p d T : ℕ} (η : ℝ)
    (X : Fin n → Fin p → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin n))
    (δ : ℕ → ℕ) (t : ℕ) :
    Measurable (fun q : ((Fin m → EuclideanSpace ℝ (Fin d)) × (Fin m → Fin p → ℝ)) ×
        (Fin T → Fin S → Fin m → ℝ) ↦
      asyncDropFreshTrajectory η q.1.2 X y q.1.1 (extendMasks q.2) δ t) := by
  let Ω := ((Fin m → EuclideanSpace ℝ (Fin d)) × (Fin m → Fin p → ℝ)) ×
    (Fin T → Fin S → Fin m → ℝ)
  induction t using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero =>
        simp only [asyncDropFreshTrajectory_zero]
        exact measurable_fst.comp measurable_fst
    | succ u =>
        simp only [asyncDropFreshTrajectory_succ_min]
        refine measurable_pi_iff.mpr fun r ↦ ?_
        have hm_c : Measurable (fun q : Ω ↦
            asyncDropFreshTrajectory η q.1.2 X y q.1.1 (extendMasks q.2) δ u r) :=
          (measurable_pi_apply r).comp (ih u (Nat.lt_succ_self u))
        have hm_M : Measurable (fun q : Ω ↦ extendMasks q.2 u) :=
          (measurable_extendMasks T S m u).comp measurable_snd
        have hm_d : Measurable (fun q : Ω ↦
            asyncDropFreshTrajectory η q.1.2 X y q.1.1 (extendMasks q.2) δ (u - min (δ u) u)) :=
          ih (u - min (δ u) u) (Nat.lt_succ_of_le (Nat.sub_le u _))
        have hm_a : ∀ (r' : Fin m) (j' : Fin p), Measurable (fun q : Ω ↦ q.1.2 r' j') :=
          fun r' j' ↦ (measurable_pi_apply j').comp
            ((measurable_pi_apply r').comp (measurable_snd.comp measurable_fst))
        have hm_g : Measurable (fun q : Ω ↦ aggSurrogateGrad (extendMasks q.2 u) q.1.2 X y
            (asyncDropFreshTrajectory η q.1.2 X y q.1.1 (extendMasks q.2) δ
              (u - min (δ u) u)) r) := by
          simp only [aggSurrogateGrad_def, subnetGrad_def, subnetOutput_def]
          refine (((measurable_filterActiveInd r).comp hm_M).div
            ((measurable_filterNormalizer r).comp hm_M)).smul
              (Finset.measurable_sum Finset.univ fun k _ ↦ ?_)
          refine ((measurable_maskEntry k r).comp hm_M).smul
            (Finset.measurable_sum Finset.univ fun i _ ↦
              Finset.measurable_sum Finset.univ fun j _ ↦ ?_)
          have hm_sub : Measurable (fun q : Ω ↦ ∑ r' : Fin m, ∑ j' : Fin p,
              extendMasks q.2 u k r' * q.1.2 r' j' * relu ⟪X i j',
                asyncDropFreshTrajectory η q.1.2 X y q.1.1 (extendMasks q.2) δ
                  (u - min (δ u) u) r'⟫) := by
            refine Finset.measurable_sum Finset.univ fun r' _ ↦
              Finset.measurable_sum Finset.univ fun j' _ ↦ ?_
            have hm_rel : Measurable (fun q : Ω ↦ relu ⟪X i j',
                asyncDropFreshTrajectory η q.1.2 X y q.1.1 (extendMasks q.2) δ
                  (u - min (δ u) u) r'⟫) :=
              ((continuous_id.max continuous_const).comp
                (Continuous.inner continuous_const continuous_id)).measurable.comp
                  ((measurable_pi_apply r').comp hm_d)
            exact (((measurable_maskEntry k r').comp hm_M).mul (hm_a r' j')).mul hm_rel
          have hm_act : Measurable (fun q : Ω ↦ actInd (X i j)
              (asyncDropFreshTrajectory η q.1.2 X y q.1.1 (extendMasks q.2) δ
                (u - min (δ u) u) r)) := by
            simp only [actInd_def]
            exact Measurable.ite (measurableSet_le measurable_const
              ((Continuous.inner continuous_const continuous_id).measurable.comp
                ((measurable_pi_apply r).comp hm_d)))
              measurable_const measurable_const
          exact (((hm_sub.sub_const _).mul (hm_a r j)).mul hm_act).smul_const (X i j)
        exact hm_c.sub (hm_g.const_smul η)

private def goodInitMeas {n m p d : ℕ} (ξ : I)
    (X : Fin n → Fin p → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin n))
    (κ R Brow lam0 M₀_ub : ℝ) :
    Set ((Fin m → EuclideanSpace ℝ (Fin d)) × (Fin m → Fin p → ℝ)) :=
  {ω | IsSecondLayerWeight ω.2 ∧
    (∀ (i : Fin n) (j : Fin p), ((actFlipSet (X i j) R ω.1).card : ℝ) ≤ 3 * (m : ℝ) * κ⁻¹ * R) ∧
    (∀ i i' : Fin n, |ntkMatrix ω.2 X ω.1 i i' - infNtkMatrix X i i'| ≤ lam0 / (4 * n)) ∧
    weightsFrobNorm ω.1 ≤ κ * Real.sqrt (2 * m * d) - Real.sqrt m * R ∧
    (∑ r : Fin m, ∑ i : Fin n, ∑ j : Fin p, ⟪X i j, ω.1 r⟫ ^ 2 ≤
      2 * m * n * p * κ ^ 2 - m * n * p * R ^ 2) ∧
    (∀ r : Fin m, ‖ω.1 r‖ ^ 2 ≤ Brow) ∧
    mseLoss (ξ : ℝ) ω.2 X y ω.1 ≤ M₀_ub}

private lemma measurableSet_goodInitMeas {n m p d : ℕ} (ξ : I)
    (X : Fin n → Fin p → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin n))
    (κ R Brow lam0 M₀_ub : ℝ) :
    MeasurableSet (goodInitMeas (m := m) ξ X y κ R Brow lam0 M₀_ub) := by
  let Ω := (Fin m → EuclideanSpace ℝ (Fin d)) × (Fin m → Fin p → ℝ)
  have h1 : MeasurableSet {ω : Ω | IsSecondLayerWeight ω.2} := by
    have heq : {ω : Ω | IsSecondLayerWeight ω.2} = ⋂ q : Fin m × Fin p,
        ({ω : Ω | ω.2 q.1 q.2 = 1 / ((p : ℝ) * Real.sqrt m)} ∪
          {ω : Ω | ω.2 q.1 q.2 = -(1 / ((p : ℝ) * Real.sqrt m))}) := by
      ext ω; simp [isSecondLayerWeight_iff, Prod.forall]
    rw [heq]
    exact MeasurableSet.iInter fun q ↦
      ((measurableSet_singleton _).preimage
        ((measurable_pi_apply q.2).comp ((measurable_pi_apply q.1).comp measurable_snd))).union
      ((measurableSet_singleton _).preimage
        ((measurable_pi_apply q.2).comp ((measurable_pi_apply q.1).comp measurable_snd)))
  have h2 : MeasurableSet {ω : Ω | ∀ (i : Fin n) (j : Fin p),
      ((actFlipSet (X i j) R ω.1).card : ℝ) ≤ 3 * (m : ℝ) * κ⁻¹ * R} := by
    have heq : {ω : Ω | ∀ (i : Fin n) (j : Fin p),
          ((actFlipSet (X i j) R ω.1).card : ℝ) ≤ 3 * (m : ℝ) * κ⁻¹ * R} =
        ⋂ q : Fin n × Fin p, {ω : Ω |
          ((actFlipSet (X q.1 q.2) R ω.1).card : ℝ) ≤ 3 * (m : ℝ) * κ⁻¹ * R} := by
      ext ω; simp [Prod.forall]
    rw [heq]
    refine MeasurableSet.iInter fun q ↦ ?_
    have hfun : (fun ω : Ω ↦ ((actFlipSet (X q.1 q.2) R ω.1).card : ℝ)) =
        fun ω ↦ ∑ r : Fin m, ({w₀ | actChangeEvent (X q.1 q.2) R w₀}.indicator
          (fun _ ↦ (1 : ℝ)) (ω.1 r)) := by
      funext ω
      rw [card_actFlipSet_cast]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      by_cases h : actChangeEvent (X q.1 q.2) R (ω.1 r) <;> simp [h]
    have hm_fun : Measurable (fun ω : Ω ↦ ((actFlipSet (X q.1 q.2) R ω.1).card : ℝ)) := by
      rw [hfun]
      exact Finset.measurable_sum Finset.univ fun r _ ↦
        ((measurable_indicator_const_iff 1).mpr
          (measurableSet_actChangeEvent (X q.1 q.2) R)).comp
            ((measurable_pi_apply r).comp measurable_fst)
    exact measurableSet_le hm_fun measurable_const
  have h3 : MeasurableSet {ω : Ω | ∀ i i' : Fin n,
      |ntkMatrix ω.2 X ω.1 i i' - infNtkMatrix X i i'| ≤ lam0 / (4 * n)} := by
    have heq : {ω : Ω | ∀ i i' : Fin n,
          |ntkMatrix ω.2 X ω.1 i i' - infNtkMatrix X i i'| ≤ lam0 / (4 * n)} =
        ⋂ q : Fin n × Fin n, {ω : Ω |
          |ntkMatrix ω.2 X ω.1 q.1 q.2 - infNtkMatrix X q.1 q.2| ≤ lam0 / (4 * n)} := by
      ext ω; simp
    rw [heq]
    exact MeasurableSet.iInter fun q ↦ measurableSet_le
      (continuous_abs.measurable.comp ((measurable_ntkMatrix_entry' X q.1 q.2).sub_const _))
      measurable_const
  have h4 : MeasurableSet {ω : Ω |
      weightsFrobNorm ω.1 ≤ κ * Real.sqrt (2 * m * d) - Real.sqrt m * R} := by
    have hm_f : Measurable (fun ω : Ω ↦ weightsFrobNorm ω.1) := by
      have heq : (fun ω : Ω ↦ weightsFrobNorm ω.1) =
          fun ω ↦ Real.sqrt (∑ r : Fin m, ‖ω.1 r‖ ^ 2) := funext fun ω ↦ weightsFrobNorm_def ω.1
      rw [heq]
      exact (Finset.measurable_sum Finset.univ fun r _ ↦
        (continuous_norm.measurable.comp
          ((measurable_pi_apply r).comp measurable_fst)).pow_const 2).sqrt
    exact measurableSet_le hm_f measurable_const
  have h5 : MeasurableSet {ω : Ω | ∑ r : Fin m, ∑ i : Fin n, ∑ j : Fin p,
      ⟪X i j, ω.1 r⟫ ^ 2 ≤ 2 * m * n * p * κ ^ 2 - m * n * p * R ^ 2} :=
    measurableSet_le (Finset.measurable_sum Finset.univ fun r _ ↦
      Finset.measurable_sum Finset.univ fun i _ ↦ Finset.measurable_sum Finset.univ fun j _ ↦
        (((Continuous.inner continuous_const continuous_id).pow 2).measurable.comp
          ((measurable_pi_apply r).comp measurable_fst))) measurable_const
  have h6 : MeasurableSet {ω : Ω | ∀ r : Fin m, ‖ω.1 r‖ ^ 2 ≤ Brow} := by
    have heq : {ω : Ω | ∀ r : Fin m, ‖ω.1 r‖ ^ 2 ≤ Brow} =
        ⋂ r : Fin m, {ω : Ω | ‖ω.1 r‖ ^ 2 ≤ Brow} := by ext ω; simp
    rw [heq]
    exact MeasurableSet.iInter fun r ↦ measurableSet_le
      ((continuous_norm.measurable.comp
        ((measurable_pi_apply r).comp measurable_fst)).pow_const 2) measurable_const
  have h7 : MeasurableSet {ω : Ω | mseLoss (ξ : ℝ) ω.2 X y ω.1 ≤ M₀_ub} := by
    have heq : (fun ω : Ω ↦ mseLoss (ξ : ℝ) ω.2 X y ω.1) =
        fun ω ↦ ∑ i : Fin n, (predVec (ξ : ℝ) ω.2 X ω.1 i - y i) ^ 2 :=
      funext fun ω ↦ mseLoss_eq_sum_sq _ _ _ _ _
    have hm_mse : Measurable (fun ω : Ω ↦ mseLoss (ξ : ℝ) ω.2 X y ω.1) := by
      rw [heq]
      refine Finset.measurable_sum Finset.univ fun i _ ↦
        (Measurable.sub ?_ measurable_const).pow_const 2
      have hu : (fun ω : Ω ↦ predVec (ξ : ℝ) ω.2 X ω.1 i) = fun ω ↦
          (ξ : ℝ) * ∑ r : Fin m, ∑ j : Fin p, ω.2 r j * relu ⟪X i j, ω.1 r⟫ := by
        funext ω; simp [predVec_apply, scaledCnnOutput_def, cnnOutput_def]
      rw [hu]
      refine (Finset.measurable_sum Finset.univ fun r _ ↦ Finset.measurable_sum Finset.univ
        fun j _ ↦ ?_).const_mul _
      have hm_rj : Measurable (fun ω : Ω ↦ ω.2 r j) :=
        (measurable_pi_apply j).comp ((measurable_pi_apply r).comp measurable_snd)
      have hm_rel : Measurable (fun ω : Ω ↦ relu ⟪X i j, ω.1 r⟫) :=
        ((continuous_id.max continuous_const).comp
          (Continuous.inner continuous_const continuous_id)).measurable.comp
            ((measurable_pi_apply r).comp measurable_fst)
      exact hm_rj.mul hm_rel
    exact measurableSet_le hm_mse measurable_const
  have hfull : goodInitMeas (m := m) ξ X y κ R Brow lam0 M₀_ub =
      {ω : Ω | IsSecondLayerWeight ω.2} ∩
      {ω : Ω | ∀ (i : Fin n) (j : Fin p),
        ((actFlipSet (X i j) R ω.1).card : ℝ) ≤ 3 * (m : ℝ) * κ⁻¹ * R} ∩
      {ω : Ω | ∀ i i' : Fin n,
        |ntkMatrix ω.2 X ω.1 i i' - infNtkMatrix X i i'| ≤ lam0 / (4 * n)} ∩
      {ω : Ω | weightsFrobNorm ω.1 ≤ κ * Real.sqrt (2 * m * d) - Real.sqrt m * R} ∩
      {ω : Ω | ∑ r : Fin m, ∑ i : Fin n, ∑ j : Fin p, ⟪X i j, ω.1 r⟫ ^ 2 ≤
        2 * m * n * p * κ ^ 2 - m * n * p * R ^ 2} ∩
      {ω : Ω | ∀ r : Fin m, ‖ω.1 r‖ ^ 2 ≤ Brow} ∩
      {ω : Ω | mseLoss (ξ : ℝ) ω.2 X y ω.1 ≤ M₀_ub} := by
    ext ω; simp only [goodInitMeas, Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto
  rw [hfull]
  exact (((((h1.inter h2).inter h3).inter h4).inter h5).inter h6).inter h7

private lemma goodInitMeas_subset_goodInitCond {n m p d : ℕ} (hn : 0 < n) (hm : 0 < m)
    (ξ : I) (X : Fin n → Fin p → EuclideanSpace ℝ (Fin d))
    (hX : ∀ (i : Fin n) (j : Fin p), ‖X i j‖ ≤ 1) (y : EuclideanSpace ℝ (Fin n))
    {κ R Brow lam0 M₀_ub : ℝ} (hκ : 0 < κ) (hlam0 : 0 < lam0)
    (hinf : lam0 ≤ (infNtkMatrix_isHermitian X).eigenvalues₀
      ⟨n - 1, by rw [Fintype.card_fin]; exact Nat.sub_lt hn Nat.one_pos⟩)
    (hR_ub : R ≤ κ * lam0 / (24 * n)) :
    goodInitMeas (m := m) ξ X y κ R Brow lam0 M₀_ub ⊆
      {ω | GoodInitCond hn ξ X y κ R Brow lam0 M₀_ub ω.1 ω.2} := by
  intro ω hω
  rcases hω with ⟨h1, h2, h3, h4, h5, h6, h7⟩
  refine ⟨h1, h2, fun W hW ↦ ?_, h4, h5, h6, h7⟩
  set k : Fin (Fintype.card (Fin n)) :=
    ⟨n - 1, by rw [Fintype.card_fin]; exact Nat.sub_lt hn Nat.one_pos⟩
  have hweyl1 := (ntkMatrix_isHermitian ω.2 X ω.1).abs_eigenvalues₀_sub_le_of_entry_le
    (infNtkMatrix_isHermitian X) (ε := lam0 / (4 * n))
    (fun i i' ↦ by simpa [Real.norm_eq_abs] using h3 i i') k
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hcard_eps : (Fintype.card (Fin n) : ℝ) * (lam0 / (4 * n)) = lam0 / 4 := by
    rw [Fintype.card_fin]; field_simp [hn_ne]
  rw [hcard_eps] at hweyl1
  have hlam_init : 3 * lam0 / 4 ≤ (ntkMatrix_isHermitian ω.2 X ω.1).eigenvalues₀ k := by
    have hsub1 := (abs_le.mp hweyl1).1
    have hinf' : lam0 ≤ (infNtkMatrix_isHermitian X).eigenvalues₀ k := hinf
    linarith only [hsub1, hinf']
  have hent_W : ∀ i i' : Fin n,
      |ntkMatrix ω.2 X W i i' - ntkMatrix ω.2 X ω.1 i i'| ≤ lam0 / (4 * n) := by
    intro i i'
    have hR0 : 0 ≤ R := (norm_nonneg (W ⟨0, hm⟩ - ω.1 ⟨0, hm⟩)).trans (hW ⟨0, hm⟩)
    have hB0 : 0 ≤ 3 * (m : ℝ) * κ⁻¹ * R := by positivity
    have hdiff := abs_ntkMatrix_sub_le_of_forall_card_actFlipSet_le h1 hX hB0 hW h2 i i'
    have h6' : 2 * (3 * (m : ℝ) * κ⁻¹ * R / m) = 6 * κ⁻¹ * R := by
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
      field_simp [hm_ne]; ring
    have hR_le : 6 * κ⁻¹ * R ≤ lam0 / (4 * n) := by
      have hmul := mul_le_mul_of_nonneg_left hR_ub (show 0 ≤ 6 * κ⁻¹ by positivity)
      have hcalc : 6 * κ⁻¹ * (κ * lam0 / (24 * n)) = lam0 / (4 * n) := by
        field_simp [hκ.ne', hn_ne]; norm_num
      linarith only [hmul, hcalc]
    linarith only [hdiff, h6', hR_le]
  have hweyl2 := (ntkMatrix_isHermitian ω.2 X W).abs_eigenvalues₀_sub_le_of_entry_le
    (ntkMatrix_isHermitian ω.2 X ω.1) (ε := lam0 / (4 * n))
    (fun i i' ↦ by simpa [Real.norm_eq_abs] using hent_W i i') k
  rw [hcard_eps] at hweyl2
  have hsub2 := (abs_le.mp hweyl2).1
  have hge : lam0 / 2 ≤ (ntkMatrix_isHermitian ω.2 X W).eigenvalues₀ k := by
    linarith only [hsub2, hlam_init]
  simpa [k] using hge

private lemma prob_goodInitMeas_ge {n m p d : ℕ} (hn : 0 < n) (hm : 0 < m) (hp : 0 < p)
    (ξ : I) (hξ : 0 < (ξ : ℝ)) {C : ℝ}
    (X : Fin n → Fin p → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin n))
    (hX : PatchedTrainingDataAssump C X y)
    {κ R lam0 t_lm δ_init : ℝ} (hκ : 0 < κ) (hR₀ : 0 ≤ R)
    (hR_mat : R ≤ κ * Real.sqrt ((d : ℝ) / 32)) (hR_inner : R ≤ κ / Real.sqrt 2)
    (hlam0 : 0 < lam0) (ht_lm : 0 ≤ t_lm) (hδ_init : 0 < δ_init) :
    1 - (Real.exp (-((m : ℝ) * d / 32)) + (n * p : ℝ) * Real.exp (-((m : ℝ) / 32)) +
        (m : ℝ) * Real.exp (-t_lm) + (n * p : ℝ) * Real.exp (-(m : ℝ) * κ⁻¹ * R) +
        2 * (n : ℝ) ^ 2 * Real.exp (-(m : ℝ) * (lam0 / (4 * n)) ^ 2 / 2) + δ_init) ≤
      ((weightInitMeasure m d κ).prod (secondLayerInitMeasure m p)).real
        (goodInitMeas (m := m) ξ X y κ R (2 * κ ^ 2 * (d + 2 * t_lm)) lam0
          (((ξ : ℝ) ^ 2 * κ ^ 2 / (2 * p) + C ^ 2) * n / δ_init)) := by
  set μW := weightInitMeasure m d κ
  set μa := secondLayerInitMeasure m p
  set P := μW.prod μa
  set Brow := 2 * κ ^ 2 * (d + 2 * t_lm)
  set M₀_ub := ((ξ : ℝ) ^ 2 * κ ^ 2 / (2 * p) + C ^ 2) * n / δ_init
  let Ω := (Fin m → EuclideanSpace ℝ (Fin d)) × (Fin m → Fin p → ℝ)
  let B1 : Set Ω := {ω | ¬ IsSecondLayerWeight ω.2}
  let B2 : Set Ω := {ω | ¬ ∀ (i : Fin n) (j : Fin p),
    ((actFlipSet (X i j) R ω.1).card : ℝ) ≤ 3 * (m : ℝ) * κ⁻¹ * R}
  let B3 : Set Ω := {ω | ¬ ∀ i i' : Fin n,
    |ntkMatrix ω.2 X ω.1 i i' - infNtkMatrix X i i'| ≤ lam0 / (4 * n)}
  let B4 : Set Ω := {ω | ¬ weightsFrobNorm ω.1 ≤ κ * Real.sqrt (2 * m * d) - Real.sqrt m * R}
  let B5 : Set Ω := {ω | ¬ ∑ r : Fin m, ∑ i : Fin n, ∑ j : Fin p, ⟪X i j, ω.1 r⟫ ^ 2 ≤
    2 * m * n * p * κ ^ 2 - m * n * p * R ^ 2}
  let B6 : Set Ω := {ω | ¬ ∀ r : Fin m, ‖ω.1 r‖ ^ 2 ≤ Brow}
  let B7 : Set Ω := {ω | M₀_ub < mseLoss (ξ : ℝ) ω.2 X y ω.1}
  have hB1 : P.real B1 = 0 := by
    rw [measureReal_eq_zero_iff]
    exact ae_iff.mp (Measure.quasiMeasurePreserving_snd.ae
      (ae_isSecondLayerWeight_secondLayerInitMeasure m p))
  have hproj : ∀ (S_W : Set (Fin m → EuclideanSpace ℝ (Fin d))),
      P.real (S_W ×ˢ Set.univ) = μW.real S_W := fun S_W ↦ by
    have h1 : P (S_W ×ˢ Set.univ) = μW S_W := by
      rw [Measure.prod_prod, measure_univ, mul_one]
    simp [Measure.real, h1]
  have hB4 : P.real B4 ≤ Real.exp (-((m : ℝ) * d / 32)) := by
    have hlb := prob_weightsFrobNorm_le (m := m) (d := d) hκ.le hR₀ hR_mat
    have hm_gt : MeasurableSet {W₀ : Fin m → EuclideanSpace ℝ (Fin d) |
        κ * Real.sqrt (2 * m * d) - Real.sqrt m * R < weightsFrobNorm W₀} := by
      have hm_f : Measurable (weightsFrobNorm (m := m) (d := d)) := by
        have heq : (weightsFrobNorm (m := m) (d := d)) =
            fun W₀ ↦ Real.sqrt (∑ r : Fin m, ‖W₀ r‖ ^ 2) := funext weightsFrobNorm_def
        rw [heq]
        exact (Finset.measurable_sum Finset.univ fun r _ ↦
          ((continuous_apply r).norm.pow 2).measurable).sqrt
      exact measurableSet_lt measurable_const hm_f
    have hcompl_eq : {W₀ : Fin m → EuclideanSpace ℝ (Fin d) |
          weightsFrobNorm W₀ ≤ κ * Real.sqrt (2 * m * d) - Real.sqrt m * R} =
        {W₀ | κ * Real.sqrt (2 * m * d) - Real.sqrt m * R < weightsFrobNorm W₀}ᶜ := by
      ext W₀; simp
    rw [hcompl_eq, probReal_compl_eq_one_sub hm_gt] at hlb
    have hB4_eq : B4 = {W₀ : Fin m → EuclideanSpace ℝ (Fin d) |
        κ * Real.sqrt (2 * m * d) - Real.sqrt m * R < weightsFrobNorm W₀} ×ˢ Set.univ := by
      ext ω; dsimp only [B4]; rw [Set.mem_prod]
      simp only [Set.mem_ofPred_eq, Set.mem_univ, and_true, not_le]
    rw [hB4_eq, hproj]
    linarith only [hlb]
  have hB5 : P.real B5 ≤ (n * p : ℝ) * Real.exp (-((m : ℝ) / 32)) := by
    have hlb := prob_forall_sum_sq_inner_patched_le (m := m) X hX.patch_norm_le_one hκ hR₀ hR_inner
    have hm_gt : MeasurableSet {W₀ : Fin m → EuclideanSpace ℝ (Fin d) |
        2 * m * n * p * κ ^ 2 - m * n * p * R ^ 2 <
          ∑ r : Fin m, ∑ i : Fin n, ∑ j : Fin p, ⟪X i j, W₀ r⟫ ^ 2} :=
      measurableSet_lt measurable_const (Finset.measurable_sum Finset.univ fun r _ ↦
        Finset.measurable_sum Finset.univ fun i _ ↦ Finset.measurable_sum Finset.univ fun j _ ↦
          (((Continuous.inner continuous_const continuous_id).pow 2).measurable.comp
            (measurable_pi_apply r)))
    have hcompl_eq : {W₀ : Fin m → EuclideanSpace ℝ (Fin d) |
          ∑ r : Fin m, ∑ i : Fin n, ∑ j : Fin p, ⟪X i j, W₀ r⟫ ^ 2 ≤
            2 * m * n * p * κ ^ 2 - m * n * p * R ^ 2} =
        {W₀ | 2 * m * n * p * κ ^ 2 - m * n * p * R ^ 2 <
          ∑ r : Fin m, ∑ i : Fin n, ∑ j : Fin p, ⟪X i j, W₀ r⟫ ^ 2}ᶜ := by
      ext W₀; simp
    rw [hcompl_eq, probReal_compl_eq_one_sub hm_gt] at hlb
    have hB5_eq : B5 = {W₀ : Fin m → EuclideanSpace ℝ (Fin d) |
        2 * m * n * p * κ ^ 2 - m * n * p * R ^ 2 <
          ∑ r : Fin m, ∑ i : Fin n, ∑ j : Fin p, ⟪X i j, W₀ r⟫ ^ 2} ×ˢ Set.univ := by
      ext ω; dsimp only [B5]; rw [Set.mem_prod]
      simp only [Set.mem_ofPred_eq, Set.mem_univ, and_true, not_le]
    rw [hB5_eq, hproj]
    linarith only [hlb]
  have hB6 : P.real B6 ≤ (m : ℝ) * Real.exp (-t_lm) := by
    have hlb := prob_forall_norm_sq_filter_le (m := m) (d := d) hκ ht_lm
    have hm_gt : MeasurableSet {W₀ : Fin m → EuclideanSpace ℝ (Fin d) |
        ¬ ∀ r : Fin m, ‖W₀ r‖ ^ 2 ≤ Brow} := by
      have heq : {W₀ : Fin m → EuclideanSpace ℝ (Fin d) | ¬ ∀ r : Fin m, ‖W₀ r‖ ^ 2 ≤ Brow} =
          ⋃ r : Fin m, {W₀ : Fin m → EuclideanSpace ℝ (Fin d) | Brow < ‖W₀ r‖ ^ 2} := by
        ext W₀; simp [Brow]
      rw [heq]
      exact MeasurableSet.iUnion fun r ↦
        measurableSet_lt measurable_const ((continuous_apply r).norm.pow 2).measurable
    have hcompl_eq : {W₀ : Fin m → EuclideanSpace ℝ (Fin d) |
          ∀ r : Fin m, ‖W₀ r‖ ^ 2 ≤ Brow} =
        {W₀ : Fin m → EuclideanSpace ℝ (Fin d) | ¬ ∀ r : Fin m, ‖W₀ r‖ ^ 2 ≤ Brow}ᶜ := by
      ext W₀; simp
    rw [show 2 * κ ^ 2 * (d + 2 * t_lm) = Brow from rfl, hcompl_eq,
      probReal_compl_eq_one_sub hm_gt] at hlb
    have hB6_eq : B6 = {W₀ : Fin m → EuclideanSpace ℝ (Fin d) |
        ¬ ∀ r : Fin m, ‖W₀ r‖ ^ 2 ≤ Brow} ×ˢ Set.univ := by
      ext ω; dsimp only [B6]; rw [Set.mem_prod]
      simp only [Set.mem_ofPred_eq, Set.mem_univ, and_true]
    rw [hB6_eq, hproj]
    linarith only [hlb]
  have hB2 : P.real B2 ≤ (n * p : ℝ) * Real.exp (-(m : ℝ) * κ⁻¹ * R) := by
    have hlb := prob_forall_card_actFlipSet_le (m := m) X hκ hR₀
    have hm_gt : MeasurableSet {W₀ : Fin m → EuclideanSpace ℝ (Fin d) |
        ¬ ∀ (i : Fin n) (j : Fin p),
          ((actFlipSet (X i j) R W₀).card : ℝ) ≤ 3 * (m : ℝ) * κ⁻¹ * R} := by
      have heq : {W₀ : Fin m → EuclideanSpace ℝ (Fin d) | ¬ ∀ (i : Fin n) (j : Fin p),
            ((actFlipSet (X i j) R W₀).card : ℝ) ≤ 3 * (m : ℝ) * κ⁻¹ * R} =
          ⋃ q : Fin n × Fin p, {W₀ |
            3 * (m : ℝ) * κ⁻¹ * R < ((actFlipSet (X q.1 q.2) R W₀).card : ℝ)} := by
        ext W₀; simp
      rw [heq]
      refine MeasurableSet.iUnion fun q ↦ ?_
      have hfun : (fun W₀ : Fin m → EuclideanSpace ℝ (Fin d) ↦
            ((actFlipSet (X q.1 q.2) R W₀).card : ℝ)) =
          fun W₀ ↦ ∑ r : Fin m, ({w₀ | actChangeEvent (X q.1 q.2) R w₀}.indicator
            (fun _ ↦ (1 : ℝ)) (W₀ r)) := by
        funext W₀
        rw [card_actFlipSet_cast]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        by_cases h : actChangeEvent (X q.1 q.2) R (W₀ r) <;> simp [h]
      have hm_fun : Measurable (fun W₀ : Fin m → EuclideanSpace ℝ (Fin d) ↦
          ((actFlipSet (X q.1 q.2) R W₀).card : ℝ)) := by
        rw [hfun]
        exact Finset.measurable_sum Finset.univ fun r _ ↦
          ((measurable_indicator_const_iff 1).mpr
            (measurableSet_actChangeEvent (X q.1 q.2) R)).comp (measurable_pi_apply r)
      exact measurableSet_lt measurable_const hm_fun
    have hcompl_eq : {W₀ : Fin m → EuclideanSpace ℝ (Fin d) | ∀ (i : Fin n) (j : Fin p),
          ((actFlipSet (X i j) R W₀).card : ℝ) ≤ 3 * (m : ℝ) * κ⁻¹ * R} =
        {W₀ | ¬ ∀ (i : Fin n) (j : Fin p),
          ((actFlipSet (X i j) R W₀).card : ℝ) ≤ 3 * (m : ℝ) * κ⁻¹ * R}ᶜ := by
      ext W₀; simp
    rw [hcompl_eq, probReal_compl_eq_one_sub hm_gt] at hlb
    have hB2_eq : B2 = {W₀ : Fin m → EuclideanSpace ℝ (Fin d) |
        ¬ ∀ (i : Fin n) (j : Fin p),
          ((actFlipSet (X i j) R W₀).card : ℝ) ≤ 3 * (m : ℝ) * κ⁻¹ * R} ×ˢ Set.univ := by
      ext ω; dsimp only [B2]; rw [Set.mem_prod]
      simp only [Set.mem_ofPred_eq, Set.mem_univ, and_true]
    rw [hB2_eq, hproj]
    linarith only [hlb]
  have hB3 : P.real B3 ≤ 2 * (n : ℝ) ^ 2 * Real.exp (-(m : ℝ) * (lam0 / (4 * n)) ^ 2 / 2) := by
    have hlb := prob_forall_abs_ntkMatrix_sub_infNtkMatrix_le (p := p) (d := d) hm X
      hX.patch_norm_le_one hκ (by positivity : 0 ≤ lam0 / (4 * n))
    have hm_gt : MeasurableSet B3 := by
      have heq : B3 = ⋃ q : Fin n × Fin n, {ω : Ω |
          lam0 / (4 * n) < |ntkMatrix ω.2 X ω.1 q.1 q.2 - infNtkMatrix X q.1 q.2|} := by
        ext ω; simp [B3]
      rw [heq]
      exact MeasurableSet.iUnion fun q ↦ measurableSet_lt measurable_const
        (continuous_abs.measurable.comp ((measurable_ntkMatrix_entry' X q.1 q.2).sub_const _))
    have hcompl_eq : {ω : Ω | ∀ i i' : Fin n,
          |ntkMatrix ω.2 X ω.1 i i' - infNtkMatrix X i i'| ≤ lam0 / (4 * n)} = B3ᶜ := by
      ext ω; simp [B3]
    rw [hcompl_eq, probReal_compl_eq_one_sub hm_gt] at hlb
    linarith only [hlb]
  have hB7 : P.real B7 ≤ δ_init := by
    have hmse_nn : ∀ᵐ ω ∂P, 0 ≤ mseLoss (ξ : ℝ) ω.2 X y ω.1 :=
      ae_of_all _ fun ω ↦ by rw [mseLoss_def]; positivity
    have hmse_int : Integrable (fun ω : Ω ↦ mseLoss (ξ : ℝ) ω.2 X y ω.1) P :=
      integrable_mseLoss_init (ξ : ℝ) κ X y
    have hmarkov := mul_meas_ge_le_integral_of_nonneg hmse_nn hmse_int M₀_ub
    have hsub : B7 ⊆ {ω : Ω | M₀_ub ≤ mseLoss (ξ : ℝ) ω.2 X y ω.1} :=
      fun _ h ↦ Set.mem_ofPred_eq.mpr (le_of_lt (Set.mem_ofPred_eq.mp h))
    have hlt_le : M₀_ub * P.real B7 ≤ ∫ ω : Ω, mseLoss (ξ : ℝ) ω.2 X y ω.1 ∂P :=
      (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (by positivity)).trans hmarkov
    have hint_le : ∫ ω : Ω, mseLoss (ξ : ℝ) ω.2 X y ω.1 ∂P ≤
        ((ξ : ℝ) ^ 2 * κ ^ 2 / (2 * p) + C ^ 2) * n :=
      integral_mseLoss_init_le (ξ : ℝ) κ C X y hX
    have hM0_pos : 0 < M₀_ub := by
      have hξ2_pos : 0 < (ξ : ℝ) ^ 2 * κ ^ 2 / (2 * p) := by positivity
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
      have hC_nn : 0 ≤ C := hX.C_nonneg
      have hnum_pos : 0 < ((ξ : ℝ) ^ 2 * κ ^ 2 / (2 * p) + C ^ 2) * n := by
        nlinarith only [hξ2_pos, sq_nonneg C, hn_pos]
      exact div_pos hnum_pos hδ_init
    have hle_prod : M₀_ub * P.real B7 ≤ M₀_ub * δ_init := by
      refine hlt_le.trans (hint_le.trans_eq ?_)
      dsimp only [M₀_ub]
      field_simp [hδ_init.ne']
    exact (mul_le_mul_iff_right₀ hM0_pos).mp hle_prod
  have hcompl_eq : (goodInitMeas (m := m) ξ X y κ R Brow lam0 M₀_ub)ᶜ ⊆
      B1 ∪ B2 ∪ B3 ∪ B4 ∪ B5 ∪ B6 ∪ B7 := by
    intro ω hω
    simp only [goodInitMeas, Set.mem_compl_iff, Set.mem_ofPred_eq] at hω
    by_cases h1 : IsSecondLayerWeight ω.2
    · by_cases h2 : ∀ (i : Fin n) (j : Fin p),
          ((actFlipSet (X i j) R ω.1).card : ℝ) ≤ 3 * (m : ℝ) * κ⁻¹ * R
      · by_cases h3 : ∀ i i' : Fin n,
            |ntkMatrix ω.2 X ω.1 i i' - infNtkMatrix X i i'| ≤ lam0 / (4 * n)
        · by_cases h4 : weightsFrobNorm ω.1 ≤ κ * Real.sqrt (2 * m * d) - Real.sqrt m * R
          · by_cases h5 : ∑ r : Fin m, ∑ i : Fin n, ∑ j : Fin p, ⟪X i j, ω.1 r⟫ ^ 2 ≤
                2 * m * n * p * κ ^ 2 - m * n * p * R ^ 2
            · by_cases h6 : ∀ r : Fin m, ‖ω.1 r‖ ^ 2 ≤ Brow
              · have h7 : M₀_ub < mseLoss (ξ : ℝ) ω.2 X y ω.1 :=
                  lt_of_not_ge fun hle ↦ hω ⟨h1, h2, h3, h4, h5, h6, hle⟩
                exact Or.inr (Set.mem_ofPred_eq.mpr h7)
              · exact Or.inl (Or.inr (Set.mem_ofPred_eq.mpr h6))
            · exact Or.inl (Or.inl (Or.inr (Set.mem_ofPred_eq.mpr h5)))
          · exact Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_ofPred_eq.mpr h4))))
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_ofPred_eq.mpr h3)))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_ofPred_eq.mpr h2))))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Set.mem_ofPred_eq.mpr h1))))))
  have hm_good := measurableSet_goodInitMeas (m := m) ξ X y κ R Brow lam0 M₀_ub
  rw [← compl_compl (goodInitMeas (m := m) ξ X y κ R Brow lam0 M₀_ub),
    probReal_compl_eq_one_sub hm_good.compl]
  have hcompl_le : P.real (goodInitMeas (m := m) ξ X y κ R Brow lam0 M₀_ub)ᶜ ≤
      P.real B1 + P.real B2 + P.real B3 + P.real B4 + P.real B5 + P.real B6 + P.real B7 := by
    refine (measureReal_mono hcompl_eq).trans ?_
    have u6 := measureReal_union_le (μ := P) (B1 ∪ B2 ∪ B3 ∪ B4 ∪ B5 ∪ B6) B7
    have u5 := measureReal_union_le (μ := P) (B1 ∪ B2 ∪ B3 ∪ B4 ∪ B5) B6
    have u4 := measureReal_union_le (μ := P) (B1 ∪ B2 ∪ B3 ∪ B4) B5
    have u3 := measureReal_union_le (μ := P) (B1 ∪ B2 ∪ B3) B4
    have u2 := measureReal_union_le (μ := P) (B1 ∪ B2) B3
    have u1 := measureReal_union_le (μ := P) B1 B2
    linarith only [u1, u2, u3, u4, u5, u6]
  linarith only [hcompl_le, hB1, hB2, hB3, hB4, hB5, hB6, hB7]

/-- High-probability lower bound on `GoodInitCond` over product Gaussian/Rademacher initialization
`((weightInitMeasure m d κ).prod (secondLayerInitMeasure m p))`. -/
theorem prob_goodInitCond_ge {n m p d : ℕ} (hn : 0 < n) (hm : 0 < m) (hp : 0 < p)
    (ξ : I) (hξ : 0 < (ξ : ℝ)) {C : ℝ}
    (X : Fin n → Fin p → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin n))
    (hX : PatchedTrainingDataAssump C X y)
    {κ R lam0 t_lm δ_init : ℝ} (hκ : 0 < κ) (hR₀ : 0 ≤ R)
    (hR_mat : R ≤ κ * Real.sqrt ((d : ℝ) / 32)) (hR_inner : R ≤ κ / Real.sqrt 2)
    (hR_ub : R ≤ κ * lam0 / (24 * n))
    (hlam0 : 0 < lam0)
    (hinf : lam0 ≤ (infNtkMatrix_isHermitian X).eigenvalues₀
      ⟨n - 1, by rw [Fintype.card_fin]; exact Nat.sub_lt hn Nat.one_pos⟩)
    (ht_lm : 0 ≤ t_lm) (hδ_init : 0 < δ_init) :
    1 - (Real.exp (-((m : ℝ) * d / 32)) + (n * p : ℝ) * Real.exp (-((m : ℝ) / 32)) +
        (m : ℝ) * Real.exp (-t_lm) + (n * p : ℝ) * Real.exp (-(m : ℝ) * κ⁻¹ * R) +
        2 * (n : ℝ) ^ 2 * Real.exp (-(m : ℝ) * (lam0 / (4 * n)) ^ 2 / 2) + δ_init) ≤
      ((weightInitMeasure m d κ).prod (secondLayerInitMeasure m p)).real
        {ω | GoodInitCond hn ξ X y κ R (2 * κ ^ 2 * (d + 2 * t_lm)) lam0
          (((ξ : ℝ) ^ 2 * κ ^ 2 / (2 * p) + C ^ 2) * n / δ_init) ω.1 ω.2} :=
  (prob_goodInitMeas_ge hn hm hp ξ hξ X y hX hκ hR₀ hR_mat hR_inner hlam0 ht_lm hδ_init).trans
    (measureReal_mono (goodInitMeas_subset_goodInitCond hn hm ξ X hX.patch_norm_le_one y hκ
      hlam0 hinf hR_ub))

private lemma hflip_bd_of_R_le {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {κ R lam0 : ℝ} (hκ : 0 < κ)
    (hR_ub : R ≤ κ * lam0 / (144 * (n : ℝ) * Real.sqrt n)) :
    6 * (n : ℝ) * Real.sqrt n * ((3 * (m : ℝ) * κ⁻¹ * R) / m) ≤ lam0 / 8 := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hsn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have h1 : 6 * (n : ℝ) * Real.sqrt n * ((3 * (m : ℝ) * κ⁻¹ * R) / m) =
      18 * (n : ℝ) * Real.sqrt n * κ⁻¹ * R := by
    field_simp [hm_ne]
    ring
  have h2 : 18 * (n : ℝ) * Real.sqrt n * κ⁻¹ * (κ * lam0 / (144 * (n : ℝ) * Real.sqrt n)) =
      lam0 / 8 := by
    field_simp [hκ.ne', hn_ne, hsn_pos.ne']
    ring
  rw [h1]
  refine (mul_le_mul_of_nonneg_left hR_ub (by positivity)).trans_eq h2

/-- **Theorem 4.1 / D.1 directly from `GoodInitCond`**: any initialization
`(W₀, a)` satisfying `GoodInitCond` with $R \le \kappa \lambda_0 / (144 n \sqrt{n})$ enjoys the
geometric MSE convergence guarantee of `asyncDrop_convergence_of_goodInit` bounded by
$M_{0,\mathrm{ub}}$. -/
theorem asyncDrop_convergence_of_goodInitCond {n S m p d T E : ℕ} (ξ : I) {η : ℝ}
    (hn : 0 < n) (hm : 0 < m) {C : ℝ}
    {X : Fin n → Fin p → EuclideanSpace ℝ (Fin d)} {y : EuclideanSpace ℝ (Fin n)}
    (hX : PatchedTrainingDataAssump C X y) (δ : ℕ → ℕ)
    {κ R Brow lam0 M₀_ub : ℝ} (hκ : 0 < κ) (hR : 0 ≤ R) (hBrow : 0 ≤ Brow)
    (hη : 0 ≤ η) (hlam0 : 0 < lam0)
    (hinf : lam0 ≤ (infNtkMatrix_isHermitian X).eigenvalues₀
      ⟨n - 1, by rw [Fintype.card_fin]; exact Nat.sub_lt hn Nat.one_pos⟩)
    (hδ : IsBoundedDelaySchedule E δ)
    (hR_ub : R ≤ κ * lam0 / (144 * (n : ℝ) * Real.sqrt n))
    (hstep_eta : 72 * ((E : ℝ) + 1) * (n : ℝ) ^ 2 * η ≤ lam0)
    (hball_eta : η * (2 * (n : ℝ) * κ + (n : ℝ) / Real.sqrt m * C) ≤ R / 2)
    {W₀ : Fin m → EuclideanSpace ℝ (Fin d)} {a : Fin m → Fin p → ℝ}
    (hG : GoodInitCond hn ξ X y κ R Brow lam0 M₀_ub W₀ a)
    {t : ℕ} (ht : t ≤ T) :
    ∫ Ms, (trajBallEvent T S η a X y W₀ δ R t).indicator
        (fun Ms ↦ mseLoss (ξ : ℝ) a X y
          (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ t)) Ms
        ∂(maskSeqMeasure T S m ξ) ≤
      (1 - (ξ : ℝ) * activeProb (ξ : ℝ) S * η * lam0 / 4) ^ t * M₀_ub +
        asyncDropNeighborhood m n d S E (ξ : ℝ) η κ R Brow lam0 := by
  rcases (goodInitCond_iff hn ξ X y κ R Brow lam0 M₀_ub W₀ a).mp hG with
    ⟨ha, hflip, hlam, hfrob0, hinner, hrow, hM₀⟩
  have hB0 : 0 ≤ 3 * (m : ℝ) * κ⁻¹ * R := by positivity
  have hconv := asyncDrop_convergence_of_goodInit (S := S) (T := T) ξ hn hm ha
    hX.patch_norm_le_one hX.C_nonneg hX.label_bound δ hκ.le hR hBrow hB0 hη hlam0 hinf hδ
    (hflip_bd_of_R_le hn hm hκ hR_ub) hstep_eta hball_eta hfrob0 hinner hrow hflip hlam ht
  have hfac0 : 0 ≤ (1 - (ξ : ℝ) * activeProb (ξ : ℝ) S * η * lam0 / 4) ^ t := by
    have hlam0_le : lam0 ≤ 1 := lam0_le_one_of_le_eigenvalues₀ hn hX.patch_norm_le_one hinf
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hnsq1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [hn1]
    have hη_le : η ≤ lam0 / 72 := by
      have h1 : (n : ℝ) ^ 2 * η ≤ ((E : ℝ) + 1) * (n : ℝ) ^ 2 * η := by
        have : 0 ≤ (n : ℝ) ^ 2 * η := by positivity
        nlinarith only [this]
      have h2 : 4 * (n : ℝ) ^ 2 * η ≤ lam0 / 18 := by linarith only [h1, hstep_eta]
      have h3 : 4 * 1 * η ≤ 4 * (n : ℝ) ^ 2 * η :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnsq1 (by norm_num)) hη
      linarith only [h2, h3]
    have hξ0 : 0 ≤ (ξ : ℝ) := ξ.2.1
    have hξ1 : (ξ : ℝ) ≤ 1 := ξ.2.2
    have hθ0 : 0 ≤ activeProb (ξ : ℝ) S := activeProb_nonneg hξ0 hξ1 S
    have hθ1 : activeProb (ξ : ℝ) S ≤ 1 := activeProb_le_one hξ1 S
    have hprod : (ξ : ℝ) * activeProb (ξ : ℝ) S * η * lam0 / 4 ≤ 1 := calc
      (ξ : ℝ) * activeProb (ξ : ℝ) S * η * lam0 / 4 ≤ 1 * 1 * (lam0 / 72) * 1 / 4 := by gcongr
      _ = lam0 / 288 := by ring
      _ ≤ 1 := by linarith only [hlam0_le]
    exact pow_nonneg (sub_nonneg.mpr hprod) t
  exact hconv.trans (add_le_add (mul_le_mul_of_nonneg_left hM₀ hfac0) le_rfl)

private lemma mul_exp_neg_le_of_log_le {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : Real.log (a / b) ≤ c) : a * Real.exp (-c) ≤ b := by
  have hexp : a / b ≤ Real.exp c := (Real.exp_log (div_pos ha hb)) ▸ Real.exp_le_exp.mpr h
  rw [div_le_iff₀ hb] at hexp
  rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)]
  linarith only [hexp]

private lemma prob_goodInitMeas_and_traj_of_width {n S m p d T E : ℕ} (ξ : I) {η C : ℝ}
    (hn : 0 < n) (hm : 0 < m) (hp : 0 < p) (hd : 0 < d) (hS : 0 < S) (hT : 0 < T)
    (hξ : 0 < (ξ : ℝ)) (hη : 0 < η)
    (X : Fin n → Fin p → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin n))
    (hX : PatchedTrainingDataAssump C X y) (δ : ℕ → ℕ)
    (hδ : IsBoundedDelaySchedule E δ) {κ R lam0 δ_prob : ℝ}
    (hκ : 0 < κ) (hR : 0 < R) (hlam0 : 0 < lam0) (hδ_prob : 0 < δ_prob) (hδ_le : δ_prob ≤ 1)
    (hinf : lam0 ≤ (infNtkMatrix_isHermitian X).eigenvalues₀
      ⟨n - 1, by rw [Fintype.card_fin]; exact Nat.sub_lt hn Nat.one_pos⟩)
    (hR_ub : R ≤ κ * lam0 / (144 * (n : ℝ) * Real.sqrt n))
    (hstep_eta : 72 * ((E : ℝ) + 1) * (n : ℝ) ^ 2 * η ≤ lam0)
    (hball_eta : η * (2 * (n : ℝ) * κ + (n : ℝ) / Real.sqrt m * C) ≤ R / 2)
    (hm_frob : 32 / (d : ℝ) * Real.log (12 / δ_prob) ≤ m)
    (hm_inner : 32 * Real.log (12 * (n * p : ℝ) / δ_prob) ≤ m)
    (hm_flip : κ * R⁻¹ * Real.log (12 * (n * p : ℝ) / δ_prob) ≤ m)
    (hm_ntk : 32 * (n : ℝ) ^ 2 * lam0⁻¹ ^ 2 * Real.log (24 * (n : ℝ) ^ 2 / δ_prob) ≤ m)
    (hm_bias : 8 * (1 - (ξ : ℝ)) * (T : ℝ) * η * (n : ℝ) *
      (Real.sqrt (2 * κ ^ 2 * (d + 2 * Real.log (12 * (m : ℝ) / δ_prob))) + R) ≤ R * m)
    (hm_hoeff : 512 * (T : ℝ) ^ 2 * η ^ 2 * (n : ℝ) ^ 3 * κ ^ 2 * R⁻¹ ^ 2 *
      Real.log (8 * (T * m * n : ℝ) / δ_prob) ≤ m)
    (hm_markov : (4 / R) * Real.sqrt ((n : ℝ) / m) *
      ((8 * Real.sqrt 2 / ((ξ : ℝ) * activeProb (ξ : ℝ) S * lam0)) *
          Real.sqrt (12 * (((ξ : ℝ) ^ 2 * κ ^ 2 / (2 * p) + C ^ 2) * n) / δ_prob) +
        (T : ℝ) * η * Real.sqrt (asyncDropNeighborhood m n d S E (ξ : ℝ) η κ R
          (2 * κ ^ 2 * (d + 2 * Real.log (12 * (m : ℝ) / δ_prob))) lam0)) ≤ δ_prob / 4) :
    let t_lm := Real.log (12 * (m : ℝ) / δ_prob)
    let Brow := 2 * κ ^ 2 * (d + 2 * t_lm)
    let M₀_ub := ((ξ : ℝ) ^ 2 * κ ^ 2 / (2 * p) + C ^ 2) * n / (δ_prob / 12)
    R ≤ κ * lam0 / (24 * n) ∧
    0 ≤ Brow ∧
    1 - δ_prob / 2 ≤ ((weightInitMeasure m d κ).prod (secondLayerInitMeasure m p)).real
      (goodInitMeas (m := m) ξ X y κ R Brow lam0 M₀_ub) ∧
    ∀ ω ∈ goodInitMeas (m := m) ξ X y κ R Brow lam0 M₀_ub,
      1 - δ_prob / 2 ≤ (maskSeqMeasure T S m ξ).real
        (trajBallEvent T S η ω.2 X y ω.1 δ R T) := by
  dsimp only
  set t_lm := Real.log (12 * (m : ℝ) / δ_prob)
  set Brow := 2 * κ ^ 2 * (d + 2 * t_lm)
  set M₀_ub := ((ξ : ℝ) ^ 2 * κ ^ 2 / (2 * p) + C ^ 2) * n / (δ_prob / 12)
  set P := (weightInitMeasure m d κ).prod (secondLayerInitMeasure m p)
  set μ := maskSeqMeasure T S m ξ
  have hlam0_le : lam0 ≤ 1 := lam0_le_one_of_le_eigenvalues₀ hn hX.patch_norm_le_one hinf
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hsn1 : (1 : ℝ) ≤ Real.sqrt n := by
    rw [Real.le_sqrt zero_le_one (by positivity)]; simpa using hn1
  have hnsn1 : (1 : ℝ) ≤ (n : ℝ) * Real.sqrt n := by nlinarith only [hn1, hsn1]
  have hR_24 : R ≤ κ * lam0 / (24 * n) := by
    refine hR_ub.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) ?_)
    nlinarith only [hn1, hsn1]
  have hR_144 : R ≤ κ / 144 := by
    have hden : (144 : ℝ) ≤ 144 * (n : ℝ) * Real.sqrt n := by
      rw [mul_assoc (144 : ℝ)]; nlinarith only [hnsn1]
    calc
      R ≤ κ * lam0 / (144 * (n : ℝ) * Real.sqrt n) := hR_ub
      _ ≤ κ * 1 / (144 * (n : ℝ) * Real.sqrt n) := by gcongr
      _ ≤ κ * 1 / 144 := div_le_div_of_nonneg_left (by positivity) (by norm_num) hden
      _ = κ / 144 := by ring
  have hR_mat : R ≤ κ * Real.sqrt ((d : ℝ) / 32) := by
    have h32 : (1 / 144 : ℝ) ≤ Real.sqrt ((d : ℝ) / 32) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      have h32_d : (1 / 32 : ℝ) ≤ (d : ℝ) / 32 := by linarith only [hd1]
      linarith only [h32_d]
    exact hR_144.trans ((mul_le_mul_of_nonneg_left h32 hκ.le).trans_eq' (by ring))
  have hR_inner : R ≤ κ / Real.sqrt 2 := by
    have h2 : (1 / 144 : ℝ) ≤ 1 / Real.sqrt 2 := by
      have hs2 : Real.sqrt 2 ≤ 144 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr zero_lt_two) hs2
    calc
      R ≤ κ / 144 := hR_144
      _ = κ * (1 / 144) := by ring
      _ ≤ κ * (1 / Real.sqrt 2) := mul_le_mul_of_nonneg_left h2 hκ.le
      _ = κ / Real.sqrt 2 := by ring
  have ht_lm : 0 ≤ t_lm :=
    Real.log_nonneg ((le_div_iff₀ hδ_prob).mpr (by linarith only [hm1, hδ_le]))
  have hBrow0 : 0 ≤ Brow := by positivity
  have hp_frob : Real.exp (-((m : ℝ) * d / 32)) ≤ δ_prob / 12 := by
    have hlog : Real.log (1 / (δ_prob / 12)) ≤ (m : ℝ) * d / 32 := by
      have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
      have hmul := mul_le_mul_of_nonneg_right hm_frob (show 0 ≤ (d : ℝ) / 32 by positivity)
      have hcalc : (32 / (d : ℝ) * Real.log (12 / δ_prob)) * ((d : ℝ) / 32) =
          Real.log (1 / (δ_prob / 12)) := by
        rw [show (1 : ℝ) / (δ_prob / 12) = 12 / δ_prob by ring]; field_simp [hd_pos.ne']
      linarith only [hmul, hcalc]
    simpa using mul_exp_neg_le_of_log_le zero_lt_one (by positivity) hlog
  have hp_inner : (n * p : ℝ) * Real.exp (-((m : ℝ) / 32)) ≤ δ_prob / 12 :=
    mul_exp_neg_le_of_log_le (by positivity) (by positivity) <| by
      rw [show (n * p : ℝ) / (δ_prob / 12) = 12 * (n * p : ℝ) / δ_prob by ring]
      linarith only [hm_inner]
  have hp_lm : (m : ℝ) * Real.exp (-t_lm) = δ_prob / 12 := by
    rw [Real.exp_neg, Real.exp_log (div_pos (by positivity) hδ_prob)]
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    field_simp [hm_ne]
  have hp_flip : (n * p : ℝ) * Real.exp (-((m : ℝ) * κ⁻¹ * R)) ≤ δ_prob / 12 :=
    mul_exp_neg_le_of_log_le (by positivity) (by positivity) <| by
      have hmul := mul_le_mul_of_nonneg_right hm_flip (mul_nonneg (inv_nonneg.mpr hκ.le) hR.le)
      have hcalc : κ * R⁻¹ * Real.log (12 * (n * p : ℝ) / δ_prob) * (κ⁻¹ * R) =
          Real.log ((n * p : ℝ) / (δ_prob / 12)) := by
        rw [show (n * p : ℝ) / (δ_prob / 12) = 12 * (n * p : ℝ) / δ_prob by ring]
        field_simp [hκ.ne', hR.ne']
      linarith only [hmul, hcalc]
  have hp_ntk :
      2 * (n : ℝ) ^ 2 * Real.exp (-((m : ℝ) * (lam0 / (4 * n)) ^ 2 / 2)) ≤ δ_prob / 12 :=
    mul_exp_neg_le_of_log_le (by positivity) (by positivity) <| by
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      have hmul := mul_le_mul_of_nonneg_right hm_ntk
        (div_nonneg (sq_nonneg (lam0 / (4 * n))) zero_le_two)
      have hcalc : 32 * (n : ℝ) ^ 2 * lam0⁻¹ ^ 2 * Real.log (24 * (n : ℝ) ^ 2 / δ_prob) *
          ((lam0 / (4 * n)) ^ 2 / 2) = Real.log (2 * (n : ℝ) ^ 2 / (δ_prob / 12)) := by
        rw [show 2 * (n : ℝ) ^ 2 / (δ_prob / 12) = 24 * (n : ℝ) ^ 2 / δ_prob by ring]
        field_simp [hlam0.ne', hn_ne]; ring
      linarith only [hmul, hcalc]
  have hP_lb : 1 - δ_prob / 2 ≤ P.real (goodInitMeas (m := m) ξ X y κ R Brow lam0 M₀_ub) := by
    have hbase := prob_goodInitMeas_ge (m := m) hn hm hp ξ hξ X y hX hκ hR.le hR_mat hR_inner
      hlam0 ht_lm (show 0 < δ_prob / 12 by positivity)
    have hP_eq : ((weightInitMeasure m d κ).prod (secondLayerInitMeasure m p)).real
          (goodInitMeas (m := m) ξ X y κ R (2 * κ ^ 2 * (d + 2 * t_lm)) lam0
            (((ξ : ℝ) ^ 2 * κ ^ 2 / (2 * p) + C ^ 2) * n / (δ_prob / 12))) =
        P.real (goodInitMeas (m := m) ξ X y κ R Brow lam0 M₀_ub) := rfl
    rw [hP_eq, show -(m : ℝ) * κ⁻¹ * R = -((m : ℝ) * κ⁻¹ * R) from by ring,
      show -(m : ℝ) * (lam0 / (4 * n)) ^ 2 / 2 = -((m : ℝ) * (lam0 / (4 * n)) ^ 2 / 2) from by
        ring] at hbase
    linarith only [hbase, hp_frob, hp_inner, hp_lm, hp_flip, hp_ntk]
  set t_hoeff : ℝ := R * Real.sqrt m / (4 * (T : ℝ) * η * (n : ℝ))
  have hT_pos : (0 : ℝ) < T := by exact_mod_cast hT
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hsm_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)
  have ht_step : (T : ℝ) * η * ((n : ℝ) / Real.sqrt m) * t_hoeff = R / 4 := by
    dsimp only [t_hoeff]; field_simp [hT_pos.ne', hη.ne', hn_pos.ne', hsm_pos.ne']
  have ht_bias_half : (1 - (ξ : ℝ)) * (Real.sqrt Brow + R) / Real.sqrt m ≤ t_hoeff / 2 := by
    have hden_pos : 0 < 8 * (T : ℝ) * η * (n : ℝ) * Real.sqrt m := by positivity
    have hmul : (1 - (ξ : ℝ)) * (Real.sqrt Brow + R) / Real.sqrt m =
        (8 * (1 - (ξ : ℝ)) * (T : ℝ) * η * (n : ℝ) * (Real.sqrt Brow + R)) /
          (8 * (T : ℝ) * η * (n : ℝ) * Real.sqrt m) := by
      field_simp [hT_pos.ne', hη.ne', hn_pos.ne', hsm_pos.ne']
    have hrhs : t_hoeff / 2 = (R * (m : ℝ)) / (8 * (T : ℝ) * η * (n : ℝ) * Real.sqrt m) := by
      dsimp only [t_hoeff]
      have hsq : Real.sqrt m ^ 2 = m := Real.sq_sqrt (Nat.cast_nonneg m)
      field_simp [hT_pos.ne', hη.ne', hn_pos.ne', hsm_pos.ne']; linarith only [hsq]
    rw [hmul, hrhs]
    exact div_le_div_of_nonneg_right hm_bias hden_pos.le
  have ht_bias : (1 - (ξ : ℝ)) * (Real.sqrt Brow + R) / Real.sqrt m ≤ t_hoeff :=
    ht_bias_half.trans (by linarith only [show (0 : ℝ) ≤ t_hoeff by positivity])
  have hp_hoeff : 2 * (T * m * n : ℝ) * Real.exp (-(t_hoeff -
      (1 - (ξ : ℝ)) * (Real.sqrt Brow + R) / Real.sqrt m) ^ 2 / (8 * n * κ ^ 2)) ≤ δ_prob / 4 := by
    have hdiff_ge : t_hoeff / 2 ≤
        t_hoeff - (1 - (ξ : ℝ)) * (Real.sqrt Brow + R) / Real.sqrt m := by
      linarith only [ht_bias_half]
    have hsq_ge : (t_hoeff / 2) ^ 2 / (8 * n * κ ^ 2) ≤
        (t_hoeff - (1 - (ξ : ℝ)) * (Real.sqrt Brow + R) / Real.sqrt m) ^ 2 / (8 * n * κ ^ 2) :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hdiff_ge 2) (by positivity)
    have hsq_eq : (t_hoeff / 2) ^ 2 / (8 * n * κ ^ 2) =
        (m : ℝ) * R ^ 2 / (512 * (T : ℝ) ^ 2 * η ^ 2 * (n : ℝ) ^ 3 * κ ^ 2) := by
      dsimp only [t_hoeff]
      have hsq : Real.sqrt m ^ 2 = m := Real.sq_sqrt (Nat.cast_nonneg m)
      field_simp [hT_pos.ne', hη.ne', hn_pos.ne', hκ.ne']; rw [hsq]; ring
    have hlog : Real.log (2 * (T * m * n : ℝ) / (δ_prob / 4)) ≤
        (t_hoeff - (1 - (ξ : ℝ)) * (Real.sqrt Brow + R) / Real.sqrt m) ^ 2 / (8 * n * κ ^ 2) := by
      have hmul := mul_le_mul_of_nonneg_right hm_hoeff
        (show 0 ≤ R ^ 2 / (512 * (T : ℝ) ^ 2 * η ^ 2 * (n : ℝ) ^ 3 * κ ^ 2) by positivity)
      have hcalc : 512 * (T : ℝ) ^ 2 * η ^ 2 * (n : ℝ) ^ 3 * κ ^ 2 * R⁻¹ ^ 2 *
          Real.log (8 * (T * m * n : ℝ) / δ_prob) *
          (R ^ 2 / (512 * (T : ℝ) ^ 2 * η ^ 2 * (n : ℝ) ^ 3 * κ ^ 2)) =
          Real.log (2 * (T * m * n : ℝ) / (δ_prob / 4)) := by
        rw [show 2 * (T * m * n : ℝ) / (δ_prob / 4) = 8 * (T * m * n : ℝ) / δ_prob by ring]
        field_simp [hT_pos.ne', hη.ne', hn_pos.ne', hκ.ne', hR.ne']
      refine hsq_ge.trans' ?_
      rw [hsq_eq]
      calc Real.log (2 * (T * m * n : ℝ) / (δ_prob / 4)) = _ := hcalc.symm
        _ ≤ (m : ℝ) * (R ^ 2 / (512 * (T : ℝ) ^ 2 * η ^ 2 * (n : ℝ) ^ 3 * κ ^ 2)) := hmul
        _ = (m : ℝ) * R ^ 2 / (512 * (T : ℝ) ^ 2 * η ^ 2 * (n : ℝ) ^ 3 * κ ^ 2) := by ring
    simpa [neg_div] using mul_exp_neg_le_of_log_le (by positivity) (by positivity) hlog
  have hμ_lb : ∀ ω ∈ goodInitMeas (m := m) ξ X y κ R Brow lam0 M₀_ub,
      1 - δ_prob / 2 ≤ μ.real (trajBallEvent T S η ω.2 X y ω.1 δ R T) := by
    intro ω hω
    have hG := goodInitMeas_subset_goodInitCond hn hm ξ X hX.patch_norm_le_one y hκ hlam0 hinf
      hR_24 hω
    rcases (goodInitCond_iff hn ξ X y κ R Brow lam0 M₀_ub ω.1 ω.2).mp hG with
      ⟨ha, hflip, hlam, hfrob0, hinner, hrow, hM₀⟩
    have hB0 : 0 ≤ 3 * (m : ℝ) * κ⁻¹ * R := by positivity
    have htraj := prob_trajBallEvent_ge_of_hoeffding_markov (T := T) ξ hn hm hS hξ hη ha
      hX.patch_norm_le_one hX.C_nonneg hX.label_bound δ hκ.le hR hBrow0 hB0 hlam0 hinf hδ
      (hflip_bd_of_R_le hn hm hκ hR_ub) hstep_eta hball_eta hfrob0 hinner hrow hflip hlam
      ht_bias ht_step.le
    have hmarkov_mono : (4 / R) * Real.sqrt ((n : ℝ) / m) *
        ((8 * Real.sqrt 2 / ((ξ : ℝ) * activeProb (ξ : ℝ) S * lam0)) *
            Real.sqrt (mseLoss (ξ : ℝ) ω.2 X y ω.1) +
          (T : ℝ) * η * Real.sqrt (asyncDropNeighborhood m n d S E (ξ : ℝ) η κ R Brow lam0)) ≤
        δ_prob / 4 := by
      have hθ_pos : 0 < activeProb (ξ : ℝ) S := by
        rw [activeProb_def]
        have hpow_lt : (1 - (ξ : ℝ)) ^ S < 1 :=
          pow_lt_one₀ (sub_nonneg.mpr ξ.2.2) (by linarith) hS.ne'
        linarith only [hpow_lt]
      have hsq_le : Real.sqrt (mseLoss (ξ : ℝ) ω.2 X y ω.1) ≤ Real.sqrt M₀_ub :=
        Real.sqrt_le_sqrt hM₀
      have hle1 : (4 / R) * Real.sqrt ((n : ℝ) / m) *
          ((8 * Real.sqrt 2 / ((ξ : ℝ) * activeProb (ξ : ℝ) S * lam0)) *
              Real.sqrt (mseLoss (ξ : ℝ) ω.2 X y ω.1) +
            (T : ℝ) * η * Real.sqrt (asyncDropNeighborhood m n d S E (ξ : ℝ) η κ R Brow lam0)) ≤
          (4 / R) * Real.sqrt ((n : ℝ) / m) *
          ((8 * Real.sqrt 2 / ((ξ : ℝ) * activeProb (ξ : ℝ) S * lam0)) * Real.sqrt M₀_ub +
            (T : ℝ) * η * Real.sqrt (asyncDropNeighborhood m n d S E (ξ : ℝ) η κ R Brow lam0)) := by
        gcongr
      have hM0_eq : 12 * (((ξ : ℝ) ^ 2 * κ ^ 2 / (2 * p) + C ^ 2) * n) / δ_prob = M₀_ub := by
        dsimp only [M₀_ub]; ring
      rw [hM0_eq] at hm_markov
      exact hle1.trans hm_markov
    linarith only [htraj, hp_hoeff, hmarkov_mono]
  exact ⟨hR_24, hBrow0, hP_lb, hμ_lb⟩

/-- **Joint Initialization-and-Trajectory Convergence of `AsyncDrop` (`\label{theorm_1}` +
Appendix D.6)**: under the explicit over-parameterization width thresholds `hm_frob`, `hm_inner`,
`hm_flip`, `hm_ntk`, `hm_bias`, `hm_hoeff`, and `hm_markov`, with joint probability at least
$1 - \delta_{\mathrm{prob}}$ over the product measure $(\mathbf{W}_0, \mathbf{a},
\{\mathbf{M}_t\}_{t<T})$, initialization satisfies `GoodInitCond` and the fresh-mask trajectory
remains inside the $R/2$-ball around $\mathbf{W}_0$ through horizon $T$ (yielding geometric
indicator-weighted MSE convergence at rate $1 - \frac{1}{4}\xi\theta\eta\lambda_0$ by
`asyncDrop_convergence_of_goodInitCond`). -/
theorem prob_joint_init_and_traj_convergence_of_width {n S m p d T E : ℕ} (ξ : I) {η C : ℝ}
    (hn : 0 < n) (hm : 0 < m) (hp : 0 < p) (hd : 0 < d) (hS : 0 < S) (hT : 0 < T)
    (hξ : 0 < (ξ : ℝ)) (hη : 0 < η)
    (X : Fin n → Fin p → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin n))
    (hX : PatchedTrainingDataAssump C X y) (δ : ℕ → ℕ)
    (hδ : IsBoundedDelaySchedule E δ) {κ R lam0 δ_prob : ℝ}
    (hκ : 0 < κ) (hR : 0 < R) (hlam0 : 0 < lam0) (hδ_prob : 0 < δ_prob) (hδ_le : δ_prob ≤ 1)
    (hinf : lam0 ≤ (infNtkMatrix_isHermitian X).eigenvalues₀
      ⟨n - 1, by rw [Fintype.card_fin]; exact Nat.sub_lt hn Nat.one_pos⟩)
    (hR_ub : R ≤ κ * lam0 / (144 * (n : ℝ) * Real.sqrt n))
    (hstep_eta : 72 * ((E : ℝ) + 1) * (n : ℝ) ^ 2 * η ≤ lam0)
    (hball_eta : η * (2 * (n : ℝ) * κ + (n : ℝ) / Real.sqrt m * C) ≤ R / 2)
    (hm_frob : 32 / (d : ℝ) * Real.log (12 / δ_prob) ≤ m)
    (hm_inner : 32 * Real.log (12 * (n * p : ℝ) / δ_prob) ≤ m)
    (hm_flip : κ * R⁻¹ * Real.log (12 * (n * p : ℝ) / δ_prob) ≤ m)
    (hm_ntk : 32 * (n : ℝ) ^ 2 * lam0⁻¹ ^ 2 * Real.log (24 * (n : ℝ) ^ 2 / δ_prob) ≤ m)
    (hm_bias : 8 * (1 - (ξ : ℝ)) * (T : ℝ) * η * (n : ℝ) *
      (Real.sqrt (2 * κ ^ 2 * (d + 2 * Real.log (12 * (m : ℝ) / δ_prob))) + R) ≤ R * m)
    (hm_hoeff : 512 * (T : ℝ) ^ 2 * η ^ 2 * (n : ℝ) ^ 3 * κ ^ 2 * R⁻¹ ^ 2 *
      Real.log (8 * (T * m * n : ℝ) / δ_prob) ≤ m)
    (hm_markov : (4 / R) * Real.sqrt ((n : ℝ) / m) *
      ((8 * Real.sqrt 2 / ((ξ : ℝ) * activeProb (ξ : ℝ) S * lam0)) *
          Real.sqrt (12 * (((ξ : ℝ) ^ 2 * κ ^ 2 / (2 * p) + C ^ 2) * n) / δ_prob) +
        (T : ℝ) * η * Real.sqrt (asyncDropNeighborhood m n d S E (ξ : ℝ) η κ R
          (2 * κ ^ 2 * (d + 2 * Real.log (12 * (m : ℝ) / δ_prob))) lam0)) ≤ δ_prob / 4) :
    let t_lm := Real.log (12 * (m : ℝ) / δ_prob)
    let Brow := 2 * κ ^ 2 * (d + 2 * t_lm)
    let M₀_ub := ((ξ : ℝ) ^ 2 * κ ^ 2 / (2 * p) + C ^ 2) * n / (δ_prob / 12)
    1 - δ_prob ≤
      (((weightInitMeasure m d κ).prod (secondLayerInitMeasure m p)).prod
        (maskSeqMeasure T S m ξ)).real
        {q | GoodInitCond hn ξ X y κ R Brow lam0 M₀_ub q.1.1 q.1.2 ∧
          q.2 ∈ trajBallEvent T S η q.1.2 X y q.1.1 δ R T} := by
  dsimp only
  set t_lm := Real.log (12 * (m : ℝ) / δ_prob)
  set Brow := 2 * κ ^ 2 * (d + 2 * t_lm)
  set M₀_ub := ((ξ : ℝ) ^ 2 * κ ^ 2 / (2 * p) + C ^ 2) * n / (δ_prob / 12)
  set P := (weightInitMeasure m d κ).prod (secondLayerInitMeasure m p)
  set μ := maskSeqMeasure T S m ξ
  set Q := P.prod μ
  obtain ⟨hR_24, _, hP_lb, hμ_lb⟩ :=
    prob_goodInitMeas_and_traj_of_width ξ hn hm hp hd hS hT hξ hη X y hX δ hδ hκ hR hlam0
      hδ_prob hδ_le hinf hR_ub hstep_eta hball_eta hm_frob hm_inner hm_flip hm_ntk hm_bias
      hm_hoeff hm_markov
  let Ω_init := (Fin m → EuclideanSpace ℝ (Fin d)) × (Fin m → Fin p → ℝ)
  let Ω_mask := Fin T → Fin S → Fin m → ℝ
  let J_meas : Set (Ω_init × Ω_mask) :=
    {q | q.1 ∈ goodInitMeas (m := m) ξ X y κ R Brow lam0 M₀_ub ∧
      q.2 ∈ trajBallEvent T S η q.1.2 X y q.1.1 δ R T}
  have hJ_meas : MeasurableSet J_meas := by
    have hfirst : MeasurableSet
        {q : Ω_init × Ω_mask | q.1 ∈ goodInitMeas (m := m) ξ X y κ R Brow lam0 M₀_ub} :=
      (measurableSet_goodInitMeas (m := m) ξ X y κ R Brow lam0 M₀_ub).preimage measurable_fst
    have hsecond : MeasurableSet
        {q : Ω_init × Ω_mask | q.2 ∈ trajBallEvent T S η q.1.2 X y q.1.1 δ R T} := by
      have heq : {q : Ω_init × Ω_mask | q.2 ∈ trajBallEvent T S η q.1.2 X y q.1.1 δ R T} =
          ⋂ s ∈ Finset.Iic T, ⋂ r : Fin m, {q : Ω_init × Ω_mask |
            ‖asyncDropFreshTrajectory η q.1.2 X y q.1.1 (extendMasks q.2) δ s r - q.1.1 r‖ ≤
              R / 2} := by
        ext q
        simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_Iic]
        exact mem_trajBallEvent_iff
      rw [heq]
      refine MeasurableSet.biInter (Finset.Iic T).countable_toSet fun s _ ↦
        MeasurableSet.iInter fun r ↦ ?_
      have hm_n : Measurable (fun q : Ω_init × Ω_mask ↦
          ‖asyncDropFreshTrajectory η q.1.2 X y q.1.1 (extendMasks q.2) δ s r - q.1.1 r‖) :=
        continuous_norm.measurable.comp
          (((measurable_pi_apply r).comp (measurable_asyncDropFreshTrajectory_joint η X y δ s)).sub
            ((measurable_pi_apply r).comp (measurable_fst.comp measurable_fst)))
      exact measurableSet_le hm_n measurable_const
    have hfull : J_meas =
        {q : Ω_init × Ω_mask | q.1 ∈ goodInitMeas (m := m) ξ X y κ R Brow lam0 M₀_ub} ∩
          {q : Ω_init × Ω_mask | q.2 ∈ trajBallEvent T S η q.1.2 X y q.1.1 δ R T} := by
      ext q; simp only [J_meas, Set.mem_inter_iff, Set.mem_ofPred_eq]
    rw [hfull]
    exact hfirst.inter hsecond
  have hprod_eq : Q J_meas = ∫⁻ ω : Ω_init, μ (Prod.mk ω ⁻¹' J_meas) ∂P :=
    Measure.prod_apply hJ_meas
  have h1d : 0 ≤ 1 - δ_prob / 2 := by linarith only [hδ_le]
  have hpt : ∀ ω : Ω_init,
      (goodInitMeas (m := m) ξ X y κ R Brow lam0 M₀_ub).indicator
          (fun _ ↦ ENNReal.ofReal (1 - δ_prob / 2)) ω ≤
        μ (Prod.mk ω ⁻¹' J_meas) := by
    intro ω
    by_cases hω : ω ∈ goodInitMeas (m := m) ξ X y κ R Brow lam0 M₀_ub
    · rw [Set.indicator_of_mem hω]
      have hsec : Prod.mk ω ⁻¹' J_meas = trajBallEvent T S η ω.2 X y ω.1 δ R T := by
        ext Ms; simp [J_meas, hω]
      rw [hsec, ← ENNReal.ofReal_toReal (measure_ne_top μ _)]
      exact ENNReal.ofReal_le_ofReal (hμ_lb ω hω)
    · rw [Set.indicator_of_notMem hω]; exact zero_le
  have hQ_lintegral :
      ENNReal.ofReal (1 - δ_prob / 2) * P (goodInitMeas (m := m) ξ X y κ R Brow lam0 M₀_ub) ≤
        Q J_meas := by
    have hm_good := measurableSet_goodInitMeas (m := m) ξ X y κ R Brow lam0 M₀_ub
    calc
      ENNReal.ofReal (1 - δ_prob / 2) * P (goodInitMeas (m := m) ξ X y κ R Brow lam0 M₀_ub)
        = ∫⁻ ω : Ω_init, (goodInitMeas (m := m) ξ X y κ R Brow lam0 M₀_ub).indicator
            (fun _ ↦ ENNReal.ofReal (1 - δ_prob / 2)) ω ∂P :=
            (lintegral_indicator_const hm_good _).symm
      _ ≤ ∫⁻ ω : Ω_init, μ (Prod.mk ω ⁻¹' J_meas) ∂P := lintegral_mono hpt
      _ = Q J_meas := hprod_eq.symm
  have hQ_real : (1 - δ_prob / 2) * P.real (goodInitMeas (m := m) ξ X y κ R Brow lam0 M₀_ub) ≤
      Q.real J_meas := by
    have htr := ENNReal.toReal_mono (measure_ne_top Q J_meas) hQ_lintegral
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal h1d] at htr
    exact htr
  have hsub_J : J_meas ⊆
      {q : Ω_init × Ω_mask | GoodInitCond hn ξ X y κ R Brow lam0 M₀_ub q.1.1 q.1.2 ∧
        q.2 ∈ trajBallEvent T S η q.1.2 X y q.1.1 δ R T} := by
    intro q hq
    obtain ⟨h1, h2⟩ := Set.mem_ofPred_eq.mp hq
    exact Set.mem_ofPred_eq.mpr ⟨goodInitMeas_subset_goodInitCond hn hm ξ X hX.patch_norm_le_one y
      hκ hlam0 hinf hR_24 h1, h2⟩
  have hsq_half : 1 - δ_prob ≤ (1 - δ_prob / 2) * (1 - δ_prob / 2) := by
    nlinarith only [sq_nonneg δ_prob]
  exact hsq_half.trans ((mul_le_mul_of_nonneg_left hP_lb h1d).trans
    (hQ_real.trans (measureReal_mono hsub_J)))

/-- **High-Probability Initialization, Trajectory-Ball Confinement, and Geometric MSE Convergence
of `AsyncDrop`**: under the explicit over-parameterization width thresholds `hm_frob`, `hm_inner`,
`hm_flip`, `hm_ntk`, `hm_bias`, `hm_hoeff`, and `hm_markov`, with probability at least
$1 - \delta_{\mathrm{prob}} / 2$ over random initialization $(\mathbf{W}_0, \mathbf{a})$,
simultaneously `GoodInitCond` holds, the fresh-mask trajectory stays inside the $R/2$-ball around
$\mathbf{W}_0$ through horizon $T$ with mask probability at least $1 - \delta_{\mathrm{prob}} / 2$,
and the indicator-weighted MSE obeys the geometric convergence bound at rate
$1 - \frac{1}{4}\xi\theta\eta\lambda_0$ for every $t \le T$. -/
theorem prob_init_convergence_and_traj_of_width {n S m p d T E : ℕ} (ξ : I) {η C : ℝ}
    (hn : 0 < n) (hm : 0 < m) (hp : 0 < p) (hd : 0 < d) (hS : 0 < S) (hT : 0 < T)
    (hξ : 0 < (ξ : ℝ)) (hη : 0 < η)
    (X : Fin n → Fin p → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin n))
    (hX : PatchedTrainingDataAssump C X y) (δ : ℕ → ℕ)
    (hδ : IsBoundedDelaySchedule E δ) {κ R lam0 δ_prob : ℝ}
    (hκ : 0 < κ) (hR : 0 < R) (hlam0 : 0 < lam0) (hδ_prob : 0 < δ_prob) (hδ_le : δ_prob ≤ 1)
    (hinf : lam0 ≤ (infNtkMatrix_isHermitian X).eigenvalues₀
      ⟨n - 1, by rw [Fintype.card_fin]; exact Nat.sub_lt hn Nat.one_pos⟩)
    (hR_ub : R ≤ κ * lam0 / (144 * (n : ℝ) * Real.sqrt n))
    (hstep_eta : 72 * ((E : ℝ) + 1) * (n : ℝ) ^ 2 * η ≤ lam0)
    (hball_eta : η * (2 * (n : ℝ) * κ + (n : ℝ) / Real.sqrt m * C) ≤ R / 2)
    (hm_frob : 32 / (d : ℝ) * Real.log (12 / δ_prob) ≤ m)
    (hm_inner : 32 * Real.log (12 * (n * p : ℝ) / δ_prob) ≤ m)
    (hm_flip : κ * R⁻¹ * Real.log (12 * (n * p : ℝ) / δ_prob) ≤ m)
    (hm_ntk : 32 * (n : ℝ) ^ 2 * lam0⁻¹ ^ 2 * Real.log (24 * (n : ℝ) ^ 2 / δ_prob) ≤ m)
    (hm_bias : 8 * (1 - (ξ : ℝ)) * (T : ℝ) * η * (n : ℝ) *
      (Real.sqrt (2 * κ ^ 2 * (d + 2 * Real.log (12 * (m : ℝ) / δ_prob))) + R) ≤ R * m)
    (hm_hoeff : 512 * (T : ℝ) ^ 2 * η ^ 2 * (n : ℝ) ^ 3 * κ ^ 2 * R⁻¹ ^ 2 *
      Real.log (8 * (T * m * n : ℝ) / δ_prob) ≤ m)
    (hm_markov : (4 / R) * Real.sqrt ((n : ℝ) / m) *
      ((8 * Real.sqrt 2 / ((ξ : ℝ) * activeProb (ξ : ℝ) S * lam0)) *
          Real.sqrt (12 * (((ξ : ℝ) ^ 2 * κ ^ 2 / (2 * p) + C ^ 2) * n) / δ_prob) +
        (T : ℝ) * η * Real.sqrt (asyncDropNeighborhood m n d S E (ξ : ℝ) η κ R
          (2 * κ ^ 2 * (d + 2 * Real.log (12 * (m : ℝ) / δ_prob))) lam0)) ≤ δ_prob / 4) :
    let t_lm := Real.log (12 * (m : ℝ) / δ_prob)
    let Brow := 2 * κ ^ 2 * (d + 2 * t_lm)
    let M₀_ub := ((ξ : ℝ) ^ 2 * κ ^ 2 / (2 * p) + C ^ 2) * n / (δ_prob / 12)
    1 - δ_prob / 2 ≤
      ((weightInitMeasure m d κ).prod (secondLayerInitMeasure m p)).real
        {ω | GoodInitCond hn ξ X y κ R Brow lam0 M₀_ub ω.1 ω.2 ∧
          1 - δ_prob / 2 ≤ (maskSeqMeasure T S m ξ).real
            (trajBallEvent T S η ω.2 X y ω.1 δ R T) ∧
          ∀ t ≤ T,
            ∫ Ms, (trajBallEvent T S η ω.2 X y ω.1 δ R t).indicator
              (fun Ms ↦ mseLoss (ξ : ℝ) ω.2 X y
                (asyncDropFreshTrajectory η ω.2 X y ω.1 (extendMasks Ms) δ t)) Ms
              ∂(maskSeqMeasure T S m ξ) ≤
            (1 - (ξ : ℝ) * activeProb (ξ : ℝ) S * η * lam0 / 4) ^ t * M₀_ub +
              asyncDropNeighborhood m n d S E (ξ : ℝ) η κ R Brow lam0} := by
  dsimp only
  set t_lm := Real.log (12 * (m : ℝ) / δ_prob)
  set Brow := 2 * κ ^ 2 * (d + 2 * t_lm)
  set M₀_ub := ((ξ : ℝ) ^ 2 * κ ^ 2 / (2 * p) + C ^ 2) * n / (δ_prob / 12)
  obtain ⟨hR_24, hBrow0, hP_lb, hμ_lb⟩ :=
    prob_goodInitMeas_and_traj_of_width ξ hn hm hp hd hS hT hξ hη X y hX δ hδ hκ hR hlam0
      hδ_prob hδ_le hinf hR_ub hstep_eta hball_eta hm_frob hm_inner hm_flip hm_ntk hm_bias
      hm_hoeff hm_markov
  refine hP_lb.trans (measureReal_mono ?_)
  intro ω hω
  have hG := goodInitMeas_subset_goodInitCond hn hm ξ X hX.patch_norm_le_one y hκ hlam0 hinf
    hR_24 hω
  refine Set.mem_ofPred_eq.mpr ⟨hG, hμ_lb ω hω, fun t ht ↦ ?_⟩
  exact asyncDrop_convergence_of_goodInitCond ξ hn hm hX δ hκ hR.le hBrow0 hη.le hlam0 hinf hδ
    hR_ub hstep_eta hball_eta hG ht

end

end Papers.arxiv_2210_16105
