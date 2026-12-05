module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shitong Wu, Wenhao Ye, Hao Wu, Huihui Wu,
   Wenyi Zhang, Bo Bai, "A Communication Optimal Transport Approach to the Computation of Rate
   Distortion Functions", arXiv:2212.10098 (v1), https://arxiv.org/abs/2212.10098. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.RateDistortion.Defs
public import PaperLib.InformationTheory.RateDistortion.BlahutArimoto

import Mathlib.Probability.ProbabilityMassFunction.Constructions
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Communication Optimal Transport (CommOT) Model for Rate-Distortion

Formalizes Section II and the model-equivalence claims of
Section III-C of Wu, Ye, Wu, Wu, Zhang, and Bai
(`arXiv:2212.10098v1`).

We define the Communication Optimal Transport (CommOT) objective and feasible set on both
canonical probability-mass carriers (`InformationTheory.DiscreteChannel X Y` and `PMF Y`) and
coordinate matrices `(w : X → Y → ℝ, r : Y → ℝ)`, and prove exact equivalence between the
classical rate-distortion formulation (eqs. (1)–(2)) and the CommOT formulation (eq. (3)).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open InformationTheory

namespace Papers.arxiv_2212_10098

section CanonicalCommOT

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- The Communication Optimal Transport (CommOT) objective functional (eq. (3a)) on a discrete
test channel `W : DiscreteChannel X Y` and auxiliary reproduction marginal `r : PMF Y` under
source distribution `p : PMF X`:
$$\sum_{x \in \mathcal{X}} \sum_{y \in \mathcal{Y}} p(x) W(y \mid x)
  [\log W(y \mid x) - \log r(y)].$$ -/
def commOTObjective (p : PMF X) (W : DiscreteChannel X Y) (r : PMF Y) : ℝ :=
  ∑ x : X, ∑ y : Y,
    (p x).toReal * (W x y).toReal * (Real.log (W x y).toReal - Real.log (r y).toReal)

@[simp]
lemma commOTObjective_apply (p : PMF X) (W : DiscreteChannel X Y) (r : PMF Y) :
    commOTObjective p W r =
      ∑ x : X, ∑ y : Y,
        (p x).toReal * (W x y).toReal * (Real.log (W x y).toReal - Real.log (r y).toReal) := by
  unfold commOTObjective; rfl

/-- The CommOT feasible set (eqs. (3b)–(3c)) of pairs `(W, r)` satisfying output marginal
consistency `channelOutputPMF p W = r` and expected distortion `expectedDistortion p W d ≤ D`. -/
def commOTFeasible (p : PMF X) (d : X → Y → ℝ) (D : ℝ) :
    Set (DiscreteChannel X Y × PMF Y) :=
  {pair | channelOutputPMF p pair.1 = pair.2 ∧ expectedDistortion p pair.1 d ≤ D}

@[simp]
theorem mem_commOTFeasible_iff {p : PMF X} {d : X → Y → ℝ} {D : ℝ}
    {pair : DiscreteChannel X Y × PMF Y} :
    pair ∈ commOTFeasible p d D ↔
      pair.1 ∈ rdFeasibleChannels p d D ∧ pair.2 = channelOutputPMF p pair.1 := by
  unfold commOTFeasible
  simp only [Set.mem_ofPred_eq, mem_rdFeasibleChannels_iff]
  tauto

/-- The CommOT rate-distortion infimal value (eq. (3)) over all CommOT-feasible pairs `(W, r)`. -/
def commOTRateDistortion (p : PMF X) (d : X → Y → ℝ) (D : ℝ) : ℝ :=
  sInf ((fun pair : DiscreteChannel X Y × PMF Y ↦ commOTObjective p pair.1 pair.2) ''
    commOTFeasible p d D)

lemma commOTRateDistortion_def (p : PMF X) (d : X → Y → ℝ) (D : ℝ) :
    commOTRateDistortion p d D =
      sInf ((fun pair : DiscreteChannel X Y × PMF Y ↦ commOTObjective p pair.1 pair.2) ''
        commOTFeasible p d D) := by
  unfold commOTRateDistortion; rfl

/-- Evaluating `commOTObjective` at the induced output marginal `r = channelOutputPMF p W`
recovers the natural-base mutual information `channelMutualInfoNat p W`. -/
theorem commOTObjective_channelOutputPMF_eq_channelMutualInfoNat
    (p : PMF X) (W : DiscreteChannel X Y) :
    commOTObjective p W (channelOutputPMF p W) = channelMutualInfoNat p W := by
  rw [commOTObjective_apply, channelMutualInfoNat_def]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hp : (p x).toReal = 0
  · simp [hp]
  by_cases hW : (W x y).toReal = 0
  · simp [hW]
  have hp_pos : 0 < (p x).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hp)
  have hW_pos : 0 < (W x y).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hW)
  have hprod_pos : 0 < (p x).toReal * (W x y).toReal := mul_pos hp_pos hW_pos
  have hout_le : (p x).toReal * (W x y).toReal ≤ (channelOutputPMF p W y).toReal := by
    rw [toReal_channelOutputPMF_apply]
    exact Finset.single_le_sum (f := fun x' ↦ (p x').toReal * (W x' y).toReal)
      (fun x' _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (Finset.mem_univ x)
  have hout_ne : (channelOutputPMF p W y).toReal ≠ 0 := (lt_of_lt_of_le hprod_pos hout_le).ne'
  rw [Real.log_div hW hout_ne]

/-- Relaxing `r` away from `channelOutputPMF p W` increases the CommOT objective by the
Kullback–Leibler divergence $D_{\mathrm{KL}}(p W \Vert r) \ge 0$. -/
theorem commOTObjective_sub_channelMutualInfoNat_eq_discreteKLDiv
    (p : PMF X) (W : DiscreteChannel X Y) (r : PMF Y)
    (hsupp : ∀ y : Y, channelOutputPMF p W y ≠ 0 → r y ≠ 0) :
    commOTObjective p W r - channelMutualInfoNat p W =
      discreteKLDiv (fun y ↦ (channelOutputPMF p W y).toReal) (fun y ↦ (r y).toReal) := by
  rw [← commOTObjective_channelOutputPMF_eq_channelMutualInfoNat, commOTObjective_apply,
    commOTObjective_apply, discreteKLDiv_def, ← Finset.sum_sub_distrib]
  have hswap :
      ∑ x : X, (∑ y : Y, (p x).toReal * (W x y).toReal *
          (Real.log (W x y).toReal - Real.log (r y).toReal) -
        ∑ y : Y, (p x).toReal * (W x y).toReal *
          (Real.log (W x y).toReal - Real.log (channelOutputPMF p W y).toReal)) =
      ∑ y : Y, ∑ x : X, (p x).toReal * (W x y).toReal *
        (Real.log (channelOutputPMF p W y).toReal - Real.log (r y).toReal) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ by ring
  rw [hswap]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [← Finset.sum_mul, ← toReal_channelOutputPMF_apply]
  by_cases hout : channelOutputPMF p W y = 0
  · simp [hout]
  · have hr_ne : r y ≠ 0 := hsupp y hout
    have hout_real : (channelOutputPMF p W y).toReal ≠ 0 :=
      (ENNReal.toReal_pos hout (PMF.apply_ne_top _ y)).ne'
    have hr_real : (r y).toReal ≠ 0 :=
      (ENNReal.toReal_pos hr_ne (PMF.apply_ne_top _ y)).ne'
    simp [Real.log_div hout_real hr_real, hout_real]

/-- The image of `commOTFeasible p d D` under `commOTObjective p` coincides identically with
the image of `rdFeasibleChannels p d D` under `channelMutualInfoNat p`. -/
theorem image_commOTObjective_commOTFeasible_eq (p : PMF X) (d : X → Y → ℝ) (D : ℝ) :
    ((fun pair : DiscreteChannel X Y × PMF Y ↦ commOTObjective p pair.1 pair.2) ''
        commOTFeasible p d D) =
      (channelMutualInfoNat p '' rdFeasibleChannels p d D) := by
  ext v
  simp only [Set.mem_image, Prod.exists, mem_commOTFeasible_iff]
  constructor
  · rintro ⟨W, r, ⟨hW, rfl⟩, rfl⟩
    exact ⟨W, hW, (commOTObjective_channelOutputPMF_eq_channelMutualInfoNat p W).symm⟩
  · rintro ⟨W, hW, rfl⟩
    exact ⟨W, channelOutputPMF p W, ⟨hW, rfl⟩,
      commOTObjective_channelOutputPMF_eq_channelMutualInfoNat p W⟩

/-- **Model Equivalence (Section II & Section III-C)**: The Communication Optimal Transport
(CommOT) problem (eq. (3)) and the classical rate-distortion problem (eqs. (1)–(2)) have the
exact same infimal rate-distortion value for every source `p`, distortion `d`, and threshold `D`. -/
theorem commOTRateDistortion_eq_rateDistortion (p : PMF X) (d : X → Y → ℝ) (D : ℝ) :
    commOTRateDistortion p d D = rateDistortion p d D := by
  rw [commOTRateDistortion_def, rateDistortion_def, image_commOTObjective_commOTFeasible_eq]

end CanonicalCommOT

section MatrixCommOT

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Classical rate-distortion objective in matrix coordinates `w_{ij}` (eq. (2a)). -/
def classicalRDMatrixObj (p : PMF X) (w : X → Y → ℝ) : ℝ :=
  ∑ x : X, ∑ y : Y,
    (w x y * (p x).toReal) *
      (Real.log (w x y) - Real.log (∑ x' : X, w x' y * (p x').toReal))

@[simp]
lemma classicalRDMatrixObj_apply (p : PMF X) (w : X → Y → ℝ) :
    classicalRDMatrixObj p w =
      ∑ x : X, ∑ y : Y,
        (w x y * (p x).toReal) *
          (Real.log (w x y) - Real.log (∑ x' : X, w x' y * (p x').toReal)) := by
  unfold classicalRDMatrixObj; rfl

/-- Feasibility predicate for the matrix-coordinate classical RD problem (eqs. (2b)–(2c)). -/
def IsClassicalRDMatrixFeasible (p : PMF X) (d : X → Y → ℝ) (D : ℝ) (w : X → Y → ℝ) : Prop :=
  (∀ x y, 0 ≤ w x y) ∧
    (∀ x, ∑ y : Y, w x y = 1) ∧
    (∑ x : X, ∑ y : Y, w x y * (p x).toReal * d x y ≤ D)

@[simp]
theorem isClassicalRDMatrixFeasible_iff {p : PMF X} {d : X → Y → ℝ} {D : ℝ}
    {w : X → Y → ℝ} :
    IsClassicalRDMatrixFeasible p d D w ↔
      (∀ x y, 0 ≤ w x y) ∧
        (∀ x, ∑ y : Y, w x y = 1) ∧
        (∑ x : X, ∑ y : Y, w x y * (p x).toReal * d x y ≤ D) := by
  unfold IsClassicalRDMatrixFeasible; rfl

/-- CommOT objective in matrix coordinates `(w_{ij}, r_j)` (eq. (3a)). -/
def commOTMatrixObj (p : PMF X) (w : X → Y → ℝ) (r : Y → ℝ) : ℝ :=
  ∑ x : X, ∑ y : Y, (w x y * (p x).toReal) * (Real.log (w x y) - Real.log (r y))

@[simp]
lemma commOTMatrixObj_apply (p : PMF X) (w : X → Y → ℝ) (r : Y → ℝ) :
    commOTMatrixObj p w r =
      ∑ x : X, ∑ y : Y, (w x y * (p x).toReal) * (Real.log (w x y) - Real.log (r y)) := by
  unfold commOTMatrixObj; rfl

/-- Feasibility predicate for the matrix-coordinate CommOT problem (eqs. (3b)–(3d)). -/
def IsCommOTMatrixFeasible (p : PMF X) (d : X → Y → ℝ) (D : ℝ)
    (w : X → Y → ℝ) (r : Y → ℝ) : Prop :=
  (∀ x y, 0 ≤ w x y) ∧
    (∀ y, 0 ≤ r y) ∧
    (∀ x, ∑ y : Y, w x y = 1) ∧
    (∀ y, ∑ x : X, w x y * (p x).toReal = r y) ∧
    (∑ x : X, ∑ y : Y, w x y * (p x).toReal * d x y ≤ D) ∧
    (∑ y : Y, r y = 1)

@[simp]
theorem isCommOTMatrixFeasible_iff {p : PMF X} {d : X → Y → ℝ} {D : ℝ}
    {w : X → Y → ℝ} {r : Y → ℝ} :
    IsCommOTMatrixFeasible p d D w r ↔
      (∀ x y, 0 ≤ w x y) ∧
        (∀ y, 0 ≤ r y) ∧
        (∀ x, ∑ y : Y, w x y = 1) ∧
        (∀ y, ∑ x : X, w x y * (p x).toReal = r y) ∧
        (∑ x : X, ∑ y : Y, w x y * (p x).toReal * d x y ≤ D) ∧
        (∑ y : Y, r y = 1) := by
  unfold IsCommOTMatrixFeasible; rfl

/-- Automatic simplex normalization of the auxiliary marginal `r_j = ∑_i w_{ij} p_i` when
`w` is row-stochastic and `p` is a `PMF`. -/
theorem sum_r_eq_one_of_marginal (p : PMF X) {w : X → Y → ℝ} {r : Y → ℝ}
    (hw_sum : ∀ x, ∑ y : Y, w x y = 1) (hr_eq : ∀ y, ∑ x : X, w x y * (p x).toReal = r y) :
    ∑ y : Y, r y = 1 := by
  calc ∑ y : Y, r y
      = ∑ y : Y, ∑ x : X, w x y * (p x).toReal := Finset.sum_congr rfl fun y _ ↦ (hr_eq y).symm
    _ = ∑ x : X, (p x).toReal * ∑ y : Y, w x y := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ ↦ by ring
    _ = ∑ x : X, (p x).toReal := by simp [hw_sum]
    _ = 1 := p.sum_toReal_eq_one

/-- Extending any classical RD feasible transition matrix `w` by `r_j = ∑_i w_{ij} p_i` yields
a CommOT-feasible pair `(w, r)` with identical objective value. -/
theorem isCommOTMatrixFeasible_of_isClassicalRDMatrixFeasible
    {p : PMF X} {d : X → Y → ℝ} {D : ℝ} {w : X → Y → ℝ}
    (hw : IsClassicalRDMatrixFeasible p d D w) :
    IsCommOTMatrixFeasible p d D w (fun y ↦ ∑ x : X, w x y * (p x).toReal) ∧
      commOTMatrixObj p w (fun y ↦ ∑ x : X, w x y * (p x).toReal) = classicalRDMatrixObj p w := by
  rcases hw with ⟨hw_nonneg, hw_sum, hw_dist⟩
  refine ⟨⟨hw_nonneg, ?_, hw_sum, fun _ ↦ rfl, hw_dist,
    sum_r_eq_one_of_marginal p hw_sum (fun _ ↦ rfl)⟩, rfl⟩
  intro y
  exact Finset.sum_nonneg fun x _ ↦ mul_nonneg (hw_nonneg x y) ENNReal.toReal_nonneg

/-- Conversely, projecting any CommOT-feasible pair `(w, r)` onto `w` yields a classical RD
feasible transition matrix with identical objective value. -/
theorem isClassicalRDMatrixFeasible_of_isCommOTMatrixFeasible
    {p : PMF X} {d : X → Y → ℝ} {D : ℝ} {w : X → Y → ℝ} {r : Y → ℝ}
    (hwr : IsCommOTMatrixFeasible p d D w r) :
    IsClassicalRDMatrixFeasible p d D w ∧ commOTMatrixObj p w r = classicalRDMatrixObj p w := by
  rcases hwr with ⟨hw_nonneg, _, hw_sum, hr_eq, hw_dist, _⟩
  refine ⟨⟨hw_nonneg, hw_sum, hw_dist⟩, ?_⟩
  rw [commOTMatrixObj_apply, classicalRDMatrixObj_apply]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  rw [hr_eq y]

/-- Exact equivalence of the matrix-coordinate classical RD infimum (eq. (2)) and the
matrix-coordinate CommOT infimum (eq. (3)). -/
theorem classicalRDMatrixRateDistortion_eq_commOTMatrixRateDistortion
    (p : PMF X) (d : X → Y → ℝ) (D : ℝ) :
    sInf (classicalRDMatrixObj p '' {w | IsClassicalRDMatrixFeasible p d D w}) =
      sInf ((fun pair : (X → Y → ℝ) × (Y → ℝ) ↦ commOTMatrixObj p pair.1 pair.2) ''
        {pair | IsCommOTMatrixFeasible p d D pair.1 pair.2}) := by
  congr 1
  ext v
  simp only [Set.mem_image, Set.mem_ofPred_eq, Prod.exists]
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨hcomm, hobj⟩ := isCommOTMatrixFeasible_of_isClassicalRDMatrixFeasible hw
    exact ⟨w, fun y ↦ ∑ x : X, w x y * (p x).toReal, hcomm, hobj⟩
  · rintro ⟨w, r, hcomm, rfl⟩
    obtain ⟨hclass, hobj⟩ := isClassicalRDMatrixFeasible_of_isCommOTMatrixFeasible hcomm
    exact ⟨w, hclass, hobj.symm⟩

/-- Bridge between `DiscreteChannel X Y` and row-stochastic matrices `w : X → Y → ℝ`:
the matrix-coordinate classical RD objective matches `commOTObjective p W (channelOutputPMF p W)`
and hence `channelMutualInfoNat p W`. -/
theorem classicalRDMatrixObj_channel_eq_channelMutualInfoNat
    (p : PMF X) (W : DiscreteChannel X Y) :
    classicalRDMatrixObj p (fun x y ↦ (W x y).toReal) = channelMutualInfoNat p W := by
  rw [← commOTObjective_channelOutputPMF_eq_channelMutualInfoNat, classicalRDMatrixObj_apply,
    commOTObjective_apply]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  rw [toReal_channelOutputPMF_apply]
  have hcomm : (W x y).toReal * (p x).toReal = (p x).toReal * (W x y).toReal := mul_comm _ _
  have hsum : ∑ x' : X, (W x' y).toReal * (p x').toReal =
      ∑ x' : X, (p x' ).toReal * (W x' y).toReal :=
    Finset.sum_congr rfl fun x' _ ↦ mul_comm _ _
  rw [hcomm, hsum]

end MatrixCommOT

end Papers.arxiv_2212_10098
