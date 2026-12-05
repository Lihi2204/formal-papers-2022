module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bo Jiang, Mohamed Seif, Ravi Tandon, Ming
   Li, "Answering Count Queries for Genomic Data with Perfect Privacy", arXiv:2202.01806 (v1),
   https://arxiv.org/abs/2202.01806, DOI: https://doi.org/10.1109/TIFS.2023.3288812. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_01806.LocalPrivacy

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Aggregate Expected Absolute Error Tightness (Proposition 1)

Formalization of the aggregate expected absolute error (EAE) bounds and i.i.d. tightness criterion
from `arXiv:2202.01806v1` (Section IV-A and Appendix D):

## Main declarations

- `localError10`, `localError01`, `localError10_add_localError01`: false-positive and
  false-negative error probabilities summing to `localErrorProb`.
- `localAggEAE_le_sum_localErrorProb`: triangle-inequality upper bound (`main.tex:202-205`).
- `abs_sum_localError_diff_le_localAggEAE`: Jensen lower bound (Appendix D, `main.tex:918-931`,
  Equation `(39)`).
- `localAggEAE_iid_eq_mul_localErrorProb_of_or`, `localAggEAE_iid_eq_mul_localErrorProb_iff`:
  repaired Proposition 1 (`main.tex:439-444`), proving for `2 ≤ K` i.i.d. users that
  `localAggEAE = K * localErrorProb` holds iff `localError10 = 0 ∨ localError01 = 0`.
- `localAggEAE_iid_localMech1_eq_of_gt_half`,
  `localAggEAE_iid_localMech1_eq_of_overlapMismatchProb_eq_zero`,
  `localAggEAE_iid_localMech1_eq_of_minCondBlockProb_eq_zero`,
  `localAggEAE_iid_localMech2_eq_of_le_half`: tightness specializations for `localMech1` and
  `localMech2`.

## Source correspondence

- `main.tex`: Section IV-A (`main.tex:202-205`, Proposition 1 at
  `main.tex:439-444`) and Appendix D (`main.tex:912-941`, Equations `(39)`–`(41)`).

## Formalization Notes

- Proposition 1 (`main.tex:439-444`, Appendix D) states $\mathrm{EAE} = \sum_k \min[P_{e,1},
  P_{e,2}]$ unconditionally for i.i.d. users, which fails when both false-positive and
  false-negative errors are positive (`localAggEAE_iid_eq_mul_localErrorProb_iff`); see
  `README.md#formalization-notes`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open ProbabilityTheory InformationTheory

namespace Papers.arxiv_2202_01806

/-! ### Proposition 1: Aggregate Expected Absolute Error Bounds and I.I.D. Tightness -/

section Proposition1AggEAE

variable {K N : ℕ} {𝒳 : Type*}

/-- False-positive per-user error probability $\Pr(Y^{(k)} = 1, A^{(k)} = 0)$. -/
def localError10 [Fintype 𝒳] [DecidableEq 𝒳] (P₀ : PMF (Fin N → 𝒳)) (L : Finset (Fin N))
    (v : L → 𝒳) (W₀ : DiscreteChannel (Fin N → 𝒳) Bool) : ℝ :=
  ∑ x : Fin N → 𝒳, if localQueryAns L v x = false then (P₀ x).toReal * (W₀ x true).toReal else 0

/-- Definitional unfolding of `localError10`. -/
lemma localError10_def [Fintype 𝒳] [DecidableEq 𝒳] (P₀ : PMF (Fin N → 𝒳)) (L : Finset (Fin N))
    (v : L → 𝒳) (W₀ : DiscreteChannel (Fin N → 𝒳) Bool) :
    localError10 P₀ L v W₀ =
      ∑ x : Fin N → 𝒳,
        if localQueryAns L v x = false then (P₀ x).toReal * (W₀ x true).toReal else 0 := by
  rfl

/-- `localError10` is nonnegative. -/
lemma localError10_nonneg [Fintype 𝒳] [DecidableEq 𝒳] (P₀ : PMF (Fin N → 𝒳))
    (L : Finset (Fin N)) (v : L → 𝒳) (W₀ : DiscreteChannel (Fin N → 𝒳) Bool) :
    0 ≤ localError10 P₀ L v W₀ := by
  rw [localError10_def]
  exact Finset.sum_nonneg fun x _ ↦ by
    split_ifs <;> [exact mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg; exact le_rfl]

/-- False-negative per-user error probability $\Pr(Y^{(k)} = 0, A^{(k)} = 1)$. -/
def localError01 [Fintype 𝒳] [DecidableEq 𝒳] (P₀ : PMF (Fin N → 𝒳)) (L : Finset (Fin N))
    (v : L → 𝒳) (W₀ : DiscreteChannel (Fin N → 𝒳) Bool) : ℝ :=
  ∑ x : Fin N → 𝒳, if localQueryAns L v x = true then (P₀ x).toReal * (W₀ x false).toReal else 0

/-- Definitional unfolding of `localError01`. -/
lemma localError01_def [Fintype 𝒳] [DecidableEq 𝒳] (P₀ : PMF (Fin N → 𝒳)) (L : Finset (Fin N))
    (v : L → 𝒳) (W₀ : DiscreteChannel (Fin N → 𝒳) Bool) :
    localError01 P₀ L v W₀ =
      ∑ x : Fin N → 𝒳,
        if localQueryAns L v x = true then (P₀ x).toReal * (W₀ x false).toReal else 0 := by
  rfl

/-- `localError01` is nonnegative. -/
lemma localError01_nonneg [Fintype 𝒳] [DecidableEq 𝒳] (P₀ : PMF (Fin N → 𝒳))
    (L : Finset (Fin N)) (v : L → 𝒳) (W₀ : DiscreteChannel (Fin N → 𝒳) Bool) :
    0 ≤ localError01 P₀ L v W₀ := by
  rw [localError01_def]
  exact Finset.sum_nonneg fun x _ ↦ by
    split_ifs <;> [exact mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg; exact le_rfl]

/-- Decomposition of per-user error probability into false-positive and false-negative parts:
`localError10 + localError01 = localErrorProb`. -/
theorem localError10_add_localError01 [Fintype 𝒳] [DecidableEq 𝒳] (P₀ : PMF (Fin N → 𝒳))
    (L : Finset (Fin N)) (v : L → 𝒳) (W₀ : DiscreteChannel (Fin N → 𝒳) Bool) :
    localError10 P₀ L v W₀ + localError01 P₀ L v W₀ = localErrorProb P₀ L v W₀ := by
  rw [localError10_def, localError01_def, localErrorProb_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  cases localQueryAns L v x <;> simp

private def prodPiEquivPiProd (K : ℕ) (α β : Type*) :
    (Fin K → α) × (Fin K → β) ≃ (Fin K → α × β) where
  toFun p k := (p.1 k, p.2 k)
  invFun z := (fun k ↦ (z k).1, fun k ↦ (z k).2)
  left_inv p := by ext <;> rfl
  right_inv z := by ext <;> rfl

private def localJointDist (P : Fin K → PMF (Fin N → 𝒳))
    (W : Fin K → DiscreteChannel (Fin N → 𝒳) Bool) (k : Fin K)
    (xy : (Fin N → 𝒳) × Bool) : ℝ :=
  (P k xy.1).toReal * (W k xy.1 xy.2).toReal

private lemma isProbDist_localJoint [Fintype 𝒳] (P : Fin K → PMF (Fin N → 𝒳))
    (W : Fin K → DiscreteChannel (Fin N → 𝒳) Bool) (k : Fin K) :
    IsProbDist (localJointDist P W k) := by
  rw [isProbDist_iff]
  refine ⟨fun xy ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg, ?_⟩
  rw [Fintype.sum_prod_type]
  simp only [localJointDist, ← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one]

private def localDiffTerm [DecidableEq 𝒳] (L : Finset (Fin N)) (v : L → 𝒳)
    (xy : (Fin N → 𝒳) × Bool) : ℝ :=
  (if xy.2 then (1 : ℝ) else 0) - localQueryAnsReal L v xy.1

private lemma abs_localDiffTerm [DecidableEq 𝒳] (L : Finset (Fin N)) (v : L → 𝒳)
    (xy : (Fin N → 𝒳) × Bool) :
    |localDiffTerm L v xy| = if xy.2 = !localQueryAns L v xy.1 then 1 else 0 := by
  rcases xy with ⟨x, y⟩
  dsimp [localDiffTerm]
  rw [localQueryAnsReal_def]
  cases y <;> cases localQueryAns L v x <;> simp

private lemma localAggEAE_eq_sum_prodTypeDist [Fintype 𝒳] [DecidableEq 𝒳]
    (P : Fin K → PMF (Fin N → 𝒳)) (L : Finset (Fin N)) (v : L → 𝒳)
    (W : Fin K → DiscreteChannel (Fin N → 𝒳) Bool) :
    localAggEAE P L v W =
      ∑ Z : Fin K → (Fin N → 𝒳) × Bool,
        prodTypeDist (localJointDist P W) Z * |∑ k : Fin K, localDiffTerm L v (Z k)| := by
  rw [localAggEAE_def]
  have hprod :
      (∑ X : Fin K → Fin N → 𝒳, ∑ Y : Fin K → Bool,
          ((prodPMF P X).toReal * ∏ k : Fin K, (W k (X k) (Y k)).toReal) *
            |(∑ k : Fin K, if Y k = true then (1 : ℝ) else 0) -
              ∑ k : Fin K, localQueryAnsReal L v (X k)|) =
        ∑ XY : (Fin K → Fin N → 𝒳) × (Fin K → Bool),
          ((prodPMF P XY.1).toReal * ∏ k : Fin K, (W k (XY.1 k) (XY.2 k)).toReal) *
            |(∑ k : Fin K, if XY.2 k = true then (1 : ℝ) else 0) -
              ∑ k : Fin K, localQueryAnsReal L v (XY.1 k)| :=
    (Fintype.sum_prod_type fun XY : (Fin K → Fin N → 𝒳) × (Fin K → Bool) ↦
      ((prodPMF P XY.1).toReal * ∏ k : Fin K, (W k (XY.1 k) (XY.2 k)).toReal) *
        |(∑ k : Fin K, if XY.2 k = true then (1 : ℝ) else 0) -
          ∑ k : Fin K, localQueryAnsReal L v (XY.1 k)|).symm
  rw [hprod, ← (prodPiEquivPiProd K (Fin N → 𝒳) Bool).symm.sum_comp]
  refine Finset.sum_congr rfl fun Z _ ↦ ?_
  have hwt : (prodPMF P ((prodPiEquivPiProd K (Fin N → 𝒳) Bool).symm Z).1).toReal *
      (∏ k : Fin K,
        (W k (((prodPiEquivPiProd K (Fin N → 𝒳) Bool).symm Z).1 k)
          (((prodPiEquivPiProd K (Fin N → 𝒳) Bool).symm Z).2 k)).toReal) =
      prodTypeDist (localJointDist P W) Z := by
    rw [toReal_prodPMF_apply, ← Finset.prod_mul_distrib, prodTypeDist_apply]
    rfl
  have hdiff :
      (∑ k : Fin K,
          if ((prodPiEquivPiProd K (Fin N → 𝒳) Bool).symm Z).2 k = true then (1 : ℝ) else 0) -
          (∑ k : Fin K,
            localQueryAnsReal L v (((prodPiEquivPiProd K (Fin N → 𝒳) Bool).symm Z).1 k)) =
        ∑ k : Fin K, localDiffTerm L v (Z k) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp [prodPiEquivPiProd, localDiffTerm]
    congr 1
  rw [hwt, hdiff]

private lemma sum_prodTypeDist_localJoint_marginal [Fintype 𝒳]
    (P : Fin K → PMF (Fin N → 𝒳)) (W : Fin K → DiscreteChannel (Fin N → 𝒳) Bool)
    (k : Fin K) (g : ((Fin N → 𝒳) × Bool) → ℝ) :
    ∑ Z : Fin K → (Fin N → 𝒳) × Bool, prodTypeDist (localJointDist P W) Z * g (Z k) =
      ∑ xy : (Fin N → 𝒳) × Bool, localJointDist P W k xy * g xy := by
  rw [sum_typeProfile_eq_sum_otherTypes k]
  refine Finset.sum_congr rfl fun xy _ ↦ ?_
  have hterm : ∀ zo : OtherTypes (fun _ : Fin K ↦ (Fin N → 𝒳) × Bool) k,
      prodTypeDist (localJointDist P W) (extendProfile k xy zo) *
          g (extendProfile k xy zo k) =
        otherTypeDist (localJointDist P W) k zo * (localJointDist P W k xy * g xy) := fun zo ↦ by
    rw [extendProfile_self, prodTypeDist_extendProfile]
    ring
  simp_rw [hterm, ← Finset.sum_mul, sum_otherTypeDist (isProbDist_localJoint P W) k, one_mul]

private lemma sum_localJoint_abs_localDiffTerm [Fintype 𝒳] [DecidableEq 𝒳]
    (P : Fin K → PMF (Fin N → 𝒳)) (L : Finset (Fin N)) (v : L → 𝒳)
    (W : Fin K → DiscreteChannel (Fin N → 𝒳) Bool) (k : Fin K) :
    ∑ xy : (Fin N → 𝒳) × Bool, localJointDist P W k xy * |localDiffTerm L v xy| =
      localErrorProb (P k) L v (W k) := by
  rw [Fintype.sum_prod_type, localErrorProb_def]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_eq_single (!localQueryAns L v x)]
  · simp [localJointDist, abs_localDiffTerm]
  · intro y _ hy
    have hne : y ≠ !localQueryAns L v x := hy
    simp [abs_localDiffTerm, hne]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma sum_localJoint_localDiffTerm [Fintype 𝒳] [DecidableEq 𝒳]
    (P : Fin K → PMF (Fin N → 𝒳)) (L : Finset (Fin N)) (v : L → 𝒳)
    (W : Fin K → DiscreteChannel (Fin N → 𝒳) Bool) (k : Fin K) :
    ∑ xy : (Fin N → 𝒳) × Bool, localJointDist P W k xy * localDiffTerm L v xy =
      localError10 (P k) L v (W k) - localError01 (P k) L v (W k) := by
  rw [Fintype.sum_prod_type, localError10_def, localError01_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Fintype.sum_bool]
  dsimp [localJointDist, localDiffTerm]
  rw [localQueryAnsReal_def]
  cases localQueryAns L v x <;> simp

/-- Triangle-inequality upper bound on aggregate expected absolute error:
$\mathbb{E}[|Y - A|] \le \sum_{k=1}^K P_e^{(k)}$. -/
theorem localAggEAE_le_sum_localErrorProb [Fintype 𝒳] [DecidableEq 𝒳]
    (P : Fin K → PMF (Fin N → 𝒳)) (L : Finset (Fin N)) (v : L → 𝒳)
    (W : Fin K → DiscreteChannel (Fin N → 𝒳) Bool) :
    localAggEAE P L v W ≤ ∑ k : Fin K, localErrorProb (P k) L v (W k) := by
  rw [localAggEAE_eq_sum_prodTypeDist]
  calc ∑ Z : Fin K → (Fin N → 𝒳) × Bool,
        prodTypeDist (localJointDist P W) Z * |∑ k : Fin K, localDiffTerm L v (Z k)|
      ≤ ∑ Z : Fin K → (Fin N → 𝒳) × Bool,
          prodTypeDist (localJointDist P W) Z * ∑ k : Fin K, |localDiffTerm L v (Z k)| :=
        Finset.sum_le_sum fun Z _ ↦ mul_le_mul_of_nonneg_left
          (Finset.abs_sum_le_sum_abs _ _)
          (prodTypeDist_nonneg (fun k xy ↦ (isProbDist_localJoint P W k).nonneg xy) Z)
    _ = ∑ k : Fin K, ∑ Z : Fin K → (Fin N → 𝒳) × Bool,
          prodTypeDist (localJointDist P W) Z * |localDiffTerm L v (Z k)| := by
        simp_rw [Finset.mul_sum]
        exact Finset.sum_comm
    _ = ∑ k : Fin K, localErrorProb (P k) L v (W k) :=
        Finset.sum_congr rfl fun k _ ↦ by
          rw [sum_prodTypeDist_localJoint_marginal P W k (fun xy ↦ |localDiffTerm L v xy|),
            sum_localJoint_abs_localDiffTerm]

/-- Jensen lower bound on aggregate expected absolute error:
$\left|\sum_{k=1}^K (P_{Y^{(k)}, A^{(k)}}(1, 0) - P_{Y^{(k)}, A^{(k)}}(0, 1))\right| \le
\mathbb{E}[|Y - A|]$. -/
theorem abs_sum_localError_diff_le_localAggEAE [Fintype 𝒳] [DecidableEq 𝒳]
    (P : Fin K → PMF (Fin N → 𝒳)) (L : Finset (Fin N)) (v : L → 𝒳)
    (W : Fin K → DiscreteChannel (Fin N → 𝒳) Bool) :
    |∑ k : Fin K, (localError10 (P k) L v (W k) - localError01 (P k) L v (W k))| ≤
      localAggEAE P L v W := by
  have hsum : ∑ k : Fin K, (localError10 (P k) L v (W k) - localError01 (P k) L v (W k)) =
      ∑ Z : Fin K → (Fin N → 𝒳) × Bool,
        prodTypeDist (localJointDist P W) Z * ∑ k : Fin K, localDiffTerm L v (Z k) := by
    calc ∑ k : Fin K, (localError10 (P k) L v (W k) - localError01 (P k) L v (W k))
        = ∑ k : Fin K, ∑ Z : Fin K → (Fin N → 𝒳) × Bool,
            prodTypeDist (localJointDist P W) Z * localDiffTerm L v (Z k) :=
          Finset.sum_congr rfl fun k _ ↦ by
            rw [sum_prodTypeDist_localJoint_marginal P W k (fun xy ↦ localDiffTerm L v xy),
              sum_localJoint_localDiffTerm]
      _ = ∑ Z : Fin K → (Fin N → 𝒳) × Bool,
            prodTypeDist (localJointDist P W) Z * ∑ k : Fin K, localDiffTerm L v (Z k) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun Z _ ↦ (Finset.mul_sum _ _ _).symm
  rw [hsum, localAggEAE_eq_sum_prodTypeDist]
  refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun Z _ ↦ ?_)
  rw [abs_mul, abs_of_nonneg
    (prodTypeDist_nonneg (fun k xy ↦ (isProbDist_localJoint P W k).nonneg xy) Z)]

/-- Sufficient condition (for all `K`) for exact i.i.d. tightness `localAggEAE = K * P_e`:
vanishing of either `localError10` or `localError01`. -/
theorem localAggEAE_iid_eq_mul_localErrorProb_of_or [Fintype 𝒳] [DecidableEq 𝒳]
    (P₀ : PMF (Fin N → 𝒳)) (L : Finset (Fin N)) (v : L → 𝒳)
    (W₀ : DiscreteChannel (Fin N → 𝒳) Bool)
    (hor : localError10 P₀ L v W₀ = 0 ∨ localError01 P₀ L v W₀ = 0) :
    localAggEAE (fun _ : Fin K ↦ P₀) L v (fun _ ↦ W₀) =
      (K : ℝ) * localErrorProb P₀ L v W₀ := by
  have hub := localAggEAE_le_sum_localErrorProb (fun _ : Fin K ↦ P₀) L v (fun _ ↦ W₀)
  have hlb := abs_sum_localError_diff_le_localAggEAE (fun _ : Fin K ↦ P₀) L v (fun _ ↦ W₀)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hub hlb
  have hlow : (K : ℝ) * localErrorProb P₀ L v W₀ ≤
      localAggEAE (fun _ : Fin K ↦ P₀) L v (fun _ ↦ W₀) := by
    rcases hor with h10 | h01
    · have habs : |(K : ℝ) * (localError10 P₀ L v W₀ - localError01 P₀ L v W₀)| =
          (K : ℝ) * localErrorProb P₀ L v W₀ := by
        rw [h10, zero_sub, abs_mul, abs_neg, abs_of_nonneg (Nat.cast_nonneg K),
          abs_of_nonneg (localError01_nonneg P₀ L v W₀), ← localError10_add_localError01,
          h10, zero_add]
      linarith
    · have habs : |(K : ℝ) * (localError10 P₀ L v W₀ - localError01 P₀ L v W₀)| =
          (K : ℝ) * localErrorProb P₀ L v W₀ := by
        rw [h01, sub_zero, abs_mul, abs_of_nonneg (Nat.cast_nonneg K),
          abs_of_nonneg (localError10_nonneg P₀ L v W₀), ← localError10_add_localError01,
          h01, add_zero]
      linarith
  exact le_antisymm hub hlow

/-- Sharp i.i.d. tightness criterion: for `2 ≤ K` i.i.d. users,
`localAggEAE = K * localErrorProb` if and only if either `localError10 = 0` or
`localError01 = 0`. -/
theorem localAggEAE_iid_eq_mul_localErrorProb_iff [Fintype 𝒳] [DecidableEq 𝒳] (hK : 2 ≤ K)
    (P₀ : PMF (Fin N → 𝒳)) (L : Finset (Fin N)) (v : L → 𝒳)
    (W₀ : DiscreteChannel (Fin N → 𝒳) Bool) :
    localAggEAE (fun _ : Fin K ↦ P₀) L v (fun _ ↦ W₀) =
        (K : ℝ) * localErrorProb P₀ L v W₀ ↔
      localError10 P₀ L v W₀ = 0 ∨ localError01 P₀ L v W₀ = 0 := by
  refine ⟨fun heq ↦ ?_, localAggEAE_iid_eq_mul_localErrorProb_of_or P₀ L v W₀⟩
  by_contra hboth
  push Not at hboth
  have hp10_pos : 0 < localError10 P₀ L v W₀ :=
    lt_of_le_of_ne (localError10_nonneg P₀ L v W₀) (Ne.symm hboth.1)
  have hp01_pos : 0 < localError01 P₀ L v W₀ :=
    lt_of_le_of_ne (localError01_nonneg P₀ L v W₀) (Ne.symm hboth.2)
  have hex1 : ∃ x₁ : Fin N → 𝒳,
      localQueryAns L v x₁ = false ∧ 0 < (P₀ x₁).toReal * (W₀ x₁ true).toReal := by
    by_contra! hno
    have hle : localError10 P₀ L v W₀ ≤ 0 := by
      rw [localError10_def]
      refine Finset.sum_nonpos fun x _ ↦ ?_
      split_ifs with hx
      · exact hno x hx
      · exact le_rfl
    linarith
  have hex2 : ∃ x₂ : Fin N → 𝒳,
      localQueryAns L v x₂ = true ∧ 0 < (P₀ x₂).toReal * (W₀ x₂ false).toReal := by
    by_contra! hno
    have hle : localError01 P₀ L v W₀ ≤ 0 := by
      rw [localError01_def]
      refine Finset.sum_nonpos fun x _ ↦ ?_
      split_ifs with hx
      · exact hno x hx
      · exact le_rfl
    linarith
  obtain ⟨x₁, hx₁_q, hx₁_pos⟩ := hex1
  obtain ⟨x₂, hx₂_q, hx₂_pos⟩ := hex2
  let P := fun _ : Fin K ↦ P₀
  let W := fun _ : Fin K ↦ W₀
  let F := localJointDist P W
  let i₀ : Fin K := ⟨0, by omega⟩
  let i₁ : Fin K := ⟨1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  let Z₀ : Fin K → (Fin N → 𝒳) × Bool := fun k ↦ if k = i₀ then (x₁, true) else (x₂, false)
  have hwt_pos : 0 < prodTypeDist F Z₀ := by
    rw [prodTypeDist_apply]
    refine Finset.prod_pos fun k _ ↦ ?_
    dsimp [F, localJointDist, Z₀]
    split_ifs <;> assumption
  let gap : (Fin K → (Fin N → 𝒳) × Bool) → ℝ := fun Z ↦
    prodTypeDist F Z * ((∑ k : Fin K, |localDiffTerm L v (Z k)|) -
      |∑ k : Fin K, localDiffTerm L v (Z k)|)
  have hgap_nn : ∀ Z, 0 ≤ gap Z := fun Z ↦
    mul_nonneg (prodTypeDist_nonneg (fun k xy ↦ (isProbDist_localJoint P W k).nonneg xy) Z)
      (sub_nonneg.mpr (Finset.abs_sum_le_sum_abs _ _))
  have hsum_gap : ∑ Z : Fin K → (Fin N → 𝒳) × Bool, gap Z = 0 := by
    have h1 :
        ∑ Z : Fin K → (Fin N → 𝒳) × Bool,
            prodTypeDist F Z * (∑ k : Fin K, |localDiffTerm L v (Z k)|) =
          (K : ℝ) * localErrorProb P₀ L v W₀ := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      dsimp only [F]
      simp_rw [sum_prodTypeDist_localJoint_marginal P W _ (fun xy ↦ |localDiffTerm L v xy|),
        sum_localJoint_abs_localDiffTerm]
      dsimp only [P, W]
      simp [Finset.sum_const, nsmul_eq_mul]
    simp_rw [gap, mul_sub, Finset.sum_sub_distrib, h1]
    dsimp only [F, P, W]
    rw [← localAggEAE_eq_sum_prodTypeDist]
    linarith
  have hZ₀_gap : gap Z₀ = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun Z _ ↦ hgap_nn Z).mp hsum_gap Z₀ (Finset.mem_univ Z₀)
  have hZ₀_eq : ∑ k : Fin K, |localDiffTerm L v (Z₀ k)| =
      |∑ k : Fin K, localDiffTerm L v (Z₀ k)| := by
    have h0 := (mul_eq_zero.mp hZ₀_gap).resolve_left hwt_pos.ne'
    linarith
  let s : Finset (Fin K) := (Finset.univ.erase i₀).erase i₁
  have hi₁_mem : i₁ ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hi₀₁.symm, Finset.mem_univ i₁⟩
  have hsplit : ∀ g : Fin K → ℝ, ∑ k : Fin K, g k = g i₀ + g i₁ + ∑ k ∈ s, g k := fun g ↦ by
    rw [← Finset.add_sum_erase Finset.univ g (Finset.mem_univ i₀),
      ← Finset.add_sum_erase (Finset.univ.erase i₀) g hi₁_mem]
    ring
  have hd0 : localDiffTerm L v (Z₀ i₀) = 1 := by
    simp [Z₀, localDiffTerm, localQueryAnsReal_def, hx₁_q]
  have hd1 : localDiffTerm L v (Z₀ i₁) = -1 := by
    simp [Z₀, hi₀₁.symm, localDiffTerm, localQueryAnsReal_def, hx₂_q]
  rw [hsplit (fun k ↦ |localDiffTerm L v (Z₀ k)|), hsplit (fun k ↦ localDiffTerm L v (Z₀ k)),
    hd0, hd1] at hZ₀_eq
  have hsum_lhs : (1 : ℝ) + -1 + ∑ k ∈ s, localDiffTerm L v (Z₀ k) =
      ∑ k ∈ s, localDiffTerm L v (Z₀ k) := by ring
  rw [hsum_lhs] at hZ₀_eq
  norm_num at hZ₀_eq
  have htail : |∑ k ∈ s, localDiffTerm L v (Z₀ k)| ≤ ∑ k ∈ s, |localDiffTerm L v (Z₀ k)| :=
    Finset.abs_sum_le_sum_abs _ _
  linarith

/-- For `localMech1`, `localError10` vanishes when `1 / 2 < overlapMismatchProb P₀ L S v`. -/
theorem localError10_localMech1_eq_zero_of_gt_half [Fintype 𝒳] [DecidableEq 𝒳]
    (P₀ : PMF (Fin N → 𝒳)) (L S : Finset (Fin N)) (v : L → 𝒳)
    (hE : 1 / 2 < overlapMismatchProb P₀ L S v) :
    localError10 P₀ L v (localMech1 P₀ L S v) = 0 := by
  rw [localError10_def]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  split_ifs with hq
  · rw [toReal_localMech1_true, localMech1Prob_def]
    split_ifs with hcond
    · exact absurd hcond.2 (not_le.mpr hE)
    · exact mul_zero _
  · rfl

/-- For `localMech1`, `localError10` vanishes when `overlapMismatchProb P₀ L S v = 0`. -/
theorem localError10_localMech1_eq_zero_of_overlapMismatchProb_eq_zero [Fintype 𝒳] [DecidableEq 𝒳]
    (P₀ : PMF (Fin N → 𝒳)) (L S : Finset (Fin N)) (v : L → 𝒳)
    (hE : overlapMismatchProb P₀ L S v = 0) :
    localError10 P₀ L v (localMech1 P₀ L S v) = 0 := by
  rw [localError10_def]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  split_ifs with hq
  · by_cases hP : (P₀ x).toReal = 0
    · simp [hP]
    · have hov_ne0 : marginalPMF P₀ S (S.restrict x) ≠ 0 := by
        intro h0
        apply hP
        have hle : P₀ x ≤ marginalPMF P₀ S (S.restrict x) := by
          rw [marginalPMF_def, PMF.map_apply, tsum_fintype]
          calc P₀ x = @ite ℝ≥0∞ (S.restrict x = S.restrict x) (Classical.propDecidable _)
                (P₀ x) 0 := by simp
            _ ≤ ∑ x' : Fin N → 𝒳, @ite ℝ≥0∞ (S.restrict x = S.restrict x')
                  (Classical.propDecidable _) (P₀ x') 0 :=
                Finset.single_le_sum (f := fun x' ↦ @ite ℝ≥0∞ (S.restrict x = S.restrict x')
                  (Classical.propDecidable _) (P₀ x') 0) (fun _ _ ↦ zero_le) (Finset.mem_univ x)
        have hPx0 : P₀ x = 0 := le_antisymm (hle.trans_eq h0) zero_le
        simp [hPx0]
      have hov_pos : 0 < blockProb P₀ S (S.restrict x) := by
        rw [blockProb_def]
        exact ENNReal.toReal_pos hov_ne0 ((marginalPMF P₀ S).apply_ne_top _)
      have hfil_sum :
          ∑ xS : S → 𝒳 with restrictStoOverlap L S xS ≠ restrictRefOverlap L S v,
              blockProb P₀ S xS = 0 := by
        rwa [← overlapMismatchProb_eq_sum_filter P₀ L S v]
      have hmatch_ov : (overlapLocs L S).restrict x = restrictRefOverlap L S v := by
        by_contra hne
        have hmem : S.restrict x ∈ Finset.univ.filter
            (fun xS : S → 𝒳 ↦ restrictStoOverlap L S xS ≠ restrictRefOverlap L S v) := by
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ _, by rwa [restrictStoOverlap_restrict]⟩
        have hle := Finset.single_le_sum (fun xS _ ↦ blockProb_nonneg P₀ S xS) hmem
        linarith
      have hns_ne : (nonSensitiveQueryLocs L S).restrict x ≠ restrictRefNonSensitive L S v := by
        intro hns
        have hL : L.restrict x = v :=
          (restrict_eq_iff_sdiff_and_inter L S v x).mpr ⟨hns, hmatch_ov⟩
        have hqt : localQueryAns L v x = true := (localQueryAns_eq_true_iff L v x).mpr hL
        exact Bool.false_ne_true (hq.symm.trans hqt)
      rw [toReal_localMech1_true, localMech1Prob_def]
      split_ifs with hcond
      · exact absurd hcond.1 hns_ne
      · exact mul_zero _
  · rfl

/-- For `localMech1`, `localError10` vanishes when `minCondBlockProb ... = 0`. -/
theorem localError10_localMech1_eq_zero_of_minCondBlockProb_eq_zero [Fintype 𝒳] [DecidableEq 𝒳]
    (P₀ : PMF (Fin N → 𝒳)) (L S : Finset (Fin N)) (v : L → 𝒳)
    (hmin :
      minCondBlockProb P₀ (nonSensitiveQueryLocs L S) S (restrictRefNonSensitive L S v) = 0) :
    localError10 P₀ L v (localMech1 P₀ L S v) = 0 := by
  rw [localError10_def]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  split_ifs with hq
  · rw [toReal_localMech1_true, localMech1Prob_def]
    split_ifs with hcond
    · rw [dependenceRatio_def, hcond.1, hmin, zero_div, mul_zero]
    · exact mul_zero _
  · rfl

/-- For `localMech2`, `localError01` vanishes when `overlapMismatchProb P₀ L S v ≤ 1 / 2`. -/
theorem localError01_localMech2_eq_zero_of_le_half [Fintype 𝒳] [DecidableEq 𝒳]
    (P₀ : PMF (Fin N → 𝒳)) (L S : Finset (Fin N)) (v : L → 𝒳)
    (hE : overlapMismatchProb P₀ L S v ≤ 1 / 2) :
    localError01 P₀ L v (localMech2 P₀ L S v) = 0 := by
  rw [localError01_def]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  split_ifs with hq
  · have hL : L.restrict x = v := (localQueryAns_eq_true_iff L v x).mp hq
    have hns := ((restrict_eq_iff_sdiff_and_inter L S v x).mp hL).1
    rw [toReal_localMech2_false, localMech2Prob_def]
    split_ifs with hcond
    · rw [sub_self, mul_zero]
    · exact absurd ⟨hns, hE⟩ hcond
  · rfl

/-- When $\mathcal{E} > 1/2$, i.i.d. users under `localMech1` achieve exact equality
`localAggEAE = K * localErrorProb`. -/
theorem localAggEAE_iid_localMech1_eq_of_gt_half [Fintype 𝒳] [DecidableEq 𝒳]
    (P₀ : PMF (Fin N → 𝒳)) (L S : Finset (Fin N)) (v : L → 𝒳)
    (hE : 1 / 2 < overlapMismatchProb P₀ L S v) :
    localAggEAE (fun _ : Fin K ↦ P₀) L v (fun _ ↦ localMech1 P₀ L S v) =
      (K : ℝ) * localErrorProb P₀ L v (localMech1 P₀ L S v) :=
  localAggEAE_iid_eq_mul_localErrorProb_of_or P₀ L v (localMech1 P₀ L S v)
    (Or.inl (localError10_localMech1_eq_zero_of_gt_half P₀ L S v hE))

/-- When $\mathcal{E} = 0$, i.i.d. users under `localMech1` achieve exact equality
`localAggEAE = K * localErrorProb`. -/
theorem localAggEAE_iid_localMech1_eq_of_overlapMismatchProb_eq_zero [Fintype 𝒳] [DecidableEq 𝒳]
    (P₀ : PMF (Fin N → 𝒳)) (L S : Finset (Fin N)) (v : L → 𝒳)
    (hE : overlapMismatchProb P₀ L S v = 0) :
    localAggEAE (fun _ : Fin K ↦ P₀) L v (fun _ ↦ localMech1 P₀ L S v) =
      (K : ℝ) * localErrorProb P₀ L v (localMech1 P₀ L S v) :=
  localAggEAE_iid_eq_mul_localErrorProb_of_or P₀ L v (localMech1 P₀ L S v)
    (Or.inl (localError10_localMech1_eq_zero_of_overlapMismatchProb_eq_zero P₀ L S v hE))

/-- When `minCondBlockProb P₀ (nonSensitiveQueryLocs L S) S (restrictRefNonSensitive L S v) = 0`,
i.i.d. users under `localMech1` achieve exact equality `localAggEAE = K * localErrorProb`. -/
theorem localAggEAE_iid_localMech1_eq_of_minCondBlockProb_eq_zero [Fintype 𝒳] [DecidableEq 𝒳]
    (P₀ : PMF (Fin N → 𝒳)) (L S : Finset (Fin N)) (v : L → 𝒳)
    (hmin :
      minCondBlockProb P₀ (nonSensitiveQueryLocs L S) S (restrictRefNonSensitive L S v) = 0) :
    localAggEAE (fun _ : Fin K ↦ P₀) L v (fun _ ↦ localMech1 P₀ L S v) =
      (K : ℝ) * localErrorProb P₀ L v (localMech1 P₀ L S v) :=
  localAggEAE_iid_eq_mul_localErrorProb_of_or P₀ L v (localMech1 P₀ L S v)
    (Or.inl (localError10_localMech1_eq_zero_of_minCondBlockProb_eq_zero P₀ L S v hmin))

/-- When $\mathcal{E} \le 1/2$, i.i.d. users under `localMech2` achieve exact equality
`localAggEAE = K * localErrorProb`. -/
theorem localAggEAE_iid_localMech2_eq_of_le_half [Fintype 𝒳] [DecidableEq 𝒳]
    (P₀ : PMF (Fin N → 𝒳)) (L S : Finset (Fin N)) (v : L → 𝒳)
    (hE : overlapMismatchProb P₀ L S v ≤ 1 / 2) :
    localAggEAE (fun _ : Fin K ↦ P₀) L v (fun _ ↦ localMech2 P₀ L S v) =
      (K : ℝ) * localErrorProb P₀ L v (localMech2 P₀ L S v) :=
  localAggEAE_iid_eq_mul_localErrorProb_of_or P₀ L v (localMech2 P₀ L S v)
    (Or.inr (localError01_localMech2_eq_zero_of_le_half P₀ L S v hE))

end Proposition1AggEAE

end Papers.arxiv_2202_01806
end
end
