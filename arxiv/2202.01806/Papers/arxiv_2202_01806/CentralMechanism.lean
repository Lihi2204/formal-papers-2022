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

public import Papers.arxiv_2202_01806.Defs
public import PaperLib.InformationTheory.Entropy.Shannon

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Centralized Privacy Mechanism and Utility Analysis

Formalization of the core centralized count-query mechanism analysis from `arXiv:2202.01806v1`
(Section IV.B, Appendices E–F):

- Probability decomposition identities for `datasetPMF`, `aggAnsPMF`, `sensitiveMatrixPMF`,
  `aggSensitiveJointPMF`, and `centralCondProb`.
- Theorem 4 (`centralMech_isCentrallyPerfectlyPrivate`), implication to per-user centralized
  perfect privacy (`isCentrallyPerUserPrivate_of_isCentrallyPerfectlyPrivate`,
  `centralMech_isCentrallyPerUserPrivate`), and the three `centralDependenceRatio` regimes.
- Theorem 5 (`centralEAE_centralMech_eq`, `centralEAE_centralMech_eq_sum`): exact expected
  absolute error of `centralMech`.

## Source correspondence

- `main.tex`: Section IV-B (`\subsection{Centralized Mechanism}`,
  `main.tex:463-503`), Equations `(11)`–`(14)`, Theorem 4
  (Appendix E, `main.tex:943-961`), and Theorem 5 (Appendix F, `main.tex:963-978`).

## Formalization Notes

- Appendix E (`main.tex:957`) drops the diagonal term
  $\min_w P_{A \mid \mathbf{X}_{\mathcal{S}}}(y \mid w)$ and replaces it with $1$; the exact
  marginal formula is
  $P_A(y)(1 - \sum_a \min_w P_{A \mid \mathbf{X}_{\mathcal{S}}}(a \mid w)) +
  \min_w P_{A \mid \mathbf{X}_{\mathcal{S}}}(y \mid w)$.
- Line `493` writes $P_A(a)$ for the off-diagonal probability $P_A(y)$ when $R_c = 0$.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory

namespace Papers.arxiv_2202_01806

/-! ### Probability Decomposition Helpers -/

section ProbabilityDecomposition

variable {K N : ℕ} {𝒳 : Type*}

/-- Pointwise real-valued evaluation of `datasetPMF P X` as a product over users. -/
theorem toReal_datasetPMF_apply [Fintype 𝒳] (P : Fin K → PMF (Fin N → 𝒳))
    (X : Fin K → (Fin N → 𝒳)) :
    (datasetPMF P X).toReal = ∏ k : Fin K, (P k (X k)).toReal := by
  rw [datasetPMF_def, toReal_prodPMF_apply]

/-- Pointwise real-valued evaluation of `aggAnsPMF P L v a` as a sum over datasets. -/
theorem toReal_aggAnsPMF_apply [Fintype 𝒳] [DecidableEq 𝒳] (P : Fin K → PMF (Fin N → 𝒳))
    (L : Finset (Fin N)) (v : L → 𝒳) (a : Fin (K + 1)) :
    (aggAnsPMF P L v a).toReal =
      ∑ X : Fin K → (Fin N → 𝒳),
        if aggQueryAns L v X = a then (datasetPMF P X).toReal else 0 := by
  rw [aggAnsPMF_def, PMF.map_apply, tsum_fintype,
    ENNReal.toReal_sum fun X _ ↦ by
      split_ifs <;> [exact (datasetPMF P).apply_ne_top X; exact ENNReal.zero_ne_top]]
  refine Finset.sum_congr rfl fun X _ ↦ ?_
  by_cases h : aggQueryAns L v X = a
  · simp [← h]
  · simp [h, Ne.symm h]

/-- Pointwise real-valued evaluation of `sensitiveMatrixPMF P S xS` as a sum over datasets. -/
theorem toReal_sensitiveMatrixPMF_apply [Fintype 𝒳] [DecidableEq 𝒳]
    (P : Fin K → PMF (Fin N → 𝒳)) (S : Finset (Fin N)) (xS : Fin K → (S → 𝒳)) :
    (sensitiveMatrixPMF P S xS).toReal =
      ∑ X : Fin K → (Fin N → 𝒳),
        if sensitiveMatrix S X = xS then (datasetPMF P X).toReal else 0 := by
  rw [sensitiveMatrixPMF_def, PMF.map_apply, tsum_fintype,
    ENNReal.toReal_sum fun X _ ↦ by
      split_ifs <;> [exact (datasetPMF P).apply_ne_top X; exact ENNReal.zero_ne_top]]
  refine Finset.sum_congr rfl fun X _ ↦ ?_
  by_cases h : sensitiveMatrix S X = xS
  · simp [← h]
  · simp [h, Ne.symm h]

/-- Pointwise real-valued evaluation of `aggSensitiveJointPMF P L S v (a, xS)`. -/
theorem toReal_aggSensitiveJointPMF_apply [Fintype 𝒳] [DecidableEq 𝒳]
    (P : Fin K → PMF (Fin N → 𝒳)) (L S : Finset (Fin N)) (v : L → 𝒳)
    (a : Fin (K + 1)) (xS : Fin K → (S → 𝒳)) :
    (aggSensitiveJointPMF P L S v (a, xS)).toReal =
      ∑ X : Fin K → (Fin N → 𝒳),
        if aggQueryAns L v X = a ∧ sensitiveMatrix S X = xS then
          (datasetPMF P X).toReal
        else 0 := by
  rw [aggSensitiveJointPMF_def, PMF.map_apply, tsum_fintype,
    ENNReal.toReal_sum fun X _ ↦ by
      split_ifs <;> [exact (datasetPMF P).apply_ne_top X; exact ENNReal.zero_ne_top]]
  refine Finset.sum_congr rfl fun X _ ↦ ?_
  by_cases h : aggQueryAns L v X = a ∧ sensitiveMatrix S X = xS
  · have heq : (a, xS) = (aggQueryAns L v X, sensitiveMatrix S X) := Prod.ext h.1.symm h.2.symm
    simp [h, heq]
  · have hne : (a, xS) ≠ (aggQueryAns L v X, sensitiveMatrix S X) :=
      fun heq ↦ h ⟨(Prod.mk.inj heq).1.symm, (Prod.mk.inj heq).2.symm⟩
    simp [h, hne]

private lemma map_fst_aggSensitiveJointPMF [Fintype 𝒳] [DecidableEq 𝒳]
    (P : Fin K → PMF (Fin N → 𝒳)) (L S : Finset (Fin N)) (v : L → 𝒳) :
    (aggSensitiveJointPMF P L S v).map Prod.fst = aggAnsPMF P L v := by
  rw [aggSensitiveJointPMF_def, aggAnsPMF_def, PMF.map_comp]; rfl

private lemma map_snd_aggSensitiveJointPMF [Fintype 𝒳] [DecidableEq 𝒳]
    (P : Fin K → PMF (Fin N → 𝒳)) (L S : Finset (Fin N)) (v : L → 𝒳) :
    (aggSensitiveJointPMF P L S v).map Prod.snd = sensitiveMatrixPMF P S := by
  rw [aggSensitiveJointPMF_def, sensitiveMatrixPMF_def, PMF.map_comp]; rfl

private lemma sum_toReal_aggSensitiveJointPMF_fst [Fintype 𝒳] [DecidableEq 𝒳]
    (P : Fin K → PMF (Fin N → 𝒳)) (L S : Finset (Fin N)) (v : L → 𝒳) (a : Fin (K + 1)) :
    ∑ xS : Fin K → (S → 𝒳), (aggSensitiveJointPMF P L S v (a, xS)).toReal =
      (aggAnsPMF P L v a).toReal := by
  rw [← map_fst_aggSensitiveJointPMF P L S v, PMF.map_fst_apply_fintype,
    ENNReal.toReal_sum fun xS _ ↦ (aggSensitiveJointPMF P L S v).apply_ne_top (a, xS)]

private lemma sum_toReal_aggSensitiveJointPMF_snd [Fintype 𝒳] [DecidableEq 𝒳]
    (P : Fin K → PMF (Fin N → 𝒳)) (L S : Finset (Fin N)) (v : L → 𝒳)
    (xS : Fin K → (S → 𝒳)) :
    ∑ a : Fin (K + 1), (aggSensitiveJointPMF P L S v (a, xS)).toReal =
      (sensitiveMatrixPMF P S xS).toReal := by
  rw [← map_snd_aggSensitiveJointPMF P L S v, PMF.map_snd_apply_fintype,
    ENNReal.toReal_sum fun a _ ↦ (aggSensitiveJointPMF P L S v).apply_ne_top (a, xS)]

private lemma aggSensitiveJointPMF_eq_zero_of_toReal_sensitiveMatrixPMF_eq_zero
    [Fintype 𝒳] [DecidableEq 𝒳] (P : Fin K → PMF (Fin N → 𝒳)) (L S : Finset (Fin N))
    (v : L → 𝒳) (a : Fin (K + 1)) {xS : Fin K → (S → 𝒳)}
    (hxS : (sensitiveMatrixPMF P S xS).toReal = 0) :
    aggSensitiveJointPMF P L S v (a, xS) = 0 := by
  have hsum : ∑ a' : Fin (K + 1), (aggSensitiveJointPMF P L S v (a', xS)).toReal = 0 := by
    rw [sum_toReal_aggSensitiveJointPMF_snd, hxS]
  have h0 : (aggSensitiveJointPMF P L S v (a, xS)).toReal = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ ENNReal.toReal_nonneg).mp hsum a
      (Finset.mem_univ a)
  exact ((ENNReal.toReal_eq_zero_iff _).mp h0).resolve_right
    ((aggSensitiveJointPMF P L S v).apply_ne_top (a, xS))

/-- Joint probability factorization
$P_{A, \mathbf{X}_{\mathcal{S}}}(a, x_{\mathcal{S}}) =
P_{\mathbf{X}_{\mathcal{S}}}(x_{\mathcal{S}}) P_{A \mid \mathbf{X}_{\mathcal{S}}}(a \mid
x_{\mathcal{S}})$. -/
theorem toReal_aggSensitiveJointPMF_eq_mul_centralCondProb [Fintype 𝒳] [DecidableEq 𝒳]
    (P : Fin K → PMF (Fin N → 𝒳)) (L S : Finset (Fin N)) (v : L → 𝒳)
    (a : Fin (K + 1)) (xS : Fin K → (S → 𝒳)) :
    (aggSensitiveJointPMF P L S v (a, xS)).toReal =
      (sensitiveMatrixPMF P S xS).toReal * centralCondProb P L S v a xS := by
  rw [centralCondProb_def]
  by_cases hxS : (sensitiveMatrixPMF P S xS).toReal = 0
  · simp [hxS, aggSensitiveJointPMF_eq_zero_of_toReal_sensitiveMatrixPMF_eq_zero P L S v a hxS]
  · exact (mul_div_cancel₀ _ hxS).symm

/-- Conditional probabilities `centralCondProb` sum to `1` on any supported `xS`. -/
theorem sum_centralCondProb [Fintype 𝒳] [DecidableEq 𝒳] (P : Fin K → PMF (Fin N → 𝒳))
    (L S : Finset (Fin N)) (v : L → 𝒳) {xS : Fin K → (S → 𝒳)}
    (hxS : sensitiveMatrixPMF P S xS ≠ 0) :
    ∑ a : Fin (K + 1), centralCondProb P L S v a xS = 1 := by
  have hxS' : (sensitiveMatrixPMF P S xS).toReal ≠ 0 := fun h0 ↦
    hxS (((ENNReal.toReal_eq_zero_iff _).mp h0).resolve_right
      ((sensitiveMatrixPMF P S).apply_ne_top xS))
  simp only [centralCondProb_def, ← Finset.sum_div, sum_toReal_aggSensitiveJointPMF_snd]
  exact div_self hxS'

private lemma centralMinCondProb_eq_zero_of_centralCondProb_eq_zero [Fintype 𝒳] [DecidableEq 𝒳]
    (P : Fin K → PMF (Fin N → 𝒳)) (L S : Finset (Fin N)) (v : L → 𝒳) (a : Fin (K + 1))
    {xS : Fin K → (S → 𝒳)} (hxS : sensitiveMatrixPMF P S xS ≠ 0)
    (h0 : centralCondProb P L S v a xS = 0) :
    centralMinCondProb P L S v a = 0 :=
  le_antisymm (h0 ▸ centralMinCondProb_le_of_ne_zero P L S v a hxS)
    (centralMinCondProb_nonneg P L S v a)

private lemma sum_datasetPMF_mul_eq_sum_aggSensitiveJointPMF [Fintype 𝒳] [DecidableEq 𝒳]
    (P : Fin K → PMF (Fin N → 𝒳)) (L S : Finset (Fin N)) (v : L → 𝒳)
    (g : Fin (K + 1) → (Fin K → (S → 𝒳)) → ℝ) :
    ∑ X : Fin K → (Fin N → 𝒳),
        (datasetPMF P X).toReal * g (aggQueryAns L v X) (sensitiveMatrix S X) =
      ∑ a : Fin (K + 1), ∑ xS : Fin K → (S → 𝒳),
        (aggSensitiveJointPMF P L S v (a, xS)).toReal * g a xS := by
  have hrhs :
      ∑ a : Fin (K + 1), ∑ xS : Fin K → (S → 𝒳),
          (aggSensitiveJointPMF P L S v (a, xS)).toReal * g a xS =
        ∑ a : Fin (K + 1), ∑ xS : Fin K → (S → 𝒳), ∑ X : Fin K → (Fin N → 𝒳),
          if aggQueryAns L v X = a ∧ sensitiveMatrix S X = xS then
            (datasetPMF P X).toReal * g a xS
          else 0 := by
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun xS _ ↦ ?_
    rw [toReal_aggSensitiveJointPMF_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun X _ ↦ ?_
    by_cases h : aggQueryAns L v X = a ∧ sensitiveMatrix S X = xS <;> simp [h]
  rw [hrhs]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin K → (S → 𝒳))))
    (t := (Finset.univ : Finset (Fin K → (Fin N → 𝒳))))]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun X _ ↦ ?_
  symm
  rw [Finset.sum_eq_single (aggQueryAns L v X)]
  · rw [Finset.sum_eq_single (sensitiveMatrix S X)]
    · simp
    · intro xS _ hxS; simp [hxS.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro a _ ha; refine Finset.sum_eq_zero fun xS _ ↦ ?_; simp [ha.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma toReal_aggSensitiveJointPMF_mul_one_sub_ratio [Fintype 𝒳] [DecidableEq 𝒳]
    (P : Fin K → PMF (Fin N → 𝒳)) (L S : Finset (Fin N)) (v : L → 𝒳)
    (a : Fin (K + 1)) (xS : Fin K → (S → 𝒳)) :
    (aggSensitiveJointPMF P L S v (a, xS)).toReal *
        (1 - centralDependenceRatio P L S v a xS) =
      (aggSensitiveJointPMF P L S v (a, xS)).toReal -
        (sensitiveMatrixPMF P S xS).toReal * centralMinCondProb P L S v a := by
  rw [toReal_aggSensitiveJointPMF_eq_mul_centralCondProb, centralDependenceRatio_def]
  by_cases hxS : sensitiveMatrixPMF P S xS = 0
  · simp [hxS]
  · by_cases hc : centralCondProb P L S v a xS = 0
    · have hmin := centralMinCondProb_eq_zero_of_centralCondProb_eq_zero P L S v a hxS hc
      simp [hc, hmin]
    · field_simp

private lemma toReal_aggSensitiveJointPMF_mul_ratio [Fintype 𝒳] [DecidableEq 𝒳]
    (P : Fin K → PMF (Fin N → 𝒳)) (L S : Finset (Fin N)) (v : L → 𝒳)
    (a : Fin (K + 1)) (xS : Fin K → (S → 𝒳)) :
    (aggSensitiveJointPMF P L S v (a, xS)).toReal * centralDependenceRatio P L S v a xS =
      (sensitiveMatrixPMF P S xS).toReal * centralMinCondProb P L S v a := by
  have h := toReal_aggSensitiveJointPMF_mul_one_sub_ratio P L S v a xS
  linarith

end ProbabilityDecomposition

/-! ### Theorem 4, Per-User Privacy, and Dependence Ratio Regimes -/

section Theorem4AndRegimes

variable {K N : ℕ} {𝒳 : Type*}

private lemma toReal_map_channelJointPMF_central [Fintype 𝒳] (P : Fin K → PMF (Fin N → 𝒳))
    (S : Finset (Fin N)) (W : DiscreteChannel (Fin K → (Fin N → 𝒳)) (Fin (K + 1)))
    (y : Fin (K + 1)) (xS : Fin K → (S → 𝒳))
    [∀ X : Fin K → (Fin N → 𝒳), Decidable (sensitiveMatrix S X = xS)] :
    ((channelJointPMF (datasetPMF P) W).map
        (fun p ↦ (p.2, sensitiveMatrix S p.1)) (y, xS)).toReal =
      ∑ X : Fin K → (Fin N → 𝒳),
        if sensitiveMatrix S X = xS then (datasetPMF P X).toReal * (W X y).toReal else 0 := by
  classical
  calc ((channelJointPMF (datasetPMF P) W).map
          (fun p ↦ (p.2, sensitiveMatrix S p.1)) (y, xS)).toReal
      = (∑ X : Fin K → (Fin N → 𝒳),
          if sensitiveMatrix S X = xS then datasetPMF P X * W X y else 0).toReal := by
          rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
          refine congrArg ENNReal.toReal (Finset.sum_congr rfl fun X _ ↦ ?_)
          rw [Finset.sum_eq_single y]
          · by_cases hX : sensitiveMatrix S X = xS
            · simp [channelJointPMF_apply, hX]
            · have hne : (y, xS) ≠ (y, sensitiveMatrix S X) :=
                fun heq ↦ hX (Prod.mk.inj heq).2.symm
              simp [hX, hne]
          · intro b _ hb
            have hne : (y, xS) ≠ (b, sensitiveMatrix S X) :=
              fun heq ↦ hb (Prod.mk.inj heq).1.symm
            simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
    _ = ∑ X : Fin K → (Fin N → 𝒳),
          if sensitiveMatrix S X = xS then (datasetPMF P X).toReal * (W X y).toReal else 0 := by
          rw [ENNReal.toReal_sum fun X _ ↦ by
            split_ifs
            · exact ENNReal.mul_ne_top ((datasetPMF P).apply_ne_top X) ((W X).apply_ne_top y)
            · exact ENNReal.zero_ne_top]
          refine Finset.sum_congr rfl fun X _ ↦ ?_
          split_ifs <;> [exact ENNReal.toReal_mul; rfl]

private lemma toReal_centralMech_joint_eq [Fintype 𝒳] [DecidableEq 𝒳]
    (P : Fin K → PMF (Fin N → 𝒳)) (L S : Finset (Fin N)) (v : L → 𝒳)
    (y : Fin (K + 1)) (xS : Fin K → (S → 𝒳)) :
    ((channelJointPMF (datasetPMF P) (centralMech P L S v)).map
        (fun p ↦ (p.2, sensitiveMatrix S p.1)) (y, xS)).toReal =
      (sensitiveMatrixPMF P S xS).toReal *
        ((aggAnsPMF P L v y).toReal * (1 - ∑ a : Fin (K + 1), centralMinCondProb P L S v a) +
          centralMinCondProb P L S v y) := by
  rw [toReal_map_channelJointPMF_central]
  have hrewrite :
      (∑ X : Fin K → (Fin N → 𝒳),
          if sensitiveMatrix S X = xS then
            (datasetPMF P X).toReal * (centralMech P L S v X y).toReal
          else 0) =
        ∑ X : Fin K → (Fin N → 𝒳),
          (datasetPMF P X).toReal *
            (if sensitiveMatrix S X = xS then
              centralMechProb P L S v (aggQueryAns L v X) (sensitiveMatrix S X) y
            else 0) := by
    refine Finset.sum_congr rfl fun X _ ↦ ?_
    split_ifs <;> simp [toReal_centralMech_apply]
  rw [hrewrite, sum_datasetPMF_mul_eq_sum_aggSensitiveJointPMF P L S v
    (fun a w ↦ if w = xS then centralMechProb P L S v a w y else 0)]
  have hcol :
      (∑ a : Fin (K + 1), ∑ w : Fin K → (S → 𝒳),
          (aggSensitiveJointPMF P L S v (a, w)).toReal *
            (if w = xS then centralMechProb P L S v a w y else 0)) =
        ∑ a : Fin (K + 1),
          (aggSensitiveJointPMF P L S v (a, xS)).toReal * centralMechProb P L S v a xS y := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_eq_single xS]
    · simp
    · intro w _ hw; simp [hw]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hcol]
  have hterm : ∀ a : Fin (K + 1),
      (aggSensitiveJointPMF P L S v (a, xS)).toReal * centralMechProb P L S v a xS y =
        (aggAnsPMF P L v y).toReal *
            ((aggSensitiveJointPMF P L S v (a, xS)).toReal -
              (sensitiveMatrixPMF P S xS).toReal * centralMinCondProb P L S v a) +
          if a = y then
            (sensitiveMatrixPMF P S xS).toReal * centralMinCondProb P L S v y
          else 0 := fun a ↦ by
    rw [centralMechProb_def]
    by_cases hay : y = a
    · subst hay
      simp only [↓reduceIte, mul_add]
      have hr := toReal_aggSensitiveJointPMF_mul_ratio P L S v y xS
      have hmul :
          (aggSensitiveJointPMF P L S v (y, xS)).toReal *
              ((1 - (aggAnsPMF P L v y).toReal) * centralDependenceRatio P L S v y xS) =
            (1 - (aggAnsPMF P L v y).toReal) *
              ((sensitiveMatrixPMF P S xS).toReal * centralMinCondProb P L S v y) := by
        calc (aggSensitiveJointPMF P L S v (y, xS)).toReal *
                ((1 - (aggAnsPMF P L v y).toReal) * centralDependenceRatio P L S v y xS)
            = (1 - (aggAnsPMF P L v y).toReal) *
                ((aggSensitiveJointPMF P L S v (y, xS)).toReal *
                  centralDependenceRatio P L S v y xS) := by ring
          _ = (1 - (aggAnsPMF P L v y).toReal) *
                ((sensitiveMatrixPMF P S xS).toReal * centralMinCondProb P L S v y) := by rw [hr]
      rw [hmul]; ring
    · have hya : a ≠ y := Ne.symm hay
      simp only [hay, hya, ↓reduceIte, add_zero]
      have hr := toReal_aggSensitiveJointPMF_mul_one_sub_ratio P L S v a xS
      calc (aggSensitiveJointPMF P L S v (a, xS)).toReal *
              ((aggAnsPMF P L v y).toReal * (1 - centralDependenceRatio P L S v a xS))
          = (aggAnsPMF P L v y).toReal *
              ((aggSensitiveJointPMF P L S v (a, xS)).toReal *
                (1 - centralDependenceRatio P L S v a xS)) := by ring
        _ = (aggAnsPMF P L v y).toReal *
              ((aggSensitiveJointPMF P L S v (a, xS)).toReal -
                (sensitiveMatrixPMF P S xS).toReal * centralMinCondProb P L S v a) := by rw [hr]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    ← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    sum_toReal_aggSensitiveJointPMF_snd]
  ring

private lemma toReal_channelOutputPMF_centralMech [Fintype 𝒳] [DecidableEq 𝒳]
    (P : Fin K → PMF (Fin N → 𝒳)) (L S : Finset (Fin N)) (v : L → 𝒳) (y : Fin (K + 1)) :
    (channelOutputPMF (datasetPMF P) (centralMech P L S v) y).toReal =
      (aggAnsPMF P L v y).toReal * (1 - ∑ a : Fin (K + 1), centralMinCondProb P L S v a) +
        centralMinCondProb P L S v y := by
  have hsum_out :
      (channelOutputPMF (datasetPMF P) (centralMech P L S v) y).toReal =
        ∑ xS : Fin K → (S → 𝒳),
          ((channelJointPMF (datasetPMF P) (centralMech P L S v)).map
            (fun p ↦ (p.2, sensitiveMatrix S p.1)) (y, xS)).toReal := by
    rw [toReal_channelOutputPMF_apply]
    simp_rw [toReal_map_channelJointPMF_central, Finset.sum_comm
      (s := (Finset.univ : Finset (Fin K → (S → 𝒳))))
      (t := (Finset.univ : Finset (Fin K → (Fin N → 𝒳))))]
    refine Finset.sum_congr rfl fun X _ ↦ ?_
    symm
    rw [Finset.sum_eq_single (sensitiveMatrix S X)]
    · simp
    · intro xS _ hxS; simp [hxS.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum_out]
  simp_rw [toReal_centralMech_joint_eq, ← Finset.sum_mul,
    PMF.sum_toReal_eq_one (sensitiveMatrixPMF P S), one_mul]

/-- The centralized mechanism `centralMech P L S v` achieves centralized perfect privacy. -/
theorem centralMech_isCentrallyPerfectlyPrivate [Fintype 𝒳] [DecidableEq 𝒳]
    (P : Fin K → PMF (Fin N → 𝒳)) (L S : Finset (Fin N)) (v : L → 𝒳) :
    IsCentrallyPerfectlyPrivate P S (centralMech P L S v) := by
  rw [isCentrallyPerfectlyPrivate_def]
  intro y xS
  rw [toReal_centralMech_joint_eq, toReal_channelOutputPMF_centralMech, mul_comm]

/-- Centralized perfect privacy against the full sensitive matrix $\mathbf{X}_{\mathcal{S}}$
implies per-user centralized perfect privacy against each individual user's sensitive sequence
$\mathbf{X}_{\mathcal{S}}^{(k)}$. -/
theorem isCentrallyPerUserPrivate_of_isCentrallyPerfectlyPrivate [Fintype 𝒳]
    (P : Fin K → PMF (Fin N → 𝒳)) (S : Finset (Fin N))
    (W : DiscreteChannel (Fin K → (Fin N → 𝒳)) (Fin (K + 1)))
    (hpriv : IsCentrallyPerfectlyPrivate P S W) :
    IsCentrallyPerUserPrivate P S W := by
  classical
  rw [isCentrallyPerfectlyPrivate_def] at hpriv
  rw [isCentrallyPerUserPrivate_def]
  intro k y xS
  let π := (channelJointPMF (datasetPMF P) W).map (fun p ↦ (p.2, sensitiveMatrix S p.1))
  have hmap :
      (channelJointPMF (datasetPMF P) W).map (fun p ↦ (p.2, S.restrict (p.1 k))) =
        π.map (fun q ↦ (q.1, q.2 k)) := by
    dsimp [π]
    rw [PMF.map_comp]
    congr 1
    funext p
    simp [sensitiveMatrix_def]
  have hlhs :
      (((channelJointPMF (datasetPMF P) W).map (fun p ↦ (p.2, S.restrict (p.1 k))))
          (y, xS)).toReal =
        ∑ M : Fin K → (S → 𝒳), if M k = xS then (π (y, M)).toReal else 0 := by
    rw [hmap, PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, Finset.sum_comm,
      ENNReal.toReal_sum fun M _ ↦ by
        refine ENNReal.sum_ne_top.mpr fun y' _ ↦ ?_
        split_ifs <;> [exact π.apply_ne_top (y', M); exact ENNReal.zero_ne_top]]
    refine Finset.sum_congr rfl fun M _ ↦ ?_
    rw [Finset.sum_eq_single y]
    · by_cases hM : M k = xS
      · have heq : (y, xS) = (y, M k) := Prod.ext rfl hM.symm
        simp [hM, heq]
      · have hne : (y, xS) ≠ (y, M k) := fun heq ↦ hM (Prod.mk.inj heq).2.symm
        simp [hM, hne]
    · intro y' _ hy'
      have hne : (y, xS) ≠ (y', M k) := fun heq ↦ hy' (Prod.mk.inj heq).1.symm
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hmar :
      (∑ M : Fin K → (S → 𝒳), if M k = xS then (sensitiveMatrixPMF P S M).toReal else 0) =
        blockProb (P k) S xS := by
    have hproj : (sensitiveMatrixPMF P S).map (fun M ↦ M k) = marginalPMF (P k) S := by
      rw [sensitiveMatrixPMF_def, datasetPMF_def, PMF.map_comp]
      have h1 : (fun M : Fin K → (S → 𝒳) ↦ M k) ∘ sensitiveMatrix S =
          S.restrict ∘ (fun X : Fin K → (Fin N → 𝒳) ↦ X k) :=
        funext fun X ↦ by simp [sensitiveMatrix_def]
      rw [h1, ← PMF.map_comp, map_eval_prodPMF P k, marginalPMF_def]
    rw [blockProb_def, ← hproj, PMF.map_apply, tsum_fintype,
      ENNReal.toReal_sum fun M _ ↦ by
        split_ifs <;> [exact (sensitiveMatrixPMF P S).apply_ne_top M; exact ENNReal.zero_ne_top]]
    refine Finset.sum_congr rfl fun M _ ↦ ?_
    by_cases hM : M k = xS
    · simp [← hM]
    · simp [hM, Ne.symm hM]
  rw [hlhs]
  have hstep :
      (∑ M : Fin K → (S → 𝒳), if M k = xS then (π (y, M)).toReal else 0) =
        (channelOutputPMF (datasetPMF P) W y).toReal *
          ∑ M : Fin K → (S → 𝒳), if M k = xS then (sensitiveMatrixPMF P S M).toReal else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun M _ ↦ ?_
    split_ifs
    · exact hpriv y M
    · simp
  rw [hstep, hmar]

/-- `centralMech P L S v` satisfies per-user centralized perfect privacy. -/
theorem centralMech_isCentrallyPerUserPrivate [Fintype 𝒳] [DecidableEq 𝒳]
    (P : Fin K → PMF (Fin N → 𝒳)) (L S : Finset (Fin N)) (v : L → 𝒳) :
    IsCentrallyPerUserPrivate P S (centralMech P L S v) :=
  isCentrallyPerUserPrivate_of_isCentrallyPerfectlyPrivate P S (centralMech P L S v)
    (centralMech_isCentrallyPerfectlyPrivate P L S v)

/-- When $R_c = 1$, `centralMech` deterministically releases the true aggregate count
`aggQueryAns L v X`. -/
theorem centralMech_eq_pure_of_centralDependenceRatio_eq_one [Fintype 𝒳] [DecidableEq 𝒳]
    (P : Fin K → PMF (Fin N → 𝒳)) (L S : Finset (Fin N)) (v : L → 𝒳)
    (X : Fin K → (Fin N → 𝒳))
    (hR : centralDependenceRatio P L S v (aggQueryAns L v X) (sensitiveMatrix S X) = 1) :
    centralMech P L S v X = PMF.pure (aggQueryAns L v X) := by
  ext y
  refine (ENNReal.toReal_eq_toReal_iff' ((centralMech P L S v X).apply_ne_top y)
    ((PMF.pure (aggQueryAns L v X)).apply_ne_top y)).mp ?_
  rw [toReal_centralMech_apply, centralMechProb_def, hR]
  by_cases hy : y = aggQueryAns L v X
  · subst hy; simp
  · simp [hy]

/-- When $R_c = 0$, `centralMech` samples from the prior aggregate distribution
`aggAnsPMF P L v`. -/
theorem centralMech_eq_aggAnsPMF_of_centralDependenceRatio_eq_zero [Fintype 𝒳] [DecidableEq 𝒳]
    (P : Fin K → PMF (Fin N → 𝒳)) (L S : Finset (Fin N)) (v : L → 𝒳)
    (X : Fin K → (Fin N → 𝒳))
    (hR : centralDependenceRatio P L S v (aggQueryAns L v X) (sensitiveMatrix S X) = 0) :
    centralMech P L S v X = aggAnsPMF P L v := by
  ext y
  refine (ENNReal.toReal_eq_toReal_iff' ((centralMech P L S v X).apply_ne_top y)
    ((aggAnsPMF P L v).apply_ne_top y)).mp ?_
  rw [toReal_centralMech_apply, centralMechProb_def, hR]
  split_ifs <;> ring

/-- Whenever the true count `a` has prior probability strictly below `1` and $R_c > 0$,
`centralMech` releases `a` with strictly higher probability than the prior `aggAnsPMF P L v a`. -/
theorem toReal_aggAnsPMF_lt_toReal_centralMech_of_pos [Fintype 𝒳] [DecidableEq 𝒳]
    (P : Fin K → PMF (Fin N → 𝒳)) (L S : Finset (Fin N)) (v : L → 𝒳)
    (X : Fin K → (Fin N → 𝒳))
    (ha : (aggAnsPMF P L v (aggQueryAns L v X)).toReal < 1)
    (hR : 0 < centralDependenceRatio P L S v (aggQueryAns L v X) (sensitiveMatrix S X)) :
    (aggAnsPMF P L v (aggQueryAns L v X)).toReal <
      (centralMech P L S v X (aggQueryAns L v X)).toReal := by
  rw [toReal_centralMech_apply, centralMechProb_def, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  have hmul : 0 < (1 - (aggAnsPMF P L v (aggQueryAns L v X)).toReal) *
      centralDependenceRatio P L S v (aggQueryAns L v X) (sensitiveMatrix S X) :=
    mul_pos (sub_pos.mpr ha) hR
  linarith

end Theorem4AndRegimes

/-! ### Theorem 5: Expected Absolute Error of the Centralized Mechanism -/

section Theorem5

variable {K N : ℕ} {𝒳 : Type*}

/-- Exact expected absolute error of `centralMech` expressed as an unfiltered sum over `y`. -/
theorem centralEAE_centralMech_eq_sum [Fintype 𝒳] [DecidableEq 𝒳] (P : Fin K → PMF (Fin N → 𝒳))
    (L S : Finset (Fin N)) (v : L → 𝒳) :
    centralEAE P L v (centralMech P L S v) =
      ∑ a : Fin (K + 1), ∑ y : Fin (K + 1),
        |(y : ℝ) - (a : ℝ)| * (aggAnsPMF P L v y).toReal *
          ((aggAnsPMF P L v a).toReal - centralMinCondProb P L S v a) := by
  rw [centralEAE_def, Finset.sum_comm]
  have hinner : ∀ y : Fin (K + 1),
      (∑ X : Fin K → (Fin N → 𝒳),
          (datasetPMF P X).toReal * (centralMech P L S v X y).toReal *
            |(y : ℝ) - (aggQueryAns L v X : ℝ)|) =
        ∑ a : Fin (K + 1),
          |(y : ℝ) - (a : ℝ)| * (aggAnsPMF P L v y).toReal *
            ((aggAnsPMF P L v a).toReal - centralMinCondProb P L S v a) := fun y ↦ by
    have hmul :
        (∑ X : Fin K → (Fin N → 𝒳),
            (datasetPMF P X).toReal * (centralMech P L S v X y).toReal *
              |(y : ℝ) - (aggQueryAns L v X : ℝ)|) =
          ∑ X : Fin K → (Fin N → 𝒳),
            (datasetPMF P X).toReal *
              (centralMechProb P L S v (aggQueryAns L v X) (sensitiveMatrix S X) y *
                |(y : ℝ) - (aggQueryAns L v X : ℝ)|) :=
      Finset.sum_congr rfl fun X _ ↦ by rw [toReal_centralMech_apply, mul_assoc]
    rw [hmul, sum_datasetPMF_mul_eq_sum_aggSensitiveJointPMF P L S v
      (fun a xS ↦ centralMechProb P L S v a xS y * |(y : ℝ) - (a : ℝ)|)]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases hya : y = a
    · subst hya; simp
    · have hterm : ∀ xS : Fin K → (S → 𝒳),
          (aggSensitiveJointPMF P L S v (a, xS)).toReal *
              (centralMechProb P L S v a xS y * |(y : ℝ) - (a : ℝ)|) =
            |(y : ℝ) - (a : ℝ)| * (aggAnsPMF P L v y).toReal *
              ((aggSensitiveJointPMF P L S v (a, xS)).toReal -
                (sensitiveMatrixPMF P S xS).toReal * centralMinCondProb P L S v a) := fun xS ↦ by
        rw [centralMechProb_def, ite_eq_right_iff.mpr fun h ↦ absurd h hya]
        have hr := toReal_aggSensitiveJointPMF_mul_one_sub_ratio P L S v a xS
        calc (aggSensitiveJointPMF P L S v (a, xS)).toReal *
                ((aggAnsPMF P L v y).toReal * (1 - centralDependenceRatio P L S v a xS) *
                  |(y : ℝ) - (a : ℝ)|)
            = |(y : ℝ) - (a : ℝ)| * (aggAnsPMF P L v y).toReal *
                ((aggSensitiveJointPMF P L S v (a, xS)).toReal *
                  (1 - centralDependenceRatio P L S v a xS)) := by ring
          _ = |(y : ℝ) - (a : ℝ)| * (aggAnsPMF P L v y).toReal *
                ((aggSensitiveJointPMF P L S v (a, xS)).toReal -
                  (sensitiveMatrixPMF P S xS).toReal * centralMinCondProb P L S v a) := by rw [hr]
      simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul,
        sum_toReal_aggSensitiveJointPMF_fst, PMF.sum_toReal_eq_one (sensitiveMatrixPMF P S),
        one_mul]
  simp_rw [hinner]
  exact Finset.sum_comm

/-- Exact expected absolute error of `centralMech` summed over $a$ and $y \ne a$. -/
theorem centralEAE_centralMech_eq [Fintype 𝒳] [DecidableEq 𝒳] (P : Fin K → PMF (Fin N → 𝒳))
    (L S : Finset (Fin N)) (v : L → 𝒳) :
    centralEAE P L v (centralMech P L S v) =
      ∑ a : Fin (K + 1), ∑ y ∈ Finset.univ.erase a,
        |(y : ℝ) - (a : ℝ)| * (aggAnsPMF P L v y).toReal *
          ((aggAnsPMF P L v a).toReal - centralMinCondProb P L S v a) := by
  rw [centralEAE_centralMech_eq_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
  simp

end Theorem5

end Papers.arxiv_2202_01806
end
end
