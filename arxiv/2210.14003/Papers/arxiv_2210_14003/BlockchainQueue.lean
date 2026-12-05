module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan-Xia Chang, Quan-Lin Li, Qing Wang,
   Xing-Shuo Song, "Dynamic Practical Byzantine Fault Tolerance and Its Blockchain System: A
   Large-Scale Markov Modeling", arXiv:2210.14003 (v1), https://arxiv.org/abs/2210.14003.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_14003.QueueModel
public import PaperLib.Probability.Queueing.QbdRateMatrix
public import PaperLib.Probability.Queueing.QuasiBirthDeath
public import PaperLib.Probability.MarkovChain.PositiveRecurrence

import PaperLib.LinearAlgebra.Matrix.KolmogorovMatrix
import PaperLib.LinearAlgebra.Matrix.MMatrixInverse
import PaperLib.Probability.MarkovProcess.MatrixUniformization
import TauCeti.Probability.Kernel.Invariance

/-!
# Blockchain Transaction-Pool Queue: Rate Matrix, Theorems 2–4, Algorithm 2, and Coupling

Formalizes Sections 5.2–5.3 and Section 6 (Algorithm 2) of Chang, Li, Wang, and Song
(`arXiv:2210.14003v1`) under standard Lean axioms: Neuts rate-matrix iteration `queueRateIter` and
minimal rate matrix `queueRateMatrix` (Eqs. (`equa-1`), (18)); censored boundary generator
`queueBoundaryGen` (`B[R]`) and unique positive boundary solution `(queueStationaryW0,
queueStationaryW1)` of the repaired Eq. (17) (with `B₁⁽⁰⁾`); matrix-geometric stationary vector
`queueStationaryVec` (Eq. (16)) and invariant probability measure `queueStationaryMeasure`;
Theorems 2, 3, and 4; exact flow
conservation; Algorithm 2; end-to-end PBFT-blockchain coupling; and
unconditional non-degenerate witnesses.
-/

public section

namespace Papers.arxiv_2210_14003

open Filter Finset Matrix MeasureTheory ProbabilityTheory Topology
open scoped BigOperators ENNReal

section RateMatrix

/-- Monotone Neuts rate-matrix iterates `R_n` for the blockchain transaction-pool QBD queue. -/
noncomputable def queueRateIter (qp : QueueParams) (n : ℕ) : Matrix (Fin qp.b) (Fin qp.b) ℝ :=
  ProbabilityTheory.neutsRateIter (queueA0 qp) (queueA1 qp) (queueA2 qp) n
/-- Definitional unfolding of `queueRateIter`. -/
theorem queueRateIter_def (qp : QueueParams) (n : ℕ) :
    queueRateIter qp n =
      ProbabilityTheory.neutsRateIter (queueA0 qp) (queueA1 qp) (queueA2 qp) n := by rfl
/-- Minimal nonnegative rate matrix `R` solving `R² A₂ + R A₁ + A₀ = 0` (Eq. (`equa-1`)). -/
noncomputable def queueRateMatrix (qp : QueueParams) : Matrix (Fin qp.b) (Fin qp.b) ℝ :=
  ProbabilityTheory.neutsRateMatrix (queueA0 qp) (queueA1 qp) (queueA2 qp)
/-- Definitional unfolding of `queueRateMatrix`. -/
theorem queueRateMatrix_def (qp : QueueParams) :
    queueRateMatrix qp =
      ProbabilityTheory.neutsRateMatrix (queueA0 qp) (queueA1 qp) (queueA2 qp) := by rfl
/-- Base iterate `R₀ = 0`. -/
@[simp] theorem queueRateIter_zero (qp : QueueParams) : queueRateIter qp 0 = 0 :=
  ProbabilityTheory.neutsRateIter_zero (queueA0 qp) (queueA1 qp) (queueA2 qp)
/-- Recursive step `R_{n+1} = (A₀ + R_n² A₂) (-A₁)⁻¹`. -/
theorem queueRateIter_succ (qp : QueueParams) (n : ℕ) :
    queueRateIter qp (n + 1) =
      (queueA0 qp + queueRateIter qp n ^ 2 * queueA2 qp) * (-queueA1 qp)⁻¹ :=
  ProbabilityTheory.neutsRateIter_succ (queueA0 qp) (queueA1 qp) (queueA2 qp) n

private lemma queueA0_add_A2_ne_zero {qp : QueueParams} (hqp : IsValidQueueParams qp) :
    queueA0 qp + queueA2 qp ≠ 0 := by
  intro h; let i0 : Fin qp.b := ⟨0, queueParams_b_pos hqp⟩
  have h0 : (queueA0 qp + queueA2 qp) i0 i0 = 0 := by rw [h]; rfl
  simp only [Matrix.add_apply, queueA0_apply, queueA2_apply, ↓reduceIte] at h0
  have : 0 ≤ if i0.val + 1 = qp.b ∧ i0.val = 0 then qp.lam else 0 := by
    split_ifs <;> linarith [hqp.1]
  linarith [hqp.2.1, hqp.2.2.1]

private lemma isBlockIrreducible_queueSum {qp : QueueParams} (hqp : IsValidQueueParams qp) :
    (queueA0 qp + queueA1 qp + queueA2 qp).IsBlockIrreducible :=
  queuePhaseGen_eq_add_comm qp ▸ isBlockIrreducible_queuePhaseGen hqp

/-- `-A₁` is invertible (a nonsingular M-matrix) for every valid `qp`. -/
theorem isUnit_neg_queueA1 {qp : QueueParams} (hqp : IsValidQueueParams qp) :
    IsUnit (-queueA1 qp) := by
  have _ := nonempty_fin_queueB hqp
  exact Matrix.isUnit_neg_of_isBlockIrreducible (queueA0_nonneg hqp) (queueA1_isMetzler hqp)
    (queueA2_nonneg hqp) (queuePhaseGen_mulVec_one qp) (isBlockIrreducible_queueSum hqp)
    (queueA0_add_A2_ne_zero hqp)
/-- Entrywise nonnegativity `0 ≤ (-A₁)⁻¹ i j` for every valid `qp`. -/
theorem neg_queueA1_inv_nonneg {qp : QueueParams} (hqp : IsValidQueueParams qp)
    (i j : Fin qp.b) : 0 ≤ (-queueA1 qp)⁻¹ i j := by
  have _ := nonempty_fin_queueB hqp
  exact Matrix.inv_neg_nonneg_of_isBlockIrreducible (queueA0_nonneg hqp) (queueA1_isMetzler hqp)
    (queueA2_nonneg hqp) (queuePhaseGen_mulVec_one qp) (isBlockIrreducible_queueSum hqp)
    (queueA0_add_A2_ne_zero hqp) i j
/-- Entrywise nonnegativity `0 ≤ R_n i j` of all Neuts iterates. -/
theorem queueRateIter_nonneg {qp : QueueParams} (hqp : IsValidQueueParams qp)
    (n : ℕ) (i j : Fin qp.b) : 0 ≤ queueRateIter qp n i j :=
  ProbabilityTheory.neutsRateIter_nonneg (queueA0_nonneg hqp) (queueA2_nonneg hqp)
    (neg_queueA1_inv_nonneg hqp) n i j
/-- Entrywise monotonicity `R_n i j ≤ R_{n+1} i j` of the Neuts iterates. -/
theorem queueRateIter_mono {qp : QueueParams} (hqp : IsValidQueueParams qp)
    (n : ℕ) (i j : Fin qp.b) : queueRateIter qp n i j ≤ queueRateIter qp (n + 1) i j :=
  ProbabilityTheory.neutsRateIter_mono (queueA0_nonneg hqp) (queueA2_nonneg hqp)
    (neg_queueA1_inv_nonneg hqp) n i j
/-- Entrywise upper boundedness of `{R_n i j}` under subcritical drift. -/
theorem bddAbove_queueRateIter {qp : QueueParams} (hqp : IsValidQueueParams qp)
    (hsub : IsSubcriticalQueue qp) (i j : Fin qp.b) :
    BddAbove (Set.range fun n ↦ queueRateIter qp n i j) := by
  have _ := nonempty_fin_queueB hqp
  exact ProbabilityTheory.bddAbove_neutsRateIter_of_subcritical (queueA0_nonneg hqp)
    (queueA1_isMetzler hqp) (queueA2_nonneg hqp) (queuePhaseGen_mulVec_one qp)
    (isBlockIrreducible_queueSum hqp) (queuePhaseStatVec_pos hqp)
    (queuePhaseStatVec_vecMul_eq_zero hqp) (sum_queuePhaseStatVec hqp)
    ((queueMeanDrift_lt_iff hqp).mpr hsub) i j
/-- Convergence `R_n → R` as `n → ∞` under subcritical drift. -/
theorem tendsto_queueRateIter {qp : QueueParams} (hqp : IsValidQueueParams qp)
    (hsub : IsSubcriticalQueue qp) :
    Filter.Tendsto (queueRateIter qp) Filter.atTop (nhds (queueRateMatrix qp)) :=
  ProbabilityTheory.tendsto_neutsRateIter (queueA0_nonneg hqp) (queueA2_nonneg hqp)
    (neg_queueA1_inv_nonneg hqp) (bddAbove_queueRateIter hqp hsub)
/-- Operator-norm stopping criterion (Eq. (18)): `∃ n, ‖R_{n+1} - R_n‖ < ε`. -/
theorem exists_norm_queueRateIter_sub_lt {qp : QueueParams} (hqp : IsValidQueueParams qp)
    (hsub : IsSubcriticalQueue qp) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, (open scoped Matrix.Norms.Operator in
      ‖queueRateIter qp (n + 1) - queueRateIter qp n‖) < ε :=
  ProbabilityTheory.exists_norm_neutsRateIter_sub_lt (queueA0_nonneg hqp) (queueA2_nonneg hqp)
    (neg_queueA1_inv_nonneg hqp) (bddAbove_queueRateIter hqp hsub) hε
/-- Entrywise stopping criterion: `∃ n, ∀ i j, |R_{n+1} i j - R_n i j| < ε`. -/
theorem exists_entrywise_queueRateIter_sub_lt {qp : QueueParams} (hqp : IsValidQueueParams qp)
    (hsub : IsSubcriticalQueue qp) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, ∀ i j : Fin qp.b, |queueRateIter qp (n + 1) i j - queueRateIter qp n i j| < ε :=
  ProbabilityTheory.exists_entrywise_neutsRateIter_sub_lt (queueA0_nonneg hqp) (queueA2_nonneg hqp)
    (neg_queueA1_inv_nonneg hqp) (bddAbove_queueRateIter hqp hsub) hε
/-- Entrywise nonnegativity `0 ≤ R i j` of `queueRateMatrix`. -/
theorem queueRateMatrix_nonneg {qp : QueueParams} (hqp : IsValidQueueParams qp)
    (hsub : IsSubcriticalQueue qp) (i j : Fin qp.b) : 0 ≤ queueRateMatrix qp i j :=
  ProbabilityTheory.neutsRateMatrix_nonneg (bddAbove_queueRateIter hqp hsub) i j
/-- Quadratic rate equation `R² A₂ + R A₁ + A₀ = 0` (`ProbabilityTheory.IsRateMatrix`). -/
theorem isRateMatrix_queueRateMatrix {qp : QueueParams} (hqp : IsValidQueueParams qp)
    (hsub : IsSubcriticalQueue qp) :
    ProbabilityTheory.IsRateMatrix (queueA0 qp) (queueA1 qp) (queueA2 qp) (queueRateMatrix qp) :=
  ProbabilityTheory.isRateMatrix_neutsRateMatrix (queueA0_nonneg hqp) (queueA2_nonneg hqp)
    (isUnit_neg_queueA1 hqp) (neg_queueA1_inv_nonneg hqp) (bddAbove_queueRateIter hqp hsub)
/-- Minimality of `queueRateMatrix qp` among nonnegative solutions of `R² A₂ + R A₁ + A₀ = 0`. -/
theorem queueRateMatrix_minimal {qp : QueueParams} (hqp : IsValidQueueParams qp)
    (R' : Matrix (Fin qp.b) (Fin qp.b) ℝ)
    (hR' : ProbabilityTheory.IsRateMatrix (queueA0 qp) (queueA1 qp) (queueA2 qp) R')
    (hR'nn : ∀ i j, 0 ≤ R' i j) (i j : Fin qp.b) : queueRateMatrix qp i j ≤ R' i j :=
  ProbabilityTheory.neutsRateMatrix_le_of_isRateMatrix hR' hR'nn (queueA0_nonneg hqp)
    (queueA2_nonneg hqp) (isUnit_neg_queueA1 hqp) (neg_queueA1_inv_nonneg hqp) i j
/-- Strict spectral-radius bound `sp(R) < 1` under subcritical drift. -/
theorem realSpectralRadius_queueRateMatrix_lt_one {qp : QueueParams} (hqp : IsValidQueueParams qp)
    (hsub : IsSubcriticalQueue qp) : (queueRateMatrix qp).realSpectralRadius < 1 := by
  have _ := nonempty_fin_queueB hqp
  exact ProbabilityTheory.realSpectralRadius_neutsRateMatrix_lt_one (queueA0_nonneg hqp)
    (queueA1_isMetzler hqp) (queueA2_nonneg hqp) (queuePhaseGen_mulVec_one qp)
    (isBlockIrreducible_queueSum hqp) (queuePhaseStatVec_pos hqp)
    (queuePhaseStatVec_vecMul_eq_zero hqp) (sum_queuePhaseStatVec hqp)
    ((queueMeanDrift_lt_iff hqp).mpr hsub)
/-- Invertibility of `1 - R` under subcritical drift. -/
theorem isUnit_one_sub_queueRateMatrix {qp : QueueParams} (hqp : IsValidQueueParams qp)
    (hsub : IsSubcriticalQueue qp) : IsUnit (1 - queueRateMatrix qp) :=
  ProbabilityTheory.isUnit_one_sub_of_realSpectralRadius_lt_one
    (realSpectralRadius_queueRateMatrix_lt_one hqp hsub)
/-- Entrywise nonnegativity `0 ≤ (1 - R)⁻¹ i j` under subcritical drift. -/
theorem inv_one_sub_queueRateMatrix_nonneg {qp : QueueParams} (hqp : IsValidQueueParams qp)
    (hsub : IsSubcriticalQueue qp) (i j : Fin qp.b) : 0 ≤ (1 - queueRateMatrix qp)⁻¹ i j :=
  ProbabilityTheory.inv_one_sub_nonneg_of_realSpectralRadius_lt_one
    (queueRateMatrix_nonneg hqp hsub) (realSpectralRadius_queueRateMatrix_lt_one hqp hsub) i j
/-- Neumann series `∑_{k=0}^∞ R^k = (1 - R)⁻¹` under subcritical drift. -/
theorem hasSum_pow_queueRateMatrix {qp : QueueParams} (hqp : IsValidQueueParams qp)
    (hsub : IsSubcriticalQueue qp) :
    HasSum (fun k : ℕ ↦ queueRateMatrix qp ^ k) (1 - queueRateMatrix qp)⁻¹ := by
  have _ := nonempty_fin_queueB hqp
  exact ProbabilityTheory.hasSum_pow_neutsRateMatrix (queueA0_nonneg hqp)
    (queueA1_isMetzler hqp) (queueA2_nonneg hqp) (queuePhaseGen_mulVec_one qp)
    (isBlockIrreducible_queueSum hqp) (queuePhaseStatVec_pos hqp)
    (queuePhaseStatVec_vecMul_eq_zero hqp) (sum_queuePhaseStatVec hqp)
    ((queueMeanDrift_lt_iff hqp).mpr hsub)

end RateMatrix

section BoundaryGeneratorAndSolution

/-- Censored boundary generator `B[R]` on levels `0` and `1` (repaired Eq. (17) with `B₁⁽⁰⁾`). -/
noncomputable def queueBoundaryGen (qp : QueueParams) :
    Matrix (Fin qp.b ⊕ Fin qp.b) (Fin qp.b ⊕ Fin qp.b) ℝ :=
  ProbabilityTheory.qbdBoundaryGen (queueB10 qp) (queueA0 qp) (queueA1 qp) (queueA2 qp)
    (queueRateMatrix qp)
/-- Definitional unfolding of `queueBoundaryGen`. -/
theorem queueBoundaryGen_def (qp : QueueParams) :
    queueBoundaryGen qp = ProbabilityTheory.qbdBoundaryGen (queueB10 qp) (queueA0 qp)
      (queueA1 qp) (queueA2 qp) (queueRateMatrix qp) := by rfl

/-- `queueBoundaryGen qp` is a conservative Markov generator under subcritical drift. -/
theorem isMarkovGenerator_queueBoundaryGen {qp : QueueParams} (hqp : IsValidQueueParams qp)
    (hsub : IsSubcriticalQueue qp) : (queueBoundaryGen qp).IsMarkovGenerator := by
  have _ := nonempty_fin_queueB hqp
  exact ProbabilityTheory.isMarkovGenerator_qbdBoundaryGen (queueB10_isMetzler hqp)
    (queueB10_add_A0_mulVec_one qp) (queueA0_nonneg hqp) (queueA1_isMetzler hqp)
    (queueA2_nonneg hqp) (queuePhaseGen_mulVec_one qp) (isBlockIrreducible_queueSum hqp)
    (queuePhaseStatVec_pos hqp) (queuePhaseStatVec_vecMul_eq_zero hqp)
    (sum_queuePhaseStatVec hqp) ((queueMeanDrift_lt_iff hqp).mpr hsub)

/-- `queueBoundaryGen qp` is block-irreducible for every valid subcritical `qp` (`b ≥ 1`). -/
theorem isBlockIrreducible_queueBoundaryGen {qp : QueueParams} (hqp : IsValidQueueParams qp)
    (hsub : IsSubcriticalQueue qp) : (queueBoundaryGen qp).IsBlockIrreducible := by
  have hb : 0 < qp.b := queueParams_b_pos hqp
  have _ : Nonempty (Fin qp.b ⊕ Fin qp.b) := ⟨Sum.inl ⟨0, hb⟩⟩
  rw [← Matrix.isBlockIrreducible_neg_iff]
  have hZ : (-queueBoundaryGen qp).IsZMatrix := Matrix.isZMatrix_iff.mpr fun x y hxy ↦ by
    simp only [Matrix.neg_apply, neg_nonpos]
    exact (isMarkovGenerator_queueBoundaryGen hqp hsub).offDiag hxy
  rw [hZ.isBlockIrreducible_iff_forall_reflTransGen_neg]
  let Step : (Fin qp.b ⊕ Fin qp.b) → (Fin qp.b ⊕ Fin qp.b) → Prop :=
    fun u v ↦ u ≠ v ∧ 0 < (- -queueBoundaryGen qp) u v
  have hinl_s : ∀ a c : Fin qp.b, c.val = a.val + 1 → Step (Sum.inl a) (Sum.inl c) := by
    intro a c hca; have hac : a ≠ c := fun h ↦ by subst h; omega
    refine ⟨fun h ↦ hac (Sum.inl.inj h), ?_⟩
    rw [neg_neg, queueBoundaryGen_def, ProbabilityTheory.qbdBoundaryGen_inl_inl, queueB10_apply]
    simp [hac, hca, hqp.1]
  have hinr_s : ∀ a c : Fin qp.b, c.val = a.val + 1 → Step (Sum.inr a) (Sum.inr c) := by
    intro a c hca; have hac : a ≠ c := fun h ↦ by subst h; omega
    refine ⟨fun h ↦ hac (Sum.inr.inj h), ?_⟩
    rw [neg_neg, queueBoundaryGen_def, ProbabilityTheory.qbdBoundaryGen_inr_inr,
      Matrix.add_apply, queueA1_apply]
    have hRA2 : 0 ≤ (queueRateMatrix qp * queueA2 qp) a c := by
      rw [Matrix.mul_apply]; exact Finset.sum_nonneg fun k _ ↦
        mul_nonneg (queueRateMatrix_nonneg hqp hsub a k) (queueA2_nonneg hqp k c)
    simp only [hac, ↓reduceIte, hca]; linarith [hqp.1]
  have hchain : ∀ (tag : Fin qp.b → Fin qp.b ⊕ Fin qp.b),
      (∀ a c : Fin qp.b, c.val = a.val + 1 → Step (tag a) (tag c)) →
      ∀ (d : ℕ) (a c : Fin qp.b), c.val = a.val + d →
        Relation.ReflTransGen Step (tag a) (tag c) := by
    intro tag hs d; induction d with
    | zero => intro a c h; have hac : a = c := Fin.ext (by omega); subst hac; exact .refl
    | succ d ih =>
      intro a c h; let mid : Fin qp.b := ⟨a.val + d, by omega⟩
      exact (ih a mid rfl).tail (hs mid c (by simp [mid]; omega))
  let j0 : Fin qp.b := ⟨0, hb⟩; let jMax : Fin qp.b := ⟨qp.b - 1, by omega⟩
  have hup : Step (Sum.inl jMax) (Sum.inr j0) := ⟨by simp, by
    rw [neg_neg, queueBoundaryGen_def, ProbabilityTheory.qbdBoundaryGen_inl_inr, queueA0_apply]
    have : 0 ≤ if jMax = j0 then qp.r2 else 0 := by split_ifs <;> linarith [hqp.2.2.1]
    have hc : jMax.val + 1 = qp.b ∧ j0.val = 0 := ⟨by simp [jMax]; omega, rfl⟩
    simp only [hc, and_self, ↓reduceIte]; linarith [hqp.1]⟩
  have hdn : ∀ j : Fin qp.b, Step (Sum.inr j) (Sum.inl j) := fun j ↦ ⟨by simp, by
    rw [neg_neg, queueBoundaryGen_def, ProbabilityTheory.qbdBoundaryGen_inr_inl, queueA2_apply]
    simp [hqp.2.1]⟩
  have hto0 : ∀ x, Relation.ReflTransGen Step x (Sum.inl j0) := by
    rintro (a | a)
    · exact ((hchain Sum.inl hinl_s (qp.b - 1 - a.val) a jMax (by simp [jMax]; omega)).tail
        hup).tail (hdn j0)
    · exact Relation.ReflTransGen.head (hdn a)
        (((hchain Sum.inl hinl_s (qp.b - 1 - a.val) a jMax (by simp [jMax]; omega)).tail
          hup).tail (hdn j0))
  have hfrom0 : ∀ y, Relation.ReflTransGen Step (Sum.inl j0) y := by
    rintro (c | c)
    · exact hchain Sum.inl hinl_s c.val j0 c (by simp [j0])
    · exact ((hchain Sum.inl hinl_s (qp.b - 1) j0 jMax (by simp [j0, jMax])).tail hup).trans
        (hchain Sum.inr hinr_s c.val j0 c (by simp [j0]))
  intro x y; exact (hto0 x).trans (hfrom0 y)

private lemma existsUnique_queueBoundaryNullVec {qp : QueueParams} (hqp : IsValidQueueParams qp)
    (hsub : IsSubcriticalQueue qp) :
    ∃! v : Fin qp.b ⊕ Fin qp.b → ℝ,
      ((∀ x, 0 < v x) ∧ v ᵥ* queueBoundaryGen qp = 0 ∧ ∑ x, v x = 1) ∧
      ∀ w : Fin qp.b ⊕ Fin qp.b → ℝ, w ᵥ* queueBoundaryGen qp = 0 → w = (∑ x, w x) • v := by
  have hG := isMarkovGenerator_queueBoundaryGen hqp hsub
  have hK : (queueBoundaryGen qp)ᵀ.IsKolmogorov :=
    Matrix.isKolmogorov_iff.mpr ⟨hG.isMetzler.transpose, fun j ↦ by simpa using hG.row_sum j⟩
  simpa only [Matrix.mulVec_transpose] using
    hK.existsUnique_normalized_perronVec_of_isBlockIrreducible
      (Matrix.isBlockIrreducible_transpose_iff.mpr (isBlockIrreducible_queueBoundaryGen hqp hsub))

private noncomputable def queueBoundaryPerronVec {qp : QueueParams} (hqp : IsValidQueueParams qp)
    (hsub : IsSubcriticalQueue qp) : Fin qp.b ⊕ Fin qp.b → ℝ :=
  Classical.choose (existsUnique_queueBoundaryNullVec hqp hsub)

private lemma queueBoundaryPerronVec_spec {qp : QueueParams} (hqp : IsValidQueueParams qp)
    (hsub : IsSubcriticalQueue qp) :
    ((∀ x, 0 < queueBoundaryPerronVec hqp hsub x) ∧
      queueBoundaryPerronVec hqp hsub ᵥ* queueBoundaryGen qp = 0 ∧
      ∑ x, queueBoundaryPerronVec hqp hsub x = 1) ∧
    ∀ w : Fin qp.b ⊕ Fin qp.b → ℝ,
      w ᵥ* queueBoundaryGen qp = 0 → w = (∑ x, w x) • queueBoundaryPerronVec hqp hsub :=
  (Classical.choose_spec (existsUnique_queueBoundaryNullVec hqp hsub)).1

private noncomputable def queueBoundaryNormConst {qp : QueueParams} (hqp : IsValidQueueParams qp)
    (hsub : IsSubcriticalQueue qp) : ℝ :=
  (fun j ↦ queueBoundaryPerronVec hqp hsub (Sum.inl j)) ⬝ᵥ (1 : Fin qp.b → ℝ) +
    ((fun j ↦ queueBoundaryPerronVec hqp hsub (Sum.inr j)) ᵥ*
      (1 - queueRateMatrix qp)⁻¹) ⬝ᵥ (1 : Fin qp.b → ℝ)

private lemma queueBoundaryNormConst_pos {qp : QueueParams} (hqp : IsValidQueueParams qp)
    (hsub : IsSubcriticalQueue qp) : 0 < queueBoundaryNormConst hqp hsub := by
  have hpos := (queueBoundaryPerronVec_spec hqp hsub).1.1
  let j0 : Fin qp.b := ⟨0, queueParams_b_pos hqp⟩
  refine add_pos_of_pos_of_nonneg ?_ ?_
  · simp only [dotProduct, Pi.one_apply, mul_one]
    exact lt_of_lt_of_le (hpos (Sum.inl j0))
      (Finset.single_le_sum (fun j _ ↦ (hpos (Sum.inl j)).le) (Finset.mem_univ j0))
  · simp only [dotProduct, vecMul, Pi.one_apply, mul_one]
    exact Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun i _ ↦
      mul_nonneg (hpos (Sum.inr i)).le (inv_one_sub_queueRateMatrix_nonneg hqp hsub i j)

/-- Normalized level-`0` stationary probability vector `ω₀` solving Eq. (17) (repaired). -/
noncomputable def queueStationaryW0 {qp : QueueParams} (hqp : IsValidQueueParams qp)
    (hsub : IsSubcriticalQueue qp) : Fin qp.b → ℝ :=
  (queueBoundaryNormConst hqp hsub)⁻¹ • fun j ↦ queueBoundaryPerronVec hqp hsub (Sum.inl j)
/-- Normalized level-`1` stationary probability vector `ω₁` solving Eq. (17) (repaired). -/
noncomputable def queueStationaryW1 {qp : QueueParams} (hqp : IsValidQueueParams qp)
    (hsub : IsSubcriticalQueue qp) : Fin qp.b → ℝ :=
  (queueBoundaryNormConst hqp hsub)⁻¹ • fun j ↦ queueBoundaryPerronVec hqp hsub (Sum.inr j)
/-- Strict positivity `0 < ω₀ j` of every component of `queueStationaryW0`. -/
theorem queueStationaryW0_pos {qp : QueueParams} (hqp : IsValidQueueParams qp)
    (hsub : IsSubcriticalQueue qp) (j : Fin qp.b) : 0 < queueStationaryW0 hqp hsub j :=
  mul_pos (inv_pos.mpr (queueBoundaryNormConst_pos hqp hsub))
    ((queueBoundaryPerronVec_spec hqp hsub).1.1 (Sum.inl j))
/-- Strict positivity `0 < ω₁ j` of every component of `queueStationaryW1`. -/
theorem queueStationaryW1_pos {qp : QueueParams} (hqp : IsValidQueueParams qp)
    (hsub : IsSubcriticalQueue qp) (j : Fin qp.b) : 0 < queueStationaryW1 hqp hsub j :=
  mul_pos (inv_pos.mpr (queueBoundaryNormConst_pos hqp hsub))
    ((queueBoundaryPerronVec_spec hqp hsub).1.1 (Sum.inr j))

private lemma sumElim_vecMul_queueBoundaryGen_eq_zero_iff (qp : QueueParams)
    (w0 w1 : Fin qp.b → ℝ) :
    Sum.elim w0 w1 ᵥ* queueBoundaryGen qp = 0 ↔
      w0 ᵥ* queueB10 qp + w1 ᵥ* queueA2 qp = 0 ∧
      w0 ᵥ* queueA0 qp + w1 ᵥ* (queueA1 qp + queueRateMatrix qp * queueA2 qp) = 0 := by
  constructor
  · intro h; refine ⟨?_, ?_⟩ <;> ext j
    · simpa only [vecMul, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
        queueBoundaryGen_def, ProbabilityTheory.qbdBoundaryGen_inl_inl,
        ProbabilityTheory.qbdBoundaryGen_inr_inl, Pi.add_apply, Pi.zero_apply] using
        congrFun h (Sum.inl j)
    · simpa only [vecMul, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
        queueBoundaryGen_def, ProbabilityTheory.qbdBoundaryGen_inl_inr,
        ProbabilityTheory.qbdBoundaryGen_inr_inr, Pi.add_apply, Pi.zero_apply] using
        congrFun h (Sum.inr j)
  · rintro ⟨h1, h2⟩; ext (j | j)
    · simpa only [vecMul, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
        queueBoundaryGen_def, ProbabilityTheory.qbdBoundaryGen_inl_inl,
        ProbabilityTheory.qbdBoundaryGen_inr_inl, Pi.add_apply, Pi.zero_apply] using congrFun h1 j
    · simpa only [vecMul, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
        queueBoundaryGen_def, ProbabilityTheory.qbdBoundaryGen_inl_inr,
        ProbabilityTheory.qbdBoundaryGen_inr_inr, Pi.add_apply, Pi.zero_apply] using congrFun h2 j

private lemma sumElim_queueStationaryW_vecMul {qp : QueueParams} (hqp : IsValidQueueParams qp)
    (hsub : IsSubcriticalQueue qp) :
    Sum.elim (queueStationaryW0 hqp hsub) (queueStationaryW1 hqp hsub) ᵥ*
      queueBoundaryGen qp = 0 := by
  have heq : Sum.elim (queueStationaryW0 hqp hsub) (queueStationaryW1 hqp hsub) =
      (queueBoundaryNormConst hqp hsub)⁻¹ • queueBoundaryPerronVec hqp hsub := by
    ext (j | j) <;> rfl
  rw [heq, Matrix.smul_vecMul, (queueBoundaryPerronVec_spec hqp hsub).1.2.1, smul_zero]

/-- First boundary balance equation `ω₀ B₁⁽⁰⁾ + ω₁ A₂ = 0` (repaired Eq. (17)). -/
theorem queueStationaryBoundary_eq1 {qp : QueueParams} (hqp : IsValidQueueParams qp)
    (hsub : IsSubcriticalQueue qp) :
    queueStationaryW0 hqp hsub ᵥ* queueB10 qp + queueStationaryW1 hqp hsub ᵥ* queueA2 qp = 0 :=
  ((sumElim_vecMul_queueBoundaryGen_eq_zero_iff qp _ _).mp
    (sumElim_queueStationaryW_vecMul hqp hsub)).1
/-- Second boundary balance equation `ω₀ A₀ + ω₁ (A₁ + R A₂) = 0` (Eq. (17)). -/
theorem queueStationaryBoundary_eq2 {qp : QueueParams} (hqp : IsValidQueueParams qp)
    (hsub : IsSubcriticalQueue qp) :
    queueStationaryW0 hqp hsub ᵥ* queueA0 qp +
      queueStationaryW1 hqp hsub ᵥ* (queueA1 qp + queueRateMatrix qp * queueA2 qp) = 0 :=
  ((sumElim_vecMul_queueBoundaryGen_eq_zero_iff qp _ _).mp
    (sumElim_queueStationaryW_vecMul hqp hsub)).2
/-- Normalization condition `ω₀ 1 + ω₁ (1 - R)⁻¹ 1 = 1` (Eq. (17)). -/
theorem queueStationaryBoundary_norm {qp : QueueParams} (hqp : IsValidQueueParams qp)
    (hsub : IsSubcriticalQueue qp) :
    queueStationaryW0 hqp hsub ⬝ᵥ (1 : Fin qp.b → ℝ) +
      (queueStationaryW1 hqp hsub ᵥ* (1 - queueRateMatrix qp)⁻¹) ⬝ᵥ (1 : Fin qp.b → ℝ) = 1 := by
  simp only [queueStationaryW0, queueStationaryW1, Matrix.smul_vecMul, smul_dotProduct, smul_eq_mul,
    ← mul_add]
  exact inv_mul_cancel₀ (queueBoundaryNormConst_pos hqp hsub).ne'

/-- Existence and uniqueness of the boundary solution `(ω₀, ω₁)` to Eq. (17) (repaired with
`B₁⁽⁰⁾`). -/
theorem existsUnique_queueBoundarySolution {qp : QueueParams} (hqp : IsValidQueueParams qp)
    (hsub : IsSubcriticalQueue qp) :
    ∃! p : (Fin qp.b → ℝ) × (Fin qp.b → ℝ),
      p.1 ᵥ* queueB10 qp + p.2 ᵥ* queueA2 qp = 0 ∧
      p.1 ᵥ* queueA0 qp + p.2 ᵥ* (queueA1 qp + queueRateMatrix qp * queueA2 qp) = 0 ∧
      p.1 ⬝ᵥ (1 : Fin qp.b → ℝ) +
        (p.2 ᵥ* (1 - queueRateMatrix qp)⁻¹) ⬝ᵥ (1 : Fin qp.b → ℝ) = 1 := by
  refine ⟨(queueStationaryW0 hqp hsub, queueStationaryW1 hqp hsub),
    ⟨queueStationaryBoundary_eq1 hqp hsub, queueStationaryBoundary_eq2 hqp hsub,
      queueStationaryBoundary_norm hqp hsub⟩, ?_⟩
  rintro ⟨w0, w1⟩ ⟨h1, h2, hnorm⟩
  have hsmul := (queueBoundaryPerronVec_spec hqp hsub).2 (Sum.elim w0 w1)
    ((sumElim_vecMul_queueBoundaryGen_eq_zero_iff qp w0 w1).mpr ⟨h1, h2⟩)
  set c : ℝ := ∑ x, Sum.elim w0 w1 x
  have hw0 : w0 = c • fun j ↦ queueBoundaryPerronVec hqp hsub (Sum.inl j) := by
    ext j; exact congrFun hsmul (Sum.inl j)
  have hw1 : w1 = c • fun j ↦ queueBoundaryPerronVec hqp hsub (Sum.inr j) := by
    ext j; exact congrFun hsmul (Sum.inr j)
  have hcZ : c * queueBoundaryNormConst hqp hsub = 1 := by
    rw [hw0, hw1, Matrix.smul_vecMul, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul,
      ← mul_add] at hnorm; exact hnorm
  have hc : c = (queueBoundaryNormConst hqp hsub)⁻¹ := eq_inv_of_mul_eq_one_left hcZ
  exact Prod.ext (by rw [hw0, hc]; rfl) (by rw [hw1, hc]; rfl)

end BoundaryGeneratorAndSolution

section StationaryDistributionAndTheorems23

/-- Matrix-geometric stationary probability vector on `ℕ × Fin qp.b`: `ω₀` at level `0` and
`ω_k = ω₁ R^{k-1}` at level `k ≥ 1` (Eq. (16)). -/
noncomputable def queueStationaryVec {qp : QueueParams} (hqp : IsValidQueueParams qp)
    (hsub : IsSubcriticalQueue qp) : ℕ × Fin qp.b → ℝ
  | (0, j) => queueStationaryW0 hqp hsub j
  | (k + 1, j) => (queueStationaryW1 hqp hsub ᵥ* queueRateMatrix qp ^ k) j
/-- Evaluation of `queueStationaryVec` at level `0`. -/
@[simp] theorem queueStationaryVec_zero {qp : QueueParams} (hqp : IsValidQueueParams qp)
    (hsub : IsSubcriticalQueue qp) (j : Fin qp.b) :
    queueStationaryVec hqp hsub (0, j) = queueStationaryW0 hqp hsub j := by rfl
/-- Matrix-geometric relation `ω_{k+1} = ω₁ R^k` (Eq. (16)). -/
@[simp] theorem queueStationaryVec_succ {qp : QueueParams} (hqp : IsValidQueueParams qp)
    (hsub : IsSubcriticalQueue qp) (k : ℕ) (j : Fin qp.b) :
    queueStationaryVec hqp hsub (k + 1, j) =
      (queueStationaryW1 hqp hsub ᵥ* queueRateMatrix qp ^ k) j := by rfl

private lemma queueRateMatrix_pow_nonneg {qp : QueueParams} (hqp : IsValidQueueParams qp)
    (hsub : IsSubcriticalQueue qp) (k : ℕ) (i j : Fin qp.b) :
    0 ≤ (queueRateMatrix qp ^ k) i j := by
  induction k generalizing i j with
  | zero => simp only [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun m _ ↦ mul_nonneg (ih i m) (queueRateMatrix_nonneg hqp hsub m j)

/-- Entrywise nonnegativity of `queueStationaryVec`. -/
theorem queueStationaryVec_nonneg {qp : QueueParams} (hqp : IsValidQueueParams qp)
    (hsub : IsSubcriticalQueue qp) (x : ℕ × Fin qp.b) : 0 ≤ queueStationaryVec hqp hsub x := by
  rcases x with ⟨_ | k, j⟩
  · exact (queueStationaryW0_pos hqp hsub j).le
  · rw [queueStationaryVec_succ, Matrix.vecMul, dotProduct]
    exact Finset.sum_nonneg fun i _ ↦
      mul_nonneg (queueStationaryW1_pos hqp hsub i).le (queueRateMatrix_pow_nonneg hqp hsub k i j)

private lemma hasSum_queueStationaryVec_succ_level {qp : QueueParams}
    (hqp : IsValidQueueParams qp) (hsub : IsSubcriticalQueue qp) :
    HasSum (fun k : ℕ ↦ ∑ j : Fin qp.b, queueStationaryVec hqp hsub (k + 1, j))
      ((queueStationaryW1 hqp hsub ᵥ* (1 - queueRateMatrix qp)⁻¹) ⬝ᵥ (1 : Fin qp.b → ℝ)) := by
  have hRU : (1 - queueRateMatrix qp) * (1 - queueRateMatrix qp)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp
      (isUnit_one_sub_queueRateMatrix hqp hsub))
  simpa only [dotProduct, Pi.one_apply, mul_one, queueStationaryVec_succ] using
    ProbabilityTheory.hasSum_qbdMatrixGeomVec_dotProduct
      (realSpectralRadius_queueRateMatrix_lt_one hqp hsub) hRU
      (queueStationaryW1 hqp hsub) (1 : Fin qp.b → ℝ)

/-- Total probability mass `∑' x, queueStationaryVec hqp hsub x = 1`. -/
theorem hasSum_queueStationaryVec_eq_one {qp : QueueParams} (hqp : IsValidQueueParams qp)
    (hsub : IsSubcriticalQueue qp) : HasSum (queueStationaryVec hqp hsub) 1 := by
  have hlevel : HasSum (fun n : ℕ ↦ ∑ j : Fin qp.b, queueStationaryVec hqp hsub (n, j)) 1 := by
    rw [← queueStationaryBoundary_norm hqp hsub]
    have h0 : (∑ j : Fin qp.b, queueStationaryVec hqp hsub (0, j)) =
        queueStationaryW0 hqp hsub ⬝ᵥ (1 : Fin qp.b → ℝ) := by simp [dotProduct]
    rw [← h0, ← hasSum_nat_add_iff' 1]
    simpa only [Finset.sum_range_one, add_sub_cancel_left] using
      hasSum_queueStationaryVec_succ_level hqp hsub
  have hsumm : Summable (queueStationaryVec hqp hsub) :=
    (summable_prod_of_nonneg (queueStationaryVec_nonneg hqp hsub)).mpr
      ⟨fun _ ↦ (hasSum_fintype _).summable, by simpa only [tsum_fintype] using hlevel.summable⟩
  have htsum : ∑' x : ℕ × Fin qp.b, queueStationaryVec hqp hsub x = 1 := by
    rw [Summable.tsum_prod' hsumm (fun _ ↦ (hasSum_fintype _).summable)]
    simpa only [tsum_fintype] using hlevel.tsum_eq
  exact htsum ▸ hsumm.hasSum

/-- Global balance `∑' x, ω(x) Q(x, y) = 0` at every state `y ∈ ℕ × Fin qp.b`. -/
theorem hasSum_queueStationaryVec_balance {qp : QueueParams} (hqp : IsValidQueueParams qp)
    (hsub : IsSubcriticalQueue qp) (y : ℕ × Fin qp.b) :
    HasSum (fun x : ℕ × Fin qp.b ↦ queueStationaryVec hqp hsub x * queueQBD qp x y) 0 := by
  rcases y with ⟨m, j⟩
  let S : Finset (ℕ × Fin qp.b) :=
    ({m - 1, m, m + 1} : Finset ℕ) ×ˢ (Finset.univ : Finset (Fin qp.b))
  have hfin : HasSum (fun x : ℕ × Fin qp.b ↦ queueStationaryVec hqp hsub x * queueQBD qp x (m, j))
      (∑ x ∈ S, queueStationaryVec hqp hsub x * queueQBD qp x (m, j)) := by
    refine hasSum_sum_of_ne_finset_zero (L := .unconditional _) fun x hx ↦ ?_
    have hq0 : queueQBD qp x (m, j) = 0 := by
      rw [queueQBD_def]; refine ProbabilityTheory.qbdGen_zero_of_abs_gt_one _ _ _ _ ?_ x.2 j
      simp only [S, Finset.mem_product, Finset.mem_univ, and_true, Finset.mem_insert,
        Finset.mem_singleton, not_or] at hx
      exact lt_abs.mpr (by omega)
    rw [hq0, mul_zero]
  suffices hzero : ∑ x ∈ S, queueStationaryVec hqp hsub x * queueQBD qp x (m, j) = 0 by
    exact hzero ▸ hfin
  rw [Finset.sum_product]
  match m with
  | 0 =>
    rw [show ({0 - 1, 0, 0 + 1} : Finset ℕ) = {0, 1} by decide,
      Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
    have h := congrFun (queueStationaryBoundary_eq1 hqp hsub) j
    simp only [queueStationaryVec_zero, queueStationaryVec_succ, pow_zero, Matrix.vecMul_one]
    simpa only [Pi.add_apply, Pi.zero_apply, vecMul, dotProduct, queueQBD_def,
      ProbabilityTheory.qbdGen_zero_zero, ProbabilityTheory.qbdGen_down] using h
  | 1 =>
    rw [show ({1 - 1, 1, 1 + 1} : Finset ℕ) = {0, 1, 2} by decide,
      Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1, 2} : Finset ℕ)),
      Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
    have h := congrFun (queueStationaryBoundary_eq2 hqp hsub) j
    rw [Matrix.vecMul_add, ← Matrix.vecMul_vecMul] at h
    simp only [queueStationaryVec_zero, queueStationaryVec_succ, pow_zero, pow_one,
      Matrix.vecMul_one]
    simpa only [Pi.add_apply, Pi.zero_apply, vecMul, dotProduct, queueQBD_def,
      ProbabilityTheory.qbdGen_up, ProbabilityTheory.qbdGen_succ_succ,
      ProbabilityTheory.qbdGen_down, add_assoc] using h
  | k + 2 =>
    rw [show ({k + 2 - 1, k + 2, k + 2 + 1} : Finset ℕ) = {k + 1, k + 2, k + 3} by ext n; simp,
      Finset.sum_insert (by simp), Finset.sum_pair (by omega)]
    have h := congrFun (ProbabilityTheory.qbdMatrixGeomVec_balance_succ
      (isRateMatrix_queueRateMatrix hqp hsub) (queueStationaryW1 hqp hsub) k) j
    simpa only [Pi.add_apply, Pi.zero_apply, vecMul, dotProduct, queueStationaryVec_succ,
      queueQBD_def, ProbabilityTheory.qbdGen_up, ProbabilityTheory.qbdGen_succ_succ,
      ProbabilityTheory.qbdGen_down, add_assoc] using h

/-- Matrix-geometric stationary probability measure on `ℕ × Fin qp.b`. -/
noncomputable def queueStationaryMeasure {qp : QueueParams} (hqp : IsValidQueueParams qp)
    (hsub : IsSubcriticalQueue qp) : MeasureTheory.Measure (ℕ × Fin qp.b) :=
  MeasureTheory.Measure.sum fun x ↦
    ENNReal.ofReal (queueStationaryVec hqp hsub x) • MeasureTheory.Measure.dirac x

/-- Singleton evaluation of `queueStationaryMeasure`. -/
theorem queueStationaryMeasure_apply_singleton {qp : QueueParams} (hqp : IsValidQueueParams qp)
    (hsub : IsSubcriticalQueue qp) (x : ℕ × Fin qp.b) :
    queueStationaryMeasure hqp hsub {x} = ENNReal.ofReal (queueStationaryVec hqp hsub x) := by
  change (Measure.sum fun z ↦
    ENNReal.ofReal (queueStationaryVec hqp hsub z) • Measure.dirac z) {x} = _
  rw [Measure.sum_apply _ (measurableSet_singleton x)]
  simp_rw [show ∀ z : ℕ × Fin qp.b,
      (ENNReal.ofReal (queueStationaryVec hqp hsub z) • Measure.dirac z) {x} =
        if z = x then ENNReal.ofReal (queueStationaryVec hqp hsub z) else 0 by
    intro z; rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton x)]
    by_cases hzx : z = x <;> simp [hzx]]
  exact tsum_ite_eq x (fun z ↦ ENNReal.ofReal (queueStationaryVec hqp hsub z))

/-- `queueStationaryMeasure hqp hsub` is a probability measure. -/
theorem isProbabilityMeasure_queueStationaryMeasure {qp : QueueParams}
    (hqp : IsValidQueueParams qp) (hsub : IsSubcriticalQueue qp) :
    IsProbabilityMeasure (queueStationaryMeasure hqp hsub) := by
  refine ⟨?_⟩
  change (Measure.sum fun z ↦
    ENNReal.ofReal (queueStationaryVec hqp hsub z) • Measure.dirac z) Set.univ = 1
  rw [Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg (queueStationaryVec_nonneg hqp hsub)
    (hasSum_queueStationaryVec_eq_one hqp hsub).summable,
    (hasSum_queueStationaryVec_eq_one hqp hsub).tsum_eq, ENNReal.ofReal_one]

/-- Invariance of `queueStationaryMeasure` under the uniformized Markov kernel `queueKernel qp`. -/
theorem invariant_queueStationaryMeasure {qp : QueueParams} (hqp : IsValidQueueParams qp)
    (hsub : IsSubcriticalQueue qp) :
    (queueKernel qp).Invariant (queueStationaryMeasure hqp hsub) := by
  have _ := isProbabilityMeasure_queueStationaryMeasure hqp hsub
  rw [invariant_queueKernel_iff_balance hqp (queueStationaryMeasure hqp hsub)]
  intro y; exact (hasSum_queueStationaryVec_balance hqp hsub y).congr_fun fun x ↦ by
    rw [queueStationaryMeasure_apply_singleton,
      ENNReal.toReal_ofReal (queueStationaryVec_nonneg hqp hsub x)]

/-- **Theorem 2**: the blockchain transaction-pool queue is positive recurrent
if and only if `λ + r₂ b < r₁ b`. -/
theorem theorem2_positiveRecurrent_iff {qp : QueueParams} (hqp : IsValidQueueParams qp)
    (x : ℕ × Fin qp.b) :
    @ProbabilityTheory.Kernel.IsPositiveRecurrent _ _ (queueKernel qp)
      (isMarkovKernel_queueKernel hqp) x ↔
    qp.lam + qp.r2 * (qp.b : ℝ) < qp.r1 * (qp.b : ℝ) := by
  refine ⟨isSubcriticalQueue_of_isPositiveRecurrent hqp, fun hsub ↦ ?_⟩
  have _ := isMarkovKernel_queueKernel hqp; have _ := isIrreducible_queueKernel hqp
  have _ := isProbabilityMeasure_queueStationaryMeasure hqp hsub
  exact (invariant_queueStationaryMeasure hqp hsub).isPositiveRecurrent_of_isIrreducible x

/-- **Theorem 3**: under `λ + r₂ b < r₁ b`, `queueKernel qp` admits a
unique invariant probability measure `π`, given by Eq. (16) with `(ω₀, ω₁)` uniquely solving the
repaired Eq. (17) (with `B₁⁽⁰⁾`). -/
theorem theorem3_stationary_distribution {qp : QueueParams} (hqp : IsValidQueueParams qp)
    (hsub : IsSubcriticalQueue qp) :
    (∃! π : Measure (ℕ × Fin qp.b), IsProbabilityMeasure π ∧ (queueKernel qp).Invariant π) ∧
    (∀ (π : Measure (ℕ × Fin qp.b)) [IsProbabilityMeasure π], (queueKernel qp).Invariant π →
      π = queueStationaryMeasure hqp hsub ∧
      (∀ j : Fin qp.b, (π {(0, j)}).toReal = queueStationaryW0 hqp hsub j) ∧
      (∀ (k : ℕ) (j : Fin qp.b),
        (π {(k + 1, j)}).toReal = (queueStationaryW1 hqp hsub ᵥ* queueRateMatrix qp ^ k) j)) ∧
    (∃! p : (Fin qp.b → ℝ) × (Fin qp.b → ℝ),
      p.1 ᵥ* queueB10 qp + p.2 ᵥ* queueA2 qp = 0 ∧
      p.1 ᵥ* queueA0 qp + p.2 ᵥ* (queueA1 qp + queueRateMatrix qp * queueA2 qp) = 0 ∧
      p.1 ⬝ᵥ (1 : Fin qp.b → ℝ) +
        (p.2 ᵥ* (1 - queueRateMatrix qp)⁻¹) ⬝ᵥ (1 : Fin qp.b → ℝ) = 1) := by
  have _ := isMarkovKernel_queueKernel hqp; have _ := isIrreducible_queueKernel hqp
  have hprob := isProbabilityMeasure_queueStationaryMeasure hqp hsub
  have hinv := invariant_queueStationaryMeasure hqp hsub
  refine ⟨⟨queueStationaryMeasure hqp hsub, ⟨hprob, hinv⟩,
      fun _ ⟨_, hπ⟩ ↦ hπ.eq_of_isProbabilityMeasure hinv⟩,
    fun π _ hπ ↦ ?_, existsUnique_queueBoundarySolution hqp hsub⟩
  have heq : π = queueStationaryMeasure hqp hsub := hπ.eq_of_isProbabilityMeasure hinv
  refine ⟨heq, fun j ↦ ?_, fun k j ↦ ?_⟩
  · rw [heq, queueStationaryMeasure_apply_singleton,
      ENNReal.toReal_ofReal (queueStationaryVec_nonneg hqp hsub _), queueStationaryVec_zero]
  · rw [heq, queueStationaryMeasure_apply_singleton,
      ENNReal.toReal_ofReal (queueStationaryVec_nonneg hqp hsub _), queueStationaryVec_succ]

end StationaryDistributionAndTheorems23

section PerformanceMeasuresAndTheorem4

/-- Stationary probability `η₁ = ω₀ e` that the pool cannot form a full block (Eq. (19)). -/
noncomputable def queueIdleProb {qp : QueueParams} (hqp : IsValidQueueParams qp)
    (hsub : IsSubcriticalQueue qp) : ℝ := queueStationaryW0 hqp hsub ⬝ᵥ (1 : Fin qp.b → ℝ)
/-- Stationary probability `η₂ = 1 - η₁` that the pool can form a full block (Section 5.3). -/
noncomputable def queueBusyProb {qp : QueueParams} (hqp : IsValidQueueParams qp)
    (hsub : IsSubcriticalQueue qp) : ℝ := 1 - queueIdleProb hqp hsub
/-- Stationary system block-pegging rate `ℜ₁ = η₂ r₁` (Eq. (20)). -/
noncomputable def systemBlockPegRate {qp : QueueParams} (hqp : IsValidQueueParams qp)
    (hsub : IsSubcriticalQueue qp) : ℝ := queueBusyProb hqp hsub * qp.r1
/-- Stationary system orphan-block rollback rate `ℜ₂ = η₂ r₂` (Section 5.3). -/
noncomputable def systemOrphanRate {qp : QueueParams} (hqp : IsValidQueueParams qp)
    (hsub : IsSubcriticalQueue qp) : ℝ := queueBusyProb hqp hsub * qp.r2
/-- Stationary block throughput `TH_block = r₁ ∑_{k=1}^∞ ω_k e` (Section 5.3). -/
noncomputable def blockThroughput {qp : QueueParams} (hqp : IsValidQueueParams qp)
    (hsub : IsSubcriticalQueue qp) : ℝ :=
  qp.r1 * ∑' k : ℕ, ∑ j : Fin qp.b, queueStationaryVec hqp hsub (k + 1, j)
/-- Stationary transaction throughput `TH = b · TH_block` (Section 5.3). -/
noncomputable def transactionThroughput {qp : QueueParams} (hqp : IsValidQueueParams qp)
    (hsub : IsSubcriticalQueue qp) : ℝ := (qp.b : ℝ) * blockThroughput hqp hsub

/-- **Theorem 4**: `TH_block = ℜ₁` and `TH = ℜ₁ b`. -/
theorem theorem4_transactionThroughput {qp : QueueParams} (hqp : IsValidQueueParams qp)
    (hsub : IsSubcriticalQueue qp) :
    blockThroughput hqp hsub = systemBlockPegRate hqp hsub ∧
    transactionThroughput hqp hsub = systemBlockPegRate hqp hsub * (qp.b : ℝ) := by
  have htsum : (∑' k : ℕ, ∑ j : Fin qp.b, queueStationaryVec hqp hsub (k + 1, j)) =
      queueBusyProb hqp hsub := by
    rw [(hasSum_queueStationaryVec_succ_level hqp hsub).tsum_eq, queueBusyProb, queueIdleProb]
    linarith [queueStationaryBoundary_norm hqp hsub]
  have hblk : blockThroughput hqp hsub = systemBlockPegRate hqp hsub := by
    rw [blockThroughput, htsum, systemBlockPegRate, mul_comm]
  exact ⟨hblk, by rw [transactionThroughput, hblk, mul_comm]⟩

/-- Exact flow conservation: `TH = λ + r₂ b`, `η₂ = (λ + r₂ b) / (r₁ b)`, `0 < η₁ < 1`,
`0 < η₂`. -/
theorem transactionThroughput_eq_totalArrivalRate {qp : QueueParams} (hqp : IsValidQueueParams qp)
    (hsub : IsSubcriticalQueue qp) :
    transactionThroughput hqp hsub = qp.lam + qp.r2 * (qp.b : ℝ) ∧
    queueBusyProb hqp hsub = (qp.lam + qp.r2 * (qp.b : ℝ)) / (qp.r1 * (qp.b : ℝ)) ∧
    0 < queueIdleProb hqp hsub ∧ 0 < queueBusyProb hqp hsub ∧ queueIdleProb hqp hsub < 1 := by
  have _ := isProbabilityMeasure_queueStationaryMeasure hqp hsub
  have hflow := queue_flow_conservation_of_invariant hqp (invariant_queueStationaryMeasure hqp hsub)
  have hsum0 : (∑ j : Fin qp.b, (queueStationaryMeasure hqp hsub {(0, j)}).toReal) =
      queueIdleProb hqp hsub := by
    simp only [queueIdleProb, dotProduct, Pi.one_apply, mul_one]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [queueStationaryMeasure_apply_singleton,
        ENNReal.toReal_ofReal (queueStationaryVec_nonneg hqp hsub _), queueStationaryVec_zero]
  rw [hsum0] at hflow
  have hth : transactionThroughput hqp hsub = qp.lam + qp.r2 * (qp.b : ℝ) := by
    rw [(theorem4_transactionThroughput hqp hsub).2, systemBlockPegRate, queueBusyProb]; linarith
  have hb_pos : (0 : ℝ) < (qp.b : ℝ) := Nat.cast_pos.mpr (queueParams_b_pos hqp)
  have hr1b_pos : 0 < qp.r1 * (qp.b : ℝ) := mul_pos hqp.2.1 hb_pos
  have hbusy : queueBusyProb hqp hsub = (qp.lam + qp.r2 * (qp.b : ℝ)) / (qp.r1 * (qp.b : ℝ)) := by
    rw [eq_div_iff hr1b_pos.ne', queueBusyProb]; linarith
  have hidle_pos : 0 < queueIdleProb hqp hsub := by
    let j0 : Fin qp.b := ⟨0, queueParams_b_pos hqp⟩
    simp only [queueIdleProb, dotProduct, Pi.one_apply, mul_one]
    exact lt_of_lt_of_le (queueStationaryW0_pos hqp hsub j0)
      (Finset.single_le_sum (fun j _ ↦ (queueStationaryW0_pos hqp hsub j).le) (Finset.mem_univ j0))
  have hbusy_pos : 0 < queueBusyProb hqp hsub := by
    rw [hbusy]; exact div_pos (by nlinarith [hqp.1, hqp.2.2.1, hb_pos]) hr1b_pos
  exact ⟨hth, hbusy, hidle_pos, hbusy_pos, by rw [queueBusyProb] at hbusy_pos; linarith⟩

end PerformanceMeasuresAndTheorem4

section Algorithm2CouplingAndWitnesses

/-- **Algorithm 2** correctness: termination of Eq. (18), convergence
`R_n → R`, and exact throughput `TH = ℜ₁ b`. -/
theorem alg2_correctness {qp : QueueParams} (hqp : IsValidQueueParams qp)
    (hsub : IsSubcriticalQueue qp) {ε : ℝ} (hε : 0 < ε) :
    (∃ n : ℕ, (open scoped Matrix.Norms.Operator in
      ‖queueRateIter qp (n + 1) - queueRateIter qp n‖) < ε) ∧
    Filter.Tendsto (queueRateIter qp) Filter.atTop (nhds (queueRateMatrix qp)) ∧
    transactionThroughput hqp hsub = systemBlockPegRate hqp hsub * (qp.b : ℝ) :=
  ⟨exists_norm_queueRateIter_sub_lt hqp hsub hε, tendsto_queueRateIter hqp hsub,
    (theorem4_transactionThroughput hqp hsub).2⟩

/-- End-to-end coupling of the dynamic PBFT voting process (Algorithm 1) with the blockchain
transaction-pool queue (Algorithm 2). -/
theorem coupled_pbft_blockchain_system {vp : VotingParams} (hvp : IsValidVotingParams vp)
    {lam : ℝ} {b : ℕ} (hlam : 0 < lam) (hb : 1 ≤ b)
    (hsub : lam + orphanRollbackRate hvp * (b : ℝ) < blockPegRate hvp * (b : ℝ)) :
    let qp := coupledQueueParams hvp lam b
    let hqp : IsValidQueueParams qp := isValidQueueParams_coupled hvp hlam hb
    let hsub' : IsSubcriticalQueue qp := hsub
    (∀ x : ℕ × Fin qp.b,
      @ProbabilityTheory.Kernel.IsPositiveRecurrent _ _ (queueKernel qp)
        (isMarkovKernel_queueKernel hqp) x) ∧
    (∃! π : Measure (ℕ × Fin qp.b), IsProbabilityMeasure π ∧ (queueKernel qp).Invariant π) ∧
    systemBlockPegRate hqp hsub' =
      vp.β * queueBusyProb hqp hsub' * blockApprovalProb hvp ∧
    systemOrphanRate hqp hsub' =
      vp.β * queueBusyProb hqp hsub' * orphanRollbackProb hvp ∧
    transactionThroughput hqp hsub' =
      vp.β * queueBusyProb hqp hsub' * blockApprovalProb hvp * (b : ℝ) ∧
    transactionThroughput hqp hsub' = lam + orphanRollbackRate hvp * (b : ℝ) := by
  intro qp hqp hsub'
  have hpeg : systemBlockPegRate hqp hsub' =
      vp.β * queueBusyProb hqp hsub' * blockApprovalProb hvp := by
    rw [systemBlockPegRate]; change queueBusyProb hqp hsub' * blockPegRate hvp = _
    rw [blockPegRate_eq]; ring
  have horph : systemOrphanRate hqp hsub' =
      vp.β * queueBusyProb hqp hsub' * orphanRollbackProb hvp := by
    rw [systemOrphanRate]; change queueBusyProb hqp hsub' * orphanRollbackRate hvp = _
    rw [orphanRollbackRate_eq]; ring
  refine ⟨fun x ↦ (theorem2_positiveRecurrent_iff hqp x).mpr hsub',
    (theorem3_stationary_distribution hqp hsub').1, hpeg, horph, ?_,
    (transactionThroughput_eq_totalArrivalRate hqp hsub').1⟩
  rw [(theorem4_transactionThroughput hqp hsub').2, hpeg]; rfl

/-- Unconditional non-degenerate witness for the standalone blockchain transaction-pool queue at
`defaultQueueParams = ⟨1, 2, 1/2, 2⟩`. -/
theorem queue_nonvacuity_witness :
    let qp := defaultQueueParams
    let hqp : IsValidQueueParams qp := isValidQueueParams_default
    let hsub : IsSubcriticalQueue qp := isSubcriticalQueue_default
    IsValidQueueParams qp ∧ IsSubcriticalQueue qp ∧
    @ProbabilityTheory.Kernel.IsPositiveRecurrent _ _ (queueKernel qp)
      (isMarkovKernel_queueKernel hqp) (0, ⟨0, by decide⟩) ∧
    transactionThroughput hqp hsub = 2 ∧
    queueBusyProb hqp hsub = 1 / 2 ∧
    queueIdleProb hqp hsub = 1 / 2 := by
  intro qp hqp hsub
  have hflow := transactionThroughput_eq_totalArrivalRate hqp hsub
  have hlam : qp.lam = 1 := rfl; have hr1 : qp.r1 = 2 := rfl
  have hr2 : qp.r2 = 1 / 2 := rfl; have hb : qp.b = 2 := rfl
  have hth : transactionThroughput hqp hsub = 2 := by rw [hflow.1, hlam, hr2, hb]; norm_num
  have hbusy : queueBusyProb hqp hsub = 1 / 2 := by rw [hflow.2.1, hlam, hr1, hr2, hb]; norm_num
  exact ⟨hqp, hsub, (theorem2_positiveRecurrent_iff hqp (0, ⟨0, by decide⟩)).mpr hsub, hth, hbusy,
    by have : queueBusyProb hqp hsub = 1 - queueIdleProb hqp hsub := rfl; linarith⟩

/-- Unconditional non-degenerate joint-hypothesis witness for the coupled two-stage PBFT-blockchain
system (`coupled_pbft_blockchain_system`), with non-trivial block capacity `b = 2`. -/
theorem coupled_pbft_blockchain_nonvacuity :
    ∃ (vp : VotingParams) (hvp : IsValidVotingParams vp) (lam : ℝ) (b : ℕ)
      (hlam : 0 < lam) (hb : 1 ≤ b)
      (hsub : lam + orphanRollbackRate hvp * (b : ℝ) < blockPegRate hvp * (b : ℝ)),
      2 ≤ b ∧
      let qp := coupledQueueParams hvp lam b
      let hqp : IsValidQueueParams qp := isValidQueueParams_coupled hvp hlam hb
      (∀ x : ℕ × Fin qp.b,
        @ProbabilityTheory.Kernel.IsPositiveRecurrent _ _ (queueKernel qp)
          (isMarkovKernel_queueKernel hqp) x) ∧
      (∃! π : Measure (ℕ × Fin qp.b), IsProbabilityMeasure π ∧ (queueKernel qp).Invariant π) ∧
      transactionThroughput hqp hsub = lam + orphanRollbackRate hvp * (b : ℝ) := by
  obtain ⟨vp, hvp, hgap⟩ := exists_votingParams_orphanRollbackRate_lt_blockPegRate
  let lam : ℝ := blockPegRate hvp - orphanRollbackRate hvp
  have hlam : 0 < lam := sub_pos.mpr hgap
  have hb : 1 ≤ (2 : ℕ) := by decide
  have hsub : lam + orphanRollbackRate hvp * ((2 : ℕ) : ℝ) < blockPegRate hvp * ((2 : ℕ) : ℝ) := by
    push_cast; dsimp only [lam]; linarith
  have hsys := coupled_pbft_blockchain_system hvp hlam hb hsub
  exact ⟨vp, hvp, lam, 2, hlam, hb, hsub, le_rfl, hsys.1, hsys.2.1, hsys.2.2.2.2.2⟩

end Algorithm2CouplingAndWitnesses

end Papers.arxiv_2210_14003
