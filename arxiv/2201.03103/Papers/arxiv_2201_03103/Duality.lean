module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giulia De Pasquale, Kevin D. Smith,
   Francesco Bullo, Maria Elena Valcher, "Dual Seminorms, Ergodic Coefficients and
   Semicontraction Theory", arXiv:2201.03103 (v3), https://arxiv.org/abs/2201.03103. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.ProbabilityMassFunction.SimplexRounding
public import Mathlib.Basic.ENNReal.Holder
public import Papers.arxiv_2201_03103.SeminormCore

import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.Analysis.Normed.Group.Quotient

/-!
# Consensus Seminorms, Dual Seminorms, Markov Contraction, and Matrix Duality

Formalization of `arXiv:2201.03103v3` (`main.tex:489-670, 912-942, 1141-1160, 2177-2384`) under
standard Lean axioms: consensus & TV formulas, dual seminorms (`dualSeminormOn`, `dualSeminorm`),
Hölder duality & Markov contraction (`markov_contraction_ineq`), Appendix gradient/coefficient
lemmas (`lpNormGrad`, `exists_distCoefMap`, `exists_projCoefMap`), and matrix/log duality
(`distSeminorm_eq_dualSeminorm_projSeminorm`, `projSeminorm_eq_dualSeminorm_distSeminorm`,
`inducedSeminorm_proj_transpose_eq_dist`, `ergodicityCoeffLpSubspace_eq_inducedSeminorm_dist`,
`logSeminorm_dist_eq_proj_transpose`).
-/

public section

open ENNReal Filter Matrix Set Submodule Topology
open scoped Matrix InnerProductSpace NNReal

namespace Papers.arxiv_2201_03103

/-! ### 1. Consensus seminorms and stationary distribution examples (`main.tex:489-512`) -/

section ConsensusExamples

/-- For `0 < n`, the consensus $\ell_1$-projection seminorm equals
$\sum_i |x_i - x_{\mathrm{avg}}|$. -/
theorem projSeminorm_one_consensus_eq {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    projSeminorm 1 (Submodule.span ℝ {onesVec n}) x = ∑ i : Fin n, |x i - avgVec x| := by
  rw [projSeminorm_span_onesVec, weightedSeminorm_apply, PiLp.norm_eq_of_L1]
  simp only [centeringProj_mulVec_apply hn x, Real.norm_eq_abs]

private lemma sum_sq_sub_avgVec {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    ∑ i : Fin n, (x i - avgVec x) ^ 2 =
      (1 / (2 * (n : ℝ))) * ∑ i : Fin n, ∑ j : Fin n, (x i - x j) ^ 2 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hL : ∑ i : Fin n, (x i - avgVec x) ^ 2 =
      (∑ i : Fin n, x i ^ 2) - (∑ i : Fin n, x i) ^ 2 / (n : ℝ) := by
    simp_rw [show ∀ i : Fin n, (x i - avgVec x) ^ 2 =
        x i ^ 2 - 2 * avgVec x * x i + avgVec x ^ 2 from fun _ ↦ by ring,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, avgVec_def]
    field_simp [hn0]; ring
  have hR : ∑ i : Fin n, ∑ j : Fin n, (x i - x j) ^ 2 =
      2 * (n : ℝ) * (∑ i : Fin n, x i ^ 2) - 2 * (∑ i : Fin n, x i) ^ 2 := by
    simp_rw [show ∀ i j : Fin n, (x i - x j) ^ 2 = x i ^ 2 - 2 * (x i * x j) + x j ^ 2 from
        fun _ _ ↦ by ring, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  rw [hL, hR]; field_simp [hn0]

/-- For `0 < n`, the consensus $\ell_2$-projection seminorm equals
$\sqrt{\frac{1}{2n} \sum_{i,j} (x_i - x_j)^2}$ (correcting the missing factor $1/2$ in the source
display). -/
theorem projSeminorm_two_consensus_eq {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    projSeminorm 2 (Submodule.span ℝ {onesVec n}) x =
      √((1 / (2 * (n : ℝ))) * ∑ i : Fin n, ∑ j : Fin n, (x i - x j) ^ 2) := by
  have hsq : projSeminorm 2 (Submodule.span ℝ {onesVec n}) x ^ 2 =
      (1 / (2 * (n : ℝ))) * ∑ i : Fin n, ∑ j : Fin n, (x i - x j) ^ 2 := by
    rw [projSeminorm_span_onesVec, weightedSeminorm_apply, norm_toLp_two_sq, dotProduct]
    simp_rw [centeringProj_mulVec_apply hn x, ← sq]
    exact sum_sq_sub_avgVec hn x
  rw [← Real.sqrt_sq (apply_nonneg _ _), hsq]

/-- Explicit counterexample at $n = 2$, $x = (1, 0)^\top$ refuting the unscaled formula
$\sqrt{\frac{1}{n} \sum_{i,j} (x_i - x_j)^2}$ for the consensus $\ell_2$-projection seminorm. -/
theorem exists_not_consensus_proj_two_without_half :
    ∃ (n : ℕ) (_ : 0 < n) (x : Fin n → ℝ),
      projSeminorm 2 (Submodule.span ℝ {onesVec n}) x ≠
        √((1 / (n : ℝ)) * ∑ i : Fin n, ∑ j : Fin n, (x i - x j) ^ 2) := by
  let x : Fin 2 → ℝ := ![1, 0]
  refine ⟨2, by norm_num, x, fun heq ↦ ?_⟩
  have hsq := congrArg (· ^ 2) heq
  rw [projSeminorm_two_consensus_eq (by norm_num) x,
    Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at hsq
  simp [x, Fin.sum_univ_two] at hsq

/-- For `[NeZero n]`, the consensus $\ell_\infty$-projection seminorm equals
$\max_i |x_i - x_{\mathrm{avg}}|$. -/
theorem projSeminorm_top_consensus_eq {n : ℕ} [NeZero n] (x : Fin n → ℝ) :
    projSeminorm ∞ (Submodule.span ℝ {onesVec n}) x =
      Finset.univ.sup' Finset.univ_nonempty (fun i : Fin n ↦ |x i - avgVec x|) := by
  have hn : 0 < n := NeZero.pos n
  rw [projSeminorm_span_onesVec, weightedSeminorm_apply, PiLp.norm_eq_ciSup]
  refine le_antisymm (ciSup_le fun i ↦ ?_) (Finset.sup'_le _ _ fun i _ ↦ ?_)
  · rw [PiLp.toLp_apply, centeringProj_mulVec_apply hn x i, Real.norm_eq_abs]
    exact Finset.le_sup' (fun j : Fin n ↦ |x j - avgVec x|) (Finset.mem_univ i)
  · have hle := le_ciSup (Finite.bddAbove_range
      (f := fun j : Fin n ↦ ‖(WithLp.toLp ∞ (centeringProj n *ᵥ x)) j‖)) i
    simpa [PiLp.toLp_apply, centeringProj_mulVec_apply hn x i, Real.norm_eq_abs] using hle

/-- Every real vector `x : Fin n → ℝ` admits a permutation sorting its entries in nonincreasing
order. -/
theorem exists_antitone_perm {n : ℕ} (x : Fin n → ℝ) :
    ∃ σ : Equiv.Perm (Fin n), Antitone (x ∘ σ) :=
  ⟨Tuple.sortDesc x, Tuple.antitone_sortDesc x⟩

/-- For `0 < n` and any descending sort permutation `σ` of `x`, the consensus $\ell_1$-distance
seminorm equals $\sum_{i < \lfloor n/2 \rfloor} x_{\sigma(i)} -
\sum_{i \ge \lceil n/2 \rceil} x_{\sigma(i)}$. -/
theorem distSeminorm_one_consensus_eq {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ)
    {σ : Equiv.Perm (Fin n)} (hσ : Antitone (x ∘ σ)) :
    distSeminorm 1 (Submodule.span ℝ {onesVec n}) x =
      (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < n / 2), x (σ i)) -
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (n + 1) / 2 ≤ i.1), x (σ i) := by
  let y : Fin n → ℝ := x ∘ σ
  let A : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ i.1 < n / 2)
  let B : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ (n + 1) / 2 ≤ i.1)
  have hrev_mem : ∀ i : Fin n, (n + 1) / 2 ≤ (Fin.rev i).1 ↔ i.1 < n / 2 := fun i ↦ by
    rw [Fin.val_rev]; omega
  have hsum_rev : ∀ f : Fin n → ℝ, ∑ i ∈ B, f i = ∑ i ∈ A, f (Fin.rev i) := fun f ↦
    (Finset.sum_bij (fun i _ ↦ Fin.rev i)
      (fun i hi ↦ by simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
                     exact (hrev_mem i).mpr hi)
      (fun _ _ _ _ hij ↦ Fin.rev_injective hij)
      (fun j hj ↦ ⟨Fin.rev j, by
        simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact (hrev_mem (Fin.rev j)).mp (by simpa [Fin.rev_rev] using hj), Fin.rev_rev j⟩)
      (fun _ _ ↦ rfl)).symm
  have hcard : B.card = A.card := by
    simpa [Finset.sum_const, nsmul_eq_mul] using hsum_rev (fun _ ↦ (1 : ℝ))
  have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun i hiA hiB ↦ by
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hiA hiB; omega
  have hperm : ∀ α : ℝ, ‖WithLp.toLp 1 (x - α • onesVec n)‖ = ∑ i : Fin n, |y i - α| := fun α ↦ by
    rw [PiLp.norm_eq_of_L1]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, onesVec_apply, mul_one, Real.norm_eq_abs]
    exact (Equiv.sum_comp σ (fun i ↦ |x i - α|)).symm
  rw [distSeminorm_span_onesVec_eq]
  refine le_antisymm ?_ ?_
  · let iMid : Fin n := ⟨n / 2, Nat.div_lt_self hn (by decide)⟩
    let α : ℝ := y iMid
    have hle : sInf {r : ℝ | ∃ β : ℝ, r = ‖WithLp.toLp 1 (x - β • onesVec n)‖} ≤
        ‖WithLp.toLp 1 (x - α • onesVec n)‖ :=
      csInf_le ⟨0, by rintro _ ⟨_, rfl⟩; exact norm_nonneg _⟩ ⟨α, rfl⟩
    let M : Finset (Fin n) :=
      Finset.univ.filter (fun i : Fin n ↦ n / 2 ≤ i.1 ∧ i.1 < (n + 1) / 2)
    have hpart : A ∪ B ∪ M = Finset.univ := by
      ext i; simp only [A, B, M, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]; omega
    have hdisj_M : Disjoint (A ∪ B) M := Finset.disjoint_left.mpr fun i hiAB hiM ↦ by
      simp only [A, B, M, Finset.mem_union, Finset.mem_filter] at hiAB hiM
      rcases hiAB with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    have hA : ∑ i ∈ A, |y i - α| = (∑ i ∈ A, y i) - (A.card : ℝ) * α := by
      rw [Finset.sum_congr rfl fun i hi ↦
          abs_of_nonneg (sub_nonneg.mpr (hσ ((Finset.mem_filter.mp hi).2.le))),
        Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have hB : ∑ i ∈ B, |y i - α| = (B.card : ℝ) * α - ∑ i ∈ B, y i := by
      have hsub : ∀ i ∈ B, |y i - α| = α - y i := fun i hi ↦ by
        have hi' : (n + 1) / 2 ≤ i.1 := (Finset.mem_filter.mp hi).2
        have hle' : iMid ≤ i := Fin.le_def.mpr (by change n / 2 ≤ i.1; omega)
        rw [abs_of_nonpos (sub_nonpos.mpr (hσ hle')), neg_sub]
      rw [Finset.sum_congr rfl hsub, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have hM : ∑ i ∈ M, |y i - α| = 0 := Finset.sum_eq_zero fun i hi ↦ by
      have hi' : n / 2 ≤ i.1 ∧ i.1 < (n + 1) / 2 := (Finset.mem_filter.mp hi).2
      have him : i = iMid := Fin.ext (by change i.1 = n / 2; omega)
      simp [him, α]
    have hnorm : ‖WithLp.toLp 1 (x - α • onesVec n)‖ = (∑ i ∈ A, y i) - ∑ i ∈ B, y i := by
      rw [hperm α, ← hpart, Finset.sum_union hdisj_M, Finset.sum_union hdisj, hA, hB, hM, hcard]
      ring
    exact hle.trans_eq hnorm
  · refine le_csInf ⟨‖WithLp.toLp 1 (x - 0 • onesVec n)‖, 0, rfl⟩ fun _ ⟨α, hα⟩ ↦ ?_
    subst hα; rw [hperm α]
    calc (∑ i ∈ A, y i) - ∑ i ∈ B, y i
        = ∑ i ∈ A, (y i - y (Fin.rev i)) := by rw [hsum_rev y, ← Finset.sum_sub_distrib]
      _ ≤ ∑ i ∈ A, (|y i - α| + |y (Fin.rev i) - α|) := Finset.sum_le_sum fun i _ ↦ by
          linarith [le_abs_self (y i - α), neg_le_abs (y (Fin.rev i) - α)]
      _ = ∑ i ∈ A ∪ B, |y i - α| := by
          rw [Finset.sum_add_distrib, ← hsum_rev (fun i ↦ |y i - α|), ← Finset.sum_union hdisj]
      _ ≤ ∑ i : Fin n, |y i - α| :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ abs_nonneg _

/-- For `0 < n`, the consensus $\ell_2$-distance seminorm coincides with the consensus
$\ell_2$-projection seminorm and equals $\sqrt{\frac{1}{2n}\sum_{i,j}(x_i - x_j)^2}$. -/
theorem distSeminorm_two_consensus_eq {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    distSeminorm 2 (Submodule.span ℝ {onesVec n}) x =
        projSeminorm 2 (Submodule.span ℝ {onesVec n}) x ∧
      distSeminorm 2 (Submodule.span ℝ {onesVec n}) x =
        √((1 / (2 * (n : ℝ))) * ∑ i : Fin n, ∑ j : Fin n, (x i - x j) ^ 2) := by
  have heq : distSeminorm 2 (Submodule.span ℝ {onesVec n}) x =
      projSeminorm 2 (Submodule.span ℝ {onesVec n}) x := by
    refine le_antisymm
      ((distSeminorm_le_min_norm_projSeminorm 2 _ x).trans (min_le_right _ _)) ?_
    rw [le_distSeminorm_iff]; rintro u hu
    obtain ⟨α, rfl⟩ := Submodule.mem_span_singleton.mp hu
    have hdecomp : x - α • onesVec n = (centeringProj n *ᵥ x) + (avgVec x - α) • onesVec n := by
      ext i; simp [centeringProj_mulVec_apply hn x i, onesVec_apply]
    have horth : dotProduct (centeringProj n *ᵥ x) ((avgVec x - α) • onesVec n) = 0 := by
      rw [dotProduct_smul, smul_eq_mul, dotProduct_comm, centeringProj_def,
        dotProduct_orthProjVec_mulVec, mul_zero]
    have hsq : projSeminorm 2 (Submodule.span ℝ {onesVec n}) x ^ 2 ≤
        ‖WithLp.toLp 2 (x - α • onesVec n)‖ ^ 2 := by
      rw [projSeminorm_span_onesVec, weightedSeminorm_apply, norm_toLp_two_sq, norm_toLp_two_sq,
        hdecomp, dotProduct_add, add_dotProduct, add_dotProduct,
        dotProduct_comm ((avgVec x - α) • onesVec n), horth]
      have hnn : 0 ≤ dotProduct ((avgVec x - α) • onesVec n) ((avgVec x - α) • onesVec n) := by
        rw [← norm_toLp_two_sq]; exact sq_nonneg _
      linarith
    nlinarith [apply_nonneg (projSeminorm 2 (Submodule.span ℝ {onesVec n})) x,
      norm_nonneg (WithLp.toLp 2 (x - α • onesVec n))]
  exact ⟨heq, heq.trans (projSeminorm_two_consensus_eq hn x)⟩

/-- Explicit counterexample at $n = 2$, $x = (1, 0)^\top$ refuting the unscaled formula
$\sqrt{\frac{1}{n} \sum_{i,j} (x_i - x_j)^2}$ for the consensus $\ell_2$-distance seminorm. -/
theorem exists_not_consensus_dist_two_without_half :
    ∃ (n : ℕ) (_ : 0 < n) (x : Fin n → ℝ),
      distSeminorm 2 (Submodule.span ℝ {onesVec n}) x ≠
        √((1 / (n : ℝ)) * ∑ i : Fin n, ∑ j : Fin n, (x i - x j) ^ 2) := by
  obtain ⟨n, hn, x, hne⟩ := exists_not_consensus_proj_two_without_half
  exact ⟨n, hn, x, by rwa [(distSeminorm_two_consensus_eq hn x).1]⟩

/-- For `[NeZero n]`, the consensus $\ell_\infty$-distance seminorm equals half the span seminorm
and half the sorted range $x_{\sigma(0)} - x_{\sigma(n-1)}$. -/
theorem distSeminorm_top_consensus_eq {n : ℕ} [NeZero n] (x : Fin n → ℝ)
    {σ : Equiv.Perm (Fin n)} (hσ : Antitone (x ∘ σ)) :
    distSeminorm ∞ (Submodule.span ℝ {onesVec n}) x = (1 / 2 : ℝ) * Matrix.spanSeminorm x ∧
      distSeminorm ∞ (Submodule.span ℝ {onesVec n}) x =
        (1 / 2 : ℝ) * (x (σ ⟨0, NeZero.pos n⟩) -
          x (σ ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩)) := by
  have hn : 0 < n := NeZero.pos n
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty x
  let m : ℝ := Finset.univ.inf' Finset.univ_nonempty x
  have hspan : distSeminorm ∞ (Submodule.span ℝ {onesVec n}) x =
      (1 / 2 : ℝ) * Matrix.spanSeminorm x := by
    rw [distSeminorm_span_onesVec_eq, Matrix.spanSeminorm_def]
    refine le_antisymm ?_ ?_
    · let α : ℝ := (M + m) / 2
      have hle : sInf {r : ℝ | ∃ β : ℝ, r = ‖WithLp.toLp ∞ (x - β • onesVec n)‖} ≤
          ‖WithLp.toLp ∞ (x - α • onesVec n)‖ :=
        csInf_le ⟨0, by rintro _ ⟨_, rfl⟩; exact norm_nonneg _⟩ ⟨α, rfl⟩
      have hnorm : ‖WithLp.toLp ∞ (x - α • onesVec n)‖ ≤ (1 / 2 : ℝ) * (M - m) := by
        rw [PiLp.norm_eq_ciSup]
        refine Real.iSup_le (fun i ↦ ?_) (mul_nonneg (by norm_num) ?_)
        · rw [PiLp.toLp_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, onesVec_apply, mul_one,
            Real.norm_eq_abs, abs_sub_le_iff]
          have hhi : x i ≤ M := Finset.le_sup' x (Finset.mem_univ i)
          have hlo : m ≤ x i := Finset.inf'_le x (Finset.mem_univ i)
          dsimp only [α]; exact ⟨by linarith, by linarith⟩
        · linarith [(Finset.inf'_le x (Finset.mem_univ ⟨0, hn⟩)).trans
            (Finset.le_sup' x (Finset.mem_univ ⟨0, hn⟩))]
      exact hle.trans hnorm
    · refine le_csInf ⟨‖WithLp.toLp ∞ (x - 0 • onesVec n)‖, 0, rfl⟩ fun _ ⟨α, hα⟩ ↦ ?_
      subst hα
      obtain ⟨iMax, _, hiMax⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty x
      obtain ⟨iMin, _, hiMin⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty x
      have hpt : ∀ i, |x i - α| ≤ ‖WithLp.toLp ∞ (x - α • onesVec n)‖ := fun i ↦ by
        simpa [PiLp.toLp_apply, Real.norm_eq_abs, onesVec_apply] using
          PiLp.norm_apply_le (WithLp.toLp ∞ (x - α • onesVec n)) i
      have hdiff : M - m ≤ |x iMax - α| + |x iMin - α| := by
        dsimp only [M, m]; rw [hiMax, hiMin]
        linarith [le_abs_self (x iMax - α), neg_le_abs (x iMin - α)]
      linarith [hpt iMax, hpt iMin]
  have hM : M = x (σ ⟨0, hn⟩) := le_antisymm
    (Finset.sup'_le _ _ fun i _ ↦ by
      have h0 : (⟨0, hn⟩ : Fin n) ≤ σ.symm i := Nat.zero_le _
      simpa using hσ h0)
    (Finset.le_sup' x (Finset.mem_univ _))
  have hm : m = x (σ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) := le_antisymm
    (Finset.inf'_le x (Finset.mem_univ _))
    (Finset.le_inf' _ _ fun i _ ↦ by
      have hlast : σ.symm i ≤ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ :=
        Fin.le_def.mpr (Nat.le_pred_of_lt (σ.symm i).isLt)
      simpa using hσ hlast)
  refine ⟨hspan, hspan.trans ?_⟩
  rw [Matrix.spanSeminorm_def]; change (1 / 2 : ℝ) * (M - m) = _; rw [hM, hm]

end ConsensusExamples

/-! ### 2. Total variation distance (`main.tex:514-530`) -/

section TotalVariationExample

/-- For any two probability distributions `x, y ∈ Optimization.probSimplex n`, the discrete total
variation distance equals $\frac{1}{2} \seminorm{x - y}{\proj, 1}$ with consensus kernel. -/
theorem finTvDist_eq_half_projSeminorm_one {n : ℕ} {x y : Fin n → ℝ}
    (hx : x ∈ Optimization.probSimplex n) (hy : y ∈ Optimization.probSimplex n) :
    ProbabilityTheory.finTvDist x y =
      (1 / 2 : ℝ) * projSeminorm 1 (Submodule.span ℝ {onesVec n}) (x - y) := by
  have hn : 0 < n := Optimization.pos_of_probSimplex_nonempty ⟨x, hx⟩
  have havg : avgVec (x - y) = 0 := by
    rw [avgVec_def]
    simp only [Pi.sub_apply, Finset.sum_sub_distrib, hx.2, hy.2, sub_self, zero_div]
  rw [ProbabilityTheory.finTvDist_apply, projSeminorm_one_consensus_eq hn (x - y), havg]
  simp only [Pi.sub_apply, sub_zero]

end TotalVariationExample

/-! ### 3. Dual seminorms (`def:dseminorm`, `the:wellp`, `main.tex:549-583`) -/

section DualSeminorm

private noncomputable def sSupBilinSeminorm {E F : Type*} [TopologicalSpace E] [AddCommGroup E]
    [Module ℝ E] [AddCommGroup F] [Module ℝ F] (S : Set E) (hS_comp : IsCompact S)
    (hS0 : (0 : E) ∈ S) (hS_sgn : ∀ c : ℝ, |c| = 1 → ∀ y ∈ S, c • y ∈ S)
    (B : F →ₗ[ℝ] E →ₗ[ℝ] ℝ) (hB_cont : ∀ f : F, Continuous fun y : E ↦ B f y) :
    Seminorm ℝ F :=
  have hzero : sSup ((fun y : E ↦ B 0 y) '' S) = 0 :=
    le_antisymm (csSup_le (Set.Nonempty.image _ ⟨0, hS0⟩) fun _ ⟨y, _, hy⟩ ↦ by
      dsimp only at hy; rw [← hy, map_zero, LinearMap.zero_apply])
      (le_csSup (hS_comp.bddAbove_image (hB_cont 0).continuousOn) ⟨0, hS0, by simp⟩)
  { toFun := fun f ↦ sSup ((fun y : E ↦ B f y) '' S)
    map_zero' := hzero
    add_le' := fun f g ↦ csSup_le (Set.Nonempty.image _ ⟨0, hS0⟩) (by
      rintro _ ⟨y, hy, rfl⟩
      have hf := le_csSup (hS_comp.bddAbove_image (hB_cont f).continuousOn) ⟨y, hy, rfl⟩
      have hg := le_csSup (hS_comp.bddAbove_image (hB_cont g).continuousOn) ⟨y, hy, rfl⟩
      dsimp only; rw [map_add, LinearMap.add_apply]; exact add_le_add hf hg)
    neg' := fun f ↦ by
      have hneg1 : |(-1 : ℝ)| = 1 := by norm_num
      refine le_antisymm (csSup_le (Set.Nonempty.image _ ⟨0, hS0⟩) ?_)
        (csSup_le (Set.Nonempty.image _ ⟨0, hS0⟩) ?_) <;> rintro _ ⟨y, hy, rfl⟩
      · simpa using le_csSup (hS_comp.bddAbove_image (hB_cont f).continuousOn)
          ⟨(-1 : ℝ) • y, hS_sgn (-1) hneg1 y hy, rfl⟩
      · simpa using le_csSup (hS_comp.bddAbove_image (hB_cont (-f)).continuousOn)
          ⟨(-1 : ℝ) • y, hS_sgn (-1) hneg1 y hy, rfl⟩
    smul' := fun c f ↦ by
      rcases eq_or_ne c 0 with rfl | hc
      · rw [zero_smul, norm_zero, zero_mul]; exact hzero
      · let sgn : ℝ := if 0 ≤ c then 1 else -1
        have hsgn : |sgn| = 1 := by simp only [sgn]; split_ifs <;> norm_num
        have hsgn_sq : sgn * sgn = 1 := by simp only [sgn]; split_ifs <;> norm_num
        have hcs : c = ‖c‖ * sgn := by
          rw [Real.norm_eq_abs]; simp only [sgn]; split_ifs with hc0
          · rw [abs_of_nonneg hc0, mul_one]
          · rw [abs_of_neg (lt_of_not_ge hc0)]; ring
        have hmul : ∀ y : E, B (c • f) y = ‖c‖ * B f (sgn • y) := fun y ↦ by
          simp only [LinearMap.smul_apply, smul_eq_mul, map_smul]; nth_rw 1 [hcs]; ring
        refine le_antisymm (csSup_le (Set.Nonempty.image _ ⟨0, hS0⟩) ?_) ?_
        · rintro _ ⟨y, hy, rfl⟩
          have hval := le_csSup (hS_comp.bddAbove_image (hB_cont f).continuousOn)
            ⟨sgn • y, hS_sgn sgn hsgn y hy, rfl⟩
          dsimp only; rw [hmul]; exact mul_le_mul_of_nonneg_left hval (norm_nonneg c)
        · have hle : sSup ((fun y : E ↦ B f y) '' S) ≤
              ‖c‖⁻¹ * sSup ((fun y : E ↦ B (c • f) y) '' S) := by
            refine csSup_le (Set.Nonempty.image _ ⟨0, hS0⟩) ?_
            rintro _ ⟨y, hy, rfl⟩
            have hval := le_csSup (hS_comp.bddAbove_image (hB_cont (c • f)).continuousOn)
              ⟨sgn • y, hS_sgn sgn hsgn y hy, rfl⟩
            have hfy : B f y = ‖c‖⁻¹ * B (c • f) (sgn • y) := by
              rw [hmul, smul_smul, hsgn_sq, one_smul, ← mul_assoc,
                inv_mul_cancel₀ (norm_ne_zero_iff.mpr hc), one_mul]
            dsimp only; rw [hfy]
            exact mul_le_mul_of_nonneg_left hval (inv_nonneg.mpr (norm_nonneg c))
          have hpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
          calc ‖c‖ * sSup _ ≤ ‖c‖ * (‖c‖⁻¹ * sSup _) := mul_le_mul_of_nonneg_left hle hpos.le
            _ = sSup _ := by rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] }

private lemma continuous_seminormOn {n : ℕ} (V : Submodule ℝ (Fin n → ℝ)) (s : Seminorm ℝ V) :
    Continuous s := by
  let b := Module.finBasis ℝ V
  let s' : Seminorm ℝ (Fin (Module.finrank ℝ V) → ℝ) := s.comp b.equivFun.symm.toLinearMap
  have hcomp : (s : V → ℝ) = fun v ↦ s' (b.equivFun v) := by ext v; simp [s']
  rw [hcomp]
  exact (continuous_seminorm s').comp b.equivFun.toLinearMap.continuous_of_finiteDimensional

private def kerOn {n : ℕ} (V : Submodule ℝ (Fin n → ℝ)) (s : Seminorm ℝ V) : Submodule ℝ V where
  carrier := {w | s w = 0}
  zero_mem' := map_zero s
  add_mem' {x y} hx hy := le_antisymm
    ((map_add_le_add s x y).trans_eq (by rw [hx, hy, add_zero])) (apply_nonneg s _)
  smul_mem' c {x} hx := by
    change s (c • x) = 0; change s x = 0 at hx; rw [map_smul_eq_mul, hx, mul_zero]

private def orthOn {n : ℕ} (V : Submodule ℝ (Fin n → ℝ)) (s : Seminorm ℝ V) : Submodule ℝ V where
  carrier := {y | ∀ w ∈ kerOn V s, dotProduct (w : Fin n → ℝ) (y : Fin n → ℝ) = 0}
  zero_mem' w _ := by simp [dotProduct_zero]
  add_mem' {x y} hx hy w hw := by
    change dotProduct (w : Fin n → ℝ) ((x : Fin n → ℝ) + (y : Fin n → ℝ)) = 0
    rw [dotProduct_add, hx w hw, hy w hw, add_zero]
  smul_mem' c {x} hx w hw := by
    change dotProduct (w : Fin n → ℝ) (c • (x : Fin n → ℝ)) = 0
    rw [dotProduct_smul, hx w hw, smul_zero]

private lemma isCompact_orthOn_unitBall {n : ℕ} (V : Submodule ℝ (Fin n → ℝ))
    (s : Seminorm ℝ V) : IsCompact {y : V | y ∈ orthOn V s ∧ s y ≤ 1} := by
  let S : Set V := {y | y ∈ orthOn V s ∧ s y ≤ 1}
  have hs_cont : Continuous s := continuous_seminormOn V s
  have hclosed : IsClosed S := (Submodule.isClosed_of_finiteDimensional (orthOn V s)).inter
    (isClosed_le hs_cont continuous_const)
  let Sph : Set V := {y | y ∈ orthOn V s ∧ ‖y‖ = 1}
  have hSph_compact : IsCompact Sph := Metric.isCompact_iff_isClosed_bounded.mpr
    ⟨(Submodule.isClosed_of_finiteDimensional (orthOn V s)).inter
      (isClosed_eq continuous_norm continuous_const),
    isBounded_iff_forall_norm_le.mpr ⟨1, fun _ hy ↦ le_of_eq hy.2⟩⟩
  refine Metric.isCompact_iff_isClosed_bounded.mpr ⟨hclosed, ?_⟩
  by_cases hne : Sph.Nonempty
  · obtain ⟨u₀, hu₀, hmin⟩ := hSph_compact.exists_isMinOn hne hs_cont.continuousOn
    have hc_pos : 0 < s u₀ := lt_of_le_of_ne (apply_nonneg s u₀) fun h0 ↦ by
      have hd : dotProduct (u₀ : Fin n → ℝ) (u₀ : Fin n → ℝ) = 0 := hu₀.1 u₀ h0.symm
      have hu₀0 : u₀ = 0 := Subtype.ext (congrArg WithLp.ofLp
        (norm_eq_zero.mp (sq_eq_zero_iff.mp (by rw [norm_toLp_two_sq, hd]))))
      have : ‖u₀‖ = 0 := by simp [hu₀0]
      linarith [hu₀.2]
    refine isBounded_iff_forall_norm_le.mpr ⟨(s u₀)⁻¹, fun y hy ↦ ?_⟩
    by_cases hy0 : y = 0
    · simp [hy0, inv_nonneg.mpr hc_pos.le]
    · have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      have huSph : ‖y‖⁻¹ • y ∈ Sph := ⟨(orthOn V s).smul_mem _ hy.1, by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hny), inv_mul_cancel₀ hny.ne']⟩
      have hle : s u₀ ≤ ‖y‖⁻¹ * s y := by
        have hmin_y : s u₀ ≤ s (‖y‖⁻¹ • y) := hmin huSph
        rwa [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hny)] at hmin_y
      have hmul : s u₀ * ‖y‖ ≤ s y := by
        have h1 := mul_le_mul_of_nonneg_right hle hny.le
        rwa [mul_comm (‖y‖⁻¹), mul_assoc, inv_mul_cancel₀ hny.ne', mul_one] at h1
      calc ‖y‖ = (s u₀)⁻¹ * (s u₀ * ‖y‖) := by rw [inv_mul_cancel_left₀ hc_pos.ne']
        _ ≤ (s u₀)⁻¹ * 1 := mul_le_mul_of_nonneg_left (hmul.trans hy.2) (inv_nonneg.mpr hc_pos.le)
        _ = (s u₀)⁻¹ := mul_one _
  · refine isBounded_iff_forall_norm_le.mpr ⟨0, fun y hy ↦ ?_⟩
    by_cases hy0 : y = 0
    · simp [hy0]
    · exfalso; have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      refine hne ⟨‖y‖⁻¹ • y, (orthOn V s).smul_mem _ hy.1, ?_⟩
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hny), inv_mul_cancel₀ hny.ne']

private noncomputable def evalBilin (V : Type*) [AddCommGroup V] [Module ℝ V] :
    Module.Dual ℝ V →ₗ[ℝ] V →ₗ[ℝ] ℝ where
  toFun f := f; map_add' _ _ := rfl; map_smul' _ _ := rfl

/-- The dual seminorm on `Module.Dual ℝ V`
for a seminorm `s` on a subspace `V ⊆ ℝ^n`. -/
noncomputable def dualSeminormOn {n : ℕ} (V : Submodule ℝ (Fin n → ℝ)) (s : Seminorm ℝ V) :
    Seminorm ℝ (Module.Dual ℝ V) :=
  sSupBilinSeminorm {y : V | y ∈ orthOn V s ∧ s y ≤ 1} (isCompact_orthOn_unitBall V s)
    ⟨(orthOn V s).zero_mem, by simp⟩
    (fun c hc y hy ↦ ⟨(orthOn V s).smul_mem c hy.1,
      (map_smul_eq_mul s c y).trans_le (by rw [Real.norm_eq_abs, hc, one_mul]; exact hy.2)⟩)
    (evalBilin V) (fun f ↦ f.continuous_of_finiteDimensional)

/-- Unfolding formula for `dualSeminormOn`. -/
theorem dualSeminormOn_def {n : ℕ} (V : Submodule ℝ (Fin n → ℝ)) (s : Seminorm ℝ V)
    (f : Module.Dual ℝ V) :
    dualSeminormOn V s f = sSup {r : ℝ | ∃ y : V,
      (∀ w : V, s w = 0 → dotProduct (w : Fin n → ℝ) (y : Fin n → ℝ) = 0) ∧
        s y ≤ 1 ∧ r = f y} := by
  change sSup ((fun y : V ↦ f y) '' {y : V | y ∈ orthOn V s ∧ s y ≤ 1}) = _
  congr 1; ext r; simp only [mem_image, mem_ofPred_eq]
  exact ⟨fun ⟨y, hy, hr⟩ ↦ ⟨y, hy.1, hy.2, hr.symm⟩, fun ⟨y, h1, h2, hr⟩ ↦ ⟨y, ⟨h1, h2⟩, hr.symm⟩⟩

private noncomputable def dotProductBilin (n : ℕ) :
    (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] ℝ where
  toFun x :=
    { toFun := fun y ↦ dotProduct x y
      map_add' := fun y z ↦ dotProduct_add x y z
      map_smul' := fun c y ↦ dotProduct_smul c x y }
  map_add' x z := by ext y; simp [add_dotProduct]
  map_smul' c x := by ext y; simp [smul_dotProduct]

private lemma continuous_dotProduct_right {n : ℕ} (x : Fin n → ℝ) :
    Continuous fun y : Fin n → ℝ ↦ dotProduct x y := by
  change Continuous fun y : Fin n → ℝ ↦ ∑ i : Fin n, x i * y i; fun_prop

/-- The dual seminorm $s_\star(x) = \max_{s(y) \le 1,\, y \perp \ker s} \langle x, y \rangle$
on $\mathbb{R}^n$. -/
noncomputable def dualSeminorm {n : ℕ} (s : Seminorm ℝ (Fin n → ℝ)) :
    Seminorm ℝ (Fin n → ℝ) :=
  sSupBilinSeminorm {y : Fin n → ℝ | y ∈ orthComplement (seminormKernel s) ∧ s y ≤ 1}
    (isCompact_orthComplement_unitBall s) ⟨(orthComplement _).zero_mem, by simp⟩
    (fun c hc y hy ↦ ⟨(orthComplement _).smul_mem c hy.1,
      (map_smul_eq_mul s c y).trans_le (by rw [Real.norm_eq_abs, hc, one_mul]; exact hy.2)⟩)
    (dotProductBilin n) (fun x ↦ continuous_dotProduct_right x)

/-- Unfolding formula for `dualSeminorm`. -/
theorem dualSeminorm_def {n : ℕ} (s : Seminorm ℝ (Fin n → ℝ)) (x : Fin n → ℝ) :
    dualSeminorm s x =
      sSup {r : ℝ | ∃ y ∈ orthComplement (seminormKernel s), s y ≤ 1 ∧ r = dotProduct x y} := by
  change sSup ((fun y : Fin n → ℝ ↦ dotProduct x y) ''
    {y : Fin n → ℝ | y ∈ orthComplement (seminormKernel s) ∧ s y ≤ 1}) = _
  congr 1; ext r; simp only [mem_image, mem_ofPred_eq]
  exact ⟨fun ⟨y, hy, hr⟩ ↦ ⟨y, hy.1, hy.2, hr.symm⟩, fun ⟨y, h1, h2, hr⟩ ↦ ⟨y, ⟨h1, h2⟩, hr.symm⟩⟩

private lemma bddAbove_dualSeminorm {n : ℕ} (s : Seminorm ℝ (Fin n → ℝ)) (x : Fin n → ℝ) :
    BddAbove {r : ℝ | ∃ y ∈ orthComplement (seminormKernel s), s y ≤ 1 ∧ r = dotProduct x y} := by
  have him : (fun y : Fin n → ℝ ↦ dotProduct x y) ''
      {y : Fin n → ℝ | y ∈ orthComplement (seminormKernel s) ∧ s y ≤ 1} =
      {r : ℝ | ∃ y ∈ orthComplement (seminormKernel s), s y ≤ 1 ∧ r = dotProduct x y} := by
    ext r; simp only [mem_image, mem_ofPred_eq]
    exact ⟨fun ⟨y, hy, hr⟩ ↦ ⟨y, hy.1, hy.2, hr.symm⟩,
      fun ⟨y, h1, h2, hr⟩ ↦ ⟨y, ⟨h1, h2⟩, hr.symm⟩⟩
  rw [← him]
  exact (isCompact_orthComplement_unitBall s).bddAbove_image
    (continuous_dotProduct_right x).continuousOn

/-- Upper bound `dotProduct x y ≤ dualSeminorm s x` for any `y ∈ (ker s)ᗮ` with `s y ≤ 1`. -/
theorem le_dualSeminorm {n : ℕ} {s : Seminorm ℝ (Fin n → ℝ)} {x y : Fin n → ℝ}
    (hyO : y ∈ orthComplement (seminormKernel s)) (hys : s y ≤ 1) :
    dotProduct x y ≤ dualSeminorm s x := by
  rw [dualSeminorm_def]
  exact le_csSup (bddAbove_dualSeminorm s x) ⟨y, hyO, hys, rfl⟩

/-- Attainment of the maximum in `dualSeminorm`. -/
theorem exists_isMaxOn_dualSeminorm {n : ℕ} (s : Seminorm ℝ (Fin n → ℝ)) (x : Fin n → ℝ) :
    ∃ y ∈ orthComplement (seminormKernel s), s y ≤ 1 ∧ dualSeminorm s x = dotProduct x y := by
  obtain ⟨y₀, hy₀S, hmax⟩ := (isCompact_orthComplement_unitBall s).exists_isMaxOn
    ⟨0, (orthComplement _).zero_mem, by simp⟩ (continuous_dotProduct_right x).continuousOn
  refine ⟨y₀, hy₀S.1, hy₀S.2, le_antisymm ?_ (le_dualSeminorm hy₀S.1 hy₀S.2)⟩
  rw [dualSeminorm_def]
  exact csSup_le ⟨dotProduct x y₀, y₀, hy₀S.1, hy₀S.2, rfl⟩ fun _ ⟨y, hyO, hys, hr⟩ ↦
    hr ▸ hmax ⟨hyO, hys⟩

/-- On $\mathbb{R}^n$, the kernel of the dual seminorm coincides with the kernel of the primal
seminorm (`main.tex:581-583`). -/
theorem seminormKernel_dualSeminorm {n : ℕ} (s : Seminorm ℝ (Fin n → ℝ)) :
    seminormKernel (dualSeminorm s) = seminormKernel s := by
  ext x
  rw [mem_seminormKernel_iff, mem_seminormKernel_iff]
  refine ⟨fun h ↦ ?_, fun hx ↦ ?_⟩
  · obtain ⟨x₁, hx₁, x₂, hx₂, hdecomp⟩ := exists_orth_decomp (seminormKernel s) x
    have hx₂0 : x₂ = 0 := by
      by_contra hx₂_ne
      have hsx₂_ne : s x₂ ≠ 0 := fun h0 ↦
        hx₂_ne (eq_zero_of_mem_inter_orthComplement (mem_seminormKernel_iff.mpr h0) hx₂)
      have hsx₂_pos : 0 < s x₂ := lt_of_le_of_ne (apply_nonneg s x₂) (Ne.symm hsx₂_ne)
      let y : Fin n → ℝ := (s x₂)⁻¹ • x₂
      have hyO : y ∈ orthComplement (seminormKernel s) := (orthComplement _).smul_mem _ hx₂
      have hys : s y ≤ 1 := by
        change s ((s x₂)⁻¹ • x₂) ≤ 1
        rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsx₂_pos),
          inv_mul_cancel₀ hsx₂_ne]
      have hx₂_pos : 0 < dotProduct x₂ x₂ := by
        rw [← norm_toLp_two_sq]
        exact sq_pos_iff.mpr (norm_ne_zero_iff.mpr fun h0 ↦ hx₂_ne (congrArg WithLp.ofLp h0))
      have hdot_pos : 0 < dotProduct x y := by
        have hx₁y : dotProduct x₁ y = 0 := (mem_orthComplement_iff.mp hyO) x₁ hx₁
        rw [hdecomp, add_dotProduct, hx₁y, zero_add, dotProduct_smul, smul_eq_mul]
        exact mul_pos (inv_pos.mpr hsx₂_pos) hx₂_pos
      linarith [le_dualSeminorm (x := x) hyO hys]
    rw [hx₂0, add_zero] at hdecomp; rw [hdecomp]
    exact mem_seminormKernel_iff.mp hx₁
  · refine le_antisymm ?_ (apply_nonneg (dualSeminorm s) x)
    obtain ⟨y, hyO, _, hmax⟩ := exists_isMaxOn_dualSeminorm s x
    rw [hmax, (mem_orthComplement_iff.mp hyO) x (mem_seminormKernel_iff.mpr hx)]

end DualSeminorm

/-! ### 4. Hölder duality and Markov contraction inequality (`mci`, `main.tex:588-617`) -/

section MarkovContraction

private lemma ennreal_holderConjugate_cases (p q : ℝ≥0∞)
    (hpq : ENNReal.HolderConjugate p q) :
    (p = 1 ∧ q = ∞) ∨ (p = ∞ ∧ q = 1) ∨
      (p ≠ ∞ ∧ q ≠ ∞ ∧ p.toReal.HolderConjugate q.toReal) := by
  by_cases hp1 : p = 1
  · exact Or.inl ⟨hp1, (ENNReal.HolderConjugate.eq_top_iff_eq_one q p).mpr hp1⟩
  · by_cases hpt : p = ∞
    · exact Or.inr (Or.inl ⟨hpt, (ENNReal.HolderConjugate.eq_top_iff_eq_one p q).mp hpt⟩)
    · have hqt : q ≠ ∞ := (ENNReal.HolderConjugate.ne_top_iff_ne_one q p).mpr hp1
      exact Or.inr (Or.inr ⟨hpt, hqt, ENNReal.HolderConjugate.toReal_of_ne_top hpt hqt⟩)

/-- Hölder's inequality for dot products on `Fin k → ℝ` with conjugate exponents `p, q`. -/
theorem abs_dotProduct_le_lpNorm_mul {k : ℕ} (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : ENNReal.HolderConjugate p q) (x y : Fin k → ℝ) :
    |dotProduct x y| ≤ ‖WithLp.toLp q x‖ * ‖WithLp.toLp p y‖ := by
  have htri : |dotProduct x y| ≤ ∑ i : Fin k, |x i| * |y i| := by
    calc |∑ i : Fin k, x i * y i| ≤ ∑ i : Fin k, |x i * y i| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin k, |x i| * |y i| := by simp_rw [abs_mul]
  refine htri.trans ?_
  rcases ennreal_holderConjugate_cases p q hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hpt, hqt, hpqr⟩
  · calc ∑ i : Fin k, |x i| * |y i|
        ≤ ∑ i : Fin k, ‖WithLp.toLp ∞ x‖ * |y i| := Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_right
            ((Real.norm_eq_abs (x i)) ▸ PiLp.norm_apply_le (WithLp.toLp ∞ x) i) (abs_nonneg _)
      _ = ‖WithLp.toLp ∞ x‖ * ‖WithLp.toLp 1 y‖ := by
          rw [← Finset.mul_sum, PiLp.norm_eq_of_L1]; simp [Real.norm_eq_abs]
  · calc ∑ i : Fin k, |x i| * |y i|
        ≤ ∑ i : Fin k, |x i| * ‖WithLp.toLp ∞ y‖ := Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left
            ((Real.norm_eq_abs (y i)) ▸ PiLp.norm_apply_le (WithLp.toLp ∞ y) i) (abs_nonneg _)
      _ = ‖WithLp.toLp 1 x‖ * ‖WithLp.toLp ∞ y‖ := by
          rw [← Finset.sum_mul, PiLp.norm_eq_of_L1]; simp [Real.norm_eq_abs]
  · let f : Fin k → ℝ≥0 := fun i ↦ ‖x i‖₊
    let g : Fin k → ℝ≥0 := fun i ↦ ‖y i‖₊
    have hreal : (∑ i : Fin k, (f i : ℝ) * (g i : ℝ)) ≤
        ((∑ i : Fin k, f i ^ q.toReal) ^ (1 / q.toReal) : ℝ≥0) *
          ((∑ i : Fin k, g i ^ p.toReal) ^ (1 / p.toReal) : ℝ≥0) := by
      exact_mod_cast NNReal.inner_le_Lp_mul_Lq Finset.univ f g hpqr.symm
    have hfx : ∀ i : Fin k, (f i : ℝ) = |x i| := fun i ↦ by simp [f, Real.norm_eq_abs]
    have hgy : ∀ i : Fin k, (g i : ℝ) = |y i| := fun i ↦ by simp [g, Real.norm_eq_abs]
    have hnx : ‖WithLp.toLp q x‖ = ((∑ i : Fin k, f i ^ q.toReal) ^ (1 / q.toReal) : ℝ≥0) := by
      rw [← coe_nnNorm, PiLp.nnNorm_eq_sum hqt]
    have hny : ‖WithLp.toLp p y‖ = ((∑ i : Fin k, g i ^ p.toReal) ^ (1 / p.toReal) : ℝ≥0) := by
      rw [← coe_nnNorm, PiLp.nnNorm_eq_sum hpt]
    simpa only [hfx, hgy, hnx, hny] using hreal

private lemma exists_dotProduct_eq_lpNorm {k : ℕ} (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : ENNReal.HolderConjugate p q) (x : Fin k → ℝ) :
    ∃ y : Fin k → ℝ, ‖WithLp.toLp p y‖ ≤ 1 ∧ ‖WithLp.toLp q x‖ = dotProduct x y := by
  rcases ennreal_holderConjugate_cases p q hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hpt, hqt, hpqr⟩
  · by_cases hk : k = 0
    · subst hk; have hx0 : x = 0 := Subsingleton.elim _ _; subst hx0
      exact ⟨0, by rw [WithLp.toLp_zero, norm_zero]; exact zero_le_one, by simp⟩
    · have : Nonempty (Fin k) := ⟨⟨0, Nat.pos_of_ne_zero hk⟩⟩
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i : Fin k ↦ |x i|)
      let s : ℝ := if 0 ≤ x i₀ then 1 else -1
      let y : Fin k → ℝ := Pi.single i₀ s
      have hs : |s| = 1 := by simp only [s]; split_ifs <;> norm_num
      refine ⟨y, ?_, ?_⟩
      · rw [PiLp.norm_eq_of_L1]
        simp only [y, Real.norm_eq_abs]
        rw [Finset.sum_eq_single i₀ (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj]) (by simp)]
        simpa using hs.le
      · have hnorm : ‖WithLp.toLp ∞ x‖ = |x i₀| := by
          rw [PiLp.norm_eq_ciSup]
          refine le_antisymm (ciSup_le fun i ↦ by
            rw [PiLp.toLp_apply, Real.norm_eq_abs, ← hi₀]
            exact Finset.le_sup' (fun j : Fin k ↦ |x j|) (Finset.mem_univ i))
            (le_ciSup (Finite.bddAbove_range (f := fun i ↦ ‖(WithLp.toLp ∞ x) i‖)) i₀ |>.trans_eq'
              (by rw [PiLp.toLp_apply, Real.norm_eq_abs]))
        have hdot : dotProduct x y = x i₀ * s := by
          simp only [dotProduct, y]
          rw [Finset.sum_eq_single i₀ (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj]) (by simp),
            Pi.single_eq_same]
        rw [hnorm, hdot]; dsimp only [s]; split_ifs with hx0
        · rw [mul_one, abs_of_nonneg hx0]
        · rw [mul_neg_one, abs_of_neg (lt_of_not_ge hx0)]
  · let y : Fin k → ℝ := fun i ↦ if 0 ≤ x i then 1 else -1
    refine ⟨y, ?_, ?_⟩
    · rw [PiLp.norm_eq_ciSup]
      exact Real.iSup_le (fun i ↦ by dsimp only [y]; split_ifs <;> norm_num) zero_le_one
    · rw [PiLp.norm_eq_of_L1]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [y]; split_ifs with hx0
      · rw [Real.norm_eq_abs, mul_one, abs_of_nonneg hx0]
      · rw [Real.norm_eq_abs, mul_neg_one, abs_of_neg (lt_of_not_ge hx0)]
  · let f : Fin k → ℝ≥0 := fun i ↦ ‖x i‖₊
    obtain ⟨g, hg_mem, hg_eq⟩ := (NNReal.isGreatest_Lp Finset.univ f hpqr.symm).1
    let y : Fin k → ℝ := fun i ↦ if 0 ≤ x i then (g i : ℝ) else -(g i : ℝ)
    refine ⟨y, ?_, ?_⟩
    · have hy_nn : ∀ i : Fin k, ‖y i‖₊ = g i := fun i ↦ NNReal.eq (by
        dsimp only [y]; rw [coe_nnNorm, Real.norm_eq_abs]; split_ifs <;> simp)
      rw [← coe_nnNorm, PiLp.nnNorm_eq_sum hpt]
      have hsum_eq : ∑ i : Fin k, ‖(WithLp.toLp p y) i‖₊ ^ p.toReal =
          ∑ i : Fin k, g i ^ p.toReal :=
        Finset.sum_congr rfl fun i _ ↦ by rw [PiLp.toLp_apply, hy_nn i]
      exact_mod_cast hsum_eq ▸ NNReal.rpow_le_one hg_mem (one_div_nonneg.mpr hpqr.nonneg)
    · rw [← coe_nnNorm, PiLp.nnNorm_eq_sum hqt]
      have hsum_x : ∑ i : Fin k, ‖(WithLp.toLp q x) i‖₊ ^ q.toReal =
          ∑ i : Fin k, f i ^ q.toReal := rfl
      rw [hsum_x, ← hg_eq, dotProduct, NNReal.coe_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [NNReal.coe_mul, show (f i : ℝ) = |x i| by simp [f, Real.norm_eq_abs]]
      dsimp only [y]; split_ifs with hx0
      · rw [abs_of_nonneg hx0]
      · rw [abs_of_neg (lt_of_not_ge hx0), neg_mul, mul_neg]

/-- Variational duality of the $\ell_q$ vector norm:
$\|x\|_q = \sup_{\|y\|_p \le 1} \langle x, y \rangle$. -/
theorem lpNorm_eq_sSup_dotProduct {k : ℕ} (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : ENNReal.HolderConjugate p q) (x : Fin k → ℝ) :
    ‖WithLp.toLp q x‖ =
      sSup {r : ℝ | ∃ y : Fin k → ℝ, ‖WithLp.toLp p y‖ ≤ 1 ∧ r = dotProduct x y} := by
  let S : Set ℝ := {r : ℝ | ∃ y : Fin k → ℝ, ‖WithLp.toLp p y‖ ≤ 1 ∧ r = dotProduct x y}
  have hS_le : ∀ r ∈ S, r ≤ ‖WithLp.toLp q x‖ := fun r ⟨y, hyp, hr⟩ ↦ by
    subst hr
    exact (le_abs_self _).trans ((abs_dotProduct_le_lpNorm_mul p q hpq x y).trans
      (mul_le_of_le_one_right (norm_nonneg _) hyp))
  refine le_antisymm ?_ (csSup_le ⟨0, 0, by simp, by simp⟩ hS_le)
  obtain ⟨y, hyp, heq⟩ := exists_dotProduct_eq_lpNorm p q hpq x
  rw [heq]; exact le_csSup ⟨‖WithLp.toLp q x‖, hS_le⟩ ⟨y, hyp, rfl⟩

/-- Lemma  (Markov contraction inequality): for conjugate exponents $p, q$ and
any subspace $\mathcal{K} \subseteq \mathbb{R}^n$,
$x^\top \Pi_\perp y \le \seminorm{x}{\proj, p} \, \seminorm{y}{\dist, q}$. -/
theorem markov_contraction_ineq {n : ℕ} (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : ENNReal.HolderConjugate p q) (K : Submodule ℝ (Fin n → ℝ)) (x y : Fin n → ℝ) :
    dotProduct x (orthProjMatrix K *ᵥ y) ≤ projSeminorm p K x * distSeminorm q K y := by
  obtain ⟨u, huK, hdist⟩ := exists_distSeminorm_eq_norm_sub q K y
  have hPy : orthProjMatrix K *ᵥ y = orthProjMatrix K *ᵥ (y - u) := by
    rw [mulVec_sub, orthProjMatrix_mulVec_of_mem huK, sub_zero]
  rw [hPy, ← dotProduct_orthProjMatrix_mulVec, projSeminorm_apply, hdist]
  exact (le_abs_self _).trans (abs_dotProduct_le_lpNorm_mul q p hpq.symm _ _)

/-- Remark (`main.tex:607-617`): $x^\top \Pi_\perp y \le \seminorm{x}{\proj, p} \,
\seminorm{y}{\dist, q} \le \seminorm{x}{\proj, p} \, \seminorm{y}{\proj, q}$. -/
theorem markov_contraction_ineq_le_proj {n : ℕ} (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : ENNReal.HolderConjugate p q) (K : Submodule ℝ (Fin n → ℝ)) (x y : Fin n → ℝ) :
    dotProduct x (orthProjMatrix K *ᵥ y) ≤ projSeminorm p K x * projSeminorm q K y :=
  (markov_contraction_ineq p q hpq K x y).trans (mul_le_mul_of_nonneg_left
    ((distSeminorm_le_min_norm_projSeminorm q K y).trans (min_le_right _ _)) (apply_nonneg _ x))

end MarkovContraction

/-! ### 5. Appendix seminorm coefficients (`lem:norms`, `lem:coefs`, `lem:coefs_disa`) -/

section AppendixNormsAndCoefs

/-- Repair / disproof of  part 1 at the origin (`main.tex:2181`): for `0 < n`
and `1 ≤ p`, $x \mapsto \|x\|_p$ is not differentiable at $0$. -/
theorem not_differentiableAt_lpNorm_zero {n : ℕ} (hn : 0 < n) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ¬ DifferentiableAt ℝ (fun x : Fin n → ℝ ↦ ‖WithLp.toLp p x‖) 0 := by
  intro hdiff
  let e₀ : Fin n → ℝ := Pi.single ⟨0, hn⟩ 1
  let L : ℝ →L[ℝ] (Fin n → ℝ) := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) e₀
  have hdiff' : DifferentiableAt ℝ (fun x : Fin n → ℝ ↦ ‖WithLp.toLp p x‖) (L 0) := by
    simpa [map_zero] using hdiff
  have hcomp : DifferentiableAt ℝ (fun t : ℝ ↦ ‖WithLp.toLp p (L t)‖) 0 :=
    hdiff'.comp 0 L.differentiableAt
  have he₀ : ‖WithLp.toLp p e₀‖ = 1 := by
    by_cases hp : p = ∞
    · subst hp; rw [PiLp.norm_eq_ciSup]
      refine le_antisymm (Real.iSup_le (fun i ↦ by
        rw [PiLp.toLp_apply, Real.norm_eq_abs]; dsimp only [e₀]
        by_cases hi : i = ⟨0, hn⟩ <;> simp [hi]) zero_le_one)
        (le_ciSup (Finite.bddAbove_range (f := fun i : Fin n ↦ ‖(WithLp.toLp ∞ e₀) i‖))
          ⟨0, hn⟩ |>.trans_eq' (by simp [e₀]))
    · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
      rw [PiLp.norm_eq_sum hp_pos, Finset.sum_eq_single ⟨0, hn⟩
        (fun i _ hi ↦ by simp [e₀, Pi.single_eq_of_ne hi, hp_pos.ne']) (by simp)]
      simp [e₀]
  have hnorm : ∀ t : ℝ, ‖WithLp.toLp p (L t)‖ = |t| := fun t ↦ by
    rw [show L t = t • e₀ by simp [L], WithLp.toLp_smul, norm_smul, Real.norm_eq_abs, he₀, mul_one]
  exact not_differentiableAt_abs_zero (by simpa only [hnorm] using hcomp)

/-- Counterexample to  part 1 at $0$ for all `0 < n` and real `1 < p`:
$x \mapsto \|x\|_p$ is not differentiable at $0$. -/
theorem exists_not_differentiableAt_lpNorm_zero {n : ℕ} (hn : 0 < n) {p : ℝ} (hp : 1 < p) :
    ¬ DifferentiableAt ℝ (fun x : Fin n → ℝ ↦ ‖WithLp.toLp (ENNReal.ofReal p) x‖) 0 := by
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp.le⟩
  exact not_differentiableAt_lpNorm_zero hn (ENNReal.ofReal p)

/-- Explicit gradient vector $\nabla(\|x\|_p)_i = \mathrm{sgn}(x_i) \|x\|_p^{1-p} |x_i|^{p-1}$
for `1 < p`. -/
noncomputable def lpNormGrad {n : ℕ} (p : ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ (SignType.sign (x i) : ℝ) *
    ‖WithLp.toLp (ENNReal.ofReal p) x‖ ^ (1 - p) * |x i| ^ (p - 1)

/-- Unfolding formula for `lpNormGrad`. -/
theorem lpNormGrad_def {n : ℕ} (p : ℝ) (x : Fin n → ℝ) :
    lpNormGrad p x = fun i ↦ (SignType.sign (x i) : ℝ) *
      ‖WithLp.toLp (ENNReal.ofReal p) x‖ ^ (1 - p) * |x i| ^ (p - 1) := by rfl

/-- Coordinatewise formula for `lpNormGrad`. -/
@[simp]
theorem lpNormGrad_apply {n : ℕ} (p : ℝ) (x : Fin n → ℝ) (i : Fin n) :
    lpNormGrad p x i = (SignType.sign (x i) : ℝ) *
      ‖WithLp.toLp (ENNReal.ofReal p) x‖ ^ (1 - p) * |x i| ^ (p - 1) := by rfl

private lemma sum_abs_rpow_eq_lpNorm_rpow {n : ℕ} {p : ℝ} (hp : 1 ≤ p) (x : Fin n → ℝ) :
    ∑ i : Fin n, |x i| ^ p = ‖WithLp.toLp (ENNReal.ofReal p) x‖ ^ p := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have h1q : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  have hq_real : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp_pos.le
  have hnorm : ‖WithLp.toLp (ENNReal.ofReal p) x‖ = (∑ i : Fin n, |x i| ^ p) ^ (1 / p) := by
    rw [PiLp.norm_eq_sum (by rw [hq_real]; exact hp_pos), hq_real]; simp [Real.norm_eq_abs]
  rw [hnorm, ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p),
    one_div, inv_mul_cancel₀ hp_pos.ne', Real.rpow_one]

private lemma hasFDerivAt_abs_rpow_coord {n : ℕ} {p : ℝ} (hp : 1 < p) (x : Fin n → ℝ)
    (i : Fin n) :
    HasFDerivAt (fun y : Fin n → ℝ ↦ |y i| ^ p)
      ((p * (SignType.sign (x i) : ℝ) * |x i| ^ (p - 1)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i) x := by
  let proj := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i
  by_cases hxi : x i = 0
  · rw [show (p * (SignType.sign (x i) : ℝ) * |x i| ^ (p - 1)) • proj = 0 by simp [hxi],
      hasFDerivAt_iff_isLittleO_nhds_zero]
    have hpeq : (fun h : Fin n → ℝ ↦ |(x + h) i| ^ p - |x i| ^ p -
        (0 : (Fin n → ℝ) →L[ℝ] ℝ) h) = fun h : Fin n → ℝ ↦ |h i| ^ p := by
      ext h; simp [Pi.add_apply, hxi, (zero_lt_one.trans hp).ne']
    rw [hpeq, Asymptotics.isLittleO_iff]
    intro c hc
    have htend : Tendsto (fun h : Fin n → ℝ ↦ ‖h‖ ^ (p - 1)) (𝓝 0) (𝓝 0) := by
      have h0 : (0 : ℝ) ^ (p - 1) = 0 := Real.zero_rpow (sub_ne_zero.mpr hp.ne')
      simpa [h0] using ((continuous_norm.continuousAt (x := (0 : Fin n → ℝ))).rpow_const
        (Or.inr (sub_pos.mpr hp).le)).tendsto
    filter_upwards [htend.eventually (Metric.ball_mem_nhds 0 hc)] with h hh
    have hhle : ‖h‖ ^ (p - 1) ≤ c := by
      simpa [Real.dist_eq, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg h) (p - 1))] using
        hh.le
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]
    rcases eq_or_ne (h i) 0 with h0 | hne
    · rw [h0, abs_zero, Real.zero_rpow (zero_lt_one.trans hp).ne']
      exact mul_nonneg hc.le (norm_nonneg h)
    · have hi_le : |h i| ≤ ‖h‖ := (Real.norm_eq_abs (h i)) ▸ norm_le_pi_norm h i
      rw [show |h i| ^ p = |h i| ^ (p - 1) * |h i| by
        rw [← Real.rpow_add_one (abs_pos.mpr hne).ne', sub_add_cancel]]
      exact (mul_le_mul (Real.rpow_le_rpow (abs_nonneg _) hi_le (sub_nonneg.mpr hp.le)) hi_le
        (abs_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)).trans
        (mul_le_mul_of_nonneg_right hhle (norm_nonneg h))
  · have habs : HasFDerivAt (fun y : Fin n → ℝ ↦ |y i|) ((SignType.sign (x i) : ℝ) • proj) x :=
      (proj.hasFDerivAt).abs hxi
    have hpow := habs.rpow_const (p := p) (Or.inl (abs_ne_zero.mpr hxi))
    rwa [smul_smul, mul_assoc, mul_comm (|x i| ^ (p - 1)), ← mul_assoc] at hpow

/-- Repaired  parts 1–2 (`main.tex:2181-2182`): for `1 < p` and `x ≠ 0`,
$y \mapsto \|y\|_p$ is Fréchet differentiable at `x` with gradient `lpNormGrad p x`. -/
theorem hasFDerivAt_lpNorm_of_ne_zero {n : ℕ} {p : ℝ} (hp : 1 < p) {x : Fin n → ℝ}
    (hx : x ≠ 0) :
    HasFDerivAt (fun y : Fin n → ℝ ↦ ‖WithLp.toLp (ENNReal.ofReal p) y‖)
      (∑ i : Fin n, lpNormGrad p x i •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i) x := by
  let q := ENNReal.ofReal p
  have h1q : Fact (1 ≤ q) := ⟨ENNReal.one_le_ofReal.mpr hp.le⟩
  have hq_real : q.toReal = p := ENNReal.toReal_ofReal (zero_lt_one.trans hp).le
  have hq_pos : 0 < q.toReal := by rw [hq_real]; exact zero_lt_one.trans hp
  have hnorm_eq : (fun y : Fin n → ℝ ↦ ‖WithLp.toLp q y‖) =
      fun y : Fin n → ℝ ↦ (∑ i : Fin n, |y i| ^ p) ^ (1 / p) := by
    ext y; rw [PiLp.norm_eq_sum hq_pos, hq_real]; simp [Real.norm_eq_abs]
  rw [hnorm_eq]
  have hsum_deriv : HasFDerivAt (fun y : Fin n → ℝ ↦ ∑ i : Fin n, |y i| ^ p)
      (∑ i : Fin n, (p * (SignType.sign (x i) : ℝ) * |x i| ^ (p - 1)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i) x :=
    HasFDerivAt.fun_sum fun i _ ↦ hasFDerivAt_abs_rpow_coord hp x i
  have hx_sum_pos : 0 < ∑ i : Fin n, |x i| ^ p := by
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, x i₀ ≠ 0 := by
      by_contra h; push Not at h; exact hx (funext h)
    exact lt_of_lt_of_le (Real.rpow_pos_of_pos (abs_pos.mpr hi₀) p)
      (Finset.single_le_sum (fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) p) (Finset.mem_univ i₀))
  have hrpow := hsum_deriv.rpow_const (p := 1 / p) (Or.inl hx_sum_pos.ne')
  have hN_pos : 0 < ‖WithLp.toLp q x‖ := norm_pos_iff.mpr fun h0 ↦ hx (congrArg WithLp.ofLp h0)
  have hfactor : (1 / p) * (∑ i : Fin n, |x i| ^ p) ^ (1 / p - 1) =
      (1 / p) * ‖WithLp.toLp q x‖ ^ (1 - p) := by
    rw [sum_abs_rpow_eq_lpNorm_rpow hp.le x, ← Real.rpow_mul hN_pos.le]
    congr 2; field_simp [(zero_lt_one.trans hp).ne']
  have hCLM : ((1 / p) * (∑ i : Fin n, |x i| ^ p) ^ (1 / p - 1)) •
        (∑ i : Fin n, (p * (SignType.sign (x i) : ℝ) * |x i| ^ (p - 1)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i) =
      ∑ i : Fin n, lpNormGrad p x i •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i := by
    rw [hfactor, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_smul, lpNormGrad_apply]; congr 1; dsimp only [q]
    field_simp [(zero_lt_one.trans hp).ne']
  rwa [hCLM] at hrpow

/-- Lemma  part 2 (`main.tex:2182`):
$\|x\|_p = x^\top \nabla(\|x\|_p)$ for all $x \in \mathbb{R}^n$ and $1 < p$. -/
theorem dotProduct_lpNormGrad_eq {n : ℕ} {p : ℝ} (hp : 1 < p) (x : Fin n → ℝ) :
    ‖WithLp.toLp (ENNReal.ofReal p) x‖ = dotProduct x (lpNormGrad p x) := by
  let q := ENNReal.ofReal p
  have h1q : Fact (1 ≤ q) := ⟨ENNReal.one_le_ofReal.mpr hp.le⟩
  by_cases hx : x = 0
  · subst hx; simp [lpNormGrad_apply, dotProduct]
  · have hN_pos : 0 < ‖WithLp.toLp q x‖ := norm_pos_iff.mpr fun h0 ↦ hx (congrArg WithLp.ofLp h0)
    have hterm : ∀ i : Fin n, x i * lpNormGrad p x i = ‖WithLp.toLp q x‖ ^ (1 - p) * |x i| ^ p :=
      fun i ↦ by
        rw [lpNormGrad_apply]
        rcases eq_or_ne (x i) 0 with h0 | hne
        · simp [h0, (zero_lt_one.trans hp).ne']
        · have hsign : x i * (SignType.sign (x i) : ℝ) = |x i| := by
            rcases lt_trichotomy (x i) 0 with hlt | heq | hgt
            · simp [hlt, abs_of_neg hlt]
            · exact False.elim (hne heq)
            · simp [hgt, abs_of_pos hgt]
          have hpow : |x i| * |x i| ^ (p - 1) = |x i| ^ p := by
            rw [mul_comm, ← Real.rpow_add_one (abs_pos.mpr hne).ne', sub_add_cancel]
          calc x i * ((SignType.sign (x i) : ℝ) * ‖WithLp.toLp q x‖ ^ (1 - p) * |x i| ^ (p - 1))
              = ‖WithLp.toLp q x‖ ^ (1 - p) *
                  ((x i * (SignType.sign (x i) : ℝ)) * |x i| ^ (p - 1)) := by ring
            _ = ‖WithLp.toLp q x‖ ^ (1 - p) * |x i| ^ p := by rw [hsign, hpow]
    rw [dotProduct, Finset.sum_congr rfl fun i _ ↦ hterm i, ← Finset.mul_sum,
      sum_abs_rpow_eq_lpNorm_rpow hp.le x, ← Real.rpow_add hN_pos, sub_add_cancel, Real.rpow_one]

/-- Lemma  part 3 (`main.tex:2183`):
$\|\nabla(\|x\|_p)\|_q = 1$ for all $x \ne 0$ and conjugate exponents $1 < p, q$. -/
theorem lpNorm_lpNormGrad_eq_one {n : ℕ} {p q : ℝ} (hpq : p.HolderConjugate q) {x : Fin n → ℝ}
    (hx : x ≠ 0) :
    ‖WithLp.toLp (ENNReal.ofReal q) (lpNormGrad p x)‖ = 1 := by
  have hp_pos : 0 < p := zero_lt_one.trans hpq.lt
  have hq_pos : 0 < q := zero_lt_one.trans hpq.symm.lt
  let P := ENNReal.ofReal p
  let Q := ENNReal.ofReal q
  have h1P : Fact (1 ≤ P) := ⟨ENNReal.one_le_ofReal.mpr hpq.lt.le⟩
  have h1Q : Fact (1 ≤ Q) := ⟨ENNReal.one_le_ofReal.mpr hpq.symm.lt.le⟩
  have hQ_real : Q.toReal = q := ENNReal.toReal_ofReal hq_pos.le
  have hN_pos : 0 < ‖WithLp.toLp P x‖ := norm_pos_iff.mpr fun h0 ↦ hx (congrArg WithLp.ofLp h0)
  have hqp : (p - 1) * q = p := by
    have hconj : p⁻¹ + q⁻¹ = 1 := hpq.inv_add_inv_eq_one
    field_simp [hp_pos.ne', hq_pos.ne'] at hconj ⊢; linarith
  have hterm : ∀ i : Fin n, |lpNormGrad p x i| ^ q = ‖WithLp.toLp P x‖ ^ (-p) * |x i| ^ p :=
    fun i ↦ by
      rw [lpNormGrad_apply]
      rcases eq_or_ne (x i) 0 with h0 | hne
      · simp [h0, hq_pos.ne', hp_pos.ne']
      · have hsign : |(SignType.sign (x i) : ℝ)| = 1 := by
          rcases lt_trichotomy (x i) 0 with h | h | h <;>
            first | (simp [h]; done) | exact False.elim (hne h)
        rw [abs_mul, abs_mul, hsign, one_mul, abs_of_nonneg (Real.rpow_nonneg hN_pos.le _),
          abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
          Real.mul_rpow (Real.rpow_nonneg hN_pos.le _) (Real.rpow_nonneg (abs_nonneg _) _),
          ← Real.rpow_mul hN_pos.le, ← Real.rpow_mul (abs_nonneg _), hqp,
          show (1 - p) * q = -p by linarith]
  rw [PiLp.norm_eq_sum (by rw [hQ_real]; exact hq_pos), hQ_real]
  dsimp only [P]; simp_rw [Real.norm_eq_abs, hterm]
  rw [← Finset.mul_sum, sum_abs_rpow_eq_lpNorm_rpow hpq.lt.le x, ← Real.rpow_add hN_pos,
    neg_add_cancel, Real.rpow_zero, Real.one_rpow]

/-- Lemma  (`main.tex:2244-2250`): for every subspace $\mathcal{K} \subseteq
\mathbb{R}^n$ and conjugate exponents $p, q \in [1, \infty]$, there exists a distance coefficient
map $\psi : \mathbb{R}^n \to \mathcal{K}^\perp$ vanishing on $\mathcal{K}$ with
$\seminorm{\psi(x)}{\proj, q} = 1$ for $x \notin \mathcal{K}$ and
$\seminorm{x}{\dist, p} = \psi(x)^\top x$. -/
theorem exists_distCoefMap {n : ℕ} (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : ENNReal.HolderConjugate p q) (K : Submodule ℝ (Fin n → ℝ)) :
    ∃ ψ : (Fin n → ℝ) → Fin n → ℝ,
      (∀ x, ψ x ∈ orthComplement K) ∧ (∀ x ∈ K, ψ x = 0) ∧
      (∀ x ∉ K, projSeminorm q K (ψ x) = 1) ∧ (∀ x, distSeminorm p K x = dotProduct (ψ x) x) := by
  classical
  have hex : ∀ x : Fin n → ℝ, ∃ y ∈ orthComplement K,
      (x ∈ K → y = 0) ∧ (x ∉ K → projSeminorm q K y = 1) ∧
      distSeminorm p K x = dotProduct y x := by
    intro x
    by_cases hxK : x ∈ K
    · have h0 : distSeminorm p K x = 0 := by
        rw [← mem_seminormKernel_iff, seminormKernel_distSeminorm]; exact hxK
      exact ⟨0, (orthComplement K).zero_mem, fun _ ↦ rfl, fun h ↦ False.elim (h hxK), by simp [h0]⟩
    · let E := PiLp p (fun _ : Fin n ↦ ℝ)
      let e : (Fin n → ℝ) ≃ₗ[ℝ] E := (WithLp.linearEquiv p ℝ (Fin n → ℝ)).symm
      let K' : Submodule ℝ E := K.map e.toLinearMap
      have hK'_closed : IsClosed (K' : Set E) := Submodule.isClosed_of_finiteDimensional K'
      let _ : NormedAddCommGroup (E ⧸ K') := Submodule.Quotient.normedAddCommGroup K'
      let _ : NormedSpace ℝ (E ⧸ K') := Submodule.Quotient.normedSpace K' ℝ
      obtain ⟨u₀, hu₀K, hdist_eq⟩ := exists_distSeminorm_eq_norm_sub p K x
      let qbar : E ⧸ K' := Submodule.Quotient.mk (e x)
      have hu₀K' : e u₀ ∈ K' := Submodule.mem_map_of_mem hu₀K
      have hnorm_qbar : ‖e x - e u₀‖ = ‖qbar‖ := by
        refine (Submodule.Quotient.norm_sub_eq_norm_mk_iff hu₀K').mpr ?_
        rintro _ ⟨v, hvK, rfl⟩
        change ‖WithLp.toLp p (x - u₀)‖ ≤ ‖WithLp.toLp p (x - v)‖
        rw [← hdist_eq]; exact distSeminorm_le_norm_sub hvK
      have hdist_pos : 0 < distSeminorm p K x := lt_of_le_of_ne (apply_nonneg _ _) fun h0 ↦
        hxK (by rw [← seminormKernel_distSeminorm p K, mem_seminormKernel_iff]; exact h0.symm)
      have hqbar_ne : ‖qbar‖ ≠ 0 := by
        rw [← hnorm_qbar]; change ‖WithLp.toLp p (x - u₀)‖ ≠ 0; rw [← hdist_eq]; exact hdist_pos.ne'
      obtain ⟨g, hg_norm, hg_apply⟩ := exists_dual_vector ℝ qbar hqbar_ne
      let φ : (Fin n → ℝ) →ₗ[ℝ] ℝ := (g.toLinearMap.comp K'.mkQ).comp e.toLinearMap
      let y : Fin n → ℝ := fun i ↦ φ (Pi.single i 1)
      have hy_dot : ∀ z : Fin n → ℝ, dotProduct y z = φ z := fun z ↦ by
        have hz : z = ∑ i : Fin n, z i • Pi.single i (1 : ℝ) := by
          ext j; simp [Finset.sum_apply, Pi.single_apply]
        calc dotProduct y z = ∑ i : Fin n, z i * φ (Pi.single i 1) := by
              simp only [dotProduct, y]; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
          _ = φ (∑ i : Fin n, z i • Pi.single i (1 : ℝ)) := by simp [map_sum, map_smul]
          _ = φ z := by rw [← hz]
      have hyO : y ∈ orthComplement K := by
        rw [mem_orthComplement_iff]; intro w hwK
        rw [dotProduct_comm, hy_dot w]; change g (Submodule.Quotient.mk (e w)) = 0
        have hmk0 : (Submodule.Quotient.mk (e w) : E ⧸ K') = 0 := by
          rw [Submodule.Quotient.mk_eq_zero]; exact Submodule.mem_map_of_mem hwK
        rw [hmk0, map_zero]
      have hdot_x : distSeminorm p K x = dotProduct y x := by
        rw [hy_dot x]; change distSeminorm p K x = g qbar
        rw [hg_apply, ← hnorm_qbar]; exact hdist_eq
      have hy_proj : projSeminorm q K y = 1 := by
        rw [projSeminorm_apply, orthProjMatrix_mulVec_of_mem_orthComplement hyO]
        refine le_antisymm ?_ ?_
        · rw [lpNorm_eq_sSup_dotProduct p q hpq y]
          refine csSup_le ⟨0, 0, by simp, by simp⟩ ?_
          rintro _ ⟨z, hzp, rfl⟩
          rw [hy_dot z]; change g (Submodule.Quotient.mk (e z)) ≤ 1
          calc g (Submodule.Quotient.mk (e z)) ≤ ‖g (Submodule.Quotient.mk (e z))‖ := le_abs_self _
            _ ≤ ‖g‖ * ‖(Submodule.Quotient.mk (e z) : E ⧸ K')‖ := g.le_opNorm _
            _ = 1 * ‖(Submodule.Quotient.mk (e z) : E ⧸ K')‖ := by rw [hg_norm]
            _ ≤ 1 * ‖e z‖ :=
                mul_le_mul_of_nonneg_left (Submodule.Quotient.norm_mk_le K' _) zero_le_one
            _ = ‖WithLp.toLp p z‖ := one_mul _
            _ ≤ 1 := hzp
        · have hyu₀ : dotProduct y u₀ = 0 := by
            rw [dotProduct_comm]; exact (mem_orthComplement_iff.mp hyO) u₀ hu₀K
          have hmul : ‖WithLp.toLp p (x - u₀)‖ ≤ ‖WithLp.toLp q y‖ * ‖WithLp.toLp p (x - u₀)‖ :=
            calc ‖WithLp.toLp p (x - u₀)‖ = distSeminorm p K x := hdist_eq.symm
              _ = dotProduct y x := hdot_x
              _ = dotProduct y (x - u₀) := by rw [dotProduct_sub, hyu₀, sub_zero]
              _ ≤ |dotProduct y (x - u₀)| := le_abs_self _
              _ ≤ ‖WithLp.toLp q y‖ * ‖WithLp.toLp p (x - u₀)‖ :=
                  abs_dotProduct_le_lpNorm_mul p q hpq y (x - u₀)
          exact le_of_mul_le_mul_right (by simpa using hmul) (hdist_eq ▸ hdist_pos)
      exact ⟨y, hyO, fun h ↦ False.elim (hxK h), fun _ ↦ hy_proj, hdot_x⟩
  choose ψ hψO hψK hψnK hψdot using hex
  exact ⟨ψ, hψO, hψK, hψnK, hψdot⟩

/-- Lemma  (`main.tex:2333-2339`): for every subspace $\mathcal{K}
\subseteq \mathbb{R}^n$ and conjugate exponents $p, q \in [1, \infty]$, there exists a projection
coefficient map $\zeta : \mathbb{R}^n \to \mathcal{K}^\perp$ vanishing on $\mathcal{K}$ with
$\seminorm{\zeta(x)}{\dist, q} \le 1$ for $x \notin \mathcal{K}$ and
$\seminorm{x}{\proj, p} = \zeta(x)^\top x$. -/
theorem exists_projCoefMap {n : ℕ} (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : ENNReal.HolderConjugate p q) (K : Submodule ℝ (Fin n → ℝ)) :
    ∃ ζ : (Fin n → ℝ) → Fin n → ℝ,
      (∀ x, ζ x ∈ orthComplement K) ∧ (∀ x ∈ K, ζ x = 0) ∧
      (∀ x ∉ K, distSeminorm q K (ζ x) ≤ 1) ∧ (∀ x, projSeminorm p K x = dotProduct (ζ x) x) := by
  classical
  have hex : ∀ x : Fin n → ℝ, ∃ z ∈ orthComplement K,
      (x ∈ K → z = 0) ∧ (x ∉ K → distSeminorm q K z ≤ 1) ∧
      projSeminorm p K x = dotProduct z x := by
    intro x
    by_cases hxK : x ∈ K
    · have h0 : projSeminorm p K x = 0 := by
        rw [← mem_seminormKernel_iff, seminormKernel_projSeminorm]; exact hxK
      exact ⟨0, (orthComplement K).zero_mem, fun _ ↦ rfl, fun h ↦ False.elim (h hxK), by simp [h0]⟩
    · obtain ⟨w, hwq, hdot⟩ := exists_dotProduct_eq_lpNorm q p hpq.symm (orthProjMatrix K *ᵥ x)
      let z : Fin n → ℝ := orthProjMatrix K *ᵥ w
      have hz_dist : distSeminorm q K z ≤ 1 := by
        have hker : orthProjMatrix (seminormKernel (distSeminorm q K)) *ᵥ w = z := by
          rw [seminormKernel_distSeminorm]
        calc distSeminorm q K z = distSeminorm q K w := by
              rw [← hker, seminorm_orthProjMatrix_mulVec]
          _ ≤ ‖WithLp.toLp q w‖ :=
              (distSeminorm_le_min_norm_projSeminorm q K w).trans (min_le_left _ _)
          _ ≤ 1 := hwq
      have hdot_z : projSeminorm p K x = dotProduct z x := by
        rw [projSeminorm_apply, hdot, dotProduct_comm, ← dotProduct_orthProjMatrix_mulVec]
      exact ⟨z, orthProjMatrix_mulVec_mem_orthComplement K w, fun h ↦ False.elim (hxK h),
        fun _ ↦ hz_dist, hdot_z⟩
  choose ζ hζO hζK hζnK hζdot using hex
  exact ⟨ζ, hζO, hζK, hζnK, hζdot⟩

end AppendixNormsAndCoefs

/-! ### 6. Duality of distance and projection seminorms (`dualitytheorem`, `main.tex:626-670`) -/

section DualityTheorem

/-- Theorem  part 1:
$\seminorm{\cdot}{\dist, p} = (\seminorm{\cdot}{\proj, q})_\star$. -/
theorem distSeminorm_eq_dualSeminorm_projSeminorm {n : ℕ} (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : ENNReal.HolderConjugate p q)
    (K : Submodule ℝ (Fin n → ℝ)) :
    distSeminorm p K = dualSeminorm (projSeminorm q K) := by
  obtain ⟨ψ, hψO, _, hψnK, hψdot⟩ := exists_distCoefMap p q hpq K
  ext x
  refine le_antisymm ?_ ?_
  · by_cases hxK : x ∈ K
    · rw [mem_seminormKernel_iff.mp (by rwa [seminormKernel_distSeminorm]),
        mem_seminormKernel_iff.mp (by rwa [seminormKernel_dualSeminorm,
          seminormKernel_projSeminorm])]
    · have hψO' : ψ x ∈ orthComplement (seminormKernel (projSeminorm q K)) := by
        rw [seminormKernel_projSeminorm]; exact hψO x
      calc distSeminorm p K x = dotProduct x (ψ x) := (hψdot x).trans (dotProduct_comm _ _)
        _ ≤ dualSeminorm (projSeminorm q K) x := le_dualSeminorm hψO' (hψnK x hxK).le
  · obtain ⟨y, hyO, hys, hmax⟩ := exists_isMaxOn_dualSeminorm (projSeminorm q K) x
    rw [seminormKernel_projSeminorm] at hyO
    calc dualSeminorm (projSeminorm q K) x = dotProduct x y := hmax
      _ = dotProduct x (orthProjMatrix K *ᵥ y) := by
          rw [orthProjMatrix_mulVec_of_mem_orthComplement hyO]
      _ = dotProduct y (orthProjMatrix K *ᵥ x) := by
          rw [← dotProduct_orthProjMatrix_mulVec, dotProduct_comm]
      _ ≤ projSeminorm q K y * distSeminorm p K x := markov_contraction_ineq q p hpq.symm K y x
      _ ≤ 1 * distSeminorm p K x := mul_le_mul_of_nonneg_right hys (apply_nonneg _ _)
      _ = distSeminorm p K x := one_mul _

/-- Theorem  part 2:
$\seminorm{\cdot}{\proj, q} = (\seminorm{\cdot}{\dist, p})_\star$. -/
theorem projSeminorm_eq_dualSeminorm_distSeminorm {n : ℕ} (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : ENNReal.HolderConjugate p q)
    (K : Submodule ℝ (Fin n → ℝ)) :
    projSeminorm q K = dualSeminorm (distSeminorm p K) := by
  obtain ⟨ζ, hζO, _, hζnK, hζdot⟩ := exists_projCoefMap q p hpq.symm K
  ext x
  refine le_antisymm ?_ ?_
  · by_cases hxK : x ∈ K
    · rw [mem_seminormKernel_iff.mp (by rwa [seminormKernel_projSeminorm]),
        mem_seminormKernel_iff.mp (by rwa [seminormKernel_dualSeminorm,
          seminormKernel_distSeminorm])]
    · have hζO' : ζ x ∈ orthComplement (seminormKernel (distSeminorm p K)) := by
        rw [seminormKernel_distSeminorm]; exact hζO x
      calc projSeminorm q K x = dotProduct x (ζ x) := (hζdot x).trans (dotProduct_comm _ _)
        _ ≤ dualSeminorm (distSeminorm p K) x := le_dualSeminorm hζO' (hζnK x hxK)
  · obtain ⟨y, hyO, hys, hmax⟩ := exists_isMaxOn_dualSeminorm (distSeminorm p K) x
    rw [seminormKernel_distSeminorm] at hyO
    calc dualSeminorm (distSeminorm p K) x = dotProduct x y := hmax
      _ = dotProduct x (orthProjMatrix K *ᵥ y) := by
          rw [orthProjMatrix_mulVec_of_mem_orthComplement hyO]
      _ ≤ projSeminorm q K x * distSeminorm p K y := markov_contraction_ineq q p hpq.symm K x y
      _ ≤ projSeminorm q K x * 1 := mul_le_mul_of_nonneg_left hys (apply_nonneg _ _)
      _ = projSeminorm q K x := mul_one _

end DualityTheorem

/-! ### 7. Induced matrix seminorms and dual log seminorms (`mainth`, `the:duallog`) -/

section InducedAndLogDuality

private lemma dotProduct_transpose_mulVec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (x y : Fin n → ℝ) : dotProduct (Aᵀ *ᵥ x) y = dotProduct (A *ᵥ y) x := by
  rw [dotProduct_comm, dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]

/-- Theorem  part 1 (, `main.tex:912-916`):
for conjugate exponents $p, q \in [1, \infty]$, any $A \in \mathbb{R}^{n \times n}$, and any
subspace $\mathcal{K} \subseteq \mathbb{R}^n$,
$\seminorm{A^\top}{\proj, q} = \seminorm{A}{\dist, p}$. -/
theorem inducedSeminorm_proj_transpose_eq_dist {n : ℕ} (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : ENNReal.HolderConjugate p q)
    (K : Submodule ℝ (Fin n → ℝ)) (A : Matrix (Fin n) (Fin n) ℝ) :
    inducedSeminorm (projSeminorm q K) Aᵀ = inducedSeminorm (distSeminorm p K) A := by
  have hproj_dual : ∀ z : Fin n → ℝ, projSeminorm q K z = dualSeminorm (distSeminorm p K) z :=
    fun z ↦ congrArg (fun s : Seminorm ℝ (Fin n → ℝ) ↦ s z)
      (projSeminorm_eq_dualSeminorm_distSeminorm p q hpq K)
  have hdist_dual : ∀ z : Fin n → ℝ, distSeminorm p K z = dualSeminorm (projSeminorm q K) z :=
    fun z ↦ congrArg (fun s : Seminorm ℝ (Fin n → ℝ) ↦ s z)
      (distSeminorm_eq_dualSeminorm_projSeminorm p q hpq K)
  refine le_antisymm ?_ ?_
  · obtain ⟨x, hxO, hxs, hmax⟩ := exists_isMaxOn_inducedSeminorm (projSeminorm q K) Aᵀ
    rw [hmax, hproj_dual]
    obtain ⟨y, hyO, hys, hy_max⟩ := exists_isMaxOn_dualSeminorm (distSeminorm p K) (Aᵀ *ᵥ x)
    calc dualSeminorm (distSeminorm p K) (Aᵀ *ᵥ x) = dotProduct (Aᵀ *ᵥ x) y := hy_max
      _ = dotProduct (A *ᵥ y) x := dotProduct_transpose_mulVec A x y
      _ ≤ dualSeminorm (projSeminorm q K) (A *ᵥ y) := le_dualSeminorm hxO hxs
      _ = distSeminorm p K (A *ᵥ y) := (hdist_dual _).symm
      _ ≤ inducedSeminorm (distSeminorm p K) A := le_inducedSeminorm hyO hys
  · obtain ⟨y, hyO, hys, hmax⟩ := exists_isMaxOn_inducedSeminorm (distSeminorm p K) A
    rw [hmax, hdist_dual]
    obtain ⟨x, hxO, hxs, hx_max⟩ := exists_isMaxOn_dualSeminorm (projSeminorm q K) (A *ᵥ y)
    calc dualSeminorm (projSeminorm q K) (A *ᵥ y) = dotProduct (A *ᵥ y) x := hx_max
      _ = dotProduct (Aᵀ *ᵥ x) y := (dotProduct_transpose_mulVec A x y).symm
      _ ≤ dualSeminorm (distSeminorm p K) (Aᵀ *ᵥ x) := le_dualSeminorm hyO hys
      _ = projSeminorm q K (Aᵀ *ᵥ x) := (hproj_dual _).symm
      _ ≤ inducedSeminorm (projSeminorm q K) Aᵀ := le_inducedSeminorm hxO hxs

/-- Theorem  part 2 (, `main.tex:917-921`):
when $A \mathcal{K} \subseteq \mathcal{K}$,
$\tau_q(\mathcal{K}, A) = \seminorm{A^\top}{\proj, q} = \seminorm{A}{\dist, p}$. -/
theorem ergodicityCoeffLpSubspace_eq_inducedSeminorm_dist {n : ℕ} (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : ENNReal.HolderConjugate p q)
    {K : Submodule ℝ (Fin n → ℝ)} {A : Matrix (Fin n) (Fin n) ℝ}
    (hAK : ∀ w ∈ K, A *ᵥ w ∈ K) :
    ergodicityCoeffLpSubspace q K A = inducedSeminorm (projSeminorm q K) Aᵀ ∧
      inducedSeminorm (projSeminorm q K) Aᵀ = inducedSeminorm (distSeminorm p K) A := by
  have hinv : ∀ x ∈ orthComplement K, Aᵀ *ᵥ x ∈ orthComplement K :=
    (forall_mem_orthComplement_mulVec_iff Aᵀ).mpr (by simpa using hAK)
  have htau : ergodicityCoeffLpSubspace q K A = inducedSeminorm (projSeminorm q K) Aᵀ := by
    rw [ergodicityCoeffLpSubspace_def, inducedSeminorm_def, seminormKernel_projSeminorm]
    congr 1; ext r; simp only [Set.mem_ofPred_eq, projSeminorm_apply]
    refine ⟨?_, ?_⟩
    · rintro ⟨x, hxq, hxO, rfl⟩
      exact ⟨x, hxO, by rwa [orthProjMatrix_mulVec_of_mem_orthComplement hxO],
        by rw [orthProjMatrix_mulVec_of_mem_orthComplement (hinv x hxO)]⟩
    · rintro ⟨x, hxO, hxq, rfl⟩
      exact ⟨x, by rwa [orthProjMatrix_mulVec_of_mem_orthComplement hxO] at hxq, hxO,
        by rw [orthProjMatrix_mulVec_of_mem_orthComplement (hinv x hxO)]⟩
  exact ⟨htau, inducedSeminorm_proj_transpose_eq_dist p q hpq K A⟩

private lemma logSeminorm_eq_zero_of_seminormKernel_eq_top {n : ℕ}
    {s : Seminorm ℝ (Fin n → ℝ)} (hker : seminormKernel s = ⊤) (M : Matrix (Fin n) (Fin n) ℝ) :
    logSeminorm s M = 0 := by
  have hsub : Subsingleton (OrthSpace s) := ⟨fun x y ↦ OrthSpace.ext
    ((eq_zero_of_mem_inter_orthComplement (hker ▸ Submodule.mem_top) x.mem).trans
      (eq_zero_of_mem_inter_orthComplement (hker ▸ Submodule.mem_top) y.mem).symm)⟩
  have hop0 : ∀ f : OrthSpace s →L[ℝ] OrthSpace s, ‖f‖ = 0 := fun f ↦ by
    rw [Subsingleton.elim f 0, norm_zero]
  rw [logSeminorm_def, NormedSpace.normTangentPos_def]
  have him : ((fun t : ℝ ↦ (‖(1 : OrthSpace s →L[ℝ] OrthSpace s) +
      t • projRestrictCLM s M‖ - ‖(1 : OrthSpace s →L[ℝ] OrthSpace s)‖) / t) '' Set.Ioi 0) =
      {(0 : ℝ)} := by
    ext r; simp only [Set.mem_image, Set.mem_Ioi, Set.mem_singleton_iff]
    exact ⟨by rintro ⟨t, _, rfl⟩; simp [hop0], fun hr ↦ ⟨1, zero_lt_one, by simp [hop0, hr]⟩⟩
  rw [him, csInf_singleton]

/-- Theorem  (`main.tex:1141-1145`): for conjugate exponents $p, q \in
[1, \infty]$, any $M \in \mathbb{R}^{n \times n}$, and any subspace $\mathcal{K} \subseteq
\mathbb{R}^n$, $\mu_{\dist, p}(M) = \mu_{\proj, q}(M^\top)$. -/
theorem logSeminorm_dist_eq_proj_transpose {n : ℕ} (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : ENNReal.HolderConjugate p q)
    (K : Submodule ℝ (Fin n → ℝ)) (M : Matrix (Fin n) (Fin n) ℝ) :
    logSeminorm (distSeminorm p K) M = logSeminorm (projSeminorm q K) Mᵀ := by
  by_cases hK : K = ⊤
  · subst hK
    rw [logSeminorm_eq_zero_of_seminormKernel_eq_top (seminormKernel_distSeminorm p ⊤) M,
      logSeminorm_eq_zero_of_seminormKernel_eq_top (seminormKernel_projSeminorm q ⊤) Mᵀ]
  · have hkd : seminormKernel (distSeminorm p K) ≠ ⊤ := by rwa [seminormKernel_distSeminorm]
    have hkp : seminormKernel (projSeminorm q K) ≠ ⊤ := by rwa [seminormKernel_projSeminorm]
    rw [logSeminorm_eq_sInf hkd M, logSeminorm_eq_sInf hkp Mᵀ]
    have hfun : (fun h : ℝ ↦ (inducedSeminorm (distSeminorm p K) (1 + h • M) - 1) / h) =
        fun h : ℝ ↦ (inducedSeminorm (projSeminorm q K) (1 + h • Mᵀ) - 1) / h := by
      ext h
      rw [← inducedSeminorm_proj_transpose_eq_dist p q hpq K (1 + h • M),
        transpose_add, transpose_one, transpose_smul]
    rw [hfun]

end InducedAndLogDuality

end Papers.arxiv_2201_03103
