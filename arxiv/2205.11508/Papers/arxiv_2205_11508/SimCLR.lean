module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Randall Balestriero, Yann LeCun,
   "Contrastive and Non-Contrastive Self-Supervised Learning Recover Global and Local Spectral
   Embedding Methods", arXiv:2205.11508 (v1), https://arxiv.org/abs/2205.11508. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_11508.ContrastiveDefs

/-!
# SimCLR Step 1: Entropic and Quadratic Graph Laplacian Estimation

This module formalizes Step 1 of the contrastive-learning analysis (entropic and quadratic
graph-estimation objectives, recovery of SimCLR cosine-similarity softmax weights, symmetry
characterization, and genuine-carrier counterexamples) of Randall Balestriero and Yann LeCun,
*Contrastive and Non-Contrastive Self-Supervised Learning Recover Global and Local Spectral
Embedding Methods* (`arXiv:2205.11508v1`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2205.11508».expGraphEst_isSymmetricGraph`,
  `Papers.«arxiv-2205.11508».graphEstObjective_expGraphEst_le`,
  `Papers.«arxiv-2205.11508».graphEstObjective_eq_expGraphEst_iff`,
  `Papers.«arxiv-2205.11508».softmaxGraphEst_isRightStochasticGraph`,
  `Papers.«arxiv-2205.11508».graphEstObjective_softmaxGraphEst_le`,
  `Papers.«arxiv-2205.11508».graphEstObjective_eq_softmaxGraphEst_iff`,
  `Papers.«arxiv-2205.11508».softmaxGraphEst_cosineDist_eq_simclrSimilarity`: entropic graph
  weight estimation on unconstrained zero-diagonal and right-stochastic spaces, and recovery of
  SimCLR cosine-similarity softmax weights.
* `Papers.«arxiv-2205.11508».softmaxGraphEst_isSymm_iff`,
  `Papers.«arxiv-2205.11508».not_isSymm_softmaxGraphEst_counterexample`: exact row-partition
  characterization of symmetry for `softmaxGraphEst` and counterexample on metric distances.
* `Papers.«arxiv-2205.11508».reluGraphEst_isSymmetricGraph`,
  `Papers.«arxiv-2205.11508».graphEstObjective_reluGraphEst_le`,
  `Papers.«arxiv-2205.11508».graphEstObjective_eq_reluGraphEst_iff`,
  `Papers.«arxiv-2205.11508».graphEstObjective_half_reluGraphEst_regQuadFull_le`,
  `Papers.«arxiv-2205.11508».reluRightStochMasked_isRightStochasticGraph`,
  `Papers.«arxiv-2205.11508».graphEstObjective_reluRightStochMasked_le`,
  `Papers.«arxiv-2205.11508».graphEstObjective_eq_reluRightStochMasked_iff`,
  `Papers.«arxiv-2205.11508».reluRightStochUnmasked_diag_pos_of_row_pos`,
  `Papers.«arxiv-2205.11508».not_isZeroDiagNonneg_reluRightStochUnmasked_counterexample`:
  quadratic-regularizer graph estimation and unmasked diagonal counterexample.

## Source correspondence

* `content/simclr.tex`: `\label{sec:simclr}`, `\label{sec:simclr_first}`, `\label{eq:opti_W}`,
  `\label{eq:R_C}`, `\label{lemma:infoNCE}`, `\label{eq:opti_W_simclr}`, `\label{eq:simclr_G1}`,
  `\label{eq:simclr_G2}`.
* `content/proof.tex`: `\label{proof:contrastive}`.

## Formalization notes

See `Papers/arxiv-2205.11508/README.md` (`## Formalization Notes`) for genuine mathematical
discrepancies verified by counterexamples in this module: asymmetry of row-normalized
`softmaxGraphEst` on generic metric distances and strictly positive diagonal of the unmasked matrix
formula in `\label{eq:simclr_G2}`.
-/

public section

namespace Papers.arxiv_2205_11508

open Matrix BigOperators

/-! ### Step 1: Entropic Graph Estimation and SimCLR Softmax Recovery -/

private theorem sum_mul_eq_sum_erase_of_diag_zero {N : ℕ} (D W : Matrix (Fin N) (Fin N) ℝ)
    (hdiag : ∀ i : Fin N, W i i = 0) (i : Fin N) :
    (∑ j : Fin N, D i j * W i j) = ∑ j ∈ Finset.univ.erase i, D i j * W i j := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hdiag i, mul_zero, zero_add]

private theorem entropic_scalar_nonneg {τ : ℝ} (hτ : 0 < τ) (d : ℝ) {w : ℝ} (hw : 0 ≤ w) :
    0 ≤ d * w + τ * w * (Real.log w - 1) - (-τ * Real.exp (-d / τ)) := by
  set a := Real.exp (-d / τ)
  have ha : 0 < a := Real.exp_pos _
  rcases hw.eq_or_lt with rfl | hw_pos
  · have hpos : 0 < τ * a := mul_pos hτ ha
    linarith
  · have hlog_a : Real.log a = -d / τ := Real.log_exp _
    have hexp_le : Real.log (a / w) + 1 ≤ a / w := by
      have h := Real.add_one_le_exp (Real.log (a / w))
      rwa [Real.exp_log (div_pos ha hw_pos)] at h
    have hdiff : 0 ≤ τ * w * (a / w - (Real.log (a / w) + 1)) :=
      mul_nonneg (mul_pos hτ hw_pos).le (sub_nonneg.mpr hexp_le)
    have hid : τ * w * (a / w - (Real.log (a / w) + 1)) =
        d * w + τ * w * (Real.log w - 1) - (-τ * a) := by
      rw [Real.log_div ha.ne' hw_pos.ne', hlog_a]
      field_simp [hτ.ne', hw_pos.ne']
      ring
    rwa [← hid]

private theorem entropic_scalar_eq_zero_iff {τ : ℝ} (hτ : 0 < τ) (d : ℝ) {w : ℝ} (hw : 0 ≤ w) :
    d * w + τ * w * (Real.log w - 1) - (-τ * Real.exp (-d / τ)) = 0 ↔
      w = Real.exp (-d / τ) := by
  set a := Real.exp (-d / τ)
  have ha : 0 < a := Real.exp_pos _
  constructor
  · intro heq
    rcases hw.eq_or_lt with rfl | hw_pos
    · exfalso
      linarith [mul_pos hτ ha]
    · have hlog_a : Real.log a = -d / τ := Real.log_exp _
      have hid : τ * w * (a / w - (Real.log (a / w) + 1)) =
          d * w + τ * w * (Real.log w - 1) - (-τ * a) := by
        rw [Real.log_div ha.ne' hw_pos.ne', hlog_a]
        field_simp [hτ.ne', hw_pos.ne']
        ring
      have hmul_zero : τ * w * (a / w - (Real.log (a / w) + 1)) = 0 := hid.trans heq
      have htw_ne : τ * w ≠ 0 := (mul_pos hτ hw_pos).ne'
      have hsub : a / w - (Real.log (a / w) + 1) = 0 :=
        (mul_eq_zero.mp hmul_zero).resolve_left htw_ne
      have hlog_zero : Real.log (a / w) = 0 := by
        by_contra hne
        have hlt := Real.add_one_lt_exp hne
        rw [Real.exp_log (div_pos ha hw_pos)] at hlt
        linarith
      have hdiv_one : a / w = 1 := by
        rw [← Real.exp_log (div_pos ha hw_pos), hlog_zero, Real.exp_zero]
      exact ((div_eq_one_iff_eq hw_pos.ne').mp hdiv_one).symm
  · rintro rfl
    have hlog_a : Real.log a = -d / τ := Real.log_exp _
    rw [hlog_a]
    field_simp [hτ.ne']
    ring

/-- The unconstrained entropic graph weight estimate has zero diagonal and nonnegative entries. -/
theorem expGraphEst_isZeroDiagNonneg {N : ℕ} (τ : ℝ) (D : Matrix (Fin N) (Fin N) ℝ) :
    IsZeroDiagNonneg (expGraphEst τ D) := by
  rw [isZeroDiagNonneg_iff]
  refine ⟨fun i ↦ by simp [expGraphEst_apply], fun i j ↦ ?_⟩
  rw [expGraphEst_apply]
  split_ifs
  · exact (Real.exp_pos _).le
  · exact le_rfl

/-- For any symmetric distance matrix `D`, `expGraphEst τ D` belongs to `IsSymmetricGraph`. -/
theorem expGraphEst_isSymmetricGraph {N : ℕ} (τ : ℝ) {D : Matrix (Fin N) (Fin N) ℝ}
    (hD : D.IsSymm) :
    IsSymmetricGraph (expGraphEst τ D) := by
  rw [isSymmetricGraph_iff]
  refine ⟨?_, expGraphEst_isZeroDiagNonneg τ D⟩
  ext i j
  simp only [Matrix.transpose_apply, expGraphEst_apply]
  split_ifs with hji hij hij
  · rw [hD.apply j i]
  · exact absurd hji.symm hij
  · exact absurd hij.symm hji
  · rfl

private theorem graphEstObjective_sub_expGraphEst {N : ℕ} {τ : ℝ} (hτ : τ ≠ 0)
    (D W : Matrix (Fin N) (Fin N) ℝ) (hW_diag : ∀ i : Fin N, W i i = 0) :
    graphEstObjective D (regLog τ) W - graphEstObjective D (regLog τ) (expGraphEst τ D) =
      ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
        (D i j * W i j + τ * W i j * (Real.log (W i j) - 1) - (-τ * Real.exp (-D i j / τ))) := by
  have hE := (isZeroDiagNonneg_iff _).mp (expGraphEst_isZeroDiagNonneg τ D)
  rw [graphEstObjective_def, graphEstObjective_def, regLog_def, regLog_def]
  simp_rw [sum_mul_eq_sum_erase_of_diag_zero D W hW_diag,
    sum_mul_eq_sum_erase_of_diag_zero D (expGraphEst τ D) hE.1,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
  have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
  rw [expGraphEst_apply, ite_eq_left_iff.mpr fun h ↦ absurd hij h, Real.log_exp]
  field_simp [hτ]
  ring

/-- Global optimality of `expGraphEst τ D` for the entropic graph-estimation objective over all
zero-diagonal nonnegative weight matrices. -/
theorem graphEstObjective_expGraphEst_le {N : ℕ} {τ : ℝ} (hτ : 0 < τ)
    (D : Matrix (Fin N) (Fin N) ℝ) {W : Matrix (Fin N) (Fin N) ℝ} (hW : IsZeroDiagNonneg W) :
    graphEstObjective D (regLog τ) (expGraphEst τ D) ≤ graphEstObjective D (regLog τ) W := by
  rw [isZeroDiagNonneg_iff] at hW
  have hdiff := graphEstObjective_sub_expGraphEst hτ.ne' D W hW.1
  have hnn : 0 ≤ ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
      (D i j * W i j + τ * W i j * (Real.log (W i j) - 1) - (-τ * Real.exp (-D i j / τ))) :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      entropic_scalar_nonneg hτ (D i j) (hW.2 i j)
  linarith

/-- Unique global optimality of `expGraphEst τ D` for the entropic graph-estimation objective
over `IsZeroDiagNonneg`. -/
theorem graphEstObjective_eq_expGraphEst_iff {N : ℕ} {τ : ℝ} (hτ : 0 < τ)
    (D : Matrix (Fin N) (Fin N) ℝ) {W : Matrix (Fin N) (Fin N) ℝ} (hW : IsZeroDiagNonneg W) :
    graphEstObjective D (regLog τ) W = graphEstObjective D (regLog τ) (expGraphEst τ D) ↔
      W = expGraphEst τ D := by
  constructor
  · intro heq
    have hE := (isZeroDiagNonneg_iff _).mp (expGraphEst_isZeroDiagNonneg τ D)
    rw [isZeroDiagNonneg_iff] at hW
    have hsub : ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
        (D i j * W i j + τ * W i j * (Real.log (W i j) - 1) -
          (-τ * Real.exp (-D i j / τ))) = 0 := by
      have hdiff := graphEstObjective_sub_expGraphEst hτ.ne' D W hW.1
      linarith
    have hrow_zero := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      Finset.sum_nonneg fun j _ ↦ entropic_scalar_nonneg hτ (D i j) (hW.2 i j)).mp hsub
    ext i j
    by_cases hij : i = j
    · subst hij; rw [hW.1 i, hE.1 i]
    · have hj_mem : j ∈ Finset.univ.erase i :=
        Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
        entropic_scalar_nonneg hτ (D i k) (hW.2 i k)).mp (hrow_zero i (Finset.mem_univ i)) j hj_mem
      rw [expGraphEst_apply, ite_eq_left_iff.mpr fun h ↦ absurd hij h]
      exact (entropic_scalar_eq_zero_iff hτ (D i j) (hW.2 i j)).mp hterm
  · rintro rfl; rfl

/-- Unique global optimality of `expGraphEst τ D` over the symmetric graph space
`IsSymmetricGraph`. -/
theorem expGraphEst_isUniqueMin_symmetricGraph {N : ℕ} {τ : ℝ} (hτ : 0 < τ)
    {D : Matrix (Fin N) (Fin N) ℝ} (hD : D.IsSymm) :
    IsSymmetricGraph (expGraphEst τ D) ∧
      ∀ W : Matrix (Fin N) (Fin N) ℝ, IsSymmetricGraph W →
        graphEstObjective D (regLog τ) (expGraphEst τ D) ≤ graphEstObjective D (regLog τ) W ∧
          (graphEstObjective D (regLog τ) W =
            graphEstObjective D (regLog τ) (expGraphEst τ D) ↔ W = expGraphEst τ D) := by
  refine ⟨expGraphEst_isSymmetricGraph τ hD, fun W hW ↦ ?_⟩
  rw [isSymmetricGraph_iff] at hW
  exact ⟨graphEstObjective_expGraphEst_le hτ D hW.2,
    graphEstObjective_eq_expGraphEst_iff hτ D hW.2⟩

private theorem kl_pointwise_nonneg {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hsupp : 0 < p → 0 < q) :
    0 ≤ p * Real.log p - p * Real.log q - p + q := by
  rcases hp.eq_or_lt with rfl | hp_pos
  · simpa using hq
  · have hq_pos : 0 < q := hsupp hp_pos
    have hexp : Real.log (q / p) + 1 ≤ q / p := by
      have h := Real.add_one_le_exp (Real.log (q / p))
      rwa [Real.exp_log (div_pos hq_pos hp_pos)] at h
    have hmul : 0 ≤ p * (q / p - (Real.log (q / p) + 1)) :=
      mul_nonneg hp_pos.le (sub_nonneg.mpr hexp)
    have hid : p * (q / p - (Real.log (q / p) + 1)) =
        p * Real.log p - p * Real.log q - p + q := by
      rw [Real.log_div hq_pos.ne' hp_pos.ne']
      field_simp [hp_pos.ne']
      ring
    rwa [← hid]

private theorem kl_pointwise_eq_zero_iff {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hsupp : 0 < p → 0 < q) :
    p * Real.log p - p * Real.log q - p + q = 0 ↔ p = q := by
  constructor
  · intro heq
    rcases hp.eq_or_lt with rfl | hp_pos
    · simp only [zero_mul, sub_zero, zero_add] at heq
      exact heq.symm
    · have hq_pos : 0 < q := hsupp hp_pos
      have hid : p * (q / p - (Real.log (q / p) + 1)) =
          p * Real.log p - p * Real.log q - p + q := by
        rw [Real.log_div hq_pos.ne' hp_pos.ne']
        field_simp [hp_pos.ne']
        ring
      have hsub : q / p - (Real.log (q / p) + 1) = 0 :=
        (mul_eq_zero.mp (hid.trans heq)).resolve_left hp_pos.ne'
      have hlog : Real.log (q / p) = 0 := by
        by_contra hne
        have hlt := Real.add_one_lt_exp hne
        rw [Real.exp_log (div_pos hq_pos hp_pos)] at hlt
        linarith
      have hdiv : q / p = 1 := by
        rw [← Real.exp_log (div_pos hq_pos hp_pos), hlog, Real.exp_zero]
      exact ((div_eq_one_iff_eq hp_pos.ne').mp hdiv).symm
  · rintro rfl
    ring

private theorem erase_nonempty_of_two_le {N : ℕ} (hN : 2 ≤ N) (i : Fin N) :
    (Finset.univ.erase i).Nonempty := by
  rw [Finset.erase_nonempty (Finset.mem_univ i)]
  have hcard : 1 < (Finset.univ : Finset (Fin N)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  exact Finset.one_lt_card_iff_nontrivial.mp hcard

private theorem softmax_row_partition_pos {N : ℕ} (hN : 2 ≤ N) (τ : ℝ)
    (D : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) :
    0 < ∑ k ∈ Finset.univ.erase i, Real.exp (-D i k / τ) :=
  Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) (erase_nonempty_of_two_le hN i)

/-- For `2 ≤ N`, the softmax graph weight estimate belongs to `IsRightStochasticGraph`. -/
theorem softmaxGraphEst_isRightStochasticGraph {N : ℕ} (hN : 2 ≤ N) (τ : ℝ)
    (D : Matrix (Fin N) (Fin N) ℝ) :
    IsRightStochasticGraph (softmaxGraphEst τ D) := by
  rw [isRightStochasticGraph_iff, isZeroDiagNonneg_iff]
  refine ⟨⟨fun i ↦ by simp [softmaxGraphEst_apply], fun i j ↦ ?_⟩, fun i ↦ ?_⟩
  · rw [softmaxGraphEst_apply]
    split_ifs
    · exact div_nonneg (Real.exp_pos _).le (softmax_row_partition_pos hN τ D i).le
    · exact le_rfl
  · have hZ := softmax_row_partition_pos hN τ D i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hdiag : softmaxGraphEst τ D i i = 0 := by simp [softmaxGraphEst_apply]
    rw [hdiag, zero_add]
    have hcongr : ∑ j ∈ Finset.univ.erase i, softmaxGraphEst τ D i j =
        ∑ j ∈ Finset.univ.erase i,
          Real.exp (-D i j / τ) / ∑ k ∈ Finset.univ.erase i, Real.exp (-D i k / τ) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
      rw [softmaxGraphEst_apply, ite_eq_left_iff.mpr fun h ↦ absurd hij h]
    rw [hcongr, ← Finset.sum_div, div_self hZ.ne']

private theorem entropic_row_eq_kl {N : ℕ} (hN : 2 ≤ N) {τ : ℝ} (hτ : 0 < τ)
    (D W : Matrix (Fin N) (Fin N) ℝ) (hW : IsRightStochasticGraph W) (i : Fin N) :
    (∑ j ∈ Finset.univ.erase i, (D i j * W i j + τ * W i j * (Real.log (W i j) - 1))) =
      -τ * (1 + Real.log (∑ k ∈ Finset.univ.erase i, Real.exp (-D i k / τ))) +
        τ * ∑ j ∈ Finset.univ.erase i,
          (W i j * Real.log (W i j) - W i j * Real.log (softmaxGraphEst τ D i j) -
            W i j + softmaxGraphEst τ D i j) := by
  have hS := softmaxGraphEst_isRightStochasticGraph hN τ D
  rw [isRightStochasticGraph_iff, isZeroDiagNonneg_iff] at hW hS
  set Z_i := ∑ k ∈ Finset.univ.erase i, Real.exp (-D i k / τ)
  have hZ : 0 < Z_i := softmax_row_partition_pos hN τ D i
  have hsumW : ∑ j ∈ Finset.univ.erase i, W i j = 1 := by
    have h := hW.2 i
    rwa [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hW.1.1 i, zero_add] at h
  have hsumS : ∑ j ∈ Finset.univ.erase i, softmaxGraphEst τ D i j = 1 := by
    have h := hS.2 i
    rwa [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hS.1.1 i, zero_add] at h
  have hterm : ∀ j ∈ Finset.univ.erase i,
      D i j * W i j + τ * W i j * (Real.log (W i j) - 1) =
        -τ * (1 + Real.log Z_i) * W i j +
          τ * (W i j * Real.log (W i j) - W i j * Real.log (softmaxGraphEst τ D i j)) := by
    intro j hj
    have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    have hSj : softmaxGraphEst τ D i j = Real.exp (-D i j / τ) / Z_i := by
      rw [softmaxGraphEst_apply, ite_eq_left_iff.mpr fun h ↦ absurd hij h]
    rw [hSj, Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp]
    field_simp [hτ.ne']
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hsumW, mul_one,
    ← Finset.mul_sum]
  congr 2
  have hsplit : ∑ j ∈ Finset.univ.erase i,
      (W i j * Real.log (W i j) - W i j * Real.log (softmaxGraphEst τ D i j) -
        W i j + softmaxGraphEst τ D i j) =
      (∑ j ∈ Finset.univ.erase i,
        (W i j * Real.log (W i j) - W i j * Real.log (softmaxGraphEst τ D i j))) -
        (∑ j ∈ Finset.univ.erase i, W i j) +
        ∑ j ∈ Finset.univ.erase i, softmaxGraphEst τ D i j := by
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hsplit, hsumW, hsumS]
  ring

private theorem graphEstObjective_sub_softmaxGraphEst {N : ℕ} (hN : 2 ≤ N) {τ : ℝ} (hτ : 0 < τ)
    (D W : Matrix (Fin N) (Fin N) ℝ) (hW : IsRightStochasticGraph W) :
    graphEstObjective D (regLog τ) W - graphEstObjective D (regLog τ) (softmaxGraphEst τ D) =
      τ * ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
        (W i j * Real.log (W i j) - W i j * Real.log (softmaxGraphEst τ D i j) -
          W i j + softmaxGraphEst τ D i j) := by
  have hS := softmaxGraphEst_isRightStochasticGraph hN τ D
  have hW0 := hW; have hS0 := hS
  rw [isRightStochasticGraph_iff, isZeroDiagNonneg_iff] at hW0 hS0
  rw [graphEstObjective_def, graphEstObjective_def, regLog_def, regLog_def]
  simp_rw [sum_mul_eq_sum_erase_of_diag_zero D W hW0.1.1,
    sum_mul_eq_sum_erase_of_diag_zero D (softmaxGraphEst τ D) hS0.1.1, ← Finset.sum_add_distrib]
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [entropic_row_eq_kl hN hτ D W hW i, entropic_row_eq_kl hN hτ D (softmaxGraphEst τ D) hS i]
  have hself : ∑ j ∈ Finset.univ.erase i,
      (softmaxGraphEst τ D i j * Real.log (softmaxGraphEst τ D i j) -
        softmaxGraphEst τ D i j * Real.log (softmaxGraphEst τ D i j) -
        softmaxGraphEst τ D i j + softmaxGraphEst τ D i j) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by ring
  rw [hself, mul_zero, add_zero]
  ring

/-- Global optimality of `softmaxGraphEst τ D` for entropic graph estimation over
`IsRightStochasticGraph`. -/
theorem graphEstObjective_softmaxGraphEst_le {N : ℕ} (hN : 2 ≤ N) {τ : ℝ} (hτ : 0 < τ)
    (D : Matrix (Fin N) (Fin N) ℝ) {W : Matrix (Fin N) (Fin N) ℝ}
    (hW : IsRightStochasticGraph W) :
    graphEstObjective D (regLog τ) (softmaxGraphEst τ D) ≤ graphEstObjective D (regLog τ) W := by
  have hW0 := hW
  rw [isRightStochasticGraph_iff, isZeroDiagNonneg_iff] at hW0
  have hdiff := graphEstObjective_sub_softmaxGraphEst hN hτ D W hW
  have hnn : 0 ≤ τ * ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
      (W i j * Real.log (W i j) - W i j * Real.log (softmaxGraphEst τ D i j) -
        W i j + softmaxGraphEst τ D i j) := by
    refine mul_nonneg hτ.le (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j hj ↦ ?_)
    have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    have hS_pos : 0 < softmaxGraphEst τ D i j := by
      rw [softmaxGraphEst_apply, ite_eq_left_iff.mpr fun h ↦ absurd hij h]
      exact div_pos (Real.exp_pos _) (softmax_row_partition_pos hN τ D i)
    exact kl_pointwise_nonneg (hW0.1.2 i j) hS_pos.le fun _ ↦ hS_pos
  linarith

/-- Unique global optimality of `softmaxGraphEst τ D` for entropic graph estimation over
`IsRightStochasticGraph`. -/
theorem graphEstObjective_eq_softmaxGraphEst_iff {N : ℕ} (hN : 2 ≤ N) {τ : ℝ} (hτ : 0 < τ)
    (D : Matrix (Fin N) (Fin N) ℝ) {W : Matrix (Fin N) (Fin N) ℝ}
    (hW : IsRightStochasticGraph W) :
    graphEstObjective D (regLog τ) W = graphEstObjective D (regLog τ) (softmaxGraphEst τ D) ↔
      W = softmaxGraphEst τ D := by
  constructor
  · intro heq
    have hS := softmaxGraphEst_isRightStochasticGraph hN τ D
    have hW0 := hW; have hS0 := hS
    rw [isRightStochasticGraph_iff, isZeroDiagNonneg_iff] at hW0 hS0
    have hdiff := graphEstObjective_sub_softmaxGraphEst hN hτ D W hW
    rw [heq, sub_self] at hdiff
    have hsum0 := (mul_eq_zero.mp hdiff.symm).resolve_left hτ.ne'
    have hS_pos : ∀ i : Fin N, ∀ j ∈ Finset.univ.erase i, 0 < softmaxGraphEst τ D i j := by
      intro i j hj
      have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
      rw [softmaxGraphEst_apply, ite_eq_left_iff.mpr fun h ↦ absurd hij h]
      exact div_pos (Real.exp_pos _) (softmax_row_partition_pos hN τ D i)
    have hrow := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      Finset.sum_nonneg fun j hj ↦
        kl_pointwise_nonneg (hW0.1.2 i j) (hS_pos i j hj).le fun _ ↦ hS_pos i j hj).mp hsum0
    ext i j
    by_cases hij : i = j
    · subst hij; rw [hW0.1.1 i, hS0.1.1 i]
    · have hj_mem : j ∈ Finset.univ.erase i :=
        Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun k hk ↦
        kl_pointwise_nonneg (hW0.1.2 i k) (hS_pos i k hk).le fun _ ↦ hS_pos i k hk).mp
          (hrow i (Finset.mem_univ i)) j hj_mem
      exact (kl_pointwise_eq_zero_iff (hW0.1.2 i j) (hS_pos i j hj_mem).le
        fun _ ↦ hS_pos i j hj_mem).mp hterm
  · rintro rfl; rfl

/-- Substituting pairwise cosine distance $1 - \mathrm{CoSim}(Z_i, Z_j)$ into `softmaxGraphEst`
recovers the SimCLR cosine-similarity softmax matrix `simclrSimilarity`. -/
theorem softmaxGraphEst_cosineDist_eq_simclrSimilarity {N K : ℕ} (τ : ℝ)
    (Z : Matrix (Fin N) (Fin K) ℝ) :
    softmaxGraphEst τ (Matrix.of fun i j ↦ cosineDist (Z i) (Z j)) = simclrSimilarity τ Z := by
  ext i j
  rw [softmaxGraphEst_apply, simclrSimilarity_apply]
  split_ifs with hij
  · simp only [Matrix.of_apply, cosineDist_def]
    have hexp : ∀ u v : Fin K → ℝ,
        Real.exp (-(1 - cosineSim u v) / τ) =
          Real.exp (-1 / τ) * Real.exp (cosineSim u v / τ) := by
      intro u v
      rw [← Real.exp_add]
      congr 1
      ring
    simp_rw [hexp, ← Finset.mul_sum]
    exact mul_div_mul_left _ _ (Real.exp_pos _).ne'
  · rfl

/-- For a symmetric distance matrix `D`, `softmaxGraphEst τ D` is symmetric if and only if all row
partition sums $\sum_{k \neq i} e^{-D_{i,k}/\tau}$ coincide. -/
theorem softmaxGraphEst_isSymm_iff {N : ℕ} (τ : ℝ) {D : Matrix (Fin N) (Fin N) ℝ}
    (hD : D.IsSymm) :
    (softmaxGraphEst τ D).IsSymm ↔
      ∀ i j : Fin N,
        (∑ k ∈ Finset.univ.erase i, Real.exp (-D i k / τ)) =
          ∑ k ∈ Finset.univ.erase j, Real.exp (-D j k / τ) := by
  constructor
  · intro hsymm i j
    by_cases hij : i = j
    · subst hij; rfl
    · have hentry : softmaxGraphEst τ D i j = softmaxGraphEst τ D j i := by
        simpa [Matrix.transpose_apply] using congr_fun (congr_fun hsymm j) i
      rw [softmaxGraphEst_apply, softmaxGraphEst_apply,
        ite_eq_left_iff.mpr fun h ↦ absurd hij h,
        ite_eq_left_iff.mpr fun h ↦ absurd (Ne.symm hij) h, hD.apply j i] at hentry
      have hZi : 0 < ∑ k ∈ Finset.univ.erase i, Real.exp (-D i k / τ) :=
        Finset.sum_pos (fun _ _ ↦ Real.exp_pos _)
          ⟨j, Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩⟩
      have hZj : 0 < ∑ k ∈ Finset.univ.erase j, Real.exp (-D j k / τ) :=
        Finset.sum_pos (fun _ _ ↦ Real.exp_pos _)
          ⟨i, Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩⟩
      have hdiv := (div_eq_div_iff hZi.ne' hZj.ne').mp hentry
      exact (mul_left_cancel₀ (Real.exp_pos (-D j i / τ)).ne' hdiv).symm
  · intro hsum
    ext i j
    simp only [Matrix.transpose_apply, softmaxGraphEst_apply]
    split_ifs with hji hij hij
    · rw [hD.apply j i, hsum j i]
    · exact absurd hji.symm hij
    · exact absurd hij.symm hji
    · rfl

/-- Counterexample showing that `softmaxGraphEst` is not symmetric in general even when `D` is the
symmetric pairwise squared Euclidean distance matrix of three collinear points `0, 1, 3`. -/
theorem not_isSymm_softmaxGraphEst_counterexample :
    let Z : Matrix (Fin 3) (Fin 1) ℝ := !![0; 1; 3]
    (pairwiseSqDistMatrix Z).IsSymm ∧
      ¬ (softmaxGraphEst 1 (pairwiseSqDistMatrix Z)).IsSymm := by
  dsimp only
  set Z : Matrix (Fin 3) (Fin 1) ℝ := !![0; 1; 3]
  refine ⟨pairwiseSqDistMatrix_isSymm Z, ?_⟩
  rw [softmaxGraphEst_isSymm_iff 1 (pairwiseSqDistMatrix_isSymm Z)]
  intro hall
  have h01 := hall 0 1
  have herase0 : (Finset.univ.erase (0 : Fin 3)) = {1, 2} := by decide
  have herase1 : (Finset.univ.erase (1 : Fin 3)) = {0, 2} := by decide
  rw [herase0, herase1, Finset.sum_pair (by decide), Finset.sum_pair (by decide)] at h01
  have hd01 : pairwiseSqDistMatrix Z 0 1 = 1 := by simp [Z, pairwiseSqDistMatrix_apply]
  have hd02 : pairwiseSqDistMatrix Z 0 2 = 9 := by simp [Z, pairwiseSqDistMatrix_apply]; norm_num
  have hd10 : pairwiseSqDistMatrix Z 1 0 = 1 := by simp [Z, pairwiseSqDistMatrix_apply]
  have hd12 : pairwiseSqDistMatrix Z 1 2 = 4 := by simp [Z, pairwiseSqDistMatrix_apply]; norm_num
  rw [hd01, hd02, hd10, hd12] at h01
  have hlt : Real.exp (-9 / 1) < Real.exp (-4 / 1) := Real.exp_lt_exp.mpr (by norm_num)
  linarith

/-! ### Step 1 Variants with Quadratic Regularizers -/

private theorem quadHalf_scalar_nonneg {τ : ℝ} (hτ : 0 < τ) (d : ℝ) {w : ℝ} (hw : 0 ≤ w) :
    let w_opt := max 0 (1 - d / τ)
    0 ≤ (d * w + τ * w * (w / 2 - 1)) - (d * w_opt + τ * w_opt * (w_opt / 2 - 1)) := by
  dsimp only
  set c := 1 - d / τ
  have hd : d = τ * (1 - c) := by
    simp only [c]
    field_simp [hτ.ne']
    ring
  rcases le_total c 0 with hc | hc
  · rw [max_eq_left hc, hd]
    have hnc : 0 ≤ -c := neg_nonneg.mpr hc
    have hid : (τ * (1 - c) * w + τ * w * (w / 2 - 1)) -
        (τ * (1 - c) * 0 + τ * 0 * (0 / 2 - 1)) = (τ / 2) * w ^ 2 + τ * (-c) * w := by ring
    rw [hid]
    positivity
  · rw [max_eq_right hc, hd]
    have hid : (τ * (1 - c) * w + τ * w * (w / 2 - 1)) -
        (τ * (1 - c) * c + τ * c * (c / 2 - 1)) = (τ / 2) * (w - c) ^ 2 := by ring
    rw [hid]
    positivity

private theorem quadHalf_scalar_eq_zero_iff {τ : ℝ} (hτ : 0 < τ) (d : ℝ) {w : ℝ} (hw : 0 ≤ w) :
    (d * w + τ * w * (w / 2 - 1)) -
        (d * max 0 (1 - d / τ) + τ * max 0 (1 - d / τ) * (max 0 (1 - d / τ) / 2 - 1)) = 0 ↔
      w = max 0 (1 - d / τ) := by
  set c := 1 - d / τ
  have hd : d = τ * (1 - c) := by
    simp only [c]
    field_simp [hτ.ne']
    ring
  constructor
  · intro heq
    rcases le_total c 0 with hc | hc
    · rw [max_eq_left hc] at heq ⊢
      rw [hd] at heq
      have hid : (τ * (1 - c) * w + τ * w * (w / 2 - 1)) -
          (τ * (1 - c) * 0 + τ * 0 * (0 / 2 - 1)) = (τ / 2) * w ^ 2 + τ * (-c) * w := by ring
      rw [hid] at heq
      have hterm2 : 0 ≤ τ * (-c) * w := mul_nonneg (mul_nonneg hτ.le (neg_nonneg.mpr hc)) hw
      have hsq_le : (τ / 2) * w ^ 2 ≤ 0 := by linarith
      have hw2 : w ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hsq_le (half_pos hτ)
      nlinarith [sq_nonneg w]
    · rw [max_eq_right hc] at heq ⊢
      rw [hd] at heq
      have hid : (τ * (1 - c) * w + τ * w * (w / 2 - 1)) -
          (τ * (1 - c) * c + τ * c * (c / 2 - 1)) = (τ / 2) * (w - c) ^ 2 := by ring
      rw [hid] at heq
      have hsq : (w - c) ^ 2 = 0 := (mul_eq_zero.mp heq).resolve_left (half_pos hτ).ne'
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · rintro rfl
    ring

/-- For `0 < τ` and a matrix `D` with nonnegative diagonal, `reluGraphEst τ D` belongs to
`IsZeroDiagNonneg`. -/
theorem reluGraphEst_isZeroDiagNonneg {N : ℕ} {τ : ℝ} (hτ : 0 < τ)
    {D : Matrix (Fin N) (Fin N) ℝ} (hD_diag : ∀ i : Fin N, 0 ≤ D i i) :
    IsZeroDiagNonneg (reluGraphEst τ D) := by
  rw [isZeroDiagNonneg_iff]
  refine ⟨fun i ↦ ?_, fun i j ↦ by rw [reluGraphEst_apply]; exact le_max_left 0 _⟩
  rw [reluGraphEst_apply]
  have hle : (onesMatrix N - 1 - τ⁻¹ • D) i i ≤ 0 := by
    simp only [Matrix.sub_apply, onesMatrix_apply, Matrix.one_apply_eq, sub_self,
      Matrix.smul_apply, smul_eq_mul, zero_sub]
    have hnonneg : 0 ≤ τ⁻¹ * D i i := mul_nonneg (inv_nonneg.mpr hτ.le) (hD_diag i)
    linarith
  exact max_eq_left hle

/-- For `0 < τ` and symmetric `D` with nonnegative diagonal, `reluGraphEst τ D` belongs to
`IsSymmetricGraph`. -/
theorem reluGraphEst_isSymmetricGraph {N : ℕ} {τ : ℝ} (hτ : 0 < τ)
    {D : Matrix (Fin N) (Fin N) ℝ} (hD : D.IsSymm) (hD_diag : ∀ i : Fin N, 0 ≤ D i i) :
    IsSymmetricGraph (reluGraphEst τ D) := by
  rw [isSymmetricGraph_iff]
  refine ⟨?_, reluGraphEst_isZeroDiagNonneg hτ hD_diag⟩
  ext i j
  simp only [Matrix.transpose_apply, reluGraphEst_apply, Matrix.sub_apply, onesMatrix_apply,
    Matrix.smul_apply, smul_eq_mul]
  have hone : (1 : Matrix (Fin N) (Fin N) ℝ) j i = (1 : Matrix (Fin N) (Fin N) ℝ) i j := by
    by_cases hij : j = i
    · subst hij; rfl
    · simp [Matrix.one_apply_ne hij, Matrix.one_apply_ne (Ne.symm hij)]
  rw [hone, hD.apply j i]

private theorem graphEstObjective_sub_reluGraphEst {N : ℕ} {τ : ℝ} (hτ : 0 < τ)
    {D : Matrix (Fin N) (Fin N) ℝ} (hD_diag : ∀ i : Fin N, 0 ≤ D i i)
    (W : Matrix (Fin N) (Fin N) ℝ) (hW_diag : ∀ i : Fin N, W i i = 0) :
    graphEstObjective D (regQuadHalf τ) W -
        graphEstObjective D (regQuadHalf τ) (reluGraphEst τ D) =
      ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
        ((D i j * W i j + τ * W i j * (W i j / 2 - 1)) -
          (D i j * max 0 (1 - D i j / τ) +
            τ * max 0 (1 - D i j / τ) * (max 0 (1 - D i j / τ) / 2 - 1))) := by
  have hR := (isZeroDiagNonneg_iff _).mp (reluGraphEst_isZeroDiagNonneg hτ hD_diag)
  rw [graphEstObjective_def, graphEstObjective_def, regQuadHalf_def, regQuadHalf_def]
  simp_rw [sum_mul_eq_sum_erase_of_diag_zero D W hW_diag,
    sum_mul_eq_sum_erase_of_diag_zero D (reluGraphEst τ D) hR.1,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
  have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
  have hRij : reluGraphEst τ D i j = max 0 (1 - D i j / τ) := by
    rw [reluGraphEst_apply]
    simp [onesMatrix_apply, Matrix.one_apply_ne hij, div_eq_inv_mul]
  rw [hRij]

/-- Global optimality of `reluGraphEst τ D` for the halved quadratic regularizer `regQuadHalf τ`
over `IsZeroDiagNonneg`. -/
theorem graphEstObjective_reluGraphEst_le {N : ℕ} {τ : ℝ} (hτ : 0 < τ)
    {D : Matrix (Fin N) (Fin N) ℝ} (hD_diag : ∀ i : Fin N, 0 ≤ D i i)
    {W : Matrix (Fin N) (Fin N) ℝ} (hW : IsZeroDiagNonneg W) :
    graphEstObjective D (regQuadHalf τ) (reluGraphEst τ D) ≤
      graphEstObjective D (regQuadHalf τ) W := by
  rw [isZeroDiagNonneg_iff] at hW
  have hdiff := graphEstObjective_sub_reluGraphEst hτ hD_diag W hW.1
  have hnn : 0 ≤ ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
      ((D i j * W i j + τ * W i j * (W i j / 2 - 1)) -
        (D i j * max 0 (1 - D i j / τ) +
          τ * max 0 (1 - D i j / τ) * (max 0 (1 - D i j / τ) / 2 - 1))) :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      quadHalf_scalar_nonneg hτ (D i j) (hW.2 i j)
  linarith

/-- Unique global optimality of `reluGraphEst τ D` for `regQuadHalf τ` over `IsZeroDiagNonneg`. -/
theorem graphEstObjective_eq_reluGraphEst_iff {N : ℕ} {τ : ℝ} (hτ : 0 < τ)
    {D : Matrix (Fin N) (Fin N) ℝ} (hD_diag : ∀ i : Fin N, 0 ≤ D i i)
    {W : Matrix (Fin N) (Fin N) ℝ} (hW : IsZeroDiagNonneg W) :
    graphEstObjective D (regQuadHalf τ) W =
        graphEstObjective D (regQuadHalf τ) (reluGraphEst τ D) ↔
      W = reluGraphEst τ D := by
  constructor
  · intro heq
    have hR := (isZeroDiagNonneg_iff _).mp (reluGraphEst_isZeroDiagNonneg hτ hD_diag)
    rw [isZeroDiagNonneg_iff] at hW
    have hsub : ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
        ((D i j * W i j + τ * W i j * (W i j / 2 - 1)) -
          (D i j * max 0 (1 - D i j / τ) +
            τ * max 0 (1 - D i j / τ) * (max 0 (1 - D i j / τ) / 2 - 1))) = 0 := by
      have hdiff := graphEstObjective_sub_reluGraphEst hτ hD_diag W hW.1
      linarith
    have hrow := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      Finset.sum_nonneg fun j _ ↦ quadHalf_scalar_nonneg hτ (D i j) (hW.2 i j)).mp hsub
    ext i j
    by_cases hij : i = j
    · subst hij; rw [hW.1 i, hR.1 i]
    · have hj_mem : j ∈ Finset.univ.erase i :=
        Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
        quadHalf_scalar_nonneg hτ (D i k) (hW.2 i k)).mp (hrow i (Finset.mem_univ i)) j hj_mem
      rw [reluGraphEst_apply]
      simp only [onesMatrix_apply, Matrix.sub_apply, Matrix.one_apply_ne hij, sub_zero,
        Matrix.smul_apply, smul_eq_mul, ← div_eq_inv_mul]
      exact (quadHalf_scalar_eq_zero_iff hτ (D i j) (hW.2 i j)).mp hterm
  · rintro rfl; rfl

/-- Unique global optimality of `reluGraphEst τ D` for `regQuadHalf τ` over the symmetric graph
space `IsSymmetricGraph`. -/
theorem reluGraphEst_isUniqueMin_symmetricGraph {N : ℕ} {τ : ℝ} (hτ : 0 < τ)
    {D : Matrix (Fin N) (Fin N) ℝ} (hD : D.IsSymm) (hD_diag : ∀ i : Fin N, 0 ≤ D i i) :
    IsSymmetricGraph (reluGraphEst τ D) ∧
      ∀ W : Matrix (Fin N) (Fin N) ℝ, IsSymmetricGraph W →
        graphEstObjective D (regQuadHalf τ) (reluGraphEst τ D) ≤
          graphEstObjective D (regQuadHalf τ) W ∧
          (graphEstObjective D (regQuadHalf τ) W =
            graphEstObjective D (regQuadHalf τ) (reluGraphEst τ D) ↔ W = reluGraphEst τ D) := by
  refine ⟨reluGraphEst_isSymmetricGraph hτ hD hD_diag, fun W hW ↦ ?_⟩
  rw [isSymmetricGraph_iff] at hW
  exact ⟨graphEstObjective_reluGraphEst_le hτ hD_diag hW.2,
    graphEstObjective_eq_reluGraphEst_iff hτ hD_diag hW.2⟩

/-- Unique global optimality of the `1/2`-scaled ReLU graph estimate `(2 : ℝ)⁻¹ • reluGraphEst τ D`
for the unhalved quadratic regularizer `regQuadFull τ` over `IsZeroDiagNonneg`. -/
theorem graphEstObjective_half_reluGraphEst_regQuadFull_le {N : ℕ} {τ : ℝ} (hτ : 0 < τ)
    {D : Matrix (Fin N) (Fin N) ℝ} (hD_diag : ∀ i : Fin N, 0 ≤ D i i)
    {W : Matrix (Fin N) (Fin N) ℝ} (hW : IsZeroDiagNonneg W) :
    graphEstObjective D (regQuadFull τ) ((2 : ℝ)⁻¹ • reluGraphEst τ D) ≤
        graphEstObjective D (regQuadFull τ) W ∧
      (graphEstObjective D (regQuadFull τ) W =
          graphEstObjective D (regQuadFull τ) ((2 : ℝ)⁻¹ • reluGraphEst τ D) ↔
        W = (2 : ℝ)⁻¹ • reluGraphEst τ D) := by
  have h2W : IsZeroDiagNonneg ((2 : ℝ) • W) := by
    rw [isZeroDiagNonneg_iff] at hW ⊢
    exact ⟨fun i ↦ by simp [hW.1 i], fun i j ↦ mul_nonneg zero_le_two (hW.2 i j)⟩
  have hscale : ∀ M : Matrix (Fin N) (Fin N) ℝ,
      graphEstObjective D (regQuadFull τ) M =
        (2 : ℝ)⁻¹ * graphEstObjective D (regQuadHalf τ) ((2 : ℝ) • M) := by
    intro M
    rw [graphEstObjective_def, graphEstObjective_def, regQuadFull_def, regQuadHalf_def,
      mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by simp [Matrix.smul_apply]; ring
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by simp [Matrix.smul_apply]; ring
  have hsmul_half : (2 : ℝ) • ((2 : ℝ)⁻¹ • reluGraphEst τ D) = reluGraphEst τ D := by
    rw [smul_smul]; norm_num
  rw [hscale W, hscale ((2 : ℝ)⁻¹ • reluGraphEst τ D), hsmul_half]
  refine ⟨mul_le_mul_of_nonneg_left
    (graphEstObjective_reluGraphEst_le hτ hD_diag h2W) (by norm_num), ?_⟩
  rw [mul_eq_mul_left_iff, or_iff_left (by norm_num : (2 : ℝ)⁻¹ ≠ 0),
    graphEstObjective_eq_reluGraphEst_iff hτ hD_diag h2W]
  constructor
  · intro h
    calc W = (2 : ℝ)⁻¹ • ((2 : ℝ) • W) := by rw [smul_smul]; norm_num
      _ = (2 : ℝ)⁻¹ • reluGraphEst τ D := by rw [h]
  · rintro rfl
    exact hsmul_half

private theorem reluRightStochMasked_row_sum {N : ℕ} (hN : 2 ≤ N) (τ : ℝ)
    (D : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) :
    ∑ j : Fin N, reluRightStochMasked τ D i j = 1 := by
  have hN1 : (N : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hcard : ((Finset.univ.erase i).card : ℝ) = (N : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub (by omega), Nat.cast_one]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hdiag : reluRightStochMasked τ D i i = 0 := by simp [reluRightStochMasked_apply]
  rw [hdiag, zero_add]
  have hcongr : ∑ j ∈ Finset.univ.erase i, reluRightStochMasked τ D i j =
      ∑ j ∈ Finset.univ.erase i,
        (((N : ℝ) - 1)⁻¹ -
          τ⁻¹ * (D i j - ((N : ℝ) - 1)⁻¹ * ∑ k ∈ Finset.univ.erase i, D i k)) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    rw [reluRightStochMasked_apply, ite_eq_left_iff.mpr fun h ↦ absurd hij h]
  rw [hcongr, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard, mul_inv_cancel₀ hN1,
    ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard,
    ← mul_assoc, mul_inv_cancel₀ hN1, one_mul, sub_self, mul_zero, sub_zero]

/-- Whenever `2 ≤ N` and the off-diagonal affine entries of `reluRightStochMasked τ D` are
nonnegative, `reluRightStochMasked τ D` belongs to `IsRightStochasticGraph`. -/
theorem reluRightStochMasked_isRightStochasticGraph {N : ℕ} (hN : 2 ≤ N) (τ : ℝ)
    (D : Matrix (Fin N) (Fin N) ℝ)
    (hnonneg : ∀ i j : Fin N, 0 ≤ reluRightStochMasked τ D i j) :
    IsRightStochasticGraph (reluRightStochMasked τ D) := by
  rw [isRightStochasticGraph_iff, isZeroDiagNonneg_iff]
  exact ⟨⟨fun i ↦ by simp [reluRightStochMasked_apply], hnonneg⟩,
    reluRightStochMasked_row_sum hN τ D⟩

/-- Sufficient temperature condition $\max_{i \neq j} D_{i,j} \le \tau / (N - 1)$ ensuring that all
entries of `reluRightStochMasked τ D` are nonnegative for nonnegative `D`. -/
theorem reluRightStochMasked_nonneg_of_le_div {N : ℕ} (hN : 2 ≤ N) {τ : ℝ} (hτ : 0 < τ)
    {D : Matrix (Fin N) (Fin N) ℝ} (hD_nonneg : ∀ i j : Fin N, i ≠ j → 0 ≤ D i j)
    (hD_le : ∀ i j : Fin N, i ≠ j → D i j ≤ τ / ((N : ℝ) - 1)) (i j : Fin N) :
    0 ≤ reluRightStochMasked τ D i j := by
  rw [reluRightStochMasked_apply]
  split_ifs with hij
  · have hN1_pos : 0 < (N : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    have hsum_nonneg : 0 ≤ ((N : ℝ) - 1)⁻¹ * ∑ k ∈ Finset.univ.erase i, D i k :=
      mul_nonneg (inv_nonneg.mpr hN1_pos.le)
        (Finset.sum_nonneg fun k hk ↦ hD_nonneg i k (Finset.ne_of_mem_erase hk).symm)
    have hdiff_le : D i j - ((N : ℝ) - 1)⁻¹ * ∑ k ∈ Finset.univ.erase i, D i k ≤
        τ / ((N : ℝ) - 1) := by
      linarith [hD_le i j hij]
    have hmul_le :
        τ⁻¹ * (D i j - ((N : ℝ) - 1)⁻¹ * ∑ k ∈ Finset.univ.erase i, D i k) ≤
          ((N : ℝ) - 1)⁻¹ := by
      calc τ⁻¹ * (D i j - ((N : ℝ) - 1)⁻¹ * ∑ k ∈ Finset.univ.erase i, D i k)
          ≤ τ⁻¹ * (τ / ((N : ℝ) - 1)) :=
            mul_le_mul_of_nonneg_left hdiff_le (inv_nonneg.mpr hτ.le)
        _ = ((N : ℝ) - 1)⁻¹ := by field_simp [hτ.ne', hN1_pos.ne']
    linarith
  · exact le_rfl

private theorem graphEstObjective_sub_reluRightStochMasked {N : ℕ} (hN : 2 ≤ N) {τ : ℝ}
    (hτ : τ ≠ 0) (D W : Matrix (Fin N) (Fin N) ℝ) (hW : IsRightStochasticGraph W) :
    graphEstObjective D (regQuadHalf τ) W -
        graphEstObjective D (regQuadHalf τ) (reluRightStochMasked τ D) =
      (τ / 2) * ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
        (W i j - reluRightStochMasked τ D i j) ^ 2 := by
  have hW0 := hW
  rw [isRightStochasticGraph_iff, isZeroDiagNonneg_iff] at hW0
  have hP_diag : ∀ i : Fin N, reluRightStochMasked τ D i i = 0 :=
    fun i ↦ by simp [reluRightStochMasked_apply]
  rw [graphEstObjective_def, graphEstObjective_def, regQuadHalf_def, regQuadHalf_def]
  simp_rw [sum_mul_eq_sum_erase_of_diag_zero D W hW0.1.1,
    sum_mul_eq_sum_erase_of_diag_zero D (reluRightStochMasked τ D) hP_diag,
    ← Finset.sum_add_distrib]
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  set lam_i := τ * ((N : ℝ) - 1)⁻¹ - τ +
    ((N : ℝ) - 1)⁻¹ * ∑ k ∈ Finset.univ.erase i, D i k
  have hsumW : ∑ j ∈ Finset.univ.erase i, W i j = 1 := by
    have h := hW0.2 i
    rwa [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hW0.1.1 i, zero_add] at h
  have hsumP : ∑ j ∈ Finset.univ.erase i, reluRightStochMasked τ D i j = 1 := by
    have h := reluRightStochMasked_row_sum hN τ D i
    rwa [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hP_diag i, zero_add] at h
  have hterm : ∀ j ∈ Finset.univ.erase i,
      (D i j * W i j + τ * W i j * (W i j / 2 - 1)) -
          (D i j * reluRightStochMasked τ D i j +
            τ * reluRightStochMasked τ D i j * (reluRightStochMasked τ D i j / 2 - 1)) =
        lam_i * (W i j - reluRightStochMasked τ D i j) +
          (τ / 2) * (W i j - reluRightStochMasked τ D i j) ^ 2 := by
    intro j hj
    have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    have hPj : reluRightStochMasked τ D i j = ((N : ℝ) - 1)⁻¹ -
        τ⁻¹ * (D i j - ((N : ℝ) - 1)⁻¹ * ∑ k ∈ Finset.univ.erase i, D i k) := by
      rw [reluRightStochMasked_apply, ite_eq_left_iff.mpr fun h ↦ absurd hij h]
    have hlin : D i j - τ + τ * reluRightStochMasked τ D i j = lam_i := by
      rw [hPj]
      simp only [lam_i]
      field_simp [hτ]
      ring
    calc (D i j * W i j + τ * W i j * (W i j / 2 - 1)) -
            (D i j * reluRightStochMasked τ D i j +
              τ * reluRightStochMasked τ D i j * (reluRightStochMasked τ D i j / 2 - 1))
        = (D i j - τ + τ * reluRightStochMasked τ D i j) *
            (W i j - reluRightStochMasked τ D i j) +
            (τ / 2) * (W i j - reluRightStochMasked τ D i j) ^ 2 := by ring
      _ = lam_i * (W i j - reluRightStochMasked τ D i j) +
            (τ / 2) * (W i j - reluRightStochMasked τ D i j) ^ 2 := by rw [hlin]
  rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl hterm, Finset.sum_add_distrib,
    ← Finset.mul_sum, Finset.sum_sub_distrib, hsumW, hsumP, sub_self, mul_zero, zero_add,
    ← Finset.mul_sum]

/-- Global optimality of `reluRightStochMasked τ D` for `regQuadHalf τ` over
`IsRightStochasticGraph`. -/
theorem graphEstObjective_reluRightStochMasked_le {N : ℕ} (hN : 2 ≤ N) {τ : ℝ} (hτ : 0 < τ)
    (D : Matrix (Fin N) (Fin N) ℝ) {W : Matrix (Fin N) (Fin N) ℝ}
    (hW : IsRightStochasticGraph W) :
    graphEstObjective D (regQuadHalf τ) (reluRightStochMasked τ D) ≤
      graphEstObjective D (regQuadHalf τ) W := by
  have hdiff := graphEstObjective_sub_reluRightStochMasked hN hτ.ne' D W hW
  have hnonneg : 0 ≤ (τ / 2) * ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
      (W i j - reluRightStochMasked τ D i j) ^ 2 :=
    mul_nonneg (half_pos hτ).le
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  linarith

/-- Unique global optimality of `reluRightStochMasked τ D` for `regQuadHalf τ` over
`IsRightStochasticGraph` whenever `reluRightStochMasked τ D` has nonnegative entries. -/
theorem graphEstObjective_eq_reluRightStochMasked_iff {N : ℕ} (hN : 2 ≤ N) {τ : ℝ} (hτ : 0 < τ)
    (D : Matrix (Fin N) (Fin N) ℝ)
    (hnonneg : ∀ i j : Fin N, 0 ≤ reluRightStochMasked τ D i j)
    {W : Matrix (Fin N) (Fin N) ℝ} (hW : IsRightStochasticGraph W) :
    graphEstObjective D (regQuadHalf τ) W =
        graphEstObjective D (regQuadHalf τ) (reluRightStochMasked τ D) ↔
      W = reluRightStochMasked τ D := by
  constructor
  · intro heq
    have hdiff := graphEstObjective_sub_reluRightStochMasked hN hτ.ne' D W hW
    rw [heq, sub_self] at hdiff
    have hsum0 := (mul_eq_zero.mp hdiff.symm).resolve_left (half_pos hτ).ne'
    have hrow := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      Finset.sum_nonneg fun j _ ↦ sq_nonneg (W i j - reluRightStochMasked τ D i j)).mp hsum0
    have hW0 := hW
    rw [isRightStochasticGraph_iff, isZeroDiagNonneg_iff] at hW0
    ext i j
    by_cases hij : i = j
    · subst hij
      rw [hW0.1.1 i]
      simp [reluRightStochMasked_apply]
    · have hj_mem : j ∈ Finset.univ.erase i :=
        Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
      have hsq := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
        sq_nonneg (W i k - reluRightStochMasked τ D i k)).mp (hrow i (Finset.mem_univ i)) j hj_mem
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · rintro rfl
    have _ := reluRightStochMasked_isRightStochasticGraph hN τ D hnonneg
    rfl

/-- For `2 ≤ N`, `0 < τ`, and any zero-diagonal matrix `D` with a positive `i`-th row sum, the
`(i, i)` diagonal entry of the unmasked right-stochastic ReLU matrix formula
$\mathrm{ReLU}(\frac{1}{N-1}(\mathbf{1}\mathbf{1}^T - I) -
\frac{1}{\tau} D(I - \frac{1}{N-1}\mathbf{1}\mathbf{1}^T))$ is strictly positive. -/
theorem reluRightStochUnmasked_diag_pos_of_row_pos {N : ℕ} (hN : 2 ≤ N) {τ : ℝ} (hτ : 0 < τ)
    {D : Matrix (Fin N) (Fin N) ℝ} {i : Fin N} (hDii : D i i = 0)
    (hrow : 0 < ∑ k : Fin N, D i k) :
    0 < (Matrix.of fun r c : Fin N ↦
      max 0 ((((N : ℝ) - 1)⁻¹ • (onesMatrix N - 1) -
        τ⁻¹ • (D * (1 - ((N : ℝ) - 1)⁻¹ • onesMatrix N))) r c)) i i := by
  have hN1 : 0 < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  simp only [Matrix.of_apply, lt_max_iff]
  right
  have hprod : (D * (1 - ((N : ℝ) - 1)⁻¹ • onesMatrix N)) i i =
      -((N : ℝ) - 1)⁻¹ * ∑ k : Fin N, D i k := by
    rw [Matrix.mul_apply]
    have hsub : ∀ x : Fin N, D i x * (1 - ((N : ℝ) - 1)⁻¹ • onesMatrix N) x i =
        D i x * (1 : Matrix (Fin N) (Fin N) ℝ) x i - ((N : ℝ) - 1)⁻¹ * D i x := by
      intro x
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, onesMatrix_apply, mul_one]
      ring
    simp_rw [hsub, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have h1 : ∑ x : Fin N, D i x * (1 : Matrix (Fin N) (Fin N) ℝ) x i = 0 := by
      rw [Finset.sum_eq_single i]
      · simp [hDii]
      · intro b _ hbi
        simp [Matrix.one_apply_ne hbi]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    rw [h1]
    ring
  have hval : (((N : ℝ) - 1)⁻¹ • (onesMatrix N - 1) -
      τ⁻¹ • (D * (1 - ((N : ℝ) - 1)⁻¹ • onesMatrix N))) i i =
      τ⁻¹ * ((N : ℝ) - 1)⁻¹ * ∑ k : Fin N, D i k := by
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, onesMatrix_apply,
      Matrix.one_apply_eq, sub_self, mul_zero, zero_sub, hprod]
    ring
  rw [hval]
  positivity

/-- Concrete `N = 3, τ = 1` counterexample on a nonzero zero-diagonal nonnegative squared distance
matrix `D` showing that the unmasked ReLU matrix formula fails `IsZeroDiagNonneg`. -/
theorem not_isZeroDiagNonneg_reluRightStochUnmasked_counterexample :
    let D := pairwiseSqDistMatrix (!![(0 : ℝ); 1; 2] : Matrix (Fin 3) (Fin 1) ℝ)
    IsZeroDiagNonneg D ∧ D ≠ 0 ∧
      ¬ IsZeroDiagNonneg (Matrix.of fun i j : Fin 3 ↦
        max 0 ((((3 : ℝ) - 1)⁻¹ • (onesMatrix 3 - 1) -
          (1 : ℝ)⁻¹ • (D * (1 - ((3 : ℝ) - 1)⁻¹ • onesMatrix 3))) i j)) := by
  dsimp only
  set Z : Matrix (Fin 3) (Fin 1) ℝ := !![0; 1; 2]
  set D := pairwiseSqDistMatrix Z
  have hD0 : IsZeroDiagNonneg D := by
    rw [isZeroDiagNonneg_iff]
    refine ⟨pairwiseSqDistMatrix_self Z, fun i j ↦ ?_⟩
    simp only [D, pairwiseSqDistMatrix_apply]
    exact Finset.sum_nonneg fun k _ ↦ sq_nonneg _
  have hD01 : D 0 1 = 1 := by simp [D, Z, pairwiseSqDistMatrix_apply]
  have hD_ne : D ≠ 0 := by
    intro h0
    have : D 0 1 = 0 := by rw [h0]; rfl
    linarith
  refine ⟨hD0, hD_ne, fun hU ↦ ?_⟩
  rw [isZeroDiagNonneg_iff] at hU
  have hrow : 0 < ∑ k : Fin 3, D 0 k := by
    have hnonneg : ∀ k ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ D 0 k :=
      fun k _ ↦ (isZeroDiagNonneg_iff D |>.mp hD0).2 0 k
    have hle := Finset.single_le_sum hnonneg (Finset.mem_univ (1 : Fin 3))
    linarith
  have hpos := reluRightStochUnmasked_diag_pos_of_row_pos (by decide : 2 ≤ 3) zero_lt_one
    (pairwiseSqDistMatrix_self Z 0) hrow
  linarith [hU.1 0]

end Papers.arxiv_2205_11508
