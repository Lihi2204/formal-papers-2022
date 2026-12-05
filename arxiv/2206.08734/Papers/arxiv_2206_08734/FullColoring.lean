module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Afonso S. Bandeira, Antoine Maillard, Nikita
   Zhivotovskiy, "A remark on Kashin's discrepancy argument and partial coloring in the Komlós
   conjecture", arXiv:2206.08734, https://arxiv.org/abs/2206.08734. Original paper copyright (c)
   2022 Afonso S. Bandeira, Antoine Maillard, Nikita Zhivotovskiy (retained under CC BY 4.0),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (Section 5, https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_08734.KashinPartial

import PaperLib.Combinatorics.Discrepancy.SubgaussianBalancing
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Kashin's Full Coloring Argument

This module formalizes Kashin's full $\pm 1$ coloring bound for vectors in the $\ell_\infty$ unit
ball from Afonso S. Bandeira, Antoine Maillard, and Nikita Zhivotovskiy, *A remark on Kashin's
discrepancy argument and partial coloring in the Komlós conjecture* (`arXiv:2206.08734`),
combining iterated applications of Kashin's partial coloring theorem with a final Rademacher
sub-Gaussian tail and union bound step.

Given $n \ge 3$ and vectors $x_1, \dots, x_n \in \mathbb{R}^n$ with $\|x_i\|_\infty \le 1$, each
partial coloring stage restricts to the currently uncolored coordinate subset $S \subseteq
\mathrm{Fin}\,n$, rescales by $|S|^{-1/2}$, and colors at least $|S|/6$ coordinates while adding
at most $c \sqrt{n}$ to the discrepancy. After $s = \lceil \log \log n / \log(6/5) \rceil$ stages,
at most $n (5/6)^s \le n / \log n$ coordinates remain uncolored; completing them via an independent
product Rademacher vector adds at most $2 \sqrt{n}$ discrepancy with positive probability, yielding
a full sign vector $\varepsilon \in \{-1, 1\}^n$ with discrepancy $O(\sqrt{n} \log \log n)$.

## Main declarations

- `Papers.arxiv_2206_08734.exists_partial_coloring_step_linfty`: single partial-coloring step
  restricted to a nonempty coordinate subset $S \subseteq \mathrm{Fin}\,n$ for
  $\ell_\infty$-bounded vectors.
- `Papers.arxiv_2206_08734.exists_iterated_partial_coloring_linfty`: $s$-step iterated partial
  coloring leaving at most $(5/6)^s n$ zero coordinates with discrepancy at most $c s \sqrt{n}$.
- `Papers.arxiv_2206_08734.exists_signVector_linfty_hoeffding`: Rademacher Hoeffding and
  union-bound completion on a coordinate subset of size at most $n / \log n$.
- `Papers.arxiv_2206_08734.kashinFullConst`, `Papers.arxiv_2206_08734.kashinFullConst_def`,
  `Papers.arxiv_2206_08734.kashinFullConst_pos`: explicit absolute constant for the full coloring
  bound.
- `Papers.arxiv_2206_08734.kashin_full_coloring_explicit`,
  `Papers.arxiv_2206_08734.kashin_full_coloring`: Kashin's full coloring theorem with explicit
  constant and existential constant $c > 0$.
- `Papers.arxiv_2206_08734.kashinFullWitnessVecsFin3`,
  `Papers.arxiv_2206_08734.kashinFullWitnessVecsFin3_def`,
  `Papers.arxiv_2206_08734.kashinFullWitnessVecsFin3_apply`,
  `Papers.arxiv_2206_08734.kashin_full_coloring_witness_fin3`: concrete non-degenerate
  $3 \times 3$ intended-domain witness.

## Source correspondence

Corresponds to `main.tex` (lines 96–122):
- Full coloring statement (lines 96–100):
  `Papers.arxiv_2206_08734.kashin_full_coloring_explicit`,
  `Papers.arxiv_2206_08734.kashin_full_coloring`.
- Recursive partial coloring on uncolored coordinates (lines 101–109):
  `Papers.arxiv_2206_08734.exists_partial_coloring_step_linfty`,
  `Papers.arxiv_2206_08734.exists_iterated_partial_coloring_linfty`.
- Random Rademacher Hoeffding and union-bound completion (lines 110–121):
  `Papers.arxiv_2206_08734.exists_signVector_linfty_hoeffding`.
-/

public section

namespace Papers.arxiv_2206_08734

/-! ### Section 1: Partial Coloring Steps on Coordinate Subsets -/

section PartialSteps

/-- Single partial-coloring step on a nonempty coordinate subset $S \subseteq \mathrm{Fin}\,n$:
given $x_1, \dots, x_n \in \mathbb{R}^n$ with $\|x_i\|_\infty \le 1$, there exists a partial sign
vector $\varepsilon \in \{-1, 0, 1\}^n$ supported on $S$ leaving at most $(5/6)|S|$ zero
coordinates in $S$ and satisfying $|\langle \varepsilon, x_i \rangle| \le c \sqrt{n}$ for all $i$,
where $c$ is `Papers.arxiv_2206_08734.kashinConst`. -/
theorem exists_partial_coloring_step_linfty {n : ℕ} {S : Finset (Fin n)} (hS : S.Nonempty)
    (x : Fin n → Fin n → ℝ) (hx : ∀ i : Fin n, ‖x i‖ ≤ 1) :
    ∃ ε : Fin n → ℝ, Discrepancy.IsPartialSignVector ε ∧
      (∀ j : Fin n, j ∉ S → ε j = 0) ∧
      ((S.filter fun j ↦ ε j = 0).card : ℝ) ≤ (5 / 6 : ℝ) * (S.card : ℝ) ∧
      ∀ i : Fin n, |∑ j : Fin n, ε j * x i j| ≤ kashinConst * Real.sqrt (n : ℝ) := by
  classical
  let e : S ≃ Fin S.card := (Fintype.equivFin S).trans (finCongr (Fintype.card_coe S))
  have hS_pos : 1 ≤ S.card := hS.card_pos
  have hS_pos_r : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS_pos
  let y : Fin n → Fin S.card → ℝ := fun i k ↦ x i (e.symm k).1 / Real.sqrt (S.card : ℝ)
  have hy_norm : ∀ i : Fin n, ‖WithLp.toLp 2 (y i)‖ ^ 2 ≤ 1 := by
    intro i
    rw [PiLp.norm_sq_eq_of_L2]
    have hterm : ∀ k : Fin S.card, ‖y i k‖ ^ 2 ≤ 1 / (S.card : ℝ) := by
      intro k
      have hk_abs : |x i (e.symm k).1| ≤ 1 := by
        simpa only [Real.norm_eq_abs] using (norm_le_pi_norm (x i) (e.symm k).1).trans (hx i)
      have hk_sq : (x i (e.symm k).1) ^ 2 ≤ 1 := by
        rw [← sq_abs]
        nlinarith [abs_nonneg (x i (e.symm k).1)]
      rw [Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt hS_pos_r.le]
      exact div_le_div_of_nonneg_right hk_sq hS_pos_r.le
    calc
      ∑ k : Fin S.card, ‖y i k‖ ^ 2
        ≤ ∑ _k : Fin S.card, (1 / (S.card : ℝ)) := Finset.sum_le_sum fun k _ ↦ hterm k
      _ = (S.card : ℝ) * (1 / (S.card : ℝ)) := by simp
      _ = 1 := mul_one_div_cancel hS_pos_r.ne'
  have hy_sum : ∑ i : Fin n, ‖WithLp.toLp 2 (y i)‖ ^ 2 ≤ (n : ℝ) := by
    calc
      ∑ i : Fin n, ‖WithLp.toLp 2 (y i)‖ ^ 2 ≤ ∑ _i : Fin n, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ ↦ hy_norm i
      _ = (n : ℝ) := by simp
  obtain ⟨ε₀, hε₀, hL1, hdisc⟩ :=
    kashin_partial_coloring_explicit (n := S.card) (m := n) hS_pos y hy_sum
  let ε : Fin n → ℝ := fun j ↦ if hj : j ∈ S then ε₀ (e ⟨j, hj⟩) else 0
  refine ⟨ε, ?_, ?_, ?_, ?_⟩
  · rw [Discrepancy.isPartialSignVector_iff]
    intro j
    dsimp only [ε]
    split_ifs with hj
    · exact Discrepancy.isPartialSignVector_iff.mp hε₀ (e ⟨j, hj⟩)
    · exact Or.inr (Or.inl rfl)
  · intro j hj
    dsimp only [ε]
    exact dite_eq_right hj
  · have hε_partial : Discrepancy.IsPartialSignVector ε := by
      rw [Discrepancy.isPartialSignVector_iff]
      intro j
      dsimp only [ε]
      split_ifs with hj
      · exact Discrepancy.isPartialSignVector_iff.mp hε₀ (e ⟨j, hj⟩)
      · exact Or.inr (Or.inl rfl)
    have hsum_abs : ∑ j ∈ S, |ε j| = ∑ k : Fin S.card, |ε₀ k| := by
      rw [← Finset.sum_coe_sort S fun j ↦ |ε j|]
      exact Fintype.sum_equiv e (fun j : S ↦ |ε j.1|) (fun k : Fin S.card ↦ |ε₀ k|)
        fun j ↦ by simp [ε, j.2]
    have hnz_eq : ((S.filter fun j ↦ ε j ≠ 0).card : ℝ) = ∑ j ∈ S, |ε j| :=
      (hε_partial.sum_abs_eq_card_filter S).symm
    have hpart : (S.filter fun j ↦ ε j = 0).card + (S.filter fun j ↦ ε j ≠ 0).card = S.card :=
      Finset.card_filter_add_card_filter_not _
    have hpart_r :
        ((S.filter fun j ↦ ε j = 0).card : ℝ) + ((S.filter fun j ↦ ε j ≠ 0).card : ℝ) =
          (S.card : ℝ) := by
      exact_mod_cast hpart
    linarith [hL1, hsum_abs, hnz_eq, hpart_r]
  · intro i
    have hsum_eq :
        ∑ j : Fin n, ε j * x i j = Real.sqrt (S.card : ℝ) * ∑ k : Fin S.card, ε₀ k * y i k := by
      have hsub : ∑ j : Fin n, ε j * x i j = ∑ j ∈ S, ε j * x i j := by
        refine (Finset.sum_subset (Finset.subset_univ S) fun j _ hj ↦ ?_).symm
        simp [ε, hj]
      rw [hsub, ← Finset.sum_coe_sort S fun j ↦ ε j * x i j, Finset.mul_sum]
      refine Fintype.sum_equiv e (fun j : S ↦ ε j.1 * x i j.1)
        (fun k : Fin S.card ↦ Real.sqrt (S.card : ℝ) * (ε₀ k * y i k)) fun j ↦ ?_
      have hmul : Real.sqrt (S.card : ℝ) * y i (e j) = x i j.1 := by
        dsimp only [y]
        rw [e.symm_apply_apply]
        exact mul_div_cancel₀ _ (Real.sqrt_ne_zero'.mpr hS_pos_r)
      rw [show ε j.1 = ε₀ (e j) by simp [ε, j.2]]
      calc
        ε₀ (e j) * x i j.1 = ε₀ (e j) * (Real.sqrt (S.card : ℝ) * y i (e j)) := by rw [hmul]
        _ = Real.sqrt (S.card : ℝ) * (ε₀ (e j) * y i (e j)) := by ring
    rw [hsum_eq, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    calc
      Real.sqrt (S.card : ℝ) * |∑ k : Fin S.card, ε₀ k * y i k|
        ≤ Real.sqrt (S.card : ℝ) * (kashinConst * Real.sqrt ((n : ℝ) / (S.card : ℝ))) :=
          mul_le_mul_of_nonneg_left (hdisc i) (Real.sqrt_nonneg _)
      _ = kashinConst * (Real.sqrt (S.card : ℝ) * Real.sqrt ((n : ℝ) / (S.card : ℝ))) := by
          ring
      _ = kashinConst * Real.sqrt ((S.card : ℝ) * ((n : ℝ) / (S.card : ℝ))) := by
          rw [← Real.sqrt_mul hS_pos_r.le]
      _ = kashinConst * Real.sqrt (n : ℝ) := by
          rw [mul_div_cancel₀ _ hS_pos_r.ne']

/-- Iterated partial coloring in the $\ell_\infty$ unit ball: for every $s, n \in \mathbb{N}$ and
$x_1, \dots, x_n \in \mathbb{R}^n$ with $\|x_i\|_\infty \le 1$, there exists a partial sign vector
$\varepsilon \in \{-1, 0, 1\}^n$ with at most $(5/6)^s n$ zero coordinates and discrepancy at most
$c s \sqrt{n}$, where $c$ is `Papers.arxiv_2206_08734.kashinConst`. -/
theorem exists_iterated_partial_coloring_linfty (s n : ℕ) (x : Fin n → Fin n → ℝ)
    (hx : ∀ i : Fin n, ‖x i‖ ≤ 1) :
    ∃ ε : Fin n → ℝ, Discrepancy.IsPartialSignVector ε ∧
      ((Finset.univ.filter fun j ↦ ε j = 0).card : ℝ) ≤ (5 / 6 : ℝ) ^ s * (n : ℝ) ∧
      ∀ i : Fin n, |∑ j : Fin n, ε j * x i j| ≤ kashinConst * (s : ℝ) * Real.sqrt (n : ℝ) := by
  induction s with
  | zero =>
    refine ⟨0, Discrepancy.isPartialSignVector_zero (Fin n), ?_, fun i ↦ by simp⟩
    simp
  | succ s ih =>
    obtain ⟨ε₀, hε₀, hcard₀, hdisc₀⟩ := ih
    let S₀ : Finset (Fin n) := Finset.univ.filter fun j ↦ ε₀ j = 0
    have hcard₀' : (S₀.card : ℝ) ≤ (5 / 6 : ℝ) ^ s * (n : ℝ) := hcard₀
    by_cases hS₀ : S₀.Nonempty
    · obtain ⟨ε_step, hstep, hsupp, hcard_step, hdisc_step⟩ :=
        exists_partial_coloring_step_linfty hS₀ x hx
      refine ⟨ε₀ + ε_step, ?_, ?_, fun i ↦ ?_⟩
      · refine hε₀.add_of_disjoint_support hstep fun j ↦ ?_
        by_cases hj : j ∈ S₀
        · exact Or.inl (Finset.mem_filter.mp hj).2
        · exact Or.inr (hsupp j hj)
      · have hfilt :
            (Finset.univ.filter fun j ↦ (ε₀ + ε_step) j = 0) =
              S₀.filter fun j ↦ ε_step j = 0 := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply, S₀]
          constructor
          · intro hsum
            by_cases hj0 : ε₀ j = 0
            · exact ⟨hj0, by linarith⟩
            · have hstep0 : ε_step j = 0 := hsupp j (by simp [S₀, hj0])
              exact False.elim (hj0 (by linarith))
          · rintro ⟨h1, h2⟩
            linarith
        rw [hfilt]
        calc
          ((S₀.filter fun j ↦ ε_step j = 0).card : ℝ) ≤ (5 / 6 : ℝ) * (S₀.card : ℝ) := hcard_step
          _ ≤ (5 / 6 : ℝ) * ((5 / 6 : ℝ) ^ s * (n : ℝ)) := by gcongr
          _ = (5 / 6 : ℝ) ^ (s + 1) * (n : ℝ) := by rw [pow_succ']; ring
      · have hsum :
            ∑ j : Fin n, (ε₀ + ε_step) j * x i j =
              (∑ j : Fin n, ε₀ j * x i j) + ∑ j : Fin n, ε_step j * x i j := by
          simp [Pi.add_apply, add_mul, Finset.sum_add_distrib]
        rw [hsum]
        calc
          |(∑ j : Fin n, ε₀ j * x i j) + ∑ j : Fin n, ε_step j * x i j|
            ≤ |∑ j : Fin n, ε₀ j * x i j| + |∑ j : Fin n, ε_step j * x i j| :=
              abs_add_le _ _
          _ ≤ kashinConst * (s : ℝ) * Real.sqrt (n : ℝ) + kashinConst * Real.sqrt (n : ℝ) :=
              add_le_add (hdisc₀ i) (hdisc_step i)
          _ = kashinConst * ((s + 1 : ℕ) : ℝ) * Real.sqrt (n : ℝ) := by
              push_cast
              ring
    · rw [Finset.not_nonempty_iff_eq_empty] at hS₀
      refine ⟨ε₀, hε₀, ?_, fun i ↦ ?_⟩
      · have hcard0 : (Finset.univ.filter fun j ↦ ε₀ j = 0).card = 0 := by
          simpa [S₀] using congrArg Finset.card hS₀
        rw [hcard0, Nat.cast_zero]
        positivity
      · have hk_nonneg : 0 ≤ kashinConst := by linarith [kashinConst_eq]
        have hs_le : (s : ℝ) ≤ ((s + 1 : ℕ) : ℝ) := by push_cast; linarith
        calc
          |∑ j : Fin n, ε₀ j * x i j| ≤ kashinConst * (s : ℝ) * Real.sqrt (n : ℝ) := hdisc₀ i
          _ ≤ kashinConst * ((s + 1 : ℕ) : ℝ) * Real.sqrt (n : ℝ) := by gcongr

end PartialSteps

/-! ### Section 2: Rademacher Hoeffding and Union-Bound Completion -/

section RademacherCompletion

private lemma one_lt_log_three : (1 : ℝ) < Real.log 3 :=
  (Real.lt_log_iff_exp_lt (by norm_num)).mpr Real.exp_one_lt_three

private lemma one_lt_log_natCast {n : ℕ} (hn : 3 ≤ n) : (1 : ℝ) < Real.log (n : ℝ) :=
  one_lt_log_three.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hn))

/-- Final Rademacher Hoeffding and union-bound step: for $n \ge 3$, any coordinate subset
$S \subseteq \mathrm{Fin}\,n$ of size $|S| \le n / \log n$, and vectors
$x_1, \dots, x_n \in \mathbb{R}^n$ with $\|x_i\|_\infty \le 1$, there exists a sign vector
$\omega \in \{-1, 1\}^S$ satisfying $|\sum_{j \in S} \omega_j x_{i, j}| \le 2 \sqrt{n}$ for all
$i \in \mathrm{Fin}\,n$. -/
theorem exists_signVector_linfty_hoeffding {n : ℕ} (hn : 3 ≤ n) (S : Finset (Fin n))
    (hS : (S.card : ℝ) ≤ (n : ℝ) / Real.log (n : ℝ))
    (x : Fin n → Fin n → ℝ) (hx : ∀ i : Fin n, ‖x i‖ ≤ 1) :
    ∃ ω : S → ℝ, Discrepancy.IsSignVector ω ∧
      ∀ i : Fin n, |∑ j : S, ω j * x i j.1| ≤ 2 * Real.sqrt (n : ℝ) := by
  let μ : MeasureTheory.Measure (S → ℝ) := Discrepancy.rademacherPi S
  let t : ℝ := 2 * Real.sqrt (n : ℝ)
  have ht_nonneg : 0 ≤ t := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (n : ℝ) := zero_lt_one.trans (one_lt_log_natCast hn)
  let B : Fin n → Set (S → ℝ) := fun i ↦ {ω | t < |∑ j : S, ω j * x i j.1|}
  have hBi : ∀ i : Fin n, μ.real (B i) ≤ 2 / (n : ℝ) ^ 2 := by
    intro i
    let σ2 : ℝ := ∑ j : S, (x i j.1) ^ 2
    have hσ2_nonneg : 0 ≤ σ2 := Finset.sum_nonneg fun j _ ↦ sq_nonneg (x i j.1)
    rcases hσ2_nonneg.eq_or_lt with hσ0 | hσ_pos
    · have hx0 : ∀ j : S, x i j.1 = 0 := fun j ↦
        sq_eq_zero_iff.mp
          ((Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg (x i k.1)).mp hσ0.symm j
            (Finset.mem_univ j))
      have hempty : B i = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun ω hω ↦ ?_
        have hsum0 : ∑ j : S, ω j * x i j.1 = 0 :=
          Finset.sum_eq_zero fun j _ ↦ by rw [hx0 j, mul_zero]
        rw [Set.mem_ofPred_eq, hsum0, abs_zero] at hω
        exact hω.not_ge ht_nonneg
      rw [hempty, MeasureTheory.measureReal_empty]
      positivity
    · have hσ2_le : σ2 ≤ (n : ℝ) / Real.log (n : ℝ) := by
        have hterm : ∀ j : S, (x i j.1) ^ 2 ≤ 1 := fun j ↦ by
          have habs : |x i j.1| ≤ 1 := by
            simpa only [Real.norm_eq_abs] using (norm_le_pi_norm (x i) j.1).trans (hx i)
          rw [← sq_abs]
          nlinarith [abs_nonneg (x i j.1)]
        calc
          σ2 ≤ ∑ _j : S, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ hterm j
          _ = (Fintype.card S : ℝ) := by simp
          _ = (S.card : ℝ) := by rw [Fintype.card_coe]
          _ ≤ (n : ℝ) / Real.log (n : ℝ) := hS
      have hS_ne : S.Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty] at h
        have h0 : σ2 = 0 := Finset.sum_eq_zero fun j _ ↦ by
          have hj := j.2
          simp [h] at hj
        linarith
      let e : S ≃ Fin S.card := Fintype.equivFinOfCardEq (Fintype.card_coe S)
      let k : Fin S.card := ⟨S.card - 1, Nat.sub_lt hS_ne.card_pos one_pos⟩
      have hIic : Finset.Iic k = Finset.univ := by
        ext r
        simp only [Finset.mem_Iic, Finset.mem_univ, iff_true, Fin.le_def, k]
        omega
      let v : Fin S.card → Fin 1 → ℝ := fun r _ ↦ x i (e.symm r).1
      have hv_proxy : Discrepancy.prefixVarProxy v k 0 = σ2 := by
        rw [Discrepancy.prefixVarProxy_def, hIic]
        exact Fintype.sum_equiv e.symm (fun r ↦ (v r 0) ^ 2) (fun j ↦ (x i j.1) ^ 2)
          fun r ↦ by simp [v]
      have htail := Discrepancy.rademacherPi_real_abs_signedPrefixSum_gt_le
        (v := v) (k := k) (i := 0) (t := t) (hv_proxy.symm ▸ hσ_pos) ht_nonneg
      rw [hv_proxy] at htail
      let Φ : (S → ℝ) ≃ᵐ (Fin S.card → ℝ) :=
        MeasurableEquiv.piCongrLeft (fun _ : Fin S.card ↦ ℝ) e
      have hmp : MeasureTheory.MeasurePreserving Φ μ (Discrepancy.rademacherPi (Fin S.card)) :=
        Discrepancy.measurePreserving_rademacherPi_piCongrLeft e
      let A : Set (Fin S.card → ℝ) := {ε | t < |Discrepancy.signedPrefixSum v k 0 ε|}
      have hA_meas : MeasurableSet A := by
        have hcont :
            Continuous fun ε : Fin S.card → ℝ ↦ |Discrepancy.signedPrefixSum v k 0 ε| := by
          simp_rw [Discrepancy.signedPrefixSum_apply]
          fun_prop
        exact (isOpen_lt continuous_const hcont).measurableSet
      have hpre : Φ ⁻¹' A = B i := by
        ext ω
        simp only [Set.mem_preimage, A, B, Set.mem_ofPred_eq, Discrepancy.signedPrefixSum_apply,
          hIic]
        have hsum : ∑ r : Fin S.card, (Φ ω) r * v r 0 = ∑ j : S, ω j * x i j.1 := by
          refine Fintype.sum_equiv e.symm (fun r ↦ (Φ ω) r * v r 0) (fun j ↦ ω j * x i j.1)
            fun r ↦ ?_
          have hΦ : (Φ ω) r = ω (e.symm r) := by
            change (Equiv.piCongrLeft (fun _ : Fin S.card ↦ ℝ) e ω) r = ω (e.symm r)
            conv_lhs => rw [← e.apply_symm_apply r]
            exact Equiv.piCongrLeft_apply_apply (fun _ : Fin S.card ↦ ℝ) e ω (e.symm r)
          rw [hΦ]
        rw [hsum]
      have hμ_eq : μ.real (B i) = (Discrepancy.rademacherPi (Fin S.card)).real A := by
        rw [← hpre, MeasureTheory.measureReal_def, hmp.measure_preimage hA_meas.nullMeasurableSet,
          MeasureTheory.measureReal_def]
      have hexp_le : -t ^ 2 / (2 * σ2) ≤ -2 * Real.log (n : ℝ) := by
        have ht2 : t ^ 2 = 4 * (n : ℝ) := by
          dsimp only [t]
          rw [mul_pow, Real.sq_sqrt hn_pos.le]
          ring
        rw [ht2]
        have hmul : 2 * Real.log (n : ℝ) * σ2 ≤ 2 * (n : ℝ) := by
          calc
            2 * Real.log (n : ℝ) * σ2
              ≤ 2 * Real.log (n : ℝ) * ((n : ℝ) / Real.log (n : ℝ)) := by gcongr
            _ = 2 * (n : ℝ) := by field_simp [hlog_pos.ne']
        have hdiv : 2 * Real.log (n : ℝ) ≤ (4 * (n : ℝ)) / (2 * σ2) := by
          rw [le_div_iff₀ (by positivity)]
          linarith
        rw [neg_div]
        linarith
      have hexp_eq : Real.exp (-2 * Real.log (n : ℝ)) = 1 / (n : ℝ) ^ 2 := by
        rw [show (-2 * Real.log (n : ℝ)) = -(2 * Real.log (n : ℝ)) by ring, Real.exp_neg,
          show (2 * Real.log (n : ℝ)) = ((2 : ℕ) : ℝ) * Real.log (n : ℝ) by norm_num,
          ← Real.log_pow, Real.exp_log (pow_pos hn_pos 2), one_div]
      calc
        μ.real (B i) = (Discrepancy.rademacherPi (Fin S.card)).real A := hμ_eq
        _ ≤ 2 * Real.exp (-t ^ 2 / (2 * σ2)) := htail
        _ ≤ 2 * Real.exp (-2 * Real.log (n : ℝ)) := by gcongr
        _ = 2 / (n : ℝ) ^ 2 := by rw [hexp_eq]; ring
  let U : Set (S → ℝ) := ⋃ i : Fin n, B i
  let G : Set (S → ℝ) := {ω : S → ℝ | Discrepancy.IsSignVector ω}
  have hU_le : μ.real U ≤ 2 / (n : ℝ) := by
    calc
      μ.real U ≤ ∑ i : Fin n, μ.real (B i) := MeasureTheory.measureReal_iUnion_fintype_le B
      _ ≤ ∑ _i : Fin n, 2 / (n : ℝ) ^ 2 := Finset.sum_le_sum fun i _ ↦ hBi i
      _ = (n : ℝ) * (2 / (n : ℝ) ^ 2) := by simp
      _ = 2 / (n : ℝ) := by field_simp [hn_pos.ne']
  have hU_lt : μ.real U < 1 := by
    have hn3 : (2 : ℝ) < (n : ℝ) := by
      have : 2 < n := by omega
      exact_mod_cast this
    exact hU_le.trans_lt ((div_lt_one hn_pos).mpr hn3)
  have hcov : G ⊆ (G \ U) ∪ U := fun ω hω ↦ by
    by_cases hωU : ω ∈ U
    · exact Or.inr hωU
    · exact Or.inl ⟨hω, hωU⟩
  have hG1 : 1 ≤ μ.real (G \ U) + μ.real U := by
    calc
      (1 : ℝ) = μ.real G := (Discrepancy.rademacherPi_real_isSignVector S).symm
      _ ≤ μ.real ((G \ U) ∪ U) := MeasureTheory.measureReal_mono hcov
      _ ≤ μ.real (G \ U) + μ.real U := MeasureTheory.measureReal_union_le (G \ U) U
  have hGU_pos : 0 < μ.real (G \ U) := by linarith
  obtain ⟨ω, hωG, hωU⟩ := MeasureTheory.nonempty_of_measureReal_ne_zero hGU_pos.ne'
  refine ⟨ω, hωG, fun i ↦ le_of_not_gt fun hgt ↦ hωU ?_⟩
  exact Set.mem_iUnion.mpr ⟨i, by simpa only [B, Set.mem_ofPred_eq] using hgt⟩

end RademacherCompletion

/-! ### Section 3: Kashin's Full Coloring Theorem and Non-Degenerate Witness -/

section MainCorollary

/-- Explicit absolute constant for Kashin's full coloring bound:
$c_{\mathrm{full}} = c \bigl(1/\log(6/5) + 1/\log\log 3\bigr) + 2/\log\log 3$,
where $c$ is `Papers.arxiv_2206_08734.kashinConst`. -/
noncomputable def kashinFullConst : ℝ :=
  kashinConst * (1 / Real.log (6 / 5) + 1 / Real.log (Real.log 3)) + 2 / Real.log (Real.log 3)

/-- Definitional unfolding of `Papers.arxiv_2206_08734.kashinFullConst`. -/
theorem kashinFullConst_def :
    kashinFullConst =
      kashinConst * (1 / Real.log (6 / 5) + 1 / Real.log (Real.log 3)) +
        2 / Real.log (Real.log 3) :=
  (rfl)

/-- Positivity of `Papers.arxiv_2206_08734.kashinFullConst`. -/
theorem kashinFullConst_pos : 0 < kashinFullConst := by
  have hk : 0 < kashinConst := by linarith [kashinConst_eq]
  have h65 : 0 < Real.log (6 / 5 : ℝ) := Real.log_pos (by norm_num)
  have hll3 : 0 < Real.log (Real.log 3) := Real.log_pos one_lt_log_three
  rw [kashinFullConst_def]
  positivity

/-- **Kashin's full coloring theorem** (explicit constant
`Papers.arxiv_2206_08734.kashinFullConst`): for all $n \ge 3$ and vectors
$x_1, \dots, x_n \in \mathbb{R}^n$ with $\|x_i\|_\infty \le 1$, there exists a full sign vector
$\varepsilon \in \{-1, 1\}^n$ such that
$\max_{i} |\langle \varepsilon, x_i \rangle| \le c_{\mathrm{full}} \sqrt{n} \log \log n$. -/
theorem kashin_full_coloring_explicit {n : ℕ} (hn : 3 ≤ n) (x : Fin n → Fin n → ℝ)
    (hx : ∀ i : Fin n, ‖x i‖ ≤ 1) :
    ∃ ε : Fin n → ℝ, Discrepancy.IsSignVector ε ∧
      ∀ i : Fin n, |∑ j : Fin n, ε j * x i j| ≤
        kashinFullConst * Real.sqrt (n : ℝ) * Real.log (Real.log (n : ℝ)) := by
  have hlog_gt1 : (1 : ℝ) < Real.log (n : ℝ) := one_lt_log_natCast hn
  have hlog_pos : 0 < Real.log (n : ℝ) := zero_lt_one.trans hlog_gt1
  have h65_pos : 0 < Real.log (6 / 5 : ℝ) := Real.log_pos (by norm_num)
  have hll3_pos : 0 < Real.log (Real.log 3) := Real.log_pos one_lt_log_three
  have hlln_ge : Real.log (Real.log 3) ≤ Real.log (Real.log (n : ℝ)) :=
    Real.log_le_log (zero_lt_one.trans one_lt_log_three)
      (Real.log_le_log (by norm_num) (by exact_mod_cast hn))
  have hlln_pos : 0 < Real.log (Real.log (n : ℝ)) := hll3_pos.trans_le hlln_ge
  let r : ℝ := Real.log (Real.log (n : ℝ)) / Real.log (6 / 5)
  let s : ℕ := Nat.ceil r
  have hr_nonneg : 0 ≤ r := div_nonneg hlln_pos.le h65_pos.le
  have hs_ge : r ≤ (s : ℝ) := Nat.le_ceil r
  have hs_lt : (s : ℝ) < r + 1 := Nat.ceil_lt_add_one hr_nonneg
  have hpow_le : (5 / 6 : ℝ) ^ s ≤ 1 / Real.log (n : ℝ) := by
    have hlog_le : Real.log (Real.log (n : ℝ)) ≤ (s : ℝ) * Real.log (6 / 5) :=
      (div_le_iff₀ h65_pos).mp hs_ge
    have hexp_le : Real.log (n : ℝ) ≤ (6 / 5 : ℝ) ^ s := by
      calc
        Real.log (n : ℝ) = Real.exp (Real.log (Real.log (n : ℝ))) := (Real.exp_log hlog_pos).symm
        _ ≤ Real.exp ((s : ℝ) * Real.log (6 / 5)) := Real.exp_le_exp.mpr hlog_le
        _ = Real.exp (Real.log ((6 / 5 : ℝ) ^ s)) := by rw [Real.log_pow]
        _ = (6 / 5 : ℝ) ^ s := Real.exp_log (by positivity)
    calc
      (5 / 6 : ℝ) ^ s = 1 / (6 / 5 : ℝ) ^ s := by
        rw [show (5 / 6 : ℝ) = (6 / 5 : ℝ)⁻¹ by norm_num, inv_pow, one_div]
      _ ≤ 1 / Real.log (n : ℝ) := one_div_le_one_div_of_le hlog_pos hexp_le
  obtain ⟨ε₀, hε₀, hcard₀, hdisc₀⟩ := exists_iterated_partial_coloring_linfty s n x hx
  let S : Finset (Fin n) := Finset.univ.filter fun j ↦ ε₀ j = 0
  have hS_card : (S.card : ℝ) ≤ (n : ℝ) / Real.log (n : ℝ) := by
    calc
      (S.card : ℝ) ≤ (5 / 6 : ℝ) ^ s * (n : ℝ) := hcard₀
      _ ≤ (1 / Real.log (n : ℝ)) * (n : ℝ) := by gcongr
      _ = (n : ℝ) / Real.log (n : ℝ) := by rw [one_div_mul_eq_div]
  obtain ⟨ω, hω, hdisc_ω⟩ := exists_signVector_linfty_hoeffding hn S hS_card x hx
  let ε_tail : Fin n → ℝ := fun j ↦ if hj : j ∈ S then ω ⟨j, hj⟩ else 0
  let ε : Fin n → ℝ := ε₀ + ε_tail
  refine ⟨ε, ?_, fun i ↦ ?_⟩
  · rw [Discrepancy.isSignVector_iff]
    intro j
    dsimp only [ε, Pi.add_apply, ε_tail]
    by_cases hj : j ∈ S
    · have hj0 : ε₀ j = 0 := (Finset.mem_filter.mp hj).2
      rw [hj0, dite_eq_left hj, zero_add]
      exact Discrepancy.isSignVector_iff.mp hω ⟨j, hj⟩
    · have hjne : ε₀ j ≠ 0 := by simpa [S] using hj
      rw [dite_eq_right hj, add_zero]
      rcases Discrepancy.isPartialSignVector_iff.mp hε₀ j with h1 | h0 | hm1
      · exact Or.inl h1
      · exact absurd h0 hjne
      · exact Or.inr hm1
  · have htail_sum : ∑ j : Fin n, ε_tail j * x i j = ∑ j : S, ω j * x i j.1 := by
      have hsub : ∑ j : Fin n, ε_tail j * x i j = ∑ j ∈ S, ε_tail j * x i j := by
        refine (Finset.sum_subset (Finset.subset_univ S) fun j _ hj ↦ ?_).symm
        simp [ε_tail, hj]
      rw [hsub, ← Finset.sum_coe_sort S fun j ↦ ε_tail j * x i j]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [ε_tail, j.2]
    have hsplit :
        ∑ j : Fin n, ε j * x i j =
          (∑ j : Fin n, ε₀ j * x i j) + ∑ j : S, ω j * x i j.1 := by
      rw [← htail_sum]
      simp [ε, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    have hk_nonneg : 0 ≤ kashinConst := by linarith [kashinConst_eq]
    have h1_le : (1 : ℝ) ≤ Real.log (Real.log (n : ℝ)) / Real.log (Real.log 3) :=
      (one_le_div hll3_pos).mpr hlln_ge
    have hs_bound :
        (s : ℝ) ≤
          (1 / Real.log (6 / 5) + 1 / Real.log (Real.log 3)) * Real.log (Real.log (n : ℝ)) := by
      calc
        (s : ℝ) ≤ r + 1 := hs_lt.le
        _ ≤ Real.log (Real.log (n : ℝ)) / Real.log (6 / 5) +
              Real.log (Real.log (n : ℝ)) / Real.log (Real.log 3) := by linarith
        _ = (1 / Real.log (6 / 5) + 1 / Real.log (Real.log 3)) * Real.log (Real.log (n : ℝ)) := by
            ring
    have h2_bound : (2 : ℝ) ≤ (2 / Real.log (Real.log 3)) * Real.log (Real.log (n : ℝ)) := by
      calc
        (2 : ℝ) ≤ 2 * (Real.log (Real.log (n : ℝ)) / Real.log (Real.log 3)) := by linarith
        _ = (2 / Real.log (Real.log 3)) * Real.log (Real.log (n : ℝ)) := by ring
    rw [hsplit]
    calc
      |(∑ j : Fin n, ε₀ j * x i j) + ∑ j : S, ω j * x i j.1|
        ≤ |∑ j : Fin n, ε₀ j * x i j| + |∑ j : S, ω j * x i j.1| := abs_add_le _ _
      _ ≤ kashinConst * (s : ℝ) * Real.sqrt (n : ℝ) + 2 * Real.sqrt (n : ℝ) :=
          add_le_add (hdisc₀ i) (hdisc_ω i)
      _ ≤ kashinConst *
            ((1 / Real.log (6 / 5) + 1 / Real.log (Real.log 3)) * Real.log (Real.log (n : ℝ))) *
            Real.sqrt (n : ℝ) +
            ((2 / Real.log (Real.log 3)) * Real.log (Real.log (n : ℝ))) * Real.sqrt (n : ℝ) := by
          gcongr
      _ = kashinFullConst * Real.sqrt (n : ℝ) * Real.log (Real.log (n : ℝ)) := by
          rw [kashinFullConst_def]
          ring

/-- **Kashin's full coloring theorem** (Bandeira--Maillard--Zhivotovskiy, `arXiv:2206.08734`;
originally B. Kashin (1987; English transl., *Proc. Steklov Inst. Math.* 180 (1989))): there
exists an absolute constant $c > 0$ such that for every $n \ge 3$ and vectors
$x_1, \dots, x_n \in \mathbb{R}^n$ with $\|x_i\|_\infty \le 1$, there exists
$\varepsilon \in \{-1, 1\}^n$ satisfying
$\max_i |\langle \varepsilon, x_i \rangle| \le c \sqrt{n} \log \log n$. -/
theorem kashin_full_coloring :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ), 3 ≤ n → ∀ x : Fin n → Fin n → ℝ,
      (∀ i : Fin n, ‖x i‖ ≤ 1) →
      ∃ ε : Fin n → ℝ, Discrepancy.IsSignVector ε ∧
        ∀ i : Fin n, |∑ j : Fin n, ε j * x i j| ≤
          c * Real.sqrt (n : ℝ) * Real.log (Real.log (n : ℝ)) :=
  ⟨kashinFullConst, kashinFullConst_pos, fun _ hn x hx ↦
    kashin_full_coloring_explicit hn x hx⟩

/-- Non-degenerate $3 \times 3$ matrix with entries $-1$ on the diagonal and $1$ off the diagonal,
whose rows are linearly independent vectors on the $\ell_\infty$ unit sphere in $\mathbb{R}^3$. -/
def kashinFullWitnessVecsFin3 (i j : Fin 3) : ℝ :=
  if i = j then -1 else 1

/-- Definitional unfolding of `Papers.arxiv_2206_08734.kashinFullWitnessVecsFin3`. -/
theorem kashinFullWitnessVecsFin3_def (i j : Fin 3) :
    kashinFullWitnessVecsFin3 i j = if i = j then -1 else 1 :=
  (rfl)

/-- Entry evaluation of `Papers.arxiv_2206_08734.kashinFullWitnessVecsFin3`. -/
@[simp, grind =]
theorem kashinFullWitnessVecsFin3_apply (i j : Fin 3) :
    kashinFullWitnessVecsFin3 i j = if i = j then -1 else 1 :=
  (rfl)

/-- Intended-domain non-vacuity witness for
`Papers.arxiv_2206_08734.kashin_full_coloring_explicit` at $n = 3$ on the linearly independent
family `Papers.arxiv_2206_08734.kashinFullWitnessVecsFin3`. -/
theorem kashin_full_coloring_witness_fin3 :
    LinearIndependent ℝ kashinFullWitnessVecsFin3 ∧
      (∀ i : Fin 3, ‖kashinFullWitnessVecsFin3 i‖ = 1) ∧
      ∃ ε : Fin 3 → ℝ, Discrepancy.IsSignVector ε ∧
        ∀ i : Fin 3, |∑ j : Fin 3, ε j * kashinFullWitnessVecsFin3 i j| ≤
          kashinFullConst * Real.sqrt (3 : ℝ) * Real.log (Real.log (3 : ℝ)) := by
  have hli : LinearIndependent ℝ kashinFullWitnessVecsFin3 := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hcoord : ∀ j : Fin 3, ∑ i : Fin 3, c i - 2 * c j = 0 := by
      intro j
      have hj := congrFun hc j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        kashinFullWitnessVecsFin3_apply] at hj
      have hterm : ∀ i : Fin 3,
          c i * (if i = j then (-1 : ℝ) else 1) = c i - (if i = j then 2 * c i else 0) := by
        intro i
        by_cases hij : i = j
        · simp [hij]; ring
        · simp [hij]
      simp_rw [hterm, Finset.sum_sub_distrib] at hj
      simpa using hj
    have hsum0 : ∑ i : Fin 3, c i = 0 := by
      have hsum_j : ∑ j : Fin 3, (∑ i : Fin 3, c i - 2 * c j) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ hcoord j
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.mul_sum] at hsum_j
      norm_num at hsum_j
      linarith
    intro j
    have hj := hcoord j
    rw [hsum0, zero_sub, neg_eq_zero] at hj
    linarith
  have hnorm : ∀ i : Fin 3, ‖kashinFullWitnessVecsFin3 i‖ = 1 := by
    intro i
    refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j ↦ ?_) ?_
    · rw [Real.norm_eq_abs, kashinFullWitnessVecsFin3_apply]
      split_ifs <;> norm_num
    · by_cases hi0 : i = 0 <;>
        simpa [Real.norm_eq_abs, kashinFullWitnessVecsFin3_apply, hi0] using
          norm_le_pi_norm (kashinFullWitnessVecsFin3 i) 0
  obtain ⟨ε, hε, hdisc⟩ :=
    kashin_full_coloring_explicit (n := 3) (by norm_num) kashinFullWitnessVecsFin3
      fun i ↦ (hnorm i).le
  exact ⟨hli, hnorm, ε, hε, hdisc⟩

end MainCorollary

end Papers.arxiv_2206_08734
