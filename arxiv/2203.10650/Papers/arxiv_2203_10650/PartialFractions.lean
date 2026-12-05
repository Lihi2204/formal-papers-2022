module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhehui Liang, Sergei Treil, "A Dynamical
   System Approach to the Inverse Spectral Problem for Hankel Operators: A Model Case",
   arXiv:2203.10650 (v1), https://arxiv.org/abs/2203.10650. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_10650.SpectralProduct

import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.MetricSpace.HausdorffDistance
import TauCeti.Analysis.InnerProductSpace.Harmonic.Basic
import TauCeti.Analysis.PDE.Harnack.Planar

/-!
# Spectral Partial Fractions, Harnack Product Estimate, and Trivial-Kernel Series

Partial fraction expansion of the spectral infinite product $\Phi(z)$ with positive spectral
weights $a_n$, residue formula at $\lambda_n^2$, and the two trivial-kernel series equivalences for
the abstract Borg theorem via the planar Harnack inequality, following Sections 4.2.4 and 4.3 of
Zhehui Liang and Sergei Treil (`arXiv:2203.10650v1`), proved under standard Lean axioms.

## Source correspondence
* Section 4.2.4 (, , Lemma 4.7 ):
  `borgWeightPartial`, `borgWeight`, `borgPhiPartial_eq_one_sub_sum`, `borgWeightPartial_pos`,
  `one_sub_sum_borgWeightPartial_div_sq_lam`, `sum_borgWeightPartial_div_sq_lam_lt_one`,
  `borgWeightPartial_nonneg`, `monotone_borgWeightPartial`, `tendsto_borgWeightPartial`,
  `borgWeight_pos`, `summable_borgWeight_div_sq_lam`, `tsum_borgWeight_div_sq_lam_le_one`,
  `summable_borgWeight`, `borgPhi_eq_one_sub_tsum`, `hasSum_borgWeight_div`,
  `tendsto_sub_mul_one_sub_borgPhi`.
* Section 4.3 (, , Lemma 4.8
  ): `tendsto_sum_one_sub_div_atTop_iff_not_summable`,
  `tsum_borgWeight_div_sq_lam_eq_one_iff`, `tsum_borgWeight_div_sq_lam_eq_one_iff_not_summable`,
  `tendsto_sum_sq_mu_div_succ_sub_one_atTop_iff_not_summable`,
  `tendsto_inv_sq_lam_mul_tprod_atTop_iff`, `not_summable_borgWeight_div_pow_four_iff_tendsto`,
  `not_summable_borgWeight_div_pow_four_iff`, `tendsto_sum_borgWeight_div_pow_four_atTop_iff`.

## Formalization Notes
None.
-/

public section
noncomputable section
namespace Papers.arxiv_2203_10650
open Complex Filter InnerProductSpace Set
open scoped Topology

/-! ### Truncated and limiting spectral weights and rational partial fractions -/
/-- Truncated partial-fraction weight $a_n^N = (\lambda_n^2 - \mu_n^2) \prod_{k < N,\, k \ne n}
\frac{\lambda_n^2 - \mu_k^2}{\lambda_n^2 - \lambda_k^2}$ for $n < N$, and $0$ for $n \ge N$. -/
def borgWeightPartial (lam μ : ℕ → ℝ) (N n : ℕ) : ℝ :=
  if n < N then (lam n ^ 2 - μ n ^ 2) *
    ∏ k ∈ (Finset.range N).erase n, ((lam n ^ 2 - μ k ^ 2) / (lam n ^ 2 - lam k ^ 2)) else 0
theorem borgWeightPartial_def (lam μ : ℕ → ℝ) : borgWeightPartial lam μ = fun N n ↦ if n < N then
    (lam n ^ 2 - μ n ^ 2) * ∏ k ∈ (Finset.range N).erase n,
      ((lam n ^ 2 - μ k ^ 2) / (lam n ^ 2 - lam k ^ 2)) else 0 := by rfl
@[simp, grind =] theorem borgWeightPartial_apply (lam μ : ℕ → ℝ) (N n : ℕ) :
    borgWeightPartial lam μ N n = if n < N then (lam n ^ 2 - μ n ^ 2) *
      ∏ k ∈ (Finset.range N).erase n, ((lam n ^ 2 - μ k ^ 2) / (lam n ^ 2 - lam k ^ 2))
    else 0 := by rfl
/-- Limiting spectral weight $a_n = (\lambda_n^2 - \mu_n^2) \prod_{k \ne n}
\frac{\lambda_n^2 - \mu_k^2}{\lambda_n^2 - \lambda_k^2}$. -/
def borgWeight (lam μ : ℕ → ℝ) (n : ℕ) : ℝ := (lam n ^ 2 - μ n ^ 2) *
  ∏' k : ℕ, (if k = n then 1 else (lam n ^ 2 - μ k ^ 2) / (lam n ^ 2 - lam k ^ 2))
theorem borgWeight_def (lam μ : ℕ → ℝ) : borgWeight lam μ = fun n ↦ (lam n ^ 2 - μ n ^ 2) *
    ∏' k : ℕ, (if k = n then 1 else (lam n ^ 2 - μ k ^ 2) / (lam n ^ 2 - lam k ^ 2)) := by rfl
@[simp, grind =] theorem borgWeight_apply (lam μ : ℕ → ℝ) (n : ℕ) : borgWeight lam μ n =
    (lam n ^ 2 - μ n ^ 2) *
      ∏' k : ℕ, (if k = n then 1 else (lam n ^ 2 - μ k ^ 2) / (lam n ^ 2 - lam k ^ 2)) := by rfl
private def borgWeightFactor (lam μ : ℕ → ℝ) (n k : ℕ) : ℝ :=
  if k = n then 1 else (lam n ^ 2 - μ k ^ 2) / (lam n ^ 2 - lam k ^ 2)
private lemma erase_range_succ_of_lt {N n : ℕ} (hn : n < N) :
    (Finset.range (N + 1)).erase n = insert N ((Finset.range N).erase n) := by
  ext k; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_insert, Nat.lt_succ_iff,
    le_iff_lt_or_eq]
  refine ⟨fun ⟨hkn, hk⟩ ↦ hk.elim (fun hlt ↦ Or.inr ⟨hkn, hlt⟩) Or.inl, ?_⟩
  rintro (rfl | ⟨hkn, hlt⟩) <;> [exact ⟨hn.ne', Or.inr rfl⟩; exact ⟨hkn, Or.inl hlt⟩]
private lemma borgWeightPartial_succ_of_lt (lam μ : ℕ → ℝ) {N n : ℕ} (hn : n < N) :
    borgWeightPartial lam μ (N + 1) n =
      borgWeightPartial lam μ N n * ((lam n ^ 2 - μ N ^ 2) / (lam n ^ 2 - lam N ^ 2)) := by
  have hNnot : N ∉ (Finset.range N).erase n := fun h ↦
    (Finset.mem_range.mp (Finset.mem_of_mem_erase h)).false
  rw [borgWeightPartial_apply, borgWeightPartial_apply,
    ite_eq_left_iff.mpr fun h ↦ (h (Nat.lt_succ_of_lt hn)).elim,
    ite_eq_left_iff.mpr fun h ↦ (h hn).elim, erase_range_succ_of_lt hn, Finset.prod_insert hNnot]
  ring
private lemma borgWeightPartial_diag_cast (lam μ : ℕ → ℝ) (N : ℕ) :
    (borgWeightPartial lam μ (N + 1) N : ℂ) =
      ((lam N ^ 2 : ℂ) - (μ N ^ 2 : ℂ)) * borgPhiPartial lam μ N (lam N ^ 2 : ℂ) := by
  rw [borgWeightPartial_apply, ite_eq_left_iff.mpr fun h ↦ (h (Nat.lt_succ_self N)).elim,
    Finset.range_add_one, Finset.erase_insert Finset.notMem_range_self, borgPhiPartial_apply]
  push_cast; rfl
/-- Rational partial fraction decomposition of the finite product `borgPhiPartial`. -/
theorem borgPhiPartial_eq_one_sub_sum {lam μ : ℕ → ℝ} (hinter : IsIntertwiningPair lam μ)
    (N : ℕ) {z : ℂ} (hz : ∀ k < N, z ≠ (lam k ^ 2 : ℂ)) : borgPhiPartial lam μ N z =
      1 - ∑ n ∈ Finset.range N, (borgWeightPartial lam μ N n : ℂ) / ((lam n ^ 2 : ℂ) - z) := by
  induction N generalizing z with
  | zero => simp [borgPhiPartial_apply]
  | succ N ih =>
    have hzN : ∀ k < N, z ≠ (lam k ^ 2 : ℂ) := fun k hk ↦ hz k (Nat.lt_succ_of_lt hk)
    have hz_last : z - (lam N ^ 2 : ℂ) ≠ 0 := sub_ne_zero.mpr (hz N (Nat.lt_succ_self N))
    have hNN : (lam N ^ 2 : ℂ) - z ≠ 0 := sub_ne_zero.mpr (hz N (Nat.lt_succ_self N)).symm
    have hlamN_ne : ∀ k < N, (lam N ^ 2 : ℂ) ≠ (lam k ^ 2 : ℂ) := fun k hk heq ↦ by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_pow] at heq
      exact hk.ne' (hinter.injective_sq_lam (Complex.ofReal_injective heq))
    rw [borgPhiPartial_apply, Finset.prod_range_succ, ← borgPhiPartial_apply, ih hzN,
      Finset.sum_range_succ, borgWeightPartial_diag_cast, ih hlamN_ne]
    have hsplit : ∀ n ∈ Finset.range N,
        ((borgWeightPartial lam μ N n : ℂ) / ((lam n ^ 2 : ℂ) - z)) *
          ((z - (μ N ^ 2 : ℂ)) / (z - (lam N ^ 2 : ℂ))) =
        (borgWeightPartial lam μ (N + 1) n : ℂ) / ((lam n ^ 2 : ℂ) - z) -
          (((borgWeightPartial lam μ N n : ℂ) / ((lam n ^ 2 : ℂ) - (lam N ^ 2 : ℂ))) *
            ((lam N ^ 2 : ℂ) - (μ N ^ 2 : ℂ))) / ((lam N ^ 2 : ℂ) - z) := by
      intro n hn; have hlt : n < N := Finset.mem_range.mp hn
      have hzn : (lam n ^ 2 : ℂ) - z ≠ 0 := sub_ne_zero.mpr (hzN n hlt).symm
      have hnN := sub_ne_zero.mpr (hlamN_ne n hlt).symm
      rw [borgWeightPartial_succ_of_lt lam μ hlt]; push_cast
      field_simp [hzn, hNN, hnN, hz_last]; ring
    rw [sub_mul, one_mul, Finset.sum_mul, Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib,
      ← Finset.sum_div, ← Finset.sum_mul]; field_simp [hz_last, hNN]; ring
/-- Evaluating the partial-fraction identity at $z = 0$ yields
$1 - \sum_{n < N} a_n^N / \lambda_n^2 = \prod_{k < N} (\mu_k^2 / \lambda_k^2)$. -/
theorem one_sub_sum_borgWeightPartial_div_sq_lam {lam μ : ℕ → ℝ}
    (hinter : IsIntertwiningPair lam μ) (N : ℕ) :
    1 - ∑ n ∈ Finset.range N, borgWeightPartial lam μ N n / lam n ^ 2 =
      ∏ k ∈ Finset.range N, (μ k ^ 2 / lam k ^ 2) := by
  have hid := borgPhiPartial_eq_one_sub_sum hinter N fun k _ h0 ↦
    pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (hinter.lam_ne_zero k)) h0.symm
  rw [borgPhiPartial_apply] at hid; apply Complex.ofReal_injective; push_cast
  exact (by simp : (1 : ℂ) - ∑ x ∈ Finset.range N,
      (borgWeightPartial lam μ N x : ℂ) / (lam x ^ 2 : ℂ) =
    1 - ∑ x ∈ Finset.range N, (borgWeightPartial lam μ N x : ℂ) / ((lam x ^ 2 : ℂ) - 0)).trans
    (hid.symm.trans (Finset.prod_congr rfl fun _ _ ↦ by ring))
/-- The normalized truncated weight sum $\sum_{n < N} a_n^N / \lambda_n^2$ is strictly `< 1`. -/
theorem sum_borgWeightPartial_div_sq_lam_lt_one {lam μ : ℕ → ℝ}
    (hinter : IsIntertwiningPair lam μ) (N : ℕ) :
    ∑ n ∈ Finset.range N, borgWeightPartial lam μ N n / lam n ^ 2 < 1 := by
  have hpos := Finset.prod_pos fun k (_ : k ∈ Finset.range N) ↦
    div_pos (hinter.sq_mu_pos k) (hinter.sq_lam_pos k)
  linarith [one_sub_sum_borgWeightPartial_div_sq_lam hinter N]
private lemma borgWeightFactor_pos {lam μ : ℕ → ℝ} (hinter : IsIntertwiningPair lam μ) (n k : ℕ) :
    0 < borgWeightFactor lam μ n k := by
  dsimp [borgWeightFactor]; split_ifs with hkn; · exact one_pos
  rcases lt_or_gt_of_ne hkn with hlt | hgt
  · exact div_pos_of_neg_of_neg (sub_neg.mpr ((hinter.strictAnti_sq_lam.antitone
      (Nat.succ_le_of_lt hlt)).trans_lt (hinter.sq_lam_succ_lt_sq_mu k)))
      (sub_neg.mpr (hinter.strictAnti_sq_lam hlt))
  · exact div_pos (sub_pos.mpr ((hinter.sq_mu_lt_sq_lam k).trans (hinter.strictAnti_sq_lam hgt)))
      (sub_pos.mpr (hinter.strictAnti_sq_lam hgt))
private lemma one_lt_borgWeightFactor_of_lt {lam μ : ℕ → ℝ} (hinter : IsIntertwiningPair lam μ)
    {n k : ℕ} (hgt : n < k) : 1 < borgWeightFactor lam μ n k := by
  dsimp [borgWeightFactor]; rw [ite_eq_right_iff.mpr fun h ↦ (hgt.ne' h).elim]
  exact (one_lt_div (sub_pos.mpr (hinter.strictAnti_sq_lam hgt))).mpr
    (by linarith [hinter.sq_mu_lt_sq_lam k])
private lemma borgWeightPartial_eq_prod_of_lt (lam μ : ℕ → ℝ) {N n : ℕ} (hn : n < N) :
    borgWeightPartial lam μ N n =
      (lam n ^ 2 - μ n ^ 2) * ∏ k ∈ Finset.range N, borgWeightFactor lam μ n k := by
  rw [borgWeightPartial_apply, ite_eq_left_iff.mpr fun h ↦ (h hn).elim,
    ← Finset.mul_prod_erase (Finset.range N) (borgWeightFactor lam μ n) (Finset.mem_range.mpr hn),
    show borgWeightFactor lam μ n n = 1 by simp [borgWeightFactor], one_mul]
  exact congrArg _ (Finset.prod_congr rfl fun k hk ↦
    (ite_eq_right_iff.mpr fun h ↦ (Finset.ne_of_mem_erase hk h).elim).symm)
/-- Every truncated weight `borgWeightPartial lam μ N n` with `n < N` is strictly positive. -/
theorem borgWeightPartial_pos {lam μ : ℕ → ℝ} (hinter : IsIntertwiningPair lam μ) {N n : ℕ}
    (hn : n < N) : 0 < borgWeightPartial lam μ N n := by
  rw [borgWeightPartial_eq_prod_of_lt lam μ hn]
  exact mul_pos (sub_pos.mpr (hinter.sq_mu_lt_sq_lam n))
    (Finset.prod_pos fun k _ ↦ borgWeightFactor_pos hinter n k)
/-- Every truncated weight `borgWeightPartial lam μ N n` is nonnegative. -/
theorem borgWeightPartial_nonneg {lam μ : ℕ → ℝ} (hinter : IsIntertwiningPair lam μ) (N n : ℕ) :
    0 ≤ borgWeightPartial lam μ N n := by
  by_cases hn : n < N <;> [exact (borgWeightPartial_pos hinter hn).le;
    simp [borgWeightPartial_apply, hn]]
/-- For each fixed index `n`, `N ↦ borgWeightPartial lam μ N n` is monotonically nondecreasing. -/
theorem monotone_borgWeightPartial {lam μ : ℕ → ℝ} (hinter : IsIntertwiningPair lam μ) (n : ℕ) :
    Monotone (fun N : ℕ ↦ borgWeightPartial lam μ N n) := by
  refine monotone_nat_of_le_succ fun N ↦ ?_
  rcases lt_trichotomy n N with hlt | rfl | hgt
  · rw [borgWeightPartial_eq_prod_of_lt lam μ (Nat.lt_succ_of_lt hlt), Finset.prod_range_succ,
      ← mul_assoc, ← borgWeightPartial_eq_prod_of_lt lam μ hlt]
    exact le_mul_of_one_le_right (borgWeightPartial_nonneg hinter N n)
      (one_lt_borgWeightFactor_of_lt hinter hlt).le
  · simpa [borgWeightPartial_apply] using borgWeightPartial_nonneg hinter (n + 1) n
  · simp [borgWeightPartial_apply, not_lt.mpr hgt.le, not_lt.mpr (Nat.succ_le_of_lt hgt)]
private lemma multipliable_borgWeightFactor {lam μ : ℕ → ℝ} (hinter : IsIntertwiningPair lam μ)
    (n : ℕ) : Multipliable (borgWeightFactor lam μ n) := by
  let g : ℕ → ℝ := fun k ↦ if k = n then 0 else (lam k ^ 2 - μ k ^ 2) / (lam n ^ 2 - lam k ^ 2)
  have hfg : borgWeightFactor lam μ n = fun k ↦ 1 + g k := by
    ext k; dsimp [borgWeightFactor, g]; split_ifs with hkn; · simp
    rw [one_add_div fun h0 ↦ hkn (hinter.injective_sq_lam (sub_eq_zero.mp h0)).symm]; ring_nf
  rw [hfg]; refine Real.multipliable_one_add_of_summable ((summable_nat_add_iff (n + 1)).mp ?_)
  have hgap : 0 < lam n ^ 2 - lam (n + 1) ^ 2 :=
    sub_pos.mpr (hinter.strictAnti_sq_lam (Nat.lt_succ_self n))
  refine Summable.of_nonneg_of_le (fun j ↦ ?_) (fun j ↦ ?_)
    (((summable_nat_add_iff (n + 1)).mpr hinter.summable_sq_lam_sub_sq_mu).div_const
      (lam n ^ 2 - lam (n + 1) ^ 2))
  · dsimp [g]; rw [ite_eq_right_iff.mpr fun h ↦ ((by omega : j + (n + 1) ≠ n) h).elim]
    exact div_nonneg (sub_nonneg.mpr (hinter.sq_mu_lt_sq_lam _).le)
      (sub_nonneg.mpr (hinter.strictAnti_sq_lam (by omega : n < j + (n + 1))).le)
  · dsimp [g]; rw [ite_eq_right_iff.mpr fun h ↦ ((by omega : j + (n + 1) ≠ n) h).elim]
    exact div_le_div_of_nonneg_left (sub_nonneg.mpr (hinter.sq_mu_lt_sq_lam _).le) hgap
      (sub_le_sub_left (hinter.strictAnti_sq_lam.antitone (by omega : n + 1 ≤ j + (n + 1))) _)
/-- Truncated weights `borgWeightPartial lam μ N n` tend to `borgWeight lam μ n` as `N → ∞`. -/
theorem tendsto_borgWeightPartial {lam μ : ℕ → ℝ} (hinter : IsIntertwiningPair lam μ) (n : ℕ) :
    Tendsto (fun N : ℕ ↦ borgWeightPartial lam μ N n) atTop (𝓝 (borgWeight lam μ n)) := by
  have ht := (tendsto_const_nhds (x := lam n ^ 2 - μ n ^ 2)).mul
    (multipliable_borgWeightFactor hinter n).tendsto_prod_tprod_nat
  dsimp [borgWeightFactor] at ht; rw [← borgWeight_apply] at ht
  refine ht.congr' ?_; filter_upwards [Filter.eventually_gt_atTop n] with N hN
  exact (borgWeightPartial_eq_prod_of_lt lam μ hN).symm
private lemma borgWeightPartial_le_borgWeight {lam μ : ℕ → ℝ} (hinter : IsIntertwiningPair lam μ)
    (N n : ℕ) : borgWeightPartial lam μ N n ≤ borgWeight lam μ n :=
  ge_of_tendsto (tendsto_borgWeightPartial hinter n)
    ((Filter.eventually_ge_atTop N).mono fun _ hM ↦ monotone_borgWeightPartial hinter n hM)
/-- Every limiting spectral weight `borgWeight lam μ n` is strictly positive. -/
theorem borgWeight_pos {lam μ : ℕ → ℝ} (hinter : IsIntertwiningPair lam μ) (n : ℕ) :
    0 < borgWeight lam μ n :=
  (borgWeightPartial_pos hinter (Nat.lt_succ_self n)).trans_le
    (borgWeightPartial_le_borgWeight hinter (n + 1) n)
private lemma sum_range_borgWeight_div_sq_lam_le_one {lam μ : ℕ → ℝ}
    (hinter : IsIntertwiningPair lam μ) (M : ℕ) :
    ∑ n ∈ Finset.range M, borgWeight lam μ n / lam n ^ 2 ≤ 1 := by
  refine le_of_tendsto (tendsto_finsetSum (Finset.range M) fun n _ ↦
    (tendsto_borgWeightPartial hinter n).div_const (lam n ^ 2))
    ((Filter.eventually_ge_atTop M).mono fun N hMN ↦
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hMN) fun k _ _ ↦
        div_nonneg (borgWeightPartial_nonneg hinter N k) (hinter.sq_lam_pos k).le).trans
        (sum_borgWeightPartial_div_sq_lam_lt_one hinter N).le)
/-- The normalized spectral weight series `∑' n, borgWeight lam μ n / lam n ^ 2` is summable. -/
theorem summable_borgWeight_div_sq_lam {lam μ : ℕ → ℝ} (hinter : IsIntertwiningPair lam μ) :
    Summable (fun n : ℕ ↦ borgWeight lam μ n / lam n ^ 2) :=
  summable_of_sum_range_le
    (fun n ↦ div_nonneg (borgWeight_pos hinter n).le (hinter.sq_lam_pos n).le)
    (sum_range_borgWeight_div_sq_lam_le_one hinter)
/-- The infinite sum `∑' n, borgWeight lam μ n / lam n ^ 2` is at most `1`. -/
theorem tsum_borgWeight_div_sq_lam_le_one {lam μ : ℕ → ℝ} (hinter : IsIntertwiningPair lam μ) :
    ∑' n : ℕ, borgWeight lam μ n / lam n ^ 2 ≤ 1 :=
  (summable_borgWeight_div_sq_lam hinter).tsum_le_of_sum_range_le
    (sum_range_borgWeight_div_sq_lam_le_one hinter)
/-- The spectral weight sequence `borgWeight lam μ` is summable. -/
theorem summable_borgWeight {lam μ : ℕ → ℝ} (hinter : IsIntertwiningPair lam μ) :
    Summable (borgWeight lam μ) := by
  refine Summable.of_nonneg_of_le (fun n ↦ (borgWeight_pos hinter n).le) (fun n ↦ ?_)
    ((summable_borgWeight_div_sq_lam hinter).mul_left (lam 0 ^ 2))
  exact (mul_div_cancel₀ _ (hinter.sq_lam_pos n).ne').symm.trans_le (mul_le_mul_of_nonneg_right
    (hinter.strictAnti_sq_lam.antitone (Nat.zero_le n))
    (div_nonneg (borgWeight_pos hinter n).le (hinter.sq_lam_pos n).le))

/-! ### Infinite partial fraction expansion of $\Phi$ and residue formula -/
private lemma infDist_borgSpectrumSet_pos_and_le {lam : ℕ → ℝ}
    (hlam : Tendsto (fun k : ℕ ↦ lam k ^ 2) atTop (𝓝 0)) {z : ℂ}
    (hz : z ∈ (borgSpectrumSet lam)ᶜ) : 0 < Metric.infDist z (borgSpectrumSet lam) ∧
      ∀ n : ℕ, Metric.infDist z (borgSpectrumSet lam) ≤ ‖(lam n ^ 2 : ℂ) - z‖ :=
  ⟨((isClosed_borgSpectrumSet hlam).notMem_iff_infDist_pos ⟨0, zero_mem_borgSpectrumSet lam⟩).mp hz,
    fun n ↦ by
      rw [norm_sub_rev, ← Complex.dist_eq]
      exact Metric.infDist_le_dist_of_mem
        (by simpa only [← Complex.ofReal_pow] using sq_lam_mem_borgSpectrumSet lam n)⟩
private lemma summable_borgWeight_div_sub {lam μ : ℕ → ℝ} (hinter : IsIntertwiningPair lam μ)
    (hlam : Tendsto (fun k : ℕ ↦ lam k ^ 2) atTop (𝓝 0)) {z : ℂ}
    (hz : z ∈ (borgSpectrumSet lam)ᶜ) :
    Summable (fun n : ℕ ↦ (borgWeight lam μ n : ℂ) / ((lam n ^ 2 : ℂ) - z)) := by
  obtain ⟨hδ, hle⟩ := infDist_borgSpectrumSet_pos_and_le hlam hz
  refine Summable.of_norm_bounded
    ((summable_borgWeight hinter).div_const (Metric.infDist z (borgSpectrumSet lam))) fun n ↦ ?_
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (borgWeight_pos hinter n)]
  exact div_le_div_of_nonneg_left (borgWeight_pos hinter n).le hδ (hle n)
/-- Infinite partial fraction decomposition of the spectral product:
$\Phi(z) = 1 - \sum_{n \ge 0} \frac{a_n}{\lambda_n^2 - z}$ on `(borgSpectrumSet lam)ᶜ`. -/
theorem borgPhi_eq_one_sub_tsum {lam μ : ℕ → ℝ} (hinter : IsIntertwiningPair lam μ)
    (hlam : Tendsto (fun k : ℕ ↦ lam k ^ 2) atTop (𝓝 0)) {z : ℂ}
    (hz : z ∈ (borgSpectrumSet lam)ᶜ) :
    borgPhi lam μ z = 1 - ∑' n : ℕ, (borgWeight lam μ n : ℂ) / ((lam n ^ 2 : ℂ) - z) := by
  obtain ⟨hδ, hle⟩ := infDist_borgSpectrumSet_pos_and_le hlam hz
  have hz_ne : ∀ k : ℕ, z ≠ (lam k ^ 2 : ℂ) := fun k heq ↦ hz <| by
    rw [heq]; simpa only [← Complex.ofReal_pow] using sq_lam_mem_borgSpectrumSet lam k
  have ht_tsum : Tendsto
      (fun N : ℕ ↦ ∑' n : ℕ, (borgWeightPartial lam μ N n : ℂ) / ((lam n ^ 2 : ℂ) - z))
      atTop (𝓝 (∑' n : ℕ, (borgWeight lam μ n : ℂ) / ((lam n ^ 2 : ℂ) - z))) :=
    tendsto_tsum_of_dominated_convergence
      ((summable_borgWeight hinter).div_const (Metric.infDist z (borgSpectrumSet lam)))
      (fun n ↦ (((Complex.continuous_ofReal.tendsto _).comp
        (tendsto_borgWeightPartial hinter n)).div_const ((lam n ^ 2 : ℂ) - z)))
      (Filter.Eventually.of_forall fun N n ↦ by
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (borgWeightPartial_nonneg hinter N n)]
        exact (div_le_div_of_nonneg_left (borgWeightPartial_nonneg hinter N n) hδ (hle n)).trans
          (div_le_div_of_nonneg_right (borgWeightPartial_le_borgWeight hinter N n) hδ.le))
  refine tendsto_nhds_unique (tendsto_borgPhiPartial hinter hlam hz)
    ((tendsto_const_nhds.sub ht_tsum).congr fun N ↦ ?_)
  rw [borgPhiPartial_eq_one_sub_sum hinter N fun k _ ↦ hz_ne k]; congr 1
  exact tsum_eq_sum fun n hn ↦ by
    simp [borgWeightPartial_apply, show ¬ n < N from fun hlt ↦ hn (Finset.mem_range.mpr hlt)]
/-- Unconditional convergence of the Cauchy-transform series
$\sum_{n \ge 0} \frac{a_n}{\lambda_n^2 - z} = 1 - \Phi(z)$ on `(borgSpectrumSet lam)ᶜ`. -/
theorem hasSum_borgWeight_div {lam μ : ℕ → ℝ} (hinter : IsIntertwiningPair lam μ)
    (hlam : Tendsto (fun k : ℕ ↦ lam k ^ 2) atTop (𝓝 0)) {z : ℂ}
    (hz : z ∈ (borgSpectrumSet lam)ᶜ) :
    HasSum (fun n : ℕ ↦ (borgWeight lam μ n : ℂ) / ((lam n ^ 2 : ℂ) - z))
      (1 - borgPhi lam μ z) := by
  rw [borgPhi_eq_one_sub_tsum hinter hlam hz, sub_sub_cancel]
  exact (summable_borgWeight_div_sub hinter hlam hz).hasSum
/-- Residue formula recovering each weight $a_k$ from $1 - \Phi(z)$ at the pole $\lambda_k^2$:
$(\lambda_k^2 - z)(1 - \Phi(z)) \to a_k$ as $z \to \lambda_k^2$ ($z \ne \lambda_k^2$). -/
theorem tendsto_sub_mul_one_sub_borgPhi {lam μ : ℕ → ℝ} (hinter : IsIntertwiningPair lam μ)
    (hlam : Tendsto (fun k : ℕ ↦ lam k ^ 2) atTop (𝓝 0)) (k : ℕ) :
    Tendsto (fun z : ℂ ↦ ((lam k ^ 2 : ℂ) - z) * (1 - borgPhi lam μ z))
      (𝓝[≠] (lam k ^ 2 : ℂ)) (𝓝 (borgWeight lam μ k : ℂ)) := by
  let w : ℂ := (lam k ^ 2 : ℂ)
  obtain ⟨r, hr, hiso⟩ := exists_ball_borgSpectrumSet_isolates hinter k
  let f : ℂ → ℕ → ℂ := fun z n ↦ (w - z) * ((borgWeight lam μ n : ℂ) / ((lam n ^ 2 : ℂ) - z))
  let g : ℕ → ℂ := fun n ↦ if n = k then (borgWeight lam μ k : ℂ) else 0
  have hne_lam : ∀ {n : ℕ}, n ≠ k → (lam n ^ 2 : ℂ) ≠ w := fun {n} hnk heq ↦ hnk <| by
    change (lam n ^ 2 : ℂ) = (lam k ^ 2 : ℂ) at heq
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow] at heq
    exact hinter.injective_sq_lam (Complex.ofReal_injective heq)
  have ht_term : ∀ n : ℕ, Tendsto (fun z ↦ f z n) (𝓝[≠] w) (𝓝 (g n)) := fun n ↦ by
    by_cases hnk : n = k
    · subst hnk; simp only [g, ↓reduceIte]; refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact (mul_div_cancel₀ (borgWeight lam μ n : ℂ) (sub_ne_zero.mpr (Ne.symm hz))).symm
    · simp only [g, hnk, ↓reduceIte]; rw [show (0 : ℂ) = f w n by simp [f]]
      exact ((continuousAt_const.sub continuousAt_id).mul (continuousAt_const.div
        (continuousAt_const.sub continuousAt_id)
        (sub_ne_zero.mpr (hne_lam hnk)))).tendsto.mono_left nhdsWithin_le_nhds
  have h_ev : Metric.ball w (r / 2) \ {w} ∈ 𝓝[≠] w := mem_nhdsWithin.mpr
    ⟨Metric.ball w (r / 2), Metric.isOpen_ball, Metric.mem_ball_self (half_pos hr), Subset.rfl⟩
  have h_bd : ∀ᶠ z in 𝓝[≠] w, ∀ n : ℕ, ‖f z n‖ ≤ borgWeight lam μ n := by
    filter_upwards [h_ev] with z ⟨hzb, hzne⟩ n
    rw [Metric.mem_ball, Complex.dist_eq] at hzb
    by_cases hnk : n = k
    · subst hnk; change ‖(w - z) * ((borgWeight lam μ n : ℂ) / (w - z))‖ ≤ borgWeight lam μ n
      rw [mul_div_cancel₀ _ (sub_ne_zero.mpr (Ne.symm hzne)), Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (borgWeight_pos hinter n)]
    · have hnotin : (lam n ^ 2 : ℂ) ∉ Metric.ball w r := fun hb ↦ hiso _ hb (hne_lam hnk)
        (by simpa only [← Complex.ofReal_pow] using sq_lam_mem_borgSpectrumSet lam n)
      rw [Metric.mem_ball, Complex.dist_eq, not_lt] at hnotin
      have hden : r / 2 ≤ ‖(lam n ^ 2 : ℂ) - z‖ := by
        have htri := norm_sub_norm_le ((lam n ^ 2 : ℂ) - w) (z - w)
        rw [show ((lam n ^ 2 : ℂ) - w) - (z - w) = (lam n ^ 2 : ℂ) - z by ring] at htri; linarith
      change ‖(w - z) * ((borgWeight lam μ n : ℂ) / ((lam n ^ 2 : ℂ) - z))‖ ≤ borgWeight lam μ n
      rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (borgWeight_pos hinter n), norm_sub_rev w z]
      exact (mul_le_mul hzb.le (div_le_div_of_nonneg_left (borgWeight_pos hinter n).le
        (half_pos hr) hden) (div_nonneg (borgWeight_pos hinter n).le (norm_nonneg _))
        (half_pos hr).le).trans_eq (mul_div_cancel₀ _ (half_pos hr).ne')
  have ht_tsum := tendsto_tsum_of_dominated_convergence (summable_borgWeight hinter) ht_term h_bd
  rw [show (∑' n : ℕ, g n) = (borgWeight lam μ k : ℂ) from tsum_ite_eq k _] at ht_tsum
  refine ht_tsum.congr' ?_; filter_upwards [h_ev] with z ⟨hzb, hzne⟩
  have hzc : z ∈ (borgSpectrumSet lam)ᶜ := hiso z (Metric.ball_subset_ball (by linarith) hzb) hzne
  rw [borgPhi_eq_one_sub_tsum hinter hlam hzc, sub_sub_cancel, ← tsum_mul_left]

/-! ### First trivial-kernel series condition ($\sum_n a_n / \lambda_n^2 = 1$) -/
/-- Divergence of $\sum_{j < N} (1 - \mu_j^2 / \lambda_j^2)$ to $\infty$ is non-summability. -/
theorem tendsto_sum_one_sub_div_atTop_iff_not_summable {lam μ : ℕ → ℝ}
    (hinter : IsIntertwiningPair lam μ) :
    Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range N, (1 - μ j ^ 2 / lam j ^ 2)) atTop atTop ↔
      ¬ Summable (fun j : ℕ ↦ 1 - μ j ^ 2 / lam j ^ 2) :=
  (not_summable_iff_tendsto_nat_atTop_of_nonneg fun j ↦
    sub_nonneg.mpr ((div_le_one (hinter.sq_lam_pos j)).mpr (hinter.sq_mu_lt_sq_lam j).le)).symm
private lemma multipliable_shifted_ratio {lam μ : ℕ → ℝ} (hinter : IsIntertwiningPair lam μ)
    {ε : ℝ} (hε : 0 < ε) (N : ℕ) :
    Multipliable (fun k : ℕ ↦ (μ (k + N) ^ 2 + ε) / (lam (k + N) ^ 2 + ε)) := by
  have hg : (fun k : ℕ ↦ (μ (k + N) ^ 2 + ε) / (lam (k + N) ^ 2 + ε)) =
      fun k ↦ 1 + (-(lam (k + N) ^ 2 - μ (k + N) ^ 2) / (lam (k + N) ^ 2 + ε)) := by
    ext k; rw [one_add_div (by linarith [hinter.sq_lam_pos (k + N)])]; ring_nf
  rw [hg]; refine Real.multipliable_one_add_of_summable (Summable.of_norm_bounded
    (((summable_nat_add_iff N).mpr hinter.summable_sq_lam_sub_sq_mu).div_const ε) fun k ↦ ?_)
  rw [Real.norm_eq_abs, abs_div, abs_neg,
    abs_of_pos (sub_pos.mpr (hinter.sq_mu_lt_sq_lam (k + N))),
    abs_of_pos (by linarith [hinter.sq_lam_pos (k + N)])]
  exact div_le_div_of_nonneg_left (sub_nonneg.mpr (hinter.sq_mu_lt_sq_lam (k + N)).le) hε
    (by linarith [hinter.sq_lam_pos (k + N)])
private lemma real_tprod_shift_eq_one_sub_tsum {lam μ : ℕ → ℝ} (hinter : IsIntertwiningPair lam μ)
    (hlam : Tendsto (fun k : ℕ ↦ lam k ^ 2) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    Multipliable (fun k : ℕ ↦ (μ k ^ 2 + ε) / (lam k ^ 2 + ε)) ∧
      ∏' k : ℕ, ((μ k ^ 2 + ε) / (lam k ^ 2 + ε)) =
        1 - ∑' n : ℕ, borgWeight lam μ n / (lam n ^ 2 + ε) := by
  let z : ℂ := -((ε : ℝ) : ℂ)
  have hz : z ∈ (borgSpectrumSet lam)ᶜ := by
    dsimp [z]; rw [← Complex.ofReal_neg]
    exact ofReal_notMem_borgSpectrumSet_of_neg lam (neg_neg_of_pos hε)
  let f : ℕ → ℝ := fun k ↦ (μ k ^ 2 + ε) / (lam k ^ 2 + ε)
  have hf_cast : ∀ k : ℕ, (f k : ℂ) = (z - (μ k ^ 2 : ℂ)) / (z - (lam k ^ 2 : ℂ)) := fun k ↦ by
    dsimp [f, z]; push_cast
    have hpos : (lam k ^ 2 + ε : ℝ) ≠ 0 := by linarith [hinter.sq_lam_pos k]
    have h1 : -(ε : ℂ) - (lam k ^ 2 : ℂ) ≠ 0 := by
      rw [show -(ε : ℂ) - (lam k ^ 2 : ℂ) = -((lam k ^ 2 + ε : ℝ) : ℂ) by push_cast; ring]
      exact neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hpos)
    have h2 : (lam k ^ 2 : ℂ) + (ε : ℂ) ≠ 0 := by exact_mod_cast hpos
    field_simp [h1, h2]; ring
  have hf_mult : Multipliable f := by
    simpa only [Nat.add_zero] using (multipliable_shifted_ratio hinter hε 0)
  refine ⟨hf_mult, ?_⟩
  have hprod_c := ((Complex.continuous_ofReal.tendsto _).comp
    hf_mult.tendsto_prod_tprod_nat).congr fun N ↦ Complex.ofReal_prod (Finset.range N) f
  have hprod_phi : Tendsto (fun N : ℕ ↦ ∏ k ∈ Finset.range N, (f k : ℂ))
      atTop (𝓝 (borgPhi lam μ z)) :=
    (tendsto_borgPhiPartial hinter hlam hz).congr fun N ↦ by
      rw [borgPhiPartial_apply]; exact Finset.prod_congr rfl fun k _ ↦ (hf_cast k).symm
  apply Complex.ofReal_injective
  rw [tendsto_nhds_unique hprod_c hprod_phi, borgPhi_eq_one_sub_tsum hinter hlam hz,
    Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_tsum]; congr 1
  exact tsum_congr fun n ↦ by dsimp [z]; push_cast; ring_nf
/-- First trivial-kernel condition: $\sum_{n \ge 0} a_n / \lambda_n^2 = 1$ holds if and only if
$\sum_{j \ge 0} (1 - \mu_j^2 / \lambda_j^2) = \infty$. -/
theorem tsum_borgWeight_div_sq_lam_eq_one_iff {lam μ : ℕ → ℝ} (hinter : IsIntertwiningPair lam μ)
    (hlam : Tendsto (fun k : ℕ ↦ lam k ^ 2) atTop (𝓝 0)) :
    ∑' n : ℕ, borgWeight lam μ n / lam n ^ 2 = 1 ↔
      Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range N, (1 - μ j ^ 2 / lam j ^ 2)) atTop atTop := by
  let ε : ℕ → ℝ := fun m ↦ 1 / ((m : ℝ) + 1)
  have hε_pos : ∀ m : ℕ, 0 < ε m := fun m ↦ by dsimp [ε]; positivity
  have hε_zero : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let P : ℕ → ℝ := fun m ↦ ∏' k : ℕ, ((μ k ^ 2 + ε m) / (lam k ^ 2 + ε m))
  have hP := fun m ↦ real_tprod_shift_eq_one_sub_tsum hinter hlam (hε_pos m)
  have hP_lim : Tendsto P atTop (𝓝 (1 - ∑' n : ℕ, borgWeight lam μ n / lam n ^ 2)) := by
    refine (tendsto_const_nhds.sub (tendsto_tsum_of_dominated_convergence
      (summable_borgWeight_div_sq_lam hinter) (fun n ↦ ?_)
      (Filter.Eventually.of_forall fun m n ↦ ?_))).congr fun m ↦ (hP m).2.symm
    · rw [show borgWeight lam μ n / lam n ^ 2 = borgWeight lam μ n / (lam n ^ 2 + 0) by simp]
      exact tendsto_const_nhds.div (tendsto_const_nhds.add hε_zero)
        (by linarith [hinter.sq_lam_pos n])
    · rw [Real.norm_eq_abs, abs_of_pos (div_pos (borgWeight_pos hinter n)
        (by linarith [hinter.sq_lam_pos n, hε_pos m]))]
      exact div_le_div_of_nonneg_left (borgWeight_pos hinter n).le (hinter.sq_lam_pos n)
        (by linarith [hε_pos m])
  refine ⟨fun h1 ↦ ?_, fun hdiv ↦ ?_⟩
  · rw [tendsto_sum_one_sub_div_atTop_iff_not_summable hinter]; intro hsum
    let g : ℕ → ℝ := fun k ↦ -(1 - μ k ^ 2 / lam k ^ 2)
    have hg1 : ∀ k : ℕ, 1 + g k = μ k ^ 2 / lam k ^ 2 := fun k ↦ by dsimp [g]; ring
    have hP0_ne : (∏' k : ℕ, (1 + g k)) ≠ 0 := tprod_one_add_ne_zero_of_summable (fun k ↦ by
      rw [hg1]; exact (div_pos (hinter.sq_mu_pos k) (hinter.sq_lam_pos k)).ne') hsum.neg.norm
    have hP0_mult := Real.multipliable_one_add_of_summable hsum.neg
    have hP0_pos : 0 < ∏' k : ℕ, (1 + g k) := lt_of_le_of_ne
      (ge_of_tendsto hP0_mult.tendsto_prod_tprod_nat (Filter.Eventually.of_forall fun N ↦
        Finset.prod_nonneg fun k _ ↦ by
          rw [hg1]; exact div_nonneg (hinter.sq_mu_pos k).le (hinter.sq_lam_pos k).le)) hP0_ne.symm
    have hle_m : ∀ m : ℕ, ∏' k : ℕ, (1 + g k) ≤ P m := fun m ↦
      le_of_tendsto_of_tendsto hP0_mult.tendsto_prod_tprod_nat
        (hP m).1.tendsto_prod_tprod_nat (Filter.Eventually.of_forall fun N ↦
          Finset.prod_le_prod₀ (fun k _ ↦ by
            rw [hg1]; exact div_nonneg (hinter.sq_mu_pos k).le (hinter.sq_lam_pos k).le)
            fun k _ ↦ by
              rw [hg1, div_le_div_iff₀ (hinter.sq_lam_pos k)
                (by linarith [hinter.sq_lam_pos k, hε_pos m])]
              nlinarith [hinter.sq_mu_lt_sq_lam k, hε_pos m])
    linarith [ge_of_tendsto hP_lim (Filter.Eventually.of_forall hle_m)]
  · have hL_nonneg : 0 ≤ 1 - ∑' n : ℕ, borgWeight lam μ n / lam n ^ 2 :=
      sub_nonneg.mpr (tsum_borgWeight_div_sq_lam_le_one hinter)
    have hL_le : ∀ N : ℕ, 1 - ∑' n : ℕ, borgWeight lam μ n / lam n ^ 2 ≤
        Real.exp (-∑ j ∈ Finset.range N, (1 - μ j ^ 2 / lam j ^ 2)) := fun N ↦ by
      have hPm_le : ∀ m : ℕ, P m ≤
          ∏ j ∈ Finset.range N, ((μ j ^ 2 + ε m) / (lam j ^ 2 + ε m)) := fun m ↦ by
        have hshift := multipliable_shifted_ratio hinter (hε_pos m) N
        dsimp [P]; rw [hshift.hasProd.prod_range_mul.tprod_eq]
        exact mul_le_of_le_one_right (Finset.prod_nonneg fun j _ ↦
          div_nonneg (by positivity) (by linarith [hinter.sq_lam_pos j, hε_pos m]))
          (le_of_tendsto hshift.tendsto_prod_tprod_nat (Filter.Eventually.of_forall fun M ↦
            Finset.prod_le_one₀ (fun k _ ↦ div_nonneg (by positivity)
              (by linarith [hinter.sq_lam_pos (k + N), hε_pos m])) fun k _ ↦
              (div_le_one (by linarith [hinter.sq_lam_pos (k + N), hε_pos m])).mpr
                (by linarith [hinter.sq_mu_lt_sq_lam (k + N)])))
      have hpref_lim : Tendsto
          (fun m : ℕ ↦ ∏ j ∈ Finset.range N, ((μ j ^ 2 + ε m) / (lam j ^ 2 + ε m)))
          atTop (𝓝 (∏ j ∈ Finset.range N, (μ j ^ 2 / lam j ^ 2))) :=
        tendsto_finsetProd (Finset.range N) fun j _ ↦ by
          rw [show μ j ^ 2 / lam j ^ 2 = (μ j ^ 2 + 0) / (lam j ^ 2 + 0) by simp]
          exact (tendsto_const_nhds.add hε_zero).div (tendsto_const_nhds.add hε_zero)
            (by linarith [hinter.sq_lam_pos j])
      refine (le_of_tendsto_of_tendsto hP_lim hpref_lim (Filter.Eventually.of_forall hPm_le)).trans
        ?_
      rw [← Finset.sum_neg_distrib, Real.exp_sum]
      exact Finset.prod_le_prod₀ (fun j _ ↦ div_nonneg (hinter.sq_mu_pos j).le
        (hinter.sq_lam_pos j).le) fun j _ ↦ by
          linarith [Real.add_one_le_exp (-(1 - μ j ^ 2 / lam j ^ 2))]
    linarith [ge_of_tendsto (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hdiv))
      (Filter.Eventually.of_forall hL_le)]
/-- Non-summability form of the first trivial-kernel condition. -/
theorem tsum_borgWeight_div_sq_lam_eq_one_iff_not_summable {lam μ : ℕ → ℝ}
    (hinter : IsIntertwiningPair lam μ) (hlam : Tendsto (fun k : ℕ ↦ lam k ^ 2) atTop (𝓝 0)) :
    ∑' n : ℕ, borgWeight lam μ n / lam n ^ 2 = 1 ↔
      ¬ Summable (fun j : ℕ ↦ 1 - μ j ^ 2 / lam j ^ 2) :=
  (tsum_borgWeight_div_sq_lam_eq_one_iff hinter hlam).trans
    (tendsto_sum_one_sub_div_atTop_iff_not_summable hinter)

/-! ### Harnack product criterion and second trivial-kernel series condition -/
/-- Divergence of $\sum_{k < N} (\mu_k^2/\lambda_{k+1}^2 - 1)$ to $\infty$ is non-summability. -/
theorem tendsto_sum_sq_mu_div_succ_sub_one_atTop_iff_not_summable {lam μ : ℕ → ℝ}
    (hinter : IsIntertwiningPair lam μ) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, (μ k ^ 2 / lam (k + 1) ^ 2 - 1)) atTop atTop ↔
      ¬ Summable (fun k : ℕ ↦ μ k ^ 2 / lam (k + 1) ^ 2 - 1) :=
  (not_summable_iff_tendsto_nat_atTop_of_nonneg fun k ↦ sub_nonneg.mpr
    ((one_le_div (hinter.sq_lam_pos (k + 1))).mpr (hinter.sq_lam_succ_lt_sq_mu k).le)).symm
private lemma exp_neg_two_mul_le_one_sub {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    Real.exp (-2 * t) ≤ 1 - t := by
  have h2 : 1 ≤ (1 - t) * Real.exp (2 * t) := (by nlinarith : 1 ≤ (1 - t) * (1 + 2 * t)).trans
    (mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (2 * t)]) (by linarith))
  have h3 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-2 * t)).le
  rwa [one_mul, mul_assoc, ← Real.exp_add, show 2 * t + -2 * t = (0 : ℝ) by ring, Real.exp_zero,
    mul_one] at h3
private lemma tail_tprod_bounds {lam μ : ℕ → ℝ} (hinter : IsIntertwiningPair lam μ) (N : ℕ) :
    Multipliable (fun j : ℕ ↦ (lam N ^ 2 + μ (j + N) ^ 2) / (lam N ^ 2 + lam (j + N) ^ 2)) ∧
      Real.exp (-2) ≤
        ∏' j : ℕ, ((lam N ^ 2 + μ (j + N) ^ 2) / (lam N ^ 2 + lam (j + N) ^ 2)) ∧
      ∏' j : ℕ, ((lam N ^ 2 + μ (j + N) ^ 2) / (lam N ^ 2 + lam (j + N) ^ 2)) ≤ 1 := by
  let f : ℕ → ℝ := fun j ↦ (lam N ^ 2 + μ (j + N) ^ 2) / (lam N ^ 2 + lam (j + N) ^ 2)
  let t : ℕ → ℝ := fun j ↦ (lam (j + N) ^ 2 - μ (j + N) ^ 2) / (lam N ^ 2 + lam (j + N) ^ 2)
  have hposN := hinter.sq_lam_pos N
  have hft : ∀ j : ℕ, f j = 1 - t j := fun j ↦ by
    have hd : lam N ^ 2 + lam (j + N) ^ 2 ≠ 0 := by linarith [hinter.sq_lam_pos (j + N)]
    dsimp [f, t]; field_simp [hd]; ring
  have ht_nonneg : ∀ j : ℕ, 0 ≤ t j := fun j ↦ div_nonneg
    (sub_nonneg.mpr (hinter.sq_mu_lt_sq_lam _).le) (by linarith [hinter.sq_lam_pos (j + N)])
  have ht_half : ∀ j : ℕ, t j ≤ 1 / 2 := fun j ↦ by
    dsimp [t]; rw [div_le_iff₀ (by linarith [hinter.sq_lam_pos (j + N)])]
    linarith [hinter.strictAnti_sq_lam.antitone (Nat.le_add_left N j), hinter.sq_mu_pos (j + N)]
  have ht_sum : Summable t := Summable.of_nonneg_of_le ht_nonneg
    (fun j ↦ div_le_div_of_nonneg_left (sub_nonneg.mpr (hinter.sq_mu_lt_sq_lam _).le) hposN
      (by linarith [hinter.sq_lam_pos (j + N)]))
    (((summable_nat_add_iff N).mpr hinter.summable_sq_lam_sub_sq_mu).div_const (lam N ^ 2))
  have hf_mult : Multipliable f := by
    rw [show f = fun j ↦ 1 + (-t j) by ext j; rw [hft, sub_eq_add_neg]]
    exact Real.multipliable_one_add_of_summable ht_sum.neg
  refine ⟨hf_mult, ge_of_tendsto hf_mult.tendsto_prod_tprod_nat
    (Filter.Eventually.of_forall fun M ↦ ?_), le_of_tendsto hf_mult.tendsto_prod_tprod_nat
    (Filter.Eventually.of_forall fun M ↦ Finset.prod_le_one₀ (fun j _ ↦ div_nonneg (by positivity)
      (by linarith [hinter.sq_lam_pos (j + N)])) fun j _ ↦ by rw [hft]; linarith [ht_nonneg j])⟩
  have hsh := (hinter.shift N).sum_range_sq_lam_sub_sq_mu_le M; rw [Nat.add_zero] at hsh
  have hsum_le : ∑ j ∈ Finset.range M, t j ≤ 1 :=
    ((Finset.sum_le_sum fun j _ ↦ by
      rw [Nat.add_comm N j]
      exact div_le_div_of_nonneg_left (sub_nonneg.mpr (hinter.sq_mu_lt_sq_lam _).le) hposN
        (by linarith [hinter.sq_lam_pos (j + N)])).trans (Finset.sum_div _ _ _).symm.le).trans
      ((div_le_div_of_nonneg_right hsh hposN.le).trans_eq (div_self hposN.ne'))
  exact (Real.exp_le_exp.mpr (by rw [← Finset.mul_sum]; linarith)).trans
    ((Real.exp_sum (Finset.range M) fun j ↦ -2 * t j).trans_le (Finset.prod_le_prod₀
      (fun j _ ↦ (Real.exp_pos _).le) fun j _ ↦ by
        rw [hft]; exact exp_neg_two_mul_le_one_sub (ht_nonneg j) (ht_half j)))
private lemma inv_sq_lam_mul_prod_reindex {lam μ : ℕ → ℝ} (hinter : IsIntertwiningPair lam μ)
    {N : ℕ} (hN : 1 ≤ N) :
    (1 / lam N ^ 2) * ∏ k ∈ Finset.range N, ((lam N ^ 2 + μ k ^ 2) / (lam N ^ 2 + lam k ^ 2)) =
      (2 / (lam N ^ 2 + lam 0 ^ 2)) *
        ∏ k ∈ Finset.range N, ((lam N ^ 2 + μ k ^ 2) / (lam N ^ 2 + lam (k + 1) ^ 2)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hN)
  have hden_pos : ∀ j : ℕ, lam (m + 1) ^ 2 + lam j ^ 2 ≠ 0 :=
    fun j ↦ (add_pos (hinter.sq_lam_pos (m + 1)) (hinter.sq_lam_pos j)).ne'
  have hden_shift : 2 * lam (m + 1) ^ 2 *
      ∏ k ∈ Finset.range (m + 1), (lam (m + 1) ^ 2 + lam k ^ 2) =
      (lam (m + 1) ^ 2 + lam 0 ^ 2) *
        ∏ k ∈ Finset.range (m + 1), (lam (m + 1) ^ 2 + lam (k + 1) ^ 2) := by
    rw [Finset.prod_range_succ' (fun k ↦ lam (m + 1) ^ 2 + lam k ^ 2) m,
      Finset.prod_range_succ (fun k ↦ lam (m + 1) ^ 2 + lam (k + 1) ^ 2) m]; ring
  rw [Finset.prod_div_distrib, Finset.prod_div_distrib]
  have hp1 := Finset.prod_ne_zero_iff.mpr fun k (_ : k ∈ Finset.range (m + 1)) ↦ hden_pos k
  have hp2 := Finset.prod_ne_zero_iff.mpr fun k (_ : k ∈ Finset.range (m + 1)) ↦ hden_pos (k + 1)
  rw [div_mul_div_comm, div_mul_div_comm, div_eq_div_iff
    (mul_ne_zero (hinter.sq_lam_pos (m + 1)).ne' hp1) (mul_ne_zero (hden_pos 0) hp2)]
  linear_combination (∏ k ∈ Finset.range (m + 1), (lam (m + 1) ^ 2 + μ k ^ 2)) * hden_shift.symm
private lemma harnack_log_prod_bounds {lam μ : ℕ → ℝ} (hinter : IsIntertwiningPair lam μ) (N : ℕ) :
    (1 / 3 : ℝ) * Real.log (∏ k ∈ Finset.range N,
        ((lam N ^ 2 + μ k ^ 2) / (lam N ^ 2 + lam (k + 1) ^ 2))) ≤
      ∑ k ∈ Finset.range N, Real.log (μ k ^ 2 / lam (k + 1) ^ 2) ∧
    ∑ k ∈ Finset.range N, Real.log (μ k ^ 2 / lam (k + 1) ^ 2) ≤
      3 * Real.log (∏ k ∈ Finset.range N,
        ((lam N ^ 2 + μ k ^ 2) / (lam N ^ 2 + lam (k + 1) ^ 2))) := by
  let c : ℂ := -((lam N ^ 2 : ℝ) : ℂ); let R : ℝ := 2 * lam N ^ 2
  have hposN : 0 < lam N ^ 2 := hinter.sq_lam_pos N
  let u : ℂ → ℝ := fun z ↦ ∑ k ∈ Finset.range N,
    (Real.log ‖((μ k ^ 2 : ℝ) : ℂ) - z‖ - Real.log ‖((lam (k + 1) ^ 2 : ℝ) : ℂ) - z‖)
  have hre_lt : ∀ z ∈ Metric.ball c R, z.re < lam N ^ 2 := fun z hz ↦ by
    rw [Metric.mem_ball, Complex.dist_eq] at hz
    have hre := (Complex.re_le_norm (z - c)).trans_lt hz
    simp only [c, R, Complex.sub_re, Complex.neg_re, Complex.ofReal_re] at hre; linarith
  have hharm_term : ∀ a : ℝ, lam N ^ 2 ≤ a →
      HarmonicOnNhd (fun z : ℂ ↦ Real.log ‖(a : ℂ) - z‖) (Metric.ball c R) := fun a ha z hz ↦ by
    refine (analyticAt_const.fun_sub analyticAt_id).harmonicAt_log_norm fun h0 ↦ ?_
    have := congrArg Complex.re h0
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.zero_re, id_eq] at this
    linarith [hre_lt z hz]
  have hu_harm : HarmonicOnNhd u (Metric.ball c R) := HarmonicOnNhd.sum fun k hk ↦ by
    have hk1 := hinter.strictAnti_sq_lam.antitone (Nat.succ_le_of_lt (Finset.mem_range.mp hk))
    exact (hharm_term (μ k ^ 2) (hk1.trans (hinter.sq_lam_succ_lt_sq_mu k).le)).sub
      (hharm_term (lam (k + 1) ^ 2) hk1)
  have hu_nonneg : ∀ z ∈ Metric.ball c R, 0 ≤ u z := fun z hz ↦
    Finset.sum_nonneg fun k hk ↦ sub_nonneg.mpr <| by
      have hk1 := hinter.strictAnti_sq_lam.antitone (Nat.succ_le_of_lt (Finset.mem_range.mp hk))
      have hzre := hre_lt z hz; have hmu := hinter.sq_lam_succ_lt_sq_mu k
      have hpos_l : 0 < ‖((lam (k + 1) ^ 2 : ℝ) : ℂ) - z‖ := norm_pos_iff.mpr fun h0 ↦ by
        have := congrArg Complex.re h0
        simp only [Complex.sub_re, Complex.ofReal_re, Complex.zero_re] at this; linarith
      refine Real.log_le_log hpos_l ?_; rw [Complex.norm_def, Complex.norm_def]
      refine Real.sqrt_le_sqrt ?_
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.ofReal_re, Complex.sub_im,
        Complex.ofReal_im, zero_sub]; nlinarith
  have hnorm_c : ‖(0 : ℂ) - c‖ = lam N ^ 2 := by
    dsimp [c]; rw [zero_sub, neg_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hposN]
  have hharn := hu_harm.harnack_inequality_center hu_nonneg
    (by rw [Metric.mem_ball, Complex.dist_eq, hnorm_c]; dsimp [R]; linarith : (0 : ℂ) ∈ _)
  rw [hnorm_c, show (R - lam N ^ 2) / (R + lam N ^ 2) = 1 / 3 by
      dsimp [R]; rw [div_eq_div_iff (by linarith) (by norm_num)]; ring,
    show (R + lam N ^ 2) / (R - lam N ^ 2) = 3 by
      dsimp [R]; rw [div_eq_iff (by linarith)]; ring] at hharn
  have huc : u c = Real.log (∏ k ∈ Finset.range N,
      ((lam N ^ 2 + μ k ^ 2) / (lam N ^ 2 + lam (k + 1) ^ 2))) := by
    rw [Real.log_prod fun k _ ↦ (div_pos (add_pos hposN (hinter.sq_mu_pos k))
      (add_pos hposN (hinter.sq_lam_pos (k + 1)))).ne']
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hn : ∀ a : ℝ, 0 < a → ‖(a : ℂ) - c‖ = lam N ^ 2 + a := fun a ha ↦ by
      dsimp [c]; rw [sub_neg_eq_add, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (add_pos ha hposN), add_comm]
    rw [hn _ (hinter.sq_mu_pos k), hn _ (hinter.sq_lam_pos (k + 1)),
      Real.log_div (add_pos hposN (hinter.sq_mu_pos k)).ne'
        (add_pos hposN (hinter.sq_lam_pos (k + 1))).ne']
  have hu0 : u 0 = ∑ k ∈ Finset.range N, Real.log (μ k ^ 2 / lam (k + 1) ^ 2) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hn : ∀ a : ℝ, 0 < a → ‖(a : ℂ) - 0‖ = a := fun a ha ↦ by
      rw [sub_zero, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
    rw [hn _ (hinter.sq_mu_pos k), hn _ (hinter.sq_lam_pos (k + 1)),
      Real.log_div (hinter.sq_mu_pos k).ne' (hinter.sq_lam_pos (k + 1)).ne']
  rwa [huc, hu0] at hharn
/-- Harnack product criterion: $\frac{1}{\lambda_N^2} \prod_{k \ge 0}
\frac{\lambda_N^2 + \mu_k^2}{\lambda_N^2 + \lambda_k^2} \to \infty$ holds if and only if
$\sum_{k \ge 0} (\mu_k^2 / \lambda_{k+1}^2 - 1) = \infty$. -/
theorem tendsto_inv_sq_lam_mul_tprod_atTop_iff {lam μ : ℕ → ℝ} (hinter : IsIntertwiningPair lam μ) :
    Tendsto (fun N : ℕ ↦ (1 / lam N ^ 2) *
        ∏' k : ℕ, ((lam N ^ 2 + μ k ^ 2) / (lam N ^ 2 + lam k ^ 2))) atTop atTop ↔
      Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, (μ k ^ 2 / lam (k + 1) ^ 2 - 1)) atTop atTop := by
  let Q : ℕ → ℝ := fun N ↦
    (1 / lam N ^ 2) * ∏' k : ℕ, ((lam N ^ 2 + μ k ^ 2) / (lam N ^ 2 + lam k ^ 2))
  let P_pref : ℕ → ℝ := fun N ↦
    (1 / lam N ^ 2) * ∏ k ∈ Finset.range N, ((lam N ^ 2 + μ k ^ 2) / (lam N ^ 2 + lam k ^ 2))
  let G : ℕ → ℝ := fun N ↦
    ∏ k ∈ Finset.range N, ((lam N ^ 2 + μ k ^ 2) / (lam N ^ 2 + lam (k + 1) ^ 2))
  have hQ_split : ∀ N : ℕ, Q N = P_pref N *
      ∏' j : ℕ, ((lam N ^ 2 + μ (j + N) ^ 2) / (lam N ^ 2 + lam (j + N) ^ 2)) := fun N ↦ by
    dsimp [Q, P_pref]
    rw [mul_assoc, ← (tail_tprod_bounds hinter N).1.hasProd.prod_range_mul.tprod_eq]
  have hQ_iff_pref : Tendsto Q atTop atTop ↔ Tendsto P_pref atTop atTop := by
    refine ⟨fun hQ ↦ Filter.tendsto_atTop_mono (fun N ↦ ?_) hQ, fun hP ↦ ?_⟩
    · rw [hQ_split N]; exact mul_le_of_le_one_right (mul_nonneg (by positivity)
        (Finset.prod_nonneg fun k _ ↦ div_nonneg (by positivity) (by positivity)))
        (tail_tprod_bounds hinter N).2.2
    · refine Filter.tendsto_atTop_mono (fun N ↦ ?_) (hP.atTop_mul_const (Real.exp_pos (-2)))
      rw [hQ_split N]; exact mul_le_mul_of_nonneg_left (tail_tprod_bounds hinter N).2.1
        (mul_nonneg (by positivity) (Finset.prod_nonneg fun k _ ↦
          div_nonneg (by positivity) (by positivity)))
  have hpref_iff_G : Tendsto P_pref atTop atTop ↔ Tendsto G atTop atTop := by
    have hpos0 := hinter.sq_lam_pos 0; refine ⟨fun hP ↦ ?_, fun hG ↦ ?_⟩
    · refine Filter.tendsto_atTop_mono' atTop ?_ (hP.const_mul_atTop (half_pos hpos0))
      filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      dsimp [P_pref]; rw [inv_sq_lam_mul_prod_reindex hinter hN, ← mul_assoc]
      exact mul_le_of_le_one_left (Finset.prod_nonneg fun k _ ↦
        div_nonneg (by positivity) (by positivity))
        (by rw [div_mul_div_cancel₀ two_ne_zero, div_le_one (by linarith [hinter.sq_lam_pos N])]
            linarith [hinter.sq_lam_pos N])
    · refine Filter.tendsto_atTop_mono' atTop ?_ (hG.const_mul_atTop (div_pos one_pos hpos0))
      filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      dsimp [P_pref]; rw [inv_sq_lam_mul_prod_reindex hinter hN]
      exact mul_le_mul_of_nonneg_right
        (by rw [div_le_div_iff₀ hpos0 (by linarith [hinter.sq_lam_pos N])]
            linarith [hinter.strictAnti_sq_lam.antitone (Nat.zero_le N)])
        (Finset.prod_nonneg fun k _ ↦ div_nonneg (by positivity) (by positivity))
  have hG_iff_logG : Tendsto G atTop atTop ↔ Tendsto (fun N : ℕ ↦ Real.log (G N)) atTop atTop :=
    ⟨fun hG ↦ Real.tendsto_log_atTop.comp hG, fun hlog ↦
      (Real.tendsto_exp_atTop.comp hlog).congr fun N ↦ Real.exp_log (Finset.prod_pos fun k _ ↦
        div_pos (add_pos (hinter.sq_lam_pos N) (hinter.sq_mu_pos k))
          (add_pos (hinter.sq_lam_pos N) (hinter.sq_lam_pos (k + 1))))⟩
  have hlogG_iff_u0 : Tendsto (fun N : ℕ ↦ Real.log (G N)) atTop atTop ↔
      Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, Real.log (μ k ^ 2 / lam (k + 1) ^ 2))
        atTop atTop := by
    refine ⟨fun hL ↦ Filter.tendsto_atTop_mono (fun N ↦ (harnack_log_prod_bounds hinter N).1)
      (hL.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 3)), fun hu0 ↦ ?_⟩
    have hm := Filter.tendsto_atTop_mono (fun N ↦ (harnack_log_prod_bounds hinter N).2) hu0
    exact (hm.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 3)).congr fun N ↦ by ring
  have hu0_iff_d : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, Real.log (μ k ^ 2 / lam (k + 1) ^ 2))
      atTop atTop ↔
      Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, (μ k ^ 2 / lam (k + 1) ^ 2 - 1)) atTop atTop := by
    let d : ℕ → ℝ := fun k ↦ μ k ^ 2 / lam (k + 1) ^ 2 - 1
    have hd_nonneg : ∀ k : ℕ, 0 ≤ d k := fun k ↦ sub_nonneg.mpr
      ((one_le_div (hinter.sq_lam_pos (k + 1))).mpr (hinter.sq_lam_succ_lt_sq_mu k).le)
    simp_rw [show ∀ k : ℕ, Real.log (μ k ^ 2 / lam (k + 1) ^ 2) = Real.log (1 + d k) from
      fun k ↦ by dsimp [d]; ring_nf]
    rw [← not_summable_iff_tendsto_nat_atTop_of_nonneg
        (fun k ↦ Real.log_nonneg (by linarith [hd_nonneg k])),
      ← not_summable_iff_tendsto_nat_atTop_of_nonneg hd_nonneg]
    refine not_congr ⟨fun hsum_l ↦ ?_, Real.summable_log_one_add_of_summable⟩
    have h2 : Summable (fun k : ℕ ↦ 2 * d k / (d k + 2)) :=
      Summable.of_nonneg_of_le (fun k ↦ div_nonneg (by linarith [hd_nonneg k])
        (by linarith [hd_nonneg k])) (fun k ↦ Real.le_log_one_add_of_nonneg (hd_nonneg k)) hsum_l
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp
      (h2.tendsto_atTop_zero.eventually (Iio_mem_nhds one_pos))
    rw [← summable_nat_add_iff M]
    refine Summable.of_nonneg_of_le (fun j ↦ hd_nonneg (j + M)) (fun j ↦ ?_)
      (((summable_nat_add_iff M).mpr hsum_l).mul_left 2)
    have hlt1 := hM (j + M) (Nat.le_add_left M j)
    rw [div_lt_one (by linarith [hd_nonneg (j + M)])] at hlt1
    have hhalf : d (j + M) / 2 ≤ 2 * d (j + M) / (d (j + M) + 2) := by
      rw [div_le_div_iff₀ two_pos (by linarith [hd_nonneg (j + M)])]; nlinarith [hd_nonneg (j + M)]
    linarith [Real.le_log_one_add_of_nonneg (hd_nonneg (j + M))]
  exact hQ_iff_pref.trans (hpref_iff_G.trans (hG_iff_logG.trans (hlogG_iff_u0.trans hu0_iff_d)))
/-- Non-summability of $a_k / \lambda_k^4$ is equivalent to partial sums tending to $+\infty$. -/
theorem not_summable_borgWeight_div_pow_four_iff_tendsto {lam μ : ℕ → ℝ}
    (hinter : IsIntertwiningPair lam μ) :
    ¬ Summable (fun k : ℕ ↦ borgWeight lam μ k / lam k ^ 4) ↔
      Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, borgWeight lam μ k / lam k ^ 4) atTop atTop :=
  not_summable_iff_tendsto_nat_atTop_of_nonneg fun k ↦
    div_nonneg (borgWeight_pos hinter k).le (by positivity)
/-- Second trivial-kernel condition: when $\sum_{j \ge 0} (1 - \mu_j^2 / \lambda_j^2) = \infty$,
$\sum_{k \ge 0} a_k / \lambda_k^4 = \infty$ (i.e. non-summable) holds if and only if
$\sum_{k \ge 0} (\mu_k^2 / \lambda_{k+1}^2 - 1) = \infty$. -/
theorem not_summable_borgWeight_div_pow_four_iff {lam μ : ℕ → ℝ}
    (hinter : IsIntertwiningPair lam μ) (hlam : Tendsto (fun k : ℕ ↦ lam k ^ 2) atTop (𝓝 0))
    (hker1 : Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range N, (1 - μ j ^ 2 / lam j ^ 2)) atTop atTop) :
    ¬ Summable (fun k : ℕ ↦ borgWeight lam μ k / lam k ^ 4) ↔
      Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, (μ k ^ 2 / lam (k + 1) ^ 2 - 1)) atTop atTop := by
  have htsum1 := (tsum_borgWeight_div_sq_lam_eq_one_iff hinter hlam).mpr hker1
  let Q : ℕ → ℝ := fun N ↦
    (1 / lam N ^ 2) * ∏' k : ℕ, ((lam N ^ 2 + μ k ^ 2) / (lam N ^ 2 + lam k ^ 2))
  have hnn : ∀ N k : ℕ, 0 ≤ borgWeight lam μ k / (lam k ^ 2 * (lam N ^ 2 + lam k ^ 2)) :=
    fun N k ↦ div_nonneg (borgWeight_pos hinter k).le (mul_nonneg (hinter.sq_lam_pos k).le
      (by linarith [hinter.sq_lam_pos k, hinter.sq_lam_pos N]))
  have hQ_eq : ∀ N : ℕ, Q N =
      ∑' k : ℕ, borgWeight lam μ k / (lam k ^ 2 * (lam N ^ 2 + lam k ^ 2)) := fun N ↦ by
    have hposN := hinter.sq_lam_pos N
    have hs1 := summable_borgWeight_div_sq_lam hinter
    have hs2 : Summable (fun k : ℕ ↦ borgWeight lam μ k / (lam k ^ 2 + lam N ^ 2)) :=
      Summable.of_nonneg_of_le
        (fun k ↦ div_nonneg (borgWeight_pos hinter k).le (by linarith [hinter.sq_lam_pos k]))
        (fun k ↦ div_le_div_of_nonneg_left (borgWeight_pos hinter k).le (hinter.sq_lam_pos k)
          (by linarith)) hs1
    have hdiff : 1 - ∑' k : ℕ, borgWeight lam μ k / (lam k ^ 2 + lam N ^ 2) =
        lam N ^ 2 * ∑' k : ℕ, borgWeight lam μ k / (lam k ^ 2 * (lam N ^ 2 + lam k ^ 2)) := by
      rw [← htsum1, ← hs1.tsum_sub hs2, ← tsum_mul_left]; refine tsum_congr fun k ↦ ?_
      have hk0 := hinter.lam_ne_zero k
      have hkN : lam k ^ 2 + lam N ^ 2 ≠ 0 := by linarith [hinter.sq_lam_pos k]
      have hNk : lam N ^ 2 + lam k ^ 2 ≠ 0 := by linarith [hinter.sq_lam_pos k]
      field_simp [hk0, hkN, hNk]; ring
    dsimp [Q]; rw [show (∏' k : ℕ, ((lam N ^ 2 + μ k ^ 2) / (lam N ^ 2 + lam k ^ 2))) =
        ∏' k : ℕ, ((μ k ^ 2 + lam N ^ 2) / (lam k ^ 2 + lam N ^ 2)) from
        tprod_congr fun k ↦ by ring, (real_tprod_shift_eq_one_sub_tsum hinter hlam hposN).2,
      hdiff, ← mul_assoc, one_div_mul_cancel hposN.ne', one_mul]
  rw [← tendsto_inv_sq_lam_mul_tprod_atTop_iff hinter]
  change ¬ Summable (fun k : ℕ ↦ borgWeight lam μ k / lam k ^ 4) ↔ Tendsto Q atTop atTop
  refine ⟨fun hnsum ↦ ?_, fun hQtend hsum4 ↦ ?_⟩
  · rw [not_summable_borgWeight_div_pow_four_iff_tendsto hinter, Filter.tendsto_atTop] at hnsum
    rw [Filter.tendsto_atTop]; intro B
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (hnsum (B + 1))
    have hfin_lim : Tendsto
        (fun N : ℕ ↦ ∑ k ∈ Finset.range M,
          borgWeight lam μ k / (lam k ^ 2 * (lam N ^ 2 + lam k ^ 2)))
        atTop (𝓝 (∑ k ∈ Finset.range M, borgWeight lam μ k / lam k ^ 4)) :=
      tendsto_finsetSum _ fun k _ ↦ by
        have hk4 : lam k ^ 2 * (0 + lam k ^ 2) = lam k ^ 4 := by ring
        rw [← hk4]; exact tendsto_const_nhds.div
          (tendsto_const_nhds.mul (hlam.add tendsto_const_nhds))
          (by rw [hk4]; exact pow_ne_zero 4 (hinter.lam_ne_zero k))
    filter_upwards [hfin_lim.eventually (Ioi_mem_nhds (by linarith [hM M le_rfl] : B < _))]
      with N hN
    have hsN := Summable.of_nonneg_of_le (hnn N) (fun k ↦ by
      rw [div_div]; exact div_le_div_of_nonneg_left (borgWeight_pos hinter k).le
        (mul_pos (hinter.sq_lam_pos k) (hinter.sq_lam_pos N))
        (mul_le_mul_of_nonneg_left (by linarith [hinter.sq_lam_pos k]) (hinter.sq_lam_pos k).le))
      ((summable_borgWeight_div_sq_lam hinter).div_const (lam N ^ 2))
    rw [hQ_eq N]; exact (le_of_lt hN).trans (hsN.sum_le_tsum (Finset.range M) fun k _ ↦ hnn N k)
  · have hQ_le : ∀ N : ℕ, Q N ≤ ∑' k : ℕ, borgWeight lam μ k / lam k ^ 4 := fun N ↦ by
      rw [hQ_eq N]
      have hterm_le : ∀ k : ℕ, borgWeight lam μ k / (lam k ^ 2 * (lam N ^ 2 + lam k ^ 2)) ≤
          borgWeight lam μ k / lam k ^ 4 := fun k ↦ by
        rw [show lam k ^ 4 = lam k ^ 2 * lam k ^ 2 by ring]
        exact div_le_div_of_nonneg_left (borgWeight_pos hinter k).le
          (mul_pos (hinter.sq_lam_pos k) (hinter.sq_lam_pos k))
          (mul_le_mul_of_nonneg_left (by linarith [hinter.sq_lam_pos N]) (hinter.sq_lam_pos k).le)
      exact (Summable.of_nonneg_of_le (hnn N) hterm_le hsum4).tsum_le_tsum hterm_le hsum4
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      (Filter.tendsto_atTop.mp hQtend ((∑' k : ℕ, borgWeight lam μ k / lam k ^ 4) + 1))
    linarith [hN N le_rfl, hQ_le N]
/-- Partial-sum divergence form of the second trivial-kernel condition. -/
theorem tendsto_sum_borgWeight_div_pow_four_atTop_iff {lam μ : ℕ → ℝ}
    (hinter : IsIntertwiningPair lam μ) (hlam : Tendsto (fun k : ℕ ↦ lam k ^ 2) atTop (𝓝 0))
    (hker1 : Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range N, (1 - μ j ^ 2 / lam j ^ 2)) atTop atTop) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, borgWeight lam μ k / lam k ^ 4) atTop atTop ↔
      Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, (μ k ^ 2 / lam (k + 1) ^ 2 - 1)) atTop atTop :=
  (not_summable_borgWeight_div_pow_four_iff_tendsto hinter).symm.trans
    (not_summable_borgWeight_div_pow_four_iff hinter hlam hker1)
end Papers.arxiv_2203_10650
end
