module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Saubhagyalaxmi Singh, "New Generalized Geometric Difference Sequence Spaces",
   arXiv:2211.00284 (v1), https://arxiv.org/abs/2211.00284. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2211_00284.Topological
public import PaperLib.Analysis.SequenceSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Geometric α- and β-Duals of Generalized Geometric Difference Sequence Spaces

This module formalizes Section 5 ("Dual Spaces") of Saubhagyalaxmi Singh, *"New Generalized
Geometric Difference Sequence Spaces"* (`arXiv:2211.00284v1`):

* Geometric $\alpha$-dual $X^\alpha_G$ (`geomAlphaDual`) and $\beta$-dual $X^\beta_G$
  (`geomBetaDual`) over $\mathbb{C}(G)$, together with the de la Vallée-Poussin difference spaces
  $V_p^\lambda(\Delta_G^m)$ (`MemGeomVpDiffP`), $V_\infty^\lambda(\Delta_G^m)$
  (`MemGeomVpDiffBounded`), the head-truncation operator $u$ (`headTrunc`), and the truncated spaces
  $u V_p^\lambda(\Delta_G^m)$ (`MemGeomHeadTruncVpDiffP`) and $u V_\infty^\lambda(\Delta_G^m)$
  (`MemGeomHeadTruncVpDiffBounded`).
* Universal block-partition growth bound for $u V_\infty^\lambda(\Delta_G^{m+1})$
  (`bddAbove_inv_succ_mul_norm_seqDiffIter_of_memGeomHeadTrunc`) and iterated difference bound
  (`bddAbove_inv_pow_mul_norm_of_bddAbove_inv_succ_mul_diff`).
* Explicit sublinear de la Vallée-Poussin weight counterexample
  ($\lambda_n = \lfloor n^{1/4} \rfloor + 1$) showing that the unguarded growth bound in terms of
  $\lambda_k^{-1}$ and the dual characterization fail without linear lower growth
  $\lambda_k \ge c(k + 1)$ (`exists_sublinear_vpWeight_counterexample_lemma5_1`), followed by the
  repaired bounds under linear lower growth
  (`bddAbove_inv_lam_mul_norm_seqDiffIter_of_linearGrowth`,
  `bddAbove_inv_lam_pow_mul_norm_of_linearGrowth`).
* Exact $\alpha$-dual characterizations
  $[u V_\infty^\lambda(\Delta_G^{m+1})]^\alpha = [V_\infty^\lambda(\Delta_G^{m+1})]^\alpha =
  \{a : \sum_{k=0}^\infty \lambda_k^{m+1} \|\log_G a_k\| < \infty\}$
  (`geomAlphaDual_headTruncVpDiffBounded_eq`, `geomAlphaDual_vpDiffBounded_eq_headTrunc`,
  `geomAlphaDual_vpDiffBounded_eq`).

## Main declarations

* `geomAlphaDual`, `geomBetaDual`: geometric $\alpha$- and $\beta$-duals in `ℂ(G)`.
* `MemGeomVpDiffP`, `MemGeomVpDiffBounded`, `headTrunc`, `MemGeomHeadTruncVpDiffP`,
  `MemGeomHeadTruncVpDiffBounded`: spaces $V_p^\lambda(\Delta_G^m)$, $V_\infty^\lambda(\Delta_G^m)$,
  $u V_p^\lambda(\Delta_G^m)$, and $u V_\infty^\lambda(\Delta_G^m)$.
* `bddAbove_inv_succ_mul_norm_seqDiffIter_of_memGeomHeadTrunc`,
  `bddAbove_inv_pow_mul_norm_of_bddAbove_inv_succ_mul_diff`: universal growth bounds.
* `exists_sublinear_vpWeight_counterexample_lemma5_1`: counterexample for sublinear weights.
* `bddAbove_inv_lam_mul_norm_seqDiffIter_of_linearGrowth`,
  `bddAbove_inv_lam_pow_mul_norm_of_linearGrowth`: repaired growth bounds for linear weights.
* `geomAlphaDual_headTruncVpDiffBounded_eq`, `geomAlphaDual_headTruncCesaroDiffBounded_eq`,
  `geomAlphaDual_vpDiffBounded_eq_headTrunc`, `geomAlphaDual_vpDiffBounded_eq`: $\alpha$-dual
  theorems.

## Source correspondence

* Section 5, geometric $\alpha$- and $\beta$-duals (lines 629–635): `geomAlphaDual`,
  `geomBetaDual`.
* Section 5, $V_p^\lambda(\Delta_G^m)$, $V_\infty^\lambda(\Delta_G^m)$, $u V_p^\lambda(\Delta_G^m)$,
  and $u V_\infty^\lambda(\Delta_G^m)$ (lines 638–656): `MemGeomVpDiffP`,
  `MemGeomVpDiffBounded`, `headTrunc`, `MemGeomHeadTruncVpDiffP`,
  `MemGeomHeadTruncVpDiffBounded`.
* Section 5, Lemma, Corollary, and Lemma (lines
  657–712): `bddAbove_inv_succ_mul_norm_seqDiffIter_of_memGeomHeadTrunc`,
  `bddAbove_inv_pow_mul_norm_of_bddAbove_inv_succ_mul_diff`,
  `exists_sublinear_vpWeight_counterexample_lemma5_1`,
  `bddAbove_inv_lam_mul_norm_seqDiffIter_of_linearGrowth`,
  `bddAbove_inv_lam_pow_mul_norm_of_linearGrowth`.
* Section 5, $\alpha$-dual theorems (lines 713–779): `geomAlphaDual_headTruncVpDiffBounded_eq`,
  `geomAlphaDual_headTruncCesaroDiffBounded_eq`, `geomAlphaDual_vpDiffBounded_eq_headTrunc`,
  `geomAlphaDual_vpDiffBounded_eq`.

## Formalization Notes

* Lemma, the subsequent lemma, and the first $\alpha$-dual theorem
  (lines 657–754) assume only a general de la Vallée-Poussin weight $\lambda$, estimating
  $\sum_{k \in I_n} \Delta_G^m x_k$ as if $I_n = [1, n]$ and invoking
  $e^{(\lambda_n)^{-1}} \le e^{(\lambda_n - 1)^{-1}}$ in the wrong direction. For the sublinear
  weight $\lambda_n = \lfloor n^{1/4} \rfloor + 1$, the sequence $x_k = e_G(k^{3/4})$ lies in
  $u V_\infty^\lambda(\Delta_G^1)$ while $\lambda_k^{-1} \|\log_G x_k\| \asymp k^{1/2}$ is
  unbounded, and $a_k = e_G((k + 1)^{-7/4})$ satisfies $\sum \lambda_k \|\log_G a_k\| < \infty$
  yet $a \notin [u V_\infty^\lambda(\Delta_G^1)]^\alpha$
  (`exists_sublinear_vpWeight_counterexample_lemma5_1`). Adding the linear lower-growth condition
  $\exists c > 0,\ \forall k,\ c(k + 1) \le \lambda_k$ repairs all three statements.
-/

public section

noncomputable section

open Filter Finset GeometricCalculus GeometricComplex
open scoped Topology

namespace Papers.arxiv_2211_00284

/-! ### Geometric α- and β-Duals and Bounded Difference Spaces -/

/-- The geometric $\alpha$-dual $X^\alpha_G$ of a set $X$ of geometric complex sequences: all
sequences $a$ such that ${}_G\sum_{k=0}^\infty |a_k \odot x_k|^G < \infty$ for every $x \in X$. -/
@[expose] def geomAlphaDual (X : Set (ℕ → GeometricComplex)) : Set (ℕ → GeometricComplex) :=
  {a | ∀ x ∈ X, SequenceSpace.MemL1Seq fun k ↦ a k * x k}

/-- Definitional formula for `geomAlphaDual`. -/
theorem geomAlphaDual_def (X : Set (ℕ → GeometricComplex)) :
    geomAlphaDual X = {a | ∀ x ∈ X, SequenceSpace.MemL1Seq fun k ↦ a k * x k} := rfl

/-- Membership characterization of `geomAlphaDual` in terms of summability of complex norms. -/
@[simp, grind =]
theorem mem_geomAlphaDual_iff {X : Set (ℕ → GeometricComplex)} {a : ℕ → GeometricComplex} :
    a ∈ geomAlphaDual X ↔ ∀ x ∈ X, Summable fun k ↦ ‖(a k * x k).toComplex‖ := by
  simp [geomAlphaDual, SequenceSpace.memL1Seq_def]

/-- Taking the geometric $\alpha$-dual is order-reversing (`X ⊆ Y → Y^α_G ⊆ X^α_G`). -/
theorem geomAlphaDual_antitone : Antitone geomAlphaDual :=
  fun _ _ hXY _ ha x hx ↦ ha x (hXY hx)

/-- The geometric $\beta$-dual $X^\beta_G$ of a set $X$ of geometric complex sequences: all
sequences $a$ such that ${}_G\sum_{k=0}^\infty a_k \odot x_k$ converges in `ℂ(G)` for every
$x \in X$. -/
@[expose] def geomBetaDual (X : Set (ℕ → GeometricComplex)) : Set (ℕ → GeometricComplex) :=
  SequenceSpace.betaDual X

/-- Definitional formula for `geomBetaDual`. -/
theorem geomBetaDual_def (X : Set (ℕ → GeometricComplex)) :
    geomBetaDual X = SequenceSpace.betaDual X := rfl

/-- Membership characterization of `geomBetaDual`. -/
@[simp, grind =]
theorem mem_geomBetaDual_iff {X : Set (ℕ → GeometricComplex)} {a : ℕ → GeometricComplex} :
    a ∈ geomBetaDual X ↔ ∀ x ∈ X, SequenceSpace.MemCSSeq fun k ↦ a k * x k :=
  SequenceSpace.mem_betaDual_iff

/-- Taking the geometric $\beta$-dual is order-reversing (`X ⊆ Y → Y^β_G ⊆ X^β_G`). -/
theorem geomBetaDual_antitone : Antitone geomBetaDual :=
  SequenceSpace.betaDual_antitone

/-- Every element of $X^\alpha_G$ belongs to $X^\beta_G$ (`X^α_G ⊆ X^β_G`). -/
theorem geomAlphaDual_subset_geomBetaDual (X : Set (ℕ → GeometricComplex)) :
    geomAlphaDual X ⊆ geomBetaDual X := by
  intro _ ha
  rw [mem_geomBetaDual_iff]
  exact fun x hx ↦ (ha x hx).memCSSeq

/-- Bounded de la Vallée-Poussin `m`-th order geometric difference space
$V_\infty^\lambda(\Delta_G^m)$: sequences $x$ whose de la Vallée-Poussin means of
$\Delta_G^m x$ are norm-bounded. -/
@[expose] def MemGeomVpDiffBounded (lam : ℕ → ℝ) (m : ℕ) (x : ℕ → GeometricComplex) : Prop :=
  BddAbove (Set.range fun n ↦
    ‖vpMean lam (fun i ↦ seqDiffIter m (fun j ↦ (x j).toComplex) i) n‖)

/-- Definitional formula for `MemGeomVpDiffBounded`. -/
theorem memGeomVpDiffBounded_def (lam : ℕ → ℝ) (m : ℕ) (x : ℕ → GeometricComplex) :
    MemGeomVpDiffBounded lam m x ↔
      BddAbove (Set.range fun n ↦
        ‖vpMean lam (fun i ↦ seqDiffIter m (fun j ↦ (x j).toComplex) i) n‖) := Iff.rfl

/-- Characterization of `MemGeomVpDiffBounded` in terms of geometric modulus values in `ℝ(G)`. -/
theorem memGeomVpDiffBounded_iff_bddAbove_val_gnorm {lam : ℕ → ℝ} {m : ℕ}
    {x : ℕ → GeometricComplex} :
    MemGeomVpDiffBounded lam m x ↔
      BddAbove (Set.range fun n ↦
        (gnorm (geomVpMean lam (fun i ↦ seqDiffIter m x i) n)).val) := by
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨Real.exp C, ?_⟩
    rintro _ ⟨n, rfl⟩
    simpa [val_gnorm, toComplex_geomVpMean, toComplex_seqDiffIter] using
      Real.exp_le_exp.2 (hC ⟨n, rfl⟩)
  · rintro ⟨B, hB⟩
    have hB1 : 1 ≤ B :=
      (one_le_val_gnorm (geomVpMean lam (fun i ↦ seqDiffIter m x i) 0)).trans (hB ⟨0, rfl⟩)
    have hBpos : 0 < B := lt_of_lt_of_le zero_lt_one hB1
    refine ⟨Real.log B, ?_⟩
    rintro _ ⟨n, rfl⟩
    have hn := hB ⟨n, rfl⟩
    simp only [val_gnorm, toComplex_geomVpMean, toComplex_seqDiffIter] at hn
    exact (Real.le_log_iff_exp_le hBpos).2 hn

/-- The head-truncation operator $u(x) = (0_G, \dots, 0_G, x_m, x_{m+1}, \dots)$ setting the
first `m` coordinates to the geometric zero $0_G$. -/
@[expose] def headTrunc (m : ℕ) (x : ℕ → GeometricComplex) : ℕ → GeometricComplex :=
  fun k ↦ if k < m then 0 else x k

/-- Definitional formula for `headTrunc`. -/
theorem headTrunc_def (m : ℕ) (x : ℕ → GeometricComplex) :
    headTrunc m x = fun k ↦ if k < m then 0 else x k := rfl

/-- Evaluation of `headTrunc` at index `k`. -/
@[simp, grind =]
theorem headTrunc_apply (m : ℕ) (x : ℕ → GeometricComplex) (k : ℕ) :
    headTrunc m x k = if k < m then 0 else x k := rfl

/-- For `k < m`, `headTrunc m x k = 0`. -/
theorem headTrunc_of_lt {m k : ℕ} (x : ℕ → GeometricComplex) (hk : k < m) :
    headTrunc m x k = 0 :=
  ite_eq_left_iff.mpr fun h ↦ (h hk).elim

/-- For `m ≤ k`, `headTrunc m x k = x k`. -/
theorem headTrunc_of_le {m k : ℕ} (x : ℕ → GeometricComplex) (hk : m ≤ k) :
    headTrunc m x k = x k :=
  ite_eq_right_iff.mpr fun h ↦ (not_lt.2 hk h).elim

/-- Zero-order head truncation is the identity operator. -/
@[simp, grind =]
theorem headTrunc_zero (x : ℕ → GeometricComplex) : headTrunc 0 x = x := by
  ext k; simp

/-- De la Vallée-Poussin `m`-th order geometric difference sequence space
$V_p^\lambda(\Delta_G^m)$ (`main.tex`, line 646): sequences $x$ whose `p n`-th power block means
$\|\mathrm{vpMean}_\lambda(\Delta^m \log_G x)_n\|^{p_n}$ are summable. -/
@[expose] def MemGeomVpDiffP (lam p : ℕ → ℝ) (m : ℕ) (x : ℕ → GeometricComplex) : Prop :=
  Summable fun n : ℕ ↦ ‖vpMean lam (fun i ↦ seqDiffIter m (fun j ↦ (x j).toComplex) i) n‖ ^ p n

/-- Definitional formula for `MemGeomVpDiffP`. -/
theorem memGeomVpDiffP_def (lam p : ℕ → ℝ) (m : ℕ) (x : ℕ → GeometricComplex) :
    MemGeomVpDiffP lam p m x ↔
      Summable fun n : ℕ ↦
        ‖vpMean lam (fun i ↦ seqDiffIter m (fun j ↦ (x j).toComplex) i) n‖ ^ p n := Iff.rfl

/-- Every sequence in $V_p^\lambda(\Delta_G^m)$ (with `0 < p n` for all `n`) lies in
$V_\infty^\lambda(\Delta_G^m)$. -/
theorem memGeomVpDiffBounded_of_memGeomVpDiffP {lam p : ℕ → ℝ} (hp0 : ∀ n, 0 < p n)
    {m : ℕ} {x : ℕ → GeometricComplex} (hx : MemGeomVpDiffP lam p m x) :
    MemGeomVpDiffBounded lam m x := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hx.tendsto_atTop_zero.eventually (gt_mem_nhds zero_lt_one))
  refine ⟨max 1 ((Finset.range (N + 1)).sup' Finset.nonempty_range_add_one fun n ↦
    ‖vpMean lam (fun i ↦ seqDiffIter m (fun j ↦ (x j).toComplex) i) n‖), ?_⟩
  rintro _ ⟨n, rfl⟩
  by_cases hn : N ≤ n
  · refine le_max_of_le_left ?_
    by_contra hgt
    push Not at hgt
    have hpow : 1 < ‖vpMean lam (fun i ↦ seqDiffIter m (fun j ↦ (x j).toComplex) i) n‖ ^ p n :=
      Real.one_lt_rpow hgt (hp0 n)
    linarith [hN n hn]
  · exact le_max_of_le_right (Finset.le_sup' (fun k ↦
      ‖vpMean lam (fun i ↦ seqDiffIter m (fun j ↦ (x j).toComplex) i) k‖)
      (Finset.mem_range.2 (by omega)))

/-- Head-truncated bounded de la Vallée-Poussin `m`-th order geometric difference space
$u V_\infty^\lambda(\Delta_G^m)$: sequences in $V_\infty^\lambda(\Delta_G^m)$ vanishing on the
first `m` coordinates. -/
@[expose] def MemGeomHeadTruncVpDiffBounded (lam : ℕ → ℝ) (m : ℕ)
    (x : ℕ → GeometricComplex) : Prop :=
  MemGeomVpDiffBounded lam m x ∧ ∀ k < m, x k = 0

/-- Definitional formula for `MemGeomHeadTruncVpDiffBounded`. -/
theorem memGeomHeadTruncVpDiffBounded_def (lam : ℕ → ℝ) (m : ℕ) (x : ℕ → GeometricComplex) :
    MemGeomHeadTruncVpDiffBounded lam m x ↔
      MemGeomVpDiffBounded lam m x ∧ ∀ k < m, x k = 0 := Iff.rfl

/-- Head-truncated de la Vallée-Poussin `m`-th order geometric difference space
$u V_p^\lambda(\Delta_G^m)$ (`main.tex`, line 651): sequences in $V_p^\lambda(\Delta_G^m)$
vanishing on the first `m` coordinates. -/
@[expose] def MemGeomHeadTruncVpDiffP (lam p : ℕ → ℝ) (m : ℕ) (x : ℕ → GeometricComplex) : Prop :=
  MemGeomVpDiffP lam p m x ∧ ∀ k < m, x k = 0

/-- Definitional formula for `MemGeomHeadTruncVpDiffP`. -/
theorem memGeomHeadTruncVpDiffP_def (lam p : ℕ → ℝ) (m : ℕ) (x : ℕ → GeometricComplex) :
    MemGeomHeadTruncVpDiffP lam p m x ↔
      MemGeomVpDiffP lam p m x ∧ ∀ k < m, x k = 0 := Iff.rfl

/-- Inclusion $u V_p^\lambda(\Delta_G^m) \subseteq u V_\infty^\lambda(\Delta_G^m)$ for strictly
positive exponents `0 < p n`. -/
theorem MemGeomHeadTruncVpDiffP.memGeomHeadTruncVpDiffBounded {lam p : ℕ → ℝ} (hp0 : ∀ n, 0 < p n)
    {m : ℕ} {x : ℕ → GeometricComplex} (hx : MemGeomHeadTruncVpDiffP lam p m x) :
    MemGeomHeadTruncVpDiffBounded lam m x :=
  ⟨memGeomVpDiffBounded_of_memGeomVpDiffP hp0 hx.1, hx.2⟩

private theorem seqDiffIter_headTrunc_eq_of_ge {m j : ℕ} (x : ℕ → GeometricComplex) (hj : m ≤ j) :
    seqDiffIter m (fun i ↦ (headTrunc m x i).toComplex) j =
      seqDiffIter m (fun i ↦ (x i).toComplex) j := by
  rw [seqDiffIter_eq_sum_choose, seqDiffIter_eq_sum_choose]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [headTrunc_of_le x (by omega)]

/-- For any de la Vallée-Poussin weight `lam`, `headTrunc m x` belongs to
$u V_\infty^\lambda(\Delta_G^m)$ if and only if $x \in V_\infty^\lambda(\Delta_G^m)$. -/
theorem memGeomHeadTruncVpDiffBounded_headTrunc_iff {lam : ℕ → ℝ}
    (hlam : IsValleePoussinWeight lam) {m : ℕ} {x : ℕ → GeometricComplex} :
    MemGeomHeadTruncVpDiffBounded lam m (headTrunc m x) ↔ MemGeomVpDiffBounded lam m x := by
  refine ⟨fun h ↦ ?_, fun hx ↦ ⟨?_, fun k hk ↦ headTrunc_of_lt x hk⟩⟩
  all_goals
    set f : ℕ → ℂ := fun i ↦ seqDiffIter m (fun j ↦ (headTrunc m x j).toComplex) i
    set g : ℕ → ℂ := fun i ↦ seqDiffIter m (fun j ↦ (x j).toComplex) i
    set D : ℝ := ∑ i ∈ Finset.range m, ‖f i - g i‖
    have hdiff : ∀ n : ℕ, ‖vpMean lam f n - vpMean lam g n‖ ≤ D := by
      intro n
      rw [← vpMean_sub, vpMean_def, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.2 (hlam.nonneg n))]
      have hsum : ∑ i ∈ vpBlock lam n, ‖f i - g i‖ ≤ D := by
        calc ∑ i ∈ vpBlock lam n, ‖f i - g i‖
            ≤ ∑ i ∈ Finset.range (n + 1), ‖f i - g i‖ :=
              Finset.sum_le_sum_of_subset_of_nonneg
                (fun i hi ↦ Finset.mem_range.2 (Nat.lt_succ_of_le (le_of_mem_vpBlock hi)))
                (fun _ _ _ ↦ norm_nonneg _)
          _ ≤ ∑ i ∈ Finset.range (max (n + 1) m), ‖f i - g i‖ :=
              Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.range_mono (le_max_left _ _)) (fun _ _ _ ↦ norm_nonneg _)
          _ = D := by
              symm
              refine Finset.sum_subset (Finset.range_mono (le_max_right _ _)) fun i _ hi ↦ ?_
              rw [Finset.mem_range, not_lt] at hi
              rw [norm_eq_zero, sub_eq_zero]
              exact seqDiffIter_headTrunc_eq_of_ge x hi
      calc (lam n)⁻¹ * ‖∑ i ∈ vpBlock lam n, (f i - g i)‖
          ≤ (lam n)⁻¹ * ∑ i ∈ vpBlock lam n, ‖f i - g i‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.2 (hlam.nonneg n))
        _ ≤ 1 * D :=
            mul_le_mul (inv_le_one_of_one_le₀ (hlam.one_le n)) hsum
              (sum_nonneg fun _ _ ↦ norm_nonneg _) zero_le_one
        _ = D := one_mul D
  · obtain ⟨⟨B, hB⟩, _⟩ := h
    refine ⟨B + D, ?_⟩
    rintro _ ⟨n, rfl⟩
    have hfn : ‖vpMean lam f n‖ ≤ B := hB ⟨n, rfl⟩
    have hgn : ‖vpMean lam g n‖ ≤ ‖vpMean lam f n‖ + ‖vpMean lam f n - vpMean lam g n‖ := by
      rw [norm_sub_rev]
      simpa [sub_eq_add_neg] using norm_add_le (vpMean lam f n) (vpMean lam g n - vpMean lam f n)
    linarith [hdiff n]
  · obtain ⟨B, hB⟩ := hx
    refine ⟨B + D, ?_⟩
    rintro _ ⟨n, rfl⟩
    have hgn : ‖vpMean lam g n‖ ≤ B := hB ⟨n, rfl⟩
    have hfn : ‖vpMean lam f n‖ ≤ ‖vpMean lam g n‖ + ‖vpMean lam f n - vpMean lam g n‖ := by
      simpa [sub_eq_add_neg] using norm_add_le (vpMean lam g n) (vpMean lam f n - vpMean lam g n)
    linarith [hdiff n]

/-! ### Growth Bounds on `u V_∞^λ(Δ_G^{m+1})` and Sublinear-Weight Counterexample -/

private theorem norm_sum_range_le_of_memGeomVpDiffBounded {lam : ℕ → ℝ}
    (hlam : IsValleePoussinWeight lam) {d : ℕ} {z : ℕ → ℂ} {M : ℝ}
    (hM : ∀ r : ℕ, ‖vpMean lam (seqDiffIter d z) r‖ ≤ M) (N : ℕ) :
    ‖∑ j ∈ Finset.range N, seqDiffIter d z j‖ ≤ 2 * M * (N : ℝ) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    cases N with
    | zero => simp
    | succ r =>
      set L := Nat.floor (lam r)
      have hL1 : 1 ≤ L := (Nat.le_floor_iff (hlam.nonneg r)).2 (by exact_mod_cast hlam.one_le r)
      have hL_le : L ≤ r + 1 := Nat.floor_le_of_le (by exact_mod_cast hlam.le_add_one r)
      set a := r + 1 - L
      have ha_lt : a < r + 1 := by omega
      have ha_add : a + L = r + 1 := by omega
      have hblock : vpBlock lam r = Finset.Ico a (r + 1) := by
        ext i
        rw [mem_vpBlock_iff, Finset.mem_Ico, Nat.lt_succ_iff, and_comm (b := i ≤ r)]
        refine and_congr_right fun hir ↦ ?_
        have hsub : a ≤ i ↔ r + 1 - i ≤ L := by omega
        rw [hsub, Nat.le_floor_iff (hlam.nonneg r), Nat.cast_sub (Nat.le_succ_of_le hir),
          Nat.cast_succ]
        constructor <;> intro h <;> linarith
      have hblock_bound : ‖∑ j ∈ Finset.Ico a (r + 1), seqDiffIter d z j‖ ≤ 2 * M * (L : ℝ) := by
        have hsum_eq :
            ∑ j ∈ Finset.Ico a (r + 1), seqDiffIter d z j =
              lam r • vpMean lam (seqDiffIter d z) r := by
          rw [← hblock, vpMean_def, smul_smul, mul_inv_cancel₀ (hlam.ne_zero r), one_smul]
        have hlam_le : lam r ≤ 2 * (L : ℝ) := by
          have h1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1
          have hlt : lam r < (L : ℝ) + 1 := Nat.lt_floor_add_one (lam r)
          linarith
        calc ‖∑ j ∈ Finset.Ico a (r + 1), seqDiffIter d z j‖
            = lam r * ‖vpMean lam (seqDiffIter d z) r‖ := by
              rw [hsum_eq, norm_smul, Real.norm_of_nonneg (hlam.nonneg r)]
          _ ≤ lam r * M := mul_le_mul_of_nonneg_left (hM r) (hlam.nonneg r)
          _ ≤ (2 * (L : ℝ)) * M := mul_le_mul_of_nonneg_right hlam_le hM0
          _ = 2 * M * (L : ℝ) := by ring
      have hsplit := Finset.sum_range_add_sum_Ico (fun j ↦ seqDiffIter d z j) (by omega : a ≤ r + 1)
      rw [← hsplit]
      calc ‖(∑ j ∈ Finset.range a, seqDiffIter d z j) +
              ∑ j ∈ Finset.Ico a (r + 1), seqDiffIter d z j‖
          ≤ ‖∑ j ∈ Finset.range a, seqDiffIter d z j‖ +
              ‖∑ j ∈ Finset.Ico a (r + 1), seqDiffIter d z j‖ := norm_add_le _ _
        _ ≤ 2 * M * (a : ℝ) + 2 * M * (L : ℝ) := add_le_add (ih a ha_lt) hblock_bound
        _ = 2 * M * ((a + L : ℕ) : ℝ) := by push_cast; ring
        _ = 2 * M * ((r + 1 : ℕ) : ℝ) := by rw [ha_add]

/-- Universal growth bound for $u V_\infty^\lambda(\Delta_G^{m+1})$: for every de la
Vallée-Poussin weight `lam` and every $x \in u V_\infty^\lambda(\Delta_G^{m+1})$, the sequence
$(k + 1)^{-1} \|\log_G \Delta_G^m x_k\|$ is bounded above. -/
theorem bddAbove_inv_succ_mul_norm_seqDiffIter_of_memGeomHeadTrunc {lam : ℕ → ℝ}
    (hlam : IsValleePoussinWeight lam) {m : ℕ} {x : ℕ → GeometricComplex}
    (hx : MemGeomHeadTruncVpDiffBounded lam (m + 1) x) :
    BddAbove (Set.range fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹ * ‖(seqDiffIter m x k).toComplex‖) := by
  obtain ⟨⟨M, hM⟩, hx0⟩ := hx
  set z : ℕ → ℂ := fun j ↦ (x j).toComplex
  have hM' : ∀ r : ℕ, ‖vpMean lam (seqDiffIter (m + 1) z) r‖ ≤ M := fun r ↦ hM ⟨r, rfl⟩
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM' 0)
  have hz0 : seqDiffIter m z 0 = 0 := seqDiffIter_zero_of_eq_zero_le fun i hi ↦ by
    simp [z, hx0 i (Nat.lt_succ_of_le hi)]
  refine ⟨2 * M, ?_⟩
  rintro _ ⟨k, rfl⟩
  dsimp only
  rw [toComplex_seqDiffIter]
  cases k with
  | zero =>
    change (((0 : ℕ) : ℝ) + 1)⁻¹ * ‖seqDiffIter m z 0‖ ≤ 2 * M
    simp [hz0, hM0]
  | succ n =>
    have htel := sum_seqDiffIter_succ_eq_sub m (n + 1) z
    rw [hz0, zero_sub] at htel
    have hnorm : ‖seqDiffIter m z (n + 1)‖ =
        ‖∑ j ∈ Finset.range (n + 1), seqDiffIter (m + 1) z j‖ := by
      rw [htel, norm_neg]
    have hsum := norm_sum_range_le_of_memGeomVpDiffBounded hlam hM' (n + 1)
    have hpos : 0 < ((n + 1 : ℕ) : ℝ) + 1 := by positivity
    calc (((n + 1 : ℕ) : ℝ) + 1)⁻¹ * ‖seqDiffIter m z (n + 1)‖
        ≤ (((n + 1 : ℕ) : ℝ) + 1)⁻¹ * (2 * M * ((n + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left (hnorm ▸ hsum) (inv_nonneg.2 hpos.le)
      _ ≤ (((n + 1 : ℕ) : ℝ) + 1)⁻¹ * (2 * M * (((n + 1 : ℕ) : ℝ) + 1)) := by
          gcongr
          linarith
      _ = 2 * M := by field_simp [hpos.ne']

private theorem bddAbove_inv_pow_mul_norm_shift {m d : ℕ} {x : ℕ → GeometricComplex}
    (h : BddAbove (Set.range fun k : ℕ ↦
      (((k : ℝ) + 1) ^ (d + 1))⁻¹ * ‖(seqDiffIter m x k).toComplex‖)) :
    BddAbove (Set.range fun k : ℕ ↦
      (((k : ℝ) + 1) ^ (d + m + 1))⁻¹ * ‖(x k).toComplex‖) := by
  induction m generalizing d x with
  | zero =>
    simpa using h
  | succ m ih =>
    obtain ⟨C, hC⟩ := h
    set z : ℕ → ℂ := fun j ↦ (x j).toComplex
    have hC' : ∀ j : ℕ, (((j : ℝ) + 1) ^ (d + 1))⁻¹ * ‖seqDiffIter (m + 1) z j‖ ≤ C := fun j ↦ by
      simpa [z, toComplex_seqDiffIter] using hC ⟨j, rfl⟩
    have hC0 : 0 ≤ C := (mul_nonneg (by positivity) (norm_nonneg _)).trans (hC' 0)
    set C' : ℝ := ‖seqDiffIter m z 0‖ + C
    have hC'0 : 0 ≤ C' := add_nonneg (norm_nonneg _) hC0
    have hstep : BddAbove (Set.range fun k : ℕ ↦
        (((k : ℝ) + 1) ^ ((d + 1) + 1))⁻¹ * ‖(seqDiffIter m x k).toComplex‖) := by
      refine ⟨C', ?_⟩
      rintro _ ⟨k, rfl⟩
      dsimp only
      rw [toComplex_seqDiffIter]
      cases k with
      | zero =>
        change ((((0 : ℕ) : ℝ) + 1) ^ ((d + 1) + 1))⁻¹ * ‖seqDiffIter m z 0‖ ≤ C'
        simp [C', hC0]
      | succ n =>
        have htel := sum_seqDiffIter_succ_eq_sub m (n + 1) z
        have heq : seqDiffIter m z (n + 1) =
            seqDiffIter m z 0 - ∑ j ∈ Finset.range (n + 1), seqDiffIter (m + 1) z j := by
          exact eq_sub_of_add_eq (by rw [htel]; abel)
        have hnorm : ‖seqDiffIter m z (n + 1)‖ ≤
            ‖seqDiffIter m z 0‖ + ∑ j ∈ Finset.range (n + 1), ‖seqDiffIter (m + 1) z j‖ := by
          rw [heq]
          exact (norm_sub_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
        have hterm : ∀ j ∈ Finset.range (n + 1),
            ‖seqDiffIter (m + 1) z j‖ ≤ C * (((n + 1 : ℕ) : ℝ) + 1) ^ (d + 1) := by
          intro j hj
          rw [Finset.mem_range] at hj
          have hj_pos : 0 < ((j : ℝ) + 1) ^ (d + 1) := by positivity
          have hj_le : ‖seqDiffIter (m + 1) z j‖ ≤ C * ((j : ℝ) + 1) ^ (d + 1) :=
            ((inv_mul_le_iff₀ hj_pos).1 (hC' j)).trans_eq (mul_comm _ _)
          refine hj_le.trans (mul_le_mul_of_nonneg_left ?_ hC0)
          gcongr
        have hpow_ge1 : (1 : ℝ) ≤ (((n + 1 : ℕ) : ℝ) + 1) ^ ((d + 1) + 1) :=
          one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) (n + 1)])
        have h0_le : ‖seqDiffIter m z 0‖ ≤
            ‖seqDiffIter m z 0‖ * (((n + 1 : ℕ) : ℝ) + 1) ^ ((d + 1) + 1) :=
          le_mul_of_one_le_right (norm_nonneg _) hpow_ge1
        have hsum : ‖seqDiffIter m z (n + 1)‖ ≤
            C' * (((n + 1 : ℕ) : ℝ) + 1) ^ ((d + 1) + 1) := by
          calc ‖seqDiffIter m z (n + 1)‖
              ≤ ‖seqDiffIter m z 0‖ + ∑ j ∈ Finset.range (n + 1), ‖seqDiffIter (m + 1) z j‖ :=
                hnorm
            _ ≤ ‖seqDiffIter m z 0‖ +
                  ∑ _j ∈ Finset.range (n + 1), C * (((n + 1 : ℕ) : ℝ) + 1) ^ (d + 1) :=
                add_le_add le_rfl (Finset.sum_le_sum hterm)
            _ = ‖seqDiffIter m z 0‖ +
                  ((n + 1 : ℕ) : ℝ) * (C * (((n + 1 : ℕ) : ℝ) + 1) ^ (d + 1)) := by
                simp
            _ ≤ ‖seqDiffIter m z 0‖ * (((n + 1 : ℕ) : ℝ) + 1) ^ ((d + 1) + 1) +
                  (((n + 1 : ℕ) : ℝ) + 1) * (C * (((n + 1 : ℕ) : ℝ) + 1) ^ (d + 1)) :=
                add_le_add h0_le (by gcongr; linarith)
            _ = C' * (((n + 1 : ℕ) : ℝ) + 1) ^ ((d + 1) + 1) := by
                simp only [C', pow_succ]; ring
        have hpow_pos : 0 < (((n + 1 : ℕ) : ℝ) + 1) ^ ((d + 1) + 1) := by positivity
        calc ((((n + 1 : ℕ) : ℝ) + 1) ^ ((d + 1) + 1))⁻¹ * ‖seqDiffIter m z (n + 1)‖
            ≤ ((((n + 1 : ℕ) : ℝ) + 1) ^ ((d + 1) + 1))⁻¹ *
                (C' * (((n + 1 : ℕ) : ℝ) + 1) ^ ((d + 1) + 1)) :=
              mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hpow_pos.le)
          _ = C' := by field_simp [hpow_pos.ne']
    have hrec := ih (d := d + 1) hstep
    simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hrec

/-- Iterated difference growth bound (Corollary 5.2 to Lemma 5.1): if
$(k + 1)^{-1} \|\log_G \Delta_G^m x_k\|$ is bounded above, then
$(k + 1)^{-(m + 1)} \|\log_G x_k\|$ is bounded above. -/
theorem bddAbove_inv_pow_mul_norm_of_bddAbove_inv_succ_mul_diff
    {m : ℕ} {x : ℕ → GeometricComplex}
    (h : BddAbove (Set.range fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹ * ‖(seqDiffIter m x k).toComplex‖)) :
    BddAbove (Set.range fun k : ℕ ↦ (((k : ℝ) + 1) ^ (m + 1))⁻¹ * ‖(x k).toComplex‖) := by
  have h0 : BddAbove (Set.range fun k : ℕ ↦
      (((k : ℝ) + 1) ^ (0 + 1))⁻¹ * ‖(seqDiffIter m x k).toComplex‖) := by
    simpa using h
  simpa using bddAbove_inv_pow_mul_norm_shift (d := 0) h0

private theorem isValleePoussinWeight_floor_rpow_quarter_add_one :
    IsValleePoussinWeight fun n : ℕ ↦ (Nat.floor ((n : ℝ) ^ ((1 : ℝ) / 4)) : ℝ) + 1 where
  monotone a b hab := by
    dsimp only
    gcongr
  zero_eq_one := by simp
  succ_le k := by
    set u : ℝ := ((k : ℝ) + 1) ^ ((1 : ℝ) / 4)
    set v : ℝ := (k : ℝ) ^ ((1 : ℝ) / 4)
    have hu0 : 0 ≤ u := Real.rpow_nonneg (by positivity) _
    have hv0 : 0 ≤ v := Real.rpow_nonneg (by positivity) _
    have hu4 : u ^ 4 = (k : ℝ) + 1 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    have hv4 : v ^ 4 = (k : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    have huv : u ≤ v + 1 := by
      by_contra hgt
      push Not at hgt
      have hpow : (v + 1) ^ 4 < u ^ 4 := pow_lt_pow_left₀ hgt (by positivity) (by norm_num)
      nlinarith [sq_nonneg v]
    have hsub :
        Nat.floor (((k + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 4)) ≤
          Nat.floor ((k : ℝ) ^ ((1 : ℝ) / 4)) + 1 := by
      calc Nat.floor (((k + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 4))
          ≤ Nat.floor ((k : ℝ) ^ ((1 : ℝ) / 4) + 1) :=
            Nat.floor_mono (by push_cast; exact huv)
        _ = Nat.floor ((k : ℝ) ^ ((1 : ℝ) / 4)) + 1 :=
            Nat.floor_add_one (by positivity)
    have hsubR :
        (Nat.floor (((k + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 4)) : ℝ) ≤
          (Nat.floor ((k : ℝ) ^ ((1 : ℝ) / 4)) : ℝ) + 1 := by
      exact_mod_cast hsub
    linarith
  tendsto_atTop := by
    have hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / 4)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < (1 : ℝ) / 4)).comp tendsto_natCast_atTop_atTop
    refine tendsto_atTop_mono (fun n ↦ ?_) hlim
    linarith [Nat.sub_one_lt_floor ((n : ℝ) ^ ((1 : ℝ) / 4))]

/-- Counterexample showing that the unguarded growth bound in terms of $\lambda_k^{-1}$ and the
$\alpha$-dual formula fail for sublinear de la Vallée-Poussin weights: for
$\lambda_n = \lfloor n^{1/4} \rfloor + 1$, the sequence $x_k = e_G(k^{3/4})$ lies in
$u V_\infty^\lambda(\Delta_G^1)$ while $\lambda_k^{-1} \|\log_G x_k\|$ is unbounded, and
$a_k = e_G((k + 1)^{-7/4})$ satisfies $\sum_{k=0}^\infty \lambda_k \|\log_G a_k\| < \infty$ yet
$a \notin [u V_\infty^\lambda(\Delta_G^1)]^\alpha$. -/
theorem exists_sublinear_vpWeight_counterexample_lemma5_1 :
    ∃ (lam : ℕ → ℝ) (x a : ℕ → GeometricComplex),
      IsValleePoussinWeight lam ∧
      MemGeomHeadTruncVpDiffBounded lam 1 x ∧
      ¬ BddAbove (Set.range fun k : ℕ ↦ (lam k)⁻¹ * ‖(x k).toComplex‖) ∧
      Summable (fun k : ℕ ↦ lam k * ‖(a k).toComplex‖) ∧
      a ∉ geomAlphaDual {y | MemGeomHeadTruncVpDiffBounded lam 1 y} := by
  let lam : ℕ → ℝ := fun n ↦ (Nat.floor ((n : ℝ) ^ ((1 : ℝ) / 4)) : ℝ) + 1
  let x : ℕ → GeometricComplex := fun k ↦ ofComplex (((k : ℝ) ^ ((3 : ℝ) / 4) : ℝ) : ℂ)
  let a : ℕ → GeometricComplex := fun k ↦ ofComplex ((((k : ℝ) + 1) ^ (-(7 : ℝ) / 4) : ℝ) : ℂ)
  have hlam : IsValleePoussinWeight lam := isValleePoussinWeight_floor_rpow_quarter_add_one
  have hx0 : ∀ k < 1, x k = 0 := by
    intro k hk
    have hk0 : k = 0 := by omega
    subst hk0
    simp [x, Real.zero_rpow (by norm_num : ((3 : ℝ) / 4) ≠ 0)]
  have hx_mem : MemGeomHeadTruncVpDiffBounded lam 1 x := by
    refine ⟨⟨2, ?_⟩, hx0⟩
    rintro _ ⟨n, rfl⟩
    change ‖vpMean lam (fun i ↦ seqDiffIter 1 (fun j ↦ (x j).toComplex) i) n‖ ≤ 2
    set z : ℕ → ℂ := fun j ↦ (x j).toComplex
    set L := Nat.floor (lam n)
    have hL_le : L ≤ n + 1 := Nat.floor_le_of_le (by exact_mod_cast hlam.le_add_one n)
    set b := n + 1 - L
    have hb_le : b ≤ n + 1 := by omega
    have hb_add : b + L = n + 1 := by omega
    have hblock : vpBlock lam n = Finset.Ico b (n + 1) := by
      ext i
      rw [mem_vpBlock_iff, Finset.mem_Ico, Nat.lt_succ_iff, and_comm (b := i ≤ n)]
      refine and_congr_right fun hin ↦ ?_
      have hsub : b ≤ i ↔ n + 1 - i ≤ L := by omega
      rw [hsub, Nat.le_floor_iff (hlam.nonneg n), Nat.cast_sub (Nat.le_succ_of_le hin),
        Nat.cast_succ]
      constructor <;> intro h <;> linarith
    have htel : ∑ i ∈ Finset.Ico b (n + 1), seqDiffIter 1 z i = z b - z (n + 1) := by
      simpa using sum_Ico_seqDiffIter_succ_eq_sub 0 hb_le z
    have hnorm_sub :
        ‖z b - z (n + 1)‖ = ((n + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 4) - (b : ℝ) ^ ((3 : ℝ) / 4) := by
      have hsub_eq :
          z b - z (n + 1) =
            (-(((n + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 4) - (b : ℝ) ^ ((3 : ℝ) / 4)) : ℝ) := by
        simp only [z, x, toComplex_ofComplex, Complex.ofReal_neg, Complex.ofReal_sub]
        ring
      have hnonneg : 0 ≤ ((n + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 4) - (b : ℝ) ^ ((3 : ℝ) / 4) := by
        have hle := Real.rpow_le_rpow (Nat.cast_nonneg b)
          (show (b : ℝ) ≤ ((n + 1 : ℕ) : ℝ) by exact_mod_cast hb_le)
          (by norm_num : (0 : ℝ) ≤ (3 : ℝ) / 4)
        linarith
      rw [hsub_eq, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg hnonneg]
    set u : ℝ := ((n + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 4)
    set v : ℝ := (b : ℝ) ^ ((1 : ℝ) / 4)
    have hu1 : 1 ≤ u := Real.one_le_rpow (by exact_mod_cast Nat.succ_pos n) (by norm_num)
    have hv0 : 0 ≤ v := Real.rpow_nonneg (Nat.cast_nonneg b) _
    have hvu : v ≤ u := Real.rpow_le_rpow (Nat.cast_nonneg b)
      (by exact_mod_cast hb_le) (by norm_num)
    have hu3 : u ^ 3 = ((n + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 4) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
      norm_num
    have hv3 : v ^ 3 = (b : ℝ) ^ ((3 : ℝ) / 4) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
      norm_num
    have hu4 : u ^ 4 = ((n + 1 : ℕ) : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
      norm_num
    have hv4 : v ^ 4 = (b : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
      norm_num
    have hdiff_le : u ^ 3 - v ^ 3 ≤ 2 * (u ^ 4 - v ^ 4) := by
      have h1 : 0 ≤ (u - v) * (u - 1) * (u ^ 2 + v ^ 2) := by positivity
      have h2 : 0 ≤ (u - v) * (u ^ 2 + 2 * v ^ 2) := by positivity
      have h3 : 0 ≤ (u - v) * v * (2 * u ^ 2 - u) := by
        have : 0 ≤ 2 * u ^ 2 - u := by nlinarith
        positivity
      nlinarith
    have hL_cast : u ^ 4 - v ^ 4 ≤ lam n := by
      have hsub_nat : ((n + 1 : ℕ) : ℝ) - (b : ℝ) = (L : ℝ) := by
        exact_mod_cast show n + 1 - b = L by omega
      rw [hu4, hv4, hsub_nat]
      exact Nat.floor_le (hlam.nonneg n)
    rw [vpMean_def, hblock, htel, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (hlam.nonneg n)),
      hnorm_sub, ← hu3, ← hv3]
    have hpos : 0 < lam n := hlam.pos n
    calc (lam n)⁻¹ * (u ^ 3 - v ^ 3)
        ≤ (lam n)⁻¹ * (2 * lam n) :=
          mul_le_mul_of_nonneg_left (hdiff_le.trans (by linarith)) (inv_nonneg.2 hpos.le)
      _ = 2 := by field_simp [hpos.ne']
  have hx_unbdd : ¬ BddAbove (Set.range fun k : ℕ ↦ (lam k)⁻¹ * ‖(x k).toComplex‖) := by
    rintro ⟨B, hB⟩
    set M := max B 0 + 1
    obtain ⟨k, hk⟩ := exists_nat_gt (4 * M ^ 2)
    have hk1 : 1 ≤ k := by
      by_contra hlt
      have hk0 : k = 0 := by omega
      subst hk0
      simp only [Nat.cast_zero] at hk
      nlinarith [le_max_right B 0]
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
    have hq1 : 1 ≤ (k : ℝ) ^ ((1 : ℝ) / 4) :=
      Real.one_le_rpow (by exact_mod_cast hk1) (by norm_num)
    have hlam_le : lam k ≤ 2 * (k : ℝ) ^ ((1 : ℝ) / 4) := by
      have hfl : (Nat.floor ((k : ℝ) ^ ((1 : ℝ) / 4)) : ℝ) ≤ (k : ℝ) ^ ((1 : ℝ) / 4) :=
        Nat.floor_le (by positivity)
      dsimp only [lam]
      linarith
    have hxk : ‖(x k).toComplex‖ = (k : ℝ) ^ ((3 : ℝ) / 4) := by
      simp only [x, toComplex_ofComplex, Complex.norm_real, Real.norm_eq_abs]
      exact abs_of_nonneg (Real.rpow_nonneg hkpos.le _)
    have hlow : (1 / 2 : ℝ) * (k : ℝ) ^ ((1 : ℝ) / 2) ≤ (lam k)⁻¹ * ‖(x k).toComplex‖ := by
      rw [hxk]
      have hinv : (2 * (k : ℝ) ^ ((1 : ℝ) / 4))⁻¹ ≤ (lam k)⁻¹ :=
        inv_anti₀ (by positivity) hlam_le
      calc (1 / 2 : ℝ) * (k : ℝ) ^ ((1 : ℝ) / 2)
          = (2 * (k : ℝ) ^ ((1 : ℝ) / 4))⁻¹ * (k : ℝ) ^ ((3 : ℝ) / 4) := by
            have hrp :
                (k : ℝ) ^ ((3 : ℝ) / 4) =
                  (k : ℝ) ^ ((1 : ℝ) / 4) * (k : ℝ) ^ ((1 : ℝ) / 2) := by
              rw [← Real.rpow_add hkpos]
              norm_num
            have hqpos : (k : ℝ) ^ ((1 : ℝ) / 4) ≠ 0 := by positivity
            rw [hrp]
            field_simp [hqpos]
        _ ≤ (lam k)⁻¹ * (k : ℝ) ^ ((3 : ℝ) / 4) :=
            mul_le_mul_of_nonneg_right hinv (by positivity)
    have hleB : (lam k)⁻¹ * ‖(x k).toComplex‖ ≤ B := hB ⟨k, rfl⟩
    have hsqrt : 2 * M < (k : ℝ) ^ ((1 : ℝ) / 2) := by
      have hM0 : 0 < M := by linarith [le_max_right B 0]
      have hrp : ((k : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 = (k : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hkpos.le]
        norm_num
      nlinarith [Real.rpow_nonneg hkpos.le ((1 : ℝ) / 2)]
    linarith [le_max_left B 0]
  have ha_sum : Summable (fun k : ℕ ↦ lam k * ‖(a k).toComplex‖) := by
    have hp : Summable (fun k : ℕ ↦ 2 * ((k : ℝ) + 1) ^ (-(3 : ℝ) / 2)) := by
      refine Summable.mul_left 2 ?_
      have h1 : Summable (fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2))⁻¹) :=
        (summable_nat_add_iff 1).2 (Real.summable_nat_rpow_inv.2 (by norm_num : (1 : ℝ) < 3 / 2))
      refine h1.congr fun k ↦ ?_
      push_cast
      rw [← Real.rpow_neg (by positivity)]
      norm_num
    refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (hlam.nonneg k) (norm_nonneg _))
      (fun k ↦ ?_) hp
    have hak : ‖(a k).toComplex‖ = ((k : ℝ) + 1) ^ (-(7 : ℝ) / 4) := by
      simp only [a, toComplex_ofComplex, Complex.norm_real, Real.norm_eq_abs]
      exact abs_of_nonneg (Real.rpow_nonneg (by positivity) _)
    have hlam_le : lam k ≤ 2 * ((k : ℝ) + 1) ^ ((1 : ℝ) / 4) := by
      have hfl : (Nat.floor ((k : ℝ) ^ ((1 : ℝ) / 4)) : ℝ) ≤ ((k : ℝ) + 1) ^ ((1 : ℝ) / 4) :=
        (Nat.floor_le (by positivity)).trans
          (Real.rpow_le_rpow (Nat.cast_nonneg k) (by linarith) (by norm_num))
      have h1 : 1 ≤ ((k : ℝ) + 1) ^ ((1 : ℝ) / 4) :=
        Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by norm_num)
      dsimp only [lam]
      linarith
    rw [hak]
    calc lam k * ((k : ℝ) + 1) ^ (-(7 : ℝ) / 4)
        ≤ (2 * ((k : ℝ) + 1) ^ ((1 : ℝ) / 4)) * ((k : ℝ) + 1) ^ (-(7 : ℝ) / 4) :=
          mul_le_mul_of_nonneg_right hlam_le (by positivity)
      _ = 2 * ((k : ℝ) + 1) ^ (-(3 : ℝ) / 2) := by
          rw [mul_assoc, ← Real.rpow_add (by positivity)]
          norm_num
  have ha_not_dual : a ∉ geomAlphaDual {y | MemGeomHeadTruncVpDiffBounded lam 1 y} := by
    intro ha
    have hax : Summable fun k : ℕ ↦ ‖(a k * x k).toComplex‖ :=
      mem_geomAlphaDual_iff.1 ha x hx_mem
    have hshift : Summable fun k : ℕ ↦ ‖(a (k + 1) * x (k + 1)).toComplex‖ :=
      (summable_nat_add_iff 1).2 hax
    have hharm : Summable fun k : ℕ ↦ (2 ^ (-(7 : ℝ) / 4)) * (((k + 1 : ℕ) : ℝ)⁻¹) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) hshift
      have hkpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      have hnorm_prod :
          ‖(a (k + 1) * x (k + 1)).toComplex‖ =
            (((k + 1 : ℕ) : ℝ) + 1) ^ (-(7 : ℝ) / 4) * ((k + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 4) := by
        rw [toComplex_mul, norm_mul]
        simp only [a, x, toComplex_ofComplex, Complex.norm_real, Real.norm_eq_abs]
        rw [abs_of_nonneg (Real.rpow_nonneg (by positivity) _),
          abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
      have hbase_le : ((k + 1 : ℕ) : ℝ) + 1 ≤ 2 * ((k + 1 : ℕ) : ℝ) := by linarith
      have hrpow_ge :
          (2 * ((k + 1 : ℕ) : ℝ)) ^ (-(7 : ℝ) / 4) ≤
            (((k + 1 : ℕ) : ℝ) + 1) ^ (-(7 : ℝ) / 4) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hbase_le (by norm_num)
      rw [hnorm_prod]
      calc (2 ^ (-(7 : ℝ) / 4)) * ((k + 1 : ℕ) : ℝ)⁻¹
          = (2 ^ (-(7 : ℝ) / 4) * ((k + 1 : ℕ) : ℝ) ^ (-(7 : ℝ) / 4)) *
              ((k + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 4) := by
            rw [mul_assoc, ← Real.rpow_add hkpos,
              show -(7 : ℝ) / 4 + 3 / 4 = -1 by norm_num, Real.rpow_neg_one]
        _ = (2 * ((k + 1 : ℕ) : ℝ)) ^ (-(7 : ℝ) / 4) * ((k + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 4) := by
            rw [Real.mul_rpow (by norm_num) hkpos.le]
        _ ≤ (((k + 1 : ℕ) : ℝ) + 1) ^ (-(7 : ℝ) / 4) * ((k + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 4) :=
            mul_le_mul_of_nonneg_right hrpow_ge (by positivity)
    have hinv_sum : Summable fun k : ℕ ↦ ((k : ℝ))⁻¹ := by
      have hscaled := hharm.mul_left (2 ^ ((7 : ℝ) / 4))
      have h1 : Summable fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ))⁻¹ := by
        refine hscaled.congr fun k ↦ ?_
        rw [← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        norm_num
      exact (summable_nat_add_iff 1).1 h1
    exact Real.not_summable_natCast_inv hinv_sum
  exact ⟨lam, x, a, hlam, hx_mem, hx_unbdd, ha_sum, ha_not_dual⟩

/-- Repaired growth bound on first differences (Lemma 5.1 under linear lower growth): if `lam`
is a generalized de la Vallée-Poussin weight satisfying $c(k + 1) \le \lambda_k$ for some
$c > 0$, then $\lambda_k^{-1} \|\log_G \Delta_G^m x_k\|$ is bounded above for every
$x \in u V_\infty^\lambda(\Delta_G^{m+1})$. -/
theorem bddAbove_inv_lam_mul_norm_seqDiffIter_of_linearGrowth {lam : ℕ → ℝ}
    (hlam : IsValleePoussinWeight lam) (hc : ∃ c > 0, ∀ k : ℕ, c * ((k : ℝ) + 1) ≤ lam k)
    {m : ℕ} {x : ℕ → GeometricComplex} (hx : MemGeomHeadTruncVpDiffBounded lam (m + 1) x) :
    BddAbove (Set.range fun k : ℕ ↦ (lam k)⁻¹ * ‖(seqDiffIter m x k).toComplex‖) := by
  obtain ⟨B, hB⟩ := bddAbove_inv_succ_mul_norm_seqDiffIter_of_memGeomHeadTrunc hlam (m := m) hx
  obtain ⟨c, hcpos, hcle⟩ := hc
  have hB0 : 0 ≤ B := (mul_nonneg (by positivity) (norm_nonneg _)).trans (hB ⟨0, rfl⟩)
  refine ⟨c⁻¹ * B, ?_⟩
  rintro _ ⟨k, rfl⟩
  have hkpos : 0 < (k : ℝ) + 1 := by positivity
  have hinv : (lam k)⁻¹ ≤ c⁻¹ * ((k : ℝ) + 1)⁻¹ := by
    rw [← mul_inv_rev, mul_comm ((k : ℝ) + 1) c]
    exact inv_anti₀ (mul_pos hcpos hkpos) (hcle k)
  calc (lam k)⁻¹ * ‖(seqDiffIter m x k).toComplex‖
      ≤ (c⁻¹ * ((k : ℝ) + 1)⁻¹) * ‖(seqDiffIter m x k).toComplex‖ :=
        mul_le_mul_of_nonneg_right hinv (norm_nonneg _)
    _ = c⁻¹ * (((k : ℝ) + 1)⁻¹ * ‖(seqDiffIter m x k).toComplex‖) := by ring
    _ ≤ c⁻¹ * B := mul_le_mul_of_nonneg_left (hB ⟨k, rfl⟩) (inv_nonneg.2 hcpos.le)

/-- Repaired growth bound on coordinates (Lemma 5.2 under linear lower growth): if `lam` is a
generalized de la Vallée-Poussin weight satisfying $c(k + 1) \le \lambda_k$ for some $c > 0$,
then $\lambda_k^{-(m + 1)} \|\log_G x_k\|$ is bounded above for every
$x \in u V_\infty^\lambda(\Delta_G^{m+1})$. -/
theorem bddAbove_inv_lam_pow_mul_norm_of_linearGrowth {lam : ℕ → ℝ}
    (hlam : IsValleePoussinWeight lam) (hc : ∃ c > 0, ∀ k : ℕ, c * ((k : ℝ) + 1) ≤ lam k)
    {m : ℕ} {x : ℕ → GeometricComplex} (hx : MemGeomHeadTruncVpDiffBounded lam (m + 1) x) :
    BddAbove (Set.range fun k : ℕ ↦ ((lam k) ^ (m + 1))⁻¹ * ‖(x k).toComplex‖) := by
  obtain ⟨B, hB⟩ := bddAbove_inv_pow_mul_norm_of_bddAbove_inv_succ_mul_diff (m := m)
    (bddAbove_inv_succ_mul_norm_seqDiffIter_of_memGeomHeadTrunc hlam (m := m) hx)
  obtain ⟨c, hcpos, hcle⟩ := hc
  have hB0 : 0 ≤ B := (mul_nonneg (by positivity) (norm_nonneg _)).trans (hB ⟨0, rfl⟩)
  refine ⟨(c ^ (m + 1))⁻¹ * B, ?_⟩
  rintro _ ⟨k, rfl⟩
  have hkpos : 0 < (k : ℝ) + 1 := by positivity
  have hpow_le : (c * ((k : ℝ) + 1)) ^ (m + 1) ≤ (lam k) ^ (m + 1) :=
    pow_le_pow_left₀ (mul_nonneg hcpos.le hkpos.le) (hcle k) (m + 1)
  have hinv : ((lam k) ^ (m + 1))⁻¹ ≤ (c ^ (m + 1))⁻¹ * (((k : ℝ) + 1) ^ (m + 1))⁻¹ := by
    rw [← mul_inv_rev, ← mul_pow, mul_comm ((k : ℝ) + 1) c]
    exact inv_anti₀ (pow_pos (mul_pos hcpos hkpos) _) hpow_le
  calc ((lam k) ^ (m + 1))⁻¹ * ‖(x k).toComplex‖
      ≤ ((c ^ (m + 1))⁻¹ * (((k : ℝ) + 1) ^ (m + 1))⁻¹) * ‖(x k).toComplex‖ :=
        mul_le_mul_of_nonneg_right hinv (norm_nonneg _)
    _ = (c ^ (m + 1))⁻¹ * ((((k : ℝ) + 1) ^ (m + 1))⁻¹ * ‖(x k).toComplex‖) := by ring
    _ ≤ (c ^ (m + 1))⁻¹ * B :=
        mul_le_mul_of_nonneg_left (hB ⟨k, rfl⟩) (inv_nonneg.2 (pow_nonneg hcpos.le _))

/-! ### Characterization of the Geometric α-Duals `[u V_∞^λ(Δ_G^{m+1})]^α` and `[V_∞^λ(Δ_G^m)]^α` -/

/-- Characterization of $[u V_\infty^\lambda(\Delta_G^{m+1})]^\alpha$ for linearly growing de la
Vallée-Poussin weights:
$[u V_\infty^\lambda(\Delta_G^{m+1})]^\alpha = \{a : \sum_{k=0}^\infty \lambda_k^{m+1}
\|\log_G a_k\| < \infty\}$. -/
theorem geomAlphaDual_headTruncVpDiffBounded_eq {lam : ℕ → ℝ}
    (hlam : IsValleePoussinWeight lam) (hc : ∃ c > 0, ∀ k : ℕ, c * ((k : ℝ) + 1) ≤ lam k)
    (m : ℕ) :
    geomAlphaDual {x | MemGeomHeadTruncVpDiffBounded lam (m + 1) x} =
      {a | Summable fun k : ℕ ↦ (lam k) ^ (m + 1) * ‖(a k).toComplex‖} := by
  ext a
  simp only [mem_geomAlphaDual_iff, Set.mem_ofPred_eq]
  constructor
  · intro ha
    let y : ℕ → GeometricComplex := fun k ↦ ofComplex (((k : ℝ) ^ (m + 1) : ℝ) : ℂ)
    let x₀ : ℕ → GeometricComplex := headTrunc (m + 1) y
    have hy_bdd : MemGeomVpDiffBounded lam (m + 1) y := by
      set C₀ : ℂ := (-1 : ℂ) ^ (m + 1) * (((m + 1).factorial : ℕ) : ℂ)
      refine ⟨‖C₀‖, ?_⟩
      rintro _ ⟨n, rfl⟩
      have hdiff : (fun i ↦ seqDiffIter (m + 1) (fun j ↦ (y j).toComplex) i) = fun _ ↦ C₀ := by
        ext i
        simpa [y, C₀] using seqDiffIter_pow_self (R := ℂ) (m + 1) i
      change ‖vpMean lam (fun i ↦ seqDiffIter (m + 1) (fun j ↦ (y j).toComplex) i) n‖ ≤ ‖C₀‖
      rw [hdiff]
      exact (norm_vpMean_le_vpAbsMean (hlam.nonneg n) _).trans
        (vpAbsMean_const_le (hlam.nonneg n) C₀)
    have hx₀ : MemGeomHeadTruncVpDiffBounded lam (m + 1) x₀ :=
      (memGeomHeadTruncVpDiffBounded_headTrunc_iff hlam).2 hy_bdd
    have hsum_x₀ : Summable fun k : ℕ ↦ ‖(a k * x₀ k).toComplex‖ := ha x₀ hx₀
    have hshift : Summable fun k : ℕ ↦ ‖(a (k + (m + 1)) * x₀ (k + (m + 1))).toComplex‖ :=
      (summable_nat_add_iff (m + 1)).2 hsum_x₀
    have hdom : Summable fun k : ℕ ↦
        (lam (k + (m + 1))) ^ (m + 1) * ‖(a (k + (m + 1))).toComplex‖ := by
      refine Summable.of_nonneg_of_le
        (fun _ ↦ mul_nonneg (pow_nonneg (hlam.nonneg _) _) (norm_nonneg _)) (fun k ↦ ?_)
        (hshift.mul_left ((2 : ℝ) ^ (m + 1)))
      have hk1 : (1 : ℝ) ≤ ((k + (m + 1) : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos (k + m)
      have hlam_le : lam (k + (m + 1)) ≤ 2 * ((k + (m + 1) : ℕ) : ℝ) := by
        have h1 := hlam.le_add_one (k + (m + 1))
        linarith
      have hx₀_ge : x₀ (k + (m + 1)) = y (k + (m + 1)) :=
        headTrunc_of_le y (Nat.le_add_left _ _)
      have hnorm :
          ‖(a (k + (m + 1)) * x₀ (k + (m + 1))).toComplex‖ =
            ‖(a (k + (m + 1))).toComplex‖ * ((k + (m + 1) : ℕ) : ℝ) ^ (m + 1) := by
        rw [hx₀_ge, toComplex_mul, norm_mul]
        simp only [y, toComplex_ofComplex, Complex.norm_real, Real.norm_eq_abs]
        rw [abs_of_nonneg (pow_nonneg (Nat.cast_nonneg _) _)]
      calc (lam (k + (m + 1))) ^ (m + 1) * ‖(a (k + (m + 1))).toComplex‖
          ≤ (2 * ((k + (m + 1) : ℕ) : ℝ)) ^ (m + 1) * ‖(a (k + (m + 1))).toComplex‖ :=
            mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (hlam.nonneg _) hlam_le (m + 1)) (norm_nonneg _)
        _ = (2 : ℝ) ^ (m + 1) * ‖(a (k + (m + 1)) * x₀ (k + (m + 1))).toComplex‖ := by
            rw [hnorm, mul_pow]
            ring
    exact (summable_nat_add_iff (m + 1)).1 hdom
  · intro ha x hx
    obtain ⟨B, hB⟩ := bddAbove_inv_lam_pow_mul_norm_of_linearGrowth hlam hc hx
    have hB0 : 0 ≤ B :=
      (mul_nonneg (inv_nonneg.2 (pow_nonneg (hlam.nonneg 0) _)) (norm_nonneg _)).trans
        (hB ⟨0, rfl⟩)
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) (ha.mul_left B)
    have hpow_pos : 0 < (lam k) ^ (m + 1) := pow_pos (hlam.pos k) (m + 1)
    have hxk : ‖(x k).toComplex‖ ≤ B * (lam k) ^ (m + 1) :=
      ((inv_mul_le_iff₀ hpow_pos).1 (hB ⟨k, rfl⟩)).trans_eq (mul_comm _ _)
    rw [toComplex_mul, norm_mul]
    calc ‖(a k).toComplex‖ * ‖(x k).toComplex‖
        ≤ ‖(a k).toComplex‖ * (B * (lam k) ^ (m + 1)) :=
          mul_le_mul_of_nonneg_left hxk (norm_nonneg _)
      _ = B * ((lam k) ^ (m + 1) * ‖(a k).toComplex‖) := by ring

/-- Cesàro specialization of `geomAlphaDual_headTruncVpDiffBounded_eq`:
$[u (C, 1)_\infty^G(\Delta_G^{m+1})]^\alpha = \{a : \sum_{k=0}^\infty (k + 1)^{m+1}
\|\log_G a_k\| < \infty\}$. -/
theorem geomAlphaDual_headTruncCesaroDiffBounded_eq (m : ℕ) :
    geomAlphaDual {x | MemGeomHeadTruncVpDiffBounded cesaroWeight (m + 1) x} =
      {a | Summable fun k : ℕ ↦ ((k : ℝ) + 1) ^ (m + 1) * ‖(a k).toComplex‖} := by
  simpa [cesaroWeight_apply] using
    geomAlphaDual_headTruncVpDiffBounded_eq isValleePoussinWeight_cesaroWeight
      ⟨1, zero_lt_one, fun k ↦ by simp [cesaroWeight_apply]⟩ m

/-- Equality of geometric $\alpha$-duals $[V_\infty^\lambda(\Delta_G^m)]^\alpha =
[u V_\infty^\lambda(\Delta_G^m)]^\alpha$ for every de la Vallée-Poussin weight `lam` and every
order $m \in \mathbb{N}$. -/
theorem geomAlphaDual_vpDiffBounded_eq_headTrunc {lam : ℕ → ℝ}
    (hlam : IsValleePoussinWeight lam) (m : ℕ) :
    geomAlphaDual {x | MemGeomVpDiffBounded lam m x} =
      geomAlphaDual {x | MemGeomHeadTruncVpDiffBounded lam m x} := by
  refine Set.Subset.antisymm (geomAlphaDual_antitone fun _ hx ↦ hx.1) ?_
  intro a ha
  rw [mem_geomAlphaDual_iff] at ha ⊢
  intro x hx
  have htrunc : MemGeomHeadTruncVpDiffBounded lam m (headTrunc m x) :=
    (memGeomHeadTruncVpDiffBounded_headTrunc_iff hlam).2 hx
  have hsum_trunc : Summable fun k : ℕ ↦ ‖(a k * headTrunc m x k).toComplex‖ :=
    ha (headTrunc m x) htrunc
  have hshift : Summable fun k : ℕ ↦ ‖(a (k + m) * headTrunc m x (k + m)).toComplex‖ :=
    (summable_nat_add_iff m).2 hsum_trunc
  have hshift_x : Summable fun k : ℕ ↦ ‖(a (k + m) * x (k + m)).toComplex‖ :=
    hshift.congr fun k ↦ by rw [headTrunc_of_le x (Nat.le_add_left _ _)]
  exact (summable_nat_add_iff m).1 hshift_x

/-- Combined $\alpha$-dual characterization $[V_\infty^\lambda(\Delta_G^{m+1})]^\alpha =
\{a : \sum_{k=0}^\infty \lambda_k^{m+1} \|\log_G a_k\| < \infty\}$ under linear lower growth
of `lam`. -/
theorem geomAlphaDual_vpDiffBounded_eq {lam : ℕ → ℝ}
    (hlam : IsValleePoussinWeight lam) (hc : ∃ c > 0, ∀ k : ℕ, c * ((k : ℝ) + 1) ≤ lam k)
    (m : ℕ) :
    geomAlphaDual {x | MemGeomVpDiffBounded lam (m + 1) x} =
      {a | Summable fun k : ℕ ↦ (lam k) ^ (m + 1) * ‖(a k).toComplex‖} :=
  (geomAlphaDual_vpDiffBounded_eq_headTrunc hlam (m + 1)).trans
    (geomAlphaDual_headTruncVpDiffBounded_eq hlam hc m)

end Papers.arxiv_2211_00284
