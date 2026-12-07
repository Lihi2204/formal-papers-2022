module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Saubhagyalaxmi Singh, "New Generalized Geometric Difference Sequence Spaces",
   arXiv:2211.00284 (v1), https://arxiv.org/abs/2211.00284. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import PaperLib.Analysis.Calculus.Geometric.Field
public import PaperLib.Analysis.Calculus.Geometric.Difference
public import PaperLib.Analysis.ValleePoussin.Mean
public import PaperLib.Analysis.FunctionSpace.MusielakOrliczSeq.OrliczFunction
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Papers.arxiv_2211_00284.Topological
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Geometric Orlicz Difference Sequence Spaces, Linearity, and Paranorm Structure

This module formalizes the definitions, `ℂ(G)`-linearity, and paranorm
structure of Section 4 of Saubhagyalaxmi Singh, *"New Generalized Geometric
Difference Sequence Spaces"* (`arXiv:2211.00284v1`, lines 412–522), reusing the canonical
`MusielakOrliczSeq.OrliczFun` carrier from `PaperLib.Analysis.MusielakOrliczSeq.OrliczFunction`.

## Main declarations

* `orliczVpMean`: logarithmic Orlicz block mean on `vpBlock lam n`.
* `MemGeomVpOrlicz`, `MemGeomVpOrliczZero`, `MemGeomVpOrliczBounded`: spaces
  $[V, \lambda, M, p]^G(\Delta_G^m)$, $[V, \lambda, M, p]_0^G(\Delta_G^m)$, and
  $[V, \lambda, M, p]_\infty^G(\Delta_G^m)$.
* `geomVpOrliczSubmodule`, `geomVpOrliczZeroSubmodule`, `geomVpOrliczBoundedSubmodule`:
  `ℂ(G)`-linearity.
* `geomVpOrliczZeroParanorm`: paranorm functional on $[V, \lambda, M, p]_0^G(\Delta_G^m)$
  satisfying nonnegativity, vanishing at `0_G`, symmetry, subadditivity, and joint continuity of
  scalar multiplication.

## Source correspondence

* Section 4, definitions (lines 412–432): `orliczVpMean`, `MemGeomVpOrlicz`,
  `MemGeomVpOrliczZero`, `MemGeomVpOrliczBounded`.
* Section 4, linearity (Theorem 4.1, lines 433–461): `geomVpOrliczSubmodule`,
  `geomVpOrliczZeroSubmodule`, `geomVpOrliczBoundedSubmodule`.
* Section 4, paranorm (Theorem 4.2, lines 462–522): `geomVpOrliczZeroParanorm`,
  `geomVpOrliczZeroParanorm_nonneg`, `geomVpOrliczZeroParanorm_zero`,
  `geomVpOrliczZeroParanorm_neg`, `geomVpOrliczZeroParanorm_add_le`,
  `geomVpOrliczZeroParanorm_smul_le`, `tendsto_geomVpOrliczZeroParanorm_smul_right`,
  `tendsto_geomVpOrliczZeroParanorm_smul_left`, `tendsto_geomVpOrliczZeroParanorm_sub_smul`,
  `exists_bounded_pos_seq_geomVpOrliczZeroParanorm_zero_ne_zero`,
  `exists_fixedIndex_orliczParanorm_not_subadditive`.

## Formalization Notes

* In Theorem 4.2 (`main.tex`, lines 462–469), the source assumes only that $p$ is
  a bounded sequence of strictly positive reals and prints the paranorm exponent as $(p_n)^G / H$
  with an unbound index $n$. Without $0 < \inf_k p_k$ (`p_k = (k + 1)⁻¹`), the infimum exponent
  vanishes and `geomVpOrliczZeroParanorm ... 0 = 1 ≠ 0`
  (`exists_bounded_pos_seq_geomVpOrliczZeroParanorm_zero_ne_zero`); and under the fixed-index
  exponent $p_{n_0} / H$ even with $0 < \inf_k p_k$, subadditivity fails
  (`exists_fixedIndex_orliczParanorm_not_subadditive`). Replacing the exponent with
  `sInf (Set.range p) / max 1 (sSup (Set.range p))` under `hpmin : 0 < sInf (Set.range p)`
  yields a genuine paranorm.
-/

public section

noncomputable section

open Filter Finset GeometricCalculus GeometricComplex PaperLib.MusielakOrliczSeq
open scoped Topology

namespace Papers.arxiv_2211_00284

/-! ### Geometric Orlicz Difference Sequence Spaces -/

/-- Logarithmic block average
$\lambda_n^{-1} \sum_{k \in I_n} \bigl(M(\|\Delta^m (\log_G x)_k - \log_G L\| / r)\bigr)^{p_k}$. -/
@[expose] def orliczVpMean (lam : ℕ → ℝ) (M : OrliczFun) (p : ℕ → ℝ) (m : ℕ)
    (x : ℕ → GeometricComplex) (L : GeometricComplex) (r : ℝ) (n : ℕ) : ℝ :=
  (lam n)⁻¹ * ∑ k ∈ vpBlock lam n,
    (M (‖seqDiffIter m (fun j ↦ (x j).toComplex) k - L.toComplex‖ / r)) ^ (p k)

theorem orliczVpMean_def (lam : ℕ → ℝ) (M : OrliczFun) (p : ℕ → ℝ) (m : ℕ)
    (x : ℕ → GeometricComplex) (L : GeometricComplex) (r : ℝ) (n : ℕ) :
    orliczVpMean lam M p m x L r n =
      (lam n)⁻¹ * ∑ k ∈ vpBlock lam n,
        (M (‖seqDiffIter m (fun j ↦ (x j).toComplex) k - L.toComplex‖ / r)) ^ (p k) := rfl

theorem orliczVpMean_nonneg {lam : ℕ → ℝ} {n : ℕ} (hlam : 0 ≤ lam n) (M : OrliczFun)
    (p : ℕ → ℝ) (m : ℕ) (x : ℕ → GeometricComplex) (L : GeometricComplex)
    {r : ℝ} (hr : 0 < r) : 0 ≤ orliczVpMean lam M p m x L r n := by
  rw [orliczVpMean_def]
  exact mul_nonneg (inv_nonneg.2 hlam) (Finset.sum_nonneg fun k _ ↦
    Real.rpow_nonneg (M.nonneg (div_nonneg (norm_nonneg _) hr.le)) _)

theorem orliczVpMean_anti_r {lam : ℕ → ℝ} {n : ℕ} (hlam : 0 ≤ lam n) (M : OrliczFun)
    {p : ℕ → ℝ} (hp0 : ∀ k, 0 < p k) (m : ℕ) (x : ℕ → GeometricComplex) (L : GeometricComplex)
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ ≤ r₂) :
    orliczVpMean lam M p m x L r₂ n ≤ orliczVpMean lam M p m x L r₁ n := by
  rw [orliczVpMean_def, orliczVpMean_def]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) (inv_nonneg.2 hlam)
  have hnn : 0 ≤ ‖seqDiffIter m (fun j ↦ (x j).toComplex) k - L.toComplex‖ / r₂ :=
    div_nonneg (norm_nonneg _) (hr₁.trans_le hr).le
  exact Real.rpow_le_rpow (M.nonneg hnn)
    (M.monotoneOn hnn (div_nonneg (norm_nonneg _) hr₁.le)
      (div_le_div_of_nonneg_left (norm_nonneg _) hr₁ hr)) (hp0 k).le

/-- Geometric Orlicz de la Vallée-Poussin space $[V, \lambda, M, p]^G(\Delta_G^m)$. -/
@[expose] def MemGeomVpOrlicz (lam : ℕ → ℝ) (M : OrliczFun) (p : ℕ → ℝ) (m : ℕ)
    (x : ℕ → GeometricComplex) : Prop :=
  ∃ L : GeometricComplex, ∃ r > 0, Tendsto (orliczVpMean lam M p m x L r) atTop (𝓝 0)

/-- Null geometric Orlicz de la Vallée-Poussin space $[V, \lambda, M, p]_0^G(\Delta_G^m)$. -/
@[expose] def MemGeomVpOrliczZero (lam : ℕ → ℝ) (M : OrliczFun) (p : ℕ → ℝ) (m : ℕ)
    (x : ℕ → GeometricComplex) : Prop :=
  ∃ r > 0, Tendsto (orliczVpMean lam M p m x 0 r) atTop (𝓝 0)

/-- Bounded geometric Orlicz de la Vallée-Poussin space
$[V, \lambda, M, p]_\infty^G(\Delta_G^m)$. -/
@[expose] def MemGeomVpOrliczBounded (lam : ℕ → ℝ) (M : OrliczFun) (p : ℕ → ℝ) (m : ℕ)
    (x : ℕ → GeometricComplex) : Prop :=
  ∃ r > 0, BddAbove (Set.range (orliczVpMean lam M p m x 0 r))

/-- Definitional formula for `MemGeomVpOrlicz`. -/
theorem memGeomVpOrlicz_def (lam : ℕ → ℝ) (M : OrliczFun) (p : ℕ → ℝ) (m : ℕ)
    (x : ℕ → GeometricComplex) :
    MemGeomVpOrlicz lam M p m x ↔
      ∃ L : GeometricComplex, ∃ r > 0, Tendsto (orliczVpMean lam M p m x L r) atTop (𝓝 0) :=
  Iff.rfl

/-- Definitional formula for `MemGeomVpOrliczZero`. -/
theorem memGeomVpOrliczZero_def (lam : ℕ → ℝ) (M : OrliczFun) (p : ℕ → ℝ) (m : ℕ)
    (x : ℕ → GeometricComplex) :
    MemGeomVpOrliczZero lam M p m x ↔
      ∃ r > 0, Tendsto (orliczVpMean lam M p m x 0 r) atTop (𝓝 0) := Iff.rfl

/-- Definitional formula for `MemGeomVpOrliczBounded`. -/
theorem memGeomVpOrliczBounded_def (lam : ℕ → ℝ) (M : OrliczFun) (p : ℕ → ℝ) (m : ℕ)
    (x : ℕ → GeometricComplex) :
    MemGeomVpOrliczBounded lam M p m x ↔
      ∃ r > 0, BddAbove (Set.range (orliczVpMean lam M p m x 0 r)) := Iff.rfl

theorem MemGeomVpOrliczZero.memGeomVpOrlicz {lam : ℕ → ℝ} {M : OrliczFun} {p : ℕ → ℝ}
    {m : ℕ} {x : ℕ → GeometricComplex} (hx : MemGeomVpOrliczZero lam M p m x) :
    MemGeomVpOrlicz lam M p m x := ⟨0, hx⟩

theorem MemGeomVpOrliczZero.memGeomVpOrliczBounded {lam : ℕ → ℝ} {M : OrliczFun} {p : ℕ → ℝ}
    {m : ℕ} {x : ℕ → GeometricComplex} (hx : MemGeomVpOrliczZero lam M p m x) :
    MemGeomVpOrliczBounded lam M p m x :=
  let ⟨r, hr, hlim⟩ := hx; ⟨r, hr, hlim.bddAbove_range⟩

/-! ### Elementary `rpow` Convexity and Subadditivity Helpers -/

private theorem weighted_rpow_le_of_one_le {X Y t q : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (ht0 : 0 < t) (ht1 : t < 1) (hq : 1 ≤ q) :
    (t * X + (1 - t) * Y) ^ q ≤ t * X ^ q + (1 - t) * Y ^ q := by
  simpa only [smul_eq_mul] using (convexOn_rpow hq).2 hX hY ht0.le (sub_nonneg.2 ht1.le)
    (add_sub_cancel t 1)

private theorem rpow_add_le_add_rpow_of_le_one {a b q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hq0 : 0 < q) (hq1 : q ≤ 1) : (a + b) ^ q ≤ a ^ q + b ^ q := by
  rcases eq_or_lt_of_le ha with rfl | ha'; · simp [Real.zero_rpow hq0.ne']
  rcases eq_or_lt_of_le hb with rfl | hb'; · simp [Real.zero_rpow hq0.ne']
  have hab : 0 < a + b := add_pos ha' hb'
  have hxq : a / (a + b) ≤ (a / (a + b)) ^ q := by
    simpa using Real.rpow_le_rpow_of_exponent_ge (div_pos ha' hab)
      ((div_le_one hab).2 (by linarith)) hq1
  have hyq : b / (a + b) ≤ (b / (a + b)) ^ q := by
    simpa using Real.rpow_le_rpow_of_exponent_ge (div_pos hb' hab)
      ((div_le_one hab).2 (by linarith)) hq1
  refine (one_le_div (Real.rpow_pos_of_pos hab _)).1 ?_
  rw [add_div, ← Real.div_rpow ha hab.le, ← Real.div_rpow hb hab.le]
  have hsum : a / (a + b) + b / (a + b) = 1 := by rw [← add_div, div_self hab.ne']
  linarith

private theorem rpow_add_le_const_mul {a b q H : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hq0 : 0 < q)
    (hqH : q ≤ H) : (a + b) ^ q ≤ max 1 (2 ^ (H - 1)) * (a ^ q + b ^ q) := by
  have hnn : 0 ≤ a ^ q + b ^ q := add_nonneg (Real.rpow_nonneg ha _) (Real.rpow_nonneg hb _)
  rcases le_or_gt q 1 with hq1 | hq1
  · exact (rpow_add_le_add_rpow_of_le_one ha hb hq0 hq1).trans
      (by simpa using mul_le_mul_of_nonneg_right (le_max_left 1 (2 ^ (H - 1))) hnn)
  · have hmid := weighted_rpow_le_of_one_le ha hb (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) hq1.le
    have h2q : (a + b) ^ q ≤ (2 : ℝ) ^ (q - 1) * (a ^ q + b ^ q) := by
      have heq : (a + b) ^ q = (2 : ℝ) ^ q * ((1 / 2) * a + (1 - 1 / 2) * b) ^ q := by
        rw [← Real.mul_rpow (by norm_num) (by positivity)]; congr 1; ring
      rw [heq]
      refine (mul_le_mul_of_nonneg_left hmid (Real.rpow_nonneg (by norm_num) _)).trans ?_
      have hsplit : (2 : ℝ) ^ q * ((1 / 2) * a ^ q + (1 - 1 / 2) * b ^ q) =
          ((2 : ℝ) ^ q * (2 : ℝ) ^ (-1 : ℝ)) * (a ^ q + b ^ q) := by rw [Real.rpow_neg_one]; ring
      rw [hsplit, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← sub_eq_add_neg]
    exact h2q.trans ((mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) hnn).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hnn))

/-! ### Linearity Over `ℂ(G)` (Theorem 4.1, `main.tex` line 458) -/

private theorem orliczVpMean_add_le {lam : ℕ → ℝ} (hlam : ∀ n, 0 ≤ lam n) (M : OrliczFun)
    {p : ℕ → ℝ} (hp0 : ∀ k, 0 < p k) (hpbdd : BddAbove (Set.range p)) (m : ℕ)
    (x y : ℕ → GeometricComplex) (Lx Ly : GeometricComplex) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁)
    (hr₂ : 0 < r₂) (n : ℕ) :
    let H := max 1 (sSup (Set.range p))
    orliczVpMean lam M p m (x + y) (Lx + Ly) (2 * max r₁ r₂) n ≤
      max 1 (2 ^ (H - 1)) *
        (orliczVpMean lam M p m x Lx r₁ n + orliczVpMean lam M p m y Ly r₂ n) := by
  intro H
  have hr3 : 0 < 2 * max r₁ r₂ := mul_pos two_pos (lt_of_lt_of_le hr₁ (le_max_left _ _))
  rw [orliczVpMean_def, orliczVpMean_def, orliczVpMean_def, ← mul_add, ← Finset.sum_add_distrib,
    ← mul_assoc, mul_comm (max 1 (2 ^ (H - 1))), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (hlam n))
  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k _ ↦ ?_
  have hlin : seqDiffIter m (fun j ↦ ((x + y) j).toComplex) k - (Lx + Ly).toComplex =
      (seqDiffIter m (fun j ↦ (x j).toComplex) k - Lx.toComplex) +
      (seqDiffIter m (fun j ↦ (y j).toComplex) k - Ly.toComplex) := by
    have h1 : (fun j ↦ ((x + y) j).toComplex) =
        (fun j ↦ (x j).toComplex) + (fun j ↦ (y j).toComplex) := rfl
    rw [h1, seqDiffIter_add]; simp only [Pi.add_apply, toComplex_add]; ring
  set u := ‖seqDiffIter m (fun j ↦ (x j).toComplex) k - Lx.toComplex‖
  set v := ‖seqDiffIter m (fun j ↦ (y j).toComplex) k - Ly.toComplex‖
  have hu_nn : 0 ≤ u / r₁ := div_nonneg (norm_nonneg _) hr₁.le
  have hv_nn : 0 ≤ v / r₂ := div_nonneg (norm_nonneg _) hr₂.le
  have hw_nn : 0 ≤ ‖seqDiffIter m (fun j ↦ ((x + y) j).toComplex) k - (Lx + Ly).toComplex‖ /
      (2 * max r₁ r₂) := div_nonneg (norm_nonneg _) hr3.le
  have hnorm : ‖seqDiffIter m (fun j ↦ ((x + y) j).toComplex) k - (Lx + Ly).toComplex‖ /
      (2 * max r₁ r₂) ≤ (1 / 2) * (u / r₁) + (1 / 2) * (v / r₂) := by
    rw [hlin]
    have hu1 : u / max r₁ r₂ ≤ u / r₁ :=
      div_le_div_of_nonneg_left (norm_nonneg _) hr₁ (le_max_left _ _)
    have hv1 : v / max r₁ r₂ ≤ v / r₂ :=
      div_le_div_of_nonneg_left (norm_nonneg _) hr₂ (le_max_right _ _)
    have htri := div_le_div_of_nonneg_right (norm_add_le
      (seqDiffIter m (fun j ↦ (x j).toComplex) k - Lx.toComplex)
      (seqDiffIter m (fun j ↦ (y j).toComplex) k - Ly.toComplex)) hr3.le
    linarith [show (u + v) / (2 * max r₁ r₂) =
      (1 / 2) * (u / max r₁ r₂) + (1 / 2) * (v / max r₁ r₂) by ring]
  have hMconv : M ((1 / 2) * (u / r₁) + (1 / 2) * (v / r₂)) ≤ M (u / r₁) + M (v / r₂) := by
    have hc := M.convex_comb_le (a := 1 / 2) (b := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num) hu_nn hv_nn
    linarith [M.nonneg hu_nn, M.nonneg hv_nn]
  have hMle : M (‖seqDiffIter m (fun j ↦ ((x + y) j).toComplex) k - (Lx + Ly).toComplex‖ /
      (2 * max r₁ r₂)) ≤ M (u / r₁) + M (v / r₂) :=
    (M.monotoneOn hw_nn (add_nonneg (mul_nonneg (by norm_num) hu_nn)
      (mul_nonneg (by norm_num) hv_nn)) hnorm).trans hMconv
  exact (Real.rpow_le_rpow (M.nonneg hw_nn) hMle (hp0 k).le).trans
    (rpow_add_le_const_mul (M.nonneg hu_nn) (M.nonneg hv_nn) (hp0 k)
      ((le_csSup hpbdd ⟨k, rfl⟩).trans (le_max_right _ _)))

private theorem orliczVpMean_zero_seq (lam : ℕ → ℝ) (M : OrliczFun) {p : ℕ → ℝ}
    (hp0 : ∀ k, 0 < p k) (m : ℕ) (r : ℝ) (n : ℕ) : orliczVpMean lam M p m 0 0 r n = 0 := by
  rw [orliczVpMean_def]
  have h0 : (fun j : ℕ ↦ ((0 : ℕ → GeometricComplex) j).toComplex) = 0 := rfl
  rw [h0, seqDiffIter_zero_seq]; simp [M.map_zero, Real.zero_rpow (hp0 _).ne']

private theorem orliczVpMean_smul_eq (lam : ℕ → ℝ) (M : OrliczFun) (p : ℕ → ℝ) (m : ℕ)
    {c : GeometricComplex} (hc : c ≠ 0) (x : ℕ → GeometricComplex) (L : GeometricComplex)
    (r : ℝ) (n : ℕ) :
    orliczVpMean lam M p m (c • x) (c * L) (‖c.toComplex‖ * r) n =
      orliczVpMean lam M p m x L r n := by
  have hcnorm : ‖c.toComplex‖ ≠ 0 := norm_ne_zero_iff.2 (fun h ↦ hc (toComplex_injective h))
  simp only [orliczVpMean_def]; congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hlin : seqDiffIter m (fun j ↦ ((c • x) j).toComplex) k - (c * L).toComplex =
      c.toComplex * (seqDiffIter m (fun j ↦ (x j).toComplex) k - L.toComplex) := by
    have h1 : (fun j ↦ ((c • x) j).toComplex) = c.toComplex • (fun j ↦ (x j).toComplex) := rfl
    rw [h1, seqDiffIter_smul]; simp only [Pi.smul_apply, smul_eq_mul, toComplex_mul, mul_sub]
  rw [hlin, norm_mul, mul_div_mul_left _ _ hcnorm]

section Linearity

variable (lam : ℕ → ℝ) (M : OrliczFun) (p : ℕ → ℝ) (m : ℕ)

theorem MemGeomVpOrlicz.zero (hp0 : ∀ k, 0 < p k) : MemGeomVpOrlicz lam M p m 0 :=
  ⟨0, 1, zero_lt_one, by simp [funext (orliczVpMean_zero_seq lam M hp0 m 1)]⟩

theorem MemGeomVpOrliczZero.zero (hp0 : ∀ k, 0 < p k) : MemGeomVpOrliczZero lam M p m 0 :=
  ⟨1, zero_lt_one, by simp [funext (orliczVpMean_zero_seq lam M hp0 m 1)]⟩

theorem MemGeomVpOrliczBounded.zero (hp0 : ∀ k, 0 < p k) : MemGeomVpOrliczBounded lam M p m 0 :=
  ⟨1, zero_lt_one, ⟨0, by rintro _ ⟨n, rfl⟩; exact (orliczVpMean_zero_seq lam M hp0 m 1 n).le⟩⟩

theorem MemGeomVpOrlicz.add (hlam : ∀ n, 0 ≤ lam n) (hp0 : ∀ k, 0 < p k)
    (hpbdd : BddAbove (Set.range p)) {x y : ℕ → GeometricComplex}
    (hx : MemGeomVpOrlicz lam M p m x) (hy : MemGeomVpOrlicz lam M p m y) :
    MemGeomVpOrlicz lam M p m (x + y) := by
  rcases hx with ⟨Lx, r₁, hr₁, hLx⟩; rcases hy with ⟨Ly, r₂, hr₂, hLy⟩
  have hpos : 0 < 2 * max r₁ r₂ := mul_pos two_pos (lt_of_lt_of_le hr₁ (le_max_left _ _))
  refine ⟨Lx + Ly, 2 * max r₁ r₂, hpos, squeeze_zero
    (fun n ↦ orliczVpMean_nonneg (hlam n) M p m (x + y) (Lx + Ly) hpos)
    (fun n ↦ orliczVpMean_add_le hlam M hp0 hpbdd m x y Lx Ly hr₁ hr₂ n) ?_⟩
  simpa using (hLx.add hLy).const_mul _

theorem MemGeomVpOrliczZero.add (hlam : ∀ n, 0 ≤ lam n) (hp0 : ∀ k, 0 < p k)
    (hpbdd : BddAbove (Set.range p)) {x y : ℕ → GeometricComplex}
    (hx : MemGeomVpOrliczZero lam M p m x) (hy : MemGeomVpOrliczZero lam M p m y) :
    MemGeomVpOrliczZero lam M p m (x + y) := by
  rcases hx with ⟨r₁, hr₁, hx0⟩; rcases hy with ⟨r₂, hr₂, hy0⟩
  have hpos : 0 < 2 * max r₁ r₂ := mul_pos two_pos (lt_of_lt_of_le hr₁ (le_max_left _ _))
  set H := max 1 (sSup (Set.range p))
  refine ⟨2 * max r₁ r₂, hpos, squeeze_zero
    (fun n ↦ orliczVpMean_nonneg (hlam n) M p m (x + y) 0 hpos)
    (fun n ↦ ?_) (by simpa using (hx0.add hy0).const_mul (max 1 (2 ^ (H - 1))))⟩
  simpa only [add_zero] using orliczVpMean_add_le hlam M hp0 hpbdd m x y 0 0 hr₁ hr₂ n

theorem MemGeomVpOrliczBounded.add (hlam : ∀ n, 0 ≤ lam n) (hp0 : ∀ k, 0 < p k)
    (hpbdd : BddAbove (Set.range p)) {x y : ℕ → GeometricComplex}
    (hx : MemGeomVpOrliczBounded lam M p m x) (hy : MemGeomVpOrliczBounded lam M p m y) :
    MemGeomVpOrliczBounded lam M p m (x + y) := by
  rcases hx with ⟨r₁, hr₁, Bx, hBx⟩; rcases hy with ⟨r₂, hr₂, By, hBy⟩
  have hpos : 0 < 2 * max r₁ r₂ := mul_pos two_pos (lt_of_lt_of_le hr₁ (le_max_left _ _))
  set H := max 1 (sSup (Set.range p))
  refine ⟨2 * max r₁ r₂, hpos, max 1 (2 ^ (H - 1)) * (Bx + By), ?_⟩
  rintro _ ⟨n, rfl⟩
  have hstep := orliczVpMean_add_le hlam M hp0 hpbdd m x y 0 0 hr₁ hr₂ n
  rw [add_zero] at hstep
  exact hstep.trans (mul_le_mul_of_nonneg_left (add_le_add (hBx ⟨n, rfl⟩) (hBy ⟨n, rfl⟩))
    (zero_le_one.trans (le_max_left _ _)))

theorem MemGeomVpOrlicz.smul (hp0 : ∀ k, 0 < p k) (c : GeometricComplex)
    {x : ℕ → GeometricComplex} (hx : MemGeomVpOrlicz lam M p m x) :
    MemGeomVpOrlicz lam M p m (c • x) := by
  rcases eq_or_ne c 0 with rfl | hc
  · simpa using MemGeomVpOrlicz.zero lam M p m hp0
  · rcases hx with ⟨L, r, hr, hL⟩
    have hcpos : 0 < ‖c.toComplex‖ := norm_pos_iff.2 (fun h ↦ hc (toComplex_injective h))
    refine ⟨c * L, ‖c.toComplex‖ * r, mul_pos hcpos hr, ?_⟩
    simpa only [funext (orliczVpMean_smul_eq lam M p m hc x L r)] using hL

theorem MemGeomVpOrliczZero.smul (hp0 : ∀ k, 0 < p k) (c : GeometricComplex)
    {x : ℕ → GeometricComplex} (hx : MemGeomVpOrliczZero lam M p m x) :
    MemGeomVpOrliczZero lam M p m (c • x) := by
  rcases eq_or_ne c 0 with rfl | hc
  · simpa using MemGeomVpOrliczZero.zero lam M p m hp0
  · rcases hx with ⟨r, hr, hx0⟩
    have hcpos : 0 < ‖c.toComplex‖ := norm_pos_iff.2 (fun h ↦ hc (toComplex_injective h))
    refine ⟨‖c.toComplex‖ * r, mul_pos hcpos hr, ?_⟩
    have heq := orliczVpMean_smul_eq lam M p m hc x 0 r
    simp only [mul_zero] at heq; simpa only [funext heq] using hx0

theorem MemGeomVpOrliczBounded.smul (hp0 : ∀ k, 0 < p k) (c : GeometricComplex)
    {x : ℕ → GeometricComplex} (hx : MemGeomVpOrliczBounded lam M p m x) :
    MemGeomVpOrliczBounded lam M p m (c • x) := by
  rcases eq_or_ne c 0 with rfl | hc
  · simpa using MemGeomVpOrliczBounded.zero lam M p m hp0
  · rcases hx with ⟨r, hr, hxB⟩
    have hcpos : 0 < ‖c.toComplex‖ := norm_pos_iff.2 (fun h ↦ hc (toComplex_injective h))
    refine ⟨‖c.toComplex‖ * r, mul_pos hcpos hr, ?_⟩
    have heq := orliczVpMean_smul_eq lam M p m hc x 0 r
    simp only [mul_zero] at heq; simpa only [funext heq] using hxB

/-- Bundled `ℂ(G)`-submodule `[V, λ, M, p]^G(Δ_G^m)`. -/
@[expose] def geomVpOrliczSubmodule (hlam : ∀ n, 0 ≤ lam n) (hp0 : ∀ k, 0 < p k)
    (hpbdd : BddAbove (Set.range p)) : Submodule GeometricComplex (ℕ → GeometricComplex) where
  carrier := {x | MemGeomVpOrlicz lam M p m x}
  zero_mem' := MemGeomVpOrlicz.zero lam M p m hp0
  add_mem' hx hy := hx.add lam M p m hlam hp0 hpbdd hy
  smul_mem' c _ hx := hx.smul lam M p m hp0 c

@[simp, grind =]
theorem mem_geomVpOrliczSubmodule_iff (hlam : ∀ n, 0 ≤ lam n) (hp0 : ∀ k, 0 < p k)
    (hpbdd : BddAbove (Set.range p)) {x : ℕ → GeometricComplex} :
    x ∈ geomVpOrliczSubmodule lam M p m hlam hp0 hpbdd ↔ MemGeomVpOrlicz lam M p m x := Iff.rfl

/-- Bundled `ℂ(G)`-submodule `[V, λ, M, p]_0^G(Δ_G^m)`. -/
@[expose] def geomVpOrliczZeroSubmodule (hlam : ∀ n, 0 ≤ lam n) (hp0 : ∀ k, 0 < p k)
    (hpbdd : BddAbove (Set.range p)) : Submodule GeometricComplex (ℕ → GeometricComplex) where
  carrier := {x | MemGeomVpOrliczZero lam M p m x}
  zero_mem' := MemGeomVpOrliczZero.zero lam M p m hp0
  add_mem' hx hy := hx.add lam M p m hlam hp0 hpbdd hy
  smul_mem' c _ hx := hx.smul lam M p m hp0 c

@[simp, grind =]
theorem mem_geomVpOrliczZeroSubmodule_iff (hlam : ∀ n, 0 ≤ lam n) (hp0 : ∀ k, 0 < p k)
    (hpbdd : BddAbove (Set.range p)) {x : ℕ → GeometricComplex} :
    x ∈ geomVpOrliczZeroSubmodule lam M p m hlam hp0 hpbdd ↔ MemGeomVpOrliczZero lam M p m x :=
  Iff.rfl

/-- Bundled `ℂ(G)`-submodule `[V, λ, M, p]_\infty^G(Δ_G^m)`. -/
@[expose] def geomVpOrliczBoundedSubmodule (hlam : ∀ n, 0 ≤ lam n) (hp0 : ∀ k, 0 < p k)
    (hpbdd : BddAbove (Set.range p)) : Submodule GeometricComplex (ℕ → GeometricComplex) where
  carrier := {x | MemGeomVpOrliczBounded lam M p m x}
  zero_mem' := MemGeomVpOrliczBounded.zero lam M p m hp0
  add_mem' hx hy := hx.add lam M p m hlam hp0 hpbdd hy
  smul_mem' c _ hx := hx.smul lam M p m hp0 c

@[simp, grind =]
theorem mem_geomVpOrliczBoundedSubmodule_iff (hlam : ∀ n, 0 ≤ lam n) (hp0 : ∀ k, 0 < p k)
    (hpbdd : BddAbove (Set.range p)) {x : ℕ → GeometricComplex} :
    x ∈ geomVpOrliczBoundedSubmodule lam M p m hlam hp0 hpbdd ↔
      MemGeomVpOrliczBounded lam M p m x := Iff.rfl

end Linearity

/-! ### Paranorm Structure on `[V, λ, M, p]_0^G(Δ_G^m)` (Theorem 4.2) -/

/-- Paranorm functional on `[V, λ, M, p]_0^G(Δ_G^m)` with exponent
`sInf (Set.range p) / max 1 (sSup (Set.range p))`. -/
@[expose] def geomVpOrliczZeroParanorm (lam : ℕ → ℝ) (M : OrliczFun) (p : ℕ → ℝ) (m : ℕ)
    (x : ℕ → GeometricComplex) : ℝ :=
  sInf {s : ℝ | ∃ r > 0,
    s = r ^ (sInf (Set.range p) / max 1 (sSup (Set.range p))) ∧
      ∀ n : ℕ, (orliczVpMean lam M p m x 0 r n) ^ (1 / max 1 (sSup (Set.range p))) ≤ 1}

theorem geomVpOrliczZeroParanorm_def (lam : ℕ → ℝ) (M : OrliczFun) (p : ℕ → ℝ) (m : ℕ)
    (x : ℕ → GeometricComplex) :
    geomVpOrliczZeroParanorm lam M p m x =
      sInf {s : ℝ | ∃ r > 0,
        s = r ^ (sInf (Set.range p) / max 1 (sSup (Set.range p))) ∧
          ∀ n : ℕ, (orliczVpMean lam M p m x 0 r n) ^ (1 / max 1 (sSup (Set.range p))) ≤ 1} :=
  rfl

private theorem pmin_le_apply {p : ℕ → ℝ} (hp0 : ∀ k, 0 < p k) (k : ℕ) :
    sInf (Set.range p) ≤ p k :=
  csInf_le ⟨0, by rintro _ ⟨j, rfl⟩; exact (hp0 j).le⟩ ⟨k, rfl⟩

private theorem alpha_pos_le_one {p : ℕ → ℝ} (hp0 : ∀ k, 0 < p k)
    (hpbdd : BddAbove (Set.range p)) (hpmin : 0 < sInf (Set.range p)) :
    0 < sInf (Set.range p) / max 1 (sSup (Set.range p)) ∧
      sInf (Set.range p) / max 1 (sSup (Set.range p)) ≤ 1 := by
  have hHpos : 0 < max 1 (sSup (Set.range p)) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  exact ⟨div_pos hpmin hHpos, (div_le_one hHpos).2
    ((pmin_le_apply hp0 0).trans ((le_csSup hpbdd ⟨0, rfl⟩).trans (le_max_right _ _)))⟩

private theorem paranormSet_nonempty {lam : ℕ → ℝ} (hlam : IsValleePoussinWeight lam)
    {M : OrliczFun} {p : ℕ → ℝ} (hp0 : ∀ k, 0 < p k) (hpmin : 0 < sInf (Set.range p))
    {m : ℕ} {x : ℕ → GeometricComplex} (hx : MemGeomVpOrliczZero lam M p m x) :
    {s : ℝ | ∃ r > 0,
      s = r ^ (sInf (Set.range p) / max 1 (sSup (Set.range p))) ∧
        ∀ n : ℕ,
          (orliczVpMean lam M p m x 0 r n) ^ (1 / max 1 (sSup (Set.range p))) ≤ 1}.Nonempty := by
  rcases hx with ⟨r₀, hr₀, hlim⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually_le_const zero_lt_one)
  set H := max 1 (sSup (Set.range p))
  have hHpos : 0 < H := zero_lt_one.trans_le (le_max_left _ _)
  have h_each : ∀ n : ℕ, ∃ r_n > 0, orliczVpMean lam M p m x 0 r_n n ≤ 1 := by
    intro n
    set η : ℝ := min 1 ((lam n / (((vpBlock lam n).card : ℝ) + 1)) ^ (1 / sInf (Set.range p)))
    have hη_pos : 0 < η := lt_min zero_lt_one
      (Real.rpow_pos_of_pos (div_pos (hlam.pos n) (by positivity)) _)
    obtain ⟨δ, hδ_pos, hδ⟩ :=
      Metric.continuousWithinAt_iff.1 (M.continuousOn 0 (Set.mem_Ici.2 le_rfl)) η hη_pos
    set U := (vpBlock lam n).sup' (hlam.vpBlock_nonempty n)
      fun k ↦ ‖seqDiffIter m (fun j ↦ (x j).toComplex) k‖
    set r_n := max 1 (2 * U / δ)
    have hrn_pos : 0 < r_n := zero_lt_one.trans_le (le_max_left _ _)
    refine ⟨r_n, hrn_pos, ?_⟩
    rw [orliczVpMean_def]
    have hterm : ∀ k ∈ vpBlock lam n,
        (M (‖seqDiffIter m (fun j ↦ (x j).toComplex) k - 0‖ / r_n)) ^ (p k) ≤
          lam n / (((vpBlock lam n).card : ℝ) + 1) := by
      intro k hk; rw [sub_zero]
      have hu_le : ‖seqDiffIter m (fun j ↦ (x j).toComplex) k‖ ≤ U :=
        Finset.le_sup' (fun j ↦ ‖seqDiffIter m (fun i ↦ (x i).toComplex) j‖) hk
      have hnn : 0 ≤ ‖seqDiffIter m (fun j ↦ (x j).toComplex) k‖ / r_n :=
        div_nonneg (norm_nonneg _) hrn_pos.le
      have hdiv_lt : ‖seqDiffIter m (fun j ↦ (x j).toComplex) k‖ / r_n < δ := by
        have h3 : U / r_n ≤ δ / 2 := by
          rw [div_le_div_iff₀ hrn_pos two_pos]
          linarith [(div_le_iff₀ hδ_pos).1 (le_max_right (1 : ℝ) (2 * U / δ))]
        exact lt_of_le_of_lt (div_le_div_of_nonneg_right hu_le hrn_pos.le) (by linarith)
      have hM_le : M (‖seqDiffIter m (fun j ↦ (x j).toComplex) k‖ / r_n) ≤ η := by
        have hdist := hδ hnn (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]; exact hdiv_lt)
        rw [M.map_zero, Real.dist_eq, sub_zero, abs_of_nonneg (M.nonneg hnn)] at hdist
        exact hdist.le
      calc (M (‖seqDiffIter m (fun j ↦ (x j).toComplex) k‖ / r_n)) ^ (p k)
            ≤ η ^ (p k) := Real.rpow_le_rpow (M.nonneg hnn) hM_le (hp0 k).le
        _ ≤ η ^ (sInf (Set.range p)) :=
            Real.rpow_le_rpow_of_exponent_ge hη_pos (min_le_left _ _) (pmin_le_apply hp0 k)
        _ ≤ ((lam n / (((vpBlock lam n).card : ℝ) + 1)) ^ (1 / sInf (Set.range p))) ^
              (sInf (Set.range p)) := Real.rpow_le_rpow hη_pos.le (min_le_right _ _) hpmin.le
        _ = lam n / (((vpBlock lam n).card : ℝ) + 1) := by
            rw [one_div]; exact Real.rpow_inv_rpow (div_nonneg (hlam.nonneg n) (by positivity))
              hpmin.ne'
    have hsum : ∑ k ∈ vpBlock lam n,
        (M (‖seqDiffIter m (fun j ↦ (x j).toComplex) k - 0‖ / r_n)) ^ (p k) ≤ lam n := by
      refine (Finset.sum_le_sum hterm).trans ?_
      simp only [Finset.sum_const, nsmul_eq_mul]
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith [hlam.nonneg n]
    exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 (hlam.nonneg n))).trans_eq
      (inv_mul_cancel₀ (hlam.ne_zero n))
  choose R hRpos hRle using h_each
  set r' : ℝ := max r₀ ((Finset.range (N + 1)).sup' Finset.nonempty_range_add_one R)
  have hr_pos : 0 < r' := lt_of_lt_of_le hr₀ (le_max_left _ _)
  refine ⟨r' ^ (sInf (Set.range p) / H), r', hr_pos, rfl, fun n ↦ ?_⟩
  have hle1 : orliczVpMean lam M p m x 0 r' n ≤ 1 := by
    by_cases hn : N ≤ n
    · exact (orliczVpMean_anti_r (hlam.nonneg n) M hp0 m x 0 hr₀ (le_max_left _ _)).trans (hN n hn)
    · exact (orliczVpMean_anti_r (hlam.nonneg n) M hp0 m x 0 (hRpos n)
        ((Finset.le_sup' R (Finset.mem_range.2 (by omega))).trans (le_max_right _ _))).trans
        (hRle n)
  exact (Real.rpow_le_rpow (orliczVpMean_nonneg (hlam.nonneg n) M p m x 0 hr_pos) hle1
    (one_div_pos.2 hHpos).le).trans_eq (Real.one_rpow _)

theorem geomVpOrliczZeroParanorm_nonneg (lam : ℕ → ℝ) (M : OrliczFun) (p : ℕ → ℝ) (m : ℕ)
    (x : ℕ → GeometricComplex) : 0 ≤ geomVpOrliczZeroParanorm lam M p m x :=
  Real.sInf_nonneg fun _ ⟨_, hr, h, _⟩ ↦ h ▸ Real.rpow_nonneg hr.le _

theorem geomVpOrliczZeroParanorm_zero (lam : ℕ → ℝ) (M : OrliczFun) {p : ℕ → ℝ}
    (hp0 : ∀ k, 0 < p k) (hpbdd : BddAbove (Set.range p)) (hpmin : 0 < sInf (Set.range p))
    (m : ℕ) : geomVpOrliczZeroParanorm lam M p m 0 = 0 := by
  refine le_antisymm ?_ (geomVpOrliczZeroParanorm_nonneg lam M p m 0)
  set α := sInf (Set.range p) / max 1 (sSup (Set.range p))
  have hα0 : 0 < α := (alpha_pos_le_one hp0 hpbdd hpmin).1
  have hHpos : 0 < max 1 (sSup (Set.range p)) := zero_lt_one.trans_le (le_max_left _ _)
  have hle : ∀ r > 0, geomVpOrliczZeroParanorm lam M p m 0 ≤ r ^ α := fun r hr ↦
    csInf_le ⟨0, fun _ ⟨_, hq, h, _⟩ ↦ h ▸ Real.rpow_nonneg hq.le _⟩ ⟨r, hr, rfl, fun n ↦ by
      rw [orliczVpMean_zero_seq lam M hp0 m r n, Real.zero_rpow (one_div_pos.2 hHpos).ne']
      exact zero_le_one⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]
  exact (hle _ (Real.rpow_pos_of_pos hε _)).trans_eq (Real.rpow_inv_rpow hε.le hα0.ne')

/-- Without `0 < sInf (Set.range p)` (e.g. `p_k = 1 / (k + 1)`), the infimum exponent vanishes and
`geomVpOrliczZeroParanorm lam M p m 0 = 1 ≠ 0` for every `lam`, `M`, `m`. -/
theorem exists_bounded_pos_seq_geomVpOrliczZeroParanorm_zero_ne_zero
    (lam : ℕ → ℝ) (M : OrliczFun) (m : ℕ) :
    ∃ p : ℕ → ℝ, (∀ k, 0 < p k) ∧ BddAbove (Set.range p) ∧ sInf (Set.range p) = 0 ∧
      geomVpOrliczZeroParanorm lam M p m 0 ≠ 0 := by
  let p : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
  have hp0 : ∀ k, 0 < p k := fun k ↦ by dsimp [p]; positivity
  have hpbdd : BddAbove (Set.range p) := ⟨1, by
    rintro _ ⟨k, rfl⟩
    exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])⟩
  have hpinf : sInf (Set.range p) = 0 := by
    refine le_antisymm ?_ (Real.sInf_nonneg fun _ ⟨k, hk⟩ ↦ hk ▸ (hp0 k).le)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    obtain ⟨N, hN⟩ := exists_nat_gt ε⁻¹
    have hle : p N ≤ ε := by
      dsimp [p]
      exact (inv_le_iff_one_le_mul₀ (by positivity)).2
        (by nlinarith [mul_inv_cancel₀ hε.ne'])
    have hmem : p N ∈ Set.range p := ⟨N, rfl⟩
    have hbdd_below : BddBelow (Set.range p) := ⟨0, by rintro _ ⟨k, rfl⟩; exact (hp0 k).le⟩
    exact (csInf_le hbdd_below hmem).trans hle
  have hpara : geomVpOrliczZeroParanorm lam M p m 0 = 1 := by
    rw [geomVpOrliczZeroParanorm_def]
    set H := max 1 (sSup (Set.range p))
    have hHpos : 0 < H := zero_lt_one.trans_le (le_max_left _ _)
    have hexp : sInf (Set.range p) / H = 0 := by rw [hpinf, zero_div]
    have hset : {s : ℝ | ∃ r > 0, s = r ^ (sInf (Set.range p) / H) ∧
        ∀ n : ℕ, (orliczVpMean lam M p m 0 0 r n) ^ (1 / H) ≤ 1} = {1} := by
      ext s
      simp only [hexp, Real.rpow_zero, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      refine ⟨fun ⟨_, _, hs, _⟩ ↦ hs, fun hs ↦ ⟨1, zero_lt_one, hs, fun n ↦ ?_⟩⟩
      rw [orliczVpMean_zero_seq lam M hp0 m 1 n, Real.zero_rpow (one_div_pos.2 hHpos).ne']
      exact zero_le_one
    rw [hset, csInf_singleton]
  exact ⟨p, hp0, hpbdd, hpinf, by rw [hpara]; exact one_ne_zero⟩

/-- Refutation of the fixed-index paranorm exponent `(p_n)^G / H` in Theorem 4.2
(`main.tex`, line 466): for every fixed index `n₀ : ℕ` and difference order `m : ℕ`, with
`p k = if k = n₀ then 1 else 1 / 2` (which satisfies `∀ k, 0 < p k`, `BddAbove (Set.range p)`,
and `0 < sInf (Set.range p)`), `lam = cesaroWeight`, and `M = OrliczFun.power 1 le_rfl`,
subadditivity fails on two elements `x, y ∈ [C, 1, id, p]_0^G(Δ_G^m)`. -/
theorem exists_fixedIndex_orliczParanorm_not_subadditive (m n₀ : ℕ) :
    let lam := cesaroWeight
    let M := OrliczFun.power 1 le_rfl
    let p : ℕ → ℝ := fun k ↦ if k = n₀ then 1 else 1 / 2
    let H := max 1 (sSup (Set.range p))
    let gFixed : (ℕ → GeometricComplex) → ℝ := fun z ↦
      sInf {s : ℝ | ∃ r > 0, s = r ^ (p n₀ / H) ∧
        ∀ n : ℕ, (orliczVpMean lam M p m z 0 r n) ^ (1 / H) ≤ 1}
    (∀ k, 0 < p k) ∧ BddAbove (Set.range p) ∧ 0 < sInf (Set.range p) ∧
      ∃ x y : ℕ → GeometricComplex,
        MemGeomVpOrliczZero lam M p m x ∧ MemGeomVpOrliczZero lam M p m y ∧
          gFixed x + gFixed y < gFixed (x + y) := by
  intro lam M p H gFixed
  have hp0 : ∀ k, 0 < p k := fun k ↦ by dsimp [p]; split_ifs <;> norm_num
  have hpbdd : BddAbove (Set.range p) := ⟨1, by
    rintro _ ⟨k, rfl⟩; dsimp [p]; split_ifs <;> norm_num⟩
  have hpmin : 0 < sInf (Set.range p) := by
    refine lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) ?_
    refine le_csInf (Set.range_nonempty p) fun _ ⟨k, hk⟩ ↦ ?_
    subst hk; dsimp [p]; split_ifs <;> norm_num
  have hsup : sSup (Set.range p) = 1 :=
    le_antisymm (csSup_le (Set.range_nonempty p) fun _ ⟨k, hk⟩ ↦ by
      subst hk; dsimp [p]; split_ifs <;> norm_num)
      (le_csSup hpbdd ⟨n₀, by simp [p]⟩)
  have hH1 : H = 1 := by simp [H, hsup]
  have hexp : p n₀ / H = 1 := by simp [p, hH1]
  let d₁ : ℕ → ℂ := fun j ↦ if j = n₀ + 1 then 1 else 0
  let d₂ : ℕ → ℂ := fun j ↦ if j = n₀ + 2 then 1 else 0
  let x : ℕ → GeometricComplex := fun k ↦ ofComplex (antiDiff m d₁ k)
  let y : ℕ → GeometricComplex := fun k ↦ ofComplex (antiDiff m d₂ k)
  have hdx : (fun j ↦ seqDiffIter m (fun i ↦ (x i).toComplex) j) = d₁ := by simp [x]
  have hdy : (fun j ↦ seqDiffIter m (fun i ↦ (y i).toComplex) j) = d₂ := by simp [y]
  have hdxy : (fun j ↦ seqDiffIter m (fun i ↦ ((x + y) i).toComplex) j) = d₁ + d₂ := by
    funext j
    change seqDiffIter m ((fun i ↦ (x i).toComplex) + (fun i ↦ (y i).toComplex)) j = d₁ j + d₂ j
    rw [seqDiffIter_add]
    exact congrArg₂ (· + ·) (congrFun hdx j) (congrFun hdy j)
  have hdxy' : ∀ k, seqDiffIter m (fun j ↦ (x j + y j).toComplex) k = d₁ k + d₂ k :=
    congrFun hdxy
  have hmean_d : ∀ (a : ℕ) (ha : a ≠ n₀) {r : ℝ} (hr : 0 < r)
      (z : ℕ → GeometricComplex) (hdz : (fun j ↦ seqDiffIter m (fun i ↦ (z i).toComplex) j) =
        fun j ↦ if j = a then 1 else 0) (n : ℕ),
      orliczVpMean lam M p m z 0 r n =
        if a ≤ n then ((n : ℝ) + 1)⁻¹ * (r⁻¹) ^ (1 / 2 : ℝ) else 0 := by
    intro a ha r hr z hdz n
    simp only [orliczVpMean_def, lam, M, vpBlock_cesaroWeight, cesaroWeight_apply,
      OrliczFun.power_apply, Real.rpow_one, toComplex_zero, sub_zero, hdz]
    have hterm : ∀ k : ℕ,
        (‖if k = a then (1 : ℂ) else 0‖ / r) ^ p k =
          if k = a then (r⁻¹) ^ (1 / 2 : ℝ) else 0 := by
      intro k
      by_cases hka : k = a
      · have hp_half : p a = 1 / 2 := by
          dsimp [p]
          split_ifs
          · contradiction
          · rfl
        rw [hka, hp_half]
        simp [one_div]
      · simp [hka, Real.zero_rpow (hp0 k).ne']
    simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_range, Nat.lt_succ_iff]
    split_ifs <;> ring
  have hx_mem : MemGeomVpOrliczZero lam M p m x := by
    refine ⟨1, zero_lt_one, ?_⟩
    have hbound : ∀ n, orliczVpMean lam M p m x 0 1 n ≤ ((n : ℝ) + 1)⁻¹ := fun n ↦ by
      rw [hmean_d (n₀ + 1) (by omega) zero_lt_one x hdx n]
      split_ifs
      · simp only [inv_one, Real.one_rpow, mul_one, le_refl]
      · positivity
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    exact squeeze_zero (fun n ↦ orliczVpMean_nonneg
      (isValleePoussinWeight_cesaroWeight.nonneg n) M p m x 0 zero_lt_one) hbound hinv
  have hy_mem : MemGeomVpOrliczZero lam M p m y := by
    refine ⟨1, zero_lt_one, ?_⟩
    have hbound : ∀ n, orliczVpMean lam M p m y 0 1 n ≤ ((n : ℝ) + 1)⁻¹ := fun n ↦ by
      rw [hmean_d (n₀ + 2) (by omega) zero_lt_one y hdy n]
      split_ifs
      · simp only [inv_one, Real.one_rpow, mul_one, le_refl]
      · positivity
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    exact squeeze_zero (fun n ↦ orliczVpMean_nonneg
      (isValleePoussinWeight_cesaroWeight.nonneg n) M p m y 0 zero_lt_one) hbound hinv
  have hgx : gFixed x ≤ ((n₀ + 2 : ℝ) ^ 2)⁻¹ := by
    refine csInf_le ⟨0, fun _ ⟨r, hr, hs, _⟩ ↦ hs ▸ Real.rpow_nonneg hr.le _⟩
      ⟨((n₀ + 2 : ℝ) ^ 2)⁻¹, by positivity, by simp [hexp], fun n ↦ ?_⟩
    rw [hH1, div_one, Real.rpow_one, hmean_d (n₀ + 1) (by omega) (by positivity) x hdx n]
    split_ifs with hn
    · have hn2 : (n₀ + 2 : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast (by omega : n₀ + 2 ≤ n + 1)
      have hr2 : ((((n₀ + 2 : ℝ) ^ 2)⁻¹)⁻¹) ^ (1 / 2 : ℝ) = (n₀ + 2 : ℝ) := by
        rw [inv_inv, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      rw [hr2]
      exact (inv_mul_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).2 (by linarith)
    · norm_num
  have hgy : gFixed y ≤ ((n₀ + 3 : ℝ) ^ 2)⁻¹ := by
    refine csInf_le ⟨0, fun _ ⟨r, hr, hs, _⟩ ↦ hs ▸ Real.rpow_nonneg hr.le _⟩
      ⟨((n₀ + 3 : ℝ) ^ 2)⁻¹, by positivity, by simp [hexp], fun n ↦ ?_⟩
    rw [hH1, div_one, Real.rpow_one, hmean_d (n₀ + 2) (by omega) (by positivity) y hdy n]
    split_ifs with hn
    · have hn3 : (n₀ + 3 : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast (by omega : n₀ + 3 ≤ n + 1)
      have hr2 : ((((n₀ + 3 : ℝ) ^ 2)⁻¹)⁻¹) ^ (1 / 2 : ℝ) = (n₀ + 3 : ℝ) := by
        rw [inv_inv, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      rw [hr2]
      exact (inv_mul_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).2 (by linarith)
    · norm_num
  have hgxy_ne : {s : ℝ | ∃ r > 0, s = r ^ (p n₀ / H) ∧
      ∀ n : ℕ, (orliczVpMean lam M p m (x + y) 0 r n) ^ (1 / H) ≤ 1}.Nonempty := by
    refine ⟨1, 1, zero_lt_one, by simp [hexp], fun n ↦ ?_⟩
    rw [hH1, div_one, Real.rpow_one, orliczVpMean_def]
    simp only [lam, M, vpBlock_cesaroWeight, cesaroWeight_apply, OrliczFun.power_apply,
      Real.rpow_one, toComplex_zero, sub_zero, div_one, Pi.add_apply]
    simp_rw [hdxy']
    have hsum_le : ∑ k ∈ Finset.range (n + 1), ‖d₁ k + d₂ k‖ ^ p k ≤
        if n = 0 then (0 : ℝ) else 2 := by
      have hsub : ∑ k ∈ Finset.range (n + 1), ‖d₁ k + d₂ k‖ ^ p k ≤
          (if n₀ + 1 < n + 1 then (1 : ℝ) else 0) +
            if n₀ + 2 < n + 1 then (1 : ℝ) else 0 := by
        have hterm : ∀ k, ‖d₁ k + d₂ k‖ ^ p k =
            (if k = n₀ + 1 then (1 : ℝ) else 0) + if k = n₀ + 2 then 1 else 0 := by
          intro k
          by_cases h1 : k = n₀ + 1
          · subst h1; simp [d₁, d₂]
          · by_cases h2 : k = n₀ + 2
            · subst h2; simp [d₁, d₂]
            · simp [d₁, d₂, h1, h2, Real.zero_rpow (hp0 k).ne']
        simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_range]
        exact le_rfl
      refine hsub.trans ?_
      split_ifs <;> linarith
    rcases n with _ | n
    · simp only [Nat.cast_zero, zero_add, inv_one, one_mul, ↓reduceIte] at hsum_le ⊢
      exact hsum_le.trans zero_le_one
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at hsum_le
      have hn2 : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : 2 ≤ n + 2)
      refine (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans ?_
      exact (inv_mul_le_iff₀ (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) + 1)).2 (by linarith)
  have hgxy_ge : 4 * ((n₀ + 3 : ℝ) ^ 2)⁻¹ ≤ gFixed (x + y) := by
    refine le_csInf hgxy_ne ?_
    rintro s ⟨r, hr, hs, hall⟩
    rw [hexp, Real.rpow_one] at hs
    have hmean := hall (n₀ + 2)
    rw [hH1, div_one, Real.rpow_one, orliczVpMean_def] at hmean
    simp only [lam, M, vpBlock_cesaroWeight, cesaroWeight_apply, OrliczFun.power_apply,
      Real.rpow_one, toComplex_zero, sub_zero, Pi.add_apply] at hmean
    simp_rw [hdxy'] at hmean
    have hsum_eq : ∑ k ∈ Finset.range (n₀ + 2 + 1), (‖d₁ k + d₂ k‖ / r) ^ p k =
        2 * (r⁻¹) ^ (1 / 2 : ℝ) := by
      have hterm : ∀ k, (‖d₁ k + d₂ k‖ / r) ^ p k =
          (if k = n₀ + 1 then (r⁻¹) ^ (1 / 2 : ℝ) else 0) +
            if k = n₀ + 2 then (r⁻¹) ^ (1 / 2 : ℝ) else 0 := by
        intro k
        by_cases h1 : k = n₀ + 1
        · subst h1
          have hp_half : p (n₀ + 1) = 1 / 2 := by simp [p]
          simp [d₁, d₂, hp_half, one_div]
        · by_cases h2 : k = n₀ + 2
          · subst h2
            have hp_half : p (n₀ + 2) = 1 / 2 := by simp [p]
            simp [d₁, d₂, hp_half, one_div]
          · simp [d₁, d₂, h1, h2, Real.zero_rpow (hp0 k).ne']
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_range]
      have hlt1 : n₀ + 1 < n₀ + 2 + 1 := by omega
      have hlt2 : n₀ + 2 < n₀ + 2 + 1 := by omega
      simp only [hlt1, hlt2, ↓reduceIte]; ring
    rw [hsum_eq] at hmean
    have hden : 0 < ((n₀ + 2 : ℕ) : ℝ) + 1 := by positivity
    have hden_eq : ((n₀ + 2 : ℕ) : ℝ) + 1 = (n₀ : ℝ) + 3 := by push_cast; ring
    rw [hden_eq] at hmean
    have hle_half : 2 * (r⁻¹) ^ (1 / 2 : ℝ) ≤ (n₀ : ℝ) + 3 := by
      rw [inv_mul_le_iff₀ (by positivity : (0 : ℝ) < (n₀ : ℝ) + 3), mul_one] at hmean
      exact hmean
    have hsq : 4 * r⁻¹ ≤ ((n₀ : ℝ) + 3) ^ 2 := by
      have hpow := pow_le_pow_left₀ (by positivity) hle_half 2
      have hr2 : ((r⁻¹) ^ (1 / 2 : ℝ)) ^ 2 = r⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      nlinarith [hr2]
    have hgoal : 4 * ((n₀ + 3 : ℝ) ^ 2)⁻¹ ≤ r := by
      have hsq' : 4 * r⁻¹ ≤ (n₀ + 3 : ℝ) ^ 2 := by simpa using hsq
      calc 4 * ((n₀ + 3 : ℝ) ^ 2)⁻¹
          = (4 * r⁻¹) * (r * ((n₀ + 3 : ℝ) ^ 2)⁻¹) := by field_simp
        _ ≤ (n₀ + 3 : ℝ) ^ 2 * (r * ((n₀ + 3 : ℝ) ^ 2)⁻¹) :=
            mul_le_mul_of_nonneg_right hsq' (by positivity)
        _ = r := by field_simp
    exact hs ▸ hgoal
  have hstrict : ((n₀ + 2 : ℝ) ^ 2)⁻¹ + ((n₀ + 3 : ℝ) ^ 2)⁻¹ < 4 * ((n₀ + 3 : ℝ) ^ 2)⁻¹ := by
    have h2 : (0 : ℝ) < (n₀ : ℝ) + 2 := by positivity
    have h3 : (0 : ℝ) < (n₀ : ℝ) + 3 := by positivity
    rw [← sub_pos]
    have heq : 4 * ((n₀ + 3 : ℝ) ^ 2)⁻¹ - (((n₀ + 2 : ℝ) ^ 2)⁻¹ + ((n₀ + 3 : ℝ) ^ 2)⁻¹) =
        (2 * (n₀ : ℝ) ^ 2 + 6 * (n₀ : ℝ) + 3) / (((n₀ : ℝ) + 2) ^ 2 * ((n₀ : ℝ) + 3) ^ 2) := by
      field_simp; ring
    rw [heq]
    positivity
  exact ⟨hp0, hpbdd, hpmin, x, y, hx_mem, hy_mem, by linarith⟩

theorem geomVpOrliczZeroParanorm_neg (lam : ℕ → ℝ) (M : OrliczFun) (p : ℕ → ℝ) (m : ℕ)
    (x : ℕ → GeometricComplex) :
    geomVpOrliczZeroParanorm lam M p m (-x) = geomVpOrliczZeroParanorm lam M p m x := by
  have heq : ∀ r n, orliczVpMean lam M p m (-x) 0 r n = orliczVpMean lam M p m x 0 r n := by
    intro r n; simp only [orliczVpMean_def, toComplex_zero, sub_zero]; congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hneg : (fun j ↦ ((-x) j).toComplex) = -(fun j ↦ (x j).toComplex) := rfl
    rw [hneg, seqDiffIter_neg, Pi.neg_apply, norm_neg]
  simp only [geomVpOrliczZeroParanorm_def, heq]

private theorem finset_rpow_add_rpow_inv_le {ι : Type*} (s : Finset ι) {p : ι → ℝ}
    (hp0 : ∀ k, 0 < p k) {H : ℝ} (hH1 : 1 ≤ H) (hpH : ∀ k, p k ≤ H) (a b : ι → ℝ)
    (ha : ∀ k ∈ s, 0 ≤ a k) (hb : ∀ k ∈ s, 0 ≤ b k) :
    (∑ k ∈ s, (a k + b k) ^ (p k)) ^ (1 / H) ≤
      (∑ k ∈ s, (a k) ^ (p k)) ^ (1 / H) + (∑ k ∈ s, (b k) ^ (p k)) ^ (1 / H) := by
  have hHpos : 0 < H := zero_lt_one.trans_le hH1
  have hSa_sum_nn := Finset.sum_nonneg fun k hk ↦ Real.rpow_nonneg (ha k hk) (p k)
  have hSb_sum_nn := Finset.sum_nonneg fun k hk ↦ Real.rpow_nonneg (hb k hk) (p k)
  set Sa : ℝ := (∑ k ∈ s, (a k) ^ (p k)) ^ (1 / H)
  set Sb : ℝ := (∑ k ∈ s, (b k) ^ (p k)) ^ (1 / H)
  have hSa_nn : 0 ≤ Sa := Real.rpow_nonneg hSa_sum_nn _
  have hSb_nn : 0 ≤ Sb := Real.rpow_nonneg hSb_sum_nn _
  have hSaH : Sa ^ H = ∑ k ∈ s, (a k) ^ (p k) := by
    simpa only [Sa, one_div] using Real.rpow_inv_rpow hSa_sum_nn hHpos.ne'
  have hSbH : Sb ^ H = ∑ k ∈ s, (b k) ^ (p k) := by
    simpa only [Sb, one_div] using Real.rpow_inv_rpow hSb_sum_nn hHpos.ne'
  by_cases hSa0 : Sa = 0
  · have ha0 : ∀ k ∈ s, a k = 0 := fun k hk ↦ (Real.rpow_eq_zero (ha k hk) (hp0 k).ne').1
      ((Finset.sum_eq_zero_iff_of_nonneg fun j hj ↦ Real.rpow_nonneg (ha j hj) _).1
        (by rw [← hSaH, hSa0, Real.zero_rpow hHpos.ne']) k hk)
    rw [Finset.sum_congr rfl fun k hk ↦ by rw [ha0 k hk, zero_add], hSa0, zero_add]
  by_cases hSb0 : Sb = 0
  · have hb0 : ∀ k ∈ s, b k = 0 := fun k hk ↦ (Real.rpow_eq_zero (hb k hk) (hp0 k).ne').1
      ((Finset.sum_eq_zero_iff_of_nonneg fun j hj ↦ Real.rpow_nonneg (hb j hj) _).1
        (by rw [← hSbH, hSb0, Real.zero_rpow hHpos.ne']) k hk)
    rw [Finset.sum_congr rfl fun k hk ↦ by rw [hb0 k hk, add_zero], hSb0, add_zero]
  have hSa_pos : 0 < Sa := lt_of_le_of_ne hSa_nn (Ne.symm hSa0)
  have hSb_pos : 0 < Sb := lt_of_le_of_ne hSb_nn (Ne.symm hSb0)
  have hSab_pos : 0 < Sa + Sb := add_pos hSa_pos hSb_pos
  set t : ℝ := Sa / (Sa + Sb)
  have ht0 : 0 < t := div_pos hSa_pos hSab_pos
  have ht1 : t < 1 := (div_lt_one hSab_pos).2 (by linarith)
  have h1t_eq : 1 - t = Sb / (Sa + Sb) := by simp only [t]; field_simp; ring
  have h1t0 : 0 < 1 - t := sub_pos.2 ht1
  have h1t1 : 1 - t < 1 := by linarith
  have hsum_norm : ∑ k ∈ s, (a k + b k) ^ (p k) / (Sa + Sb) ^ H ≤ 1 := by
    have hterm : ∀ k ∈ s, (a k + b k) ^ (p k) / (Sa + Sb) ^ H ≤
        t * ((a k) ^ (p k) / Sa ^ H) + (1 - t) * ((b k) ^ (p k) / Sb ^ H) := by
      intro k hk
      rcases le_or_gt (p k) 1 with hpk1 | hpk1
      · have hsub := rpow_add_le_add_rpow_of_le_one (ha k hk) (hb k hk) (hp0 k) hpk1
        have ha_div : (a k) ^ (p k) / (Sa + Sb) ^ H = t ^ H * ((a k) ^ (p k) / Sa ^ H) := by
          simp only [t, Real.div_rpow hSa_nn hSab_pos.le]; field_simp [hSa_pos.ne', hSab_pos.ne']
        have hb_div : (b k) ^ (p k) / (Sa + Sb) ^ H =
            (1 - t) ^ H * ((b k) ^ (p k) / Sb ^ H) := by
          simp only [h1t_eq, Real.div_rpow hSb_nn hSab_pos.le]
          field_simp [hSb_pos.ne', hSab_pos.ne']
        refine (div_le_div_of_nonneg_right hsub (Real.rpow_nonneg hSab_pos.le _)).trans ?_
        rw [add_div, ha_div, hb_div]
        gcongr
        · exact div_nonneg (Real.rpow_nonneg (ha k hk) _) (Real.rpow_nonneg hSa_nn _)
        · exact Real.rpow_le_self_of_le_one ht0.le ht1.le hH1
        · exact div_nonneg (Real.rpow_nonneg (hb k hk) _) (Real.rpow_nonneg hSb_nn _)
        · exact Real.rpow_le_self_of_le_one h1t0.le h1t1.le hH1
      · set X : ℝ := a k / Sa ^ (H / p k); set Y : ℝ := b k / Sb ^ (H / p k)
        have hXnn : 0 ≤ X := div_nonneg (ha k hk) (Real.rpow_nonneg hSa_nn _)
        have hYnn : 0 ≤ Y := div_nonneg (hb k hk) (Real.rpow_nonneg hSb_nn _)
        have hHpk : 1 ≤ H / p k := (one_le_div (hp0 k)).2 (hpH k)
        have htHpk : t ^ (H / p k) ≤ t := Real.rpow_le_self_of_le_one ht0.le ht1.le hHpk
        have h1tHpk : (1 - t) ^ (H / p k) ≤ 1 - t :=
          Real.rpow_le_self_of_le_one h1t0.le h1t1.le hHpk
        have hdecomp : (a k + b k) / (Sa + Sb) ^ (H / p k) =
            t ^ (H / p k) * X + (1 - t) ^ (H / p k) * Y := by
          simp only [X, Y, t, h1t_eq, Real.div_rpow hSa_nn hSab_pos.le,
            Real.div_rpow hSb_nn hSab_pos.le]; field_simp [hSa_pos.ne', hSb_pos.ne', hSab_pos.ne']
        have hXp : X ^ (p k) = (a k) ^ (p k) / Sa ^ H := by
          simp only [X, Real.div_rpow (ha k hk) (Real.rpow_nonneg hSa_nn _),
            ← Real.rpow_mul hSa_nn, div_mul_cancel₀ _ (hp0 k).ne']
        have hYp : Y ^ (p k) = (b k) ^ (p k) / Sb ^ H := by
          simp only [Y, Real.div_rpow (hb k hk) (Real.rpow_nonneg hSb_nn _),
            ← Real.rpow_mul hSb_nn, div_mul_cancel₀ _ (hp0 k).ne']
        have hlhs : ((a k + b k) / (Sa + Sb) ^ (H / p k)) ^ (p k) =
            (a k + b k) ^ (p k) / (Sa + Sb) ^ H := by
          simp only [Real.div_rpow (add_nonneg (ha k hk) (hb k hk))
            (Real.rpow_nonneg hSab_pos.le _), ← Real.rpow_mul hSab_pos.le,
            div_mul_cancel₀ _ (hp0 k).ne']
        rw [← hlhs, hdecomp]
        have hstep1 : (t ^ (H / p k) * X + (1 - t) ^ (H / p k) * Y) ^ (p k) ≤
            (t * X + (1 - t) * Y) ^ (p k) :=
          Real.rpow_le_rpow (by positivity) (by gcongr) (hp0 k).le
        exact hstep1.trans ((weighted_rpow_le_of_one_le hXnn hYnn ht0 ht1 hpk1.le).trans_eq
          (by rw [hXp, hYp]))
    refine (Finset.sum_le_sum hterm).trans_eq ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_div,
      ← Finset.sum_div, ← hSaH, ← hSbH, div_self (Real.rpow_pos_of_pos hSa_pos _).ne',
      div_self (Real.rpow_pos_of_pos hSb_pos _).ne']; ring
  have htot : ∑ k ∈ s, (a k + b k) ^ (p k) ≤ (Sa + Sb) ^ H :=
    (div_le_one (Real.rpow_pos_of_pos hSab_pos _)).1 (by simpa [Finset.sum_div] using hsum_norm)
  exact (Real.rpow_le_rpow (Finset.sum_nonneg fun k hk ↦ Real.rpow_nonneg
    (add_nonneg (ha k hk) (hb k hk)) _) htot (one_div_pos.2 hHpos).le).trans_eq
    (by rw [← Real.rpow_mul hSab_pos.le, mul_one_div_cancel hHpos.ne', Real.rpow_one])

private theorem orliczVpMean_scale_rpow_le {lam : ℕ → ℝ} (hlam : ∀ n, 0 ≤ lam n)
    (M : OrliczFun) {p : ℕ → ℝ} (hp0 : ∀ k, 0 < p k) (hpmin : 0 < sInf (Set.range p))
    {H u : ℝ} (hHpos : 0 < H) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (m : ℕ)
    (x : ℕ → GeometricComplex) {r : ℝ} (hr : 0 < r) (n : ℕ) :
    ((lam n)⁻¹ * ∑ k ∈ vpBlock lam n,
      (u * M (‖seqDiffIter m (fun j ↦ (x j).toComplex) k‖ / r)) ^ (p k)) ^ (1 / H) ≤
      u ^ (sInf (Set.range p) / H) * (orliczVpMean lam M p m x 0 r n) ^ (1 / H) := by
  have hsum_u : ∑ k ∈ vpBlock lam n,
      (u * M (‖seqDiffIter m (fun j ↦ (x j).toComplex) k‖ / r)) ^ (p k) ≤
      u ^ (sInf (Set.range p)) * ∑ k ∈ vpBlock lam n,
        (M (‖seqDiffIter m (fun j ↦ (x j).toComplex) k‖ / r)) ^ (p k) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k _ ↦ ?_
    have hnn := div_nonneg (norm_nonneg (seqDiffIter m (fun j ↦ (x j).toComplex) k)) hr.le
    rw [Real.mul_rpow hu0 (M.nonneg hnn)]
    rcases eq_or_lt_of_le hu0 with rfl | hupos
    · simp [Real.zero_rpow (hp0 k).ne', Real.zero_rpow hpmin.ne']
    · exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_ge hupos hu1 (pmin_le_apply hp0 k))
        (Real.rpow_nonneg (M.nonneg hnn) _)
  have hle : ((lam n)⁻¹ * ∑ k ∈ vpBlock lam n,
      (u * M (‖seqDiffIter m (fun j ↦ (x j).toComplex) k‖ / r)) ^ (p k)) ^ (1 / H) ≤
      (u ^ (sInf (Set.range p)) * orliczVpMean lam M p m x 0 r n) ^ (1 / H) := by
    refine Real.rpow_le_rpow (mul_nonneg (inv_nonneg.2 (hlam n))
      (Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg
        (mul_nonneg hu0 (M.nonneg (div_nonneg (norm_nonneg _) hr.le))) _)) ?_
      (one_div_pos.2 hHpos).le
    simpa [orliczVpMean_def, mul_left_comm] using
      mul_le_mul_of_nonneg_left hsum_u (inv_nonneg.2 (hlam n))
  refine hle.trans_eq ?_
  rw [Real.mul_rpow (Real.rpow_nonneg hu0 _)
    (orliczVpMean_nonneg (hlam n) M p m x 0 hr), ← Real.rpow_mul hu0, mul_one_div]

theorem geomVpOrliczZeroParanorm_add_le {lam : ℕ → ℝ} (hlam : IsValleePoussinWeight lam)
    (M : OrliczFun) {p : ℕ → ℝ} (hp0 : ∀ k, 0 < p k)
    (hpbdd : BddAbove (Set.range p)) (hpmin : 0 < sInf (Set.range p)) (m : ℕ)
    {x y : ℕ → GeometricComplex} (hx : MemGeomVpOrliczZero lam M p m x)
    (hy : MemGeomVpOrliczZero lam M p m y) :
    geomVpOrliczZeroParanorm lam M p m (x + y) ≤
      geomVpOrliczZeroParanorm lam M p m x + geomVpOrliczZeroParanorm lam M p m y := by
  set H := max 1 (sSup (Set.range p)); set α := sInf (Set.range p) / H
  have hH1 : 1 ≤ H := le_max_left _ _; have hHpos : 0 < H := zero_lt_one.trans_le hH1
  have h1H : 0 < 1 / H := one_div_pos.2 hHpos
  obtain ⟨hα0, hα1⟩ := alpha_pos_le_one hp0 hpbdd hpmin
  have hpair : ∀ s₁ s₂,
      (∃ r₁ > 0, s₁ = r₁ ^ α ∧ ∀ n, (orliczVpMean lam M p m x 0 r₁ n) ^ (1 / H) ≤ 1) →
      (∃ r₂ > 0, s₂ = r₂ ^ α ∧ ∀ n, (orliczVpMean lam M p m y 0 r₂ n) ^ (1 / H) ≤ 1) →
      geomVpOrliczZeroParanorm lam M p m (x + y) ≤ s₁ + s₂ := by
    rintro s₁ s₂ ⟨r₁, hr₁, rfl, h1⟩ ⟨r₂, hr₂, rfl, h2⟩
    have hrα_sum_nn := add_nonneg (Real.rpow_nonneg hr₁.le α) (Real.rpow_nonneg hr₂.le α)
    set r : ℝ := (r₁ ^ α + r₂ ^ α) ^ α⁻¹
    have hr_pos : 0 < r := Real.rpow_pos_of_pos
      (add_pos (Real.rpow_pos_of_pos hr₁ α) (Real.rpow_pos_of_pos hr₂ α)) α⁻¹
    have hr_pow : r ^ α = r₁ ^ α + r₂ ^ α := Real.rpow_inv_rpow hrα_sum_nn hα0.ne'
    have hmem : r ^ α ∈ {s : ℝ | ∃ q > 0, s = q ^ α ∧
        ∀ n, (orliczVpMean lam M p m (x + y) 0 q n) ^ (1 / H) ≤ 1} := by
      refine ⟨r, hr_pos, rfl, fun n ↦ ?_⟩
      set u : ℝ := r₁ / r; set v : ℝ := r₂ / r
      have hu_pos : 0 < u := div_pos hr₁ hr_pos; have hv_pos : 0 < v := div_pos hr₂ hr_pos
      have huv_pow : u ^ α + v ^ α = 1 := by
        rw [Real.div_rpow hr₁.le hr_pos.le, Real.div_rpow hr₂.le hr_pos.le, hr_pow,
          ← add_div, div_self (by positivity)]
      have hu_le1 : u ≤ 1 := by
        by_contra hgt; push Not at hgt
        linarith [Real.one_lt_rpow hgt hα0, Real.rpow_nonneg hv_pos.le α]
      have hv_le1 : v ≤ 1 := by
        by_contra hgt; push Not at hgt
        linarith [Real.one_lt_rpow hgt hα0, Real.rpow_nonneg hu_pos.le α]
      have huv_le1 : u + v ≤ 1 := by
        have hu_le : u ≤ u ^ α := by simpa using Real.rpow_le_rpow_of_exponent_ge hu_pos hu_le1 hα1
        have hv_le : v ≤ v ^ α := by simpa using Real.rpow_le_rpow_of_exponent_ge hv_pos hv_le1 hα1
        linarith
      let A : ℕ → ℝ := fun k ↦ M (‖seqDiffIter m (fun j ↦ (x j).toComplex) k‖ / r₁)
      let B : ℕ → ℝ := fun k ↦ M (‖seqDiffIter m (fun j ↦ (y j).toComplex) k‖ / r₂)
      have hA_nn : ∀ k, 0 ≤ A k := fun k ↦ M.nonneg (div_nonneg (norm_nonneg _) hr₁.le)
      have hB_nn : ∀ k, 0 ≤ B k := fun k ↦ M.nonneg (div_nonneg (norm_nonneg _) hr₂.le)
      have hterm_le : ∀ k,
          M (‖seqDiffIter m (fun j ↦ ((x + y) j).toComplex) k - 0‖ / r) ≤ u * A k + v * B k := by
        intro k; rw [sub_zero]
        have hlin : seqDiffIter m (fun j ↦ ((x + y) j).toComplex) k =
            seqDiffIter m (fun j ↦ (x j).toComplex) k +
              seqDiffIter m (fun j ↦ (y j).toComplex) k := by
          have h1 : (fun j ↦ ((x + y) j).toComplex) =
              (fun j ↦ (x j).toComplex) + (fun j ↦ (y j).toComplex) := rfl
          rw [h1, seqDiffIter_add, Pi.add_apply]
        have hnorm : ‖seqDiffIter m (fun j ↦ ((x + y) j).toComplex) k‖ / r ≤
            u * (‖seqDiffIter m (fun j ↦ (x j).toComplex) k‖ / r₁) +
              v * (‖seqDiffIter m (fun j ↦ (y j).toComplex) k‖ / r₂) := by
          rw [hlin]
          have htri := div_le_div_of_nonneg_right (norm_add_le
            (seqDiffIter m (fun j ↦ (x j).toComplex) k)
            (seqDiffIter m (fun j ↦ (y j).toComplex) k)) hr_pos.le
          have heq : (‖seqDiffIter m (fun j ↦ (x j).toComplex) k‖ +
              ‖seqDiffIter m (fun j ↦ (y j).toComplex) k‖) / r =
              u * (‖seqDiffIter m (fun j ↦ (x j).toComplex) k‖ / r₁) +
                v * (‖seqDiffIter m (fun j ↦ (y j).toComplex) k‖ / r₂) := by
            simp only [u, v]; field_simp [hr₁.ne', hr₂.ne', hr_pos.ne']
          linarith
        set w := u + v; have hw_pos : 0 < w := add_pos hu_pos hv_pos
        have hux_nn := div_nonneg (norm_nonneg (seqDiffIter m (fun j ↦ (x j).toComplex) k)) hr₁.le
        have hvy_nn := div_nonneg (norm_nonneg (seqDiffIter m (fun j ↦ (y j).toComplex) k)) hr₂.le
        have hc1 := M.convex_comb_le (div_nonneg hu_pos.le hw_pos.le)
          (div_nonneg hv_pos.le hw_pos.le) (by rw [← add_div, div_self hw_pos.ne']) hux_nn hvy_nn
        have hc2 := M.map_mul_le hw_pos.le huv_le1 (add_nonneg
          (mul_nonneg (div_nonneg hu_pos.le hw_pos.le) hux_nn)
          (mul_nonneg (div_nonneg hv_pos.le hw_pos.le) hvy_nn))
        have harg : w * ((u / w) * (‖seqDiffIter m (fun j ↦ (x j).toComplex) k‖ / r₁) +
            (v / w) * (‖seqDiffIter m (fun j ↦ (y j).toComplex) k‖ / r₂)) =
            u * (‖seqDiffIter m (fun j ↦ (x j).toComplex) k‖ / r₁) +
              v * (‖seqDiffIter m (fun j ↦ (y j).toComplex) k‖ / r₂) := by
          simp only [w]; field_simp [hw_pos.ne']
        have hMono := M.monotoneOn (div_nonneg (norm_nonneg _) hr_pos.le)
          (add_nonneg (mul_nonneg hu_pos.le hux_nn) (mul_nonneg hv_pos.le hvy_nn)) hnorm
        refine hMono.trans ?_
        rw [← harg]; refine hc2.trans ((mul_le_mul_of_nonneg_left hc1 hw_pos.le).trans ?_)
        simp only [w]; field_simp [hw_pos.ne']; exact le_rfl
      have hmink := finset_rpow_add_rpow_inv_le (vpBlock lam n) hp0 hH1
        (fun k ↦ (le_csSup hpbdd ⟨k, rfl⟩).trans (le_max_right _ _))
        (fun k ↦ u * A k) (fun k ↦ v * B k)
        (fun k _ ↦ mul_nonneg hu_pos.le (hA_nn k)) (fun k _ ↦ mul_nonneg hv_pos.le (hB_nn k))
      have hmean_le : (orliczVpMean lam M p m (x + y) 0 r n) ^ (1 / H) ≤
          ((lam n)⁻¹ * ∑ k ∈ vpBlock lam n, (u * A k) ^ (p k)) ^ (1 / H) +
            ((lam n)⁻¹ * ∑ k ∈ vpBlock lam n, (v * B k) ^ (p k)) ^ (1 / H) := by
        have hnn : ∀ k, 0 ≤ ‖seqDiffIter m (fun j ↦ ((x + y) j).toComplex) k - 0‖ / r :=
          fun k ↦ div_nonneg (norm_nonneg _) hr_pos.le
        rw [orliczVpMean_def, toComplex_zero, Real.mul_rpow (inv_nonneg.2 (hlam.nonneg n))
            (Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (M.nonneg (hnn k)) _),
          Real.mul_rpow (inv_nonneg.2 (hlam.nonneg n))
            (Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (mul_nonneg hu_pos.le (hA_nn k)) _),
          Real.mul_rpow (inv_nonneg.2 (hlam.nonneg n))
            (Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (mul_nonneg hv_pos.le (hB_nn k)) _),
          ← mul_add]
        refine mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow (Finset.sum_nonneg fun k _ ↦
          Real.rpow_nonneg (M.nonneg (hnn k)) _) (Finset.sum_le_sum fun k _ ↦
            Real.rpow_le_rpow (M.nonneg (hnn k)) (hterm_le k) (hp0 k).le) h1H.le).trans hmink)
          (Real.rpow_nonneg (inv_nonneg.2 (hlam.nonneg n)) _)
      have hSx : ((lam n)⁻¹ * ∑ k ∈ vpBlock lam n, (u * A k) ^ (p k)) ^ (1 / H) ≤ u ^ α :=
        (orliczVpMean_scale_rpow_le hlam.nonneg M hp0 hpmin hHpos hu_pos.le hu_le1 m x hr₁ n).trans
          (by simpa [α] using mul_le_mul_of_nonneg_left (h1 n) (Real.rpow_nonneg hu_pos.le α))
      have hSy : ((lam n)⁻¹ * ∑ k ∈ vpBlock lam n, (v * B k) ^ (p k)) ^ (1 / H) ≤ v ^ α :=
        (orliczVpMean_scale_rpow_le hlam.nonneg M hp0 hpmin hHpos hv_pos.le hv_le1 m y hr₂ n).trans
          (by simpa [α] using mul_le_mul_of_nonneg_left (h2 n) (Real.rpow_nonneg hv_pos.le α))
      linarith
    rw [← hr_pow]
    exact csInf_le ⟨0, by rintro _ ⟨q, hq, rfl, _⟩; exact Real.rpow_nonneg hq.le _⟩ hmem
  have hx_ne := paranormSet_nonempty hlam hp0 hpmin hx
  have hy_ne := paranormSet_nonempty hlam hp0 hpmin hy
  have h1 : ∀ s₂ ∈ {s : ℝ | ∃ r₂ > 0, s = r₂ ^ α ∧
      ∀ n, (orliczVpMean lam M p m y 0 r₂ n) ^ (1 / H) ≤ 1},
      geomVpOrliczZeroParanorm lam M p m (x + y) - s₂ ≤ geomVpOrliczZeroParanorm lam M p m x :=
    fun s₂ hs₂ ↦ le_csInf hx_ne fun s₁ hs₁ ↦ sub_le_iff_le_add.2 (hpair s₁ s₂ hs₁ hs₂)
  have h2 : geomVpOrliczZeroParanorm lam M p m (x + y) - geomVpOrliczZeroParanorm lam M p m x ≤
      geomVpOrliczZeroParanorm lam M p m y :=
    le_csInf hy_ne fun s₂ hs₂ ↦ sub_le_iff_le_add.2 (by linarith [h1 s₂ hs₂])
  linarith

theorem geomVpOrliczZeroParanorm_smul_le {lam : ℕ → ℝ} (hlam : IsValleePoussinWeight lam)
    (M : OrliczFun) {p : ℕ → ℝ} (hp0 : ∀ k, 0 < p k)
    (hpbdd : BddAbove (Set.range p)) (hpmin : 0 < sInf (Set.range p)) (m : ℕ)
    (c : GeometricComplex) {x : ℕ → GeometricComplex} (hx : MemGeomVpOrliczZero lam M p m x) :
    geomVpOrliczZeroParanorm lam M p m (c • x) ≤
      max 1 ‖c‖ * geomVpOrliczZeroParanorm lam M p m x := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [zero_smul, geomVpOrliczZeroParanorm_zero lam M hp0 hpbdd hpmin m]
    exact mul_nonneg (zero_le_one.trans (le_max_left _ _))
      (geomVpOrliczZeroParanorm_nonneg lam M p m x)
  · set α := sInf (Set.range p) / max 1 (sSup (Set.range p))
    obtain ⟨hα0, hα1⟩ := alpha_pos_le_one hp0 hpbdd hpmin
    have hcnorm : 0 < ‖c‖ := norm_pos_iff.2 hc
    have hcα_le : ‖c‖ ^ α ≤ max 1 ‖c‖ := by
      rcases le_or_gt ‖c‖ 1 with hc1 | hc1
      · exact (Real.rpow_le_one hcnorm.le hc1 hα0.le).trans (le_max_left _ _)
      · exact ((Real.rpow_le_rpow_of_exponent_le hc1.le hα1).trans_eq (Real.rpow_one ‖c‖)).trans
          (le_max_right _ _)
    have hmax_pos : 0 < max 1 ‖c‖ := zero_lt_one.trans_le (le_max_left _ _)
    refine (div_le_iff₀' hmax_pos).1 (le_csInf (paranormSet_nonempty hlam hp0 hpmin hx) ?_)
    rintro _ ⟨r, hr, rfl, hbound⟩
    refine (div_le_iff₀' hmax_pos).2 ?_
    have hmem : (‖c‖ * r) ^ α ∈ {s : ℝ | ∃ q > 0, s = q ^ α ∧
        ∀ n, (orliczVpMean lam M p m (c • x) 0 q n) ^ (1 / max 1 (sSup (Set.range p))) ≤ 1} := by
      refine ⟨‖c‖ * r, mul_pos hcnorm hr, rfl, fun n ↦ ?_⟩
      have heq := orliczVpMean_smul_eq lam M p m hc x 0 r n
      simp only [mul_zero, norm_eq_norm_toComplex] at heq ⊢; rw [heq]; exact hbound n
    refine (csInf_le ⟨0, by rintro _ ⟨q, hq, rfl, _⟩; exact Real.rpow_nonneg hq.le _⟩ hmem).trans ?_
    rw [Real.mul_rpow hcnorm.le hr.le]
    exact mul_le_mul_of_nonneg_right hcα_le (Real.rpow_nonneg hr.le _)

/-- Continuity of scalar multiplication in the sequence argument for fixed
`c : GeometricComplex`. -/
theorem tendsto_geomVpOrliczZeroParanorm_smul_right {lam : ℕ → ℝ}
    (hlam : IsValleePoussinWeight lam) (M : OrliczFun) {p : ℕ → ℝ} (hp0 : ∀ k, 0 < p k)
    (hpbdd : BddAbove (Set.range p)) (hpmin : 0 < sInf (Set.range p)) (m : ℕ)
    (c : GeometricComplex) {ι : Type*} {F : Filter ι} {x : ι → ℕ → GeometricComplex}
    (hx : ∀ i, MemGeomVpOrliczZero lam M p m (x i))
    (hlim : Tendsto (fun i ↦ geomVpOrliczZeroParanorm lam M p m (x i)) F (𝓝 0)) :
    Tendsto (fun i ↦ geomVpOrliczZeroParanorm lam M p m (c • x i)) F (𝓝 0) :=
  squeeze_zero (fun i ↦ geomVpOrliczZeroParanorm_nonneg lam M p m (c • x i))
    (fun i ↦ geomVpOrliczZeroParanorm_smul_le hlam M hp0 hpbdd hpmin m c (hx i))
    (by simpa using hlim.const_mul (max 1 ‖c‖))

/-- Continuity of scalar multiplication in `c : GeometricComplex` at `0` for fixed
`x ∈ [V, λ, M, p]_0^G(Δ_G^m)`. -/
theorem tendsto_geomVpOrliczZeroParanorm_smul_left {lam : ℕ → ℝ}
    (hlam : IsValleePoussinWeight lam) (M : OrliczFun) {p : ℕ → ℝ} (hp0 : ∀ k, 0 < p k)
    (hpbdd : BddAbove (Set.range p)) (hpmin : 0 < sInf (Set.range p)) (m : ℕ)
    {x : ℕ → GeometricComplex} (hx : MemGeomVpOrliczZero lam M p m x) :
    Tendsto (fun c : GeometricComplex ↦ geomVpOrliczZeroParanorm lam M p m (c • x))
      (𝓝 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  set H := max 1 (sSup (Set.range p)); set α := sInf (Set.range p) / H
  have hHpos : 0 < H := zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨hα0, _⟩ := alpha_pos_le_one hp0 hpbdd hpmin
  set r : ℝ := (ε / 2) ^ α⁻¹
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (half_pos hε) _
  have hr_pow : r ^ α = ε / 2 := Real.rpow_inv_rpow (half_pos hε).le hα0.ne'
  obtain ⟨r₀, hr₀, hlim₀⟩ := hx
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim₀.eventually_le_const zero_lt_one)
  have hev_tail : ∀ᶠ c : GeometricComplex in 𝓝 0,
      ∀ n ≥ N, orliczVpMean lam M p m (c • x) 0 r n ≤ 1 := by
    filter_upwards [Metric.ball_mem_nhds 0 (div_pos hr_pos hr₀)] with c hc n hn
    have hc' : ‖c.toComplex‖ < r / r₀ := by simpa [dist_zero_right] using Metric.mem_ball.1 hc
    have hmono : orliczVpMean lam M p m (c • x) 0 r n ≤ orliczVpMean lam M p m x 0 r₀ n := by
      rw [orliczVpMean_def, orliczVpMean_def]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_)
        (inv_nonneg.2 (hlam.nonneg n))
      have hlin : seqDiffIter m (fun j ↦ ((c • x) j).toComplex) k =
          c.toComplex * seqDiffIter m (fun j ↦ (x j).toComplex) k := by
        change seqDiffIter m (c.toComplex • fun j ↦ (x j).toComplex) k = _
        rw [seqDiffIter_smul, Pi.smul_apply, smul_eq_mul]
      have hdiv :
          ‖seqDiffIter m (fun j ↦ ((c • x) j).toComplex) k - (0 : GeometricComplex).toComplex‖ /
            r ≤ ‖seqDiffIter m (fun j ↦ (x j).toComplex) k - (0 : GeometricComplex).toComplex‖ /
            r₀ := by
        rw [toComplex_zero, sub_zero, sub_zero, hlin, norm_mul]
        refine (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hc'.le (norm_nonneg _)) hr_pos.le).trans_eq ?_
        field_simp [hr_pos.ne', hr₀.ne']
      exact Real.rpow_le_rpow (M.nonneg (div_nonneg (norm_nonneg _) hr_pos.le))
        (M.monotoneOn (div_nonneg (norm_nonneg _) hr_pos.le)
          (div_nonneg (norm_nonneg _) hr₀.le) hdiv) (hp0 k).le
    exact hmono.trans (hN n hn)
  have hev_head : ∀ᶠ c : GeometricComplex in 𝓝 0,
      ∀ n ∈ Finset.range N, orliczVpMean lam M p m (c • x) 0 r n ≤ 1 := by
    refine (Filter.eventually_all_finset (Finset.range N)).2 fun n _ ↦ ?_
    have hcont_sum : Continuous (fun c : GeometricComplex ↦ ∑ k ∈ vpBlock lam n,
        (M (‖seqDiffIter m (fun j ↦ ((c • x) j).toComplex) k - 0‖ / r)) ^ (p k)) := by
      classical
      induction (vpBlock lam n) using Finset.induction_on with
      | empty => simpa using continuous_const
      | @insert k s hk ih =>
        simp only [Finset.sum_insert hk]; refine Continuous.add ?_ ih
        have hlin : ∀ c : GeometricComplex,
            seqDiffIter m (fun j ↦ ((c • x) j).toComplex) k - 0 =
              c.toComplex * seqDiffIter m (fun j ↦ (x j).toComplex) k := by
          intro c; change seqDiffIter m (c.toComplex • fun j ↦ (x j).toComplex) k - 0 = _
          rw [seqDiffIter_smul, Pi.smul_apply, smul_eq_mul, sub_zero]
        simp only [hlin, norm_mul]
        exact (M.continuousOn.comp_continuous
          (((continuous_norm.comp continuous_toComplex).mul continuous_const).div_const _)
          (fun _ ↦ div_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
            hr_pos.le)).rpow_const fun _ ↦ Or.inr (hp0 k).le
    have hcont : Continuous (fun c : GeometricComplex ↦ orliczVpMean lam M p m (c • x) 0 r n) := by
      simp only [orliczVpMean_def, toComplex_zero]; exact continuous_const.mul hcont_sum
    have hlim0 := hcont.tendsto 0
    rw [zero_smul, orliczVpMean_zero_seq lam M hp0 m r n] at hlim0
    exact hlim0.eventually_le_const zero_lt_one
  filter_upwards [hev_tail, hev_head] with c htail hhead
  have hall : ∀ n : ℕ, (orliczVpMean lam M p m (c • x) 0 r n) ^ (1 / H) ≤ 1 := fun n ↦
    (Real.rpow_le_rpow (orliczVpMean_nonneg (hlam.nonneg n) M p m (c • x) 0 hr_pos)
      (if hn : N ≤ n then htail n hn else hhead n (Finset.mem_range.2 (by omega)))
      (one_div_pos.2 hHpos).le).trans_eq (Real.one_rpow _)
  have hmem : r ^ α ∈ {s : ℝ | ∃ q > 0, s = q ^ α ∧
      ∀ n, (orliczVpMean lam M p m (c • x) 0 q n) ^ (1 / H) ≤ 1} := ⟨r, hr_pos, rfl, hall⟩
  have hle_eps : geomVpOrliczZeroParanorm lam M p m (c • x) ≤ ε / 2 :=
    (csInf_le ⟨0, by rintro _ ⟨q, hq, rfl, _⟩; exact Real.rpow_nonneg hq.le _⟩ hmem).trans hr_pow.le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (geomVpOrliczZeroParanorm_nonneg lam M p m (c • x))]
  linarith

/-- Joint continuity of scalar multiplication at any `(c₀, x₀)` in `[V, λ, M, p]_0^G(Δ_G^m)`
with respect to `geomVpOrliczZeroParanorm`. -/
theorem tendsto_geomVpOrliczZeroParanorm_sub_smul {lam : ℕ → ℝ}
    (hlam : IsValleePoussinWeight lam) (M : OrliczFun) {p : ℕ → ℝ} (hp0 : ∀ k, 0 < p k)
    (hpbdd : BddAbove (Set.range p)) (hpmin : 0 < sInf (Set.range p)) (m : ℕ)
    {ι : Type*} {F : Filter ι} {c : ι → GeometricComplex} {c₀ : GeometricComplex}
    {x : ι → ℕ → GeometricComplex} {x₀ : ℕ → GeometricComplex}
    (hx₀ : MemGeomVpOrliczZero lam M p m x₀)
    (hx : ∀ i, MemGeomVpOrliczZero lam M p m (x i))
    (hc : Tendsto c F (𝓝 c₀))
    (hlim : Tendsto (fun i ↦ geomVpOrliczZeroParanorm lam M p m (x i - x₀)) F (𝓝 0)) :
    Tendsto (fun i ↦ geomVpOrliczZeroParanorm lam M p m (c i • x i - c₀ • x₀)) F (𝓝 0) := by
  let S := geomVpOrliczZeroSubmodule lam M p m hlam.nonneg hp0 hpbdd
  have hcsub : Tendsto (fun i ↦ c i - c₀) F (𝓝 0) := by
    simpa [sub_self] using hc.sub (tendsto_const_nhds (x := c₀))
  have h1 := (tendsto_geomVpOrliczZeroParanorm_smul_left hlam M hp0 hpbdd hpmin m hx₀).comp hcsub
  have h2 : Tendsto (fun i ↦ max 1 ‖c i‖ * geomVpOrliczZeroParanorm lam M p m (x i - x₀))
      F (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).max hc.norm).mul hlim
  refine squeeze_zero (fun i ↦ geomVpOrliczZeroParanorm_nonneg lam M p m _) (fun i ↦ ?_)
    (by simpa using h1.add h2)
  have hdiff : MemGeomVpOrliczZero lam M p m (x i - x₀) := S.sub_mem (hx i) hx₀
  have hdecomp : c i • x i - c₀ • x₀ = (c i - c₀) • x₀ + c i • (x i - x₀) := by
    rw [sub_smul, smul_sub]; abel
  rw [hdecomp]
  exact (geomVpOrliczZeroParanorm_add_le hlam M hp0 hpbdd hpmin m
    (hx₀.smul lam M p m hp0 (c i - c₀)) (hdiff.smul lam M p m hp0 (c i))).trans
    (add_le_add le_rfl (geomVpOrliczZeroParanorm_smul_le hlam M hp0 hpbdd hpmin m (c i) hdiff))

end Papers.arxiv_2211_00284
