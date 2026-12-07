module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Saubhagyalaxmi Singh, "New Generalized Geometric Difference Sequence Spaces",
   arXiv:2211.00284 (v1), https://arxiv.org/abs/2211.00284. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2211_00284.Topological

import Mathlib.Topology.MetricSpace.CauSeqFilter

/-!
# Normed Linear and Banach Space Structures on Geometric Difference Sequence Spaces

This module formalizes Eqs. (2.1)–(2.4), the normed linear space theorem (Theorem 2.2),
and the Banach space completeness theorems (Theorem 2.3 and Remark 2.4) of Section 2.1 of
Saubhagyalaxmi Singh, *"New Generalized Geometric Difference Sequence Spaces"*
(`arXiv:2211.00284v1`).

## Main declarations

* `exists_ne_zero_head_zero_seqDiffIter_zero`: counterexample demonstrating why replacing
  $\bigoplus_{i < m} |x_i|^G$ with the single head term $|x_0|^G$ fails definiteness for $m \ge 2$.
* `exists_memGeomCesaro_not_bddAbove_vpAbsMean`: counterexample demonstrating why the strong
  absolute mean printed in Theorem 2.3 (line 251) is unbounded on $(C, 1)_G(\Delta_G^m)$.
* `weakVpLogNorm`, `strongVpLogNorm`: additive log-norms on $(V, \lambda)_G(\Delta_G^m)$ and
  $[V, \lambda]_G(\Delta_G^m)$.
* `GeomVpSpace`, `GeomStrongVpSpace`, `GeomCesaroSpace`, `GeomStrongCesaroSpace`: bundled
  `ℂ(G)`-normed linear spaces and Banach spaces (`CompleteSpace`), together with their `ℝ(G)`-valued
  geometric norms `geomNorm` satisfying properties (i)–(iv).

## Source correspondence

* Eqs. (2.1)–(2.4) (lines 159–164): `weakVpLogNorm`, `strongVpLogNorm`,
  `GeomVpSpace.geomNorm`, `GeomStrongVpSpace.geomNorm`.
* Normed linear space theorem (Theorem 2.2, lines 187–247): `GeomCesaroSpace`
  (`NormedAddCommGroup`, `NormedSpace GeometricComplex`), `GeomVpSpace.one_le_val_geomNorm`,
  `GeomVpSpace.val_geomNorm_eq_one_iff`, `GeomVpSpace.geomNorm_smul`,
  `GeomVpSpace.geomNorm_add_le`.
* Banach space completeness (Theorem 2.3, lines 249–289): `CompleteSpace` instances on
  `GeomCesaroSpace`, `GeomStrongCesaroSpace`, `GeomVpSpace`, and `GeomStrongVpSpace`.

## Formalization Notes

* In Eqs. (2.1)–(2.4) (lines 159–164) and Theorem 2.2 / Theorem 2.3, the initial
  coordinate sum is printed with an unbound upper index ${}_G\sum_{i=1}^{n} |x_i|^G$ (while line
  211 specializes to $m = 1$ using $|x_1|^G$, and Theorem 2.3 line 251 prints the strong
  absolute mean in its statement while proving completeness for the weak Cesàro difference norm).
  Replacing the unbound upper index with $m$ ($\bigoplus_{i < m} |x_i|^G$) yields a genuine Banach
  norm on all four spaces for every $m \in \mathbb{N}$; checking only $|x_0|^G$ fails definiteness
  for $m \ge 2$ (`exists_ne_zero_head_zero_seqDiffIter_zero`), and the strong absolute mean in
  line 251 is unbounded on $(C, 1)_G(\Delta_G^m)$ (`exists_memGeomCesaro_not_bddAbove_vpAbsMean`).
-/

public section

noncomputable section

open Filter Finset GeometricCalculus GeometricComplex
open scoped Topology

namespace Papers.arxiv_2211_00284

/-- Counterexample for the head-sum index in Equations (2.1)–(2.4): for any `m ≥ 2`, the non-zero
linear sequence `x_k = e_G(k)` belongs to `[C, 1]_G(Δ_G^m)` and satisfies `|x_0|^G = 1` and
`Δ_G^m x_k = 0_G` for every `k`, so checking only `|x_0|^G` instead of `⨁_{i < m} |x_i|^G` fails
norm definiteness. -/
theorem exists_ne_zero_head_zero_seqDiffIter_zero {m : ℕ} (hm : 2 ≤ m) :
    ∃ x : ℕ → GeometricComplex, MemGeomStrongCesaro m x ∧ x ≠ 0 ∧ (gnorm (x 0)).val = 1 ∧
      ∀ k : ℕ, seqDiffIter m x k = 0 := by
  refine ⟨fun k ↦ ofComplex (k : ℂ), ?_, ?_, ?_, ?_⟩
  · refine ⟨0, ?_⟩
    rw [geomStrongVpTendsto_iff]
    have hdiff : ∀ k, seqDiffIter m (fun j : ℕ ↦ (j : ℂ)) k = 0 := fun k ↦ by
      simpa using seqDiffIter_pow_eq_zero_of_lt (R := ℂ) (d := 1) (by omega) k
    have hz :
        (fun i ↦ seqDiffIter m (fun j ↦ (ofComplex (j : ℂ)).toComplex) i -
          (0 : GeometricComplex).toComplex) = 0 := by ext i; simp [hdiff]
    rw [hz]
    exact MemVpZero.zero (E := ℂ) cesaroWeight
  · intro h
    have h1 : ofComplex 1 = 0 := by simpa using congrFun h 1
    exact one_ne_zero h1
  · simp
  · intro k
    apply toComplex_injective
    rw [toComplex_seqDiffIter, toComplex_zero]
    simpa using seqDiffIter_pow_eq_zero_of_lt (R := ℂ) (d := 1) (by omega) k

private theorem sum_range_neg_one_pow_mul_bounds {a : ℕ → ℝ} (ha0 : 0 ≤ a 0)
    (hamono : Monotone a) (N : ℕ) :
    (Even N → -(a N) ≤ ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * a k ∧
        ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * a k ≤ 0) ∧
      (Odd N → 0 ≤ ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * a k ∧
        ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * a k ≤ a N) := by
  induction N with
  | zero => exact ⟨fun _ ↦ ⟨neg_nonpos.2 ha0, le_rfl⟩, fun h ↦ absurd h (by decide)⟩
  | succ N ih =>
    have hle : a N ≤ a (N + 1) := hamono (Nat.le_succ N)
    rw [Finset.sum_range_succ]
    constructor
    · intro hEven
      have hOdd : Odd N := by
        rcases Nat.even_or_odd N with he | ho
        · exact absurd he (Nat.even_add_one.1 hEven)
        · exact ho
      obtain ⟨h0, h1⟩ := ih.2 hOdd
      rw [hOdd.neg_one_pow]
      constructor <;> linarith
    · intro hOdd
      have hEven : Even N := by
        rcases Nat.even_or_odd N with he | ho
        · exact he
        · exact absurd ho (Nat.odd_add_one.1 hOdd)
      obtain ⟨h0, h1⟩ := ih.1 hEven
      rw [hEven.neg_one_pow]
      constructor <;> linarith

/-- Counterexample for the strong-norm display in Theorem 2.3 (`main.tex`, line 251):
for every `m : ℕ`, there exists `x ∈ (C, 1)_G(Δ_G^m)` whose strong Cesàro absolute difference
means `vpAbsMean cesaroWeight` are unbounded above. -/
theorem exists_memGeomCesaro_not_bddAbove_vpAbsMean (m : ℕ) :
    ∃ x : ℕ → GeometricComplex, MemGeomCesaro m x ∧
      ¬ BddAbove (Set.range fun n ↦
        vpAbsMean cesaroWeight (fun i ↦ seqDiffIter m (fun j ↦ (x j).toComplex) i) n) := by
  let y : ℕ → ℂ := fun k ↦ (-1 : ℂ) ^ k * (Real.sqrt (k : ℝ) : ℂ)
  let x : ℕ → GeometricComplex := fun k ↦ ofComplex (antiDiff m y k)
  have hdiff : (fun i ↦ seqDiffIter m (fun j ↦ (x j).toComplex) i) = y := by simp [x]
  refine ⟨x, ?_, ?_⟩
  · rw [memGeomCesaro_def, memGeomVp_def]
    refine ⟨0, geomVpTendsto_iff.2 ?_⟩
    simp only [hdiff, toComplex_zero, sub_zero]
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbound : ∀ n : ℕ, ‖vpMean cesaroWeight y n‖ ≤ (Real.sqrt ((n : ℝ) + 1))⁻¹ := by
      intro n
      have hsum_real : ∑ k ∈ Finset.range (n + 1), y k =
          ((∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k * Real.sqrt (k : ℝ) : ℝ) : ℂ) := by
        push_cast; rfl
      have hmono : Monotone fun k : ℕ ↦ Real.sqrt (k : ℝ) :=
        fun a b hab ↦ Real.sqrt_le_sqrt (Nat.cast_le.2 hab)
      have hb := sum_range_neg_one_pow_mul_bounds (by simp) hmono (n + 1)
      have habs : |∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k * Real.sqrt (k : ℝ)| ≤
          Real.sqrt ((n : ℝ) + 1) := by
        rw [abs_le]
        rcases Nat.even_or_odd (n + 1) with hev | hodd
        · obtain ⟨h0, h1⟩ := hb.1 hev
          push_cast at h0
          exact ⟨h0, h1.trans (Real.sqrt_nonneg _)⟩
        · obtain ⟨h0, h1⟩ := hb.2 hodd
          push_cast at h1
          exact ⟨(neg_nonpos.2 (Real.sqrt_nonneg _)).trans h0, h1⟩
      have hnorm_sum : ‖∑ k ∈ Finset.range (n + 1), y k‖ ≤ Real.sqrt ((n : ℝ) + 1) := by
        rw [hsum_real, Complex.norm_real, Real.norm_eq_abs]; exact habs
      have hn1 : 0 < (n : ℝ) + 1 := by positivity
      have hsq : Real.sqrt ((n : ℝ) + 1) / ((n : ℝ) + 1) = (Real.sqrt ((n : ℝ) + 1))⁻¹ := by
        have hs : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.2 hn1
        field_simp
        exact Real.sq_sqrt hn1.le
      rw [vpMean_def, vpBlock_cesaroWeight, cesaroWeight_apply, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.2 hn1.le)]
      calc ((n : ℝ) + 1)⁻¹ * ‖∑ k ∈ Finset.range (n + 1), y k‖
          ≤ ((n : ℝ) + 1)⁻¹ * Real.sqrt ((n : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left hnorm_sum (inv_nonneg.2 hn1.le)
        _ = (Real.sqrt ((n : ℝ) + 1))⁻¹ := by rw [← hsq]; ring
    have hlim : Tendsto (fun n : ℕ ↦ (Real.sqrt ((n : ℝ) + 1))⁻¹) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt (ε⁻¹ ^ 2)
      refine ⟨N, fun n hn ↦ ?_⟩
      have h1 : ε⁻¹ ^ 2 < (n : ℝ) + 1 := hN.trans_le (by exact_mod_cast (by omega : N ≤ n + 1))
      have h2 : ε⁻¹ < Real.sqrt ((n : ℝ) + 1) := Real.lt_sqrt_of_sq_lt h1
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]
      exact inv_lt_of_inv_lt₀ hε h2
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound hlim
  · rw [hdiff]
    rintro ⟨B, hB⟩
    obtain ⟨K, hK⟩ := exists_nat_gt ((4 * (max B 0 + 1)) ^ 2)
    have hKpos : (0 : ℝ) < (K : ℝ) := lt_of_le_of_lt (sq_nonneg _) hK
    have hsqrtK : 4 * (max B 0 + 1) < Real.sqrt (K : ℝ) := Real.lt_sqrt_of_sq_lt hK
    have hsub : Finset.Ico K (2 * K + 1) ⊆ Finset.range (2 * K + 1) :=
      fun j hj ↦ Finset.mem_range.2 (Finset.mem_Ico.1 hj).2
    have hsum_ge : ((K : ℝ) + 1) * Real.sqrt (K : ℝ) ≤
        ∑ j ∈ Finset.range (2 * K + 1), ‖y j‖ := by
      calc ((K : ℝ) + 1) * Real.sqrt (K : ℝ)
          = ∑ _j ∈ Finset.Ico K (2 * K + 1), Real.sqrt (K : ℝ) := by
            simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
            rw [show 2 * K + 1 - K = K + 1 by omega]; push_cast; ring
        _ ≤ ∑ j ∈ Finset.Ico K (2 * K + 1), ‖y j‖ := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hKj : (K : ℝ) ≤ (j : ℝ) := by exact_mod_cast (Finset.mem_Ico.1 hj).1
            simp only [y, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
              Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
            exact Real.sqrt_le_sqrt hKj
        _ ≤ ∑ j ∈ Finset.range (2 * K + 1), ‖y j‖ :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ norm_nonneg _
    have hmean_ge : (1 / 2 : ℝ) * Real.sqrt (K : ℝ) ≤ vpAbsMean cesaroWeight y (2 * K) := by
      rw [vpAbsMean_def, vpBlock_cesaroWeight, cesaroWeight_apply]
      have hden : ((2 * K : ℕ) : ℝ) + 1 ≤ 2 * ((K : ℝ) + 1) := by push_cast; linarith
      have hfrac : (1 / 2 : ℝ) ≤ (((2 * K : ℕ) : ℝ) + 1)⁻¹ * ((K : ℝ) + 1) := by
        rw [← div_eq_inv_mul, le_div_iff₀ (by positivity)]
        linarith
      calc (1 / 2 : ℝ) * Real.sqrt (K : ℝ)
          ≤ ((((2 * K : ℕ) : ℝ) + 1)⁻¹ * ((K : ℝ) + 1)) * Real.sqrt (K : ℝ) :=
            mul_le_mul_of_nonneg_right hfrac (Real.sqrt_nonneg _)
        _ = (((2 * K : ℕ) : ℝ) + 1)⁻¹ * (((K : ℝ) + 1) * Real.sqrt (K : ℝ)) := by ring
        _ ≤ (((2 * K : ℕ) : ℝ) + 1)⁻¹ * ∑ j ∈ Finset.range (2 * K + 1), ‖y j‖ :=
            mul_le_mul_of_nonneg_left hsum_ge (by positivity)
    linarith [hB ⟨2 * K, rfl⟩, le_max_left B 0, le_max_right B 0]

/-- Additive difference norm on `(V, λ)_G(Δ_G^m)` corresponding via `log` to the repaired
geometric difference norm
$\|x\|_{\Delta_G}^G = \bigoplus_{i < m} |x_i|^G \oplus \sup_{n \in \mathbb{N}}
|(e \oslash e^{\lambda_n}) \odot \bigoplus_{i \in I_n} \Delta_G^m x_i|^G$. -/
@[expose] def weakVpLogNorm (lam : ℕ → ℝ) (m : ℕ) (x : ℕ → GeometricComplex) : ℝ :=
  (∑ i ∈ Finset.range m, ‖(x i).toComplex‖) +
    ⨆ n : ℕ, ‖vpMean lam (fun i ↦ seqDiffIter m (fun j ↦ (x j).toComplex) i) n‖

/-- Definitional formula for `weakVpLogNorm`. -/
theorem weakVpLogNorm_def (lam : ℕ → ℝ) (m : ℕ) (x : ℕ → GeometricComplex) :
    weakVpLogNorm lam m x =
      (∑ i ∈ Finset.range m, ‖(x i).toComplex‖) +
        ⨆ n : ℕ, ‖vpMean lam (fun i ↦ seqDiffIter m (fun j ↦ (x j).toComplex) i) n‖ := rfl

/-- Additive difference norm on `[V, λ]_G(Δ_G^m)` corresponding via `log` to the repaired
geometric difference norm
$\|x\|_{\Delta_G}^G = \bigoplus_{i < m} |x_i|^G \oplus \sup_{n \in \mathbb{N}}
\bigl((e \oslash e^{\lambda_n}) \odot \bigoplus_{i \in I_n} |\Delta_G^m x_i|^G\bigr)$. -/
@[expose] def strongVpLogNorm (lam : ℕ → ℝ) (m : ℕ) (x : ℕ → GeometricComplex) : ℝ :=
  (∑ i ∈ Finset.range m, ‖(x i).toComplex‖) +
    ⨆ n : ℕ, vpAbsMean lam (fun i ↦ seqDiffIter m (fun j ↦ (x j).toComplex) i) n

/-- Definitional formula for `strongVpLogNorm`. -/
theorem strongVpLogNorm_def (lam : ℕ → ℝ) (m : ℕ) (x : ℕ → GeometricComplex) :
    strongVpLogNorm lam m x =
      (∑ i ∈ Finset.range m, ‖(x i).toComplex‖) +
        ⨆ n : ℕ, vpAbsMean lam (fun i ↦ seqDiffIter m (fun j ↦ (x j).toComplex) i) n := rfl

/-- Every sequence in `(V, λ)_G(Δ_G^m)` has bounded de la Vallée-Poussin vector means when
`IsValleePoussinWeight lam`. -/
theorem bddAbove_norm_vpMean_of_memGeomVp {lam : ℕ → ℝ} (hlam : IsValleePoussinWeight lam)
    {m : ℕ} {x : ℕ → GeometricComplex} (hx : MemGeomVp lam m x) :
    BddAbove (Set.range fun n ↦
      ‖vpMean lam (fun i ↦ seqDiffIter m (fun j ↦ (x j).toComplex) i) n‖) := by
  rcases hx with ⟨L, hL⟩
  rw [geomVpTendsto_iff] at hL
  obtain ⟨B, hB⟩ := hL.norm.bddAbove_range
  refine ⟨B + ‖L.toComplex‖, ?_⟩
  rintro _ ⟨n, rfl⟩
  set y : ℕ → ℂ := fun i ↦ seqDiffIter m (fun j ↦ (x j).toComplex) i
  have hsplit : vpMean lam y n =
      vpMean lam (fun i ↦ y i - L.toComplex) n + vpMean lam (fun _ ↦ L.toComplex) n := by
    rw [← vpMean_add]
    exact vpMean_congr fun i _ ↦ by simp
  have hconst : ‖vpMean lam (fun _ ↦ L.toComplex) n‖ ≤ ‖L.toComplex‖ := by
    rw [vpMean_def, Finset.sum_const, nsmul_eq_mul, norm_smul, norm_mul,
      Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 (hlam.nonneg n)), Complex.norm_natCast]
    calc
      (lam n)⁻¹ * (((vpBlock lam n).card : ℝ) * ‖L.toComplex‖)
        = ((lam n)⁻¹ * ((vpBlock lam n).card : ℝ)) * ‖L.toComplex‖ := by ring
      _ ≤ 1 * ‖L.toComplex‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        rw [inv_mul_le_iff₀ (hlam.pos n), mul_one]
        exact hlam.card_vpBlock_le n
      _ = ‖L.toComplex‖ := one_mul _
  calc
    ‖vpMean lam y n‖ ≤ ‖vpMean lam (fun i ↦ y i - L.toComplex) n‖ +
        ‖vpMean lam (fun _ ↦ L.toComplex) n‖ := by
      rw [hsplit]; exact norm_add_le _ _
    _ ≤ B + ‖L.toComplex‖ := add_le_add (hB ⟨n, rfl⟩) hconst

/-- Every sequence in `[V, λ]_G(Δ_G^m)` has bounded de la Vallée-Poussin absolute means when
`IsValleePoussinWeight lam`. -/
theorem bddAbove_vpAbsMean_of_memGeomStrongVp {lam : ℕ → ℝ} (hlam : IsValleePoussinWeight lam)
    {m : ℕ} {x : ℕ → GeometricComplex} (hx : MemGeomStrongVp lam m x) :
    BddAbove (Set.range fun n ↦
      vpAbsMean lam (fun i ↦ seqDiffIter m (fun j ↦ (x j).toComplex) i) n) := by
  rcases hx with ⟨L, hL⟩
  rw [geomStrongVpTendsto_iff, memVpZero_iff] at hL
  obtain ⟨B, hB⟩ := hL.bddAbove_range
  refine ⟨B + ‖L.toComplex‖, ?_⟩
  rintro _ ⟨n, rfl⟩
  set y : ℕ → ℂ := fun i ↦ seqDiffIter m (fun j ↦ (x j).toComplex) i
  have hsplit : y = (fun i ↦ y i - L.toComplex) + fun _ ↦ L.toComplex := by ext i; simp
  have hconst : vpAbsMean lam (fun _ ↦ L.toComplex) n ≤ ‖L.toComplex‖ := by
    rw [vpAbsMean_def, Finset.sum_const, nsmul_eq_mul]
    calc
      (lam n)⁻¹ * (((vpBlock lam n).card : ℝ) * ‖L.toComplex‖)
        = ((lam n)⁻¹ * ((vpBlock lam n).card : ℝ)) * ‖L.toComplex‖ := by ring
      _ ≤ 1 * ‖L.toComplex‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        rw [inv_mul_le_iff₀ (hlam.pos n), mul_one]
        exact hlam.card_vpBlock_le n
      _ = ‖L.toComplex‖ := one_mul _
  calc
    vpAbsMean lam y n ≤
        vpAbsMean lam (fun i ↦ y i - L.toComplex) n + vpAbsMean lam (fun _ ↦ L.toComplex) n := by
      conv_lhs => rw [hsplit]
      exact vpAbsMean_add_le (hlam.nonneg n) _ _
    _ ≤ B + ‖L.toComplex‖ := add_le_add (hB ⟨n, rfl⟩) hconst

private theorem tendsto_vpMean_const {lam : ℕ → ℝ} (hlam : IsValleePoussinWeight lam) (c : ℂ) :
    Tendsto (vpMean lam fun _ ↦ c) atTop (𝓝 c) := by
  have hratio : Tendsto (fun k : ℕ ↦ (lam k)⁻¹ * ((vpBlock lam k).card : ℝ)) atTop (𝓝 1) := by
    have h1 := tendsto_vpAbsMean_const hlam (1 : ℝ)
    have hfun : (vpAbsMean lam fun _ : ℕ ↦ (1 : ℝ)) =
        fun k : ℕ ↦ (lam k)⁻¹ * ((vpBlock lam k).card : ℝ) := by
      ext k; simp [vpAbsMean_def]
    rwa [hfun, norm_one] at h1
  have heq : (vpMean lam fun _ ↦ c) =
      fun k : ℕ ↦ ((lam k)⁻¹ * ((vpBlock lam k).card : ℝ)) • c := by
    ext k
    simp [vpMean_def, Finset.sum_const, Complex.real_smul, mul_assoc]
  rw [heq]
  simpa using hratio.smul_const c

private theorem geomVpTendsto_iff_tendsto_vpMean {lam : ℕ → ℝ} (hlam : IsValleePoussinWeight lam)
    {m : ℕ} {x : ℕ → GeometricComplex} {L : GeometricComplex} :
    GeomVpTendsto lam m x L ↔
      Tendsto (vpMean lam fun i ↦ seqDiffIter m (fun j ↦ (x j).toComplex) i) atTop
        (𝓝 L.toComplex) := by
  rw [geomVpTendsto_iff]
  have hconst := tendsto_vpMean_const hlam L.toComplex
  constructor
  · intro h
    have hadd := h.add hconst
    simp only [zero_add] at hadd
    convert hadd using 1
    ext n
    rw [← vpMean_add]
    exact vpMean_congr fun i _ ↦ by simp
  · intro h
    have hsub := h.sub hconst
    simp only [sub_self] at hsub
    convert hsub using 1
    ext n
    rw [← vpMean_sub]
    rfl

private noncomputable def vpCoordConst (lam : ℕ → ℝ) : ℕ → ℝ
  | 0 => lam 0
  | k + 1 => lam (k + 1) + 2 * vpCoordConst lam k

private theorem vpCoordConst_nonneg {lam : ℕ → ℝ} (hlam : IsValleePoussinWeight lam) :
    ∀ k : ℕ, 0 ≤ vpCoordConst lam k
  | 0 => hlam.nonneg 0
  | k + 1 => add_nonneg (hlam.nonneg (k + 1)) (mul_nonneg zero_le_two (vpCoordConst_nonneg hlam k))

private theorem vpCoordConst_sum_le {lam : ℕ → ℝ} (hlam : IsValleePoussinWeight lam) :
    ∀ k : ℕ, ∑ j ∈ Finset.range (k + 1), vpCoordConst lam j ≤ 2 * vpCoordConst lam k
  | 0 => by
    simp [vpCoordConst]
    linarith [hlam.nonneg 0]
  | k + 1 => by
    rw [Finset.sum_range_succ]
    have ih := vpCoordConst_sum_le hlam k
    simp only [vpCoordConst]
    linarith [hlam.nonneg (k + 1)]

private theorem norm_apply_le_vpCoordConst_mul {lam : ℕ → ℝ} (hlam : IsValleePoussinWeight lam)
    {y : ℕ → ℂ} {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ n, ‖vpMean lam y n‖ ≤ M) (k : ℕ) :
    ‖y k‖ ≤ vpCoordConst lam k * M := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    have hsum_norm : ‖∑ j ∈ vpBlock lam k, y j‖ ≤ lam k * M := by
      have hm := hM k
      rw [vpMean_def, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 (hlam.nonneg k)),
        inv_mul_le_iff₀ (hlam.pos k)] at hm
      exact hm
    have hk_mem : k ∈ vpBlock lam k := hlam.self_mem_vpBlock k
    have hsplit : y k = (∑ j ∈ vpBlock lam k, y j) - ∑ j ∈ (vpBlock lam k).erase k, y j := by
      rw [← Finset.add_sum_erase _ _ hk_mem]; ring
    have herase_sub : (vpBlock lam k).erase k ⊆ Finset.range k := by
      intro j hj
      rcases Finset.mem_erase.1 hj with ⟨hjne, hjmem⟩
      exact Finset.mem_range.2 (lt_of_le_of_ne (le_of_mem_vpBlock hjmem) hjne)
    rcases k with _ | k
    · simp only [Finset.range_zero, Finset.subset_empty] at herase_sub
      rw [hsplit, herase_sub, Finset.sum_empty, sub_zero]
      exact hsum_norm
    · calc
        ‖y (k + 1)‖
          ≤ ‖∑ j ∈ vpBlock lam (k + 1), y j‖ +
              ‖∑ j ∈ (vpBlock lam (k + 1)).erase (k + 1), y j‖ := by
            rw [hsplit]; exact norm_sub_le _ _
        _ ≤ lam (k + 1) * M + ∑ j ∈ (vpBlock lam (k + 1)).erase (k + 1), ‖y j‖ :=
            add_le_add hsum_norm (norm_sum_le _ _)
        _ ≤ lam (k + 1) * M + ∑ j ∈ Finset.range (k + 1), ‖y j‖ :=
            add_le_add le_rfl
              (Finset.sum_le_sum_of_subset_of_nonneg herase_sub fun _ _ _ ↦ norm_nonneg _)
        _ ≤ lam (k + 1) * M + (∑ j ∈ Finset.range (k + 1), vpCoordConst lam j) * M := by
            rw [Finset.sum_mul]
            exact add_le_add le_rfl (Finset.sum_le_sum fun j hj ↦ ih j (Finset.mem_range.1 hj))
        _ ≤ lam (k + 1) * M + (2 * vpCoordConst lam k) * M :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_right (vpCoordConst_sum_le hlam k) hM0)
        _ = vpCoordConst lam (k + 1) * M := by
            simp only [vpCoordConst]; ring

private noncomputable def seqCoordConst (lam : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, k => vpCoordConst lam k
  | _ + 1, 0 => 1
  | m + 1, k + 1 => seqCoordConst lam (m + 1) k + 2 * seqCoordConst lam m k

private theorem seqCoordConst_nonneg {lam : ℕ → ℝ} (hlam : IsValleePoussinWeight lam) :
    ∀ m k : ℕ, 0 ≤ seqCoordConst lam m k
  | 0, k => by rw [seqCoordConst]; exact vpCoordConst_nonneg hlam k
  | _ + 1, 0 => by rw [seqCoordConst]; exact zero_le_one
  | m + 1, k + 1 => by
    rw [seqCoordConst]
    exact add_nonneg (seqCoordConst_nonneg hlam (m + 1) k)
      (mul_nonneg zero_le_two (seqCoordConst_nonneg hlam m k))

private theorem norm_coord_le_seqCoordConst {lam : ℕ → ℝ} (hlam : IsValleePoussinWeight lam)
    (m : ℕ) {z : ℕ → ℂ} {B : ℝ} (hB0 : 0 ≤ B)
    (hhead : ∑ i ∈ Finset.range m, ‖z i‖ ≤ B)
    (hmean : ∀ n, ‖vpMean lam (seqDiffIter m z) n‖ ≤ B) (k : ℕ) :
    ‖z k‖ ≤ seqCoordConst lam m k * B := by
  induction m generalizing z B k with
  | zero =>
    rw [seqCoordConst]
    simpa using norm_apply_le_vpCoordConst_mul hlam hB0 hmean k
  | succ m ih =>
    have hhead_diff : ∑ i ∈ Finset.range m, ‖seqDiff z i‖ ≤ 2 * B := by
      calc
        ∑ i ∈ Finset.range m, ‖seqDiff z i‖
          ≤ ∑ i ∈ Finset.range m, (‖z i‖ + ‖z (i + 1)‖) :=
            Finset.sum_le_sum fun i _ ↦ norm_sub_le _ _
        _ = (∑ i ∈ Finset.range m, ‖z i‖) + ∑ i ∈ Finset.range m, ‖z (i + 1)‖ :=
            Finset.sum_add_distrib
        _ ≤ B + B := by
            refine add_le_add ?_ ?_
            · exact (Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.range_mono (Nat.le_succ m)) fun _ _ _ ↦ norm_nonneg _).trans hhead
            · have hsub : ∑ i ∈ Finset.range m, ‖z (i + 1)‖ ≤
                  ∑ i ∈ Finset.range (m + 1), ‖z i‖ := by
                rw [Finset.sum_range_succ']
                exact le_add_of_nonneg_right (norm_nonneg _)
              exact hsub.trans hhead
        _ = 2 * B := by ring
    have hmean_diff : ∀ n, ‖vpMean lam (seqDiffIter m (seqDiff z)) n‖ ≤ 2 * B := by
      intro n
      rw [← seqDiffIter_succ_right]
      linarith [hmean n]
    induction k with
    | zero =>
      rw [seqCoordConst, one_mul]
      have h0 : ‖z 0‖ ≤ ∑ i ∈ Finset.range (m + 1), ‖z i‖ :=
        Finset.single_le_sum (fun i _ ↦ norm_nonneg (z i)) (Finset.mem_range.2 (Nat.succ_pos m))
      exact h0.trans hhead
    | succ k ihk =>
      have hzk : z (k + 1) = z k - seqDiff z k := by rw [seqDiff_apply]; ring
      have hd := ih (mul_nonneg zero_le_two hB0) hhead_diff hmean_diff k
      calc
        ‖z (k + 1)‖ ≤ ‖z k‖ + ‖seqDiff z k‖ := by rw [hzk]; exact norm_sub_le _ _
        _ ≤ seqCoordConst lam (m + 1) k * B + seqCoordConst lam m k * (2 * B) :=
          add_le_add ihk hd
        _ = seqCoordConst lam (m + 1) (k + 1) * B := by
          rw [seqCoordConst]; ring

/-! ### Bundled Weak `(V, λ)_G(Δ_G^m)` Banach Space -/

/-- Bundled structure for `(V, λ)_G(Δ_G^m)` over `ℂ(G)`. -/
structure GeomVpSpace (lam : ℕ → ℝ) (m : ℕ) where
  /-- Underlying sequence in `ℂ(G)`. -/
  toSeq : ℕ → GeometricComplex
  /-- Membership in `(V, λ)_G(Δ_G^m)`. -/
  memGeomVp : MemGeomVp lam m toSeq

namespace GeomVpSpace

section Basic

variable {lam : ℕ → ℝ} {m : ℕ}

instance : CoeFun (GeomVpSpace lam m) (fun _ ↦ ℕ → GeometricComplex) where
  coe x := x.toSeq

/-- Extensionality of elements in `GeomVpSpace lam m`. -/
@[ext]
theorem ext {x y : GeomVpSpace lam m} (h : ∀ k, x k = y k) : x = y := by
  cases x; cases y; congr; exact funext h

instance : Zero (GeomVpSpace lam m) := ⟨⟨0, MemGeomVp.zero lam m⟩⟩
instance : Add (GeomVpSpace lam m) :=
  ⟨fun x y ↦ ⟨x.toSeq + y.toSeq, x.memGeomVp.add lam m y.memGeomVp⟩⟩
instance : Neg (GeomVpSpace lam m) := ⟨fun x ↦ ⟨-x.toSeq, by
  have h : -x.toSeq = (-1 : GeometricComplex) • x.toSeq := by
    ext k; simp
  rw [h]; exact x.memGeomVp.smul lam m (-1)⟩⟩
instance : Sub (GeomVpSpace lam m) := ⟨fun x y ↦ x + (-y)⟩
instance : SMul GeometricComplex (GeomVpSpace lam m) :=
  ⟨fun c x ↦ ⟨c • x.toSeq, x.memGeomVp.smul lam m c⟩⟩

@[simp, grind =] theorem zero_apply (k : ℕ) : (0 : GeomVpSpace lam m) k = 0 := rfl
@[simp, grind =] theorem add_apply (x y : GeomVpSpace lam m) (k : ℕ) : (x + y) k = x k + y k := rfl
@[simp, grind =] theorem neg_apply (x : GeomVpSpace lam m) (k : ℕ) : (-x) k = -x k := rfl
@[simp, grind =] theorem sub_apply (x y : GeomVpSpace lam m) (k : ℕ) : (x - y) k = x k - y k :=
  (sub_eq_add_neg (x k) (y k)).symm
@[simp, grind =]
theorem smul_apply (c : GeometricComplex) (x : GeomVpSpace lam m) (k : ℕ) : (c • x) k = c • x k :=
  rfl

@[simp, grind =] theorem toSeq_zero : (0 : GeomVpSpace lam m).toSeq = 0 := rfl
@[simp, grind =]
theorem toSeq_add (x y : GeomVpSpace lam m) : (x + y).toSeq = x.toSeq + y.toSeq := rfl
@[simp, grind =] theorem toSeq_neg (x : GeomVpSpace lam m) : (-x).toSeq = -x.toSeq := rfl
@[simp, grind =]
theorem toSeq_sub (x y : GeomVpSpace lam m) : (x - y).toSeq = x.toSeq - y.toSeq := by
  ext k; simp [sub_eq_add_neg]
@[simp, grind =]
theorem toSeq_smul (c : GeometricComplex) (x : GeomVpSpace lam m) :
    (c • x).toSeq = c • x.toSeq := rfl

instance : AddCommGroup (GeomVpSpace lam m) where
  add_assoc a b c := GeomVpSpace.ext fun k ↦ add_assoc (a k) (b k) (c k)
  zero_add a := GeomVpSpace.ext fun k ↦ zero_add (a k)
  add_zero a := GeomVpSpace.ext fun k ↦ add_zero (a k)
  neg_add_cancel a := GeomVpSpace.ext fun k ↦ neg_add_cancel (a k)
  add_comm a b := GeomVpSpace.ext fun k ↦ add_comm (a k) (b k)
  sub_eq_add_neg _ _ := rfl
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : Module GeometricComplex (GeomVpSpace lam m) where
  one_smul x := GeomVpSpace.ext fun k ↦ by simp
  mul_smul a b x := GeomVpSpace.ext fun k ↦ mul_smul a b (x k)
  smul_zero a := GeomVpSpace.ext fun _ ↦ smul_zero a
  smul_add a x y := GeomVpSpace.ext fun k ↦ smul_add a (x k) (y k)
  add_smul a b x := GeomVpSpace.ext fun k ↦ add_smul a b (x k)
  zero_smul x := GeomVpSpace.ext fun k ↦ by simp

theorem weakLogNorm_smul (c : GeometricComplex) (x : GeomVpSpace lam m) :
    weakVpLogNorm lam m (c • x).toSeq = ‖c‖ * weakVpLogNorm lam m x.toSeq := by
  rw [weakVpLogNorm_def, weakVpLogNorm_def]
  have hhead : ∑ i ∈ Finset.range m, ‖((c • x) i).toComplex‖ =
      ‖c.toComplex‖ * ∑ i ∈ Finset.range m, ‖(x i).toComplex‖ := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ norm_mul c.toComplex (x i).toComplex
  have hsup :
      (⨆ n : ℕ, ‖vpMean lam (fun i ↦ seqDiffIter m (fun j ↦ ((c • x) j).toComplex) i) n‖) =
        ‖c.toComplex‖ *
          ⨆ n : ℕ, ‖vpMean lam (fun i ↦ seqDiffIter m (fun j ↦ (x j).toComplex) i) n‖ := by
    have hfun : ∀ n, ‖vpMean lam (fun i ↦ seqDiffIter m (fun j ↦ ((c • x) j).toComplex) i) n‖ =
        ‖c.toComplex‖ *
          ‖vpMean lam (fun i ↦ seqDiffIter m (fun j ↦ (x j).toComplex) i) n‖ := by
      intro n
      have heq : (fun j ↦ ((c • x) j).toComplex) = c.toComplex • fun j ↦ (x j).toComplex := rfl
      rw [heq]
      have h1 : (fun i ↦ seqDiffIter m (c.toComplex • fun j ↦ (x j).toComplex) i) =
          c.toComplex • fun i ↦ seqDiffIter m (fun j ↦ (x j).toComplex) i :=
        seqDiffIter_smul m _ _
      rw [h1]
      have hm : vpMean lam (c.toComplex • fun i ↦ seqDiffIter m (fun j ↦ (x j).toComplex) i) n =
          c.toComplex * vpMean lam (fun i ↦ seqDiffIter m (fun j ↦ (x j).toComplex) i) n := by
        simp only [vpMean_def, Complex.real_smul, Pi.smul_apply, smul_eq_mul, ← mul_sum]
        ring
      rw [hm, norm_mul]
    simp_rw [hfun, Real.mul_iSup_of_nonneg (norm_nonneg c.toComplex)]
  rw [hhead, hsup, norm_eq_norm_toComplex]
  ring

/-- Additive norm function on `GeomVpSpace lam m`. -/
@[expose] def normVal (x : GeomVpSpace lam m) : ℝ :=
  weakVpLogNorm lam m x.toSeq

theorem normVal_def (x : GeomVpSpace lam m) : normVal x = weakVpLogNorm lam m x.toSeq := rfl

/-- Geometric `ℝ(G)`-valued norm $\|x\|_{\Delta_G}^G = \exp(\|x\|)$ on `(V, λ)_G(Δ_G^m)`. -/
@[expose] def geomNorm (x : GeomVpSpace lam m) : GeometricReal :=
  GeometricReal.ofReal (weakVpLogNorm lam m x.toSeq)

theorem geomNorm_def (x : GeomVpSpace lam m) :
    geomNorm x = GeometricReal.ofReal (weakVpLogNorm lam m x.toSeq) := rfl

/-- Property (i) of the geometric norm: `1 ≤ (geomNorm x).val`. -/
theorem one_le_val_geomNorm (x : GeomVpSpace lam m) : 1 ≤ (geomNorm x).val := by
  rw [geomNorm_def, GeometricReal.val_ofReal, weakVpLogNorm_def]
  exact Real.one_le_exp <| add_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    (Real.iSup_nonneg fun _ ↦ norm_nonneg _)

end Basic

section Normed

variable {lam : ℕ → ℝ} [hlam : Fact (IsValleePoussinWeight lam)] {m : ℕ}

theorem weakLogNorm_add_le (x y : GeomVpSpace lam m) :
    weakVpLogNorm lam m (x + y).toSeq ≤
      weakVpLogNorm lam m x.toSeq + weakVpLogNorm lam m y.toSeq := by
  have hbddx := bddAbove_norm_vpMean_of_memGeomVp hlam.out x.memGeomVp
  have hbddy := bddAbove_norm_vpMean_of_memGeomVp hlam.out y.memGeomVp
  have hhead :
      ∑ i ∈ Finset.range m, ‖((x + y) i).toComplex‖ ≤
        (∑ i ∈ Finset.range m, ‖(x i).toComplex‖) + ∑ i ∈ Finset.range m, ‖(y i).toComplex‖ := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦ norm_add_le (x i).toComplex (y i).toComplex
  have hsup :
      (⨆ n : ℕ, ‖vpMean lam (fun i ↦ seqDiffIter m (fun j ↦ ((x + y) j).toComplex) i) n‖) ≤
        (⨆ n : ℕ, ‖vpMean lam (fun i ↦ seqDiffIter m (fun j ↦ (x j).toComplex) i) n‖) +
          ⨆ n : ℕ, ‖vpMean lam (fun i ↦ seqDiffIter m (fun j ↦ (y j).toComplex) i) n‖ := by
    refine ciSup_le fun n ↦ ?_
    have heq : (fun j ↦ ((x + y) j).toComplex) =
        (fun j ↦ (x j).toComplex) + (fun j ↦ (y j).toComplex) := rfl
    rw [heq]
    have h1 : (fun i ↦ seqDiffIter m ((fun j ↦ (x j).toComplex) + fun j ↦ (y j).toComplex) i) =
        (fun i ↦ seqDiffIter m (fun j ↦ (x j).toComplex) i) +
          fun i ↦ seqDiffIter m (fun j ↦ (y j).toComplex) i := seqDiffIter_add m _ _
    rw [h1, vpMean_add]
    exact (norm_add_le _ _).trans (add_le_add (le_ciSup hbddx n) (le_ciSup hbddy n))
  rw [weakVpLogNorm_def, weakVpLogNorm_def, weakVpLogNorm_def]
  linarith

theorem weakLogNorm_eq_zero {x : GeomVpSpace lam m}
    (hx : weakVpLogNorm lam m x.toSeq = 0) : x = 0 := by
  have hbddx := bddAbove_norm_vpMean_of_memGeomVp hlam.out x.memGeomVp
  have h1_nonneg : 0 ≤ ∑ i ∈ Finset.range m, ‖(x i).toComplex‖ :=
    Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have h2_nonneg :
      0 ≤ ⨆ n : ℕ, ‖vpMean lam (fun i ↦ seqDiffIter m (fun j ↦ (x j).toComplex) i) n‖ :=
    Real.iSup_nonneg fun _ ↦ norm_nonneg _
  rw [weakVpLogNorm_def] at hx
  have hsum0 : ∑ i ∈ Finset.range m, ‖(x i).toComplex‖ = 0 := by linarith
  have hsup0 :
      (⨆ n : ℕ, ‖vpMean lam (fun i ↦ seqDiffIter m (fun j ↦ (x j).toComplex) i) n‖) = 0 := by
    linarith
  have hmean0 : ∀ n, ‖vpMean lam (seqDiffIter m fun j ↦ (x j).toComplex) n‖ ≤ 0 :=
    fun n ↦ (le_ciSup hbddx n).trans hsup0.le
  have hz : ∀ k, (x k).toComplex = 0 := fun k ↦ by
    have hk := norm_coord_le_seqCoordConst hlam.out m le_rfl hsum0.le hmean0 k
    rw [mul_zero] at hk
    exact norm_eq_zero.1 (le_antisymm hk (norm_nonneg _))
  exact GeomVpSpace.ext fun k ↦ toComplex_injective (hz k)

instance : NormedAddCommGroup (GeomVpSpace lam m) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := normVal
      map_zero' := by
        simpa [normVal] using weakLogNorm_smul (0 : GeometricComplex) (0 : GeomVpSpace lam m)
      neg' := fun x ↦ by
        have h : (-x : GeomVpSpace lam m) = (-1 : GeometricComplex) • x :=
          GeomVpSpace.ext fun k ↦ toComplex_injective (by simp)
        rw [normVal_def, h, weakLogNorm_smul]
        have hn : ‖(-1 : GeometricComplex)‖ = 1 := by simp
        rw [hn, one_mul, ← normVal_def]
      add_le' := fun x y ↦ weakLogNorm_add_le x y
      eq_zero_of_map_eq_zero' := fun x hx ↦ weakLogNorm_eq_zero hx }

instance : NormedSpace GeometricComplex (GeomVpSpace lam m) where
  norm_smul_le c x := show normVal (c • x) ≤ ‖c‖ * normVal x from (weakLogNorm_smul c x).le

@[simp, grind =]
theorem norm_def (x : GeomVpSpace lam m) : ‖x‖ = weakVpLogNorm lam m x.toSeq := rfl

/-- Property (ii) of the geometric norm: `(geomNorm x).val = 1 ↔ x = 0`. -/
theorem val_geomNorm_eq_one_iff {x : GeomVpSpace lam m} :
    (geomNorm x).val = 1 ↔ x = 0 := by
  rw [geomNorm_def, GeometricReal.val_ofReal, Real.exp_eq_one_iff, ← norm_def, norm_eq_zero]

/-- Property (iii) of the geometric norm: `geomNorm (c • x) = gnorm c * geomNorm x`. -/
theorem geomNorm_smul (c : GeometricComplex) (x : GeomVpSpace lam m) :
    geomNorm (c • x) = gnorm c * geomNorm x := by
  have hns : ‖c • x‖ = ‖c‖ * ‖x‖ := norm_smul c x
  apply GeometricReal.toReal_injective
  rw [geomNorm_def, geomNorm_def, GeometricReal.toReal_ofReal, GeometricReal.toReal_mul,
    toReal_gnorm, GeometricReal.toReal_ofReal, ← norm_eq_norm_toComplex, ← norm_def, ← norm_def,
    hns]

/-- Property (iv) of the geometric norm: `geomNorm (x + y) ≤ geomNorm x + geomNorm y`. -/
theorem geomNorm_add_le (x y : GeomVpSpace lam m) :
    geomNorm (x + y) ≤ geomNorm x + geomNorm y := by
  have htri : ‖x + y‖ ≤ ‖x‖ + ‖y‖ := norm_add_le x y
  rw [← GeometricReal.toReal_le_toReal, geomNorm_def, geomNorm_def, geomNorm_def,
    GeometricReal.toReal_ofReal, GeometricReal.toReal_add, GeometricReal.toReal_ofReal,
    GeometricReal.toReal_ofReal]
  exact htri

theorem norm_vpMean_le_norm (n : ℕ) (x : GeomVpSpace lam m) :
    ‖vpMean lam (fun i ↦ seqDiffIter m (fun j ↦ (x j).toComplex) i) n‖ ≤ ‖x‖ := by
  have hbdd := bddAbove_norm_vpMean_of_memGeomVp hlam.out x.memGeomVp
  have h1 : 0 ≤ ∑ j ∈ Finset.range m, ‖(x j).toComplex‖ :=
    Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have h2 := le_ciSup hbdd n
  rw [norm_def, weakVpLogNorm_def]
  linarith

/-- Completeness of `(V, λ)_G(Δ_G^m)` (`CompleteSpace`). -/
instance : CompleteSpace (GeomVpSpace lam m) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hcoord_cauchy : ∀ k : ℕ, CauchySeq fun p ↦ (u p k).toComplex := by
    intro k
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    set C := seqCoordConst lam m k + 1
    have hCpos : 0 < C := by linarith [seqCoordConst_nonneg hlam.out m k]
    obtain ⟨N, hN⟩ := hu (ε / C) (div_pos hε hCpos)
    refine ⟨N, fun p hp q hq ↦ ?_⟩
    have hpq : ‖u p - u q‖ < ε / C := by rw [← dist_eq_norm]; exact hN p hp q hq
    have hhead : ∑ i ∈ Finset.range m, ‖((u p - u q) i).toComplex‖ ≤ ‖u p - u q‖ := by
      have hsup0 : 0 ≤ ⨆ n : ℕ,
          ‖vpMean lam (fun i ↦ seqDiffIter m (fun j ↦ ((u p - u q) j).toComplex) i) n‖ :=
        Real.iSup_nonneg fun _ ↦ norm_nonneg _
      rw [norm_def, weakVpLogNorm_def]
      linarith
    have hmean : ∀ n, ‖vpMean lam (seqDiffIter m fun j ↦ ((u p - u q) j).toComplex) n‖ ≤
        ‖u p - u q‖ := fun n ↦ norm_vpMean_le_norm n (u p - u q)
    have hcoord := norm_coord_le_seqCoordConst hlam.out m (norm_nonneg _) hhead hmean k
    rw [dist_eq_norm, ← toComplex_sub, ← sub_apply]
    calc
      ‖((u p - u q) k).toComplex‖ ≤ seqCoordConst lam m k * ‖u p - u q‖ := hcoord
      _ ≤ C * ‖u p - u q‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        linarith
      _ < C * (ε / C) := mul_lt_mul_of_pos_left hpq hCpos
      _ = ε := mul_div_cancel₀ ε hCpos.ne'
  choose z hz_tendsto using fun k ↦ cauchySeq_tendsto_of_complete (hcoord_cauchy k)
  have hdiff_tendsto : ∀ i : ℕ,
      Tendsto (fun p ↦ seqDiffIter m (fun j ↦ (u p j).toComplex) i) atTop
        (𝓝 (seqDiffIter m z i)) := by
    intro i
    simp only [seqDiffIter_eq_sum_choose]
    exact tendsto_finsetSum _ fun ν _ ↦ (hz_tendsto (i + ν)).const_smul _
  have hmean_tendsto : ∀ n : ℕ,
      Tendsto (fun p ↦ vpMean lam (seqDiffIter m fun j ↦ (u p j).toComplex) n) atTop
        (𝓝 (vpMean lam (seqDiffIter m z) n)) := by
    intro n
    simp only [vpMean_def]
    exact (tendsto_finsetSum _ fun j _ ↦ hdiff_tendsto j).const_smul _
  have hunif_mean : ∀ ε > 0, ∃ N : ℕ, ∀ p ≥ N, ∀ n : ℕ,
      ‖vpMean lam (seqDiffIter m fun j ↦ (u p j).toComplex) n -
        vpMean lam (seqDiffIter m z) n‖ ≤ ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hu ε hε
    refine ⟨N, fun p hp n ↦ ?_⟩
    have hlim : Tendsto
        (fun q ↦ ‖vpMean lam (seqDiffIter m fun j ↦ (u p j).toComplex) n -
          vpMean lam (seqDiffIter m fun j ↦ (u q j).toComplex) n‖) atTop
        (𝓝 ‖vpMean lam (seqDiffIter m fun j ↦ (u p j).toComplex) n -
          vpMean lam (seqDiffIter m z) n‖) :=
      (tendsto_const_nhds.sub (hmean_tendsto n)).norm
    refine le_of_tendsto hlim (eventually_atTop.2 ⟨N, fun q hq ↦ ?_⟩)
    have hsub : vpMean lam (seqDiffIter m fun j ↦ (u p j).toComplex) n -
        vpMean lam (seqDiffIter m fun j ↦ (u q j).toComplex) n =
        vpMean lam (seqDiffIter m fun j ↦ ((u p - u q) j).toComplex) n := by
      have hf : (fun j ↦ ((u p - u q) j).toComplex) =
          (fun j ↦ (u p j).toComplex) - fun j ↦ (u q j).toComplex := by ext j; simp
      rw [hf, seqDiffIter_sub, vpMean_sub]
    rw [hsub]
    have hpq : ‖u p - u q‖ ≤ ε := by rw [← dist_eq_norm]; exact (hN p hp q hq).le
    exact (norm_vpMean_le_norm n (u p - u q)).trans hpq
  have hmean_z_cauchy : CauchySeq (vpMean lam (seqDiffIter m z)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hunif_mean (ε / 4) (by positivity)
    obtain ⟨L, hL⟩ := (u N).memGeomVp
    have hLN := (geomVpTendsto_iff_tendsto_vpMean hlam.out).1 hL
    obtain ⟨K, hK⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 hLN (ε / 4) (by positivity))
    refine ⟨K, fun a ha b hb ↦ ?_⟩
    have ha1 := hN N le_rfl a
    have hb1 := hN N le_rfl b
    have ha2 : ‖vpMean lam (seqDiffIter m fun j ↦ (u N j).toComplex) a - L.toComplex‖ < ε / 4 := by
      simpa [dist_eq_norm] using hK a ha
    have hb2 : ‖vpMean lam (seqDiffIter m fun j ↦ (u N j).toComplex) b - L.toComplex‖ < ε / 4 := by
      simpa [dist_eq_norm] using hK b hb
    rw [dist_eq_norm]
    have h4 :
        ‖vpMean lam (seqDiffIter m z) a - vpMean lam (seqDiffIter m z) b‖ ≤
          ‖vpMean lam (seqDiffIter m fun j ↦ (u N j).toComplex) a -
              vpMean lam (seqDiffIter m z) a‖ +
            ‖vpMean lam (seqDiffIter m fun j ↦ (u N j).toComplex) a - L.toComplex‖ +
            ‖vpMean lam (seqDiffIter m fun j ↦ (u N j).toComplex) b - L.toComplex‖ +
            ‖vpMean lam (seqDiffIter m fun j ↦ (u N j).toComplex) b -
              vpMean lam (seqDiffIter m z) b‖ := by
      set A := vpMean lam (seqDiffIter m fun j ↦ (u N j).toComplex) a
      set B := vpMean lam (seqDiffIter m fun j ↦ (u N j).toComplex) b
      set Za := vpMean lam (seqDiffIter m z) a
      set Zb := vpMean lam (seqDiffIter m z) b
      have hdecomp : Za - Zb = -(A - Za) + (A - L.toComplex) - (B - L.toComplex) + (B - Zb) := by
        ring
      rw [hdecomp]
      have t1 := norm_add_le (-(A - Za) + (A - L.toComplex) - (B - L.toComplex)) (B - Zb)
      have t2 := norm_sub_le (-(A - Za) + (A - L.toComplex)) (B - L.toComplex)
      have t3 := norm_add_le (-(A - Za)) (A - L.toComplex)
      rw [norm_neg] at t3
      linarith
    linarith
  obtain ⟨Llim, hLlim⟩ := cauchySeq_tendsto_of_complete hmean_z_cauchy
  have hmem : MemGeomVp lam m (fun k ↦ ofComplex (z k)) :=
    ⟨ofComplex Llim, (geomVpTendsto_iff_tendsto_vpMean hlam.out).2 hLlim⟩
  let xlim : GeomVpSpace lam m := ⟨fun k ↦ ofComplex (z k), hmem⟩
  refine ⟨xlim, Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
  have hhead_tend : Tendsto (fun p ↦ ∑ i ∈ Finset.range m, ‖(u p i).toComplex - z i‖)
      atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∑ _ ∈ Finset.range m, 0 := by simp
    rw [h0]
    exact tendsto_finsetSum (Finset.range m) fun i _ ↦ by
      simpa using ((hz_tendsto i).sub_const (z i)).norm
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1
    (hhead_tend.eventually (gt_mem_nhds (by positivity : 0 < ε / 3)))
  obtain ⟨N₂, hN₂⟩ := hunif_mean (ε / 3) (by positivity)
  refine ⟨max N₁ N₂, fun p hp ↦ ?_⟩
  rw [dist_eq_norm, norm_def, weakVpLogNorm_def]
  have hhead_lt : ∑ i ∈ Finset.range m, ‖((u p - xlim) i).toComplex‖ < ε / 3 := by
    have heq : (∑ i ∈ Finset.range m, ‖((u p - xlim) i).toComplex‖) =
        ∑ i ∈ Finset.range m, ‖(u p i).toComplex - z i‖ :=
      Finset.sum_congr rfl fun i _ ↦ by
        have h : ((u p - xlim) i).toComplex = (u p i).toComplex - z i := by
          rw [sub_apply, toComplex_sub]; rfl
        rw [h]
    rw [heq]
    exact hN₁ p (le_of_max_le_left hp)
  have hsup_le :
      (⨆ n : ℕ, ‖vpMean lam (fun i ↦ seqDiffIter m (fun j ↦ ((u p - xlim) j).toComplex) i) n‖) ≤
        ε / 3 := by
    refine ciSup_le fun n ↦ ?_
    have hsub : vpMean lam (fun i ↦ seqDiffIter m (fun j ↦ ((u p - xlim) j).toComplex) i) n =
        vpMean lam (seqDiffIter m fun j ↦ (u p j).toComplex) n -
          vpMean lam (seqDiffIter m z) n := by
      have hf : (fun j ↦ ((u p - xlim) j).toComplex) =
          (fun j ↦ (u p j).toComplex) - z := by
        ext j; rw [sub_apply, toComplex_sub]; rfl
      rw [hf, seqDiffIter_sub, vpMean_sub]
    rw [hsub]
    exact hN₂ p (le_of_max_le_right hp) n
  exact (add_lt_add_of_lt_of_le hhead_lt hsup_le).trans (by linarith)

end Normed
end GeomVpSpace

/-! ### Bundled Strong `[V, λ]_G(Δ_G^m)` Banach Space -/

/-- Bundled structure for `[V, λ]_G(Δ_G^m)` over `ℂ(G)`. -/
structure GeomStrongVpSpace (lam : ℕ → ℝ) (m : ℕ) where
  /-- Underlying sequence in `ℂ(G)`. -/
  toSeq : ℕ → GeometricComplex
  /-- Membership in `[V, λ]_G(Δ_G^m)`. -/
  memGeomStrongVp : MemGeomStrongVp lam m toSeq

namespace GeomStrongVpSpace

section Basic

variable {lam : ℕ → ℝ} {m : ℕ}

instance : CoeFun (GeomStrongVpSpace lam m) (fun _ ↦ ℕ → GeometricComplex) where
  coe x := x.toSeq

/-- Extensionality of elements in `GeomStrongVpSpace lam m`. -/
@[ext]
theorem ext {x y : GeomStrongVpSpace lam m} (h : ∀ k, x k = y k) : x = y := by
  cases x; cases y; congr; exact funext h

instance : Zero (GeomStrongVpSpace lam m) := ⟨⟨0, MemGeomStrongVp.zero lam m⟩⟩
instance : Neg (GeomStrongVpSpace lam m) := ⟨fun x ↦ ⟨-x.toSeq, by
  have h : -x.toSeq = (-1 : GeometricComplex) • x.toSeq := by ext k; simp
  rw [h]; exact x.memGeomStrongVp.smul lam m (-1)⟩⟩
instance : SMul GeometricComplex (GeomStrongVpSpace lam m) :=
  ⟨fun c x ↦ ⟨c • x.toSeq, x.memGeomStrongVp.smul lam m c⟩⟩

@[simp, grind =] theorem zero_apply (k : ℕ) : (0 : GeomStrongVpSpace lam m) k = 0 := rfl
@[simp, grind =] theorem neg_apply (x : GeomStrongVpSpace lam m) (k : ℕ) : (-x) k = -x k := rfl
@[simp, grind =]
theorem smul_apply (c : GeometricComplex) (x : GeomStrongVpSpace lam m) (k : ℕ) :
    (c • x) k = c • x k := rfl

@[simp, grind =] theorem toSeq_zero : (0 : GeomStrongVpSpace lam m).toSeq = 0 := rfl
@[simp, grind =] theorem toSeq_neg (x : GeomStrongVpSpace lam m) : (-x).toSeq = -x.toSeq := rfl
@[simp, grind =]
theorem toSeq_smul (c : GeometricComplex) (x : GeomStrongVpSpace lam m) :
    (c • x).toSeq = c • x.toSeq := rfl

theorem strongLogNorm_smul (c : GeometricComplex) (x : GeomStrongVpSpace lam m) :
    strongVpLogNorm lam m (c • x).toSeq = ‖c‖ * strongVpLogNorm lam m x.toSeq := by
  rw [strongVpLogNorm_def, strongVpLogNorm_def]
  have hhead : ∑ i ∈ Finset.range m, ‖((c • x) i).toComplex‖ =
      ‖c.toComplex‖ * ∑ i ∈ Finset.range m, ‖(x i).toComplex‖ := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ norm_mul c.toComplex (x i).toComplex
  have hsup :
      (⨆ n : ℕ, vpAbsMean lam (fun i ↦ seqDiffIter m (fun j ↦ ((c • x) j).toComplex) i) n) =
        ‖c.toComplex‖ *
          ⨆ n : ℕ, vpAbsMean lam (fun i ↦ seqDiffIter m (fun j ↦ (x j).toComplex) i) n := by
    have hfun : ∀ n,
        vpAbsMean lam (fun i ↦ seqDiffIter m (fun j ↦ ((c • x) j).toComplex) i) n =
          ‖c.toComplex‖ *
            vpAbsMean lam (fun i ↦ seqDiffIter m (fun j ↦ (x j).toComplex) i) n := by
      intro n
      have heq : (fun j ↦ ((c • x) j).toComplex) = c.toComplex • fun j ↦ (x j).toComplex := rfl
      rw [heq]
      have h1 : (fun i ↦ seqDiffIter m (c.toComplex • fun j ↦ (x j).toComplex) i) =
          c.toComplex • fun i ↦ seqDiffIter m (fun j ↦ (x j).toComplex) i :=
        seqDiffIter_smul m _ _
      rw [h1, vpAbsMean_smul]
    simp_rw [hfun, Real.mul_iSup_of_nonneg (norm_nonneg c.toComplex)]
  rw [hhead, hsup, norm_eq_norm_toComplex]
  ring

/-- Additive norm function on `GeomStrongVpSpace lam m`. -/
@[expose] def normVal (x : GeomStrongVpSpace lam m) : ℝ :=
  strongVpLogNorm lam m x.toSeq

theorem normVal_def (x : GeomStrongVpSpace lam m) : normVal x = strongVpLogNorm lam m x.toSeq := rfl

/-- Geometric `ℝ(G)`-valued norm $\|x\|_{\Delta_G}^G = \exp(\|x\|)$ on `[V, λ]_G(Δ_G^m)`. -/
@[expose] def geomNorm (x : GeomStrongVpSpace lam m) : GeometricReal :=
  GeometricReal.ofReal (strongVpLogNorm lam m x.toSeq)

theorem geomNorm_def (x : GeomStrongVpSpace lam m) :
    geomNorm x = GeometricReal.ofReal (strongVpLogNorm lam m x.toSeq) := rfl

/-- Property (i) of the geometric norm on `[V, λ]_G(Δ_G^m)`: `1 ≤ (geomNorm x).val`. -/
theorem one_le_val_geomNorm (hlam : ∀ n, 0 ≤ lam n) (x : GeomStrongVpSpace lam m) :
    1 ≤ (geomNorm x).val := by
  rw [geomNorm_def, GeometricReal.val_ofReal, strongVpLogNorm_def]
  exact Real.one_le_exp <| add_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    (Real.iSup_nonneg fun n ↦ vpAbsMean_nonneg (hlam n) _)

end Basic

section Normed

variable {lam : ℕ → ℝ} [hlam : Fact (IsValleePoussinWeight lam)] {m : ℕ}

instance : Add (GeomStrongVpSpace lam m) :=
  ⟨fun x y ↦ ⟨x.toSeq + y.toSeq, x.memGeomStrongVp.add lam m hlam.out.nonneg y.memGeomStrongVp⟩⟩

instance : Sub (GeomStrongVpSpace lam m) := ⟨fun x y ↦ x + (-y)⟩

@[simp, grind =]
theorem add_apply (x y : GeomStrongVpSpace lam m) (k : ℕ) : (x + y) k = x k + y k := rfl

@[simp, grind =]
theorem sub_apply (x y : GeomStrongVpSpace lam m) (k : ℕ) : (x - y) k = x k - y k :=
  (sub_eq_add_neg (x k) (y k)).symm

@[simp, grind =]
theorem toSeq_add (x y : GeomStrongVpSpace lam m) : (x + y).toSeq = x.toSeq + y.toSeq := rfl

@[simp, grind =]
theorem toSeq_sub (x y : GeomStrongVpSpace lam m) : (x - y).toSeq = x.toSeq - y.toSeq := by
  ext k; simp [sub_eq_add_neg]

instance : AddCommGroup (GeomStrongVpSpace lam m) where
  add_assoc a b c := GeomStrongVpSpace.ext fun k ↦ add_assoc (a k) (b k) (c k)
  zero_add a := GeomStrongVpSpace.ext fun k ↦ zero_add (a k)
  add_zero a := GeomStrongVpSpace.ext fun k ↦ add_zero (a k)
  neg_add_cancel a := GeomStrongVpSpace.ext fun k ↦ neg_add_cancel (a k)
  add_comm a b := GeomStrongVpSpace.ext fun k ↦ add_comm (a k) (b k)
  sub_eq_add_neg _ _ := rfl
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : Module GeometricComplex (GeomStrongVpSpace lam m) where
  one_smul x := GeomStrongVpSpace.ext fun k ↦ by simp
  mul_smul a b x := GeomStrongVpSpace.ext fun k ↦ mul_smul a b (x k)
  smul_zero a := GeomStrongVpSpace.ext fun _ ↦ smul_zero a
  smul_add a x y := GeomStrongVpSpace.ext fun k ↦ smul_add a (x k) (y k)
  add_smul a b x := GeomStrongVpSpace.ext fun k ↦ add_smul a b (x k)
  zero_smul x := GeomStrongVpSpace.ext fun k ↦ by simp

theorem strongLogNorm_add_le (x y : GeomStrongVpSpace lam m) :
    strongVpLogNorm lam m (x + y).toSeq ≤
      strongVpLogNorm lam m x.toSeq + strongVpLogNorm lam m y.toSeq := by
  have hbddx := bddAbove_vpAbsMean_of_memGeomStrongVp hlam.out x.memGeomStrongVp
  have hbddy := bddAbove_vpAbsMean_of_memGeomStrongVp hlam.out y.memGeomStrongVp
  have hhead :
      ∑ i ∈ Finset.range m, ‖((x + y) i).toComplex‖ ≤
        (∑ i ∈ Finset.range m, ‖(x i).toComplex‖) + ∑ i ∈ Finset.range m, ‖(y i).toComplex‖ := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦ norm_add_le (x i).toComplex (y i).toComplex
  have hsup :
      (⨆ n : ℕ, vpAbsMean lam (fun i ↦ seqDiffIter m (fun j ↦ ((x + y) j).toComplex) i) n) ≤
        (⨆ n : ℕ, vpAbsMean lam (fun i ↦ seqDiffIter m (fun j ↦ (x j).toComplex) i) n) +
          ⨆ n : ℕ, vpAbsMean lam (fun i ↦ seqDiffIter m (fun j ↦ (y j).toComplex) i) n := by
    refine ciSup_le fun n ↦ ?_
    have heq : (fun j ↦ ((x + y) j).toComplex) =
        (fun j ↦ (x j).toComplex) + (fun j ↦ (y j).toComplex) := rfl
    rw [heq]
    have h1 : (fun i ↦ seqDiffIter m ((fun j ↦ (x j).toComplex) + fun j ↦ (y j).toComplex) i) =
        (fun i ↦ seqDiffIter m (fun j ↦ (x j).toComplex) i) +
          fun i ↦ seqDiffIter m (fun j ↦ (y j).toComplex) i := seqDiffIter_add m _ _
    rw [h1]
    exact (vpAbsMean_add_le (hlam.out.nonneg n) _ _).trans
      (add_le_add (le_ciSup hbddx n) (le_ciSup hbddy n))
  rw [strongVpLogNorm_def, strongVpLogNorm_def, strongVpLogNorm_def]
  linarith

theorem strongLogNorm_eq_zero {x : GeomStrongVpSpace lam m}
    (hx : strongVpLogNorm lam m x.toSeq = 0) : x = 0 := by
  have hbddx := bddAbove_vpAbsMean_of_memGeomStrongVp hlam.out x.memGeomStrongVp
  have h1_nonneg : 0 ≤ ∑ i ∈ Finset.range m, ‖(x i).toComplex‖ :=
    Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have h2_nonneg :
      0 ≤ ⨆ n : ℕ, vpAbsMean lam (fun i ↦ seqDiffIter m (fun j ↦ (x j).toComplex) i) n :=
    Real.iSup_nonneg fun n ↦ vpAbsMean_nonneg (hlam.out.nonneg n) _
  rw [strongVpLogNorm_def] at hx
  have hsum0 : ∑ i ∈ Finset.range m, ‖(x i).toComplex‖ = 0 := by linarith
  have hsup0 :
      (⨆ n : ℕ, vpAbsMean lam (fun i ↦ seqDiffIter m (fun j ↦ (x j).toComplex) i) n) = 0 := by
    linarith
  have hmean0 : ∀ n, ‖vpMean lam (seqDiffIter m fun j ↦ (x j).toComplex) n‖ ≤ 0 := fun n ↦
    (norm_vpMean_le_vpAbsMean (hlam.out.nonneg n) _).trans ((le_ciSup hbddx n).trans hsup0.le)
  have hz : ∀ k, (x k).toComplex = 0 := fun k ↦ by
    have hk := norm_coord_le_seqCoordConst hlam.out m le_rfl hsum0.le hmean0 k
    rw [mul_zero] at hk
    exact norm_eq_zero.1 (le_antisymm hk (norm_nonneg _))
  exact GeomStrongVpSpace.ext fun k ↦ toComplex_injective (hz k)

instance : NormedAddCommGroup (GeomStrongVpSpace lam m) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := normVal
      map_zero' := by
        simpa [normVal] using
          strongLogNorm_smul (0 : GeometricComplex) (0 : GeomStrongVpSpace lam m)
      neg' := fun x ↦ by
        have h : (-x : GeomStrongVpSpace lam m) = (-1 : GeometricComplex) • x :=
          GeomStrongVpSpace.ext fun k ↦ toComplex_injective (by simp)
        rw [normVal_def, h, strongLogNorm_smul]
        have hn : ‖(-1 : GeometricComplex)‖ = 1 := by simp
        rw [hn, one_mul, ← normVal_def]
      add_le' := fun x y ↦ strongLogNorm_add_le x y
      eq_zero_of_map_eq_zero' := fun x hx ↦ strongLogNorm_eq_zero hx }

instance : NormedSpace GeometricComplex (GeomStrongVpSpace lam m) where
  norm_smul_le c x := show normVal (c • x) ≤ ‖c‖ * normVal x from (strongLogNorm_smul c x).le

@[simp, grind =]
theorem norm_def (x : GeomStrongVpSpace lam m) : ‖x‖ = strongVpLogNorm lam m x.toSeq := rfl

theorem val_geomNorm_eq_one_iff {x : GeomStrongVpSpace lam m} :
    (geomNorm x).val = 1 ↔ x = 0 := by
  rw [geomNorm_def, GeometricReal.val_ofReal, Real.exp_eq_one_iff, ← norm_def, norm_eq_zero]

theorem geomNorm_smul (c : GeometricComplex) (x : GeomStrongVpSpace lam m) :
    geomNorm (c • x) = gnorm c * geomNorm x := by
  have hns : ‖c • x‖ = ‖c‖ * ‖x‖ := norm_smul c x
  apply GeometricReal.toReal_injective
  rw [geomNorm_def, geomNorm_def, GeometricReal.toReal_ofReal, GeometricReal.toReal_mul,
    toReal_gnorm, GeometricReal.toReal_ofReal, ← norm_eq_norm_toComplex, ← norm_def, ← norm_def,
    hns]

theorem geomNorm_add_le (x y : GeomStrongVpSpace lam m) :
    geomNorm (x + y) ≤ geomNorm x + geomNorm y := by
  have htri : ‖x + y‖ ≤ ‖x‖ + ‖y‖ := norm_add_le x y
  rw [← GeometricReal.toReal_le_toReal, geomNorm_def, geomNorm_def, geomNorm_def,
    GeometricReal.toReal_ofReal, GeometricReal.toReal_add, GeometricReal.toReal_ofReal,
    GeometricReal.toReal_ofReal]
  exact htri

theorem vpAbsMean_le_norm (n : ℕ) (x : GeomStrongVpSpace lam m) :
    vpAbsMean lam (fun i ↦ seqDiffIter m (fun j ↦ (x j).toComplex) i) n ≤ ‖x‖ := by
  have hbdd := bddAbove_vpAbsMean_of_memGeomStrongVp hlam.out x.memGeomStrongVp
  have h1 : 0 ≤ ∑ j ∈ Finset.range m, ‖(x j).toComplex‖ :=
    Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have h2 := le_ciSup hbdd n
  rw [norm_def, strongVpLogNorm_def]
  linarith

/-- Completeness of `[V, λ]_G(Δ_G^m)` (`CompleteSpace`). -/
instance : CompleteSpace (GeomStrongVpSpace lam m) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hcoord_cauchy : ∀ k : ℕ, CauchySeq fun p ↦ (u p k).toComplex := by
    intro k
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    set C := seqCoordConst lam m k + 1
    have hCpos : 0 < C := by linarith [seqCoordConst_nonneg hlam.out m k]
    obtain ⟨N, hN⟩ := hu (ε / C) (div_pos hε hCpos)
    refine ⟨N, fun p hp q hq ↦ ?_⟩
    have hpq : ‖u p - u q‖ < ε / C := by rw [← dist_eq_norm]; exact hN p hp q hq
    have hhead : ∑ i ∈ Finset.range m, ‖((u p - u q) i).toComplex‖ ≤ ‖u p - u q‖ := by
      have hsup0 : 0 ≤ ⨆ n : ℕ,
          vpAbsMean lam (fun i ↦ seqDiffIter m (fun j ↦ ((u p - u q) j).toComplex) i) n :=
        Real.iSup_nonneg fun n ↦ vpAbsMean_nonneg (hlam.out.nonneg n) _
      rw [norm_def, strongVpLogNorm_def]
      linarith
    have hmean : ∀ n, ‖vpMean lam (seqDiffIter m fun j ↦ ((u p - u q) j).toComplex) n‖ ≤
        ‖u p - u q‖ := fun n ↦
      (norm_vpMean_le_vpAbsMean (hlam.out.nonneg n) _).trans (vpAbsMean_le_norm n (u p - u q))
    have hcoord := norm_coord_le_seqCoordConst hlam.out m (norm_nonneg _) hhead hmean k
    rw [dist_eq_norm, ← toComplex_sub, ← sub_apply]
    calc
      ‖((u p - u q) k).toComplex‖ ≤ seqCoordConst lam m k * ‖u p - u q‖ := hcoord
      _ ≤ C * ‖u p - u q‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        linarith
      _ < C * (ε / C) := mul_lt_mul_of_pos_left hpq hCpos
      _ = ε := mul_div_cancel₀ ε hCpos.ne'
  choose z hz_tendsto using fun k ↦ cauchySeq_tendsto_of_complete (hcoord_cauchy k)
  have hdiff_tendsto : ∀ i : ℕ,
      Tendsto (fun p ↦ seqDiffIter m (fun j ↦ (u p j).toComplex) i) atTop
        (𝓝 (seqDiffIter m z i)) := by
    intro i
    simp only [seqDiffIter_eq_sum_choose]
    exact tendsto_finsetSum _ fun ν _ ↦ (hz_tendsto (i + ν)).const_smul _
  have hunif_abs : ∀ ε > 0, ∃ N : ℕ, ∀ p ≥ N, ∀ n : ℕ,
      vpAbsMean lam (fun i ↦ seqDiffIter m (fun j ↦ (u p j).toComplex) i - seqDiffIter m z i) n ≤
        ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hu ε hε
    refine ⟨N, fun p hp n ↦ ?_⟩
    have hlim : Tendsto
        (fun q ↦ vpAbsMean lam
          (fun i ↦ seqDiffIter m (fun j ↦ (u p j).toComplex) i -
            seqDiffIter m (fun j ↦ (u q j).toComplex) i) n)
        atTop
        (𝓝 (vpAbsMean lam
          (fun i ↦ seqDiffIter m (fun j ↦ (u p j).toComplex) i - seqDiffIter m z i) n)) :=
      tendsto_vpAbsMean_of_pointwise lam n fun j _ ↦ tendsto_const_nhds.sub (hdiff_tendsto j)
    refine le_of_tendsto hlim (eventually_atTop.2 ⟨N, fun q hq ↦ ?_⟩)
    have hsub : (fun i ↦ seqDiffIter m (fun j ↦ (u p j).toComplex) i -
        seqDiffIter m (fun j ↦ (u q j).toComplex) i) =
        fun i ↦ seqDiffIter m (fun j ↦ ((u p - u q) j).toComplex) i := by
      have hf : (fun j ↦ ((u p - u q) j).toComplex) =
          (fun j ↦ (u p j).toComplex) - fun j ↦ (u q j).toComplex := by ext j; simp
      rw [hf, seqDiffIter_sub]; rfl
    rw [hsub]
    have hpq : ‖u p - u q‖ ≤ ε := by rw [← dist_eq_norm]; exact (hN p hp q hq).le
    exact (vpAbsMean_le_norm n (u p - u q)).trans hpq
  choose L hL using fun p ↦ (u p).memGeomStrongVp
  have hL_zero : ∀ p, Tendsto
      (vpAbsMean lam fun i ↦ seqDiffIter m (fun j ↦ (u p j).toComplex) i - (L p).toComplex)
      atTop (𝓝 0) :=
    fun p ↦ (memVpZero_iff _ _).1 (geomStrongVpTendsto_iff.1 (hL p))
  have hL_cauchy : CauchySeq fun p ↦ (L p).toComplex := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hu (ε / 4) (by positivity)
    refine ⟨N, fun p hp q hq ↦ ?_⟩
    have hpq : ‖u p - u q‖ < ε / 4 := by rw [← dist_eq_norm]; exact hN p hp q hq
    have hlim_const := tendsto_vpAbsMean_const hlam.out ((L p - L q).toComplex)
    have hlim_rhs : Tendsto (fun n ↦
        vpAbsMean lam (fun i ↦ seqDiffIter m (fun j ↦ (u p j).toComplex) i - (L p).toComplex) n +
          ‖u p - u q‖ +
          vpAbsMean lam (fun i ↦ seqDiffIter m (fun j ↦ (u q j).toComplex) i - (L q).toComplex) n)
        atTop (𝓝 (0 + ‖u p - u q‖ + 0)) :=
      Filter.Tendsto.add (Filter.Tendsto.add (hL_zero p) tendsto_const_nhds) (hL_zero q)
    have hle_lim : ‖(L p - L q).toComplex‖ ≤ 0 + ‖u p - u q‖ + 0 := by
      refine le_of_tendsto_of_tendsto hlim_const hlim_rhs (eventually_atTop.2 ⟨0, fun n _ ↦ ?_⟩)
      have hdecomp : (fun _ : ℕ ↦ (L p - L q).toComplex) =
          (-(fun i ↦ seqDiffIter m (fun j ↦ (u p j).toComplex) i - (L p).toComplex) +
            fun i ↦ seqDiffIter m (fun j ↦ ((u p - u q) j).toComplex) i) +
            fun i ↦ seqDiffIter m (fun j ↦ (u q j).toComplex) i - (L q).toComplex := by
        ext i
        have hf : (fun j ↦ ((u p - u q) j).toComplex) =
            (fun j ↦ (u p j).toComplex) - fun j ↦ (u q j).toComplex := by ext j; simp
        have hdiff_sub : seqDiffIter m (fun j ↦ ((u p - u q) j).toComplex) i =
            seqDiffIter m (fun j ↦ (u p j).toComplex) i -
              seqDiffIter m (fun j ↦ (u q j).toComplex) i := by
          rw [hf, seqDiffIter_sub]; rfl
        simp only [Pi.add_apply, Pi.neg_apply, hdiff_sub, toComplex_sub]
        ring
      calc
        vpAbsMean lam (fun _ ↦ (L p - L q).toComplex) n
          ≤ vpAbsMean lam
              (-(fun i ↦ seqDiffIter m (fun j ↦ (u p j).toComplex) i - (L p).toComplex) +
                fun i ↦ seqDiffIter m (fun j ↦ ((u p - u q) j).toComplex) i) n +
              vpAbsMean lam
                (fun i ↦ seqDiffIter m (fun j ↦ (u q j).toComplex) i - (L q).toComplex) n := by
            conv_lhs => rw [hdecomp]
            exact vpAbsMean_add_le (hlam.out.nonneg n) _ _
        _ ≤ vpAbsMean lam
              (fun i ↦ seqDiffIter m (fun j ↦ (u p j).toComplex) i - (L p).toComplex) n +
            vpAbsMean lam (fun i ↦ seqDiffIter m (fun j ↦ ((u p - u q) j).toComplex) i) n +
            vpAbsMean lam
              (fun i ↦ seqDiffIter m (fun j ↦ (u q j).toComplex) i - (L q).toComplex) n := by
            have hneg := vpAbsMean_add_le (hlam.out.nonneg n)
              (-(fun i ↦ seqDiffIter m (fun j ↦ (u p j).toComplex) i - (L p).toComplex))
              (fun i ↦ seqDiffIter m (fun j ↦ ((u p - u q) j).toComplex) i)
            rw [vpAbsMean_neg] at hneg
            linarith
        _ ≤ _ := by linarith [vpAbsMean_le_norm n (u p - u q)]
    rw [dist_eq_norm, ← toComplex_sub]
    linarith
  obtain ⟨Llim, hL_tendsto⟩ := cauchySeq_tendsto_of_complete hL_cauchy
  have hmem : MemGeomStrongVp lam m (fun k ↦ ofComplex (z k)) := by
    refine ⟨ofComplex Llim, geomStrongVpTendsto_iff.2 ?_⟩
    rw [memVpZero_iff]
    have hfun_z : (fun j ↦ (ofComplex (z j)).toComplex) = z := rfl
    have hL_eq : (ofComplex Llim).toComplex = Llim := rfl
    rw [hfun_z, hL_eq, Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := hunif_abs (ε / 4) (by positivity)
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.1
      (Metric.tendsto_nhds.1 hL_tendsto (ε / 4) (by positivity))
    let P := max N₁ N₂
    obtain ⟨K, hK⟩ := eventually_atTop.1
      (Metric.tendsto_nhds.1 (hL_zero P) (ε / 4) (by positivity))
    refine ⟨K, fun n hn ↦ ?_⟩
    have h1 : vpAbsMean lam
        (fun i ↦ seqDiffIter m z i - seqDiffIter m (fun j ↦ (u P j).toComplex) i) n ≤ ε / 4 := by
      have hneg : (fun i ↦ seqDiffIter m z i - seqDiffIter m (fun j ↦ (u P j).toComplex) i) =
          -(fun i ↦ seqDiffIter m (fun j ↦ (u P j).toComplex) i - seqDiffIter m z i) := by
        ext i; simp
      rw [hneg, vpAbsMean_neg]
      exact hN₁ P (le_max_left _ _) n
    have h2 : vpAbsMean lam
        (fun i ↦ seqDiffIter m (fun j ↦ (u P j).toComplex) i - (L P).toComplex) n < ε / 4 := by
      have hk := hK n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (vpAbsMean_nonneg (hlam.out.nonneg n) _)] at hk
      exact hk
    have h3 : vpAbsMean lam (fun _ ↦ (L P).toComplex - Llim) n < ε / 4 := by
      have hLP : ‖(L P).toComplex - Llim‖ < ε / 4 := by
        simpa [dist_eq_norm] using hN₂ P (le_max_right _ _)
      exact (vpAbsMean_const_le (hlam.out.nonneg n) _).trans_lt hLP
    have hdecomp : (fun i ↦ seqDiffIter m z i - Llim) =
        ((fun i ↦ seqDiffIter m z i - seqDiffIter m (fun j ↦ (u P j).toComplex) i) +
          fun i ↦ seqDiffIter m (fun j ↦ (u P j).toComplex) i - (L P).toComplex) +
          fun _ ↦ (L P).toComplex - Llim := by
      ext i; simp only [Pi.add_apply]; ring
    have hsum_le : vpAbsMean lam (fun i ↦ seqDiffIter m z i - Llim) n ≤
        vpAbsMean lam (fun i ↦ seqDiffIter m z i - seqDiffIter m (fun j ↦ (u P j).toComplex) i) n +
          vpAbsMean lam (fun i ↦ seqDiffIter m (fun j ↦ (u P j).toComplex) i - (L P).toComplex) n +
          vpAbsMean lam (fun _ ↦ (L P).toComplex - Llim) n := by
      have t1 : vpAbsMean lam (fun i ↦ seqDiffIter m z i - Llim) n ≤
          vpAbsMean lam
            ((fun i ↦ seqDiffIter m z i - seqDiffIter m (fun j ↦ (u P j).toComplex) i) +
              fun i ↦ seqDiffIter m (fun j ↦ (u P j).toComplex) i - (L P).toComplex) n +
            vpAbsMean lam (fun _ ↦ (L P).toComplex - Llim) n := by
        conv_lhs => rw [hdecomp]
        exact vpAbsMean_add_le (hlam.out.nonneg n) _ _
      have t2 := vpAbsMean_add_le (hlam.out.nonneg n)
        (fun i ↦ seqDiffIter m z i - seqDiffIter m (fun j ↦ (u P j).toComplex) i)
        (fun i ↦ seqDiffIter m (fun j ↦ (u P j).toComplex) i - (L P).toComplex)
      linarith
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (vpAbsMean_nonneg (hlam.out.nonneg n) _)]
    linarith
  let xlim : GeomStrongVpSpace lam m := ⟨fun k ↦ ofComplex (z k), hmem⟩
  refine ⟨xlim, Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
  have hhead_tend : Tendsto (fun p ↦ ∑ i ∈ Finset.range m, ‖(u p i).toComplex - z i‖)
      atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∑ _ ∈ Finset.range m, 0 := by simp
    rw [h0]
    exact tendsto_finsetSum (Finset.range m) fun i _ ↦ by
      simpa using ((hz_tendsto i).sub_const (z i)).norm
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1
    (hhead_tend.eventually (gt_mem_nhds (by positivity : 0 < ε / 3)))
  obtain ⟨N₂, hN₂⟩ := hunif_abs (ε / 3) (by positivity)
  refine ⟨max N₁ N₂, fun p hp ↦ ?_⟩
  rw [dist_eq_norm, norm_def, strongVpLogNorm_def]
  have hhead_lt : ∑ i ∈ Finset.range m, ‖((u p - xlim) i).toComplex‖ < ε / 3 := by
    have heq : (∑ i ∈ Finset.range m, ‖((u p - xlim) i).toComplex‖) =
        ∑ i ∈ Finset.range m, ‖(u p i).toComplex - z i‖ :=
      Finset.sum_congr rfl fun i _ ↦ by
        have h : ((u p - xlim) i).toComplex = (u p i).toComplex - z i := by
          rw [sub_apply, toComplex_sub]; rfl
        rw [h]
    rw [heq]
    exact hN₁ p (le_of_max_le_left hp)
  have hsup_le :
      (⨆ n : ℕ,
        vpAbsMean lam (fun i ↦ seqDiffIter m (fun j ↦ ((u p - xlim) j).toComplex) i) n) ≤
        ε / 3 := by
    refine ciSup_le fun n ↦ ?_
    have hsub : (fun i ↦ seqDiffIter m (fun j ↦ ((u p - xlim) j).toComplex) i) =
        fun i ↦ seqDiffIter m (fun j ↦ (u p j).toComplex) i - seqDiffIter m z i := by
      have hf : (fun j ↦ ((u p - xlim) j).toComplex) =
          (fun j ↦ (u p j).toComplex) - z := by
        ext j; rw [sub_apply, toComplex_sub]; rfl
      rw [hf, seqDiffIter_sub]; rfl
    rw [hsub]
    exact hN₂ p (le_of_max_le_right hp) n
  exact (add_lt_add_of_lt_of_le hhead_lt hsup_le).trans (by linarith)

end Normed
end GeomStrongVpSpace

/-! ### Bundled Cesàro Difference Spaces `(C, 1)_G(Δ_G^m)` and `[C, 1]_G(Δ_G^m)` -/

/-- Bundled Banach space `(C, 1)_G(Δ_G^m) = GeomVpSpace cesaroWeight m`. -/
abbrev GeomCesaroSpace (m : ℕ) : Type :=
  GeomVpSpace cesaroWeight m

/-- Bundled Banach space `[C, 1]_G(Δ_G^m) = GeomStrongVpSpace cesaroWeight m`. -/
abbrev GeomStrongCesaroSpace (m : ℕ) : Type :=
  GeomStrongVpSpace cesaroWeight m

end Papers.arxiv_2211_00284
