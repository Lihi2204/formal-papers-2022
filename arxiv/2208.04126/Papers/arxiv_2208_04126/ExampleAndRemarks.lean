module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lai Jiang, Huo-Jun Ruan, "Box dimension of
   generalized affine fractal interpolation functions", arXiv:2208.04126,
   https://arxiv.org/abs/2208.04126, DOI: https://doi.org/10.4171/jfg/136. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_04126.LowerAndFormula
public import Papers.arxiv_2208_04126.Normalization
public import Papers.arxiv_2208_04126.SumFunction

import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Sample-Point Vertical Scaling Matrices, Example 5.1, and Section 5 Conjectures

Formalizes Section 5 of Jiang and Ruan (`arXiv:2208.04126`, lines 1328–1475) under standard Lean
axioms:
1. Approximation bounds for sample-point vertical scaling matrices $T_k$ (`sampleScalingMatrix`,
   lines 1430–1450): entrywise sandwiching $M'_k \le T_k \le M_k$, Perron root ordering
   $\rho(M'_k) \le \rho(T_k) \le \rho(M_k)$, the gap estimate
   $0 \le \rho(M_k) - \rho(M'_k) < C \lambda_S N^{-k}$ where
   $C = (\inf_{x \in [0, 1]} S(x))^{-1}$, and the spectral radius approximation
   $\lvert \rho_S - \rho(T_k) \rvert \le \rho(M_k) - \rho(M'_k) < C \lambda_S N^{-k}$.
2. Iterated functional recursion and series representation (, lines 1355–1368)
   along address sequences $\{i_n\}_{n=1}^\infty$.
3. Example  (lines 1337–1420): $N = 3$, nodes $x_i = i / 3$, values
   $(y_0, y_1, y_2, y_3) = (0, 1, 1, 0)$, piecewise quadratic/linear scaling function $S$,
   uniform bound $\lvert f(x) \rvert \le 9 / 2$, exact sum function
   $\gamma(x) = x^2 / 9 - x / 9 + 5 / 3$, extrema $\gamma_* = 59 / 36$ and
   $\gamma^* = 5 / 3$, Lipschitz constant $1 / 9$, level-$1$ oscillation bound $O_1(f, I) \ge 2$,
   exact box dimension $\dim_B \Gamma f = 1 + \frac{\log \rho_S}{\log 3}$, and explicit $3 \times 3$
   matrices $M_1$ and $M'_1$.
4. Open conjectures and question from Section 5.2 (lines 1463–1474) formalized purely as `Prop`
   definitions (`Conjecture5_1`, `Conjecture5_2`, `Question5_1`).

## Main declarations

- `Papers.arxiv_2208_04126.lowerScalingMatrix_le_sampleScalingMatrix`,
  `Papers.arxiv_2208_04126.sampleScalingMatrix_le_upperScalingMatrix`,
  `Papers.arxiv_2208_04126.perronRoot_lowerScalingMatrix_le_perronRoot_sampleScalingMatrix`,
  `Papers.arxiv_2208_04126.perronRoot_sampleScalingMatrix_le_perronRoot_upperScalingMatrix`,
  `Papers.arxiv_2208_04126.perronRoot_upperScalingMatrix_sub_lowerScalingMatrix_nonneg`,
  `Papers.arxiv_2208_04126.perronRoot_upperScalingMatrix_sub_lowerScalingMatrix_lt`,
  `Papers.arxiv_2208_04126.abs_verticalSpectralRadius_sub_perronRoot_sampleScalingMatrix_le`,
  `Papers.arxiv_2208_04126.abs_verticalSpectralRadius_sub_perronRoot_sampleScalingMatrix_lt`.
- `Papers.arxiv_2208_04126.iterInvOrbit`, `Papers.arxiv_2208_04126.exists_address_seq`,
  `Papers.arxiv_2208_04126.isGeneralizedAffineFIF_partial_sum_eq`,
  `Papers.arxiv_2208_04126.hasSum_isGeneralizedAffineFIF_of_address`.
- `Papers.arxiv_2208_04126.exampleN`, `Papers.arxiv_2208_04126.exampleNodes`,
  `Papers.arxiv_2208_04126.exampleValues`, `Papers.arxiv_2208_04126.exampleS`,
  `Papers.arxiv_2208_04126.isLipschitzOnIcc_exampleS`,
  `Papers.arxiv_2208_04126.isPositiveOnIcc_exampleS`,
  `Papers.arxiv_2208_04126.isVerticallyContractiveOnIcc_exampleS`,
  `Papers.arxiv_2208_04126.exampleFIF`,
  `Papers.arxiv_2208_04126.isGeneralizedAffineFIF_exampleFIF`,
  `Papers.arxiv_2208_04126.abs_exampleFIF_le`,
  `Papers.arxiv_2208_04126.sumFunction_exampleS_eq`,
  `Papers.arxiv_2208_04126.sumFunctionInf_exampleS`,
  `Papers.arxiv_2208_04126.sumFunctionSup_exampleS`,
  `Papers.arxiv_2208_04126.isLipschitzOnIcc_sumFunction_exampleS`,
  `Papers.arxiv_2208_04126.levelOscillation_exampleFIF_one_ge`,
  `Papers.arxiv_2208_04126.coordBoxDim_graphOn_exampleFIF`,
  `Papers.arxiv_2208_04126.upperScalingMatrix_exampleS_one`,
  `Papers.arxiv_2208_04126.lowerScalingMatrix_exampleS_one`.
- `Papers.arxiv_2208_04126.Conjecture5_1`, `Papers.arxiv_2208_04126.Conjecture5_2`,
  `Papers.arxiv_2208_04126.Question5_1`.

## Source correspondence

- `FIF-JR.tex` (Section 5, lines 1328–1475):
  Example , Remark on sample-point
  matrices $T_k$ (lines 1430–1450), and Section 5.2 conjectures and question (lines 1463–1474).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_04126

open Filter Set
open scoped Matrix Topology

/-! ### Sample-Point Vertical Scaling Matrices (Section 5.1 Remark, lines 1430–1450) -/

section SampleScalingMatrices

/-- Nonnegativity of the sample-point vertical scaling matrix $T_k$. -/
theorem sampleScalingMatrix_nonneg (S : ℝ → ℝ) (N k : ℕ) (pt : Fin N → Fin (N ^ k) → ℝ)
    (r j : Fin (N ^ k)) : 0 ≤ sampleScalingMatrix S N k pt r j := by
  rw [sampleScalingMatrix_def, Matrix.of_apply]
  split_ifs
  · exact abs_nonneg _
  · exact le_rfl

/-- Entrywise lower bound $M'_k \le T_k$ for any sample points $x_{i,j}^k \in I_{i,j}^k$. -/
theorem lowerScalingMatrix_le_sampleScalingMatrix {S : ℝ → ℝ} {N : ℕ} (k : ℕ)
    (pt : Fin N → Fin (N ^ k) → ℝ) (hpt : ∀ i j, pt i j ∈ dyadicSubinterval N k i j)
    (r j : Fin (N ^ k)) :
    lowerScalingMatrix S N k r j ≤ sampleScalingMatrix S N k pt r j := by
  rw [lowerScalingMatrix_def, sampleScalingMatrix_def, Matrix.of_apply, Matrix.of_apply]
  split_ifs with h
  · exact lowerScaleBound_le_abs S N k _ j (hpt _ j)
  · exact le_rfl

/-- Entrywise upper bound $T_k \le M_k$ for any sample points $x_{i,j}^k \in I_{i,j}^k$. -/
theorem sampleScalingMatrix_le_upperScalingMatrix {S : ℝ → ℝ} {N : ℕ} (hN : 1 ≤ N)
    (hS : ContinuousOn S (Icc 0 1)) (k : ℕ) (pt : Fin N → Fin (N ^ k) → ℝ)
    (hpt : ∀ i j, pt i j ∈ dyadicSubinterval N k i j) (r j : Fin (N ^ k)) :
    sampleScalingMatrix S N k pt r j ≤ upperScalingMatrix S N k r j := by
  rw [sampleScalingMatrix_def, upperScalingMatrix_def, Matrix.of_apply, Matrix.of_apply]
  split_ifs with h
  · exact abs_le_upperScaleBound hN hS k _ j (hpt _ j)
  · exact le_rfl

/-- Perron root lower bound $\rho(M'_k) \le \rho(T_k)$ for any sample points
$x_{i,j}^k \in I_{i,j}^k$. -/
theorem perronRoot_lowerScalingMatrix_le_perronRoot_sampleScalingMatrix {S : ℝ → ℝ} {N : ℕ}
    (k : ℕ) (pt : Fin N → Fin (N ^ k) → ℝ)
    (hpt : ∀ i j, pt i j ∈ dyadicSubinterval N k i j) :
    Matrix.perronRoot (lowerScalingMatrix S N k) ≤
      Matrix.perronRoot (sampleScalingMatrix S N k pt) :=
  perronRoot_mono (lowerScalingMatrix_nonneg S N k)
    (lowerScalingMatrix_le_sampleScalingMatrix k pt hpt)

/-- Perron root upper bound $\rho(T_k) \le \rho(M_k)$ for any sample points
$x_{i,j}^k \in I_{i,j}^k$. -/
theorem perronRoot_sampleScalingMatrix_le_perronRoot_upperScalingMatrix {S : ℝ → ℝ} {N : ℕ}
    (hN : 1 ≤ N) (hS : ContinuousOn S (Icc 0 1)) (k : ℕ) (pt : Fin N → Fin (N ^ k) → ℝ)
    (hpt : ∀ i j, pt i j ∈ dyadicSubinterval N k i j) :
    Matrix.perronRoot (sampleScalingMatrix S N k pt) ≤
      Matrix.perronRoot (upperScalingMatrix S N k) :=
  perronRoot_mono (sampleScalingMatrix_nonneg S N k pt)
    (sampleScalingMatrix_le_upperScalingMatrix hN hS k pt hpt)

private lemma perronRoot_upperScalingMatrix_lt_nat {S : ℝ → ℝ} {N k : ℕ} (hN : 1 ≤ N) (hk : 1 ≤ k)
    (hS : ContinuousOn S (Icc 0 1)) (hS_contr : IsVerticallyContractiveOnIcc S 0 1) :
    Matrix.perronRoot (upperScalingMatrix S N k) < (N : ℝ) := by
  have hbound_lt : ∀ (i : Fin N) (j : Fin (N ^ k)), upperScaleBound S N k i j < 1 := by
    intro i j
    obtain ⟨x₀, hx₀, hx₀_max⟩ := (isCompact_abs_image_dyadic hN hS k i j).sSup_mem
      (abs_image_dyadic_nonempty hN k i j)
    rw [upperScaleBound_def, ← hx₀_max]
    exact hS_contr x₀ (dyadicSubinterval_subset_Icc hN k i j hx₀)
  have hcol_lt : ∀ j : Fin (N ^ k), ∑ i : Fin N, upperScaleBound S N k i j < (N : ℝ) := by
    intro j
    have hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
    calc ∑ i : Fin N, upperScaleBound S N k i j
        < ∑ _i : Fin N, (1 : ℝ) := Finset.sum_lt_sum_of_nonempty hne fun i _ ↦ hbound_lt i j
      _ = (N : ℝ) := by simp
  have hsum_lt : upperLevelSum S N k < (N : ℝ) := by
    rw [upperLevelSum_def]
    have _ : Nonempty (Fin (N ^ k)) := ⟨⟨0, pow_pos hN k⟩⟩
    obtain ⟨j₀, _, hj₀⟩ := Finset.exists_max_image Finset.univ
      (fun j : Fin (N ^ k) ↦ ∑ i : Fin N, upperScaleBound S N k i j) Finset.univ_nonempty
    have hne : (Set.range fun j : Fin (N ^ k) ↦ ∑ i : Fin N, upperScaleBound S N k i j).Nonempty :=
      ⟨_, ⟨j₀, rfl⟩⟩
    have hsup_le : sSup (Set.range fun j : Fin (N ^ k) ↦ ∑ i : Fin N, upperScaleBound S N k i j) ≤
        ∑ i : Fin N, upperScaleBound S N k i j₀ := by
      refine csSup_le hne ?_
      rintro _ ⟨j, rfl⟩
      exact hj₀ j (Finset.mem_univ j)
    exact hsup_le.trans_lt (hcol_lt j₀)
  exact (perronRoot_upperScalingMatrix_le_upperLevelSum hN hk).trans_lt hsum_lt

/-- Nonnegativity of the level-$k$ Perron root gap $\rho(M_k) - \rho(M'_k) \ge 0$. -/
theorem perronRoot_upperScalingMatrix_sub_lowerScalingMatrix_nonneg {S : ℝ → ℝ} {N : ℕ}
    (hN : 1 ≤ N) (hS : ContinuousOn S (Icc 0 1)) (k : ℕ) :
    0 ≤ Matrix.perronRoot (upperScalingMatrix S N k) -
      Matrix.perronRoot (lowerScalingMatrix S N k) :=
  sub_nonneg.mpr (perronRoot_mono (lowerScalingMatrix_nonneg S N k)
    (lowerScalingMatrix_le_upperScalingMatrix hN hS k))

/-- Quantitative spectral gap bound (lines 1438–1443): under `(A5)`, `(A6)`, and vertical
contractivity, $\rho(M_k) - \rho(M'_k) < C \lambda_S N^{-k}$ for all $k \ge 1$, where
$C = (\inf_{x \in [0, 1]} S(x))^{-1}$. -/
theorem perronRoot_upperScalingMatrix_sub_lowerScalingMatrix_lt {S : ℝ → ℝ} {N k : ℕ}
    (hN : 2 ≤ N) (hk : 1 ≤ k) {lam : ℝ} (hS : IsLipschitzOnIcc S 0 1 lam)
    (hS_pos : IsPositiveOnIcc S 0 1) (hS_contr : IsVerticallyContractiveOnIcc S 0 1) :
    Matrix.perronRoot (upperScalingMatrix S N k) -
        Matrix.perronRoot (lowerScalingMatrix S N k) <
      (sInf (S '' Icc (0 : ℝ) 1))⁻¹ * lam * (N : ℝ) ^ (-(k : ℤ)) := by
  have hcont := hS.continuousOn
  have hne01 : (Icc (0 : ℝ) 1).Nonempty := nonempty_Icc.mpr zero_le_one
  obtain ⟨x₀, hx₀, hx₀_min⟩ := isCompact_Icc.exists_isMinOn hne01 hcont
  have hsInf_eq : sInf (S '' Icc (0 : ℝ) 1) = S x₀ := by
    refine le_antisymm (csInf_le ⟨S x₀, ?_⟩ ⟨x₀, hx₀, rfl⟩) (le_csInf (hne01.image S) ?_)
    · rintro _ ⟨t, ht, rfl⟩; exact hx₀_min ht
    · rintro _ ⟨t, ht, rfl⟩; exact hx₀_min ht
  rw [hsInf_eq]
  have hm₀_pos : 0 < S x₀ := hS_pos x₀ hx₀
  set C : ℝ := (S x₀)⁻¹
  have hC_pos : 0 < C := inv_pos.mpr hm₀_pos
  have hm₀_le_lower : ∀ (i : Fin N) (j : Fin (N ^ k)),
      S x₀ ≤ lowerScaleBound S N k i j := fun i j ↦ by
    rw [lowerScaleBound_def]
    refine le_csInf (abs_image_dyadic_nonempty (by omega) k i j) ?_
    rintro _ ⟨t, ht, rfl⟩
    exact (hx₀_min (dyadicSubinterval_subset_Icc (by omega) k i j ht)).trans (le_abs_self _)
  have h_upper_le : ∀ (i : Fin N) (j : Fin (N ^ k)),
      upperScaleBound S N k i j ≤
        (1 + C * lam * (N : ℝ) ^ (-(k + 1 : ℤ))) * lowerScaleBound S N k i j := fun i j ↦ by
    have hgap := upperScaleBound_sub_lowerScaleBound_le (by omega) hS k i j
    have hmul : 1 ≤ C * lowerScaleBound S N k i j := by
      rw [← inv_mul_cancel₀ hm₀_pos.ne']
      exact mul_le_mul_of_nonneg_left (hm₀_le_lower i j) hC_pos.le
    have hnn : 0 ≤ lam * (N : ℝ) ^ (-(k + 1 : ℤ)) :=
      mul_nonneg hS.1.le (zpow_nonneg (Nat.cast_nonneg N) _)
    have hstep : lam * (N : ℝ) ^ (-(k + 1 : ℤ)) ≤
        C * lam * (N : ℝ) ^ (-(k + 1 : ℤ)) * lowerScaleBound S N k i j := by
      calc lam * (N : ℝ) ^ (-(k + 1 : ℤ))
          = 1 * (lam * (N : ℝ) ^ (-(k + 1 : ℤ))) := (one_mul _).symm
        _ ≤ (C * lowerScaleBound S N k i j) * (lam * (N : ℝ) ^ (-(k + 1 : ℤ))) :=
            mul_le_mul_of_nonneg_right hmul hnn
        _ = C * lam * (N : ℝ) ^ (-(k + 1 : ℤ)) * lowerScaleBound S N k i j := by ring
    linarith
  have hmat_le : ∀ r j : Fin (N ^ k),
      upperScalingMatrix S N k r j ≤
        ((1 + C * lam * (N : ℝ) ^ (-(k + 1 : ℤ))) • lowerScalingMatrix S N k) r j := fun r j ↦ by
    rw [Matrix.smul_apply, smul_eq_mul, upperScalingMatrix_def, lowerScalingMatrix_def,
      Matrix.of_apply, Matrix.of_apply]
    split_ifs
    · exact h_upper_le _ j
    · rw [mul_zero]
  have hcoeff_nn : 0 ≤ 1 + C * lam * (N : ℝ) ^ (-(k + 1 : ℤ)) := by
    have : 0 ≤ C * lam * (N : ℝ) ^ (-(k + 1 : ℤ)) :=
      mul_nonneg (mul_nonneg hC_pos.le hS.1.le) (zpow_nonneg (Nat.cast_nonneg N) _)
    linarith
  have hrho_upper : Matrix.perronRoot (upperScalingMatrix S N k) ≤
      (1 + C * lam * (N : ℝ) ^ (-(k + 1 : ℤ))) *
        Matrix.perronRoot (lowerScalingMatrix S N k) := by
    calc Matrix.perronRoot (upperScalingMatrix S N k)
        ≤ Matrix.perronRoot ((1 + C * lam * (N : ℝ) ^ (-(k + 1 : ℤ))) •
            lowerScalingMatrix S N k) :=
          perronRoot_mono (upperScalingMatrix_nonneg S N k) hmat_le
      _ = (1 + C * lam * (N : ℝ) ^ (-(k + 1 : ℤ))) *
            Matrix.perronRoot (lowerScalingMatrix S N k) :=
          perronRoot_smul_nonneg hcoeff_nn _
  have hrho_low_lt_N : Matrix.perronRoot (lowerScalingMatrix S N k) < (N : ℝ) :=
    (perronRoot_mono (lowerScalingMatrix_nonneg S N k)
      (lowerScalingMatrix_le_upperScalingMatrix (by omega) hcont k)).trans_lt
      (perronRoot_upperScalingMatrix_lt_nat (by omega) hk hcont hS_contr)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfactor_pos : 0 < C * lam * (N : ℝ) ^ (-(k + 1 : ℤ)) :=
    mul_pos (mul_pos hC_pos hS.1) (zpow_pos hN_pos _)
  have hpow_eq : (N : ℝ) ^ (-(k + 1 : ℤ)) * (N : ℝ) = (N : ℝ) ^ (-(k : ℤ)) := by
    have hz : (-(k + 1 : ℤ)) = (-(k : ℤ)) + (-1 : ℤ) := by ring
    rw [hz, zpow_add₀ hN_pos.ne', zpow_neg_one]
    field_simp [hN_pos.ne']
  calc Matrix.perronRoot (upperScalingMatrix S N k) -
          Matrix.perronRoot (lowerScalingMatrix S N k)
      ≤ C * lam * (N : ℝ) ^ (-(k + 1 : ℤ)) *
          Matrix.perronRoot (lowerScalingMatrix S N k) := by linarith
    _ < C * lam * (N : ℝ) ^ (-(k + 1 : ℤ)) * (N : ℝ) :=
        mul_lt_mul_of_pos_left hrho_low_lt_N hfactor_pos
    _ = C * lam * (N : ℝ) ^ (-(k : ℤ)) := by rw [mul_assoc, hpow_eq]

/-- Sample-point approximation bound (lines 1444–1447):
$\lvert \rho_S - \rho(T_k) \rvert \le \rho(M_k) - \rho(M'_k)$. -/
theorem abs_verticalSpectralRadius_sub_perronRoot_sampleScalingMatrix_le {S : ℝ → ℝ} {N k : ℕ}
    (hN : 2 ≤ N) (hk : 1 ≤ k) (hS : ContinuousOn S (Icc 0 1)) (hS_pos : IsPositiveOnIcc S 0 1)
    (pt : Fin N → Fin (N ^ k) → ℝ) (hpt : ∀ i j, pt i j ∈ dyadicSubinterval N k i j) :
    |verticalSpectralRadius S N - Matrix.perronRoot (sampleScalingMatrix S N k pt)| ≤
      Matrix.perronRoot (upperScalingMatrix S N k) -
        Matrix.perronRoot (lowerScalingMatrix S N k) := by
  have hlow_S := perronRoot_lowerScalingMatrix_le_verticalSpectralRadius hN hS hS_pos hk
  have hup_S := verticalSpectralRadius_le_perronRoot_upperScalingMatrix S N hk
  have hlow_T := perronRoot_lowerScalingMatrix_le_perronRoot_sampleScalingMatrix
    (S := S) k pt hpt
  have hup_T := perronRoot_sampleScalingMatrix_le_perronRoot_upperScalingMatrix
    (by omega) hS k pt hpt
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- Explicit error estimate for sample-point matrices $T_k$ (lines 1444–1447):
$\lvert \rho_S - \rho(T_k) \rvert < C \lambda_S N^{-k}$. -/
theorem abs_verticalSpectralRadius_sub_perronRoot_sampleScalingMatrix_lt {S : ℝ → ℝ} {N k : ℕ}
    (hN : 2 ≤ N) (hk : 1 ≤ k) {lam : ℝ} (hS : IsLipschitzOnIcc S 0 1 lam)
    (hS_pos : IsPositiveOnIcc S 0 1) (hS_contr : IsVerticallyContractiveOnIcc S 0 1)
    (pt : Fin N → Fin (N ^ k) → ℝ) (hpt : ∀ i j, pt i j ∈ dyadicSubinterval N k i j) :
    |verticalSpectralRadius S N - Matrix.perronRoot (sampleScalingMatrix S N k pt)| <
      (sInf (S '' Icc (0 : ℝ) 1))⁻¹ * lam * (N : ℝ) ^ (-(k : ℤ)) :=
  (abs_verticalSpectralRadius_sub_perronRoot_sampleScalingMatrix_le hN hk hS.continuousOn
    hS_pos pt hpt).trans_lt
    (perronRoot_upperScalingMatrix_sub_lowerScalingMatrix_lt hN hk hS hS_pos hS_contr)

end SampleScalingMatrices

/-! ### Iterated Functional Recursion and Series Expansion -/

section SeriesExpansion

/-- Iterated inverse contraction orbit $L_{i_{n-1}}^{-1} \circ \cdots \circ L_{i_0}^{-1}(x)$
associated with an address sequence `addr : ℕ → Fin N`. -/
@[expose] noncomputable def iterInvOrbit (N : ℕ) (addr : ℕ → Fin N) (n : ℕ) (x : ℝ) : ℝ :=
  Nat.rec x (fun m acc ↦ Dynamics.fifSubInvMap (uniformGrid N) (addr m) acc) n

lemma iterInvOrbit_def (N : ℕ) (addr : ℕ → Fin N) :
    iterInvOrbit N addr = fun n x ↦
      Nat.rec x (fun m acc ↦ Dynamics.fifSubInvMap (uniformGrid N) (addr m) acc) n :=
  rfl

@[simp, grind =]
lemma iterInvOrbit_zero (N : ℕ) (addr : ℕ → Fin N) (x : ℝ) :
    iterInvOrbit N addr 0 x = x :=
  rfl

@[simp, grind =]
lemma iterInvOrbit_succ (N : ℕ) (addr : ℕ → Fin N) (n : ℕ) (x : ℝ) :
    iterInvOrbit N addr (n + 1) x =
      Dynamics.fifSubInvMap (uniformGrid N) (addr n) (iterInvOrbit N addr n x) :=
  rfl

/-- For every $x \in [0, 1]$, there exists an address sequence $\{i_n\}_{n=0}^\infty \in
(\mathrm{Fin}\,N)^{\mathbb{N}}$ keeping the iterated inverse orbit inside $[i_n / N, (i_n + 1) / N]$
at every step (corresponding to $x \in \bigcap_{n=1}^\infty L_{i_1} \circ \cdots \circ L_{i_n}(I)$,
lines 1355–1358). -/
theorem exists_address_seq {N : ℕ} (hN : 2 ≤ N) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ∃ addr : ℕ → Fin N, ∀ n : ℕ,
      iterInvOrbit N addr n x ∈ Icc ((addr n : ℝ) / (N : ℝ)) (((addr n : ℝ) + 1) / (N : ℝ)) := by
  have _ : NeZero N := ⟨by omega⟩
  have hmono : StrictMono (uniformGrid N) := strictMono_uniformGrid hN
  have hstep : ∀ u ∈ Icc (0 : ℝ) 1,
      ∃ i : Fin N, u ∈ Icc ((i : ℝ) / (N : ℝ)) (((i : ℝ) + 1) / (N : ℝ)) ∧
        Dynamics.fifSubInvMap (uniformGrid N) i u ∈ Icc (0 : ℝ) 1 := by
    intro u hu
    have hu_dom : u ∈ Icc (uniformGrid N 0) (uniformGrid N (Fin.last N)) := by
      simpa [uniformGrid_apply] using hu
    rw [← Dynamics.iUnion_Icc_eq_Icc hmono.monotone] at hu_dom
    obtain ⟨i, hi⟩ := mem_iUnion.mp hu_dom
    have hi_Icc : u ∈ Icc ((i : ℝ) / (N : ℝ)) (((i : ℝ) + 1) / (N : ℝ)) := by
      simpa [uniformGrid_apply, Fin.val_castSucc, Fin.val_succ] using hi
    have hinv := fifSubInvMap_mem_Icc_domain hmono i hi
    have hinv01 : Dynamics.fifSubInvMap (uniformGrid N) i u ∈ Icc (0 : ℝ) 1 := by
      simpa [uniformGrid_apply] using hinv
    exact ⟨i, hi_Icc, hinv01⟩
  choose pick hpick_mem hpick_next using hstep
  let orbitState : ℕ → {u : ℝ // u ∈ Icc (0 : ℝ) 1} :=
    Nat.rec ⟨x, hx⟩ fun _ s ↦
      ⟨Dynamics.fifSubInvMap (uniformGrid N) (pick s.1 s.2) s.1, hpick_next s.1 s.2⟩
  refine ⟨fun n ↦ pick (orbitState n).1 (orbitState n).2, fun n ↦ ?_⟩
  have horb : iterInvOrbit N (fun m ↦ pick (orbitState m).1 (orbitState m).2) n x =
      (orbitState n).1 := by
    induction n with
    | zero => rfl
    | succ n ih => simp [iterInvOrbit_succ, orbitState, ih]
  rw [horb]
  exact hpick_mem (orbitState n).1 (orbitState n).2

/-- Finite $m$-step unfolding of the normalized functional recursion (,
lines 1360–1363). -/
theorem isGeneralizedAffineFIF_partial_sum_eq {N : ℕ} (hN : 2 ≤ N) {y : Fin (N + 1) → ℝ}
    (hy0 : y 0 = 0) (hyN : y (Fin.last N) = 0) {S f : ℝ → ℝ}
    (hf : IsGeneralizedAffineFIF (uniformGrid N) y S f) (addr : ℕ → Fin N) {x : ℝ}
    (haddr : ∀ n : ℕ,
      iterInvOrbit N addr n x ∈ Icc ((addr n : ℝ) / (N : ℝ)) (((addr n : ℝ) + 1) / (N : ℝ)))
    (m : ℕ) :
    f x =
      (∑ n ∈ Finset.range m,
        (∏ k ∈ Finset.range n, S (iterInvOrbit N addr k x)) *
          piecewiseLinearInterp (uniformGrid N) y (iterInvOrbit N addr n x)) +
      (∏ k ∈ Finset.range m, S (iterInvOrbit N addr k x)) * f (iterInvOrbit N addr m x) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hrec := isGeneralizedAffineFIF_eq_on_Icc_of_normalized hN hy0 hyN hf (addr m) (haddr m)
    rw [Finset.sum_range_succ, Finset.prod_range_succ, iterInvOrbit_succ]
    calc f x
        = (∑ n ∈ Finset.range m,
            (∏ k ∈ Finset.range n, S (iterInvOrbit N addr k x)) *
              piecewiseLinearInterp (uniformGrid N) y (iterInvOrbit N addr n x)) +
          (∏ k ∈ Finset.range m, S (iterInvOrbit N addr k x)) * f (iterInvOrbit N addr m x) := ih
      _ = (∑ n ∈ Finset.range m,
            (∏ k ∈ Finset.range n, S (iterInvOrbit N addr k x)) *
              piecewiseLinearInterp (uniformGrid N) y (iterInvOrbit N addr n x)) +
          (∏ k ∈ Finset.range m, S (iterInvOrbit N addr k x)) *
            (S (iterInvOrbit N addr m x) *
              f (Dynamics.fifSubInvMap (uniformGrid N) (addr m) (iterInvOrbit N addr m x)) +
              piecewiseLinearInterp (uniformGrid N) y (iterInvOrbit N addr m x)) := by
            rw [hrec]
      _ = (∑ n ∈ Finset.range m,
            (∏ k ∈ Finset.range n, S (iterInvOrbit N addr k x)) *
              piecewiseLinearInterp (uniformGrid N) y (iterInvOrbit N addr n x)) +
          (∏ k ∈ Finset.range m, S (iterInvOrbit N addr k x)) *
            piecewiseLinearInterp (uniformGrid N) y (iterInvOrbit N addr m x) +
          (∏ k ∈ Finset.range m, S (iterInvOrbit N addr k x)) * S (iterInvOrbit N addr m x) *
            f (Dynamics.fifSubInvMap (uniformGrid N) (addr m) (iterInvOrbit N addr m x)) := by
            ring

/-- Infinite series representation (, line 1363) of a normalized generalized
affine FIF along an admissible address sequence. -/
theorem hasSum_isGeneralizedAffineFIF_of_address {N : ℕ} (hN : 2 ≤ N) {y : Fin (N + 1) → ℝ}
    (hy0 : y 0 = 0) (hyN : y (Fin.last N) = 0) {S f : ℝ → ℝ}
    (hS_cont : ContinuousOn S (Icc 0 1)) (hS_contr : IsVerticallyContractiveOnIcc S 0 1)
    (hf : IsGeneralizedAffineFIF (uniformGrid N) y S f) (addr : ℕ → Fin N) {x : ℝ}
    (haddr : ∀ n : ℕ,
      iterInvOrbit N addr n x ∈ Icc ((addr n : ℝ) / (N : ℝ)) (((addr n : ℝ) + 1) / (N : ℝ))) :
    HasSum (fun n : ℕ ↦
      (∏ k ∈ Finset.range n, S (iterInvOrbit N addr k x)) *
        piecewiseLinearInterp (uniformGrid N) y (iterInvOrbit N addr n x)) (f x) := by
  have _ : NeZero N := ⟨by omega⟩
  have hne01 : (Icc (0 : ℝ) 1).Nonempty := nonempty_Icc.mpr zero_le_one
  have h0 : uniformGrid N 0 = 0 := by simp [uniformGrid_apply]
  have h1 : uniformGrid N (Fin.last N) = 1 := by simp [uniformGrid_apply]
  obtain ⟨t_s, ht_s, ht_s_max⟩ := isCompact_Icc.exists_isMaxOn hne01 hS_cont.abs
  set r : ℝ := |S t_s|
  have hr_nn : 0 ≤ r := abs_nonneg _
  have hr_lt : r < 1 := hS_contr t_s ht_s
  have hf_cont01 : ContinuousOn f (Icc (0 : ℝ) 1) := by
    have h := hf.1; rwa [h0, h1] at h
  have hh_cont01 : ContinuousOn (piecewiseLinearInterp (uniformGrid N) y) (Icc (0 : ℝ) 1) := by
    have h := continuousOn_piecewiseLinearInterp (strictMono_uniformGrid hN) (y := y)
    rwa [h0, h1] at h
  obtain ⟨t_f, _, ht_f_max⟩ := isCompact_Icc.exists_isMaxOn hne01 hf_cont01.abs
  obtain ⟨t_h, _, ht_h_max⟩ := isCompact_Icc.exists_isMaxOn hne01 hh_cont01.abs
  set M : ℝ := |f t_f|
  set H : ℝ := |piecewiseLinearInterp (uniformGrid N) y t_h|
  have horb_mem : ∀ n : ℕ, iterInvOrbit N addr n x ∈ Icc (0 : ℝ) 1 := fun n ↦ by
    refine Icc_subset_Icc (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg N)) ?_ (haddr n)
    rw [div_le_one (Nat.cast_pos.mpr (by omega))]
    exact_mod_cast (addr n).isLt
  have hprod_le : ∀ m : ℕ, |∏ k ∈ Finset.range m, S (iterInvOrbit N addr k x)| ≤ r ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_range_succ, abs_mul, pow_succ]
      exact mul_le_mul ih (ht_s_max (horb_mem m)) (abs_nonneg _) (pow_nonneg hr_nn m)
  have hsumm : Summable (fun n : ℕ ↦
      ‖(∏ k ∈ Finset.range n, S (iterInvOrbit N addr k x)) *
        piecewiseLinearInterp (uniformGrid N) y (iterInvOrbit N addr n x)‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      ((summable_geometric_of_lt_one hr_nn hr_lt).mul_right H)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hprod_le n) (ht_h_max (horb_mem n)) (abs_nonneg _) (pow_nonneg hr_nn n)
  have hrem_tendsto : Tendsto
      (fun m : ℕ ↦
        (∏ k ∈ Finset.range m, S (iterInvOrbit N addr k x)) * f (iterInvOrbit N addr m x))
      atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have hdom : Tendsto (fun m : ℕ ↦ r ^ m * M) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr_nn hr_lt).mul_const M
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdom
      (fun _ ↦ norm_nonneg _) ?_
    intro m
    dsimp only
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hprod_le m) (ht_f_max (horb_mem m)) (abs_nonneg _) (pow_nonneg hr_nn m)
  rw [hasSum_iff_tendsto_nat_of_summable_norm hsumm]
  have hdiff : (fun m : ℕ ↦
      ∑ n ∈ Finset.range m,
        (∏ k ∈ Finset.range n, S (iterInvOrbit N addr k x)) *
          piecewiseLinearInterp (uniformGrid N) y (iterInvOrbit N addr n x)) =
      fun m : ℕ ↦
        f x -
          (∏ k ∈ Finset.range m, S (iterInvOrbit N addr k x)) * f (iterInvOrbit N addr m x) := by
    ext m
    have hp := isGeneralizedAffineFIF_partial_sum_eq hN hy0 hyN hf addr haddr m
    linarith
  rw [hdiff]
  simpa using tendsto_const_nhds.sub hrem_tendsto

end SeriesExpansion

/-! ### Example 5.1 (, lines 1337–1420) -/

section Example5_1

/-- Number of subintervals $N = 3$ in Example . -/
@[expose] def exampleN : ℕ := 3

lemma exampleN_def : exampleN = 3 := rfl

/-- Uniform grid nodes $x_i = i / 3$ ($0 \le i \le 3$) in Example . -/
@[expose] noncomputable def exampleNodes : Fin 4 → ℝ := uniformGrid 3

lemma exampleNodes_def : exampleNodes = uniformGrid 3 := rfl

/-- Interpolation values $(y_0, y_1, y_2, y_3) = (0, 1, 1, 0)$ in Example . -/
@[expose] def exampleValues : Fin 4 → ℝ := ![0, 1, 1, 0]

lemma exampleValues_def : exampleValues = ![0, 1, 1, 0] := rfl

@[simp]
lemma exampleValues_zero : exampleValues 0 = 0 := rfl

@[simp]
lemma exampleValues_one : exampleValues 1 = 1 := rfl

@[simp]
lemma exampleValues_two : exampleValues 2 = 1 := rfl

@[simp]
lemma exampleValues_three : exampleValues 3 = 0 := rfl

/-- Vertical scaling function $S(x)$ in Example  (, lines
1347–1352). -/
@[expose] noncomputable def exampleS (x : ℝ) : ℝ :=
  if x ≤ 1 / 3 then 4 / 9 else if x ≤ 2 / 3 then x ^ 2 + 1 / 3 else 13 / 9 - x

lemma exampleS_def :
    exampleS = fun x : ℝ ↦
      if x ≤ 1 / 3 then 4 / 9 else if x ≤ 2 / 3 then x ^ 2 + 1 / 3 else 13 / 9 - x :=
  rfl

@[simp]
lemma exampleS_apply (x : ℝ) :
    exampleS x = if x ≤ 1 / 3 then 4 / 9 else if x ≤ 2 / 3 then x ^ 2 + 1 / 3 else 13 / 9 - x :=
  rfl

private lemma exampleS_le_ordered {u v : ℝ} (hu0 : 0 ≤ u) (huv : u ≤ v) (hv1 : v ≤ 1) :
    |exampleS u - exampleS v| ≤ (4 / 3 : ℝ) * |u - v| := by
  have habs_uv : |u - v| = -(u - v) := abs_of_nonpos (sub_nonpos.mpr huv)
  rw [habs_uv, abs_le]
  simp only [exampleS_apply]
  split_ifs <;> first | (exfalso; linarith) | (constructor <;> nlinarith)

/-- Condition `(A5)` for `exampleS`: $S$ is $(4/3)$-Lipschitz on $[0, 1]$. -/
theorem isLipschitzOnIcc_exampleS : IsLipschitzOnIcc exampleS 0 1 (4 / 3) := by
  refine ⟨by norm_num, fun u hu v hv ↦ ?_⟩
  rcases le_total u v with huv | hvu
  · exact exampleS_le_ordered hu.1 huv hv.2
  · rw [abs_sub_comm, abs_sub_comm u v]
    exact exampleS_le_ordered hv.1 hvu hu.2

/-- Condition `(A6)` for `exampleS`: $S(x) \ge 4/9 > 0$ on $[0, 1]$. -/
theorem isPositiveOnIcc_exampleS : IsPositiveOnIcc exampleS 0 1 := by
  intro x hx
  simp only [exampleS_apply]
  split_ifs <;> nlinarith [hx.1, hx.2]

/-- Uniform bound $\lvert S(x) \rvert \le 7/9$ on $[0, 1]$ (line 1365). -/
theorem abs_exampleS_le_seven_ninths {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |exampleS x| ≤ 7 / 9 := by
  simp only [exampleS_apply]
  rw [abs_le]
  split_ifs <;> constructor <;> nlinarith [hx.1, hx.2]

/-- Vertical contractivity $\lvert S(x) \rvert < 1$ on $[0, 1]$ for `exampleS`. -/
theorem isVerticallyContractiveOnIcc_exampleS : IsVerticallyContractiveOnIcc exampleS 0 1 :=
  fun _ hx ↦ (abs_exampleS_le_seven_ninths hx).trans_lt (by norm_num)

/-- The generalized affine fractal interpolation function $f$ of Example
(line 1353). -/
noncomputable def exampleFIF : ℝ → ℝ :=
  generalizedAffineFIF (S := exampleS) exampleValues
    (strictMono_uniformGrid (by norm_num : 2 ≤ 3))
    (by simpa [uniformGrid_apply] using isLipschitzOnIcc_exampleS.continuousOn)
    (by simpa [uniformGrid_apply] using isVerticallyContractiveOnIcc_exampleS)

/-- `exampleFIF` is the generalized affine FIF for `(exampleNodes, exampleValues, exampleS)`. -/
theorem isGeneralizedAffineFIF_exampleFIF :
    IsGeneralizedAffineFIF exampleNodes exampleValues exampleS exampleFIF :=
  isGeneralizedAffineFIF_generalizedAffineFIF (S := exampleS)
    (strictMono_uniformGrid (by norm_num : 2 ≤ 3))
    (by simpa [uniformGrid_apply] using isLipschitzOnIcc_exampleS.continuousOn)
    (by simpa [uniformGrid_apply] using isVerticallyContractiveOnIcc_exampleS)

private lemma abs_piecewiseLinearInterp_exampleValues_le_one {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |piecewiseLinearInterp exampleNodes exampleValues x| ≤ 1 := by
  have hmono : StrictMono exampleNodes := strictMono_uniformGrid (by norm_num : 2 ≤ 3)
  have hx' : x ∈ Icc (exampleNodes 0) (exampleNodes (Fin.last 3)) := by
    simpa [exampleNodes_def, uniformGrid_apply] using hx
  rw [← Dynamics.iUnion_Icc_eq_Icc hmono.monotone] at hx'
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx'
  rw [piecewiseLinearInterp_eq_segmentInterp hmono i hi, segmentInterp_apply]
  fin_cases i <;>
    simp only [exampleNodes_def, uniformGrid_apply, Fin.val_succ, Fin.val_castSucc] at hi ⊢ <;>
    norm_num at hi ⊢
  · rw [abs_of_nonneg hi.1]; linarith [hi.2]
  · exact abs_le.mpr ⟨by linarith [hi.1, hi.2], by linarith [hi.1, hi.2]⟩

/-- Uniform sup bound $M_f = \max_{x \in [0, 1]} \lvert f(x) \rvert \le 9 / 2$ in Example
 (lines 1365–1368). -/
theorem abs_exampleFIF_le {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : |exampleFIF x| ≤ 9 / 2 := by
  obtain ⟨addr, haddr⟩ := exists_address_seq (by norm_num : 2 ≤ 3) hx
  have hsum := hasSum_isGeneralizedAffineFIF_of_address (by norm_num : 2 ≤ 3)
    exampleValues_zero exampleValues_three isLipschitzOnIcc_exampleS.continuousOn
    isVerticallyContractiveOnIcc_exampleS isGeneralizedAffineFIF_exampleFIF addr haddr
  have horb_mem : ∀ n : ℕ, iterInvOrbit 3 addr n x ∈ Icc (0 : ℝ) 1 := fun n ↦ by
    refine Icc_subset_Icc (div_nonneg (Nat.cast_nonneg _) (by norm_num)) ?_ (haddr n)
    rw [div_le_one (by norm_num)]
    exact_mod_cast (addr n).isLt
  have hprod_le : ∀ n : ℕ,
      |∏ k ∈ Finset.range n, exampleS (iterInvOrbit 3 addr k x)| ≤ (7 / 9 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.prod_range_succ, abs_mul, pow_succ]
      exact mul_le_mul ih (abs_exampleS_le_seven_ninths (horb_mem n)) (abs_nonneg _)
        (pow_nonneg (by norm_num) n)
  have hgeom : HasSum (fun n : ℕ ↦ (7 / 9 : ℝ) ^ n) (9 / 2) := by
    have hg := hasSum_geometric_of_lt_one (r := (7 / 9 : ℝ)) (by norm_num) (by norm_num)
    have hval : (1 - (7 / 9 : ℝ))⁻¹ = 9 / 2 := by norm_num
    rwa [hval] at hg
  calc |exampleFIF x|
      = |∑' n : ℕ, (∏ k ∈ Finset.range n, exampleS (iterInvOrbit 3 addr k x)) *
          piecewiseLinearInterp (uniformGrid 3) exampleValues (iterInvOrbit 3 addr n x)| := by
          rw [hsum.tsum_eq]
    _ ≤ ∑' n : ℕ, ‖(∏ k ∈ Finset.range n, exampleS (iterInvOrbit 3 addr k x)) *
          piecewiseLinearInterp (uniformGrid 3) exampleValues (iterInvOrbit 3 addr n x)‖ :=
          norm_tsum_le_tsum_norm hsum.summable.norm
    _ ≤ ∑' n : ℕ, (7 / 9 : ℝ) ^ n := by
          refine Summable.tsum_le_tsum (fun n ↦ ?_) hsum.summable.norm hgeom.summable
          rw [Real.norm_eq_abs, abs_mul]
          have hh := abs_piecewiseLinearInterp_exampleValues_le_one (horb_mem n)
          rw [exampleNodes_def] at hh
          calc |∏ k ∈ Finset.range n, exampleS (iterInvOrbit 3 addr k x)| *
                  |piecewiseLinearInterp (uniformGrid 3) exampleValues (iterInvOrbit 3 addr n x)|
              ≤ (7 / 9 : ℝ) ^ n * 1 :=
                mul_le_mul (hprod_le n) hh (abs_nonneg _) (pow_nonneg (by norm_num) n)
            _ = (7 / 9 : ℝ) ^ n := mul_one _
    _ = 9 / 2 := hgeom.tsum_eq

/-- Exact sum function formula (, line 1373):
$\gamma(x) = x^2 / 9 - x / 9 + 5 / 3$ for all $x \in [0, 1]$. -/
theorem sumFunction_exampleS_eq {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    sumFunction exampleS 3 x = x ^ 2 / 9 - x / 9 + 5 / 3 := by
  rw [sumFunction_apply, Fin.sum_univ_three]
  have h0 : Dynamics.fifSubMap (uniformGrid 3) 0 x = x / 3 := by
    rw [fifSubMap_uniformGrid (by norm_num : 1 ≤ 3)]; simp
  have h1 : Dynamics.fifSubMap (uniformGrid 3) 1 x = 1 / 3 + x / 3 := by
    rw [fifSubMap_uniformGrid (by norm_num : 1 ≤ 3)]; simp
  have h2 : Dynamics.fifSubMap (uniformGrid 3) 2 x = 2 / 3 + x / 3 := by
    rw [fifSubMap_uniformGrid (by norm_num : 1 ≤ 3)]; simp
  rw [h0, h1, h2]
  have hs0 : |exampleS (x / 3)| = 4 / 9 := by
    have hval : exampleS (x / 3) = 4 / 9 := by
      simp only [exampleS_apply]; split_ifs <;> linarith [hx.2]
    rw [hval, abs_of_pos (by norm_num)]
  have hs1 : |exampleS (1 / 3 + x / 3)| = (1 / 3 + x / 3) ^ 2 + 1 / 3 := by
    have hval : exampleS (1 / 3 + x / 3) = (1 / 3 + x / 3) ^ 2 + 1 / 3 := by
      simp only [exampleS_apply]; split_ifs <;> nlinarith [hx.1, hx.2]
    rw [hval, abs_of_pos (by nlinarith [hx.1])]
  have hs2 : |exampleS (2 / 3 + x / 3)| = 13 / 9 - (2 / 3 + x / 3) := by
    have hval : exampleS (2 / 3 + x / 3) = 13 / 9 - (2 / 3 + x / 3) := by
      simp only [exampleS_apply]; split_ifs <;> nlinarith [hx.1, hx.2]
    rw [hval, abs_of_pos (by linarith [hx.2])]
  rw [hs0, hs1, hs2]
  ring

/-- Minimum $\gamma_* = \inf_{x \in [0, 1]} \gamma(x) = 59 / 36$ in Example
(line 1375). -/
theorem sumFunctionInf_exampleS : sumFunctionInf exampleS 3 = 59 / 36 := by
  rw [sumFunctionInf_def]
  have hne : (sumFunction exampleS 3 '' Icc (0 : ℝ) 1).Nonempty :=
    ⟨sumFunction exampleS 3 0, 0, left_mem_Icc.mpr zero_le_one, rfl⟩
  refine le_antisymm ?_ (le_csInf hne ?_)
  · have hhalf : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by constructor <;> norm_num
    have hval : sumFunction exampleS 3 (1 / 2) = 59 / 36 := by
      rw [sumFunction_exampleS_eq hhalf]; norm_num
    rw [← hval]
    refine csInf_le ⟨0, ?_⟩ ⟨1 / 2, hhalf, rfl⟩
    rintro _ ⟨x, _, rfl⟩
    exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  · rintro _ ⟨x, hx, rfl⟩
    rw [sumFunction_exampleS_eq hx]
    nlinarith [sq_nonneg (x - 1 / 2)]

/-- Maximum $\gamma^* = \sup_{x \in [0, 1]} \gamma(x) = 5 / 3$ in Example
(line 1375). -/
theorem sumFunctionSup_exampleS : sumFunctionSup exampleS 3 = 5 / 3 := by
  rw [sumFunctionSup_def]
  have hne : (sumFunction exampleS 3 '' Icc (0 : ℝ) 1).Nonempty :=
    ⟨sumFunction exampleS 3 0, 0, left_mem_Icc.mpr zero_le_one, rfl⟩
  refine le_antisymm (csSup_le hne ?_) ?_
  · rintro _ ⟨x, hx, rfl⟩
    rw [sumFunction_exampleS_eq hx]
    nlinarith [hx.1, hx.2]
  · have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
    have hval : sumFunction exampleS 3 0 = 5 / 3 := by
      rw [sumFunction_exampleS_eq h0]; norm_num
    rw [← hval]
    exact le_csSup
      ⟨5 / 3, by rintro _ ⟨x, hx, rfl⟩; rw [sumFunction_exampleS_eq hx]; nlinarith [hx.1, hx.2]⟩
      ⟨0, h0, rfl⟩

/-- Lipschitz constant $\lambda' = 1 / 9$ for $\gamma$ on $[0, 1]$ in Example
(line 1375). -/
theorem isLipschitzOnIcc_sumFunction_exampleS :
    IsLipschitzOnIcc (sumFunction exampleS 3) 0 1 (1 / 9) := by
  refine ⟨by norm_num, fun u hu v hv ↦ ?_⟩
  rw [sumFunction_exampleS_eq hu, sumFunction_exampleS_eq hv]
  have hfact : (u ^ 2 / 9 - u / 9 + 5 / 3) - (v ^ 2 / 9 - v / 9 + 5 / 3) =
      (1 / 9 : ℝ) * (u + v - 1) * (u - v) := by ring
  rw [hfact, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 9)]
  have hmid : |u + v - 1| ≤ 1 := abs_le.mpr ⟨by linarith [hu.1, hv.1], by linarith [hu.2, hv.2]⟩
  calc (1 / 9 : ℝ) * |u + v - 1| * |u - v|
      ≤ (1 / 9 : ℝ) * 1 * |u - v| :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmid (by norm_num)) (abs_nonneg _)
    _ = (1 / 9 : ℝ) * |u - v| := by ring

private lemma le_oscillationOn_of_mem {g : ℝ → ℝ} {U : Set ℝ} {M : ℝ}
    (hM : ∀ x ∈ U, |g x| ≤ M) {x' x'' : ℝ} (hx' : x' ∈ U) (hx'' : x'' ∈ U) :
    |g x' - g x''| ≤ oscillationOn g U := by
  rw [oscillationOn_def]
  refine le_csSup ⟨2 * M, ?_⟩ ⟨x', hx', x'', hx'', rfl⟩
  rintro _ ⟨a, ha, b, hb, rfl⟩
  calc |g a - g b| ≤ |g a| + |g b| := abs_sub _ _
    _ ≤ M + M := add_le_add (hM a ha) (hM b hb)
    _ = 2 * M := by ring

/-- Level-$1$ oscillation lower bound $O_1(f, I) \ge 2$ in Example  (line 1375). -/
theorem levelOscillation_exampleFIF_one_ge : 2 ≤ levelOscillation 3 exampleFIF 0 1 1 := by
  have hf_node := isGeneralizedAffineFIF_exampleFIF.2.1
  have hf0 : exampleFIF 0 = 0 := by
    have h := hf_node 0; simpa [exampleNodes_def, uniformGrid_apply] using h
  have hf1 : exampleFIF (1 / 3) = 1 := by
    have h := hf_node 1; simpa [exampleNodes_def, uniformGrid_apply] using h
  have hf2 : exampleFIF (2 / 3) = 1 := by
    have h := hf_node 2; simpa [exampleNodes_def, uniformGrid_apply] using h
  have hf3 : exampleFIF 1 = 0 := by
    have h := hf_node 3; simpa [exampleNodes_def, uniformGrid_apply] using h
  have hM : ∀ j : Fin 3, ∀ x ∈ subinterval 3 0 1 1 j, |exampleFIF x| ≤ 9 / 2 := fun j x hx ↦
    abs_exampleFIF_le (by
      rw [subinterval_def, mem_Icc] at hx
      fin_cases j <;> constructor <;> linarith [hx.1, hx.2])
  rw [levelOscillation_def]
  change 2 ≤ ∑ j : Fin 3, oscillationOn exampleFIF (subinterval 3 0 1 1 j)
  rw [Fin.sum_univ_three]
  have h0 : (1 : ℝ) ≤ oscillationOn exampleFIF (subinterval 3 0 1 1 0) := by
    have hm0 : (0 : ℝ) ∈ subinterval 3 0 1 1 0 := by rw [subinterval_def, mem_Icc]; norm_num
    have hm1 : (1 / 3 : ℝ) ∈ subinterval 3 0 1 1 0 := by rw [subinterval_def, mem_Icc]; norm_num
    have hle := le_oscillationOn_of_mem (hM 0) hm1 hm0
    rwa [hf1, hf0, sub_zero, abs_one] at hle
  have h1 : (0 : ℝ) ≤ oscillationOn exampleFIF (subinterval 3 0 1 1 1) := by
    have hm1 : (1 / 3 : ℝ) ∈ subinterval 3 0 1 1 1 := by rw [subinterval_def, mem_Icc]; norm_num
    have hle := le_oscillationOn_of_mem (hM 1) hm1 hm1
    rwa [sub_self, abs_zero] at hle
  have h2 : (1 : ℝ) ≤ oscillationOn exampleFIF (subinterval 3 0 1 1 2) := by
    have hm2 : (2 / 3 : ℝ) ∈ subinterval 3 0 1 1 2 := by rw [subinterval_def, mem_Icc]; norm_num
    have hm3 : (1 : ℝ) ∈ subinterval 3 0 1 1 2 := by rw [subinterval_def, mem_Icc]; norm_num
    have hle := le_oscillationOn_of_mem (hM 2) hm2 hm3
    rwa [hf2, hf3, sub_zero, abs_one] at hle
  linarith

/-- Verification of the sufficient oscillation inequality
$O_1(f, I) > \lambda' M_f / (\gamma_* - 1) = 18 / 23$ in Example  (line 1375). -/
theorem levelOscillation_exampleFIF_one_gt_threshold :
    ((1 / 9 : ℝ) * (9 / 2)) / (59 / 36 - 1) < levelOscillation 3 exampleFIF 0 1 1 := by
  have h2 := levelOscillation_exampleFIF_one_ge
  linarith [show ((1 / 9 : ℝ) * (9 / 2)) / (59 / 36 - 1) = 18 / 23 by norm_num]

/-- Exact box dimension formula $\dim_B \Gamma f = 1 + \frac{\log \rho_S}{\log 3}$ for
Example  via Remark
(`coordBoxDim_graphOn_eq_of_sumFunctionInf_gt_one`). -/
theorem coordBoxDim_graphOn_exampleFIF :
    coordLowerBoxDim (graphOn 0 1 exampleFIF) =
        1 + Real.log (verticalSpectralRadius exampleS 3) / Real.log (3 : ℕ) ∧
      coordUpperBoxDim (graphOn 0 1 exampleFIF) =
        1 + Real.log (verticalSpectralRadius exampleS 3) / Real.log (3 : ℕ) := by
  have hy0 : exampleValues 0 = 0 := by simp [exampleValues_def]
  have hy3 : exampleValues (Fin.last 3) = 0 := by simp [exampleValues_def]
  have hgamma_gt1 : 1 < sumFunctionInf exampleS 3 := by
    rw [sumFunctionInf_exampleS]; norm_num
  have hsup_le : sSup ((fun x : ℝ ↦ |exampleFIF x|) '' Icc 0 1) ≤ 9 / 2 :=
    csSup_le ⟨|exampleFIF 0|, ⟨0, left_mem_Icc.mpr zero_le_one, rfl⟩⟩
      (by rintro _ ⟨x, hx, rfl⟩; exact abs_exampleFIF_le hx)
  have hthresh :
      (1 / 9 : ℝ) * sSup ((fun x : ℝ ↦ |exampleFIF x|) '' Icc 0 1) /
          (sumFunctionInf exampleS 3 - 1) <
        levelOscillation 3 exampleFIF 0 1 1 := by
    have hgt := levelOscillation_exampleFIF_one_gt_threshold
    rw [sumFunctionInf_exampleS]
    have h1 : (1 / 9 : ℝ) * sSup ((fun x : ℝ ↦ |exampleFIF x|) '' Icc 0 1) ≤
        (1 / 9 : ℝ) * (9 / 2) :=
      mul_le_mul_of_nonneg_left hsup_le (by norm_num)
    have h2 : (1 / 9 : ℝ) * sSup ((fun x : ℝ ↦ |exampleFIF x|) '' Icc 0 1) / (59 / 36 - 1) ≤
        ((1 / 9 : ℝ) * (9 / 2)) / (59 / 36 - 1) :=
      div_le_div_of_nonneg_right h1 (by norm_num)
    linarith
  exact coordBoxDim_graphOn_eq_of_sumFunctionInf_gt_one (by norm_num) hy0 hy3
    isLipschitzOnIcc_exampleS isPositiveOnIcc_exampleS isLipschitzOnIcc_sumFunction_exampleS
    isGeneralizedAffineFIF_exampleFIF hgamma_gt1 hthresh

private lemma upperScaleBound_exampleS_one_entry (i j : Fin 3) {v x₀ : ℝ}
    (hx₀ : x₀ ∈ dyadicSubinterval 3 1 i j) (h_eq : |exampleS x₀| = v)
    (h_le : ∀ x ∈ dyadicSubinterval 3 1 i j, exampleS x ≤ v) :
    upperScaleBound exampleS 3 1 i j = v := by
  have hN : (1 : ℕ) ≤ 3 := by norm_num
  have hS := isLipschitzOnIcc_exampleS.continuousOn
  rw [upperScaleBound_def]
  refine le_antisymm (csSup_le (abs_image_dyadic_nonempty hN 1 i j) ?_) ?_
  · rintro _ ⟨x, hx, rfl⟩
    have hpos := isPositiveOnIcc_exampleS x (dyadicSubinterval_subset_Icc hN 1 i j hx)
    dsimp only
    rw [abs_of_pos hpos]
    exact h_le x hx
  · rw [← h_eq]
    exact le_csSup (isCompact_abs_image_dyadic hN hS 1 i j).bddAbove ⟨x₀, hx₀, rfl⟩

private lemma lowerScaleBound_exampleS_one_entry (i j : Fin 3) {v x₀ : ℝ}
    (hx₀ : x₀ ∈ dyadicSubinterval 3 1 i j) (h_eq : |exampleS x₀| = v)
    (h_ge : ∀ x ∈ dyadicSubinterval 3 1 i j, v ≤ exampleS x) :
    lowerScaleBound exampleS 3 1 i j = v := by
  have hN : (1 : ℕ) ≤ 3 := by norm_num
  rw [lowerScaleBound_def]
  refine le_antisymm ?_ (le_csInf (abs_image_dyadic_nonempty hN 1 i j) ?_)
  · rw [← h_eq]
    refine csInf_le ⟨0, ?_⟩ ⟨x₀, hx₀, rfl⟩
    rintro _ ⟨t, _, rfl⟩
    exact abs_nonneg _
  · rintro _ ⟨x, hx, rfl⟩
    have hpos := isPositiveOnIcc_exampleS x (dyadicSubinterval_subset_Icc hN 1 i j hx)
    dsimp only
    rw [abs_of_pos hpos]
    exact h_ge x hx

/-- Explicit $3 \times 3$ level-$1$ upper vertical scaling matrix $M_1$ in Example
(lines 1382–1389). -/
theorem upperScalingMatrix_exampleS_one :
    upperScalingMatrix exampleS 3 1 =
      !![(4 / 9 : ℝ), 4 / 9, 4 / 9;
         43 / 81, 52 / 81, 7 / 9;
         7 / 9, 2 / 3, 5 / 9] := by
  ext r j
  fin_cases r <;> fin_cases j <;>
    simp only [upperScalingMatrix_def, Nat.reducePow, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
  · refine upperScaleBound_exampleS_one_entry 0 0 (v := 4 / 9) (x₀ := 0)
      (by simp [dyadicSubinterval_def, subinterval_def])
      (by simp only [exampleS_apply]; norm_num) fun x hx ↦ ?_
    simp [dyadicSubinterval_def, subinterval_def] at hx
    simp only [exampleS_apply]; split_ifs <;> nlinarith
  · refine upperScaleBound_exampleS_one_entry 0 1 (v := 4 / 9) (x₀ := 1 / 9)
      (by simp [dyadicSubinterval_def, subinterval_def]; norm_num)
      (by simp only [exampleS_apply]; norm_num) fun x hx ↦ ?_
    simp [dyadicSubinterval_def, subinterval_def] at hx
    simp only [exampleS_apply]; split_ifs <;> nlinarith
  · refine upperScaleBound_exampleS_one_entry 0 2 (v := 4 / 9) (x₀ := 2 / 9)
      (by simp [dyadicSubinterval_def, subinterval_def]; norm_num)
      (by simp only [exampleS_apply]; norm_num) fun x hx ↦ ?_
    simp [dyadicSubinterval_def, subinterval_def] at hx
    simp only [exampleS_apply]; split_ifs <;> nlinarith
  · refine upperScaleBound_exampleS_one_entry 1 0 (v := 43 / 81) (x₀ := 4 / 9)
      (by simp [dyadicSubinterval_def, subinterval_def]; norm_num)
      (by simp only [exampleS_apply]; norm_num) fun x hx ↦ ?_
    simp [dyadicSubinterval_def, subinterval_def] at hx
    simp only [exampleS_apply]; split_ifs <;> nlinarith
  · refine upperScaleBound_exampleS_one_entry 1 1 (v := 52 / 81) (x₀ := 5 / 9)
      (by simp [dyadicSubinterval_def, subinterval_def]; norm_num)
      (by simp only [exampleS_apply]; norm_num) fun x hx ↦ ?_
    simp [dyadicSubinterval_def, subinterval_def] at hx
    simp only [exampleS_apply]; split_ifs <;> nlinarith
  · refine upperScaleBound_exampleS_one_entry 1 2 (v := 7 / 9) (x₀ := 2 / 3)
      (by simp [dyadicSubinterval_def, subinterval_def]; norm_num)
      (by simp only [exampleS_apply]; norm_num) fun x hx ↦ ?_
    simp [dyadicSubinterval_def, subinterval_def] at hx
    simp only [exampleS_apply]; split_ifs <;> nlinarith
  · refine upperScaleBound_exampleS_one_entry 2 0 (v := 7 / 9) (x₀ := 2 / 3)
      (by simp [dyadicSubinterval_def, subinterval_def]; norm_num)
      (by simp only [exampleS_apply]; norm_num) fun x hx ↦ ?_
    simp [dyadicSubinterval_def, subinterval_def] at hx
    simp only [exampleS_apply]; split_ifs <;> nlinarith
  · refine upperScaleBound_exampleS_one_entry 2 1 (v := 2 / 3) (x₀ := 7 / 9)
      (by simp [dyadicSubinterval_def, subinterval_def]; norm_num)
      (by simp only [exampleS_apply]; norm_num) fun x hx ↦ ?_
    simp [dyadicSubinterval_def, subinterval_def] at hx
    simp only [exampleS_apply]; split_ifs <;> nlinarith
  · refine upperScaleBound_exampleS_one_entry 2 2 (v := 5 / 9) (x₀ := 8 / 9)
      (by simp [dyadicSubinterval_def, subinterval_def]; norm_num)
      (by simp only [exampleS_apply]; norm_num) fun x hx ↦ ?_
    simp [dyadicSubinterval_def, subinterval_def] at hx
    simp only [exampleS_apply]; split_ifs <;> nlinarith

/-- Explicit $3 \times 3$ level-$1$ lower vertical scaling matrix $M'_1$ in Example
(lines 1391–1398). -/
theorem lowerScalingMatrix_exampleS_one :
    lowerScalingMatrix exampleS 3 1 =
      !![(4 / 9 : ℝ), 4 / 9, 4 / 9;
         4 / 9, 43 / 81, 52 / 81;
         2 / 3, 5 / 9, 4 / 9] := by
  ext r j
  fin_cases r <;> fin_cases j <;>
    simp only [lowerScalingMatrix_def, Nat.reducePow, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
  · refine lowerScaleBound_exampleS_one_entry 0 0 (v := 4 / 9) (x₀ := 0)
      (by simp [dyadicSubinterval_def, subinterval_def])
      (by simp only [exampleS_apply]; norm_num) fun x hx ↦ ?_
    simp [dyadicSubinterval_def, subinterval_def] at hx
    simp only [exampleS_apply]; split_ifs <;> nlinarith
  · refine lowerScaleBound_exampleS_one_entry 0 1 (v := 4 / 9) (x₀ := 1 / 9)
      (by simp [dyadicSubinterval_def, subinterval_def]; norm_num)
      (by simp only [exampleS_apply]; norm_num) fun x hx ↦ ?_
    simp [dyadicSubinterval_def, subinterval_def] at hx
    simp only [exampleS_apply]; split_ifs <;> nlinarith
  · refine lowerScaleBound_exampleS_one_entry 0 2 (v := 4 / 9) (x₀ := 2 / 9)
      (by simp [dyadicSubinterval_def, subinterval_def]; norm_num)
      (by simp only [exampleS_apply]; norm_num) fun x hx ↦ ?_
    simp [dyadicSubinterval_def, subinterval_def] at hx
    simp only [exampleS_apply]; split_ifs <;> nlinarith
  · refine lowerScaleBound_exampleS_one_entry 1 0 (v := 4 / 9) (x₀ := 1 / 3)
      (by simp [dyadicSubinterval_def, subinterval_def]; norm_num)
      (by simp only [exampleS_apply]; norm_num) fun x hx ↦ ?_
    simp [dyadicSubinterval_def, subinterval_def] at hx
    simp only [exampleS_apply]; split_ifs <;> nlinarith
  · refine lowerScaleBound_exampleS_one_entry 1 1 (v := 43 / 81) (x₀ := 4 / 9)
      (by simp [dyadicSubinterval_def, subinterval_def]; norm_num)
      (by simp only [exampleS_apply]; norm_num) fun x hx ↦ ?_
    simp [dyadicSubinterval_def, subinterval_def] at hx
    simp only [exampleS_apply]; split_ifs <;> nlinarith
  · refine lowerScaleBound_exampleS_one_entry 1 2 (v := 52 / 81) (x₀ := 5 / 9)
      (by simp [dyadicSubinterval_def, subinterval_def]; norm_num)
      (by simp only [exampleS_apply]; norm_num) fun x hx ↦ ?_
    simp [dyadicSubinterval_def, subinterval_def] at hx
    simp only [exampleS_apply]; split_ifs <;> nlinarith
  · refine lowerScaleBound_exampleS_one_entry 2 0 (v := 2 / 3) (x₀ := 7 / 9)
      (by simp [dyadicSubinterval_def, subinterval_def]; norm_num)
      (by simp only [exampleS_apply]; norm_num) fun x hx ↦ ?_
    simp [dyadicSubinterval_def, subinterval_def] at hx
    simp only [exampleS_apply]; split_ifs <;> nlinarith
  · refine lowerScaleBound_exampleS_one_entry 2 1 (v := 5 / 9) (x₀ := 8 / 9)
      (by simp [dyadicSubinterval_def, subinterval_def]; norm_num)
      (by simp only [exampleS_apply]; norm_num) fun x hx ↦ ?_
    simp [dyadicSubinterval_def, subinterval_def] at hx
    simp only [exampleS_apply]; split_ifs <;> nlinarith
  · refine lowerScaleBound_exampleS_one_entry 2 2 (v := 4 / 9) (x₀ := 1)
      (by simp [dyadicSubinterval_def, subinterval_def]; norm_num)
      (by simp only [exampleS_apply]; norm_num) fun x hx ↦ ?_
    simp [dyadicSubinterval_def, subinterval_def] at hx
    simp only [exampleS_apply]; split_ifs <;> nlinarith

end Example5_1

/-! ### Conjectures and Open Question (Section 5.2, lines 1463–1474) -/

section ConjecturesAndQuestions

/-- Conjecture 5.1 (Section 5.2, lines 1463–1466): If $S$ is Lipschitz on $I = [0, 1]$ and not
identically zero on any non-degenerate subinterval of $I$ (condition `(A6')`), then
$\lim_{k \to \infty} \rho(M_k) = \lim_{k \to \infty} \rho(M'_k)$. -/
@[expose] def Conjecture5_1 : Prop :=
  ∀ {N : ℕ}, 2 ≤ N → ∀ {S : ℝ → ℝ} {lam : ℝ},
    IsLipschitzOnIcc S 0 1 lam → NotIdenticallyZeroOnSubintervals S 0 1 →
      lowerSpectralLimit S N = upperSpectralLimit S N

lemma Conjecture5_1_def :
    Conjecture5_1 =
      (∀ {N : ℕ}, 2 ≤ N → ∀ {S : ℝ → ℝ} {lam : ℝ},
        IsLipschitzOnIcc S 0 1 lam → NotIdenticallyZeroOnSubintervals S 0 1 →
          lowerSpectralLimit S N = upperSpectralLimit S N) :=
  rfl

/-- Conjecture 5.2 (Section 5.2, lines 1468–1470): Theorem  remains valid
when condition `(A6)` (positivity on $[0, 1]$) is weakened to `(A6')` (not identically zero on
any non-degenerate subinterval of $[0, 1]$). -/
@[expose] def Conjecture5_2 : Prop :=
  ∀ {N : ℕ}, 2 ≤ N → ∀ {y : Fin (N + 1) → ℝ}, y 0 = 0 → y (Fin.last N) = 0 →
    ∀ {S f : ℝ → ℝ} {lam : ℝ}, IsLipschitzOnIcc S 0 1 lam →
      NotIdenticallyZeroOnSubintervals S 0 1 → IsVerticallyContractiveOnIcc S 0 1 →
      IsGeneralizedAffineFIF (uniformGrid N) y S f →
      ((Tendsto (levelOscillation N f 0 1) atTop atTop ∧ 1 < upperSpectralLimit S N) →
        coordLowerBoxDim (graphOn 0 1 f) = 1 + Real.log (upperSpectralLimit S N) / Real.log N ∧
        coordUpperBoxDim (graphOn 0 1 f) = 1 + Real.log (upperSpectralLimit S N) / Real.log N) ∧
      (¬ (Tendsto (levelOscillation N f 0 1) atTop atTop ∧ 1 < upperSpectralLimit S N) →
        coordLowerBoxDim (graphOn 0 1 f) = 1 ∧ coordUpperBoxDim (graphOn 0 1 f) = 1)

lemma Conjecture5_2_def :
    Conjecture5_2 =
      (∀ {N : ℕ}, 2 ≤ N → ∀ {y : Fin (N + 1) → ℝ}, y 0 = 0 → y (Fin.last N) = 0 →
        ∀ {S f : ℝ → ℝ} {lam : ℝ}, IsLipschitzOnIcc S 0 1 lam →
          NotIdenticallyZeroOnSubintervals S 0 1 → IsVerticallyContractiveOnIcc S 0 1 →
          IsGeneralizedAffineFIF (uniformGrid N) y S f →
          ((Tendsto (levelOscillation N f 0 1) atTop atTop ∧ 1 < upperSpectralLimit S N) →
            coordLowerBoxDim (graphOn 0 1 f) = 1 + Real.log (upperSpectralLimit S N) / Real.log N ∧
            coordUpperBoxDim (graphOn 0 1 f) = 1 + Real.log (upperSpectralLimit S N) / Real.log N) ∧
          (¬ (Tendsto (levelOscillation N f 0 1) atTop atTop ∧ 1 < upperSpectralLimit S N) →
            coordLowerBoxDim (graphOn 0 1 f) = 1 ∧ coordUpperBoxDim (graphOn 0 1 f) = 1)) :=
  rfl

/-- Question 5.1 (Section 5.2, lines 1472–1474): Does the box dimension of the graph $\Gamma f$
always exist ($\underline{\dim}_B \Gamma f = \overline{\dim}_B \Gamma f$) for every generalized
affine FIF $f$ satisfying conditions `(A1)`–`(A3)` and `(A5)` (without assuming uniform grid
`(A4)` or positivity `(A6)`)? -/
@[expose] def Question5_1 : Prop :=
  ∀ {N : ℕ}, 2 ≤ N → ∀ {x y : Fin (N + 1) → ℝ}, StrictMono x →
    ∀ {S f : ℝ → ℝ} {lam : ℝ}, IsLipschitzOnIcc S (x 0) (x (Fin.last N)) lam →
      IsVerticallyContractiveOnIcc S (x 0) (x (Fin.last N)) →
      IsGeneralizedAffineFIF x y S f →
      coordLowerBoxDim (graphOn (x 0) (x (Fin.last N)) f) =
        coordUpperBoxDim (graphOn (x 0) (x (Fin.last N)) f)

lemma Question5_1_def :
    Question5_1 =
      (∀ {N : ℕ}, 2 ≤ N → ∀ {x y : Fin (N + 1) → ℝ}, StrictMono x →
        ∀ {S f : ℝ → ℝ} {lam : ℝ}, IsLipschitzOnIcc S (x 0) (x (Fin.last N)) lam →
          IsVerticallyContractiveOnIcc S (x 0) (x (Fin.last N)) →
          IsGeneralizedAffineFIF x y S f →
          coordLowerBoxDim (graphOn (x 0) (x (Fin.last N)) f) =
            coordUpperBoxDim (graphOn (x 0) (x (Fin.last N)) f)) :=
  rfl

end ConjecturesAndQuestions

end Papers.arxiv_2208_04126
