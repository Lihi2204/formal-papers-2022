module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dennis Nieman, Botond Szabo, Harry van
   Zanten, "Uncertainty quantification for sparse spectral variational approximations in
   Gaussian process regression", arXiv:2212.11031, https://arxiv.org/abs/2212.11031. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.HilbertGaussian
public import Papers.arxiv_2212_11031.Defs
public import Papers.arxiv_2212_11031.MatrixBounds
public import TauCeti.Probability.Distributions.Gaussian.ChiSquared

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Log
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Effective-Dimension Asymptotics, Lacunary Sobolev Construction, and Contraction Lower Bounds

Formalizes Remark `r:effdim`, Theorem `t:badcontr` (Appendix A.2), a lacunary bounded Sobolev
test-function helper, and compiling counterexamples for two errata in Nieman, Szabo, and van Zanten
(`arXiv:2212.11031`):

- **Remark `r:effdim`**: two-sided equivalences for $\nu_j, 1-\nu_j, B_n, V_n$, and repaired $W_n$
  ($j > J_n$), plus the $\lambda_j = 2^{-2^j}$ counterexample
  (`errata_remark_effdim_varTerm_off_by_one`).
- **Lacunary Sobolev helper**: `lacunaryCoeff`, `lacunaryFun`, `lacunaryLp`, measurability,
  uniform boundedness, $L^2$-a.e. agreement, $\mathcal{S}^\beta$ membership, and tail lower bound.
- **Theorem `t:badcontr`**: non-central Gaussian square Laplace bound, tail-energy and
  Laplace-transform posterior ball bounds, and `theorem_badcontr` (`e:badconvergence`,
  `e:badcontraction`).
- **Errata #3**: `integral_norm_sq_varPostMean_zero_le_trace` and
  `errata_thm_badcontr_zero_function_fails` ($f_0 = 0$ fails `e:badconvergence` in Case 2).
-/

public section

namespace Papers.arxiv_2212_11031

open MeasureTheory ProbabilityTheory Matrix InnerProductSpace Filter
open scoped InnerProductSpace BigOperators ENNReal NNReal MatrixOrder Matrix.Norms.L2Operator
  Topology

section RemarkEffDim

private lemma summable_ite_ge {g : ℕ → ℝ} (hg : Summable g) (m : ℕ) :
    Summable fun j : ℕ ↦ if m ≤ j then g j else 0 :=
  (hg.indicator {j : ℕ | m ≤ j}).congr fun j ↦ by simp [Set.indicator]

private lemma tsum_ite_ge_eq_sum_Ico_add_tsum {g : ℕ → ℝ} (hg : Summable g) {k m : ℕ}
    (hkm : k ≤ m) :
    (∑' j : ℕ, if k ≤ j then g j else 0) =
      (∑ j ∈ Finset.Ico k m, g j) + ∑' j : ℕ, if m ≤ j then g j else 0 := by
  have h1 : Summable fun j : ℕ ↦ if j ∈ Finset.Ico k m then g j else 0 :=
    summable_of_ne_finset_zero (s := Finset.Ico k m) fun j hj ↦ by simp [hj]
  have hpt : (fun j : ℕ ↦ if k ≤ j then g j else 0) =
      fun j : ℕ ↦ (if j ∈ Finset.Ico k m then g j else 0) + (if m ≤ j then g j else 0) := by
    ext j; simp only [Finset.mem_Ico]
    by_cases hjm : m ≤ j
    · simp [hkm.trans hjm, hjm]
    · by_cases hjk : k ≤ j <;> simp [hjk, hjm, not_le.mp hjm]
  rw [hpt, Summable.tsum_add h1 (summable_ite_ge hg m),
    tsum_eq_sum (s := Finset.Ico k m) fun j hj ↦ by simp [hj]]
  exact congrArg (· + _) (Finset.sum_congr rfl fun j hj ↦ by simp [hj])

private lemma summable_inner_sq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (f : Lp ℝ 2 μ) :
    Summable fun j : ℕ ↦ ⟪f, b j⟫_ℝ ^ 2 :=
  ((b.repr f).2.summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).congr fun j ↦ by
    rw [show (2 : ℝ≥0∞).toReal = 2 by norm_num, Real.rpow_two, b.repr_apply_apply,
      real_inner_comm, Real.norm_eq_abs, sq_abs]

private lemma norm_sq_eq_tsum_inner_sq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (f : Lp ℝ 2 μ) :
    ‖f‖ ^ 2 = ∑' j : ℕ, ⟪f, b j⟫_ℝ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) (b.repr f)
  rw [show (2 : ℝ≥0∞).toReal = 2 by norm_num, Real.rpow_two, b.repr.norm_map] at h
  exact h.trans <| tsum_congr fun j ↦ by
    rw [b.repr_apply_apply, real_inner_comm, Real.norm_eq_abs, Real.rpow_two, sq_abs]

/-- **Shrinkage weight equivalence** (eq. `e:nuasymp`, left):
$\frac{1 \wedge n\lambda_j}{\sigma^2 + 1} \le \nu_j \le \max(1, \sigma^{-2})(1 \wedge n\lambda_j)$.
-/
theorem nuWeight_asymp {lam : ℕ → ℝ} {σ : ℝ} (hσ : 0 < σ) (n j : ℕ) (hlam : 0 ≤ lam j) :
    min 1 ((n : ℝ) * lam j) / (σ ^ 2 + 1) ≤ nuWeight lam σ n j ∧
      nuWeight lam σ n j ≤ max 1 (σ⁻¹ ^ 2) * min 1 ((n : ℝ) * lam j) := by
  set x : ℝ := (n : ℝ) * lam j; have hx : 0 ≤ x := mul_nonneg (Nat.cast_nonneg n) hlam
  have hs : 0 < σ ^ 2 := sq_pos_of_pos hσ; have hden : 0 < σ ^ 2 + x := by linarith
  rw [nuWeight_def]
  change min 1 x / (σ ^ 2 + 1) ≤ x / (σ ^ 2 + x) ∧ x / (σ ^ 2 + x) ≤ max 1 (σ⁻¹ ^ 2) * min 1 x
  by_cases h1 : x ≤ 1
  · rw [min_eq_right h1]
    exact ⟨div_le_div_of_nonneg_left hx hden (by linarith),
      ((div_le_div_of_nonneg_left hx hs (by linarith)).trans_eq
        (by rw [inv_pow, div_eq_inv_mul])).trans
        (mul_le_mul_of_nonneg_right (le_max_right 1 (σ⁻¹ ^ 2)) hx)⟩
  · rw [min_eq_left (le_of_not_ge h1), mul_one]
    exact ⟨(div_le_div_iff₀ (by linarith) hden).mpr (by nlinarith),
      ((div_le_one hden).mpr (by linarith)).trans (le_max_left 1 (σ⁻¹ ^ 2))⟩

/-- **Complementary shrinkage weight equivalence** (eq. `e:nuasymp`, right, guarding
$\lambda_j = 0$): $\frac{\sigma^2}{\sigma^2 + 1} (1 \wedge (n\lambda_j)^{-1}) \le 1 - \nu_j \le
\max(1, \sigma^2)(1 \wedge (n\lambda_j)^{-1})$. -/
theorem one_sub_nuWeight_asymp {lam : ℕ → ℝ} {σ : ℝ} (hσ : 0 < σ) (n j : ℕ) (hlam : 0 ≤ lam j) :
    σ ^ 2 / (σ ^ 2 + 1) * (if 1 ≤ (n : ℝ) * lam j then ((n : ℝ) * lam j)⁻¹ else 1) ≤
        1 - nuWeight lam σ n j ∧
      1 - nuWeight lam σ n j ≤
        max 1 (σ ^ 2) * (if 1 ≤ (n : ℝ) * lam j then ((n : ℝ) * lam j)⁻¹ else 1) := by
  set x : ℝ := (n : ℝ) * lam j; have hx : 0 ≤ x := mul_nonneg (Nat.cast_nonneg n) hlam
  have hs : 0 < σ ^ 2 := sq_pos_of_pos hσ; have hden : 0 < σ ^ 2 + x := by linarith
  have hsub : 1 - nuWeight lam σ n j = σ ^ 2 / (σ ^ 2 + x) := by
    rw [nuWeight_def]; change 1 - x / (σ ^ 2 + x) = _; field_simp [hden.ne']; ring
  rw [hsub]
  change σ ^ 2 / (σ ^ 2 + 1) * (if 1 ≤ x then x⁻¹ else 1) ≤ σ ^ 2 / (σ ^ 2 + x) ∧
    σ ^ 2 / (σ ^ 2 + x) ≤ max 1 (σ ^ 2) * (if 1 ≤ x then x⁻¹ else 1)
  split_ifs with hx1
  · have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx1
    refine ⟨?_, ((div_le_div_of_nonneg_left hs.le hxpos (by linarith)).trans_eq
        (div_eq_mul_inv _ _)).trans
      (mul_le_mul_of_nonneg_right (le_max_right 1 (σ ^ 2)) (inv_nonneg.mpr hx))⟩
    rw [← div_eq_mul_inv, div_div, div_le_div_iff₀ (mul_pos (by linarith) hxpos) hden]
    exact mul_le_mul_of_nonneg_left (by nlinarith) hs.le
  · rw [mul_one, mul_one]
    exact ⟨div_le_div_of_nonneg_left hs.le hden (by linarith [not_le.mp hx1]),
      ((div_le_one hden).mpr (by linarith)).trans (le_max_left 1 (σ ^ 2))⟩

/-- **Elbow index** $J_n$ (eq. `e:fd`, 0-indexed count of indices $j$ with $n\lambda_j \ge 1$):
for antitone summable `lam`, `j < elbowIndex lam n ↔ 1 ≤ n * lam j`. -/
noncomputable def elbowIndex (lam : ℕ → ℝ) (n : ℕ) : ℕ :=
  @dite _ (∃ k : ℕ, (n : ℝ) * lam k < 1) (Classical.propDecidable _)
    (fun h ↦ Nat.find h) (fun _ ↦ 0)

lemma elbowIndex_def (lam : ℕ → ℝ) (n : ℕ) :
    elbowIndex lam n = @dite _ (∃ k : ℕ, (n : ℝ) * lam k < 1) (Classical.propDecidable _)
      (fun h ↦ Nat.find h) (fun _ ↦ 0) := by rfl

/-- Characterization of `elbowIndex` for antitone summable eigenvalues:
`j < elbowIndex lam n ↔ 1 ≤ (n : ℝ) * lam j`. -/
theorem lt_elbowIndex_iff {lam : ℕ → ℝ} (hlam_anti : Antitone lam)
    (hlam_sum : Summable lam) (n j : ℕ) :
    j < elbowIndex lam n ↔ 1 ≤ (n : ℝ) * lam j := by
  have hex : ∃ k : ℕ, (n : ℝ) * lam k < 1 :=
    ((by simpa using hlam_sum.tendsto_atTop_zero.const_mul (n : ℝ) :
      Tendsto (fun k : ℕ ↦ (n : ℝ) * lam k) atTop (𝓝 0)).eventually
      (gt_mem_nhds zero_lt_one)).exists
  rw [show elbowIndex lam n = Nat.find hex from dite_eq_left hex]
  refine ⟨fun hj ↦ not_lt.mp (Nat.find_min hex hj), fun hge ↦ by
    by_contra hnot; linarith [Nat.find_spec hex,
      mul_le_mul_of_nonneg_left (hlam_anti (not_lt.mp hnot)) (Nat.cast_nonneg n)]⟩

private lemma mul_sum_bounds {ι : Type*} {s : Finset ι} {c₁ c₂ : ℝ} {f g : ι → ℝ}
    (h : ∀ j ∈ s, c₁ * f j ≤ g j ∧ g j ≤ c₂ * f j) :
    c₁ * ∑ j ∈ s, f j ≤ ∑ j ∈ s, g j ∧ ∑ j ∈ s, g j ≤ c₂ * ∑ j ∈ s, f j := by
  simp_rw [Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun j hj ↦ (h j hj).1, Finset.sum_le_sum fun j hj ↦ (h j hj).2⟩

private lemma range_avg_bounds {k : ℕ} {c₁ c₂ n : ℝ} {f : ℕ → ℝ} (hn : 0 < n)
    (h : ∀ j ∈ Finset.range k, c₁ ≤ f j ∧ f j ≤ c₂) :
    c₁ * ((k : ℝ) / n) ≤ n⁻¹ * ∑ j ∈ Finset.range k, f j ∧
      n⁻¹ * ∑ j ∈ Finset.range k, f j ≤ c₂ * ((k : ℝ) / n) := by
  have h1 : (k : ℝ) * c₁ ≤ ∑ j ∈ Finset.range k, f j := by
    simpa using Finset.sum_le_sum (s := Finset.range k) fun j hj ↦ (h j hj).1
  have h2 : ∑ j ∈ Finset.range k, f j ≤ (k : ℝ) * c₂ := by
    simpa using Finset.sum_le_sum (s := Finset.range k) fun j hj ↦ (h j hj).2
  exact ⟨(by ring : c₁ * ((k : ℝ) / n) = n⁻¹ * ((k : ℝ) * c₁)) ▸
      mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hn.le),
    (mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hn.le)).trans_eq (by ring)⟩

/-- **Effective-dimension equivalence for the squared bias $B_n$** (eq. `e:fdbias`, Remark
`r:effdim`) with explicit positive constants depending only on $\sigma$. -/
theorem biasTerm_asymp {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) {lam : ℕ → ℝ} (hlam_anti : Antitone lam)
    (hlam_nn : ∀ j, 0 ≤ lam j) (hlam_sum : Summable lam) {σ : ℝ} (hσ : 0 < σ)
    (n m : ℕ) (f₀ : Lp ℝ 2 μ) :
    let k := min m (elbowIndex lam n)
    let rhs :=
      (∑ j ∈ Finset.range k, ((n : ℝ) * lam j)⁻¹ ^ 2 * ⟪f₀, b j⟫_ℝ ^ 2) +
        ∑' j : ℕ, if k ≤ j then ⟪f₀, b j⟫_ℝ ^ 2 else 0
    (σ ^ 2 / (σ ^ 2 + 1)) ^ 2 * rhs ≤ biasTerm b lam σ n m f₀ ∧
      biasTerm b lam σ n m f₀ ≤ (max 1 (σ ^ 2)) ^ 2 * rhs := by
  intro k rhs; set c₁ : ℝ := σ ^ 2 / (σ ^ 2 + 1); set c₂ : ℝ := max 1 (σ ^ 2)
  have hkm : k ≤ m := min_le_left _ _; have hc₁_nn : 0 ≤ c₁ := by positivity
  have hc₁_sq_le : c₁ ^ 2 ≤ 1 := by
    have : c₁ ≤ 1 := (div_le_one (by positivity : 0 < σ ^ 2 + 1)).mpr (by linarith); nlinarith
  have hc₂_sq_ge : 1 ≤ c₂ ^ 2 := by have : 1 ≤ c₂ := le_max_left 1 (σ ^ 2); nlinarith
  have hA := mul_sum_bounds (s := Finset.range k) (c₁ := c₁ ^ 2) (c₂ := c₂ ^ 2)
    (f := fun j ↦ ((n : ℝ) * lam j)⁻¹ ^ 2 * ⟪f₀, b j⟫_ℝ ^ 2)
    (g := fun j ↦ (1 - nuWeight lam σ n j) ^ 2 * ⟪f₀, b j⟫_ℝ ^ 2) fun j hj ↦ by
      have hge1 := (lt_elbowIndex_iff hlam_anti hlam_sum n j).mp
        ((Finset.mem_range.mp hj).trans_le (min_le_right m (elbowIndex lam n)))
      obtain ⟨hlo, hhi⟩ := one_sub_nuWeight_asymp hσ n j (hlam_nn j)
      rw [ite_eq_left hge1] at hlo hhi
      have hnn : 0 ≤ c₁ * ((n : ℝ) * lam j)⁻¹ := by positivity
      exact ⟨(mul_assoc (c₁ ^ 2) _ _).symm ▸ mul_le_mul_of_nonneg_right
          (mul_pow c₁ _ 2 ▸ sq_le_sq' (by linarith) hlo) (sq_nonneg _),
        (mul_assoc (c₂ ^ 2) _ _).symm ▸ mul_le_mul_of_nonneg_right
          (mul_pow c₂ _ 2 ▸ sq_le_sq' (by linarith [hnn.trans hlo]) hhi) (sq_nonneg _)⟩
  have hB := mul_sum_bounds (s := Finset.Ico k m) (c₁ := c₁ ^ 2) (c₂ := c₂ ^ 2)
    (f := fun j ↦ ⟪f₀, b j⟫_ℝ ^ 2)
    (g := fun j ↦ (1 - nuWeight lam σ n j) ^ 2 * ⟪f₀, b j⟫_ℝ ^ 2) fun j hj ↦ by
      have hjm := (Finset.mem_Ico.mp hj).2; have hjk := (Finset.mem_Ico.mp hj).1
      obtain ⟨hlo, hhi⟩ := one_sub_nuWeight_asymp hσ n j (hlam_nn j)
      rw [ite_eq_right ((lt_elbowIndex_iff hlam_anti hlam_sum n j).not.mp
        (not_lt.mpr (by omega))), mul_one] at hlo hhi
      exact ⟨mul_le_mul_of_nonneg_right (sq_le_sq' (by linarith) hlo) (sq_nonneg _),
        mul_le_mul_of_nonneg_right (sq_le_sq' (by linarith [hc₁_nn.trans hlo]) hhi) (sq_nonneg _)⟩
  have htail_nn : 0 ≤ ∑' j : ℕ, if m ≤ j then ⟪f₀, b j⟫_ℝ ^ 2 else 0 :=
    tsum_nonneg fun j ↦ by split_ifs <;> positivity
  rw [biasTerm_def, ← Finset.sum_range_add_sum_Ico _ hkm]
  dsimp only [rhs]; rw [tsum_ite_ge_eq_sum_Ico_add_tsum (summable_inner_sq b f₀) hkm]
  exact ⟨by linarith [hA.1, hB.1, mul_le_of_le_one_left htail_nn hc₁_sq_le],
    by linarith [hA.2, hB.2, le_mul_of_one_le_left htail_nn hc₂_sq_ge]⟩

/-- **Effective-dimension equivalence for the posterior spread $V_n$** (eq. `e:fdvar`, left,
Remark `r:effdim`) with explicit positive constants depending only on $\sigma$. -/
theorem spreadTerm_asymp {lam : ℕ → ℝ} (hlam_anti : Antitone lam) (hlam_nn : ∀ j, 0 ≤ lam j)
    (hlam_sum : Summable lam) {σ : ℝ} (hσ : 0 < σ) {n : ℕ} (hn : 0 < n) (m : ℕ) :
    let k := min m (elbowIndex lam n)
    let rhs := (k : ℝ) / (n : ℝ) + ∑' j : ℕ, if k ≤ j then lam j else 0
    (σ ^ 2 + 1)⁻¹ * rhs ≤ spreadTerm lam σ n m ∧
      spreadTerm lam σ n m ≤ max 1 (σ⁻¹ ^ 2) * rhs := by
  intro k rhs; set c₁ : ℝ := (σ ^ 2 + 1)⁻¹; set c₂ : ℝ := max 1 (σ⁻¹ ^ 2)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn; have hkm : k ≤ m := min_le_left _ _
  have hA := range_avg_bounds (k := k) (c₁ := c₁) (c₂ := c₂) (f := nuWeight lam σ n) hn_pos
    fun j hj ↦ by
      have hge1 := (lt_elbowIndex_iff hlam_anti hlam_sum n j).mp
        ((Finset.mem_range.mp hj).trans_le (min_le_right m (elbowIndex lam n)))
      obtain ⟨hlo, hhi⟩ := nuWeight_asymp hσ n j (hlam_nn j)
      rw [min_eq_left hge1, one_div] at hlo; rw [min_eq_left hge1, mul_one] at hhi; exact ⟨hlo, hhi⟩
  have hB := mul_sum_bounds (s := Finset.Ico k m) (c₁ := c₁) (c₂ := c₂) (f := lam)
    (g := fun j ↦ (n : ℝ)⁻¹ * nuWeight lam σ n j) fun j hj ↦ by
      have hjm := (Finset.mem_Ico.mp hj).2; have hjk := (Finset.mem_Ico.mp hj).1
      have hlt1 : (n : ℝ) * lam j < 1 :=
        not_le.mp ((lt_elbowIndex_iff hlam_anti hlam_sum n j).not.mp (not_lt.mpr (by omega)))
      obtain ⟨hlo, hhi⟩ := nuWeight_asymp hσ n j (hlam_nn j)
      rw [min_eq_right hlt1.le] at hlo hhi
      exact ⟨(by dsimp only [c₁]; field_simp [hn_pos.ne'] :
          c₁ * lam j = (n : ℝ)⁻¹ * ((n : ℝ) * lam j / (σ ^ 2 + 1))) ▸
          mul_le_mul_of_nonneg_left hlo (inv_nonneg.mpr hn_pos.le),
        (mul_le_mul_of_nonneg_left hhi (inv_nonneg.mpr hn_pos.le)).trans_eq <| by
          rw [← mul_assoc, mul_comm (n : ℝ)⁻¹ c₂, mul_assoc, inv_mul_cancel_left₀ hn_pos.ne']⟩
  have htail_nn : 0 ≤ ∑' j : ℕ, if m ≤ j then lam j else 0 :=
    tsum_nonneg fun j ↦ by split_ifs <;> [exact hlam_nn j; exact le_rfl]
  have hc₁_le : c₁ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [sq_nonneg σ])
  rw [← Finset.mul_sum] at hB
  rw [spreadTerm_def, ← Finset.sum_range_add_sum_Ico _ hkm, mul_add]
  simp_rw [tailEigenvalues_apply]; dsimp only [rhs]
  rw [tsum_ite_ge_eq_sum_Ico_add_tsum hlam_sum hkm]
  exact ⟨by linarith [hA.1, hB.1, mul_le_of_le_one_left htail_nn hc₁_le],
    by linarith [hA.2, hB.2, le_mul_of_one_le_left htail_nn (le_max_left 1 (σ⁻¹ ^ 2))]⟩

/-- **Effective-dimension equivalence for the posterior mean variance $W_n$** (eq. `e:fdvar`,
right, Remark `r:effdim`, repaired to $j > J_n$, i.e. `j ∈ Finset.Ico (elbowIndex lam n) m`)
with explicit positive constants depending only on $\sigma$. -/
theorem varTerm_asymp {lam : ℕ → ℝ} (hlam_anti : Antitone lam) (hlam_nn : ∀ j, 0 ≤ lam j)
    (hlam_sum : Summable lam) {σ : ℝ} (hσ : 0 < σ) {n : ℕ} (hn : 0 < n) (m : ℕ) :
    let rhs :=
      (min m (elbowIndex lam n) : ℝ) / (n : ℝ) +
        (n : ℝ) * ∑ j ∈ Finset.Ico (elbowIndex lam n) m, (lam j) ^ 2
    ((σ ^ 2 + 1)⁻¹) ^ 2 * rhs ≤ varTerm lam σ n m ∧
      varTerm lam σ n m ≤ (max 1 (σ⁻¹ ^ 2)) ^ 2 * rhs := by
  intro rhs; set k := min m (elbowIndex lam n)
  set c₁ : ℝ := (σ ^ 2 + 1)⁻¹; set c₂ : ℝ := max 1 (σ⁻¹ ^ 2)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn; have hc₁_nn : 0 ≤ c₁ := by positivity
  have hkm : k ≤ m := min_le_left _ _
  have hIco_eq : Finset.Ico k m = Finset.Ico (elbowIndex lam n) m := by
    ext j; simp only [Finset.mem_Ico, k]; omega
  have hA := range_avg_bounds (k := k) (c₁ := c₁ ^ 2) (c₂ := c₂ ^ 2)
    (f := fun j ↦ (nuWeight lam σ n j) ^ 2) hn_pos fun j hj ↦ by
      have hge1 := (lt_elbowIndex_iff hlam_anti hlam_sum n j).mp
        ((Finset.mem_range.mp hj).trans_le (min_le_right m (elbowIndex lam n)))
      obtain ⟨hlo, hhi⟩ := nuWeight_asymp hσ n j (hlam_nn j)
      rw [min_eq_left hge1, one_div] at hlo; rw [min_eq_left hge1, mul_one] at hhi
      exact ⟨sq_le_sq' (by linarith) hlo, sq_le_sq' (by linarith [hc₁_nn.trans hlo]) hhi⟩
  have hB := mul_sum_bounds (s := Finset.Ico (elbowIndex lam n) m) (c₁ := c₁ ^ 2) (c₂ := c₂ ^ 2)
    (f := fun j ↦ (n : ℝ) * (lam j) ^ 2) (g := fun j ↦ (n : ℝ)⁻¹ * (nuWeight lam σ n j) ^ 2)
    fun j hj ↦ by
      have hlt1 : (n : ℝ) * lam j < 1 := not_le.mp
        ((lt_elbowIndex_iff hlam_anti hlam_sum n j).not.mp (not_lt.mpr (Finset.mem_Ico.mp hj).1))
      obtain ⟨hlo, hhi⟩ := nuWeight_asymp hσ n j (hlam_nn j)
      rw [min_eq_right hlt1.le] at hlo hhi
      have hlo' : c₁ * ((n : ℝ) * lam j) ≤ nuWeight lam σ n j := by
        simpa only [c₁, div_eq_inv_mul] using hlo
      have hnn : 0 ≤ c₁ * ((n : ℝ) * lam j) := by positivity [hlam_nn j]
      exact ⟨(by field_simp [hn_pos.ne'] :
          c₁ ^ 2 * ((n : ℝ) * (lam j) ^ 2) = (n : ℝ)⁻¹ * (c₁ ^ 2 * ((n : ℝ) * lam j) ^ 2)) ▸
          mul_le_mul_of_nonneg_left (mul_pow c₁ _ 2 ▸ sq_le_sq' (by linarith) hlo')
            (inv_nonneg.mpr hn_pos.le),
        (mul_le_mul_of_nonneg_left (mul_pow c₂ _ 2 ▸ sq_le_sq' (by linarith [hnn.trans hlo']) hhi)
          (inv_nonneg.mpr hn_pos.le)).trans_eq (by field_simp [hn_pos.ne'])⟩
  rw [← Finset.mul_sum, ← Finset.mul_sum] at hB
  rw [varTerm_def, ← Finset.sum_range_add_sum_Ico _ hkm, hIco_eq, mul_add]
  dsimp only [rhs]; rw [show (min m (elbowIndex lam n) : ℝ) = (k : ℝ) by simp [k]]
  exact ⟨by linarith [hA.1, hB.1], by linarith [hA.2, hB.2]⟩

/-- **Errata #2 counterexample** (Remark `r:effdim`, eq. `e:fdvar`): for $\lambda_j = 2^{-2^j}$,
$\sigma = 1$, $n_k = 2^{2^{k+1}} - 1$, $m_k = k + 2$, the standing condition
$m_k^2 \log n_k / n_k \to 0$ holds and `elbowIndex lam (n k) = k + 1`, yet the literal eq. `e:fdvar`
variance formula starting at 1-indexed $j = J_n$ stays $\ge 1/2$ while $W_{n_k} \to 0$. -/
theorem errata_remark_effdim_varTerm_off_by_one :
    let lam : ℕ → ℝ := fun j ↦ (1 / 2 : ℝ) ^ (2 ^ j)
    let n : ℕ → ℕ := fun k ↦ 2 ^ (2 ^ (k + 1)) - 1
    let m : ℕ → ℕ := fun k ↦ k + 2
    let litRHS : ℕ → ℝ := fun k ↦
      (min (m k) (elbowIndex lam (n k)) : ℝ) / (n k : ℝ) +
        (n k : ℝ) * ∑ j ∈ Finset.Ico (elbowIndex lam (n k) - 1) (m k), (lam j) ^ 2
    StrictAnti lam ∧ (∀ j, 0 < lam j) ∧ Summable lam ∧
      Tendsto (fun k ↦ (m k : ℝ) ^ 2 * Real.log (n k) / (n k : ℝ)) atTop (𝓝 0) ∧
      (∀ k, 1 ≤ k → elbowIndex lam (n k) = k + 1) ∧
      (∀ k, 1 ≤ k → (1 / 2 : ℝ) ≤ litRHS k) ∧
      Tendsto (fun k ↦ varTerm lam 1 (n k) (m k)) atTop (𝓝 0) ∧
      ¬ ∃ C > 0, ∀ᶠ k in atTop, litRHS k ≤ C * varTerm lam 1 (n k) (m k) := by
  intro lam n m litRHS
  have hanti : StrictAnti lam := fun i j hij ↦
    pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (Nat.pow_lt_pow_right (by norm_num) hij)
  have hpos : ∀ j, 0 < lam j := fun j ↦ by dsimp only [lam]; positivity
  have hsum : Summable lam := Summable.of_nonneg_of_le (fun j ↦ (hpos j).le)
    (fun j ↦ pow_le_pow_of_le_one (by norm_num) (by norm_num) Nat.lt_two_pow_self.le)
    (summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
  have hM_ge : ∀ k : ℕ, k + 2 ≤ 2 ^ (k + 1) := fun k ↦ by
    induction k with | zero => norm_num | succ k ih => rw [pow_succ]; omega
  have hnk_cast : ∀ k : ℕ, (n k : ℝ) = (2 : ℝ) ^ (2 ^ (k + 1)) - 1 := fun k ↦ by
    dsimp only [n]; rw [Nat.cast_sub Nat.one_le_two_pow]; norm_cast
  have hpow4 : ∀ k : ℕ, (4 : ℝ) ≤ (2 : ℝ) ^ (2 ^ (k + 1)) := fun k ↦ by
    simpa [show (2 : ℝ) ^ (2 : ℕ) = 4 by norm_num] using
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by have := hM_ge k; omega : 2 ≤ 2 ^ (k + 1))
  have hnk_ge_half : ∀ k : ℕ, (2 : ℝ) ^ (2 ^ (k + 1)) / 2 ≤ (n k : ℝ) := fun k ↦ by
    rw [hnk_cast]; linarith [hpow4 k]
  have hpow_atTop : Tendsto (fun k : ℕ ↦ 2 ^ (k + 1)) atTop atTop :=
    tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun k hk ↦ by have := hM_ge k; omega⟩
  have hratio_zero : Tendsto (fun k ↦ (m k : ℝ) ^ 2 * Real.log (n k) / (n k : ℝ))
      atTop (𝓝 0) := by
    refine squeeze_zero (fun k ↦ div_nonneg (mul_nonneg (sq_nonneg _)
        (Real.log_nonneg (by linarith [hnk_ge_half k, hpow4 k])))
        (by linarith [hnk_ge_half k, hpow4 k])) (fun k ↦ ?_)
      (by simpa only [Function.comp_def, mul_div_assoc, mul_zero] using
        ((tendsto_pow_const_div_const_pow_of_one_lt 3 (by norm_num : (1 : ℝ) < 2)).comp
          hpow_atTop).const_mul 2)
    set M : ℕ := 2 ^ (k + 1)
    have hlog_le : Real.log (n k : ℝ) ≤ (M : ℝ) := by
      have hlog2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      have h1 := (Real.log_le_log (by linarith [hnk_ge_half k, hpow4 k])
        (by rw [hnk_cast]; linarith : (n k : ℝ) ≤ (2 : ℝ) ^ M)).trans_eq (Real.log_pow 2 M)
      nlinarith [Nat.cast_nonneg (α := ℝ) M]
    have hnum : (m k : ℝ) ^ 2 * Real.log (n k : ℝ) ≤ (M : ℝ) ^ 3 :=
      (mul_le_mul (sq_le_sq' (b := (M : ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) (m k)])
        (by exact_mod_cast hM_ge k)) hlog_le
        (Real.log_nonneg (by linarith [hnk_ge_half k, hpow4 k])) (sq_nonneg _)).trans_eq (by ring)
    exact (div_le_div₀ (by positivity) hnum (by positivity) (hnk_ge_half k)).trans_eq (by ring)
  have helb : ∀ k, 1 ≤ k → elbowIndex lam (n k) = k + 1 := fun k hk ↦ by
    have hlt_iff := lt_elbowIndex_iff hanti.antitone hsum (n k)
    have hge_k : 1 ≤ (n k : ℝ) * lam k := by
      rw [hnk_cast, show (2 : ℝ) ^ (2 ^ (k + 1)) = ((2 : ℝ) ^ (2 ^ k)) ^ 2 by
        rw [← pow_mul, pow_succ]]
      dsimp only [lam]; rw [one_div, inv_pow, ← div_eq_mul_inv, one_le_div (by positivity)]
      have h2k : (2 : ℝ) ≤ (2 : ℝ) ^ (2 ^ k) := by
        simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.one_le_two_pow (n := k))
      nlinarith
    have hlt_succ : ¬ 1 ≤ (n k : ℝ) * lam (k + 1) := by
      rw [hnk_cast]; dsimp only [lam]
      rw [one_div, inv_pow, ← div_eq_mul_inv, not_le, div_lt_one (by positivity)]; linarith
    have := (hlt_iff k).mpr hge_k; have := (hlt_iff (k + 1)).not.mpr hlt_succ; omega
  have hlit_ge : ∀ k, 1 ≤ k → (1 / 2 : ℝ) ≤ litRHS k := fun k hk ↦ by
    dsimp only [litRHS]; rw [helb k hk, Nat.add_sub_cancel]
    have h2 : (1 / 2 : ℝ) ≤ (n k : ℝ) * (lam k) ^ 2 := by
      rw [show (lam k) ^ 2 = ((2 : ℝ) ^ (2 ^ (k + 1)))⁻¹ by
          dsimp only [lam]; rw [one_div, ← pow_mul, pow_succ, inv_pow],
        ← div_eq_mul_inv, div_le_div_iff₀ (by norm_num) (by positivity)]
      linarith [hnk_ge_half k]
    have h1 : 0 ≤ (min (m k : ℝ) (k + 1 : ℝ)) / (n k : ℝ) := by positivity
    simpa only [zero_add, Nat.cast_min, Nat.cast_add, Nat.cast_one] using
      add_le_add h1 (h2.trans (mul_le_mul_of_nonneg_left (Finset.single_le_sum
        (f := fun j ↦ (lam j) ^ 2) (fun _ _ ↦ sq_nonneg _)
        (Finset.mem_Ico.mpr ⟨le_rfl, by dsimp only [m]; omega⟩)) (Nat.cast_nonneg _)))
  have hvar_zero : Tendsto (fun k ↦ varTerm lam 1 (n k) (m k)) atTop (𝓝 0) := by
    refine squeeze_zero (fun k ↦ varTerm_nonneg lam 1 (n k) (m k)) (fun k ↦ ?_)
      (by simpa only [Function.comp_def, pow_one, mul_div_assoc, mul_zero] using
        ((tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1 : ℝ) < 2)).comp
          hpow_atTop).const_mul 2)
    rw [varTerm_def, ← div_eq_inv_mul]
    have hsum_le : ∑ j ∈ Finset.range (m k), (nuWeight lam 1 (n k) j) ^ 2 ≤ (m k : ℝ) := by
      simpa using Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) (s := Finset.range (m k)) fun j _ ↦ by
        have := nuWeight_nonneg (fun i ↦ (hpos i).le) 1 (n k) j
        have := nuWeight_le_one (fun i ↦ (hpos i).le) 1 (n k) j; nlinarith
    exact (div_le_div₀ (Nat.cast_nonneg _) (hsum_le.trans (by exact_mod_cast hM_ge k))
      (by positivity) (hnk_ge_half k)).trans_eq (by ring)
  refine ⟨hanti, hpos, hsum, hratio_zero, helb, hlit_ge, hvar_zero, fun ⟨C, _, hbd⟩ ↦ ?_⟩
  obtain ⟨k, hk1, hkle, hklt⟩ := ((eventually_ge_atTop 1).and (hbd.and
    ((by simpa using hvar_zero.const_mul C : Tendsto (fun k ↦ C * varTerm lam 1 (n k) (m k))
      atTop (𝓝 0)).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))))).exists
  linarith [hlit_ge k hk1]

end RemarkEffDim

section LacunarySobolev

private lemma summable_two_rpow_neg {c : ℝ} (hc : c < 0) :
    Summable fun k : ℕ ↦ ((2 : ℝ) ^ c) ^ k :=
  summable_geometric_of_lt_one (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _).le
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) hc)

private lemma two_pow_sub_one_injective : Function.Injective (fun k : ℕ ↦ 2 ^ k - 1) := by
  intro a b hab; change 2 ^ a - 1 = 2 ^ b - 1 at hab
  have ha : 1 ≤ 2 ^ a := Nat.one_le_two_pow; have hb : 1 ≤ 2 ^ b := Nat.one_le_two_pow
  exact Nat.pow_right_injective (by norm_num : 2 ≤ 2) (by omega : 2 ^ a = 2 ^ b)

private lemma two_pow_log_eq_iff (j : ℕ) :
    2 ^ Nat.log 2 (j + 1) = j + 1 ↔ ∃ k : ℕ, 2 ^ k - 1 = j := by
  refine ⟨fun h ↦ ⟨Nat.log 2 (j + 1), by omega⟩, fun ⟨k, hk⟩ ↦ ?_⟩
  subst hk; have := Nat.one_le_two_pow (n := k)
  rw [show 2 ^ k - 1 + 1 = 2 ^ k by omega, Nat.log_pow (by norm_num : 1 < 2)]

/-- Spectral coefficients of the dyadic lacunary test function: `2 ^ (-q * k)` at indices
`j = 2 ^ k - 1` and `0` elsewhere. -/
noncomputable def lacunaryCoeff (q : ℝ) (j : ℕ) : ℝ :=
  if 2 ^ Nat.log 2 (j + 1) = j + 1 then (2 : ℝ) ^ (-q * (Nat.log 2 (j + 1) : ℝ)) else 0

lemma lacunaryCoeff_def (q : ℝ) (j : ℕ) :
    lacunaryCoeff q j = if 2 ^ Nat.log 2 (j + 1) = j + 1 then
      (2 : ℝ) ^ (-q * (Nat.log 2 (j + 1) : ℝ)) else 0 := by rfl

lemma lacunaryCoeff_pow (q : ℝ) (k : ℕ) :
    lacunaryCoeff q (2 ^ k - 1) = (2 : ℝ) ^ (-q * (k : ℝ)) := by
  have := Nat.one_le_two_pow (n := k)
  rw [lacunaryCoeff_def, show 2 ^ k - 1 + 1 = 2 ^ k by omega,
    Nat.log_pow (by norm_num : 1 < 2), ite_eq_left rfl]

lemma lacunaryCoeff_of_ne (q : ℝ) {j : ℕ} (hj : ∀ k : ℕ, j ≠ 2 ^ k - 1) :
    lacunaryCoeff q j = 0 :=
  lacunaryCoeff_def q j ▸ ite_eq_right fun h ↦ by
    obtain ⟨k, hk⟩ := (two_pow_log_eq_iff j).mp h; exact hj k hk.symm

private lemma memℓp_lacunaryCoeff {q : ℝ} (hq : 0 < q) : Memℓp (lacunaryCoeff q) 2 := by
  refine memℓp_gen ?_; rw [show (2 : ℝ≥0∞).toReal = 2 by norm_num]
  refine (two_pow_sub_one_injective.summable_iff fun j hj ↦ by
    rw [lacunaryCoeff_of_ne q (fun k hk ↦ hj ⟨k, hk.symm⟩)]; simp).mp ?_
  exact (summable_two_rpow_neg (by linarith : -2 * q < 0)).congr fun k ↦ by
    dsimp only [Function.comp_apply]
    rw [lacunaryCoeff_pow, Real.norm_of_nonneg (Real.rpow_nonneg (by norm_num) _), Real.rpow_two,
      ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num)]; congr 1; ring

/-- Pointwise dyadic lacunary series
$f_0(x) = \sum_{k=0}^\infty 2^{-qk} \varphi_{2^k - 1}(x)$ on $\mathcal{X}$. -/
noncomputable def lacunaryFun {X : Type*} (φ : ℕ → X → ℝ) (q : ℝ) (x : X) : ℝ :=
  ∑' k : ℕ, (2 : ℝ) ^ (-q * (k : ℝ)) * φ (2 ^ k - 1) x

lemma lacunaryFun_def {X : Type*} (φ : ℕ → X → ℝ) (q : ℝ) (x : X) :
    lacunaryFun φ q x = ∑' k : ℕ, (2 : ℝ) ^ (-q * (k : ℝ)) * φ (2 ^ k - 1) x := by rfl

/-- The dyadic lacunary element $f_0 = \sum_{k=0}^\infty 2^{-qk} b_{2^k - 1}$ in
$L^2(\mathcal{X}, \mu)$. -/
noncomputable def lacunaryLp {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (q : ℝ) : Lp ℝ 2 μ :=
  @dite _ (Memℓp (lacunaryCoeff q) 2) (Classical.propDecidable _)
    (fun h ↦ b.repr.symm ⟨lacunaryCoeff q, h⟩) (fun _ ↦ 0)

lemma lacunaryLp_def {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (q : ℝ) :
    lacunaryLp b q = @dite _ (Memℓp (lacunaryCoeff q) 2) (Classical.propDecidable _)
      (fun h ↦ b.repr.symm ⟨lacunaryCoeff q, h⟩) (fun _ ↦ 0) := by rfl

private lemma summable_lacunaryFun_terms {X : Type*} {φ : ℕ → X → ℝ} {Cφ q : ℝ}
    (hq : 0 < q) (hφ_bdd : ∀ j x, |φ j x| ≤ Cφ) (x : X) :
    Summable fun k : ℕ ↦ (2 : ℝ) ^ (-q * (k : ℝ)) * φ (2 ^ k - 1) x :=
  Summable.of_norm_bounded ((summable_two_rpow_neg (by linarith : -q < 0)).mul_right Cφ) fun k ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (by norm_num) _),
      ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    exact mul_le_mul_of_nonneg_left (hφ_bdd (2 ^ k - 1) x) (Real.rpow_nonneg (by norm_num) _)

/-- `lacunaryFun φ q` is measurable whenever every `φ j` is measurable and uniformly bounded
and `0 < q`. -/
theorem measurable_lacunaryFun {X : Type*} [MeasurableSpace X] {φ : ℕ → X → ℝ} {Cφ q : ℝ}
    (hq : 0 < q) (hφ_meas : ∀ j, Measurable (φ j)) (hφ_bdd : ∀ j x, |φ j x| ≤ Cφ) :
    Measurable (lacunaryFun φ q) :=
  measurable_of_tendsto_metrizable
    (f := fun N x ↦ ∑ k ∈ Finset.range N, (2 : ℝ) ^ (-q * (k : ℝ)) * φ (2 ^ k - 1) x)
    (fun N ↦ Finset.measurable_sum (Finset.range N) fun k _ ↦ (hφ_meas (2 ^ k - 1)).const_mul _)
    (tendsto_pi_nhds.mpr fun x ↦ (summable_lacunaryFun_terms hq hφ_bdd x).hasSum.tendsto_sum_nat)

/-- `lacunaryFun φ q` is uniformly bounded on $\mathcal{X}$ whenever `0 < q` and `φ` is uniformly
bounded. -/
theorem abs_lacunaryFun_le {X : Type*} {φ : ℕ → X → ℝ} {Cφ q : ℝ}
    (hq : 0 < q) (hφ_bdd : ∀ j x, |φ j x| ≤ Cφ) :
    ∃ M₀, ∀ x : X, |lacunaryFun φ q x| ≤ M₀ := by
  let M : ℝ := max Cφ 0; have hr_nn : 0 ≤ (2 : ℝ) ^ (-q) := Real.rpow_nonneg (by norm_num) _
  have hr_lt : (2 : ℝ) ^ (-q) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  refine ⟨(1 - (2 : ℝ) ^ (-q))⁻¹ * M, fun x ↦ ?_⟩
  rw [lacunaryFun_def, ← Real.norm_eq_abs]
  have hsum_norm := (summable_lacunaryFun_terms hq hφ_bdd x).norm
  refine (norm_tsum_le_tsum_norm hsum_norm).trans <|
    (hsum_norm.tsum_le_tsum (fun k ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (by norm_num) _),
        ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      exact mul_le_mul_of_nonneg_left ((hφ_bdd (2 ^ k - 1) x).trans (le_max_left Cφ 0))
        (Real.rpow_nonneg (by norm_num) _))
      ((summable_geometric_of_lt_one hr_nn hr_lt).mul_right M)).trans_eq ?_
  rw [tsum_mul_right, tsum_geometric_of_lt_one hr_nn hr_lt]

/-- Inner product of `lacunaryLp b q` with basis vector `b j` equals `lacunaryCoeff q j`. -/
theorem inner_lacunaryLp_basis {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) {q : ℝ} (hq : 0 < q) (j : ℕ) :
    ⟪lacunaryLp b q, b j⟫_ℝ = lacunaryCoeff q j := by
  have hmem := memℓp_lacunaryCoeff hq
  rw [show lacunaryLp b q = b.repr.symm ⟨lacunaryCoeff q, hmem⟩ from dite_eq_left hmem,
    real_inner_comm, ← b.repr_apply_apply, b.repr.apply_symm_apply]

/-- Inner product of `lacunaryLp b q` with `b (2 ^ k - 1)` equals `2 ^ (-q * k)`. -/
theorem inner_lacunaryLp_basis_pow {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) {q : ℝ} (hq : 0 < q) (k : ℕ) :
    ⟪lacunaryLp b q, b (2 ^ k - 1)⟫_ℝ = (2 : ℝ) ^ (-q * (k : ℝ)) :=
  (inner_lacunaryLp_basis b hq _).trans (lacunaryCoeff_pow q k)

/-- Inner product of `lacunaryLp b q` with `b j` vanishes when `j` is not of the form `2^k - 1`. -/
theorem inner_lacunaryLp_basis_of_ne {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) {q : ℝ} (hq : 0 < q) {j : ℕ}
    (hj : ∀ k : ℕ, j ≠ 2 ^ k - 1) : ⟪lacunaryLp b q, b j⟫_ℝ = 0 :=
  (inner_lacunaryLp_basis b hq _).trans (lacunaryCoeff_of_ne q hj)

/-- `lacunaryLp b q` is almost everywhere equal to the pointwise series `lacunaryFun φ q`. -/
theorem lacunaryLp_ae_eq_lacunaryFun {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) {φ : ℕ → X → ℝ} {Cφ q : ℝ} (hq : 0 < q)
    (hφ_ae : ∀ j, (b j : X → ℝ) =ᵐ[μ] φ j) (hφ_bdd : ∀ j x, |φ j x| ≤ Cφ) :
    (lacunaryLp b q : X → ℝ) =ᵐ[μ] lacunaryFun φ q := by
  let term : ℕ → Lp ℝ 2 μ := fun k ↦ (2 : ℝ) ^ (-q * (k : ℝ)) • b (2 ^ k - 1)
  have hsum_term : Summable term :=
    Summable.of_norm <| (summable_two_rpow_neg (by linarith : -q < 0)).congr fun k ↦ by
      rw [norm_smul, b.orthonormal.1, mul_one,
        Real.norm_of_nonneg (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _),
        ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have htsum_eq : ∑' k : ℕ, term k = lacunaryLp b q := by
    apply b.repr.injective; ext j
    have hinner : ⟪b j, ∑' k : ℕ, term k⟫_ℝ = ∑' k : ℕ, ⟪b j, term k⟫_ℝ :=
      ((innerSL ℝ (b j)).hasSum hsum_term.hasSum).tsum_eq.symm
    rw [b.repr_apply_apply, b.repr_apply_apply, real_inner_comm (lacunaryLp b q) (b j), hinner]
    by_cases hex : ∃ k : ℕ, 2 ^ k - 1 = j
    · obtain ⟨k₀, rfl⟩ := hex
      rw [inner_lacunaryLp_basis_pow b hq k₀, tsum_eq_single k₀]
      · simp [term, inner_smul_right, b.orthonormal.1]
      · intro k hk; simp [term, inner_smul_right,
          b.orthonormal.2 (fun h ↦ hk (two_pow_sub_one_injective h).symm)]
    · push Not at hex
      rw [inner_lacunaryLp_basis_of_ne b hq (fun k ↦ (hex k).symm)]
      have h0 : ∀ k : ℕ, ⟪b j, term k⟫_ℝ = 0 := fun k ↦ by
        simp [term, inner_smul_right, b.orthonormal.2 (hex k).symm]
      simp [h0]
  let S : ℕ → Lp ℝ 2 μ := fun N ↦ ∑ k ∈ Finset.range N, term k
  obtain ⟨ψ, hψ_mono, hψ_ae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' S (lacunaryLp b q)).mp
      (htsum_eq ▸ hsum_term.hasSum.tendsto_sum_nat))).exists_seq_tendsto_ae
  have hS_ae : ∀ N : ℕ, (S N : X → ℝ) =ᵐ[μ] fun x ↦
      ∑ k ∈ Finset.range N, (2 : ℝ) ^ (-q * (k : ℝ)) * φ (2 ^ k - 1) x := fun N ↦ by
    filter_upwards [Lp.coeFn_finsetSum (Finset.range N) term,
      (ae_ball_iff (Finset.range N).countable_toSet).mpr fun k _ ↦ by
        filter_upwards [Lp.coeFn_smul ((2 : ℝ) ^ (-q * (k : ℝ))) (b (2 ^ k - 1)),
          hφ_ae (2 ^ k - 1)] with x hx1 hx2
        simpa only [term, Pi.smul_apply, smul_eq_mul, hx2] using hx1] with x hx1 hx2
    rw [hx1, Finset.sum_apply]; exact Finset.sum_congr rfl hx2
  filter_upwards [hψ_ae, ae_all_iff.mpr hS_ae] with x hx_lim hx_S
  exact tendsto_nhds_unique (hx_lim.congr fun n ↦ hx_S (ψ n))
    ((summable_lacunaryFun_terms hq hφ_bdd x).hasSum.tendsto_sum_nat.comp hψ_mono.tendsto_atTop)

/-- Whenever $\beta / d < q$ (`0 < q`), the dyadic lacunary function `lacunaryLp b q` belongs to
the $\beta$-Sobolev space $\mathcal{S}^\beta$. -/
theorem inSobolevSpace_lacunaryLp {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) {d : ℕ} {β q : ℝ} (hq : 0 < q)
    (hβq : β / (d : ℝ) < q) : InSobolevSpace b d β (lacunaryLp b q) := by
  rw [inSobolevSpace_def]
  refine (two_pow_sub_one_injective.summable_iff fun j hj ↦ by
    rw [inner_lacunaryLp_basis_of_ne b hq (fun k hk ↦ hj ⟨k, hk.symm⟩)]; simp).mp ?_
  have hneg : 2 * β / (d : ℝ) - 2 * q < 0 := by rw [mul_div_assoc]; linarith
  exact (summable_two_rpow_neg hneg).congr fun k ↦ by
    dsimp only [Function.comp_apply]
    rw [show (((2 ^ k - 1 : ℕ) : ℝ) + 1) = (2 : ℝ) ^ k by
        rw [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]; ring,
      inner_lacunaryLp_basis_pow b hq k, ← Real.rpow_natCast (2 : ℝ) k,
      ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast ((2 : ℝ) ^ (-q * (k : ℝ))) 2,
      ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num),
      ← Real.rpow_natCast _ k, ← Real.rpow_mul (by norm_num)]; congr 1; ring

/-- Tail energy lower bound for `lacunaryLp b q`: for every $N \ge 1$,
$(2N)^{-2q} \le \sum_{j \ge N} \langle f_0, b_j\rangle^2$. -/
theorem tail_sq_lacunaryLp_ge {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) {q : ℝ} (hq : 0 < q) {N : ℕ} (hN : 1 ≤ N) :
    (2 * (N : ℝ)) ^ (-2 * q) ≤
      ∑' j : ℕ, if N ≤ j then ⟪lacunaryLp b q, b j⟫_ℝ ^ 2 else 0 := by
  let k : ℕ := Nat.log 2 N + 1
  have hN_lt : N < 2 ^ k := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) N
  have hpow_le : 2 ^ k ≤ 2 * N := by
    have := Nat.pow_log_le_self 2 (by omega : N ≠ 0); dsimp only [k]; rw [pow_succ]; omega
  have hsingle := (summable_ite_ge (summable_inner_sq b (lacunaryLp b q)) N).le_tsum (2 ^ k - 1)
    fun j _ ↦ by split_ifs <;> positivity
  rw [ite_eq_left (by omega : N ≤ 2 ^ k - 1), inner_lacunaryLp_basis_pow b hq k] at hsingle
  have hterm : ((2 : ℝ) ^ (-q * (k : ℝ))) ^ 2 = ((2 ^ k : ℕ) : ℝ) ^ (-2 * q) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num)]; congr 1; ring
  exact (Real.rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast hpow_le)
    (by linarith)).trans (hterm ▸ hsingle)

end LacunarySobolev

section TheoremBadContr

private lemma map_eval_noiseMeasure (σ : ℝ) (n : ℕ) (i : Fin n) :
    (noiseMeasure σ n).map (fun ε : Fin n → ℝ ↦ ε i) =
      gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ := by
  let vσ : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have : ∀ _ : Fin n, IsProbabilityMeasure (gaussianReal 0 vσ) := fun _ ↦
    ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0 vσ
  rw [noiseMeasure_def]
  exact (measurePreserving_eval (μ := fun _ : Fin n ↦ gaussianReal 0 vσ) i).map_eq

private lemma varPostMeasure_integral_id {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [MeasurableSpace (Lp ℝ 2 μ)] [BorelSpace (Lp ℝ 2 μ)] (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ))
    (lam : ℕ → ℝ) (σ : ℝ) (φ : ℕ → X → ℝ) {n : ℕ} (m : ℕ) (x : Fin n → X) (y : Fin n → ℝ) :
    (varPostMeasure b lam σ φ m x y)[id] = varPostMean b lam σ φ m x y := by
  have : SecondCountableTopology (Lp ℝ 2 μ) := secondCountableTopology_of_hilbertBasis b
  rw [varPostMeasure_def]; exact ProbabilityTheory.integral_id_hilbertGaussian _ _

private lemma centeredCovarianceOperator_varPostMeasure {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [MeasurableSpace (Lp ℝ 2 μ)] [BorelSpace (Lp ℝ 2 μ)]
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) {lam : ℕ → ℝ} (hlam_nn : ∀ j, 0 ≤ lam j)
    (hlam_sum : Summable lam) (σ : ℝ) (φ : ℕ → X → ℝ) {n : ℕ} (m : ℕ) (x : Fin n → X)
    (y : Fin n → ℝ) :
    ProbabilityTheory.centeredCovarianceOperator (varPostMeasure b lam σ φ m x y) =
      varPostCovOp b lam σ φ m x := by
  have : SecondCountableTopology (Lp ℝ 2 μ) := secondCountableTopology_of_hilbertBasis b
  rw [varPostMeasure_def]
  exact ProbabilityTheory.centeredCovarianceOperator_hilbertGaussian _
    (isPositive_varPostCovOp b hlam_nn hlam_sum σ φ m x)
    (varPostCovOp_mem_traceClass b hlam_nn hlam_sum σ φ m x)

/-- **Non-central Gaussian square Laplace bound** (`TauCeti.Probability.mgf_sq_gaussianReal_one`):
for $X \sim \mathcal{N}(0, \lambda_j)$, any shift $c \in \mathbb{R}$, and $v \ge 0$,
$\mathbb{E}[\exp(-v (X - c)^2)] \le (1 + 2 v \lambda_j)^{-1/2}$. -/
theorem integral_exp_neg_mul_sub_sq_le_of_hasLaw_gaussianReal
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {lam_j : ℝ} (hlam : 0 ≤ lam_j)
    (hX : HasLaw X (gaussianReal 0 ⟨lam_j, hlam⟩) P) (c : ℝ) {v : ℝ} (hv : 0 ≤ v) :
    ∫ ω, Real.exp (-v * (X ω - c) ^ 2) ∂P ≤ (1 + 2 * v * lam_j) ^ (-(1 / 2 : ℝ)) := by
  let v_nn : ℝ≥0 := ⟨lam_j, hlam⟩
  rw [show ∫ ω, Real.exp (-v * (X ω - c) ^ 2) ∂P =
      ∫ x, Real.exp (-v * (x - c) ^ 2) ∂(gaussianReal 0 v_nn) by
    rw [← hX.map_eq, integral_map hX.aemeasurable (by fun_prop)]]
  by_cases h0 : lam_j = 0
  · subst h0
    rw [show v_nn = 0 from NNReal.coe_injective rfl, gaussianReal_zero_var, integral_dirac,
      mul_zero, add_zero, Real.one_rpow]
    exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (0 - c)])
  · set s : ℝ := Real.sqrt lam_j
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (lt_of_le_of_ne hlam (Ne.symm h0))
    have hmap_sub : (gaussianReal 0 v_nn).map (· - c) = gaussianReal (-c) v_nn := by
      simpa using gaussianReal_map_sub_const (μ := (0 : ℝ)) (v := v_nn) c
    have hmap_mul : (gaussianReal (-c / s) 1).map (s * ·) = gaussianReal (-c) v_nn := by
      rw [gaussianReal_map_const_mul]; congr 1
      · field_simp [hs_pos.ne']
      · exact NNReal.coe_injective (by simp [v_nn, s, Real.sq_sqrt hlam]; rfl)
    have hmgf : ∫ x, Real.exp (-v * (x - c) ^ 2) ∂(gaussianReal 0 v_nn) =
        mgf (fun z : ℝ ↦ z ^ 2) (gaussianReal (-c / s) 1) (-v * lam_j) := by
      rw [show ∫ x, Real.exp (-v * (x - c) ^ 2) ∂(gaussianReal 0 v_nn) =
          ∫ y, Real.exp (-v * y ^ 2) ∂(gaussianReal (-c) v_nn) by
            rw [← hmap_sub, integral_map (by fun_prop) (by fun_prop)],
        ← hmap_mul, integral_map (by fun_prop) (by fun_prop), mgf]
      exact integral_congr_ae (ae_of_all _ fun z ↦ by
        dsimp only; congr 1; rw [mul_pow, Real.sq_sqrt hlam]; ring)
    rw [hmgf, TauCeti.Probability.mgf_sq_gaussianReal_one (-c / s) (by nlinarith),
      show 1 - 2 * (-v * lam_j) = 1 + 2 * v * lam_j by ring,
      show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num]
    have hden_pos : 0 < 1 + 2 * v * lam_j := by nlinarith
    have hnn : 0 ≤ (-c / s) ^ 2 * (v * lam_j) := by positivity
    exact mul_le_of_le_one_right (Real.rpow_nonneg hden_pos.le _)
      (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) hden_pos.le))

/-- For tail basis indices `m ≤ j`, `b j` is an eigenvector of `varPostCovOp` with eigenvalue
`lam j`. -/
theorem varPostCovOp_apply_basis_of_ge {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) {lam : ℕ → ℝ} (hlam_nn : ∀ j, 0 ≤ lam j)
    (hlam_sum : Summable lam) (σ : ℝ) (φ : ℕ → X → ℝ) {n : ℕ} (m : ℕ) (x : Fin n → X)
    {j : ℕ} (hj : m ≤ j) : varPostCovOp b lam σ φ m x (b j) = lam j • b j := by
  apply b.repr.injective; ext i
  rw [b.repr_apply_apply, b.repr_apply_apply,
    real_inner_comm (varPostCovOp b lam σ φ m x (b j)) (b i),
    inner_varPostCovOp_basis b hlam_nn hlam_sum, inner_smul_right,
    orthonormal_iff_ite.mp b.orthonormal i j]
  by_cases hi : i < m
  · simp [hi, not_lt.mpr hj]; omega
  · simp [hi]

/-- Orthogonal tail lower bound on the squared error of the variational posterior mean:
$\sum_{j \ge m} \langle f_0, \varphi_j\rangle^2 \le \|\hat{f}_m^{\mathrm{v}} - f_0\|^2$. -/
theorem norm_sq_varPostMean_sub_ge_tail {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (lam : ℕ → ℝ) (σ : ℝ) (φ : ℕ → X → ℝ)
    {n : ℕ} (m : ℕ) (x : Fin n → X) (y : Fin n → ℝ) (f₀ : Lp ℝ 2 μ) :
    (∑' j : ℕ, if m ≤ j then ⟪f₀, b j⟫_ℝ ^ 2 else 0) ≤
      ‖varPostMean b lam σ φ m x y - f₀‖ ^ 2 := by
  rw [norm_sq_eq_tsum_inner_sq b]
  refine (summable_ite_ge (summable_inner_sq b f₀) m).tsum_le_tsum (fun j ↦ ?_)
    (summable_inner_sq b _)
  split_ifs with hj
  · rw [inner_sub_left, inner_varPostMean_basis_of_ge b lam σ φ m x y hj, zero_sub, neg_sq]
  · exact sq_nonneg _

private lemma measurable_varPostMeanCoeff {X : Type*} [MeasurableSpace X]
    (lam : ℕ → ℝ) (σ : ℝ) {φ : ℕ → X → ℝ} (hφ_meas : ∀ j, Measurable (φ j))
    (n m : ℕ) (j : Fin m) :
    Measurable fun ω : (Fin n → X) × (Fin n → ℝ) ↦ varPostMeanCoeff lam σ φ m ω.1 ω.2 j := by
  rw [show (fun ω : (Fin n → X) × (Fin n → ℝ) ↦ varPostMeanCoeff lam σ φ m ω.1 ω.2 j) =
      fun ω ↦ σ⁻¹ ^ 2 * ∑ k : Fin m, varCovMatrix lam σ φ m ω.1 j k *
        ∑ i : Fin n, φ k.1 (ω.1 i) * ω.2 i by
    ext ω; simp only [varPostMeanCoeff_def, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply, designMatrix_apply]]
  exact (Finset.measurable_sum Finset.univ fun k _ ↦
    (((measurable_pi_apply k).comp ((measurable_pi_apply j).comp
      (measurable_varCovMatrix lam σ hφ_meas n m))).comp measurable_fst).mul
      (Finset.measurable_sum Finset.univ fun i _ ↦
        ((hφ_meas k.1).comp ((measurable_pi_apply i).comp measurable_fst)).mul
          ((measurable_pi_apply i).comp measurable_snd))).const_mul _

private lemma norm_sq_varPostMean_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) {lam : ℕ → ℝ} (hlam : ∀ j, 0 ≤ lam j) (σ : ℝ)
    {φ : ℕ → X → ℝ} {Cφ : ℝ} (hφ_bdd : ∀ j x, |φ j x| ≤ Cφ)
    {n : ℕ} (m : ℕ) (x : Fin n → X) (y : Fin n → ℝ) :
    ‖varPostMean b lam σ φ m x y‖ ^ 2 ≤
      ((σ⁻¹ ^ 2) ^ 2 * (∑ l ∈ Finset.range m, lam l) ^ 2 * (m : ℝ) * (n : ℝ) * (max Cφ 0) ^ 2) *
        ∑ i : Fin n, (y i) ^ 2 := by
  set T := ∑ l ∈ Finset.range m, lam l; set C := varCovMatrix lam σ φ m x; set M := max Cφ 0
  have hM : 0 ≤ M := le_max_right Cφ 0; have hT : 0 ≤ T := Finset.sum_nonneg fun l _ ↦ hlam l
  have hC_psd : C.PosSemidef := posSemidef_varCovMatrix lam σ φ m x
  have hC_op : ‖C‖ ≤ T := by
    rw [hC_psd.isHermitian.l2_opNorm_eq_norm_eigenvalues, pi_norm_le_iff_of_nonneg hT]
    intro i; rw [Real.norm_of_nonneg (hC_psd.eigenvalues_nonneg i)]
    exact ((Finset.single_le_sum (fun j _ ↦ hC_psd.eigenvalues_nonneg j)
      (Finset.mem_univ i)).trans_eq
      (by simpa using hC_psd.isHermitian.trace_eq_sum_eigenvalues.symm)).trans
      (trace_varCovMatrix_le_sum_lam hlam σ φ m x)
  let v : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 ((designMatrix φ m x)ᵀ *ᵥ y)
  have hcoef_norm : ∑ j : Fin m, (varPostMeanCoeff lam σ φ m x y j) ^ 2 =
      (σ⁻¹ ^ 2) ^ 2 * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) C v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      simp only [varPostMeanCoeff_def, C, Pi.smul_apply, smul_eq_mul, mul_pow, Real.norm_eq_abs,
        sq_abs]; rfl
  have hv_sq : ‖v‖ ^ 2 ≤ (m : ℝ) * (n : ℝ) * M ^ 2 * ∑ i : Fin n, (y i) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine (Finset.sum_le_sum (g := fun _ ↦ (n : ℝ) * M ^ 2 * ∑ i : Fin n, (y i) ^ 2)
      fun k _ ↦ ?_).trans_eq (by simp [mul_assoc])
    rw [Real.norm_eq_abs, sq_abs, show v.ofLp k = ∑ i : Fin n, φ k.1 (x i) * y i by
      simp [v, Matrix.mulVec, dotProduct, Matrix.transpose_apply, designMatrix_apply]]
    have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
      (f := fun i : Fin n ↦ φ k.1 (x i) * y i)
    simp only [Finset.card_univ, Fintype.card_fin] at hcs
    have hsum : ∑ i : Fin n, (φ k.1 (x i) * y i) ^ 2 ≤ M ^ 2 * ∑ i : Fin n, (y i) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [mul_pow, ← sq_abs (φ k.1 (x i))]
      exact mul_le_mul_of_nonneg_right (sq_le_sq' (by linarith [abs_nonneg (φ k.1 (x i))])
        ((hφ_bdd k.1 (x i)).trans (le_max_left Cφ 0))) (sq_nonneg _)
    exact hcs.trans ((mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg n)).trans_eq (by ring))
  have hCv : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) C v‖ ^ 2 ≤ T ^ 2 * ‖v‖ ^ 2 := by
    have hle : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) C v‖ ≤ T * ‖v‖ :=
      ((Matrix.toEuclideanCLM (𝕜 := ℝ) C).le_opNorm v).trans <| by
        rw [Matrix.l2_opNorm_toEuclideanCLM]; exact mul_le_mul_of_nonneg_right hC_op (norm_nonneg v)
    have h1 := norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℝ) C v)
    have h2 := mul_nonneg hT (norm_nonneg v); rw [← mul_pow]; exact sq_le_sq' (by linarith) hle
  rw [norm_sq_varPostMean, hcoef_norm]
  exact ((mul_le_mul_of_nonneg_left (hCv.trans (mul_le_mul_of_nonneg_left hv_sq (sq_nonneg T)))
    (sq_nonneg _)).trans_eq (by ring))

/-- Integrability of the squared $L^2$ error $\|\hat{f}_m^{\mathrm{v}} - f_0\|^2$ under the
frequentist data-generating measure `obsMeasure μ σ f₀_fun n` whenever `f₀_fun` is measurable
and bounded. -/
private theorem integrable_norm_sq_varPostMean_sub {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] [MeasurableSpace (Lp ℝ 2 μ)] [BorelSpace (Lp ℝ 2 μ)]
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) {lam : ℕ → ℝ} (hlam : ∀ j, 0 ≤ lam j) (σ : ℝ)
    {φ : ℕ → X → ℝ} {Cφ : ℝ} (hφ_meas : ∀ j, Measurable (φ j)) (hφ_bdd : ∀ j x, |φ j x| ≤ Cφ)
    {f₀_fun : X → ℝ} {M₀ : ℝ} (hf₀_meas : Measurable f₀_fun) (hf₀_bdd : ∀ x, |f₀_fun x| ≤ M₀)
    (f₀ : Lp ℝ 2 μ) (n m : ℕ) :
    Integrable (fun ω : (Fin n → X) × (Fin n → ℝ) ↦
        ‖varPostMean b lam σ φ m ω.1 ω.2 - f₀‖ ^ 2)
      (obsMeasure μ σ f₀_fun n) := by
  have : SecondCountableTopology (Lp ℝ 2 μ) := secondCountableTopology_of_hilbertBasis b
  let vσ : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hmeas_sq : Measurable fun ω : (Fin n → X) × (Fin n → ℝ) ↦
      ‖varPostMean b lam σ φ m ω.1 ω.2 - f₀‖ ^ 2 :=
    ((((by simp only [varPostMean_def]; exact Finset.measurable_sum Finset.univ fun j _ ↦
        (measurable_varPostMeanCoeff lam σ hφ_meas n m j).smul_const (b j.1) :
      Measurable fun ω : (Fin n → X) × (Fin n → ℝ) ↦ varPostMean b lam σ φ m ω.1 ω.2).sub_const
        f₀).norm).pow_const 2)
  rw [obsMeasure_def, integrable_map_measure hmeas_sq.aestronglyMeasurable
    (measurable_obsMap hf₀_meas n).aemeasurable]
  set K := (σ⁻¹ ^ 2) ^ 2 * (∑ l ∈ Finset.range m, lam l) ^ 2 * (m : ℝ) * (n : ℝ) * (max Cφ 0) ^ 2
  have hK : 0 ≤ K := by positivity
  have hint_eps : ∀ i : Fin n,
      Integrable (fun ω : (Fin n → X) × (Fin n → ℝ) ↦ (ω.2 i) ^ 2) (dataMeasure μ σ n) := fun i ↦ by
    have hmap : (dataMeasure μ σ n).map (fun ω : (Fin n → X) × (Fin n → ℝ) ↦ ω.2 i) =
        gaussianReal 0 vσ := by
      rw [dataMeasure_def, ← Function.comp_def (fun ε : Fin n → ℝ ↦ ε i) Prod.snd,
        ← Measure.map_map (measurable_pi_apply i) measurable_snd, Measure.map_snd_prod,
        measure_univ, one_smul]; exact map_eval_noiseMeasure σ n i
    exact (integrable_map_measure (g := fun u : ℝ ↦ u ^ 2) (by fun_prop)
      ((measurable_pi_apply i).comp measurable_snd).aemeasurable).mp (hmap.symm ▸ by
        simpa only [id_eq, Real.norm_eq_abs, sq_abs] using
          (memLp_id_gaussianReal (μ := (0 : ℝ)) (v := vσ) (2 : ℝ≥0)).integrable_norm_pow
            (by norm_num))
  refine ((((integrable_finsetSum Finset.univ fun i _ ↦
      (integrable_const (2 * M₀ ^ 2)).add ((hint_eps i).const_mul 2)).const_mul K).const_mul 2).add
      (integrable_const (2 * ‖f₀‖ ^ 2))).mono'
    (hmeas_sq.comp (measurable_obsMap hf₀_meas n)).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  rw [Function.comp_apply, obsMap_apply, Real.norm_of_nonneg (sq_nonneg _)]
  set v := varPostMean b lam σ φ m ω.1 (fun i ↦ f₀_fun (ω.1 i) + ω.2 i)
  have htri : ‖v - f₀‖ ^ 2 ≤ 2 * ‖v‖ ^ 2 + 2 * ‖f₀‖ ^ 2 :=
    (sq_le_sq' (by linarith [norm_nonneg (v - f₀), norm_nonneg v, norm_nonneg f₀])
      (norm_sub_le v f₀)).trans (by nlinarith [sq_nonneg (‖v‖ - ‖f₀‖)])
  have hmean : ‖v‖ ^ 2 ≤ K * ∑ i : Fin n, (f₀_fun (ω.1 i) + ω.2 i) ^ 2 :=
    norm_sq_varPostMean_le b hlam σ hφ_bdd m ω.1 (fun i ↦ f₀_fun (ω.1 i) + ω.2 i)
  have hsum_y : ∑ i : Fin n, (f₀_fun (ω.1 i) + ω.2 i) ^ 2 ≤
      ∑ i : Fin n, (2 * M₀ ^ 2 + 2 * (ω.2 i) ^ 2) := Finset.sum_le_sum fun i _ ↦ by
    have hM0 : 0 ≤ M₀ := (abs_nonneg _).trans (hf₀_bdd (ω.1 i))
    have hf : (f₀_fun (ω.1 i)) ^ 2 ≤ M₀ ^ 2 := by
      rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (f₀_fun (ω.1 i))]) (hf₀_bdd (ω.1 i))
    nlinarith [sq_nonneg (f₀_fun (ω.1 i) - ω.2 i)]
  simp only [Pi.add_apply]; linarith [mul_le_mul_of_nonneg_left hsum_y hK]

/-- **Case 1 pointwise posterior ball bound** (Theorem `t:badcontr`, eq. `e:smallLambda`):
whenever $r^2 \le \frac{1}{4} \sum_{j \ge m} \langle f_0, b_j\rangle^2$ and the tail energy is
strictly positive, the variational posterior mass of $\{f : \|f - f_0\|^2 \le r^2\}$ is bounded by
$4 (\sum_{j \ge m} \lambda_j) / (\sum_{j \ge m} \langle f_0, b_j\rangle^2)$. -/
theorem varPostMeasure_ball_le_of_tail_energy {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [MeasurableSpace (Lp ℝ 2 μ)] [BorelSpace (Lp ℝ 2 μ)]
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) {lam : ℕ → ℝ} (hlam_nn : ∀ j, 0 ≤ lam j)
    (hlam_sum : Summable lam) (σ : ℝ) (φ : ℕ → X → ℝ)
    {n : ℕ} (m : ℕ) (x : Fin n → X) (y : Fin n → ℝ) (f₀ : Lp ℝ 2 μ) {rSq : ℝ}
    (hE_pos : 0 < ∑' j : ℕ, if m ≤ j then ⟪f₀, b j⟫_ℝ ^ 2 else 0)
    (hrSq : rSq ≤ (1 / 4 : ℝ) * ∑' j : ℕ, if m ≤ j then ⟪f₀, b j⟫_ℝ ^ 2 else 0) :
    (varPostMeasure b lam σ φ m x y).real {f | ‖f - f₀‖ ^ 2 ≤ rSq} ≤
      4 * (∑' j : ℕ, tailEigenvalues lam m j) /
        (∑' j : ℕ, if m ≤ j then ⟪f₀, b j⟫_ℝ ^ 2 else 0) := by
  have : SecondCountableTopology (Lp ℝ 2 μ) := secondCountableTopology_of_hilbertBasis b
  set Ψ := varPostMeasure b lam σ φ m x y
  let u : Lp ℝ 2 μ := f₀ - ∑ j ∈ Finset.range m, ⟪b j, f₀⟫_ℝ • b j
  have hu_lt : ∀ j < m, ⟪b j, u⟫_ℝ = 0 := fun j hj ↦ by
    dsimp only [u]; rw [inner_sub_right, inner_sum, Finset.sum_eq_single j]
    · simp [inner_smul_right, b.orthonormal.1]
    · intro k _ hkj; simp [inner_smul_right, b.orthonormal.2 hkj.symm]
    · exact fun h ↦ absurd (Finset.mem_range.mpr hj) h
  have hu_ge : ∀ j, m ≤ j → ⟪b j, u⟫_ℝ = ⟪b j, f₀⟫_ℝ := fun j hj ↦ by
    dsimp only [u]; rw [inner_sub_right, inner_sum, Finset.sum_eq_zero fun k hk ↦ by
      have := Finset.mem_range.mp hk; simp [inner_smul_right, b.orthonormal.2 (by omega : j ≠ k)],
      sub_zero]
  have hu_norm_sq : ‖u‖ ^ 2 = ∑' j : ℕ, if m ≤ j then ⟪f₀, b j⟫_ℝ ^ 2 else 0 := by
    rw [norm_sq_eq_tsum_inner_sq b u]; refine tsum_congr fun j ↦ ?_
    rw [real_inner_comm (b j) u]; split_ifs with hj
    · rw [hu_ge j hj, real_inner_comm]
    · rw [hu_lt j (not_le.mp hj), zero_pow two_ne_zero]
  have hf₀_u : ⟪f₀, u⟫_ℝ = ‖u‖ ^ 2 := by
    conv_lhs => rw [show f₀ = (∑ j ∈ Finset.range m, ⟪b j, f₀⟫_ℝ • b j) + u by simp [u]]
    rw [inner_add_left, sum_inner, Finset.sum_eq_zero fun j hj ↦ by
      rw [inner_smul_left, RCLike.conj_to_real, hu_lt j (Finset.mem_range.mp hj), mul_zero],
      zero_add, real_inner_self_eq_norm_sq]
  have hmean_u : ⟪varPostMean b lam σ φ m x y, u⟫_ℝ = 0 := by
    rw [varPostMean_def, sum_inner]; exact Finset.sum_eq_zero fun j _ ↦ by
      rw [inner_smul_left, RCLike.conj_to_real, hu_lt j.1 j.2, mul_zero]
  have hsec_mom : ∫ f, ⟪f, u⟫_ℝ ^ 2 ∂Ψ ≤ (∑' j : ℕ, tailEigenvalues lam m j) * ‖u‖ ^ 2 := by
    have h1 : ∫ f, ⟪f, u⟫_ℝ ^ 2 ∂Ψ = ⟪varPostCovOp b lam σ φ m x u, u⟫_ℝ := by
      rw [← centeredCovarianceOperator_varPostMeasure b hlam_nn hlam_sum σ φ m x y,
        ProbabilityTheory.inner_centeredCovarianceOperator_eq_integral
          (IsGaussian.memLp_two_id (μ := Ψ))]
      exact integral_congr_ae (ae_of_all _ fun f ↦ by
        dsimp only; rw [inner_sub_left, varPostMeasure_integral_id, hmean_u, sub_zero, sq])
    rw [h1, inner_varPostCovOp_apply b hlam_nn hlam_sum,
      Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun l _ ↦ by rw [hu_lt l.1 l.2]; ring,
      zero_add]
    have htail_nn : ∀ j, 0 ≤ tailEigenvalues lam m j := fun j ↦ by
      rw [tailEigenvalues_apply]; split_ifs <;> [exact hlam_nn j; exact le_rfl]
    have hsum_u : Summable fun j : ℕ ↦ ⟪b j, u⟫_ℝ ^ 2 :=
      (summable_inner_sq b u).congr fun j ↦ by rw [real_inner_comm]
    have hpt_le : ∀ j, tailEigenvalues lam m j * ⟪b j, u⟫_ℝ * ⟪b j, u⟫_ℝ ≤
        (∑' k : ℕ, tailEigenvalues lam m k) * ⟪b j, u⟫_ℝ ^ 2 := fun j ↦ by
      rw [mul_assoc, ← sq]
      exact mul_le_mul_of_nonneg_right
        ((summable_abs_tailEigenvalues hlam_nn hlam_sum m).of_abs.le_tsum j fun k _ ↦ htail_nn k)
        (sq_nonneg _)
    refine ((Summable.of_nonneg_of_le (fun j ↦ by
      rw [mul_assoc]; exact mul_nonneg (htail_nn j) (mul_self_nonneg _)) hpt_le
      (hsum_u.mul_left _)).tsum_le_tsum hpt_le (hsum_u.mul_left _)).trans_eq ?_
    rw [tsum_mul_left, norm_sq_eq_tsum_inner_sq b u]
    exact congrArg (_ * ·) (tsum_congr fun j ↦ by rw [real_inner_comm])
  let A : Set (Lp ℝ 2 μ) := {f | ‖f - f₀‖ ^ 2 ≤ rSq}
  have hint_sq : Integrable (fun f : Lp ℝ 2 μ ↦ ⟪f, u⟫_ℝ ^ 2) Ψ := by
    simpa only [id_eq, Real.norm_eq_abs, sq_abs] using
      ((IsGaussian.memLp_two_id (μ := Ψ)).inner_const (𝕜 := ℝ) u).integrable_norm_pow (p := 2)
        (by norm_num)
  have hmarkov : Ψ.real A * ((1 / 4 : ℝ) * (‖u‖ ^ 2) ^ 2) ≤
      (∑' j : ℕ, tailEigenvalues lam m j) * ‖u‖ ^ 2 :=
    (by simp : Ψ.real A * ((1 / 4 : ℝ) * (‖u‖ ^ 2) ^ 2) =
        ∫ _ in A, ((1 / 4 : ℝ) * (‖u‖ ^ 2) ^ 2) ∂Ψ) ▸
      ((setIntegral_mono_on (integrableOn_const (hs := measure_ne_top Ψ A)) hint_sq.integrableOn
        (isClosed_le ((continuous_id.sub continuous_const).norm.pow 2)
          continuous_const).measurableSet fun f hf ↦ by
          have hnorm_le : ‖f - f₀‖ ≤ (1 / 2 : ℝ) * ‖u‖ := by
            have : ‖f - f₀‖ ^ 2 ≤ ((1 / 2 : ℝ) * ‖u‖) ^ 2 := by
              linarith [(hf : ‖f - f₀‖ ^ 2 ≤ rSq).trans (hu_norm_sq ▸ hrSq)]
            nlinarith [norm_nonneg (f - f₀), norm_nonneg u]
          have hcs : ‖u‖ ^ 2 - ⟪f, u⟫_ℝ ≤ (1 / 2 : ℝ) * ‖u‖ ^ 2 :=
            ((show ‖u‖ ^ 2 - ⟪f, u⟫_ℝ = ⟪f₀ - f, u⟫_ℝ by rw [inner_sub_left, hf₀_u]) ▸
              ((real_inner_le_norm _ _).trans_eq (by rw [norm_sub_rev])).trans
                (mul_le_mul_of_nonneg_right hnorm_le (norm_nonneg u))).trans_eq (by ring)
          nlinarith [sq_nonneg ‖u‖]).trans
        (setIntegral_le_integral hint_sq (ae_of_all _ fun _ ↦ sq_nonneg _))).trans hsec_mom
  rw [← hu_norm_sq] at hE_pos ⊢; rw [le_div_iff₀ hE_pos]; nlinarith

private lemma one_add_sum_le_prod_one_add {ι : Type*} (s : Finset ι) {a : ι → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) : 1 + ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 + a i) := by
  classical
  induction s using Finset.induction_on with | empty => simp | insert x s hxs ih =>
    rw [Finset.sum_insert hxs, Finset.prod_insert hxs]
    have hx := ha x (Finset.mem_insert_self x s)
    have hs := fun i hi ↦ ha i (Finset.mem_insert_of_mem hi)
    nlinarith [Finset.sum_nonneg hs, ih hs]

private lemma finset_prod_rpow_eq {ι : Type*} (s : Finset ι) {f : ι → ℝ} (p : ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) : (∏ i ∈ s, f i) ^ p = ∏ i ∈ s, (f i) ^ p := by
  classical
  induction s using Finset.induction_on with | empty => simp | insert x s hxs ih =>
    rw [Finset.prod_insert hxs, Finset.prod_insert hxs,
      Real.mul_rpow (hf x (Finset.mem_insert_self x s))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- **Case 2 pointwise posterior ball bound** (Theorem `t:badcontr`, eq. `e:largeLambda`, using the
non-central Gaussian square Laplace transform for an arbitrary truth `f₀`):
for any `M` and `v > 0`,
$\Psi(\|f - f_0\|^2 \le M / v \mid \boldsymbol{x}, \boldsymbol{y}) \le
e^M (1 + 2 v \sum_{j \ge m} \lambda_j)^{-1/2}$. -/
theorem varPostMeasure_ball_le_exp_tail {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [MeasurableSpace (Lp ℝ 2 μ)] [BorelSpace (Lp ℝ 2 μ)]
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) {lam : ℕ → ℝ} (hlam_nn : ∀ j, 0 ≤ lam j)
    (hlam_sum : Summable lam) (σ : ℝ) (φ : ℕ → X → ℝ)
    {n : ℕ} (m : ℕ) (x : Fin n → X) (y : Fin n → ℝ) (f₀ : Lp ℝ 2 μ)
    {M v : ℝ} (hv : 0 < v) :
    (varPostMeasure b lam σ φ m x y).real {f | ‖f - f₀‖ ^ 2 ≤ M / v} ≤
      Real.exp M * (1 + 2 * v * ∑' j : ℕ, tailEigenvalues lam m j) ^ (-(1 / 2 : ℝ)) := by
  have : SecondCountableTopology (Lp ℝ 2 μ) := secondCountableTopology_of_hilbertBasis b
  set Ψ := varPostMeasure b lam σ φ m x y; let A : Set (Lp ℝ 2 μ) := {f | ‖f - f₀‖ ^ 2 ≤ M / v}
  have hΨ_mean := varPostMeasure_integral_id b lam σ φ m x y
  have hΨ_cov := centeredCovarianceOperator_varPostMeasure b hlam_nn hlam_sum σ φ m x y
  have hlaw_tail : ∀ j : ℕ, m ≤ j →
      HasLaw (fun f : Lp ℝ 2 μ ↦ ⟪f, b j⟫_ℝ) (gaussianReal 0 ⟨lam j, hlam_nn j⟩) Ψ := fun j hj ↦ by
    let L : Lp ℝ 2 μ →L[ℝ] ℝ := innerSL ℝ (b j)
    have hL_mean : Ψ[L] = 0 := by
      rw [L.integral_comp_id_comm (IsGaussian.integrable_id (μ := Ψ))]
      change L (Ψ[id]) = 0; rw [hΨ_mean]
      simpa [L, real_inner_comm] using inner_varPostMean_basis_of_ge b lam σ φ m x y hj
    have hL_var : Var[L; Ψ] = lam j := by
      rw [show (L : Lp ℝ 2 μ → ℝ) = fun f ↦ ⟪b j, f⟫_ℝ from rfl,
        ← covarianceBilin_self (IsGaussian.memLp_two_id (μ := Ψ)),
        ← ProbabilityTheory.inner_centeredCovarianceOperator Ψ (b j) (b j), hΨ_cov,
        varPostCovOp_apply_basis_of_ge b hlam_nn hlam_sum σ φ m x hj, inner_smul_left,
        RCLike.conj_to_real, real_inner_self_eq_norm_sq, b.orthonormal.1 j, one_pow, mul_one]
    rw [show (fun f : Lp ℝ 2 μ ↦ ⟪f, b j⟫_ℝ) = L from funext fun f ↦ real_inner_comm (b j) f]
    refine ⟨by fun_prop, ?_⟩
    rw [IsGaussian.map_eq_gaussianReal (μ := Ψ) L, hL_mean, hL_var]
    exact congrArg (gaussianReal 0) (NNReal.coe_injective (Real.coe_toNNReal _ (hlam_nn j)))
  have hfin : ∀ N : ℕ, Ψ.real A ≤
      Real.exp M * (1 + 2 * v * ∑ j ∈ Finset.Ico m N, lam j) ^ (-(1 / 2 : ℝ)) := fun N ↦ by
    let s : Finset ℕ := Finset.Ico m N
    have hind : iIndepFun (fun (j : s) (f : Lp ℝ 2 μ) ↦
        Real.exp (-v * (⟪f, b j.1⟫_ℝ - ⟪f₀, b j.1⟫_ℝ) ^ 2)) Ψ :=
      ((ProbabilityTheory.IsGaussian.iIndepFun_inner_sub_mean_of_pairwise_cov_zero
          (μ := Ψ) (v := fun j : s ↦ b j.1) fun i j hij ↦ by
            dsimp only; rw [hΨ_cov, varPostCovOp_apply_basis_of_ge b hlam_nn hlam_sum σ φ m x
              (Finset.mem_Ico.mp i.2).1, inner_smul_left, RCLike.conj_to_real,
              b.orthonormal.2 (Subtype.coe_ne_coe.mpr hij), mul_zero]).comp
        (fun (j : s) (u : ℝ) ↦ Real.exp (-v * (u - ⟪f₀, b j.1⟫_ℝ) ^ 2))
        (fun _ ↦ by fun_prop)).congr fun j ↦ ae_of_all _ fun f ↦ by
          dsimp only [Function.comp_apply]
          rw [inner_sub_left, hΨ_mean,
            inner_varPostMean_basis_of_ge b lam σ φ m x y (Finset.mem_Ico.mp j.2).1, sub_zero]
    have hint_exp : Integrable (fun f : Lp ℝ 2 μ ↦
        Real.exp (-v * ∑ j ∈ s, (⟪f, b j⟫_ℝ - ⟪f₀, b j⟫_ℝ) ^ 2)) Ψ :=
      Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun f ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith)
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    have hmarkov : Ψ.real A * Real.exp (-M) ≤
        ∫ f, Real.exp (-v * ∑ j ∈ s, (⟪f, b j⟫_ℝ - ⟪f₀, b j⟫_ℝ) ^ 2) ∂Ψ :=
      (by simp : Ψ.real A * Real.exp (-M) = ∫ _ in A, Real.exp (-M) ∂Ψ) ▸
        (setIntegral_mono_on (integrableOn_const (hs := measure_ne_top Ψ A)) hint_exp.integrableOn
          (isClosed_le ((continuous_id.sub continuous_const).norm.pow 2)
            continuous_const).measurableSet fun f hf ↦ Real.exp_le_exp.mpr <| by
            have hbessel : ∑ j ∈ s, (⟪f, b j⟫_ℝ - ⟪f₀, b j⟫_ℝ) ^ 2 ≤ ‖f - f₀‖ ^ 2 := by
              rw [norm_sq_eq_tsum_inner_sq b (f - f₀)]
              exact (Finset.sum_congr rfl fun j _ ↦ by rw [inner_sub_left]).trans_le
                ((summable_inner_sq b (f - f₀)).sum_le_tsum s fun _ _ ↦ sq_nonneg _)
            have := (mul_le_mul_of_nonneg_left (hbessel.trans hf) hv.le).trans_eq
              (mul_div_cancel₀ M hv.ne')
            linarith).trans
          (setIntegral_le_integral hint_exp (ae_of_all _ fun _ ↦ (Real.exp_pos _).le))
    have hprod_eq : ∫ f, Real.exp (-v * ∑ j ∈ s, (⟪f, b j⟫_ℝ - ⟪f₀, b j⟫_ℝ) ^ 2) ∂Ψ =
        ∏ j : s, ∫ f, Real.exp (-v * (⟪f, b j.1⟫_ℝ - ⟪f₀, b j.1⟫_ℝ) ^ 2) ∂Ψ := by
      rw [show (fun f : Lp ℝ 2 μ ↦ Real.exp (-v * ∑ j ∈ s, (⟪f, b j⟫_ℝ - ⟪f₀, b j⟫_ℝ) ^ 2)) =
          fun f ↦ ∏ j : s, Real.exp (-v * (⟪f, b j.1⟫_ℝ - ⟪f₀, b j.1⟫_ℝ) ^ 2) by
        ext f; rw [← Real.exp_sum, Finset.mul_sum, ← Finset.sum_coe_sort s]]
      exact hind.integral_fun_prod_eq_prod_integral (fun _ ↦ by fun_prop)
    have hprod_le : ∏ j : s, ∫ f, Real.exp (-v * (⟪f, b j.1⟫_ℝ - ⟪f₀, b j.1⟫_ℝ) ^ 2) ∂Ψ ≤
        (1 + 2 * v * ∑ j ∈ s, lam j) ^ (-(1 / 2 : ℝ)) := by
      have h1 := Finset.prod_le_prod₀ (s := Finset.univ)
        (fun _ _ ↦ integral_nonneg fun _ ↦ (Real.exp_pos _).le) fun (j : s) _ ↦
        integral_exp_neg_mul_sub_sq_le_of_hasLaw_gaussianReal (hlam_nn j.1)
          (hlaw_tail j.1 (Finset.mem_Ico.mp j.2).1) ⟪f₀, b j.1⟫_ℝ hv.le
      have h2 : ∏ j : s, (1 + 2 * v * lam j.1) ^ (-(1 / 2 : ℝ)) =
          (∏ j ∈ s, (1 + 2 * v * lam j)) ^ (-(1 / 2 : ℝ)) := by
        rw [Finset.prod_coe_sort s (fun j ↦ (1 + 2 * v * lam j) ^ (-(1 / 2 : ℝ))),
          ← finset_prod_rpow_eq s (-(1 / 2 : ℝ)) fun j _ ↦
            by linarith [mul_nonneg (by positivity : 0 ≤ 2 * v) (hlam_nn j)]]
      have h3 : 1 + 2 * v * ∑ j ∈ s, lam j ≤ ∏ j ∈ s, (1 + 2 * v * lam j) := by
        rw [Finset.mul_sum]; exact one_add_sum_le_prod_one_add s fun j _ ↦ by positivity [hlam_nn j]
      have hsum_nn : 0 ≤ ∑ j ∈ s, lam j := Finset.sum_nonneg fun j _ ↦ hlam_nn j
      exact h1.trans (h2 ▸ Real.rpow_le_rpow_of_nonpos (by nlinarith) h3 (by norm_num))
    exact (by rw [mul_comm (Ψ.real A), ← mul_assoc, ← Real.exp_add]; simp :
        Real.exp M * (Ψ.real A * Real.exp (-M)) = Ψ.real A) ▸
      mul_le_mul_of_nonneg_left (hmarkov.trans (hprod_eq ▸ hprod_le)) (Real.exp_pos M).le
  have htail_lim : Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.Ico m N, lam j) atTop
      (𝓝 (∑' j : ℕ, tailEigenvalues lam m j)) :=
    ((summable_abs_tailEigenvalues hlam_nn hlam_sum m).of_abs.hasSum.tendsto_sum_nat).congr' <| by
      filter_upwards [eventually_ge_atTop m] with N hN
      rw [← Finset.sum_range_add_sum_Ico _ hN, Finset.sum_eq_zero fun j hj ↦ by
          rw [tailEigenvalues_apply, ite_eq_right (not_le.mpr (Finset.mem_range.mp hj))], zero_add]
      exact Finset.sum_congr rfl fun j hj ↦ by
        rw [tailEigenvalues_apply, ite_eq_left (Finset.mem_Ico.mp hj).1]
  have htsum_nn : 0 ≤ ∑' j : ℕ, tailEigenvalues lam m j :=
    tsum_nonneg fun j ↦ by rw [tailEigenvalues_apply]; split_ifs <;> [exact hlam_nn j; exact le_rfl]
  exact ge_of_tendsto (((tendsto_const_nhds.add (htail_lim.const_mul (2 * v))).rpow_const
    (Or.inl (by nlinarith : 1 + 2 * v * ∑' j : ℕ, tailEigenvalues lam m j ≠ 0))).const_mul
    (Real.exp M)) (Eventually.of_forall hfin)

private lemma exists_strictMono_tendsto_atTop {a : ℕ → ℝ}
    (hunbdd : ∀ K : ℝ, ∀ N₀ : ℕ, ∃ n ≥ N₀, K < a n) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun k ↦ a (φ k)) atTop atTop := by
  have hstep : ∀ k N₀ : ℕ, ∃ n ≥ N₀, (k : ℝ) < a n := fun k N₀ ↦ hunbdd (k : ℝ) N₀
  let build : ℕ → ℕ := Nat.rec (hstep 0 1).choose fun k prev ↦ (hstep (k + 1) (prev + 1)).choose
  refine ⟨build, strictMono_nat_of_lt_succ fun k ↦
      Nat.lt_of_succ_le (hstep (k + 1) (build k + 1)).choose_spec.1,
    tendsto_atTop_atTop.mpr fun B ↦ ⟨⌈max B 0⌉₊, fun k hk ↦ ?_⟩⟩
  have hgt : (k : ℝ) < a (build k) := by
    cases k with
    | zero => exact (hstep 0 1).choose_spec.2
    | succ k => exact (hstep (k + 1) (build k + 1)).choose_spec.2
  exact ((le_max_left B 0).trans ((Nat.le_ceil _).trans (by exact_mod_cast hk))).trans hgt.le

private lemma tendsto_integral_real_of_uniform_bound {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {σ : ℝ} {f₀_fun : X → ℝ} (hf₀ : Measurable f₀_fun)
    {φ_sub : ℕ → ℕ} {g : ∀ k, (Fin (φ_sub k) → X) → (Fin (φ_sub k) → ℝ) → ℝ}
    (hg_nn : ∀ k x y, 0 ≤ g k x y) {a : ℕ → ℝ} (ha_lim : Tendsto a atTop (𝓝 0))
    (hunif : ∀ᶠ k : ℕ in atTop, ∀ x y, g k x y ≤ a k) :
    (∀ ε > 0, ∀ᶠ k : ℕ in atTop, ∀ x y, g k x y ≤ ε) ∧
      Tendsto (fun k ↦ ∫ ω, g k ω.1 ω.2 ∂(obsMeasure μ σ f₀_fun (φ_sub k))) atTop (𝓝 0) := by
  refine ⟨fun ε hε ↦ by
    filter_upwards [hunif, ha_lim.eventually (gt_mem_nhds hε)] with k hk hlt x y
    exact (hk x y).trans hlt.le,
    squeeze_zero' (Eventually.of_forall fun k ↦ integral_nonneg fun ω ↦ hg_nn k ω.1 ω.2) ?_ ha_lim⟩
  filter_upwards [hunif] with k hk
  have : IsProbabilityMeasure (obsMeasure μ σ f₀_fun (φ_sub k)) :=
    isProbabilityMeasure_obsMeasure μ σ hf₀ (φ_sub k)
  have hle := norm_integral_le_of_norm_le_const (μ := obsMeasure μ σ f₀_fun (φ_sub k))
    (f := fun ω ↦ g k ω.1 ω.2) (C := a k)
    (ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (hg_nn k ω.1 ω.2)]; exact hk ω.1 ω.2)
  rw [Real.norm_of_nonneg (integral_nonneg (μ := obsMeasure μ σ f₀_fun (φ_sub k))
    fun ω ↦ hg_nn k ω.1 ω.2), probReal_univ, mul_one] at hle; exact hle

/-- **Theorem `t:badcontr`** (lines 341--352, Appendix A.2): when $m_n \asymp n^r$ with
$0 < r < d / (d + 2\beta)$, there exist a single measurable bounded function
$f_0 \in \mathcal{S}^\beta$ (explicitly `lacunaryLp b (p₀ / (2 * r))`) and an exponent
$0 < p < 2\beta / (d + 2\beta)$ such that, irrespective of the choice of prior sequence
$(\lambda_{n,j})$:
1. (`e:badconvergence`) $\mathrm{P}_0 \|\hat{f}_{m_n}^{\mathrm{v}} - f_0\|^2 \gtrsim n^{-p}$
   (both deterministically pointwise and in $\mathrm{P}_0$-expectation);
2. (`e:badcontraction`) along a strictly increasing subsequence $n_k$, for every $M > 0$,
   $\mathrm{P}_0 \Psi(\|f - f_0\|^2 \le M n_k^{-p} \mid \boldsymbol{x}, \boldsymbol{y}) \to 0$
   (both uniformly over $(\boldsymbol{x}, \boldsymbol{y})$ and in $\mathrm{P}_0$-expectation). -/
theorem theorem_badcontr {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    [MeasurableSpace (Lp ℝ 2 μ)] [BorelSpace (Lp ℝ 2 μ)]
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) {φ : ℕ → X → ℝ} {Cφ : ℝ}
    (hφ_meas : ∀ j, Measurable (φ j)) (hφ_ae : ∀ j, (b j : X → ℝ) =ᵐ[μ] φ j)
    (hφ_bdd : ∀ j x, |φ j x| ≤ Cφ) (σ : ℝ)
    {d : ℕ} (hd : 0 < d) {β r : ℝ} (hβ : 0 < β) (hr : 0 < r)
    (hr_lt : r < (d : ℝ) / ((d : ℝ) + 2 * β)) {m : ℕ → ℕ}
    (hm_asymp : ∃ c₁ > 0, ∃ c₂ > 0, ∀ᶠ n : ℕ in atTop,
      c₁ * (n : ℝ) ^ r ≤ (m n : ℝ) ∧ (m n : ℝ) ≤ c₂ * (n : ℝ) ^ r) :
    ∃ (f₀_fun : X → ℝ) (f₀ : Lp ℝ 2 μ) (p : ℝ),
      Measurable f₀_fun ∧ (∃ M₀, ∀ x, |f₀_fun x| ≤ M₀) ∧ (f₀ : X → ℝ) =ᵐ[μ] f₀_fun ∧
      InSobolevSpace b d β f₀ ∧
      0 < p ∧ p < 2 * β / ((d : ℝ) + 2 * β) ∧
      (∃ c > 0, ∀ (lam : ℕ → ℕ → ℝ), (∀ n j, 0 ≤ lam n j) →
        ∀ᶠ n : ℕ in atTop,
          (∀ (x : Fin n → X) (y : Fin n → ℝ),
            c * (n : ℝ) ^ (-p) ≤ ‖varPostMean b (lam n) σ φ (m n) x y - f₀‖ ^ 2) ∧
          c * (n : ℝ) ^ (-p) ≤
            ∫ ω, ‖varPostMean b (lam n) σ φ (m n) ω.1 ω.2 - f₀‖ ^ 2
              ∂(obsMeasure μ σ f₀_fun n)) ∧
      (∀ (lam : ℕ → ℕ → ℝ), (∀ n j, 0 ≤ lam n j) → (∀ n, Summable (lam n)) →
        ∃ φ_sub : ℕ → ℕ, StrictMono φ_sub ∧ ∀ M > 0,
          (∀ ε > 0, ∀ᶠ k : ℕ in atTop,
            ∀ (x : Fin (φ_sub k) → X) (y : Fin (φ_sub k) → ℝ),
              (varPostMeasure b (lam (φ_sub k)) σ φ (m (φ_sub k)) x y).real
                {f | ‖f - f₀‖ ^ 2 ≤ M * ((φ_sub k : ℝ) ^ (-p))} ≤ ε) ∧
          Tendsto
            (fun k ↦ ∫ ω,
              (varPostMeasure b (lam (φ_sub k)) σ φ (m (φ_sub k)) ω.1 ω.2).real
                {f | ‖f - f₀‖ ^ 2 ≤ M * ((φ_sub k : ℝ) ^ (-p))}
              ∂(obsMeasure μ σ f₀_fun (φ_sub k)))
            atTop (𝓝 0)) := by
  obtain ⟨c₁, hc₁, c₂, hc₂, hm_ev⟩ := hm_asymp
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  let a : ℝ := 2 * r * β / (d : ℝ); let b_hi : ℝ := 2 * β / ((d : ℝ) + 2 * β)
  have ha_pos : 0 < a := by positivity
  have ha_lt_b : a < b_hi := by
    dsimp only [a, b_hi]; rw [div_lt_div_iff₀ hd_pos (by positivity)]
    have := (lt_div_iff₀ (by positivity : (0 : ℝ) < (d : ℝ) + 2 * β)).mp hr_lt; nlinarith
  let p₀ : ℝ := (a + b_hi) / 2; let p : ℝ := (p₀ + b_hi) / 2
  have hp₀_bds : a < p₀ ∧ p₀ < p ∧ p < b_hi := ⟨by dsimp only [p₀]; linarith,
    by dsimp only [p, p₀]; linarith, by dsimp only [p, p₀]; linarith⟩
  have hp₀_pos : 0 < p₀ := ha_pos.trans hp₀_bds.1; let q : ℝ := p₀ / (2 * r)
  have hq_pos : 0 < q := by positivity
  have hβd_lt_q : β / (d : ℝ) < q := by
    dsimp only [q]; rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * r)]
    have : β / (d : ℝ) * (2 * r) = a := by dsimp only [a]; ring
    linarith [hp₀_bds.1]
  let f₀_fun : X → ℝ := lacunaryFun φ q; let f₀ : Lp ℝ 2 μ := lacunaryLp b q
  have hf₀_meas : Measurable f₀_fun := measurable_lacunaryFun hq_pos hφ_meas hφ_bdd
  obtain ⟨M₀, hM₀⟩ := abs_lacunaryFun_le hq_pos hφ_bdd
  let c₀ := (2 * c₂) ^ (-p₀ / r); have hc₀_pos : 0 < c₀ := Real.rpow_pos_of_pos (by positivity) _
  have htail_ev : ∀ᶠ n : ℕ in atTop,
      c₀ * (n : ℝ) ^ (-p₀) ≤ ∑' j : ℕ, if m n ≤ j then ⟪f₀, b j⟫_ℝ ^ 2 else 0 := by
    filter_upwards [hm_ev, (Tendsto.const_mul_atTop hc₁
      ((tendsto_rpow_atTop hr).comp tendsto_natCast_atTop_atTop)).eventually_ge_atTop (1 : ℝ),
      eventually_ge_atTop 1] with n hmn hge1 hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hm1 : 1 ≤ m n := by exact_mod_cast hge1.trans hmn.1
    have hmono : ((2 * c₂) * (n : ℝ) ^ r) ^ (-2 * q) ≤ (2 * (m n : ℝ)) ^ (-2 * q) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [hmn.2]) (by linarith)
    have hrhs : ((2 * c₂) * (n : ℝ) ^ r) ^ (-2 * q) = c₀ * (n : ℝ) ^ (-p₀) := by
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hn_pos.le r),
        show -2 * q = -p₀ / r by dsimp only [q]; field_simp [hr.ne'],
        ← Real.rpow_mul hn_pos.le]; congr 2; field_simp [hr.ne']
    exact (hrhs ▸ hmono).trans (tail_sq_lacunaryLp_ge b hq_pos hm1)
  refine ⟨f₀_fun, f₀, p, hf₀_meas, ⟨M₀, hM₀⟩, lacunaryLp_ae_eq_lacunaryFun b hq_pos hφ_ae hφ_bdd,
    inSobolevSpace_lacunaryLp b hq_pos hβd_lt_q, hp₀_pos.trans hp₀_bds.2.1, hp₀_bds.2.2, ?_, ?_⟩
  · refine ⟨c₀, hc₀_pos, fun lam hlam_nn ↦ ?_⟩
    filter_upwards [htail_ev, eventually_ge_atTop 1] with n htail hn1
    have hpt : ∀ (x : Fin n → X) (y : Fin n → ℝ),
        c₀ * (n : ℝ) ^ (-p) ≤ ‖varPostMean b (lam n) σ φ (m n) x y - f₀‖ ^ 2 := fun x y ↦
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1)
        (by linarith [hp₀_bds.2.1])) hc₀_pos.le).trans
        (htail.trans (norm_sq_varPostMean_sub_ge_tail b (lam n) σ φ (m n) x y f₀))
    have : IsProbabilityMeasure (obsMeasure μ σ f₀_fun n) :=
      isProbabilityMeasure_obsMeasure μ σ hf₀_meas n
    exact ⟨hpt, (by simp : c₀ * (n : ℝ) ^ (-p) =
        ∫ _, (c₀ * (n : ℝ) ^ (-p)) ∂(obsMeasure μ σ f₀_fun n)) ▸
      integral_mono (integrable_const _) (integrable_norm_sq_varPostMean_sub b (hlam_nn n) σ
        hφ_meas hφ_bdd hf₀_meas hM₀ f₀ n (m n)) fun ω ↦ hpt ω.1 ω.2⟩
  · intro lam hlam_nn hlam_sum
    by_cases hcase : ∃ K : ℝ, ∀ᶠ n : ℕ in atTop,
        ∑' j : ℕ, tailEigenvalues (lam n) (m n) j ≤ K * (n : ℝ) ^ (-p)
    · obtain ⟨K₀, hK₀⟩ := hcase; let K : ℝ := max K₀ 0
      refine ⟨id, strictMono_id, fun M hM ↦ ?_⟩
      have hdiff_pos : 0 < p - p₀ := sub_pos.mpr hp₀_bds.2.1
      have hsmall_ev : ∀ᶠ n : ℕ in atTop,
          M * (n : ℝ) ^ (-p) ≤ (1 / 4 : ℝ) * (c₀ * (n : ℝ) ^ (-p₀)) := by
        filter_upwards [((by simpa only [Function.comp_def, mul_zero] using
            ((tendsto_rpow_neg_atTop hdiff_pos).comp tendsto_natCast_atTop_atTop).const_mul (M / c₀)
          : Tendsto (fun n : ℕ ↦ (M / c₀) * (n : ℝ) ^ (-(p - p₀))) atTop (𝓝 0)).eventually
            (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))), eventually_ge_atTop 1] with n hn_lt hn1
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        have h1 : M * (n : ℝ) ^ (-(p - p₀)) ≤ (1 / 4 : ℝ) * c₀ := by
          have : M * (n : ℝ) ^ (-(p - p₀)) / c₀ < 1 / 4 := by rwa [mul_div_right_comm]
          linarith [(div_lt_iff₀ hc₀_pos).mp this]
        exact (by rw [mul_assoc, ← Real.rpow_add hn_pos]; congr 2; ring :
            M * (n : ℝ) ^ (-p) = (M * (n : ℝ) ^ (-(p - p₀))) * (n : ℝ) ^ (-p₀)) ▸
          (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hn_pos.le _)).trans_eq (by ring)
      refine tendsto_integral_real_of_uniform_bound (φ_sub := id) hf₀_meas
        (fun _ _ _ ↦ measureReal_nonneg) (by simpa only [Function.comp_def, mul_zero] using
          ((tendsto_rpow_neg_atTop hdiff_pos).comp
            tendsto_natCast_atTop_atTop).const_mul (4 * K / c₀)) ?_
      filter_upwards [htail_ev, hK₀, hsmall_ev, eventually_ge_atTop 1] with
          n htail hK_le hsm hn1 x y
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hK_le' := hK_le.trans
        (mul_le_mul_of_nonneg_right (le_max_left K₀ 0) (Real.rpow_nonneg hn_pos.le _))
      refine ((varPostMeasure_ball_le_of_tail_energy b (hlam_nn n) (hlam_sum n) σ φ (m n) x y f₀
          (lt_of_lt_of_le (mul_pos hc₀_pos (Real.rpow_pos_of_pos hn_pos _)) htail)
          (hsm.trans (mul_le_mul_of_nonneg_left htail (by norm_num)))).trans
        (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hK_le' (by norm_num))
          (mul_pos hc₀_pos (Real.rpow_pos_of_pos hn_pos _)) htail)).trans_eq ?_
      rw [show 4 * (K * (n : ℝ) ^ (-p)) / (c₀ * (n : ℝ) ^ (-p₀)) =
        (4 * K / c₀) * ((n : ℝ) ^ (-p) / (n : ℝ) ^ (-p₀)) by ring, ← Real.rpow_sub hn_pos]
      congr 2; ring
    · obtain ⟨φ_sub, hφ_mono, hφ_lim⟩ := exists_strictMono_tendsto_atTop
        (a := fun n ↦ (n : ℝ) ^ p * ∑' j : ℕ, tailEigenvalues (lam n) (m n) j) fun K N₀ ↦ by
        by_contra hnot; push Not at hnot; refine hcase ⟨max K 0, ?_⟩
        filter_upwards [eventually_ge_atTop (max N₀ 1)] with n hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        have hmul := mul_le_mul_of_nonneg_right
          ((hnot n ((le_max_left N₀ 1).trans hn)).trans (le_max_left K 0))
          (Real.rpow_nonneg hn_pos.le (-p))
        rwa [mul_comm ((n : ℝ) ^ p), mul_assoc, ← Real.rpow_add hn_pos, add_neg_cancel,
          Real.rpow_zero, mul_one] at hmul
      refine ⟨φ_sub, hφ_mono, fun M hM ↦ ?_⟩
      let a_seq : ℕ → ℝ := fun k ↦ Real.exp M * (1 + 2 * ((φ_sub k : ℝ) ^ p *
          ∑' j : ℕ, tailEigenvalues (lam (φ_sub k)) (m (φ_sub k)) j)) ^ (-(1 / 2 : ℝ))
      refine tendsto_integral_real_of_uniform_bound (φ_sub := φ_sub) hf₀_meas
        (fun _ _ _ ↦ measureReal_nonneg) (by
          simpa only [a_seq, Function.comp_def, mul_zero] using
            ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
              (tendsto_atTop_add_const_left atTop 1 (Tendsto.const_mul_atTop
                (by norm_num : (0 : ℝ) < 2) hφ_lim))).const_mul (Real.exp M)) ?_
      filter_upwards [hφ_mono.tendsto_atTop.eventually_ge_atTop 1] with k hk1 x y
      have hn_pos : (0 : ℝ) < (φ_sub k : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [show M * ((φ_sub k : ℝ) ^ (-p)) = M / (φ_sub k : ℝ) ^ p by
        rw [Real.rpow_neg hn_pos.le, div_eq_mul_inv]]
      simpa only [a_seq, mul_assoc] using varPostMeasure_ball_le_exp_tail b (hlam_nn (φ_sub k))
        (hlam_sum (φ_sub k)) σ φ (m (φ_sub k)) x y f₀ (M := M) (Real.rpow_pos_of_pos hn_pos p)

end TheoremBadContr

section ErrataBadContrZero

/-- **Purely algebraic noise-expectation bound at $f_0 = 0$**: for every design vector `x`,
$\int \|\hat{f}_m^{\mathrm{v}}(\boldsymbol{x}, \boldsymbol{\varepsilon})\|^2\,
d\mathcal{N}(0, \sigma^2 I_n)(\boldsymbol{\varepsilon}) \le \mathrm{tr}(C_m(\boldsymbol{x}))$. -/
theorem integral_norm_sq_varPostMean_zero_le_trace {X : Type*} [MeasurableSpace X]
    {μ : Measure X} (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (lam : ℕ → ℝ)
    {σ : ℝ} (hσ : 0 < σ) (φ : ℕ → X → ℝ) {n : ℕ} (m : ℕ) (x : Fin n → X) :
    ∫ ε, ‖varPostMean b lam σ φ m x ε‖ ^ 2 ∂(noiseMeasure σ n) ≤
      (varCovMatrix lam σ φ m x).trace := by
  let vσ : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  set C := varCovMatrix lam σ φ m x; set Φ := designMatrix φ m x
  set M : Matrix (Fin m) (Fin n) ℝ := σ⁻¹ ^ 2 • (C * Φᵀ)
  have hpt : ∀ ε : Fin n → ℝ, ‖varPostMean b lam σ φ m x ε‖ ^ 2 =
      ∑ j : Fin m, ∑ i₁ : Fin n, ∑ i₂ : Fin n, (M j i₁ * M j i₂) * (ε i₁ * ε i₂) := fun ε ↦ by
    rw [norm_sq_varPostMean]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show varPostMeanCoeff lam σ φ m x ε j = ∑ i : Fin n, M j i * ε i by
        simp only [varPostMeanCoeff_def, M, C, Φ, Pi.smul_apply, smul_eq_mul,
          Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct, Matrix.smul_apply, Finset.mul_sum,
          mul_assoc],
      sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i₂ _ ↦ by ring
  have hmem_i : ∀ i : Fin n, MemLp (fun ε : Fin n → ℝ ↦ ε i) 2 (noiseMeasure σ n) := fun i ↦
    (memLp_map_measure_iff aestronglyMeasurable_id (measurable_pi_apply i).aemeasurable).mp <| by
      rw [map_eval_noiseMeasure]; exact memLp_id_gaussianReal (2 : ℝ≥0)
  have hint_prod : ∀ i₁ i₂ : Fin n,
      Integrable (fun ε : Fin n → ℝ ↦ ε i₁ * ε i₂) (noiseMeasure σ n) := fun i₁ i₂ ↦
    (hmem_i i₁).integrable_mul (hmem_i i₂)
  have hcov_eps : ∀ i₁ i₂ : Fin n,
      ∫ ε, ε i₁ * ε i₂ ∂(noiseMeasure σ n) = if i₁ = i₂ then σ ^ 2 else 0 := fun i₁ i₂ ↦ by
    by_cases h : i₁ = i₂
    · subst h; rw [ite_eq_left rfl]
      have h1 : ∫ ε, ε i₁ * ε i₁ ∂(noiseMeasure σ n) = ∫ u, u ^ 2 ∂(gaussianReal 0 vσ) := by
        rw [← map_eval_noiseMeasure σ n i₁,
          integral_map (measurable_pi_apply i₁).aemeasurable (by fun_prop)]
        exact integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp only; rw [sq])
      have hvar := variance_fun_id_gaussianReal (μ := (0 : ℝ)) (v := vσ)
      rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at hvar
      simp only [sub_zero] at hvar; exact (h1.trans hvar).trans rfl
    · rw [ite_eq_right h]
      have hind := (iIndepFun_pi (μ := fun _ : Fin n ↦ gaussianReal 0 vσ)
        (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id).indepFun h
      rw [← noiseMeasure_def] at hind; dsimp only [id_eq] at hind
      rw [hind.integral_fun_mul_eq_mul_integral (measurable_pi_apply i₁).aestronglyMeasurable
        (measurable_pi_apply i₂).aestronglyMeasurable]
      have h1 := integral_map (μ := noiseMeasure σ n) (measurable_pi_apply i₁).aemeasurable
        (f := fun u : ℝ ↦ u) aestronglyMeasurable_id
      rw [show (noiseMeasure σ n).map (fun ε : Fin n → ℝ ↦ ε i₁) = gaussianReal 0 vσ from
        map_eval_noiseMeasure σ n i₁, integral_id_gaussianReal] at h1; rw [← h1, zero_mul]
  have hint_eq : ∫ ε, ‖varPostMean b lam σ φ m x ε‖ ^ 2 ∂(noiseMeasure σ n) =
      (σ⁻¹ ^ 2 • (C * (Φᵀ * Φ) * C)).trace := by
    simp_rw [hpt]
    rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun i₁ _ ↦
      integrable_finsetSum _ fun i₂ _ ↦ (hint_prod i₁ i₂).const_mul _]
    have hinner : ∀ j : Fin m,
        ∫ ε, (∑ i₁ : Fin n, ∑ i₂ : Fin n, (M j i₁ * M j i₂) * (ε i₁ * ε i₂))
          ∂(noiseMeasure σ n) = σ ^ 2 * ∑ i : Fin n, M j i * M j i := fun j ↦ by
      rw [integral_finsetSum _ fun i₁ _ ↦
        integrable_finsetSum _ fun i₂ _ ↦ (hint_prod i₁ i₂).const_mul _]
      simp_rw [show ∀ i₁ : Fin n,
          ∫ ε, (∑ i₂ : Fin n, (M j i₁ * M j i₂) * (ε i₁ * ε i₂)) ∂(noiseMeasure σ n) =
            (M j i₁ * M j i₁) * σ ^ 2 from fun i₁ ↦ by
          rw [integral_finsetSum _ fun i₂ _ ↦ (hint_prod i₁ i₂).const_mul _]
          simp_rw [integral_const_mul, hcov_eps]; simp,
        ← Finset.sum_mul, mul_comm]
    simp_rw [hinner, ← Finset.mul_sum]
    have hM_mul : σ ^ 2 • (M * Mᵀ) = σ⁻¹ ^ 2 • (C * (Φᵀ * Φ) * C) := by
      dsimp only [M]
      rw [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose,
        isSymm_varCovMatrix lam σ φ m x, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul,
        show σ ^ 2 * σ⁻¹ ^ 2 * σ⁻¹ ^ 2 = σ⁻¹ ^ 2 by field_simp [hσ.ne']]
      simp only [C, Matrix.mul_assoc]
    rw [← hM_mul, Matrix.trace_smul, smul_eq_mul]; rfl
  rw [hint_eq]
  set D : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal fun j : Fin m ↦ Real.sqrt (lam j.1)
  set S : Matrix (Fin m) (Fin m) ℝ := σ⁻¹ ^ 2 • (D * (Φᵀ * Φ) * D)
  set A : Matrix (Fin m) (Fin m) ℝ := 1 + S
  have hA : A.PosDef := posDef_one_add_scaled_gram lam σ φ m x
  have hdiff : C - σ⁻¹ ^ 2 • (C * (Φᵀ * Φ) * C) = (D * A⁻¹) * 1 * (D * A⁻¹)ᴴ := by
    have hC_eq : C = D * A⁻¹ * D := varCovMatrix_def lam σ φ m x
    have hconj : (D * A⁻¹)ᴴ = A⁻¹ * D := by
      rw [Matrix.conjTranspose_mul, hA.inv.isHermitian, Matrix.diagonal_conjTranspose]; rfl
    rw [hconj, hC_eq, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    have h1 : D * (A⁻¹ * D) - σ⁻¹ ^ 2 • (D * (A⁻¹ * (D * (Φᵀ * (Φ * (D * (A⁻¹ * D))))))) =
        D * A⁻¹ * (A - S) * A⁻¹ * D := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_assoc D A⁻¹ A,
        Matrix.mul_assoc D (A⁻¹ * A),
        Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA.det_pos.ne'), Matrix.one_mul]
      simp only [S, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    rw [h1, show A - S = 1 by simp [A]]; simp only [Matrix.mul_one, Matrix.mul_assoc]
  exact trace_le_trace_of_le (Matrix.le_iff.mpr <|
    hdiff ▸ Matrix.PosSemidef.one.mul_mul_conjTranspose_same (D * A⁻¹))

/-- **Errata #3 counterexample** (Appendix A.2, line 668, Case 2 of Theorem `t:badcontr`):
with $d = 1$, $\beta = 1$, $r = 1/4 < 1/3$, $m_n = \lfloor n^{1/4} \rfloor$, $\sigma = 1$, and
$\lambda_j = (j + 1)^{-5/4}$, Case 2 (`e:largeLambda`) holds for all $p' > 1/4$, yet for
$f_0 = 0$, $\mathrm{P}_0 \|\hat{f}_{m_n}^{\mathrm{v}}\|^2 \lesssim n^{-3/4}$, contradicting
`e:badconvergence` for every $p < 2/3$. -/
theorem errata_thm_badcontr_zero_function_fails {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] [MeasurableSpace (Lp ℝ 2 μ)] [BorelSpace (Lp ℝ 2 μ)]
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) {φ : ℕ → X → ℝ} {Cφ : ℝ} (hCφ : 0 < Cφ)
    (hφ_meas : ∀ j, Measurable (φ j)) (hφ_ae : ∀ j, (b j : X → ℝ) =ᵐ[μ] φ j)
    (hφ_bdd : ∀ j x, |φ j x| ≤ Cφ) :
    let lam : ℕ → ℝ := fun j ↦ ((j + 1 : ℝ)) ^ (-(5 / 4 : ℝ))
    let m : ℕ → ℕ := fun n ↦ Nat.floor ((n : ℝ) ^ (1 / 4 : ℝ))
    let f₀_fun : X → ℝ := fun _ ↦ 0; let f₀ : Lp ℝ 2 μ := 0
    StrictAnti lam ∧ (∀ j, 0 < lam j) ∧ Summable lam ∧ InSobolevSpace b 1 1 f₀ ∧
      (∀ᶠ n : ℕ in atTop,
        (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) ≤ (m n : ℝ) ∧ (m n : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ)) ∧
      Tendsto (fun n : ℕ ↦ (m n : ℝ) ^ 2 * Real.log n / (n : ℝ)) atTop (𝓝 0) ∧
      (∀ p' : ℝ, 1 / 4 < p' →
        Tendsto (fun n : ℕ ↦ (n : ℝ) ^ p' * ∑' j : ℕ, tailEigenvalues lam (m n) j) atTop atTop) ∧
      (∀ p : ℝ, p < 2 / 3 →
        Tendsto (fun n : ℕ ↦ (n : ℝ) ^ p *
          ∫ ω, ‖varPostMean b lam 1 φ (m n) ω.1 ω.2 - f₀‖ ^ 2 ∂(obsMeasure μ 1 f₀_fun n))
          atTop (𝓝 0) ∧
        ¬ ∃ c > 0, ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ^ (-p) ≤
          ∫ ω, ‖varPostMean b lam 1 φ (m n) ω.1 ω.2 - f₀‖ ^ 2 ∂(obsMeasure μ 1 f₀_fun n)) := by
  intro lam m f₀_fun f₀
  have hanti : StrictAnti lam := fun i j hij ↦
    Real.rpow_lt_rpow_of_neg (by positivity) (by exact_mod_cast Nat.succ_lt_succ hij) (by norm_num)
  have hpos : ∀ j, 0 < lam j := fun j ↦ Real.rpow_pos_of_pos (by positivity) _
  have hsum : Summable lam := ((summable_nat_add_iff (f := fun j : ℕ ↦ ((j : ℝ)) ^ (-(5 / 4 : ℝ)))
    1).mpr (by simpa only [Real.rpow_neg (Nat.cast_nonneg _)] using
      (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 5 / 4)))).congr fun j ↦ by
    simp [lam]
  have hm_le : ∀ n : ℕ, (m n : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := fun n ↦
    Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have hm_asymp : ∀ᶠ n : ℕ in atTop,
      (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) ≤ (m n : ℝ) ∧ (m n : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
    filter_upwards [eventually_ge_atTop 16] with n hn
    have hge2 : (2 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) :=
      (by rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num)]; norm_num : (2 : ℝ) = (16 : ℝ) ^ (1 / 4 : ℝ)) ▸
      Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hn) (by norm_num)
    exact ⟨by dsimp only [m]; linarith [Nat.lt_floor_add_one ((n : ℝ) ^ (1 / 4 : ℝ))], hm_le n⟩
  have hm_ratio : Tendsto (fun n : ℕ ↦ (m n : ℝ) ^ 2 * Real.log n / (n : ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.mono (eventually_ge_atTop 1) fun n hn ↦
      div_nonneg (mul_nonneg (sq_nonneg _) (Real.log_nonneg (by exact_mod_cast hn)))
        (Nat.cast_nonneg n)) ?_
      (((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero).comp
        tendsto_natCast_atTop_atTop)
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsq : (m n : ℝ) ^ 2 ≤ (n : ℝ) ^ (1 / 2 : ℝ) :=
      (sq_le_sq' (by linarith [Nat.cast_nonneg (α := ℝ) (m n),
        Real.rpow_nonneg hn_pos.le (1 / 4 : ℝ)]) (hm_le n)).trans_eq
        (by rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num)
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hsq
      (Real.log_nonneg (by exact_mod_cast hn))) hn_pos.le).trans_eq ?_
    rw [mul_comm, mul_div_assoc, div_eq_mul_inv ((n : ℝ) ^ (1 / 2 : ℝ)), ← Real.rpow_neg_one,
      ← Real.rpow_add hn_pos, show (1 / 2 : ℝ) + -1 = -(1 / 2 : ℝ) by norm_num,
      Real.rpow_neg hn_pos.le, ← div_eq_mul_inv]; rfl
  have hcase2 : ∀ p' : ℝ, 1 / 4 < p' →
      Tendsto (fun n : ℕ ↦ (n : ℝ) ^ p' * ∑' j : ℕ, tailEigenvalues lam (m n) j) atTop atTop := by
    intro p' hp'
    refine tendsto_atTop_mono' atTop ?_ <| Tendsto.const_mul_atTop
      (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-(3 / 2 : ℝ)))
      ((tendsto_rpow_atTop (by linarith : (0 : ℝ) < p' - 1 / 16)).comp tendsto_natCast_atTop_atTop)
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega); set M : ℕ := m n
    have hblock := (summable_abs_tailEigenvalues (fun j ↦ (hpos j).le) hsum M).of_abs.sum_le_tsum
      (Finset.Ico M (2 * M + 1)) fun j _ ↦ by
        rw [tailEigenvalues_apply]; split_ifs <;> [exact (hpos j).le; exact le_rfl]
    have hM1_le : (M : ℝ) + 1 ≤ 2 * (n : ℝ) ^ (1 / 4 : ℝ) := by
      have h1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) :=
        Real.one_le_rpow (by exact_mod_cast hn1) (by norm_num)
      linarith [hm_le n]
    have hsum_ge : (2 : ℝ) ^ (-(5 / 4 : ℝ)) * ((M : ℝ) + 1) ^ (-(1 / 4 : ℝ)) ≤
        ∑ j ∈ Finset.Ico M (2 * M + 1), tailEigenvalues lam M j := by
      have hconst : (2 : ℝ) ^ (-(5 / 4 : ℝ)) * ((M : ℝ) + 1) ^ (-(1 / 4 : ℝ)) =
          ∑ _ ∈ Finset.Ico M (2 * M + 1), (2 * ((M : ℝ) + 1)) ^ (-(5 / 4 : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul, show (Finset.Ico M (2 * M + 1)).card = M + 1 by
            simp; omega, Nat.cast_add, Nat.cast_one, Real.mul_rpow (by norm_num) (by positivity),
          ← mul_assoc, mul_comm ((M : ℝ) + 1), mul_assoc]
        congr 1; rw [← Real.rpow_one_add' (by positivity : (0 : ℝ) ≤ (M : ℝ) + 1) (by norm_num)]
        congr 1; norm_num
      exact hconst ▸ Finset.sum_le_sum fun j hj ↦ by
        rw [tailEigenvalues_apply, ite_eq_left (Finset.mem_Ico.mp hj).1]
        have hj2 := (Finset.mem_Ico.mp hj).2
        exact Real.rpow_le_rpow_of_nonpos (by positivity)
          (by exact_mod_cast (by omega : j + 1 ≤ 2 * (M + 1))) (by norm_num)
    have hM_rpow : (2 : ℝ) ^ (-(1 / 4 : ℝ)) * (n : ℝ) ^ (-(1 / 16 : ℝ)) ≤
        ((M : ℝ) + 1) ^ (-(1 / 4 : ℝ)) := by
      have h1 := Real.rpow_le_rpow_of_nonpos (by positivity : (0 : ℝ) < (M : ℝ) + 1) hM1_le
        (by norm_num : -(1 / 4 : ℝ) ≤ 0)
      rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hn_pos.le _),
        ← Real.rpow_mul hn_pos.le] at h1
      simpa only [show (1 / 4 : ℝ) * -(1 / 4 : ℝ) = -(1 / 16 : ℝ) by norm_num] using h1
    exact (by rw [mul_left_comm, ← Real.rpow_add hn_pos, sub_eq_add_neg] :
        (2 : ℝ) ^ (-(3 / 2 : ℝ)) * (n : ℝ) ^ (p' - 1 / 16) =
        (n : ℝ) ^ p' * ((2 : ℝ) ^ (-(3 / 2 : ℝ)) * (n : ℝ) ^ (-(1 / 16 : ℝ)))) ▸
      mul_le_mul_of_nonneg_left
        (((by rw [← mul_assoc, ← Real.rpow_add (by norm_num)]; norm_num :
            (2 : ℝ) ^ (-(3 / 2 : ℝ)) * (n : ℝ) ^ (-(1 / 16 : ℝ)) =
            (2 : ℝ) ^ (-(5 / 4 : ℝ)) * ((2 : ℝ) ^ (-(1 / 4 : ℝ)) * (n : ℝ) ^ (-(1 / 16 : ℝ)))) ▸
          mul_le_mul_of_nonneg_left hM_rpow (Real.rpow_nonneg (by norm_num) _)).trans
          (hsum_ge.trans hblock)) (Real.rpow_nonneg hn_pos.le _)
  obtain ⟨K, hK_pos, hK_ev⟩ := integral_trace_varCovMatrix_le b hCφ hφ_meas hφ_ae hφ_bdd
    (m := m) (lam := fun _ ↦ lam) (fun _ ↦ hanti.antitone) (fun _ j ↦ (hpos j).le)
    ⟨lam 0, fun _ ↦ le_rfl⟩ (σ := 1) zero_lt_one hm_ratio
  have hmse_le_tr : ∀ n : ℕ,
      ∫ ω, ‖varPostMean b lam 1 φ (m n) ω.1 ω.2 - f₀‖ ^ 2 ∂(obsMeasure μ 1 f₀_fun n) ≤
        ∫ x, (varCovMatrix lam 1 φ (m n) x).trace ∂(designMeasure μ n) := fun n ↦ by
    have hobs_eq : obsMeasure μ 1 f₀_fun n = (designMeasure μ n).prod (noiseMeasure 1 n) := by
      rw [obsMeasure_def, dataMeasure_def, show obsMap f₀_fun (n := n) = id by
        ext ω <;> simp [obsMap_apply, f₀_fun], Measure.map_id]
    have hint := integrable_norm_sq_varPostMean_sub b (fun j ↦ (hpos j).le) 1 hφ_meas hφ_bdd
      (f₀_fun := f₀_fun) (M₀ := 0) measurable_const (fun _ ↦ by simp [f₀_fun]) f₀ n (m n)
    rw [hobs_eq] at hint ⊢; rw [MeasureTheory.integral_prod _ hint]
    exact integral_mono hint.integral_prod_left
      (integrable_trace_varCovMatrix (μ := μ) (fun j ↦ (hpos j).le) 1 hφ_meas n (m n)) fun x ↦ by
        simpa only [f₀, sub_zero] using
          integral_norm_sq_varPostMean_zero_le_trace b lam zero_lt_one φ (m n) x
  refine ⟨hanti, hpos, hsum, by rw [inSobolevSpace_def]; simp [f₀], hm_asymp, hm_ratio, hcase2,
    fun p hp ↦ ?_⟩
  have htend : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ p *
      ∫ ω, ‖varPostMean b lam 1 φ (m n) ω.1 ω.2 - f₀‖ ^ 2 ∂(obsMeasure μ 1 f₀_fun n))
      atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n ↦
        mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _) (integral_nonneg fun _ ↦ sq_nonneg _))
      ?_ (by simpa only [Function.comp_def, mul_zero] using
        ((tendsto_rpow_neg_atTop (by linarith : (0 : ℝ) < 3 / 4 - p)).comp
          tendsto_natCast_atTop_atTop).const_mul K)
    filter_upwards [hK_ev, eventually_ge_atTop 1] with n hKn hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsum_nu : ∑ j ∈ Finset.range (m n), nuWeight lam 1 n j ≤ (m n : ℝ) := by
      simpa using Finset.sum_le_sum (s := Finset.range (m n)) fun j _ ↦
        nuWeight_le_one (fun k ↦ (hpos k).le) 1 n j
    exact (mul_le_mul_of_nonneg_left ((hmse_le_tr n).trans <| hKn.trans <|
      mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (hsum_nu.trans (hm_le n))
        (inv_nonneg.mpr hn_pos.le)).trans_eq
        (by rw [← Real.rpow_neg_one, ← Real.rpow_add hn_pos])) hK_pos.le)
      (Real.rpow_nonneg hn_pos.le _)).trans_eq
      (by rw [mul_left_comm, ← Real.rpow_add hn_pos]; congr 2; ring)
  refine ⟨htend, fun ⟨c, hc, hbd⟩ ↦ ?_⟩
  obtain ⟨n, hn1, hge, hlt'⟩ :=
    ((eventually_ge_atTop 1).and (hbd.and (htend.eventually (gt_mem_nhds hc)))).exists
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmul := mul_le_mul_of_nonneg_left hge (Real.rpow_nonneg hn_pos.le p)
  rw [mul_left_comm, ← Real.rpow_add hn_pos, add_neg_cancel, Real.rpow_zero, mul_one] at hmul
  linarith

end ErrataBadContrZero

end Papers.arxiv_2212_11031
