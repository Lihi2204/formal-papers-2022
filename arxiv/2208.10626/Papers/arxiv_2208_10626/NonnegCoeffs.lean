module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iason Efraimidis, Alejandro Mas, Dragan
   Vukotić, "Estimates for truncated area functionals on the Bloch space", arXiv:2208.10626,
   https://arxiv.org/abs/2208.10626, DOI: https://doi.org/10.1090/proc/16382. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_10626.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Sharp Truncated Area Bounds for Non-Negative Taylor Coefficients and Weighted Functionals

This module formalizes, under standard Lean axioms, the sharp truncated area estimate for
functions in `Complex.DiskBlochSpace` ($\mathcal{B}$) with non-negative Taylor coefficients, its
extension to Taylor coefficients with arguments in arithmetic progression, and the theory of
weighted truncated area functionals $\Phi_n^t(f) = \sum_{k=1}^n k^t |b_k|^2$ establishing the
criticality of the exponent $t = 1$, following Efraimidis, Mas, and Vukotić, *Estimates for
truncated area functionals on the Bloch space* (`arXiv:2208.10626v2`).

## Main declarations

* `Papers.arxiv_2208_10626.HasNonnegTaylorCoeffs`,
  `Papers.arxiv_2208_10626.IsNormalizedNonnegBloch`,
  `Papers.arxiv_2208_10626.maxTruncatedAreaNonneg`,
  `Papers.arxiv_2208_10626.IsExtremalNonnegTruncatedArea`,
  `Papers.arxiv_2208_10626.exists_isExtremalNonnegTruncatedArea`,
  `Papers.arxiv_2208_10626.norm_eq_one_of_isExtremalNonnegTruncatedArea`:
  the restricted extremal problem on normalized Bloch functions with non-negative Taylor
  coefficients, existence of extremal functions via normal-family compactness, and unit norm.
* `Papers.arxiv_2208_10626.norm_deriv_le_norm_deriv_norm_of_hasNonnegTaylorCoeffs`,
  `Papers.arxiv_2208_10626.norm_eq_iSup_Ico_of_hasNonnegTaylorCoeffs`,
  `Papers.arxiv_2208_10626.hasNonnegTaylorCoeffs_taylorPoly`,
  `Papers.arxiv_2208_10626.norm_taylorPoly_le_of_hasNonnegTaylorCoeffs`:
  radial maximization of the Bloch derivative weight and contraction of the Bloch norm under
  Taylor polynomial truncation for functions with non-negative Taylor coefficients.
* `Papers.arxiv_2208_10626.coeffShiftCompetitor`,
  `Papers.arxiv_2208_10626.norm_coeffShiftCompetitor_le`,
  `Papers.arxiv_2208_10626.truncatedArea_coeffShiftCompetitor`,
  `Papers.arxiv_2208_10626.re_taylorCoeff_le_of_isExtremalNonnegTruncatedArea`:
  two-term monomial-shift competitor $g(z) = f(z) - b_k z^k + \frac{k}{m} b_k z^m$ and the
  coefficient decay bound $b_m \le \frac{m - k}{2m} b_k$ for extremal functions.
* `Papers.arxiv_2208_10626.truncatedArea_le_of_hasNonnegTaylorCoeffs`,
  `Papers.arxiv_2208_10626.truncatedArea_eq_iff_of_hasNonnegTaylorCoeffs`,
  `Papers.arxiv_2208_10626.maxTruncatedAreaNonneg_eq`,
  `Papers.arxiv_2208_10626.isExtremalNonnegTruncatedArea_iff_eq_monomial`,
  `Papers.arxiv_2208_10626.truncatedArea_le_of_exp_linear_phase`,
  `Papers.arxiv_2208_10626.truncatedArea_eq_iff_of_exp_linear_phase`:
  sharp bound $\Phi_n(f) \le n B_n^2$ for all $n \ge 2$ and uniqueness of the extremal monomial
  $B_n z^n$ under non-negative or linear-phase Taylor coefficients.
* `Papers.arxiv_2208_10626.weightedTruncatedArea_two_le`,
  `Papers.arxiv_2208_10626.weightedTruncatedArea_le_of_le`,
  `Papers.arxiv_2208_10626.weightedTruncatedArea_le_of_two_le`,
  `Papers.arxiv_2208_10626.weightedTruncatedArea_le_of_one_le_of_hasNonnegTaylorCoeffs`,
  `Papers.arxiv_2208_10626.exists_gt_weightedTruncatedArea_of_lt_one`:
  sharp weighted estimates $\Phi_n^t(f) \le n^t B_n^2$ for $t \ge 2$ on the full normalized Bloch
  ball and $t \ge 1$ under non-negative Taylor coefficients, together with asymptotic failure for
  every $t < 1$.

## Source correspondence

Corresponds to `arXiv:2208.10626v2`:
* Subsection 2.2: restricted extremal problem, radial Bloch-norm identity and Taylor polynomial
  contraction,
  coefficient decay for extremal functions, sharp truncated area theorem
  for non-negative Taylor coefficients, and linear-phase extension.
* Section 3: quadratic weight $t = 2$, monotonicity in the weight
  exponent, general weighted estimates, and asymptotic counterexamples for
  $t < 1$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_10626

open Complex Filter Metric Set Topology
open scoped Real

/-! ### Section 1: Non-Negative Taylor Coefficients and the Restricted Extremal Problem -/

/-- Predicate asserting that every Taylor coefficient $b_j$ ($j \ge 1$) of `f : DiskBlochSpace`
is real and non-negative. -/
def HasNonnegTaylorCoeffs (f : DiskBlochSpace) : Prop :=
  ∀ j : ℕ, 1 ≤ j →
    (DiskBlochSpace.taylorCoeffCLM j f).im = 0 ∧ 0 ≤ (DiskBlochSpace.taylorCoeffCLM j f).re

/-- Definitional unfolding of `HasNonnegTaylorCoeffs`. -/
theorem hasNonnegTaylorCoeffs_def (f : DiskBlochSpace) :
    HasNonnegTaylorCoeffs f = (∀ j : ℕ, 1 ≤ j → (DiskBlochSpace.taylorCoeffCLM j f).im = 0 ∧
      0 ≤ (DiskBlochSpace.taylorCoeffCLM j f).re) := by rfl

/-- Logical equivalence unfolding `HasNonnegTaylorCoeffs`. -/
theorem hasNonnegTaylorCoeffs_iff {f : DiskBlochSpace} :
    HasNonnegTaylorCoeffs f ↔ ∀ j : ℕ, 1 ≤ j → (DiskBlochSpace.taylorCoeffCLM j f).im = 0 ∧
      0 ≤ (DiskBlochSpace.taylorCoeffCLM j f).re := Iff.rfl

/-- Under `HasNonnegTaylorCoeffs f`, every Taylor coefficient of index `1 ≤ j` equals the coercion
of its real part to `ℂ`. -/
theorem taylorCoeffCLM_eq_ofReal_re {f : DiskBlochSpace} (hf : HasNonnegTaylorCoeffs f) {j : ℕ}
    (hj : 1 ≤ j) :
    DiskBlochSpace.taylorCoeffCLM j f = ((DiskBlochSpace.taylorCoeffCLM j f).re : ℂ) :=
  Complex.ext (Complex.ofReal_re _).symm
    ((hasNonnegTaylorCoeffs_iff.mp hf j hj).1.trans (Complex.ofReal_im _).symm)

/-- Under `HasNonnegTaylorCoeffs f`, the norm of the `j`-th Taylor coefficient (`1 ≤ j`) coincides
with its real part. -/
theorem norm_taylorCoeffCLM_eq_re {f : DiskBlochSpace} (hf : HasNonnegTaylorCoeffs f) {j : ℕ}
    (hj : 1 ≤ j) :
    ‖DiskBlochSpace.taylorCoeffCLM j f‖ = (DiskBlochSpace.taylorCoeffCLM j f).re := by
  nth_rw 1 [taylorCoeffCLM_eq_ofReal_re hf hj]
  exact Complex.norm_of_nonneg (hasNonnegTaylorCoeffs_iff.mp hf j hj).2

/-- The zero Bloch function has non-negative Taylor coefficients. -/
@[simp] theorem hasNonnegTaylorCoeffs_zero : HasNonnegTaylorCoeffs 0 := by
  rw [hasNonnegTaylorCoeffs_iff]; intro j _; simp

/-- Every monomial $z^m$ in `DiskBlochSpace` has non-negative Taylor coefficients. -/
@[simp] theorem hasNonnegTaylorCoeffs_monomial (m : ℕ) :
    HasNonnegTaylorCoeffs (DiskBlochSpace.monomial m) := by
  rw [hasNonnegTaylorCoeffs_iff]; intro j _
  rw [DiskBlochSpace.taylorCoeffCLM_monomial]; split_ifs <;> simp

/-- `HasNonnegTaylorCoeffs` is closed under addition. -/
theorem HasNonnegTaylorCoeffs.add {f g : DiskBlochSpace} (hf : HasNonnegTaylorCoeffs f)
    (hg : HasNonnegTaylorCoeffs g) : HasNonnegTaylorCoeffs (f + g) := by
  rw [hasNonnegTaylorCoeffs_iff] at hf hg ⊢; intro j hj; rw [map_add]
  exact ⟨by simp [(hf j hj).1, (hg j hj).1], by simpa using add_nonneg (hf j hj).2 (hg j hj).2⟩

/-- `HasNonnegTaylorCoeffs` is closed under scaling by `(c : ℂ)` for `0 ≤ c`. -/
theorem HasNonnegTaylorCoeffs.smul_ofReal {c : ℝ} (hc : 0 ≤ c) {f : DiskBlochSpace}
    (hf : HasNonnegTaylorCoeffs f) : HasNonnegTaylorCoeffs ((c : ℂ) • f) := by
  rw [hasNonnegTaylorCoeffs_iff]; intro j hj
  rw [(DiskBlochSpace.taylorCoeffCLM j).map_smul, smul_eq_mul, taylorCoeffCLM_eq_ofReal_re hf hj,
    ← Complex.ofReal_mul]
  exact ⟨Complex.ofReal_im _,
    (Complex.ofReal_re _).symm ▸ mul_nonneg hc (hasNonnegTaylorCoeffs_iff.mp hf j hj).2⟩

/-- Membership in the restricted competition class of origin-normalized Bloch unit-ball functions
with non-negative Taylor coefficients. -/
def IsNormalizedNonnegBloch (f : DiskBlochSpace) : Prop :=
  IsNormalizedBlochBall f ∧ HasNonnegTaylorCoeffs f

/-- Definitional unfolding of `IsNormalizedNonnegBloch`. -/
theorem isNormalizedNonnegBloch_def (f : DiskBlochSpace) :
    IsNormalizedNonnegBloch f = (IsNormalizedBlochBall f ∧ HasNonnegTaylorCoeffs f) := by rfl

/-- Logical equivalence unfolding `IsNormalizedNonnegBloch`. -/
@[simp] theorem isNormalizedNonnegBloch_iff {f : DiskBlochSpace} :
    IsNormalizedNonnegBloch f ↔ IsNormalizedBlochBall f ∧ HasNonnegTaylorCoeffs f := Iff.rfl

/-- Supremum of `truncatedArea n` over the restricted class `IsNormalizedNonnegBloch`. -/
noncomputable def maxTruncatedAreaNonneg (n : ℕ) : ℝ :=
  sSup (truncatedArea n '' {f | IsNormalizedNonnegBloch f})

/-- Definitional unfolding of `maxTruncatedAreaNonneg`. -/
theorem maxTruncatedAreaNonneg_def (n : ℕ) :
    maxTruncatedAreaNonneg n = sSup (truncatedArea n '' {f | IsNormalizedNonnegBloch f}) := by rfl

private lemma bddAbove_truncatedArea_normalizedNonnegBloch (n : ℕ) :
    BddAbove (truncatedArea n '' {f | IsNormalizedNonnegBloch f}) :=
  ⟨maxTruncatedArea n, fun _ ⟨_, hf, hEq⟩ ↦
    hEq ▸ truncatedArea_le_maxTruncatedArea (isNormalizedNonnegBloch_iff.mp hf).1⟩

/-- Every function satisfying `IsNormalizedNonnegBloch` has `truncatedArea n` bounded above by
`maxTruncatedAreaNonneg n`. -/
theorem truncatedArea_le_maxTruncatedAreaNonneg {n : ℕ} {f : DiskBlochSpace}
    (hf : IsNormalizedNonnegBloch f) :
    truncatedArea n f ≤ maxTruncatedAreaNonneg n := by
  rw [maxTruncatedAreaNonneg_def]
  exact le_csSup (bddAbove_truncatedArea_normalizedNonnegBloch n) ⟨f, hf, rfl⟩

/-- The restricted supremum `maxTruncatedAreaNonneg n` does not exceed `maxTruncatedArea n`. -/
theorem maxTruncatedAreaNonneg_le_maxTruncatedArea (n : ℕ) :
    maxTruncatedAreaNonneg n ≤ maxTruncatedArea n := by
  rw [maxTruncatedAreaNonneg_def]
  have h0 : IsNormalizedNonnegBloch 0 := isNormalizedNonnegBloch_iff.mpr
    ⟨isNormalizedBlochBall_iff.mpr ⟨rfl, by simp⟩, hasNonnegTaylorCoeffs_zero⟩
  exact csSup_le ⟨truncatedArea n 0, 0, h0, rfl⟩ fun _ ⟨_, hf, hEq⟩ ↦
    hEq ▸ truncatedArea_le_maxTruncatedArea (isNormalizedNonnegBloch_iff.mp hf).1

/-- Predicate stating that `f` attains `maxTruncatedAreaNonneg n` in `IsNormalizedNonnegBloch`. -/
def IsExtremalNonnegTruncatedArea (n : ℕ) (f : DiskBlochSpace) : Prop :=
  IsNormalizedNonnegBloch f ∧ truncatedArea n f = maxTruncatedAreaNonneg n

/-- Definitional unfolding of `IsExtremalNonnegTruncatedArea`. -/
theorem isExtremalNonnegTruncatedArea_def (n : ℕ) (f : DiskBlochSpace) :
    IsExtremalNonnegTruncatedArea n f =
      (IsNormalizedNonnegBloch f ∧ truncatedArea n f = maxTruncatedAreaNonneg n) := by rfl

/-- Logical equivalence unfolding `IsExtremalNonnegTruncatedArea`. -/
@[simp] theorem isExtremalNonnegTruncatedArea_iff {n : ℕ} {f : DiskBlochSpace} :
    IsExtremalNonnegTruncatedArea n f ↔
      IsNormalizedNonnegBloch f ∧ truncatedArea n f = maxTruncatedAreaNonneg n := Iff.rfl

private lemma tendsto_finset_sum_aux (s : Finset ℕ) (a : ℕ → ℕ → ℝ) (b : ℕ → ℝ)
    (ha : ∀ k ∈ s, Tendsto (fun m ↦ a k m) atTop (𝓝 (b k))) :
    Tendsto (fun m ↦ ∑ k ∈ s, a k m) atTop (𝓝 (∑ k ∈ s, b k)) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert k s hks ih =>
    simp only [Finset.sum_insert hks]
    exact (ha k (Finset.mem_insert_self k s)).add
      (ih fun j hj ↦ ha j (Finset.mem_insert_of_mem hj))

/-- Existence of an extremal function attaining `maxTruncatedAreaNonneg n` for every `n : ℕ`. -/
theorem exists_isExtremalNonnegTruncatedArea (n : ℕ) :
    ∃ F : DiskBlochSpace, IsExtremalNonnegTruncatedArea n F := by
  set S : Set ℝ := truncatedArea n '' {f | IsNormalizedNonnegBloch f}
  have h0_mem : IsNormalizedNonnegBloch 0 := isNormalizedNonnegBloch_iff.mpr
    ⟨isNormalizedBlochBall_iff.mpr ⟨rfl, by simp⟩, hasNonnegTaylorCoeffs_zero⟩
  have hS_ne : S.Nonempty := ⟨truncatedArea n 0, 0, h0_mem, rfl⟩
  have hex_seq : ∀ m : ℕ, ∃ f : DiskBlochSpace, IsNormalizedNonnegBloch f ∧
      maxTruncatedAreaNonneg n - ((m : ℝ) + 1)⁻¹ < truncatedArea n f := fun m ↦ by
    have hlt : maxTruncatedAreaNonneg n - ((m : ℝ) + 1)⁻¹ < sSup S := by
      rw [← maxTruncatedAreaNonneg_def]
      linarith [inv_pos.mpr (by positivity : (0 : ℝ) < (m : ℝ) + 1)]
    obtain ⟨_, ⟨f, hf, rfl⟩, hy⟩ := exists_lt_of_lt_csSup hS_ne hlt
    exact ⟨f, hf, hy⟩
  choose u hu_cls hu_gt using hex_seq
  obtain ⟨φ, F, hφ, hF_ball, hF_coeff⟩ :=
    exists_bloch_subseq_limit u fun m ↦ (isNormalizedNonnegBloch_iff.mp (hu_cls m)).1
  have hF_nonneg : HasNonnegTaylorCoeffs F := by
    rw [hasNonnegTaylorCoeffs_iff]; intro j hj
    have him_lim := Complex.continuous_im.continuousAt.tendsto.comp (hF_coeff j)
    have hre_lim := Complex.continuous_re.continuousAt.tendsto.comp (hF_coeff j)
    have him_eq : (fun m ↦ (DiskBlochSpace.taylorCoeffCLM j (u (φ m))).im) = fun _ ↦ (0 : ℝ) :=
      funext fun m ↦
        (hasNonnegTaylorCoeffs_iff.mp (isNormalizedNonnegBloch_iff.mp (hu_cls (φ m))).2 j hj).1
    rw [Function.comp_def, him_eq] at him_lim
    exact ⟨tendsto_nhds_unique him_lim tendsto_const_nhds, ge_of_tendsto' hre_lim fun m ↦
      (hasNonnegTaylorCoeffs_iff.mp (isNormalizedNonnegBloch_iff.mp (hu_cls (φ m))).2 j hj).2⟩
  have hF_cls : IsNormalizedNonnegBloch F := isNormalizedNonnegBloch_iff.mpr ⟨hF_ball, hF_nonneg⟩
  have hF_lim : Tendsto (fun m ↦ truncatedArea n (u (φ m))) atTop (𝓝 (truncatedArea n F)) := by
    simp only [truncatedArea_def]
    exact tendsto_finset_sum_aux _ _ _ fun k _ ↦
      tendsto_const_nhds.mul (((hF_coeff k).norm).pow 2)
  have hinv_lim : Tendsto (fun m : ℕ ↦ maxTruncatedAreaNonneg n - ((φ m : ℝ) + 1)⁻¹) atTop
      (𝓝 (maxTruncatedAreaNonneg n)) := by
    have h1 : Tendsto (fun m : ℕ ↦ ((φ m : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        ((tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop).atTop_add tendsto_const_nhds)
    simpa using tendsto_const_nhds.sub h1
  have hM_lim := tendsto_of_tendsto_of_tendsto_of_le_of_le hinv_lim tendsto_const_nhds
    (fun m ↦ (hu_gt (φ m)).le) (fun m ↦ truncatedArea_le_maxTruncatedAreaNonneg (hu_cls (φ m)))
  exact ⟨F, isExtremalNonnegTruncatedArea_iff.mpr ⟨hF_cls, tendsto_nhds_unique hF_lim hM_lim⟩⟩

private lemma isNormalizedNonnegBloch_wirthsBound_smul_monomial {n : ℕ} (hn : 1 ≤ n) :
    IsNormalizedNonnegBloch ((wirthsBound n : ℂ) • DiskBlochSpace.monomial n) := by
  rw [isNormalizedNonnegBloch_iff, isNormalizedBlochBall_iff]
  refine ⟨⟨?_, (norm_wirthsBound_smul_monomial hn).le⟩,
    (hasNonnegTaylorCoeffs_monomial n).smul_ofReal (wirthsBound_nonneg n)⟩
  rw [DiskBlochSpace.smul_apply, DiskBlochSpace.monomial_apply_of_mem n (mem_ball_self one_pos),
    zero_pow (by omega), mul_zero]

/-- Monomial lower bound $n B_n^2 \le \sup \Phi_n$ on `IsNormalizedNonnegBloch` for `1 ≤ n`. -/
theorem mul_wirthsBound_sq_le_maxTruncatedAreaNonneg {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) * wirthsBound n ^ 2 ≤ maxTruncatedAreaNonneg n := by
  have hg_val : truncatedArea n ((wirthsBound n : ℂ) • DiskBlochSpace.monomial n) =
      (n : ℝ) * wirthsBound n ^ 2 := by
    rw [truncatedArea_smul, Complex.norm_of_nonneg (wirthsBound_nonneg n), truncatedArea_monomial,
      ite_eq_left_iff.mpr fun h ↦ absurd ⟨hn, le_rfl⟩ h, mul_comm]
  exact hg_val ▸
    truncatedArea_le_maxTruncatedAreaNonneg (isNormalizedNonnegBloch_wirthsBound_smul_monomial hn)

/-- Every extremal function `F` for `maxTruncatedAreaNonneg n` (`1 ≤ n`) has unit Bloch norm
`‖F‖ = 1`. -/
theorem norm_eq_one_of_isExtremalNonnegTruncatedArea {n : ℕ} {F : DiskBlochSpace} (hn : 1 ≤ n)
    (hF : IsExtremalNonnegTruncatedArea n F) : ‖F‖ = 1 := by
  obtain ⟨hF_cls, hF_max⟩ := isExtremalNonnegTruncatedArea_iff.mp hF
  obtain ⟨hF_ball, hF_nn⟩ := isNormalizedNonnegBloch_iff.mp hF_cls
  obtain ⟨hF0, hF_le⟩ := isNormalizedBlochBall_iff.mp hF_ball
  rcases eq_or_lt_of_le hF_le with hEq | hlt
  · exact hEq
  · exfalso
    have hM_pos : 0 < maxTruncatedAreaNonneg n :=
      (mul_pos (Nat.cast_pos.mpr (by omega)) (sq_pos_of_pos (wirthsBound_pos hn))).trans_le
        (mul_wirthsBound_sq_le_maxTruncatedAreaNonneg hn)
    have hF_area_pos : 0 < truncatedArea n F := hF_max.symm ▸ hM_pos
    have hF_ne : F ≠ 0 := by rintro rfl; simp [truncatedArea_def] at hF_area_pos
    have hF_norm_pos : 0 < ‖F‖ := norm_pos_iff.mpr hF_ne
    let G : DiskBlochSpace := ((‖F‖⁻¹ : ℝ) : ℂ) • F
    have hG_cls : IsNormalizedNonnegBloch G := by
      rw [isNormalizedNonnegBloch_iff, isNormalizedBlochBall_iff]
      refine ⟨⟨by change (((‖F‖⁻¹ : ℝ) : ℂ) • F) 0 = 0
                  rw [DiskBlochSpace.smul_apply, hF0, mul_zero],
               by change ‖((‖F‖⁻¹ : ℝ) : ℂ) • F‖ ≤ 1
                  rw [norm_smul, Complex.norm_of_nonneg (inv_nonneg.mpr hF_norm_pos.le),
                    inv_mul_cancel₀ hF_norm_pos.ne']⟩,
        hF_nn.smul_ofReal (inv_nonneg.mpr hF_norm_pos.le)⟩
    have hG_area : truncatedArea n G = (‖F‖⁻¹) ^ 2 * truncatedArea n F := by
      change truncatedArea n (((‖F‖⁻¹ : ℝ) : ℂ) • F) = _
      rw [truncatedArea_smul, Complex.norm_of_nonneg (inv_nonneg.mpr hF_norm_pos.le)]
    have h1 : 1 < ‖F‖⁻¹ := (one_lt_inv₀ hF_norm_pos).mpr hlt
    have hinv_gt : 1 < (‖F‖⁻¹) ^ 2 := by nlinarith
    exact not_le_of_gt (by rw [hG_area, ← hF_max]; nlinarith :
      maxTruncatedAreaNonneg n < truncatedArea n G) (truncatedArea_le_maxTruncatedAreaNonneg hG_cls)

/-! ### Section 2: Radial Bloch-Norm Formula and Taylor Truncation Contraction -/

private lemma deriv_series_term_ofReal {f : DiskBlochSpace} (hf : HasNonnegTaylorCoeffs f)
    (r : ℝ) (k : ℕ) :
    ((k + 1 : ℕ) : ℂ) * DiskBlochSpace.taylorCoeffCLM (k + 1) f * (r : ℂ) ^ k =
      ((((k + 1 : ℕ) : ℝ) * (DiskBlochSpace.taylorCoeffCLM (k + 1) f).re * r ^ k : ℝ) : ℂ) := by
  nth_rw 1 [taylorCoeffCLM_eq_ofReal_re hf (Nat.succ_le_succ (Nat.zero_le k))]
  push_cast; ring

/-- Real power-series expansion of `(deriv f (r : ℂ)).re` along `[0, 1)` for `f : DiskBlochSpace`
satisfying `HasNonnegTaylorCoeffs f`. -/
theorem hasSum_re_deriv_ofReal_of_hasNonnegTaylorCoeffs {f : DiskBlochSpace}
    (hf : HasNonnegTaylorCoeffs f) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum
      (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * (DiskBlochSpace.taylorCoeffCLM (k + 1) f).re * r ^ k)
      (deriv f (r : ℂ)).re := by
  have hr_mem : (r : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_of_nonneg hr0]; exact hr1
  refine (Complex.reCLM.hasSum (hasSum_deriv_taylorCoeff f hr_mem)).congr_fun fun k ↦ ?_
  rw [Complex.reCLM_apply, deriv_series_term_ofReal hf r k, Complex.ofReal_re]

/-- For `f : DiskBlochSpace` with `HasNonnegTaylorCoeffs f` and `0 ≤ r < 1`, `deriv f (r : ℂ)`
has zero imaginary part. -/
theorem im_deriv_ofReal_of_hasNonnegTaylorCoeffs {f : DiskBlochSpace}
    (hf : HasNonnegTaylorCoeffs f) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (deriv f (r : ℂ)).im = 0 := by
  have hr_mem : (r : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_of_nonneg hr0]; exact hr1
  have him : HasSum (fun _ : ℕ ↦ (0 : ℝ)) (deriv f (r : ℂ)).im :=
    (Complex.imCLM.hasSum (hasSum_deriv_taylorCoeff f hr_mem)).congr_fun fun k ↦ by
      rw [Complex.imCLM_apply, deriv_series_term_ofReal hf r k, Complex.ofReal_im]
  exact him.unique hasSum_zero

/-- For `f : DiskBlochSpace` with `HasNonnegTaylorCoeffs f` and `0 ≤ r < 1`, the real part of
`deriv f (r : ℂ)` is non-negative. -/
theorem re_deriv_ofReal_nonneg_of_hasNonnegTaylorCoeffs {f : DiskBlochSpace}
    (hf : HasNonnegTaylorCoeffs f) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    0 ≤ (deriv f (r : ℂ)).re :=
  (hasSum_re_deriv_ofReal_of_hasNonnegTaylorCoeffs hf hr0 hr1).nonneg fun k ↦
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (hasNonnegTaylorCoeffs_iff.mp hf (k + 1) (Nat.succ_le_succ (Nat.zero_le k))).2)
      (pow_nonneg hr0 k)

/-- For `f : DiskBlochSpace` with `HasNonnegTaylorCoeffs f` and `0 ≤ r < 1`, the norm of
`deriv f (r : ℂ)` coincides with its real part. -/
theorem norm_deriv_ofReal_eq_re_of_hasNonnegTaylorCoeffs {f : DiskBlochSpace}
    (hf : HasNonnegTaylorCoeffs f) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ‖deriv f (r : ℂ)‖ = (deriv f (r : ℂ)).re := by
  have h_eq : deriv f (r : ℂ) = ((deriv f (r : ℂ)).re : ℂ) :=
    Complex.ext (Complex.ofReal_re _).symm
      ((im_deriv_ofReal_of_hasNonnegTaylorCoeffs hf hr0 hr1).trans (Complex.ofReal_im _).symm)
  nth_rw 1 [h_eq]
  exact Complex.norm_of_nonneg (re_deriv_ofReal_nonneg_of_hasNonnegTaylorCoeffs hf hr0 hr1)

/-- Radial derivative majorization `‖deriv f z‖ ≤ (deriv f (‖z‖ : ℂ)).re` on the open unit disc
for `f : DiskBlochSpace` satisfying `HasNonnegTaylorCoeffs f`. -/
theorem norm_deriv_le_re_deriv_norm_of_hasNonnegTaylorCoeffs {f : DiskBlochSpace}
    (hf : HasNonnegTaylorCoeffs f) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖deriv f z‖ ≤ (deriv f (‖z‖ : ℂ)).re := by
  have hz_sum := hasSum_deriv_taylorCoeff f hz
  have hr_sum := hasSum_re_deriv_ofReal_of_hasNonnegTaylorCoeffs hf (norm_nonneg z)
    (mem_ball_zero_iff.mp hz)
  have hnorm_sum := hr_sum.congr_fun fun k ↦ by
    rw [← norm_pow z k, ← norm_taylorCoeffCLM_eq_re hf (Nat.succ_le_succ (Nat.zero_le k)),
      ← Complex.norm_natCast (k + 1), ← norm_mul, ← norm_mul]
  exact le_of_tendsto_of_tendsto hz_sum.norm hnorm_sum
    (Eventually.of_forall fun s ↦ norm_sum_le s _)

/-- Radial derivative majorization `‖deriv f z‖ ≤ ‖deriv f (‖z‖ : ℂ)‖` on the open unit disc
for `f : DiskBlochSpace` satisfying `HasNonnegTaylorCoeffs f`. -/
theorem norm_deriv_le_norm_deriv_norm_of_hasNonnegTaylorCoeffs {f : DiskBlochSpace}
    (hf : HasNonnegTaylorCoeffs f) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖deriv f z‖ ≤ ‖deriv f (‖z‖ : ℂ)‖ := by
  rw [norm_deriv_ofReal_eq_re_of_hasNonnegTaylorCoeffs hf (norm_nonneg z)
    (mem_ball_zero_iff.mp hz)]
  exact norm_deriv_le_re_deriv_norm_of_hasNonnegTaylorCoeffs hf hz

/-- Radial formula for the Bloch seminorm when `HasNonnegTaylorCoeffs f`:
`f.seminorm = ⨆ r ∈ [0, 1), (1 - r^2) * ‖deriv f (r : ℂ)‖`. -/
theorem seminorm_eq_iSup_Ico_of_hasNonnegTaylorCoeffs {f : DiskBlochSpace}
    (hf : HasNonnegTaylorCoeffs f) :
    f.seminorm = ⨆ r : Set.Ico (0 : ℝ) 1, (1 - (r : ℝ) ^ 2) * ‖deriv f ((r : ℝ) : ℂ)‖ := by
  have hmem : ∀ r : Set.Ico (0 : ℝ) 1, ((r : ℝ) : ℂ) ∈ ball (0 : ℂ) 1 := fun r ↦ by
    rw [mem_ball_zero_iff, Complex.norm_of_nonneg r.2.1]; exact r.2.2
  have hle_sem : ∀ r : Set.Ico (0 : ℝ) 1,
      (1 - (r : ℝ) ^ 2) * ‖deriv f ((r : ℝ) : ℂ)‖ ≤ f.seminorm := fun r ↦ by
    simpa [Complex.norm_of_nonneg r.2.1] using f.one_sub_sq_mul_norm_deriv_le_seminorm (hmem r)
  have hbdd : BddAbove (Set.range fun r : Set.Ico (0 : ℝ) 1 ↦
      (1 - (r : ℝ) ^ 2) * ‖deriv f ((r : ℝ) : ℂ)‖) :=
    ⟨f.seminorm, by rintro _ ⟨r, rfl⟩; exact hle_sem r⟩
  have _ : Nonempty (Set.Ico (0 : ℝ) 1) := ⟨⟨0, left_mem_Ico.mpr zero_lt_one⟩⟩
  refine le_antisymm ?_ (ciSup_le hle_sem)
  rw [f.seminorm_le_iff]; intro z hz
  let r : Set.Ico (0 : ℝ) 1 := ⟨‖z‖, norm_nonneg z, mem_ball_zero_iff.mp hz⟩
  have h1z : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]
  exact (mul_le_mul_of_nonneg_left (norm_deriv_le_norm_deriv_norm_of_hasNonnegTaylorCoeffs hf hz)
    h1z).trans (le_ciSup hbdd r)

/-- Radial Bloch-norm formula for origin-normalized functions with non-negative Taylor coefficients:
if `f 0 = 0` and `HasNonnegTaylorCoeffs f`, then
`‖f‖ = ⨆ r : Set.Ico (0 : ℝ) 1, (1 - (r : ℝ) ^ 2) * ‖deriv f ((r : ℝ) : ℂ)‖`. -/
theorem norm_eq_iSup_Ico_of_hasNonnegTaylorCoeffs {f : DiskBlochSpace} (hf0 : f 0 = 0)
    (hf : HasNonnegTaylorCoeffs f) :
    ‖f‖ = ⨆ r : Set.Ico (0 : ℝ) 1, (1 - (r : ℝ) ^ 2) * ‖deriv f ((r : ℝ) : ℂ)‖ := by
  rw [f.norm_eq_norm_zero_add_seminorm, hf0, norm_zero, zero_add,
    seminorm_eq_iSup_Ico_of_hasNonnegTaylorCoeffs hf]

/-- Truncating a function with non-negative Taylor coefficients to its `n`-th Taylor polynomial
preserves `HasNonnegTaylorCoeffs`. -/
theorem hasNonnegTaylorCoeffs_taylorPoly (n : ℕ) {f : DiskBlochSpace}
    (hf : HasNonnegTaylorCoeffs f) : HasNonnegTaylorCoeffs (taylorPoly n f) := by
  rw [hasNonnegTaylorCoeffs_iff]; intro j hj; rw [taylorCoeffCLM_taylorPoly]
  split_ifs with hjn
  · exact hasNonnegTaylorCoeffs_iff.mp hf j hj
  · simp

/-- Taylor polynomial truncation does not increase the Bloch seminorm when `f` has non-negative
Taylor coefficients. -/
theorem seminorm_taylorPoly_le_of_hasNonnegTaylorCoeffs (n : ℕ) {f : DiskBlochSpace}
    (hf : HasNonnegTaylorCoeffs f) : (taylorPoly n f).seminorm ≤ f.seminorm := by
  have hp_nn := hasNonnegTaylorCoeffs_taylorPoly n hf
  rw [seminorm_eq_iSup_Ico_of_hasNonnegTaylorCoeffs hp_nn]
  have _ : Nonempty (Set.Ico (0 : ℝ) 1) := ⟨⟨0, left_mem_Ico.mpr zero_lt_one⟩⟩
  refine ciSup_le fun r ↦ ?_
  have hr0 : 0 ≤ (r : ℝ) := r.2.1
  have hr1 : (r : ℝ) < 1 := r.2.2
  have hp_sum := hasSum_re_deriv_ofReal_of_hasNonnegTaylorCoeffs hp_nn hr0 hr1
  have hf_sum := hasSum_re_deriv_ofReal_of_hasNonnegTaylorCoeffs hf hr0 hr1
  have hderiv_le : ‖deriv (taylorPoly n f) ((r : ℝ) : ℂ)‖ ≤ ‖deriv f ((r : ℝ) : ℂ)‖ := by
    rw [norm_deriv_ofReal_eq_re_of_hasNonnegTaylorCoeffs hp_nn hr0 hr1,
      norm_deriv_ofReal_eq_re_of_hasNonnegTaylorCoeffs hf hr0 hr1]
    refine le_of_tendsto_of_tendsto hp_sum hf_sum
      (Eventually.of_forall fun s ↦ Finset.sum_le_sum fun k _ ↦ ?_)
    rw [taylorCoeffCLM_taylorPoly]; split_ifs with hk
    · exact le_rfl
    · simp only [Complex.zero_re, mul_zero, zero_mul]
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
        (hasNonnegTaylorCoeffs_iff.mp hf (k + 1) (Nat.succ_le_succ (Nat.zero_le k))).2)
        (pow_nonneg hr0 k)
  have hr_mem : ((r : ℝ) : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_of_nonneg hr0]; exact hr1
  have hsem_bd : (1 - (r : ℝ) ^ 2) * ‖deriv f ((r : ℝ) : ℂ)‖ ≤ f.seminorm := by
    simpa [Complex.norm_of_nonneg hr0] using f.one_sub_sq_mul_norm_deriv_le_seminorm hr_mem
  exact (mul_le_mul_of_nonneg_left hderiv_le (by nlinarith)).trans hsem_bd

/-- Taylor polynomial contraction on the Bloch norm: if `f 0 = 0` and `HasNonnegTaylorCoeffs f`,
then `‖taylorPoly n f‖ ≤ ‖f‖`. -/
theorem norm_taylorPoly_le_of_hasNonnegTaylorCoeffs (n : ℕ) {f : DiskBlochSpace} (hf0 : f 0 = 0)
    (hf : HasNonnegTaylorCoeffs f) : ‖taylorPoly n f‖ ≤ ‖f‖ := by
  rw [(taylorPoly n f).norm_eq_norm_zero_add_seminorm, f.norm_eq_norm_zero_add_seminorm,
    taylorPoly_zero_apply, hf0, norm_zero, zero_add, zero_add]
  exact seminorm_taylorPoly_le_of_hasNonnegTaylorCoeffs n hf

/-! ### Section 3: Competitor Construction and Taylor Coefficient Decay -/

/-- Two-term monomial-shift competitor $g(z) = f(z) - b_k z^k + \frac{k}{m} b_k z^m$ associated to
indices `k` and `m`, where $b_k = \mathrm{Re}\, b_k(f)$. -/
noncomputable def coeffShiftCompetitor (k m : ℕ) (f : DiskBlochSpace) : DiskBlochSpace :=
  f - ((DiskBlochSpace.taylorCoeffCLM k f).re : ℂ) • DiskBlochSpace.monomial k +
    (((k : ℝ) / (m : ℝ) * (DiskBlochSpace.taylorCoeffCLM k f).re : ℝ) : ℂ) •
      DiskBlochSpace.monomial m

/-- Definitional unfolding of `coeffShiftCompetitor`. -/
theorem coeffShiftCompetitor_def (k m : ℕ) (f : DiskBlochSpace) :
    coeffShiftCompetitor k m f =
      f - ((DiskBlochSpace.taylorCoeffCLM k f).re : ℂ) • DiskBlochSpace.monomial k +
        (((k : ℝ) / (m : ℝ) * (DiskBlochSpace.taylorCoeffCLM k f).re : ℝ) : ℂ) •
          DiskBlochSpace.monomial m := by rfl

/-- Evaluation of `coeffShiftCompetitor k m f` at the origin when `1 ≤ k` and `k < m`. -/
theorem coeffShiftCompetitor_zero_apply {k m : ℕ} (hk : 1 ≤ k) (hkm : k < m)
    (f : DiskBlochSpace) : coeffShiftCompetitor k m f 0 = f 0 := by
  rw [coeffShiftCompetitor_def, DiskBlochSpace.add_apply, DiskBlochSpace.sub_apply,
    DiskBlochSpace.smul_apply, DiskBlochSpace.smul_apply,
    DiskBlochSpace.monomial_apply_of_mem k (mem_ball_self one_pos),
    DiskBlochSpace.monomial_apply_of_mem m (mem_ball_self one_pos),
    zero_pow (by omega), zero_pow (by omega)]
  ring

private lemma taylorCoeffCLM_coeffShiftCompetitor {k m : ℕ} (hk : 1 ≤ k) (hkm : k < m)
    {f : DiskBlochSpace} (hf : HasNonnegTaylorCoeffs f) (j : ℕ) :
    DiskBlochSpace.taylorCoeffCLM j (coeffShiftCompetitor k m f) =
      if j = k then 0
      else if j = m then
        (((DiskBlochSpace.taylorCoeffCLM m f).re +
          (k : ℝ) / (m : ℝ) * (DiskBlochSpace.taylorCoeffCLM k f).re : ℝ) : ℂ)
      else DiskBlochSpace.taylorCoeffCLM j f := by
  rw [coeffShiftCompetitor_def, map_add, map_sub,
    (DiskBlochSpace.taylorCoeffCLM j).map_smul, (DiskBlochSpace.taylorCoeffCLM j).map_smul,
    smul_eq_mul, smul_eq_mul, DiskBlochSpace.taylorCoeffCLM_monomial,
    DiskBlochSpace.taylorCoeffCLM_monomial]
  split_ifs with hjk hjm
  · omega
  · subst j; rw [mul_one, mul_zero, add_zero]
    nth_rw 1 [taylorCoeffCLM_eq_ofReal_re hf hk]; exact sub_self _
  · subst j; rw [mul_zero, sub_zero, mul_one]
    nth_rw 1 [taylorCoeffCLM_eq_ofReal_re hf (by omega : 1 ≤ m)]; push_cast; rfl
  · simp

/-- For `1 ≤ k < m` and `HasNonnegTaylorCoeffs f`, the competitor `coeffShiftCompetitor k m f`
also has non-negative Taylor coefficients. -/
theorem hasNonnegTaylorCoeffs_coeffShiftCompetitor {k m : ℕ} (hk : 1 ≤ k) (hkm : k < m)
    {f : DiskBlochSpace} (hf : HasNonnegTaylorCoeffs f) :
    HasNonnegTaylorCoeffs (coeffShiftCompetitor k m f) := by
  rw [hasNonnegTaylorCoeffs_iff]; intro j hj
  rw [taylorCoeffCLM_coeffShiftCompetitor hk hkm hf j]
  split_ifs with hjk hjm
  · simp
  · refine ⟨Complex.ofReal_im _, ?_⟩
    rw [Complex.ofReal_re]
    have hbk := (hasNonnegTaylorCoeffs_iff.mp hf k hk).2
    have hbm := (hasNonnegTaylorCoeffs_iff.mp hf m (by omega)).2
    positivity
  · exact hasNonnegTaylorCoeffs_iff.mp hf j hj

private lemma deriv_monomial_of_mem (j : ℕ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    deriv (DiskBlochSpace.monomial j) z = (j : ℂ) * z ^ (j - 1) := by
  have hev : (DiskBlochSpace.monomial j : ℂ → ℂ) =ᶠ[𝓝 z] fun w : ℂ ↦ w ^ j :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨ball (0 : ℂ) 1, isOpen_ball.mem_nhds hz,
      fun _ hw ↦ DiskBlochSpace.monomial_apply_of_mem j hw⟩
  rw [hev.deriv_eq]; simp

/-- Bloch-norm contraction `‖coeffShiftCompetitor k m f‖ ≤ ‖f‖` for `1 ≤ k < m` under
`HasNonnegTaylorCoeffs f`. -/
theorem norm_coeffShiftCompetitor_le {k m : ℕ} (hk : 1 ≤ k) (hkm : k < m) {f : DiskBlochSpace}
    (hf : HasNonnegTaylorCoeffs f) : ‖coeffShiftCompetitor k m f‖ ≤ ‖f‖ := by
  let g := coeffShiftCompetitor k m f
  have hg_nn := hasNonnegTaylorCoeffs_coeffShiftCompetitor hk hkm hf
  rw [g.norm_eq_norm_zero_add_seminorm, f.norm_eq_norm_zero_add_seminorm,
    coeffShiftCompetitor_zero_apply hk hkm f, add_le_add_iff_left,
    seminorm_eq_iSup_Ico_of_hasNonnegTaylorCoeffs hg_nn]
  have _ : Nonempty (Set.Ico (0 : ℝ) 1) := ⟨⟨0, left_mem_Ico.mpr zero_lt_one⟩⟩
  refine ciSup_le fun r ↦ ?_
  have hr0 : 0 ≤ (r : ℝ) := r.2.1
  have hr1 : (r : ℝ) < 1 := r.2.2
  have hr_mem : ((r : ℝ) : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_of_nonneg hr0]; exact hr1
  have hderiv_g : deriv g ((r : ℝ) : ℂ) = deriv f ((r : ℝ) : ℂ) +
      (((k : ℝ) * (DiskBlochSpace.taylorCoeffCLM k f).re *
        ((r : ℝ) ^ (m - 1) - (r : ℝ) ^ (k - 1)) : ℝ) : ℂ) := by
    rw [← DiskBlochSpace.derivEvalCLM_apply hr_mem g]; dsimp only [g]
    rw [coeffShiftCompetitor_def, map_add, map_sub,
      (DiskBlochSpace.derivEvalCLM hr_mem).map_smul,
      (DiskBlochSpace.derivEvalCLM hr_mem).map_smul, smul_eq_mul, smul_eq_mul]
    simp only [DiskBlochSpace.derivEvalCLM_apply, deriv_monomial_of_mem _ hr_mem]
    push_cast; field_simp [Nat.cast_ne_zero.mpr (show m ≠ 0 by omega)]; ring
  have hre_le : (deriv g ((r : ℝ) : ℂ)).re ≤ (deriv f ((r : ℝ) : ℂ)).re := by
    have hre_eq := congrArg Complex.re hderiv_g
    simp only [Complex.add_re, Complex.ofReal_re] at hre_eq
    have hpow_le := pow_le_pow_of_le_one hr0 hr1.le (show k - 1 ≤ m - 1 by omega)
    have hkbk := mul_nonneg (Nat.cast_nonneg k) (hasNonnegTaylorCoeffs_iff.mp hf k hk).2
    nlinarith
  have hnorm_le : ‖deriv g ((r : ℝ) : ℂ)‖ ≤ ‖deriv f ((r : ℝ) : ℂ)‖ := by
    rwa [norm_deriv_ofReal_eq_re_of_hasNonnegTaylorCoeffs hg_nn hr0 hr1,
      norm_deriv_ofReal_eq_re_of_hasNonnegTaylorCoeffs hf hr0 hr1]
  have hsem_bd : (1 - (r : ℝ) ^ 2) * ‖deriv f ((r : ℝ) : ℂ)‖ ≤ f.seminorm := by
    simpa [Complex.norm_of_nonneg hr0] using f.one_sub_sq_mul_norm_deriv_le_seminorm hr_mem
  exact (mul_le_mul_of_nonneg_left hnorm_le (by nlinarith)).trans hsem_bd

/-- Exact formula for `truncatedArea n (coeffShiftCompetitor k m f)` when `1 ≤ k < m ≤ n` and
`HasNonnegTaylorCoeffs f`. -/
theorem truncatedArea_coeffShiftCompetitor {n k m : ℕ} (hk : 1 ≤ k) (hkm : k < m) (hmn : m ≤ n)
    {f : DiskBlochSpace} (hf : HasNonnegTaylorCoeffs f) :
    truncatedArea n (coeffShiftCompetitor k m f) =
      2 * (k : ℝ) * (DiskBlochSpace.taylorCoeffCLM k f).re *
          (DiskBlochSpace.taylorCoeffCLM m f).re +
        (k : ℝ) ^ 2 / (m : ℝ) * (DiskBlochSpace.taylorCoeffCLM k f).re ^ 2 -
        (k : ℝ) * (DiskBlochSpace.taylorCoeffCLM k f).re ^ 2 + truncatedArea n f := by
  let g := coeffShiftCompetitor k m f
  have hg_nn := hasNonnegTaylorCoeffs_coeffShiftCompetitor hk hkm hf
  have hk_mem : k ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hk, by omega⟩
  have hm_mem_er : m ∈ (Finset.Icc 1 n).erase k :=
    Finset.mem_erase.mpr ⟨by omega, Finset.mem_Icc.mpr ⟨by omega, hmn⟩⟩
  let rest : Finset ℕ := ((Finset.Icc 1 n).erase k).erase m
  have hsum_split : ∀ h : DiskBlochSpace, truncatedArea n h =
      (∑ j ∈ rest, (j : ℝ) * ‖DiskBlochSpace.taylorCoeffCLM j h‖ ^ 2) +
        (m : ℝ) * ‖DiskBlochSpace.taylorCoeffCLM m h‖ ^ 2 +
        (k : ℝ) * ‖DiskBlochSpace.taylorCoeffCLM k h‖ ^ 2 := fun h ↦ by
    rw [truncatedArea_def, ← Finset.sum_erase_add (Finset.Icc 1 n) _ hk_mem,
      ← Finset.sum_erase_add ((Finset.Icc 1 n).erase k) _ hm_mem_er]
  have hrest_eq : (∑ j ∈ rest, (j : ℝ) * ‖DiskBlochSpace.taylorCoeffCLM j g‖ ^ 2) =
      ∑ j ∈ rest, (j : ℝ) * ‖DiskBlochSpace.taylorCoeffCLM j f‖ ^ 2 :=
    Finset.sum_congr rfl fun j hj ↦ by
      dsimp only [g]
      rw [taylorCoeffCLM_coeffShiftCompetitor hk hkm hf j,
        ite_eq_right (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1,
        ite_eq_right (Finset.mem_erase.mp hj).1]
  have hgk : ‖DiskBlochSpace.taylorCoeffCLM k g‖ = 0 := by
    dsimp only [g]; rw [taylorCoeffCLM_coeffShiftCompetitor hk hkm hf k, ite_eq_left rfl, norm_zero]
  have hgm : ‖DiskBlochSpace.taylorCoeffCLM m g‖ = (DiskBlochSpace.taylorCoeffCLM m f).re +
      (k : ℝ) / (m : ℝ) * (DiskBlochSpace.taylorCoeffCLM k f).re := by
    rw [norm_taylorCoeffCLM_eq_re hg_nn (by omega : 1 ≤ m),
      taylorCoeffCLM_coeffShiftCompetitor hk hkm hf m, ite_eq_right (show m ≠ k by omega),
      ite_eq_left rfl, Complex.ofReal_re]
  rw [hsum_split g, hsum_split f, hrest_eq, hgk, hgm, norm_taylorCoeffCLM_eq_re hf hk,
    norm_taylorCoeffCLM_eq_re hf (by omega : 1 ≤ m)]
  field_simp [Nat.cast_ne_zero.mpr (show m ≠ 0 by omega)]; ring

/-- Coefficient decay estimate for extremal functions of `maxTruncatedAreaNonneg n`: if
`IsExtremalNonnegTruncatedArea n f`, `1 ≤ k < m ≤ n`, and `b_k > 0`, then
`b_m ≤ (m - k) / (2 * m) * b_k`. -/
theorem re_taylorCoeff_le_of_isExtremalNonnegTruncatedArea {n k m : ℕ} {f : DiskBlochSpace}
    (hf : IsExtremalNonnegTruncatedArea n f) (hk : 1 ≤ k) (hkm : k < m) (hmn : m ≤ n)
    (hbk : 0 < (DiskBlochSpace.taylorCoeffCLM k f).re) :
    (DiskBlochSpace.taylorCoeffCLM m f).re ≤
      ((m : ℝ) - (k : ℝ)) / (2 * (m : ℝ)) * (DiskBlochSpace.taylorCoeffCLM k f).re := by
  obtain ⟨hf_cls, hf_max⟩ := isExtremalNonnegTruncatedArea_iff.mp hf
  obtain ⟨hf_ball, hf_nn⟩ := isNormalizedNonnegBloch_iff.mp hf_cls
  obtain ⟨hf0, hf_norm⟩ := isNormalizedBlochBall_iff.mp hf_ball
  have hg_cls : IsNormalizedNonnegBloch (coeffShiftCompetitor k m f) := by
    rw [isNormalizedNonnegBloch_iff, isNormalizedBlochBall_iff]
    exact ⟨⟨(coeffShiftCompetitor_zero_apply hk hkm f).trans hf0,
      (norm_coeffShiftCompetitor_le hk hkm hf_nn).trans hf_norm⟩,
      hasNonnegTaylorCoeffs_coeffShiftCompetitor hk hkm hf_nn⟩
  have hg_le := (truncatedArea_le_maxTruncatedAreaNonneg hg_cls).trans_eq hf_max.symm
  rw [truncatedArea_coeffShiftCompetitor hk hkm hmn hf_nn] at hg_le
  set bk : ℝ := (DiskBlochSpace.taylorCoeffCLM k f).re
  set bm : ℝ := (DiskBlochSpace.taylorCoeffCLM m f).re
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hquad : (k : ℝ) * bk * (2 * (m : ℝ) * bm + (k : ℝ) * bk - (m : ℝ) * bk) ≤ 0 := by
    have hmul := mul_le_mul_of_nonneg_left
      (by linarith :
        2 * (k : ℝ) * bk * bm + (k : ℝ) ^ 2 / (m : ℝ) * bk ^ 2 - (k : ℝ) * bk ^ 2 ≤ 0) hm_pos.le
    have hid : (m : ℝ) *
        (2 * (k : ℝ) * bk * bm + (k : ℝ) ^ 2 / (m : ℝ) * bk ^ 2 - (k : ℝ) * bk ^ 2) =
        (k : ℝ) * bk * (2 * (m : ℝ) * bm + (k : ℝ) * bk - (m : ℝ) * bk) := by
      field_simp [hm_pos.ne']
    linarith
  have hlin := nonpos_of_mul_nonpos_right hquad (mul_pos hk_pos hbk)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < 2 * (m : ℝ))]
  linarith

/-! ### Section 4: Sharp Bound for Non-Negative and Linear-Phase Taylor Coefficients -/

private lemma truncatedArea_one_le {f : DiskBlochSpace} (hf : ‖f‖ ≤ 1) :
    truncatedArea 1 f ≤ (1 : ℝ) * wirthsBound 1 ^ 2 := by
  rw [truncatedArea_def, Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, wirthsBound_one,
    one_pow, one_mul, mul_one]
  have hbd := norm_taylorCoeff_le_wirthsBound hf le_rfl
  rw [wirthsBound_one] at hbd
  nlinarith [norm_nonneg (DiskBlochSpace.taylorCoeffCLM 1 f)]

private lemma extremal_nonneg_eq_monomial_of_ih {n : ℕ} (hn2 : 2 ≤ n)
    (ih : ∀ k : ℕ, 1 ≤ k → k < n → ∀ g : DiskBlochSpace,
      IsNormalizedNonnegBloch g → truncatedArea k g ≤ (k : ℝ) * wirthsBound k ^ 2)
    {F : DiskBlochSpace} (hF : IsExtremalNonnegTruncatedArea n F) :
    F = (wirthsBound n : ℂ) • DiskBlochSpace.monomial n := by
  obtain ⟨hF_cls, hF_max⟩ := isExtremalNonnegTruncatedArea_iff.mp hF
  obtain ⟨hF_ball, hF_nn⟩ := isNormalizedNonnegBloch_iff.mp hF_cls
  obtain ⟨hF0, hF_norm⟩ := isNormalizedBlochBall_iff.mp hF_ball
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlow_zero : ∀ j : ℕ, 1 ≤ j → j < n → (DiskBlochSpace.taylorCoeffCLM j F).re = 0 := by
    by_contra hnot; push Not at hnot
    obtain ⟨j₀, hj₀1, hj₀n, hj₀_ne⟩ := hnot
    have hj₀_pos := lt_of_le_of_ne (hasNonnegTaylorCoeffs_iff.mp hF_nn j₀ hj₀1).2 (Ne.symm hj₀_ne)
    let S : Finset ℕ := (Finset.Ico 1 n).filter fun j ↦ 0 < (DiskBlochSpace.taylorCoeffCLM j F).re
    have hS_ne : S.Nonempty :=
      ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hj₀1, hj₀n⟩, hj₀_pos⟩⟩
    let k : ℕ := S.max' hS_ne
    obtain ⟨hk_Ico, hbk_pos⟩ := Finset.mem_filter.mp (Finset.max'_mem S hS_ne)
    obtain ⟨hk1, hkn⟩ := Finset.mem_Ico.mp hk_Ico
    have hmid_zero : ∀ j : ℕ, k < j → j < n → DiskBlochSpace.taylorCoeffCLM j F = 0 :=
      fun j hkj hjn ↦ by
        have hj_not : j ∉ S := fun hjS ↦ not_lt_of_ge (Finset.le_max' S j hjS) hkj
        have hre_le : (DiskBlochSpace.taylorCoeffCLM j F).re ≤ 0 := by
          by_contra hgt
          exact hj_not (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, hjn⟩, not_le.mp hgt⟩)
        have hre_eq := le_antisymm hre_le (hasNonnegTaylorCoeffs_iff.mp hF_nn j (by omega)).2
        rw [taylorCoeffCLM_eq_ofReal_re hF_nn (by omega : 1 ≤ j), hre_eq, Complex.ofReal_zero]
    have harea_split : truncatedArea n F =
        truncatedArea k F + (n : ℝ) * (DiskBlochSpace.taylorCoeffCLM n F).re ^ 2 := by
      have hsplit_union : Finset.Icc 1 n = Finset.Icc 1 k ∪ Finset.Icc (k + 1) n := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Icc 1 k) (Finset.Icc (k + 1) n) := by
        rw [Finset.disjoint_left]; intro j hj1 hj2; rw [Finset.mem_Icc] at hj1 hj2; omega
      rw [truncatedArea_def, truncatedArea_def, hsplit_union, Finset.sum_union hdisj]; congr 1
      have htail_split : Finset.Icc (k + 1) n = insert n (Finset.Ico (k + 1) n) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [htail_split, Finset.sum_insert (by simp),
        Finset.sum_eq_zero fun j hj ↦ by
          rw [Finset.mem_Ico] at hj
          rw [hmid_zero j (by omega) hj.2, norm_zero, sq, mul_zero, mul_zero],
        add_zero, norm_taylorCoeffCLM_eq_re hF_nn (by omega : 1 ≤ n)]
    set bn : ℝ := (DiskBlochSpace.taylorCoeffCLM n F).re
    have hbn_nn : 0 ≤ bn := (hasNonnegTaylorCoeffs_iff.mp hF_nn n (by omega)).2
    have hBk_le_Bn :=
      pow_le_pow_left₀ (wirthsBound_nonneg k) (wirthsBound_le_wirthsBound hk1 hkn.le) 2
    have hlower_area := (mul_le_mul_of_nonneg_left hBk_le_Bn hn_pos.le).trans
      (hF_max.symm ▸ mul_wirthsBound_sq_le_maxTruncatedAreaNonneg (by omega))
    have hbn_sq_lb : ((n : ℝ) - (k : ℝ)) * wirthsBound k ^ 2 ≤ (n : ℝ) * bn ^ 2 := by
      linarith [harea_split, hlower_area, ih k hk1 hkn F hF_cls]
    have hlem1 := re_taylorCoeff_le_of_isExtremalNonnegTruncatedArea hF hk1 hkn le_rfl hbk_pos
    have hbk_le_Bk : (DiskBlochSpace.taylorCoeffCLM k F).re ≤ wirthsBound k := by
      rw [← norm_taylorCoeffCLM_eq_re hF_nn hk1]
      exact norm_taylorCoeff_le_wirthsBound hF_norm hk1
    have hkn_sub_pos : (0 : ℝ) < (n : ℝ) - (k : ℝ) := by
      have : (k : ℝ) < (n : ℝ) := by exact_mod_cast hkn
      linarith
    have hbn_ub : bn ≤ ((n : ℝ) - (k : ℝ)) / (2 * (n : ℝ)) * wirthsBound k :=
      hlem1.trans (mul_le_mul_of_nonneg_left hbk_le_Bk (div_pos hkn_sub_pos (by positivity)).le)
    have hbn_sq_ub : (n : ℝ) * bn ^ 2 ≤
        ((n : ℝ) - (k : ℝ)) ^ 2 / (4 * (n : ℝ)) * wirthsBound k ^ 2 := by
      refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hbn_nn hbn_ub 2) hn_pos.le).trans_eq ?_
      field_simp [hn_pos.ne']; ring
    have hcoef_le := le_of_mul_le_mul_right (hbn_sq_lb.trans hbn_sq_ub)
      (sq_pos_of_pos (wirthsBound_pos hk1))
    rw [le_div_iff₀ (by positivity : 0 < 4 * (n : ℝ))] at hcoef_le
    have hk_pos_cast : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    nlinarith
  have hlow_zero_c : ∀ j : ℕ, 1 ≤ j → j < n → DiskBlochSpace.taylorCoeffCLM j F = 0 :=
    fun j hj1 hjn ↦ by
      rw [taylorCoeffCLM_eq_ofReal_re hF_nn hj1, hlow_zero j hj1 hjn, Complex.ofReal_zero]
  set bn : ℝ := (DiskBlochSpace.taylorCoeffCLM n F).re
  have harea_only_n : truncatedArea n F = (n : ℝ) * bn ^ 2 := by
    have hsplit : Finset.Icc 1 n = insert n (Finset.Ico 1 n) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [truncatedArea_def, hsplit, Finset.sum_insert (by simp),
      Finset.sum_eq_zero fun j hj ↦ by
        rw [Finset.mem_Ico] at hj; rw [hlow_zero_c j hj.1 hj.2, norm_zero, sq, mul_zero, mul_zero],
      add_zero, norm_taylorCoeffCLM_eq_re hF_nn (by omega : 1 ≤ n)]
  have hbn_eq : bn = wirthsBound n := by
    have hub : bn ≤ wirthsBound n := by
      dsimp only [bn]; rw [← norm_taylorCoeffCLM_eq_re hF_nn (by omega : 1 ≤ n)]
      exact norm_taylorCoeff_le_wirthsBound hF_norm (by omega)
    have hlb_sq : (n : ℝ) * wirthsBound n ^ 2 ≤ (n : ℝ) * bn ^ 2 :=
      harea_only_n ▸ hF_max.symm ▸ mul_wirthsBound_sq_le_maxTruncatedAreaNonneg (by omega)
    have hsq_le := le_of_mul_le_mul_left hlb_sq hn_pos
    nlinarith [wirthsBound_nonneg n, (hasNonnegTaylorCoeffs_iff.mp hF_nn n (by omega)).2]
  have hhigh_zero : ∀ m : ℕ, n < m → DiskBlochSpace.taylorCoeffCLM m F = 0 := fun m hnm ↦ by
    set r : ℝ := wirthsRadius n
    have hr_pos : 0 < r := wirthsRadius_pos hn2
    have hr_lt : r < 1 := wirthsRadius_lt_one (by omega)
    have hr_mem : (r : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_of_nonneg hr_pos.le]; exact hr_lt
    have hsum := hasSum_re_deriv_ofReal_of_hasNonnegTaylorCoeffs hF_nn hr_pos.le hr_lt
    have htwo_le : (n : ℝ) * bn * r ^ (n - 1) +
        (m : ℝ) * (DiskBlochSpace.taylorCoeffCLM m F).re * r ^ (m - 1) ≤ (deriv F (r : ℂ)).re := by
      have hT := sum_le_hasSum ({n - 1, m - 1} : Finset ℕ)
        (fun k _ ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
          (hasNonnegTaylorCoeffs_iff.mp hF_nn (k + 1) (Nat.succ_le_succ (Nat.zero_le k))).2)
          (pow_nonneg hr_pos.le k)) hsum
      rwa [Finset.sum_pair (show n - 1 ≠ m - 1 by omega), show n - 1 + 1 = n by omega,
        show m - 1 + 1 = m by omega] at hT
    have hwt_norm : (1 - r ^ 2) * ‖deriv F (r : ℂ)‖ ≤ ‖F‖ := by
      simpa [Complex.norm_of_nonneg hr_pos.le] using F.one_sub_sq_mul_norm_deriv_le hr_mem
    have hwt_le : (1 - r ^ 2) * (deriv F (r : ℂ)).re ≤ 1 := by
      rw [← norm_deriv_ofReal_eq_re_of_hasNonnegTaylorCoeffs hF_nn hr_pos.le hr_lt]
      exact hwt_norm.trans hF_norm
    have h1r_pos : 0 < 1 - r ^ 2 := by nlinarith
    have hcomb := (mul_le_mul_of_nonneg_left htwo_le h1r_pos.le).trans hwt_le
    rw [mul_add, hbn_eq, one_sub_wirthsRadius_sq_mul_eq_one hn2] at hcomb
    have hm_term_nn :
        0 ≤ (1 - r ^ 2) * ((m : ℝ) * (DiskBlochSpace.taylorCoeffCLM m F).re * r ^ (m - 1)) :=
      mul_nonneg h1r_pos.le (mul_nonneg
        (mul_nonneg (Nat.cast_nonneg m) (hasNonnegTaylorCoeffs_iff.mp hF_nn m (by omega)).2)
        (pow_nonneg hr_pos.le _))
    have hm_term_zero := le_antisymm (by linarith) hm_term_nn
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hpow_pos : 0 < r ^ (m - 1) := pow_pos hr_pos _
    have hre_zero : (DiskBlochSpace.taylorCoeffCLM m F).re = 0 := by
      rcases mul_eq_zero.mp hm_term_zero with h1 | h2
      · exact absurd h1 h1r_pos.ne'
      · rcases mul_eq_zero.mp h2 with h3 | h4
        · exact (mul_eq_zero.mp h3).resolve_left hm_pos.ne'
        · exact absurd h4 hpow_pos.ne'
    rw [taylorCoeffCLM_eq_ofReal_re hF_nn (by omega : 1 ≤ m), hre_zero, Complex.ofReal_zero]
  refine DiskBlochSpace.ext_of_taylorCoeffCLM_eq fun j ↦ ?_
  rw [(DiskBlochSpace.taylorCoeffCLM j).map_smul, smul_eq_mul,
    DiskBlochSpace.taylorCoeffCLM_monomial]
  split_ifs with hjn
  · subst j; rw [mul_one, taylorCoeffCLM_eq_ofReal_re hF_nn (by omega : 1 ≤ n)]
    exact congrArg Complex.ofReal hbn_eq
  · rw [mul_zero]
    rcases Nat.eq_zero_or_pos j with rfl | hj_pos
    · simpa using hF0
    · rcases lt_trichotomy j n with hlt | hEq | hgt
      · exact hlow_zero_c j hj_pos hlt
      · exact absurd hEq hjn
      · exact hhigh_zero j hgt

private lemma nonneg_sharp_core :
    ∀ n : ℕ, 1 ≤ n →
      (∀ f : DiskBlochSpace,
        IsNormalizedNonnegBloch f → truncatedArea n f ≤ (n : ℝ) * wirthsBound n ^ 2) ∧
      (2 ≤ n → ∀ F : DiskBlochSpace,
        IsExtremalNonnegTruncatedArea n F →
          F = (wirthsBound n : ℂ) • DiskBlochSpace.monomial n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn1
    rcases eq_or_lt_of_le hn1 with rfl | hn2
    · refine ⟨fun f hf ↦ by
        simpa using truncatedArea_one_le
          (isNormalizedBlochBall_iff.mp (isNormalizedNonnegBloch_iff.mp hf).1).2,
        fun h2 ↦ absurd h2 (by decide)⟩
    · have hextr_eq : ∀ F : DiskBlochSpace, IsExtremalNonnegTruncatedArea n F →
          F = (wirthsBound n : ℂ) • DiskBlochSpace.monomial n :=
        fun F hF ↦ extremal_nonneg_eq_monomial_of_ih hn2 (fun k hk1 hkn ↦ (ih k hkn hk1).1) hF
      refine ⟨fun f hf ↦ ?_, fun _ ↦ hextr_eq⟩
      obtain ⟨F, hF⟩ := exists_isExtremalNonnegTruncatedArea n
      have hmax_eq : maxTruncatedAreaNonneg n = (n : ℝ) * wirthsBound n ^ 2 := by
        rw [← (isExtremalNonnegTruncatedArea_iff.mp hF).2, hextr_eq F hF, truncatedArea_smul,
          Complex.norm_of_nonneg (wirthsBound_nonneg n), truncatedArea_monomial,
          ite_eq_left_iff.mpr fun h ↦ absurd ⟨hn1, le_rfl⟩ h, mul_comm]
      exact (truncatedArea_le_maxTruncatedAreaNonneg hf).trans_eq hmax_eq

/-- Exact value of the restricted supremum `maxTruncatedAreaNonneg n = n * wirthsBound n ^ 2`
for every `1 ≤ n`. -/
theorem maxTruncatedAreaNonneg_eq {n : ℕ} (hn : 1 ≤ n) :
    maxTruncatedAreaNonneg n = (n : ℝ) * wirthsBound n ^ 2 := by
  obtain ⟨F, hF⟩ := exists_isExtremalNonnegTruncatedArea n
  obtain ⟨hF_cls, hF_max⟩ := isExtremalNonnegTruncatedArea_iff.mp hF
  exact le_antisymm (hF_max ▸ (nonneg_sharp_core n hn).1 F hF_cls)
    (mul_wirthsBound_sq_le_maxTruncatedAreaNonneg hn)

/-- For `2 ≤ n`, `wirthsBound n • monomial n` is the unique extremal function for
`maxTruncatedAreaNonneg n`. -/
theorem isExtremalNonnegTruncatedArea_iff_eq_monomial {n : ℕ} (hn : 2 ≤ n)
    {f : DiskBlochSpace} :
    IsExtremalNonnegTruncatedArea n f ↔
      f = (wirthsBound n : ℂ) • DiskBlochSpace.monomial n := by
  refine ⟨(nonneg_sharp_core n (by omega)).2 hn f, ?_⟩; rintro rfl
  rw [isExtremalNonnegTruncatedArea_iff, maxTruncatedAreaNonneg_eq (by omega)]
  refine ⟨isNormalizedNonnegBloch_wirthsBound_smul_monomial (by omega), ?_⟩
  rw [truncatedArea_smul, Complex.norm_of_nonneg (wirthsBound_nonneg n), truncatedArea_monomial,
    ite_eq_left_iff.mpr fun h ↦ absurd ⟨by omega, le_rfl⟩ h, mul_comm]

/-- Every extremal function for `maxTruncatedAreaNonneg n` (`2 ≤ n`) coincides with its `n`-th
Taylor polynomial (confirming polynomiality of degree at most `n`). -/
theorem taylorPoly_eq_self_of_isExtremalNonnegTruncatedArea {n : ℕ} (hn : 2 ≤ n)
    {f : DiskBlochSpace} (hf : IsExtremalNonnegTruncatedArea n f) : taylorPoly n f = f := by
  rw [(isExtremalNonnegTruncatedArea_iff_eq_monomial hn).mp hf]
  refine DiskBlochSpace.ext_of_taylorCoeffCLM_eq fun k ↦ ?_
  rw [taylorCoeffCLM_taylorPoly, (DiskBlochSpace.taylorCoeffCLM k).map_smul, smul_eq_mul,
    DiskBlochSpace.taylorCoeffCLM_monomial]
  by_cases hkn : k = n
  · subst k; simp [show 1 ≤ n by omega]
  · simp [hkn]

/-- Sharp truncated area inequality for normalized Bloch functions with non-negative Taylor
coefficients: if `‖f‖ ≤ 1`, `f 0 = 0`, `HasNonnegTaylorCoeffs f`, and `2 ≤ n`, then
`truncatedArea n f ≤ n * wirthsBound n ^ 2`. -/
theorem truncatedArea_le_of_hasNonnegTaylorCoeffs {f : DiskBlochSpace} (hf : ‖f‖ ≤ 1)
    (hf0 : f 0 = 0) (hnn : HasNonnegTaylorCoeffs f) {n : ℕ} (hn : 2 ≤ n) :
    truncatedArea n f ≤ (n : ℝ) * wirthsBound n ^ 2 :=
  (nonneg_sharp_core n (by omega)).1 f
    (isNormalizedNonnegBloch_iff.mpr ⟨isNormalizedBlochBall_iff.mpr ⟨hf0, hf⟩, hnn⟩)

/-- Equality characterization in the sharp truncated area inequality under non-negative Taylor
coefficients: for `‖f‖ ≤ 1`, `f 0 = 0`, `HasNonnegTaylorCoeffs f`, and `2 ≤ n`, equality
`truncatedArea n f = n * wirthsBound n ^ 2` holds if and only if
`f = (wirthsBound n : ℂ) • monomial n`. -/
theorem truncatedArea_eq_iff_of_hasNonnegTaylorCoeffs {f : DiskBlochSpace} (hf : ‖f‖ ≤ 1)
    (hf0 : f 0 = 0) (hnn : HasNonnegTaylorCoeffs f) {n : ℕ} (hn : 2 ≤ n) :
    truncatedArea n f = (n : ℝ) * wirthsBound n ^ 2 ↔
      f = (wirthsBound n : ℂ) • DiskBlochSpace.monomial n := by
  rw [← maxTruncatedAreaNonneg_eq (by omega), ← isExtremalNonnegTruncatedArea_iff_eq_monomial hn,
    isExtremalNonnegTruncatedArea_iff]
  have hf_cls : IsNormalizedNonnegBloch f :=
    isNormalizedNonnegBloch_iff.mpr ⟨isNormalizedBlochBall_iff.mpr ⟨hf0, hf⟩, hnn⟩
  exact ⟨fun hEq ↦ ⟨hf_cls, hEq⟩, fun h ↦ h.2⟩

private lemma norm_exp_neg_I_mul_ofReal (x : ℝ) : ‖Complex.exp (-Complex.I * (x : ℂ))‖ = 1 := by
  rw [Complex.norm_exp]; simp

private lemma norm_exp_I_mul_ofReal (x : ℝ) : ‖Complex.exp (Complex.I * (x : ℂ))‖ = 1 := by
  rw [Complex.norm_exp]; simp

private lemma exp_phase_cancel_aux (a b : ℝ) (k : ℕ) :
    Complex.exp (-Complex.I * (a : ℂ)) *
      (Complex.exp (-Complex.I * (b : ℂ)) ^ k *
        Complex.exp (Complex.I * ((a + (k : ℝ) * b : ℝ) : ℂ))) = 1 := by
  rw [← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_add]
  have hzero : -Complex.I * (a : ℂ) +
      ((k : ℂ) * (-Complex.I * (b : ℂ)) + Complex.I * ((a + (k : ℝ) * b : ℝ) : ℂ)) = 0 := by
    push_cast; ring
  rw [hzero, Complex.exp_zero]

private lemma linearPhase_reduction {f : DiskBlochSpace} (hf0 : f 0 = 0) {a b : ℝ}
    (hphase : ∀ k ≥ 1, DiskBlochSpace.taylorCoeffCLM k f =
      (‖DiskBlochSpace.taylorCoeffCLM k f‖ : ℂ) *
        Complex.exp (Complex.I * ((a + (k : ℝ) * b : ℝ) : ℂ))) :
    let u : ℂ := Complex.exp (-Complex.I * (a : ℂ))
    let w : ℂ := Complex.exp (-Complex.I * (b : ℂ))
    let g : DiskBlochSpace := u • rotateBloch w (norm_exp_neg_I_mul_ofReal b) f
    g 0 = 0 ∧ ‖g‖ = ‖f‖ ∧ HasNonnegTaylorCoeffs g ∧
      (∀ n : ℕ, truncatedArea n g = truncatedArea n f) ∧
      ∀ k ≥ 1, DiskBlochSpace.taylorCoeffCLM k g = (‖DiskBlochSpace.taylorCoeffCLM k f‖ : ℂ) := by
  intro u w g
  have hu : ‖u‖ = 1 := norm_exp_neg_I_mul_ofReal a
  have hgk : ∀ k ≥ 1,
      DiskBlochSpace.taylorCoeffCLM k g = (‖DiskBlochSpace.taylorCoeffCLM k f‖ : ℂ) :=
    fun k hk ↦ by
      dsimp only [g]
      rw [(DiskBlochSpace.taylorCoeffCLM k).map_smul, smul_eq_mul, taylorCoeffCLM_rotateBloch]
      nth_rw 1 [hphase k hk]
      calc u * (w ^ k * ((‖DiskBlochSpace.taylorCoeffCLM k f‖ : ℂ) *
            Complex.exp (Complex.I * ((a + (k : ℝ) * b : ℝ) : ℂ))))
          = (‖DiskBlochSpace.taylorCoeffCLM k f‖ : ℂ) *
              (u * (w ^ k * Complex.exp (Complex.I * ((a + (k : ℝ) * b : ℝ) : ℂ)))) := by ring
        _ = (‖DiskBlochSpace.taylorCoeffCLM k f‖ : ℂ) := by rw [exp_phase_cancel_aux a b k, mul_one]
  refine ⟨?_, ?_, ?_, ?_, hgk⟩
  · dsimp only [g]; rw [DiskBlochSpace.smul_apply, rotateBloch_zero_apply, hf0, mul_zero]
  · dsimp only [g]; rw [norm_smul, hu, one_mul, norm_rotateBloch]
  · rw [hasNonnegTaylorCoeffs_iff]; intro k hk; rw [hgk k hk]
    exact ⟨Complex.ofReal_im _, (Complex.ofReal_re _).symm ▸ norm_nonneg _⟩
  · intro n; dsimp only [g]
    rw [truncatedArea_smul, hu, one_pow, one_mul, truncatedArea_rotateBloch]

/-- Sharp truncated area bound for normalized Bloch functions whose Taylor coefficients have
arguments in arithmetic progression $b_k = |b_k| e^{i(a + k b)}$ (`2 ≤ n`). -/
theorem truncatedArea_le_of_exp_linear_phase {f : DiskBlochSpace} (hf : ‖f‖ ≤ 1) (hf0 : f 0 = 0)
    {n : ℕ} (hn : 2 ≤ n) {a b : ℝ}
    (hphase : ∀ k ≥ 1, DiskBlochSpace.taylorCoeffCLM k f =
      (‖DiskBlochSpace.taylorCoeffCLM k f‖ : ℂ) *
        Complex.exp (Complex.I * ((a + (k : ℝ) * b : ℝ) : ℂ))) :
    truncatedArea n f ≤ (n : ℝ) * wirthsBound n ^ 2 := by
  obtain ⟨hg0, hgnorm, hgnn, hgarea, _⟩ := linearPhase_reduction hf0 hphase
  rw [← hgarea n]
  exact truncatedArea_le_of_hasNonnegTaylorCoeffs (hgnorm.trans_le hf) hg0 hgnn hn

/-- Equality characterization in the sharp truncated area bound under linear-phase Taylor
coefficients $b_k = |b_k| e^{i(a + k b)}$ (`2 ≤ n`). -/
theorem truncatedArea_eq_iff_of_exp_linear_phase {f : DiskBlochSpace} (hf : ‖f‖ ≤ 1)
    (hf0 : f 0 = 0) {n : ℕ} (hn : 2 ≤ n) {a b : ℝ}
    (hphase : ∀ k ≥ 1, DiskBlochSpace.taylorCoeffCLM k f =
      (‖DiskBlochSpace.taylorCoeffCLM k f‖ : ℂ) *
        Complex.exp (Complex.I * ((a + (k : ℝ) * b : ℝ) : ℂ))) :
    truncatedArea n f = (n : ℝ) * wirthsBound n ^ 2 ↔
      f = ((wirthsBound n : ℂ) * Complex.exp (Complex.I * ((a + (n : ℝ) * b : ℝ) : ℂ))) •
        DiskBlochSpace.monomial n := by
  obtain ⟨hg0, hgnorm, hgnn, hgarea, hgk⟩ := linearPhase_reduction hf0 hphase
  constructor
  · intro heq; rw [← hgarea n] at heq
    have hg_eq :=
      (truncatedArea_eq_iff_of_hasNonnegTaylorCoeffs (hgnorm.trans_le hf) hg0 hgnn hn).mp heq
    refine DiskBlochSpace.ext_of_taylorCoeffCLM_eq fun k ↦ ?_
    rw [(DiskBlochSpace.taylorCoeffCLM k).map_smul, smul_eq_mul,
      DiskBlochSpace.taylorCoeffCLM_monomial]
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · rw [ite_eq_right (show 0 ≠ n by omega), mul_zero]; simpa using hf0
    · have hk_norm_c : (‖DiskBlochSpace.taylorCoeffCLM k f‖ : ℂ) =
          if k = n then (wirthsBound n : ℂ) else 0 := by
        rw [← hgk k hk_pos, hg_eq, (DiskBlochSpace.taylorCoeffCLM k).map_smul, smul_eq_mul,
          DiskBlochSpace.taylorCoeffCLM_monomial]; split_ifs <;> simp
      rw [hphase k hk_pos, hk_norm_c]; split_ifs with hkn
      · subst k; ring
      · simp
  · rintro rfl
    rw [truncatedArea_smul, norm_mul, Complex.norm_of_nonneg (wirthsBound_nonneg n),
      norm_exp_I_mul_ofReal, mul_one, truncatedArea_monomial,
      ite_eq_left_iff.mpr fun h ↦ absurd ⟨by omega, le_rfl⟩ h, mul_comm]

/-! ### Section 5: Weighted Truncated Area Functionals and Criticality of $t = 1$ -/

/-- Seminorm form of the sharp quadratic-weight inequality ($t = 2$, $n \ge 1$):
$\Phi_n^2(f) \le n^2 B_n^2 \beta(f)^2$. -/
theorem weightedTruncatedArea_two_le_mul_seminorm_sq (f : DiskBlochSpace) {n : ℕ} (hn : 1 ≤ n) :
    weightedTruncatedArea 2 n f ≤ (n : ℝ) ^ (2 : ℝ) * wirthsBound n ^ 2 * f.seminorm ^ 2 := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · rw [weightedTruncatedArea_def, Finset.Icc_self, Finset.sum_singleton, Nat.cast_one,
      Real.one_rpow, wirthsBound_one, one_pow, one_mul, one_mul, one_mul]
    have hbd := norm_taylorCoeff_le_wirthsBound_mul_seminorm f le_rfl
    rw [wirthsBound_one, one_mul] at hbd
    exact pow_le_pow_left₀ (norm_nonneg _) hbd 2
  · set ρ : ℝ := wirthsRadius n ^ 2
    have hρ_pos : 0 < ρ := sq_pos_of_pos (wirthsRadius_pos hn2)
    have hρ_lt : ρ < 1 := by
      dsimp only [ρ]; nlinarith [wirthsRadius_lt_one hn, (wirthsRadius_pos hn2).le]
    have hpow_pos : 0 < ρ ^ (n - 1) := pow_pos hρ_pos _
    have hsum_le : ρ ^ (n - 1) * weightedTruncatedArea 2 n f ≤ f.seminorm ^ 2 / (1 - ρ) ^ 2 := by
      rw [weightedTruncatedArea_def, Finset.mul_sum]
      refine (Finset.sum_le_sum fun k hk ↦ ?_).trans
        (sum_sq_mul_norm_taylorCoeff_sq_mul_pow_le_seminorm f n hρ_pos.le hρ_lt)
      rw [Finset.mem_Icc] at hk; rw [Real.rpow_two]
      have hρ_mono := pow_le_pow_of_le_one hρ_pos.le hρ_lt.le (show k - 1 ≤ n - 1 by omega)
      calc ρ ^ (n - 1) * ((k : ℝ) ^ 2 * ‖DiskBlochSpace.taylorCoeffCLM k f‖ ^ 2)
          = (k : ℝ) ^ 2 * ‖DiskBlochSpace.taylorCoeffCLM k f‖ ^ 2 * ρ ^ (n - 1) := by ring
        _ ≤ (k : ℝ) ^ 2 * ‖DiskBlochSpace.taylorCoeffCLM k f‖ ^ 2 * ρ ^ (k - 1) :=
              mul_le_mul_of_nonneg_left hρ_mono (by positivity)
    have hid_sq : (1 - ρ) ^ 2 * ((n : ℝ) ^ 2 * wirthsBound n ^ 2 * ρ ^ (n - 1)) = 1 := by
      dsimp only [ρ]
      rw [show (1 - wirthsRadius n ^ 2) ^ 2 *
          ((n : ℝ) ^ 2 * wirthsBound n ^ 2 * (wirthsRadius n ^ 2) ^ (n - 1)) =
          ((1 - wirthsRadius n ^ 2) *
            ((n : ℝ) * wirthsBound n * wirthsRadius n ^ (n - 1))) ^ 2 by ring,
        one_sub_wirthsRadius_sq_mul_eq_one hn2, one_pow]
    have hrhs_eq : f.seminorm ^ 2 / (1 - ρ) ^ 2 =
        ρ ^ (n - 1) * ((n : ℝ) ^ (2 : ℝ) * wirthsBound n ^ 2 * f.seminorm ^ 2) := by
      rw [Real.rpow_two, div_eq_iff (pow_ne_zero 2 (sub_ne_zero.mpr hρ_lt.ne'))]
      calc f.seminorm ^ 2 = 1 * f.seminorm ^ 2 := (one_mul _).symm
        _ = ((1 - ρ) ^ 2 * ((n : ℝ) ^ 2 * wirthsBound n ^ 2 * ρ ^ (n - 1))) *
              f.seminorm ^ 2 := by rw [hid_sq]
        _ = ρ ^ (n - 1) * ((n : ℝ) ^ 2 * wirthsBound n ^ 2 * f.seminorm ^ 2) *
              (1 - ρ) ^ 2 := by ring
    rw [hrhs_eq] at hsum_le
    exact le_of_mul_le_mul_left hsum_le hpow_pos

/-- Sharp quadratic-weight estimate $\Phi_n^2(f) \le n^2 B_n^2$ for every `f` in the Bloch unit
ball (`‖f‖ ≤ 1`, even without `f 0 = 0`) and `1 ≤ n`. -/
theorem weightedTruncatedArea_two_le_of_norm_le_one {f : DiskBlochSpace} (hf : ‖f‖ ≤ 1) {n : ℕ}
    (hn : 1 ≤ n) : weightedTruncatedArea 2 n f ≤ (n : ℝ) ^ (2 : ℝ) * wirthsBound n ^ 2 := by
  have hsem : f.seminorm ≤ 1 := by linarith [f.norm_eq_norm_zero_add_seminorm, norm_nonneg (f 0)]
  have hsem_sq : f.seminorm ^ 2 ≤ 1 := by nlinarith [f.seminorm_nonneg]
  exact (weightedTruncatedArea_two_le_mul_seminorm_sq f hn).trans
    ((mul_le_mul_of_nonneg_left hsem_sq (by positivity)).trans_eq (mul_one _))

/-- Sharp quadratic-weight estimate $\Phi_n^2(f) \le n^2 B_n^2$ on the origin-normalized Bloch unit
ball (`‖f‖ ≤ 1`, `f 0 = 0`, `1 ≤ n`). -/
theorem weightedTruncatedArea_two_le {f : DiskBlochSpace} (hf : ‖f‖ ≤ 1) (hf0 : f 0 = 0) {n : ℕ}
    (hn : 1 ≤ n) : weightedTruncatedArea 2 n f ≤ (n : ℝ) ^ (2 : ℝ) * wirthsBound n ^ 2 := by
  have hsem : f.seminorm ≤ 1 := by
    rw [f.norm_eq_norm_zero_add_seminorm, hf0, norm_zero, zero_add] at hf; exact hf
  have hsem_sq : f.seminorm ^ 2 ≤ 1 := by nlinarith [f.seminorm_nonneg]
  exact (weightedTruncatedArea_two_le_mul_seminorm_sq f hn).trans
    ((mul_le_mul_of_nonneg_left hsem_sq (by positivity)).trans_eq (mul_one _))

/-- Comparison inequality $\Phi_n^s(f) \le n^{s - t} \Phi_n^t(f)$ between weighted truncated area
functionals whenever `t ≤ s`. -/
theorem weightedTruncatedArea_le_rpow_sub_mul {n : ℕ} {t s : ℝ} (hts : t ≤ s)
    (f : DiskBlochSpace) :
    weightedTruncatedArea s n f ≤ (n : ℝ) ^ (s - t) * weightedTruncatedArea t n f := by
  rw [weightedTruncatedArea_def, weightedTruncatedArea_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk.1
  have hexp_le : (k : ℝ) ^ (s - t) ≤ (n : ℝ) ^ (s - t) :=
    Real.rpow_le_rpow hk_pos.le (by exact_mod_cast hk.2) (sub_nonneg.mpr hts)
  rw [show (k : ℝ) ^ s = (k : ℝ) ^ (s - t) * (k : ℝ) ^ t by
    rw [← Real.rpow_add hk_pos, sub_add_cancel], mul_assoc]
  exact mul_le_mul_of_nonneg_right hexp_le
    (mul_nonneg (Real.rpow_nonneg hk_pos.le t) (sq_nonneg _))

/-- Monotonicity of the sharp weighted bound in the weight exponent: if `1 ≤ n`, `t ≤ s`, and
`weightedTruncatedArea t n f ≤ n ^ t * wirthsBound n ^ 2`, then
`weightedTruncatedArea s n f ≤ n ^ s * wirthsBound n ^ 2`. -/
theorem weightedTruncatedArea_le_of_le {n : ℕ} (hn : 1 ≤ n) {t s : ℝ} (hts : t ≤ s)
    {f : DiskBlochSpace} (h : weightedTruncatedArea t n f ≤ (n : ℝ) ^ t * wirthsBound n ^ 2) :
    weightedTruncatedArea s n f ≤ (n : ℝ) ^ s * wirthsBound n ^ 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  calc weightedTruncatedArea s n f
      ≤ (n : ℝ) ^ (s - t) * weightedTruncatedArea t n f :=
        weightedTruncatedArea_le_rpow_sub_mul hts f
    _ ≤ (n : ℝ) ^ (s - t) * ((n : ℝ) ^ t * wirthsBound n ^ 2) :=
        mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hn_pos.le _)
    _ = ((n : ℝ) ^ (s - t) * (n : ℝ) ^ t) * wirthsBound n ^ 2 := by ring
    _ = (n : ℝ) ^ s * wirthsBound n ^ 2 := by rw [← Real.rpow_add hn_pos, sub_add_cancel]

/-- Sharp weighted truncated area estimate $\Phi_n^t(f) \le n^t B_n^2$ for all `t ≥ 2` and `1 ≤ n`
on the normalized Bloch unit ball (`‖f‖ ≤ 1`, `f 0 = 0`). -/
theorem weightedTruncatedArea_le_of_two_le {f : DiskBlochSpace} (hf : ‖f‖ ≤ 1) (hf0 : f 0 = 0)
    {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 2 ≤ t) :
    weightedTruncatedArea t n f ≤ (n : ℝ) ^ t * wirthsBound n ^ 2 :=
  weightedTruncatedArea_le_of_le hn ht (weightedTruncatedArea_two_le hf hf0 hn)

/-- Sharp weighted truncated area estimate $\Phi_n^t(f) \le n^t B_n^2$ for all `t ≥ 1` and `1 ≤ n`
on normalized Bloch unit-ball functions with non-negative Taylor coefficients. -/
theorem weightedTruncatedArea_le_of_one_le_of_hasNonnegTaylorCoeffs {f : DiskBlochSpace}
    (hf : ‖f‖ ≤ 1) (hf0 : f 0 = 0) (hnn : HasNonnegTaylorCoeffs f) {n : ℕ} (hn : 1 ≤ n) {t : ℝ}
    (ht : 1 ≤ t) :
    weightedTruncatedArea t n f ≤ (n : ℝ) ^ t * wirthsBound n ^ 2 := by
  refine weightedTruncatedArea_le_of_le hn ht ?_
  rw [weightedTruncatedArea_one, Real.rpow_one]
  exact (nonneg_sharp_core n hn).1 f
    (isNormalizedNonnegBloch_iff.mpr ⟨isNormalizedBlochBall_iff.mpr ⟨hf0, hf⟩, hnn⟩)

private lemma pow_div_le_exp_two {m : ℕ} (hm : 1 ≤ m) :
    (((m : ℝ) + 2) / (m : ℝ)) ^ m ≤ Real.exp 2 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have h1 : ((m : ℝ) + 2) / (m : ℝ) ≤ Real.exp (2 / (m : ℝ)) := by
    have hsplit : 2 / (m : ℝ) + 1 = ((m : ℝ) + 2) / (m : ℝ) := by field_simp [hm_pos.ne']; ring
    linarith [Real.add_one_le_exp (2 / (m : ℝ))]
  calc (((m : ℝ) + 2) / (m : ℝ)) ^ m
      ≤ Real.exp (2 / (m : ℝ)) ^ m := pow_le_pow_left₀ (by positivity) h1 m
    _ = Real.exp ((m : ℝ) * (2 / (m : ℝ))) := (Real.exp_nat_mul _ m).symm
    _ = Real.exp 2 := by rw [mul_div_cancel₀ _ hm_pos.ne']

private lemma exp_two_le_pow_div {m : ℕ} (hm : 1 ≤ m) :
    Real.exp 2 ≤ (((m : ℝ) + 2) / (m : ℝ)) ^ (m + 2) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hmp2_pos : (0 : ℝ) < (m : ℝ) + 2 := by linarith
  have h1 : (m : ℝ) / ((m : ℝ) + 2) ≤ Real.exp (-2 / ((m : ℝ) + 2)) := by
    have hsplit : -2 / ((m : ℝ) + 2) + 1 = (m : ℝ) / ((m : ℝ) + 2) := by
      field_simp [hmp2_pos.ne']; ring
    linarith [Real.add_one_le_exp (-2 / ((m : ℝ) + 2))]
  have hpow : ((m : ℝ) / ((m : ℝ) + 2)) ^ (m + 2) ≤ Real.exp (-2) := by
    calc ((m : ℝ) / ((m : ℝ) + 2)) ^ (m + 2)
        ≤ Real.exp (-2 / ((m : ℝ) + 2)) ^ (m + 2) := pow_le_pow_left₀ (by positivity) h1 (m + 2)
      _ = Real.exp (((m + 2 : ℕ) : ℝ) * (-2 / ((m : ℝ) + 2))) := (Real.exp_nat_mul _ (m + 2)).symm
      _ = Real.exp (-2) := by push_cast; rw [mul_div_cancel₀ _ hmp2_pos.ne']
  have hprod_pos : 0 < (((m : ℝ) + 2) / (m : ℝ)) ^ (m + 2) * Real.exp 2 := by positivity
  have hmul := mul_le_mul_of_nonneg_right hpow hprod_pos.le
  have hmul_one : (m : ℝ) / ((m : ℝ) + 2) * (((m : ℝ) + 2) / (m : ℝ)) = 1 := by
    field_simp [hm_pos.ne', hmp2_pos.ne']
  have hlhs : ((m : ℝ) / ((m : ℝ) + 2)) ^ (m + 2) *
      ((((m : ℝ) + 2) / (m : ℝ)) ^ (m + 2) * Real.exp 2) = Real.exp 2 := by
    rw [← mul_assoc, ← mul_pow, hmul_one, one_pow, one_mul]
  have hrhs : Real.exp (-2) * ((((m : ℝ) + 2) / (m : ℝ)) ^ (m + 2) * Real.exp 2) =
      (((m : ℝ) + 2) / (m : ℝ)) ^ (m + 2) := by
    calc Real.exp (-2) * ((((m : ℝ) + 2) / (m : ℝ)) ^ (m + 2) * Real.exp 2)
        = (Real.exp (-2) * Real.exp 2) * (((m : ℝ) + 2) / (m : ℝ)) ^ (m + 2) := by ring
      _ = (((m : ℝ) + 2) / (m : ℝ)) ^ (m + 2) := by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  linarith

private lemma pow_add_one_div_sub_one_le {n : ℕ} (hn : 2 ≤ n) :
    ((n : ℝ) + 1) ^ (n + 1) / ((n : ℝ) - 1) ^ (n - 1) ≤ ((n : ℝ) + 1) ^ 2 * Real.exp 2 := by
  have hn_ge : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have h1 := pow_div_le_exp_two (m := n - 1) (by omega)
  rw [show ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 by rw [Nat.cast_sub (by omega), Nat.cast_one],
    show (n : ℝ) - 1 + 2 = (n : ℝ) + 1 by ring] at h1
  have hid : ((n : ℝ) + 1) ^ (n + 1) / ((n : ℝ) - 1) ^ (n - 1) =
      ((n : ℝ) + 1) ^ 2 * (((n : ℝ) + 1) / ((n : ℝ) - 1)) ^ (n - 1) := by
    rw [div_pow]; field_simp [(pow_pos hn1_pos (n - 1)).ne']
    rw [← pow_add, show 2 + (n - 1) = n + 1 by omega]
  rw [hid]; exact mul_le_mul_of_nonneg_left h1 (sq_nonneg _)

private lemma wirthsBound_sq_le_exp_two {n : ℕ} (hn : 2 ≤ n) :
    wirthsBound n ^ 2 ≤ Real.exp 2 := by
  have hn_ge : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  rw [wirthsBound_sq_of_two_le hn, show ((n : ℝ) + 1) ^ (n + 1) /
      (4 * (n : ℝ) ^ 2 * ((n : ℝ) - 1) ^ (n - 1)) =
      (((n : ℝ) + 1) ^ (n + 1) / ((n : ℝ) - 1) ^ (n - 1)) / (4 * (n : ℝ) ^ 2) by
    field_simp [hn_pos.ne', (pow_pos hn1_pos (n - 1)).ne']]
  refine (div_le_iff₀ (by positivity)).mpr ((pow_add_one_div_sub_one_le hn).trans ?_)
  exact mul_le_mul_of_nonneg_right (by nlinarith) (Real.exp_pos 2).le |>.trans_eq (mul_comm _ _)

private lemma wirthsBound_sq_sub_shifted_le {n : ℕ} (hn : 4 ≤ n) :
    wirthsBound n ^ 2 -
        ((n : ℝ) - 1) ^ (n - 1) / (4 * (n : ℝ) ^ 2 * ((n : ℝ) - 3) ^ (n - 3)) ≤
      2 * Real.exp 2 / (n : ℝ) := by
  have hn_ge : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hn3_pos : (0 : ℝ) < (n : ℝ) - 3 := by linarith
  have h2 := exp_two_le_pow_div (m := n - 3) (by omega)
  rw [show ((n - 3 : ℕ) : ℝ) = (n : ℝ) - 3 by rw [Nat.cast_sub (by omega)]; norm_num,
    show (n : ℝ) - 3 + 2 = (n : ℝ) - 1 by ring, show n - 3 + 2 = n - 1 by omega] at h2
  have hterm2 :
      ((n : ℝ) - 3) ^ 2 * Real.exp 2 ≤ ((n : ℝ) - 1) ^ (n - 1) / ((n : ℝ) - 3) ^ (n - 3) := by
    have hid : ((n : ℝ) - 1) ^ (n - 1) / ((n : ℝ) - 3) ^ (n - 3) =
        ((n : ℝ) - 3) ^ 2 * (((n : ℝ) - 1) / ((n : ℝ) - 3)) ^ (n - 1) := by
      rw [div_pow]; field_simp [(pow_pos hn3_pos (n - 3)).ne', (pow_pos hn3_pos (n - 1)).ne']
      rw [← pow_add, show 2 + (n - 3) = n - 1 by omega]
    rw [hid]; exact mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
  have hdiff : ((n : ℝ) + 1) ^ (n + 1) / ((n : ℝ) - 1) ^ (n - 1) -
      ((n : ℝ) - 1) ^ (n - 1) / ((n : ℝ) - 3) ^ (n - 3) ≤ 8 * (n : ℝ) * Real.exp 2 := by
    have hpoly : (((n : ℝ) + 1) ^ 2 - ((n : ℝ) - 3) ^ 2) * Real.exp 2 ≤
        8 * (n : ℝ) * Real.exp 2 := by nlinarith [Real.exp_pos 2]
    linarith [pow_add_one_div_sub_one_le (show 2 ≤ n by omega)]
  rw [wirthsBound_sq_of_two_le (by omega), show
      ((n : ℝ) + 1) ^ (n + 1) / (4 * (n : ℝ) ^ 2 * ((n : ℝ) - 1) ^ (n - 1)) -
        ((n : ℝ) - 1) ^ (n - 1) / (4 * (n : ℝ) ^ 2 * ((n : ℝ) - 3) ^ (n - 3)) =
      (((n : ℝ) + 1) ^ (n + 1) / ((n : ℝ) - 1) ^ (n - 1) -
        ((n : ℝ) - 1) ^ (n - 1) / ((n : ℝ) - 3) ^ (n - 3)) / (4 * (n : ℝ) ^ 2) by
    field_simp [hn_pos.ne', (pow_pos hn1_pos (n - 1)).ne', (pow_pos hn3_pos (n - 3)).ne']]
  exact (div_le_div_of_nonneg_right hdiff (by positivity)).trans_eq
    (by field_simp [hn_pos.ne']; ring)

private lemma pow_sub_three_mul_one_sub_sq_sq_le {n : ℕ} (hn : 4 ≤ n) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r < 1) :
    (r ^ (n - 3) * (1 - r ^ 2)) ^ 2 ≤
      4 * ((n : ℝ) - 3) ^ (n - 3) / ((n : ℝ) - 1) ^ (n - 1) := by
  have hr_mem : (r : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_of_nonneg hr0]; exact hr1
  have hmon := (DiskBlochSpace.monomial (n - 2)).one_sub_sq_mul_norm_deriv_le_seminorm hr_mem
  rw [seminorm_monomial (by omega : 1 ≤ n - 2), deriv_monomial_of_mem (n - 2) hr_mem,
    norm_mul, Complex.norm_natCast, norm_pow, Complex.norm_of_nonneg hr0,
    show n - 2 - 1 = n - 3 by omega] at hmon
  have h1r_nn : 0 ≤ 1 - r ^ 2 := by nlinarith
  have hm_pos : (0 : ℝ) < ((n - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsq := pow_le_pow_left₀ (by positivity) hmon 2
  rw [inv_pow, wirthsBound_sq_of_two_le (by omega : 2 ≤ n - 2), inv_div] at hsq
  have hcast2 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
  rw [hcast2, show (n : ℝ) - 2 + 1 = (n : ℝ) - 1 by ring,
    show (n : ℝ) - 2 - 1 = (n : ℝ) - 3 by ring,
    show (n - 2) + 1 = n - 1 by omega, show (n - 2) - 1 = n - 3 by omega] at hsq
  have hm_sq_pos : 0 < ((n : ℝ) - 2) ^ 2 := sq_pos_of_pos (by rw [← hcast2]; exact hm_pos)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hmul : ((n : ℝ) - 2) ^ 2 * (r ^ (n - 3) * (1 - r ^ 2)) ^ 2 ≤
      ((n : ℝ) - 2) ^ 2 * (4 * ((n : ℝ) - 3) ^ (n - 3) / ((n : ℝ) - 1) ^ (n - 1)) := by
    calc ((n : ℝ) - 2) ^ 2 * (r ^ (n - 3) * (1 - r ^ 2)) ^ 2
        = ((1 - r ^ 2) * (((n : ℝ) - 2) * r ^ (n - 3))) ^ 2 := by ring
      _ ≤ 4 * ((n : ℝ) - 2) ^ 2 * ((n : ℝ) - 3) ^ (n - 3) / ((n : ℝ) - 1) ^ (n - 1) := hsq
      _ = ((n : ℝ) - 2) ^ 2 * (4 * ((n : ℝ) - 3) ^ (n - 3) / ((n : ℝ) - 1) ^ (n - 1)) := by
          field_simp [(pow_pos hn1_pos (n - 1)).ne']
  exact le_of_mul_le_mul_left hmul hm_sq_pos

/-- Criticality of the exponent $t = 1$ for weighted truncated area bounds: for every `t < 1`,
there exists a positive integer `N` such that for all `n ≥ N`, some `f ∈ DiskBlochSpace` with
non-negative Taylor coefficients, `f 0 = 0`, and `‖f‖ ≤ 1` satisfies
`n ^ t * wirthsBound n ^ 2 < weightedTruncatedArea t n f`. -/
theorem exists_gt_weightedTruncatedArea_of_lt_one {t : ℝ} (ht : t < 1) :
    ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N, ∃ f : DiskBlochSpace,
      HasNonnegTaylorCoeffs f ∧ f 0 = 0 ∧ ‖f‖ ≤ 1 ∧
        (n : ℝ) ^ t * wirthsBound n ^ 2 < weightedTruncatedArea t n f := by
  rcases le_or_gt t (-1) with ht_le | ht_gt
  · refine ⟨max 2 (Nat.ceil (Real.exp 2) + 1), by positivity, fun n hn ↦ ?_⟩
    have hn2 : 2 ≤ n := (le_max_left _ _).trans hn
    have hexp_lt : Real.exp 2 < (n : ℝ) := by
      have hceil_r : (Nat.ceil (Real.exp 2) : ℝ) + 1 ≤ (n : ℝ) := by
        exact_mod_cast (le_max_right _ _).trans hn
      linarith [Nat.le_ceil (Real.exp 2)]
    refine ⟨DiskBlochSpace.monomial 1, hasNonnegTaylorCoeffs_monomial 1,
      by rw [DiskBlochSpace.monomial_apply_of_mem 1 (mem_ball_self one_pos), pow_one],
      DiskBlochSpace.norm_monomial_one.le, ?_⟩
    rw [weightedTruncatedArea_monomial,
      ite_eq_left_iff.mpr fun h ↦ absurd ⟨le_rfl, by omega⟩ h, Nat.cast_one, Real.one_rpow]
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have hrpow_le : (n : ℝ) ^ t ≤ (n : ℝ)⁻¹ :=
      (Real.rpow_le_rpow_of_exponent_le hn_ge1 ht_le).trans_eq (Real.rpow_neg_one (n : ℝ))
    calc (n : ℝ) ^ t * wirthsBound n ^ 2
        ≤ (n : ℝ)⁻¹ * Real.exp 2 :=
          mul_le_mul hrpow_le (wirthsBound_sq_le_exp_two hn2) (sq_nonneg _) (by positivity)
      _ < (n : ℝ)⁻¹ * (n : ℝ) := mul_lt_mul_of_pos_left hexp_lt (inv_pos.mpr hn_pos)
      _ = 1 := inv_mul_cancel₀ hn_pos.ne'
  · set ε : ℝ := (1 - t) / 2
    have hε_pos : 0 < ε := by dsimp only [ε]; linarith
    have htε_pos : 0 < t + ε := by dsimp only [ε]; linarith
    have h1mt_pos : 0 < 1 - t := by linarith
    refine ⟨max 4 (Nat.ceil ((2 * Real.exp 2) ^ (2 / (1 - t)))), by positivity, fun n hn ↦ ?_⟩
    have hn4 : 4 ≤ n := (le_max_left _ _).trans hn
    have hn_ge4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
    have hn_gt1 : (1 : ℝ) < (n : ℝ) := by linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have hn_ge_pow : (2 * Real.exp 2) ^ (2 / (1 - t)) ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hn)
    have hinv_lt_one : 1 / (n : ℝ) ^ (t + ε) < 1 :=
      (div_lt_one (Real.rpow_pos_of_pos hn_pos _)).mpr (Real.one_lt_rpow hn_gt1 htε_pos)
    have hBn_ge1 : 1 ≤ wirthsBound n ^ 2 := by nlinarith [one_le_wirthsBound (show 1 ≤ n by omega)]
    have hrad_pos : 0 < wirthsBound n ^ 2 - 1 / (n : ℝ) ^ (t + ε) := by linarith
    set bn : ℝ := Real.sqrt (wirthsBound n ^ 2 - 1 / (n : ℝ) ^ (t + ε))
    have hbn_nn : 0 ≤ bn := Real.sqrt_nonneg _
    have hbn_sq : bn ^ 2 = wirthsBound n ^ 2 - 1 / (n : ℝ) ^ (t + ε) := Real.sq_sqrt hrad_pos.le
    let f : DiskBlochSpace := DiskBlochSpace.monomial 1 + (bn : ℂ) • DiskBlochSpace.monomial n
    have hf_nn : HasNonnegTaylorCoeffs f :=
      (hasNonnegTaylorCoeffs_monomial 1).add
        ((hasNonnegTaylorCoeffs_monomial n).smul_ofReal hbn_nn)
    have hf0 : f 0 = 0 := by
      dsimp only [f]
      rw [DiskBlochSpace.add_apply, DiskBlochSpace.smul_apply,
        DiskBlochSpace.monomial_apply_of_mem 1 (mem_ball_self one_pos),
        DiskBlochSpace.monomial_apply_of_mem n (mem_ball_self one_pos),
        pow_one, zero_pow (by omega), mul_zero, add_zero]
    have h2e2_le : 2 * Real.exp 2 ≤ (n : ℝ) ^ ε := by
      have hr := Real.rpow_le_rpow (by positivity) hn_ge_pow hε_pos.le
      rwa [← Real.rpow_mul (by positivity),
        show 2 / (1 - t) * ε = 1 by dsimp only [ε]; field_simp [h1mt_pos.ne'], Real.rpow_one] at hr
    have hexp_bound : 2 * Real.exp 2 / (n : ℝ) ≤ 1 / (n : ℝ) ^ (t + ε) := by
      have hprod_eq : (n : ℝ) ^ ε * (n : ℝ) ^ (t + ε) = (n : ℝ) := by
        rw [← Real.rpow_add hn_pos, show ε + (t + ε) = 1 by dsimp only [ε]; ring, Real.rpow_one]
      rw [div_le_div_iff₀ hn_pos (Real.rpow_pos_of_pos hn_pos _), one_mul]
      exact (mul_le_mul_of_nonneg_right h2e2_le (Real.rpow_nonneg hn_pos.le _)).trans_eq hprod_eq
    have hbn_sq_le :
        bn ^ 2 ≤ ((n : ℝ) - 1) ^ (n - 1) / (4 * (n : ℝ) ^ 2 * ((n : ℝ) - 3) ^ (n - 3)) := by
      linarith [(wirthsBound_sq_sub_shifted_le hn4).trans hexp_bound, hbn_sq]
    have hf_norm : ‖f‖ ≤ 1 := by
      rw [norm_eq_iSup_Ico_of_hasNonnegTaylorCoeffs hf0 hf_nn]
      have _ : Nonempty (Set.Ico (0 : ℝ) 1) := ⟨⟨0, left_mem_Ico.mpr zero_lt_one⟩⟩
      refine ciSup_le fun r ↦ ?_
      have hr0 : 0 ≤ (r : ℝ) := r.2.1
      have hr1 : (r : ℝ) < 1 := r.2.2
      have hr_mem : ((r : ℝ) : ℂ) ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, Complex.norm_of_nonneg hr0]; exact hr1
      have hderiv_f :
          deriv f ((r : ℝ) : ℂ) = ((1 + (n : ℝ) * bn * (r : ℝ) ^ (n - 1) : ℝ) : ℂ) := by
        rw [← DiskBlochSpace.derivEvalCLM_apply hr_mem f]; dsimp only [f]
        rw [map_add, (DiskBlochSpace.derivEvalCLM hr_mem).map_smul, smul_eq_mul]
        simp only [DiskBlochSpace.derivEvalCLM_apply, deriv_monomial_of_mem _ hr_mem,
          Nat.cast_one, Nat.sub_self, pow_zero, mul_one]
        push_cast; ring
      rw [hderiv_f, Complex.norm_of_nonneg (by positivity)]
      have hh_sq_le : ((n : ℝ) * bn * (r : ℝ) ^ (n - 3) * (1 - (r : ℝ) ^ 2)) ^ 2 ≤ 1 := by
        have hr_bd := pow_sub_three_mul_one_sub_sq_sq_le hn4 hr0 hr1
        have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
        have hn3_pos : (0 : ℝ) < (n : ℝ) - 3 := by linarith
        calc ((n : ℝ) * bn * (r : ℝ) ^ (n - 3) * (1 - (r : ℝ) ^ 2)) ^ 2
            = (n : ℝ) ^ 2 * bn ^ 2 * ((r : ℝ) ^ (n - 3) * (1 - (r : ℝ) ^ 2)) ^ 2 := by ring
          _ ≤ (n : ℝ) ^ 2 *
                (((n : ℝ) - 1) ^ (n - 1) / (4 * (n : ℝ) ^ 2 * ((n : ℝ) - 3) ^ (n - 3))) *
                (4 * ((n : ℝ) - 3) ^ (n - 3) / ((n : ℝ) - 1) ^ (n - 1)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hbn_sq_le (sq_nonneg _)) hr_bd
                (sq_nonneg _) (by positivity)
          _ = 1 := by
              field_simp [hn_pos.ne', (pow_pos hn1_pos (n - 1)).ne',
                (pow_pos hn3_pos (n - 3)).ne']
      have hh_nn : 0 ≤ (n : ℝ) * bn * (r : ℝ) ^ (n - 3) * (1 - (r : ℝ) ^ 2) :=
        mul_nonneg (mul_nonneg (mul_nonneg hn_pos.le hbn_nn) (pow_nonneg hr0 _)) (by nlinarith)
      have hh_le : (n : ℝ) * bn * (r : ℝ) ^ (n - 3) * (1 - (r : ℝ) ^ 2) ≤ 1 := by nlinarith
      rw [show (1 - (r : ℝ) ^ 2) * (1 + (n : ℝ) * bn * (r : ℝ) ^ (n - 1)) =
          1 - (r : ℝ) ^ 2 * (1 - (n : ℝ) * bn * (r : ℝ) ^ (n - 3) * (1 - (r : ℝ) ^ 2)) by
        rw [show (r : ℝ) ^ (n - 1) = (r : ℝ) ^ (n - 3) * (r : ℝ) ^ 2 by
          rw [← pow_add, show n - 3 + 2 = n - 1 by omega]]; ring]
      nlinarith [sq_nonneg (r : ℝ)]
    have hc_f : ∀ k : ℕ, DiskBlochSpace.taylorCoeffCLM k f =
        if k = 1 then 1 else if k = n then (bn : ℂ) else 0 := fun k ↦ by
      dsimp only [f]
      rw [map_add, (DiskBlochSpace.taylorCoeffCLM k).map_smul, smul_eq_mul,
        DiskBlochSpace.taylorCoeffCLM_monomial, DiskBlochSpace.taylorCoeffCLM_monomial]
      split_ifs <;> first | omega | simp
    have harea_f : weightedTruncatedArea t n f =
        1 + (n : ℝ) ^ t * (wirthsBound n ^ 2 - 1 / (n : ℝ) ^ (t + ε)) := by
      have h1_mem : 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
      have hn_mem_er : n ∈ (Finset.Icc 1 n).erase 1 :=
        Finset.mem_erase.mpr ⟨by omega, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩⟩
      rw [weightedTruncatedArea_def, ← Finset.sum_erase_add (Finset.Icc 1 n) _ h1_mem,
        ← Finset.sum_erase_add ((Finset.Icc 1 n).erase 1) _ hn_mem_er]
      have hrest0 : ∑ k ∈ ((Finset.Icc 1 n).erase 1).erase n,
          (k : ℝ) ^ t * ‖DiskBlochSpace.taylorCoeffCLM k f‖ ^ 2 = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          rw [hc_f k, ite_eq_right (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1,
            ite_eq_right (Finset.mem_erase.mp hk).1]; simp
      rw [hrest0, zero_add, hc_f 1, ite_eq_left rfl, hc_f n,
        ite_eq_right (show n ≠ 1 by omega), ite_eq_left rfl, norm_one,
        Complex.norm_of_nonneg hbn_nn, Nat.cast_one, Real.one_rpow, one_pow, mul_one, hbn_sq]
      ring
    refine ⟨f, hf_nn, hf0, hf_norm, ?_⟩
    rw [harea_f]
    have hratio : (n : ℝ) ^ t * (1 / (n : ℝ) ^ (t + ε)) = 1 / (n : ℝ) ^ ε := by
      rw [Real.rpow_add hn_pos t ε]
      field_simp [(Real.rpow_pos_of_pos hn_pos t).ne', (Real.rpow_pos_of_pos hn_pos ε).ne']
    have hinv_ε_lt : 1 / (n : ℝ) ^ ε < 1 :=
      (div_lt_one (Real.rpow_pos_of_pos hn_pos ε)).mpr (Real.one_lt_rpow hn_gt1 hε_pos)
    linarith

end Papers.arxiv_2208_10626
