module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksei Kulikov, "Functionals with extrema
   at reproducing kernels", arXiv:2203.12349 (v1), https://arxiv.org/abs/2203.12349, DOI:
   https://doi.org/10.1007/s00039-022-00608-5. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_12349.BergmanConvex
public import Papers.arxiv_2203_12349.HardyWeakType
public import Papers.arxiv_2203_12349.HelsonInduction

import PaperLib.Analysis.HarmonicMapping.PartykaSakan
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Order
import TauCeti.Analysis.Analytic.Binomial

/-!
# Corollary 1.3 and Section 5 Unconditional Coefficient Estimates

This module completes the formalization of Aleksei Kulikov,
*Functionals with extrema at reproducing kernels* (`arXiv:2203.12349v1`), by proving:

1. **Full Corollary 1.3 (`main.tex:239--243`)**:
   - `norm_bergmanToWeightedBergman_le_and_hardy`: for all `0 < p < q` and `1 < α < β` with
     `p / α = q / β = r`, every `f : WeightedBergman p α` satisfies
     `‖bergmanToWeightedBergman ... f‖ ≤ ‖f‖`, and every `g : Complex.DiskHardySpace r` satisfies
     `‖hardyToWeightedBergman hr hα g‖ ≤ ‖g‖`.
   - `corollary_1_3_constOne_smul_eq` and `corollary_1_3_reproKernel_eq`: exact equalities for
     all constant functions `c • 1` and all reproducing kernels.
2. **Weighted $A^2_\alpha$ coefficient identity (`main.tex:419`)**:
   - `norm_weightedBergman_two_monomial_sq`: `‖monomial 2 α _ n‖ ^ 2 = (genBinom α n)⁻¹` for
     `1 < α` and `n : ℕ`.
   - `hasSum_norm_sq_div_genBinom_weightedBergman`: Parseval identity
     `∑' n, ‖(n!)⁻¹ * iteratedDeriv n f 0‖ ^ 2 / genBinom α n = ‖f‖ ^ 2`
     for `f : WeightedBergman 2 α`.
3. **Unconditional Section 5 1D Hardy coefficient inequality `\eqref{coeff}`
   (`main.tex:420--424`)**:
   - `tsum_hardy_coeff_ineq` and `finset_hardy_coeff_ineq`: for every `0 < p < 2` and
     `f : Complex.DiskHardySpace p`,
     `∑' n : ℕ, ‖(n!)⁻¹ * iteratedDeriv n f 0‖ ^ 2 / genBinom (2 / p) n ≤ ‖f‖ ^ 2`
     (with no unproved `h1d` hypothesis).
   - `iteratedDeriv_hardyReproKernel` and `tsum_hardyReproKernel_coeff_eq`: sharpness of
     `\eqref{coeff}` for every normalized reproducing kernel `hardyReproKernel p hp w hw`
     (`main.tex:424`), proving that equality holds for every `‖w‖ < 1`.
4. **Unconditional multidimensional `\eqref{coef}` and Theorem 5.1 (`main.tex:426--437`)**:
   - `polydiscHardy_coeff_ineq`, `summable_polydiscHardy_coeff`, and
     `tsum_polydiscHardy_coeff_ineq`: unconditional multidimensional Hardy coefficient inequality
     on `PolydiscHardy p d` (with the squared norm `‖f‖ ^ 2` on the right-hand side).
   - `dirichletPoly_coeff_ineq`: unconditional Theorem 5.1 for Dirichlet polynomials,
     `∑ n ∈ Icc 1 N, ‖a n‖ ^ 2 / divisorCoeff (2 / p) n ≤`
     `dirichletHardyNorm p (dirichletPoly N a) ^ 2`.
5. **Non-vacuity witnesses**:
   - `exists_polydiscHardy_unit`: standing-hypothesis non-vacuity witness for `PolydiscHardy p d`.

## Source correspondence

- `main.tex` (`arXiv:2203.12349v1`):
  - Section 1, Corollary 1.3 (lines 239--243): `norm_bergmanToWeightedBergman_le_and_hardy`,
    `corollary_1_3_constOne_smul_eq`, `corollary_1_3_reproKernel_eq`.
  - Section 5, line 419: `norm_weightedBergman_two_monomial_sq`,
    `hasSum_norm_sq_div_genBinom_weightedBergman`, `tsum_norm_sq_div_genBinom_weightedBergman`.
  - Section 5, lines 420--424 (`\eqref{coeff}` and reproducing-kernel sharpness):
    `finset_hardy_coeff_ineq`, `tsum_hardy_coeff_ineq`, `iteratedDeriv_hardyReproKernel`,
    `tsum_hardyReproKernel_coeff_eq`.
  - Section 5, lines 426--429 (`\eqref{coef}`, repaired with `‖f‖ ^ 2` on the RHS):
    `polydiscHardy_coeff_ineq`, `summable_polydiscHardy_coeff`, `tsum_polydiscHardy_coeff_ineq`,
    `exists_polydiscHardy_unit`.
  - Section 5, lines 432--437 (Theorem 5.1): `dirichletPoly_coeff_ineq`.

## Formalization notes

This module discharges the one-dimensional Hardy coefficient hypothesis `h1d` of
`Papers.«arxiv-2203.12349».HelsonInduction` via the embedding `H^p ⊂ A^2_{2/p}` for `0 < p < 2`
(`hardyToWeightedBergman`), making `\eqref{coef}` (with the squared right-hand side `‖f‖ ^ 2`)
and Theorem 5.1 completely unconditional. See `not_polydisc_coeff_le_norm_without_sq` in
`HelsonInduction.lean` for the formal refutation of the literal unsquared print typo in
`main.tex:428`.
-/

@[expose] public section

noncomputable section

open Complex Filter Finset MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2203_12349

/-! ### 1. Full Corollary 1.3 (`main.tex:239--243`) -/

/-- **Corollary 1.3 (`arXiv:2203.12349v1`, `main.tex:239--243`, norm inequalities)**:
for all `0 < p < q` and `1 < α < β` with `p / α = q / β = r`:
1. `‖bergmanToWeightedBergman hp hpq hα hαβ hrel f‖ ≤ ‖f‖` for every `f : WeightedBergman p α`, and
2. `‖hardyToWeightedBergman hr hα g‖ ≤ ‖g‖` for every `g : Complex.DiskHardySpace r`. -/
theorem norm_bergmanToWeightedBergman_le_and_hardy {p q α β r : ℝ} (hp : 0 < p) (hpq : p < q)
    (hα : 1 < α) (hαβ : α < β) (hr : 0 < r) (hrel_p : p / α = r) (hrel_q : q / β = r) :
    (∀ f : WeightedBergman p α,
      ‖bergmanToWeightedBergman hp hpq hα hαβ (hrel_p.trans hrel_q.symm) f‖ ≤ ‖f‖) ∧
    (∀ g : Complex.DiskHardySpace r, ‖hardyToWeightedBergman hr hα g‖ ≤ ‖g‖) :=
  ⟨norm_bergmanToWeightedBergman_le hp hpq hα hαβ (hrel_p.trans hrel_q.symm),
   norm_hardyToWeightedBergman_le hr hα⟩

/-- **Corollary 1.3 (`arXiv:2203.12349v1`, `main.tex:242`, constant-function equality)**:
for all `0 < p < q` and `1 < α < β` with `p / α = q / β = r` and `c : ℂ`, equality holds in
both the Bergman-to-Bergman and Hardy-to-Bergman embeddings for the constant function `c • 1`. -/
theorem corollary_1_3_constOne_smul_eq {p q α β r : ℝ} (hp : 0 < p) (hpq : p < q)
    (hα : 1 < α) (hαβ : α < β) (hr : 0 < r) (hrel_p : p / α = r) (hrel_q : q / β = r)
    (c : ℂ) :
    ‖bergmanToWeightedBergman hp hpq hα hαβ (hrel_p.trans hrel_q.symm)
        (c • WeightedBergman.constOne p α)‖ = ‖c • WeightedBergman.constOne p α‖ ∧
      ‖hardyToWeightedBergman hr hα (c • hardyConstOne r hr)‖ = ‖c • hardyConstOne r hr‖ :=
  ⟨norm_bergmanToWeightedBergman_constOne_smul hp hpq hα hαβ (hrel_p.trans hrel_q.symm) c,
   norm_hardyToWeightedBergman_constOne_smul hr hα c⟩

/-- **Corollary 1.3 (reproducing-kernel equality, `main.tex:242, 249`)**:
equality holds in both the Bergman-to-Bergman and Hardy-to-Bergman embeddings for every
normalized reproducing kernel centered at `w` (`‖w‖ < 1`). -/
theorem corollary_1_3_reproKernel_eq {p q α β r : ℝ} (hp : 0 < p) (hpq : p < q)
    (hα : 1 < α) (hαβ : α < β) (hr : 0 < r) (hrel_p : p / α = r) (hrel_q : q / β = r)
    (w : ℂ) (hw : ‖w‖ < 1) :
    ‖bergmanToWeightedBergman hp hpq hα hαβ (hrel_p.trans hrel_q.symm)
        (WeightedBergman.reproKernel p α hp w hw)‖ =
        ‖WeightedBergman.reproKernel p α hp w hw‖ ∧
      ‖hardyToWeightedBergman hr hα (hardyReproKernel r hr w hw)‖ =
        ‖hardyReproKernel r hr w hw‖ := by
  have h1 := norm_bergmanToWeightedBergman_reproKernel hp hpq hα hαβ
    (hrel_p.trans hrel_q.symm) 1 w hw
  have hsmul : (1 : ℂ) • WeightedBergman.reproKernel p α hp w hw =
      WeightedBergman.reproKernel p α hp w hw := by
    refine WeightedBergman.ext fun z _ ↦ ?_
    rw [WeightedBergman.smul_apply, one_mul]
  rw [hsmul] at h1
  exact ⟨h1, norm_hardyToWeightedBergman_reproKernel hr hα hw⟩

/-! ### 2. Weighted $A^2_\alpha$ Coefficient Formula (`main.tex:419`) -/

/-- Exact $A^2_\alpha$ monomial norm squared (`main.tex:419`):
for `1 < α` and `n : ℕ`, `‖monomial 2 α _ n‖ ^ 2 = (genBinom α n)⁻¹`. -/
theorem norm_weightedBergman_two_monomial_sq {α : ℝ} (hα : 1 < α) (n : ℕ) :
    ‖WeightedBergman.monomial 2 α (by norm_num) n‖ ^ 2 = (genBinom α n)⁻¹ := by
  have hp2 : (0 : ℝ) < 2 := by norm_num
  have hnorm := WeightedBergman.norm_monomial_rpow_eq_integral hp2 hα n
  have hint := integral_rpow_mul_one_sub_rpow_eq_inv_genBinom hα n
  rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    at hnorm
  have hcongr :
      ∫ r in Set.Ioo (0 : ℝ) 1, 2 * (α - 1) * r ^ ((n : ℝ) * 2 + 1) * (1 - r ^ 2) ^ (α - 2) =
      ∫ r in Set.Ioo (0 : ℝ) 1, 2 * (α - 1) * r ^ (2 * n + 1) * (1 - r ^ 2) ^ (α - 2) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
    have hpow : r ^ ((n : ℝ) * 2 + 1) = r ^ (2 * n + 1) := by
      have hcast : ((n : ℝ) * 2 + 1) = ((2 * n + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [hcast, Real.rpow_natCast]
    rw [hpow]
  simpa [Real.rpow_two, hcongr, hint] using hnorm

/-- **$A^2_\alpha$ coefficient Parseval identity (`main.tex:419`)**:
for `1 < α` and `f : WeightedBergman 2 α`,
`HasSum (fun n : ℕ ↦ ‖(n!)⁻¹ * iteratedDeriv n f 0‖ ^ 2 / genBinom α n) (‖f‖ ^ 2)`. -/
theorem hasSum_norm_sq_div_genBinom_weightedBergman {α : ℝ} (hα : 1 < α)
    (f : WeightedBergman 2 α) :
    HasSum (fun n : ℕ ↦ ‖((n.factorial : ℂ)⁻¹) * iteratedDeriv n f 0‖ ^ 2 / genBinom α n)
      (‖f‖ ^ 2) := by
  have hsum := WeightedBergman.hasSum_norm_sq_weightedBergman_two hα f
  refine hsum.congr_fun fun n ↦ ?_
  rw [norm_weightedBergman_two_monomial_sq hα n, div_eq_mul_inv]

/-- `tsum` form of the $A^2_\alpha$ coefficient norm identity (`main.tex:419`). -/
theorem tsum_norm_sq_div_genBinom_weightedBergman {α : ℝ} (hα : 1 < α)
    (f : WeightedBergman 2 α) :
    (∑' n : ℕ, ‖((n.factorial : ℂ)⁻¹) * iteratedDeriv n f 0‖ ^ 2 / genBinom α n) =
      ‖f‖ ^ 2 :=
  (hasSum_norm_sq_div_genBinom_weightedBergman hα f).tsum_eq

/-! ### 3. Unconditional 1D Hardy Coefficient Inequality & Sharpness (`main.tex:420--424`) -/

private lemma iteratedDeriv_hardyToWeightedBergman {p α : ℝ} (hp : 0 < p) (hα : 1 < α)
    (f : Complex.DiskHardySpace p) (n : ℕ) :
    iteratedDeriv n (hardyToWeightedBergman hp hα f) 0 = iteratedDeriv n f 0 := by
  have hev : (hardyToWeightedBergman hp hα f : ℂ → ℂ) =ᶠ[𝓝 (0 : ℂ)] f := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)] with z hz
    exact hardyToWeightedBergman_apply_of_mem hp hα f hz
  exact hev.iteratedDeriv_eq n

private def weightedBergmanCastP {p₁ p₂ α : ℝ} (h : p₁ = p₂) (f : WeightedBergman p₁ α) :
    WeightedBergman p₂ α :=
  h ▸ f

private lemma weightedBergmanCastP_norm {p₁ p₂ α : ℝ} (h : p₁ = p₂) (f : WeightedBergman p₁ α) :
    ‖weightedBergmanCastP h f‖ = ‖f‖ := by
  subst h; rfl

private lemma weightedBergmanCastP_apply {p₁ p₂ α : ℝ} (h : p₁ = p₂) (f : WeightedBergman p₁ α) :
    (weightedBergmanCastP h f : ℂ → ℂ) = f := by
  subst h; rfl

/-- Finite-sum form of the unconditional 1D Hardy coefficient inequality `\eqref{coeff}`
(`main.tex:422`): for all `0 < p < 2`, `f : Complex.DiskHardySpace p`, and `F : Finset ℕ`,
`∑ n ∈ F, ‖(n!)⁻¹ * iteratedDeriv n f 0‖ ^ 2 / genBinom (2 / p) n ≤ ‖f‖ ^ 2`. -/
theorem finset_hardy_coeff_ineq {p : ℝ} (hp0 : 0 < p) (hp2 : p < 2)
    (f : Complex.DiskHardySpace p) (F : Finset ℕ) :
    ∑ n ∈ F, ‖((n.factorial : ℂ)⁻¹) * iteratedDeriv n f 0‖ ^ 2 / genBinom (2 / p) n ≤
      ‖f‖ ^ 2 := by
  have hα : 1 < 2 / p := (one_lt_div hp0).mpr hp2
  have hpα : p * (2 / p) = 2 := by field_simp [hp0.ne']
  let g : WeightedBergman 2 (2 / p) :=
    weightedBergmanCastP hpα (hardyToWeightedBergman hp0 hα f)
  have hg_norm : ‖g‖ = ‖hardyToWeightedBergman hp0 hα f‖ :=
    weightedBergmanCastP_norm hpα (hardyToWeightedBergman hp0 hα f)
  have hg_deriv : ∀ n : ℕ, iteratedDeriv n g 0 = iteratedDeriv n f 0 := fun n ↦ by
    dsimp [g]
    rw [weightedBergmanCastP_apply hpα (hardyToWeightedBergman hp0 hα f),
      iteratedDeriv_hardyToWeightedBergman hp0 hα f n]
  have hsum := hasSum_norm_sq_div_genBinom_weightedBergman hα g
  have hnonneg : ∀ n : ℕ,
      0 ≤ ‖((n.factorial : ℂ)⁻¹) * iteratedDeriv n g 0‖ ^ 2 / genBinom (2 / p) n := fun n ↦
    div_nonneg (sq_nonneg _) (genBinom_pos (zero_lt_one.trans hα) n).le
  have hle_berg := hsum.summable.sum_le_tsum F (fun n _ ↦ hnonneg n)
  rw [hsum.tsum_eq, hg_norm] at hle_berg
  simp_rw [hg_deriv] at hle_berg
  have hcontr := norm_hardyToWeightedBergman_le hp0 hα f
  have hsq : ‖hardyToWeightedBergman hp0 hα f‖ ^ 2 ≤ ‖f‖ ^ 2 :=
    pow_le_pow_left₀ (WeightedBergman.norm_nonneg _) hcontr 2
  exact hle_berg.trans hsq

/-- **1D Hardy-space coefficient inequality `\eqref{coeff}` (`arXiv:2203.12349v1`,
`main.tex:420--423`)**: for all `0 < p < 2` and `f : Complex.DiskHardySpace p`,
`∑' n : ℕ, ‖(n!)⁻¹ * iteratedDeriv n f 0‖ ^ 2 / genBinom (2 / p) n ≤ ‖f‖ ^ 2`. -/
theorem tsum_hardy_coeff_ineq {p : ℝ} (hp0 : 0 < p) (hp2 : p < 2)
    (f : Complex.DiskHardySpace p) :
    ∑' n : ℕ, ‖((n.factorial : ℂ)⁻¹) * iteratedDeriv n f 0‖ ^ 2 / genBinom (2 / p) n ≤
      ‖f‖ ^ 2 :=
  Real.tsum_le_of_sum_le
    (fun n ↦ div_nonneg (sq_nonneg _) (genBinom_pos (by positivity) n).le)
    (finset_hardy_coeff_ineq hp0 hp2 f)

/-- Exact Taylor coefficients of the normalized reproducing kernel `hardyReproKernel p hp w hw`:
`((n!)⁻¹) * iteratedDeriv n (hardyReproKernel p hp w hw) 0 =
(1 - ‖w‖^2)^(1/p) * genBinom (2/p) n * w^n`. -/
theorem iteratedDeriv_hardyReproKernel {p : ℝ} (hp : 0 < p) {w : ℂ} (hw : ‖w‖ < 1) (n : ℕ) :
    ((n.factorial : ℂ)⁻¹) * iteratedDeriv n (hardyReproKernel p hp w hw) 0 =
      (((1 - ‖w‖ ^ 2 : ℝ) ^ (1 / p) : ℝ) : ℂ) * ((genBinom (2 / p) n : ℝ) : ℂ) * w ^ n := by
  set C : ℂ := (((1 - ‖w‖ ^ 2 : ℝ) ^ (1 / p) : ℝ) : ℂ)
  let c : ℕ → ℂ := fun m ↦ C * ((genBinom (2 / p) m : ℝ) : ℂ) * w ^ m
  have hsum : ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun m : ℕ ↦ c m * z ^ m)
      (hardyReproKernel p hp w hw z) := by
    intro z hz
    have hwz : ‖w * z‖ < 1 := by
      rw [norm_mul]
      nlinarith [_root_.norm_nonneg w, _root_.norm_nonneg z, mem_ball_zero_iff.mp hz]
    have hbin := TauCeti.hasSum_multichoose_mul_geometric_complex_of_norm_lt_one
      (r := (2 / p : ℝ)) hwz
    have hbinC : HasSum (fun m : ℕ ↦ c m * z ^ m)
        (C * (1 / (1 - w * z) ^ ((2 / p : ℝ) : ℂ))) := by
      refine (hbin.mul_left C).congr_fun fun m ↦ ?_
      dsimp [c]
      have hmc : Ring.multichoose (((2 / p : ℝ) : ℂ)) m =
          ((Ring.multichoose (2 / p) m : ℝ) : ℂ) := by
        have hC := Ring.factorial_nsmul_multichoose_eq_ascPochhammer (((2 / p : ℝ) : ℂ)) m
        have hR := Ring.factorial_nsmul_multichoose_eq_ascPochhammer (2 / p) m
        rw [nsmul_eq_mul, Polynomial.ascPochhammer_smeval_eq_eval] at hC hR
        have hR' : ((m.factorial : ℂ)) * ((Ring.multichoose (2 / p) m : ℝ) : ℂ) =
            (((ascPochhammer ℝ m).eval (2 / p) : ℝ) : ℂ) := by
          exact_mod_cast hR
        have hP : (ascPochhammer ℂ m).eval (((2 / p : ℝ) : ℂ)) =
            (((ascPochhammer ℝ m).eval (2 / p) : ℝ) : ℂ) := by
          clear hC hR hR'
          induction m with
          | zero => simp
          | succ k ih =>
            simp only [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add,
              Polynomial.eval_X, Polynomial.eval_natCast, ih]
            push_cast; ring
        rw [hP, ← hR'] at hC
        exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr m.factorial_ne_zero) hC
      rw [mul_pow, hmc, ← genBinom_eq_multichoose]
      ring
    rw [hardyReproKernel_apply_of_mem p hp w hw hz]
    convert hbinC using 1
    rw [mul_one_div]
  have hderiv := Complex.iteratedDeriv_eq_factorial_mul_of_hasSum zero_lt_one hsum n
  rw [hderiv, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr n.factorial_ne_zero), one_mul]

/-- **Sharpness of `\eqref{coeff}` at every reproducing kernel (`main.tex:424`)**:
for every `0 < p < 2` and `w : ℂ` with `‖w‖ < 1`, the normalized reproducing kernel
`hardyReproKernel p hp w hw` attains exact equality in `\eqref{coeff}`:
`∑' n : ℕ, ‖(n!)⁻¹ * iteratedDeriv n (hardyReproKernel p hp w hw) 0‖ ^ 2 / genBinom (2 / p) n =
‖hardyReproKernel p hp w hw‖ ^ 2 = 1`. -/
theorem tsum_hardyReproKernel_coeff_eq {p : ℝ} (hp0 : 0 < p) (_hp2 : p < 2)
    {w : ℂ} (hw : ‖w‖ < 1) :
    (∑' n : ℕ,
      ‖((n.factorial : ℂ)⁻¹) * iteratedDeriv n (hardyReproKernel p hp0 w hw) 0‖ ^ 2 /
        genBinom (2 / p) n) =
      ‖hardyReproKernel p hp0 w hw‖ ^ 2 := by
  have h1w : 0 ≤ 1 - ‖w‖ ^ 2 := by nlinarith [_root_.norm_nonneg w]
  have hterm :
      (fun n : ℕ ↦
        ‖((n.factorial : ℂ)⁻¹) * iteratedDeriv n (hardyReproKernel p hp0 w hw) 0‖ ^ 2 /
          genBinom (2 / p) n) =
      fun n : ℕ ↦ (1 - ‖w‖ ^ 2) ^ (2 / p) * (genBinom (2 / p) n * (‖w‖ ^ 2) ^ n) := by
    ext n
    rw [iteratedDeriv_hardyReproKernel hp0 hw n, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg h1w _), Complex.norm_real,
      Real.norm_of_nonneg (genBinom_pos (by positivity) n).le, norm_pow,
      mul_pow, mul_pow, ← Real.rpow_natCast ((1 - ‖w‖ ^ 2) ^ (1 / p)) 2,
      ← Real.rpow_mul h1w, show (1 / p) * ((2 : ℕ) : ℝ) = 2 / p by push_cast; ring]
    have hgb_ne : genBinom (2 / p) n ≠ 0 := (genBinom_pos (by positivity) n).ne'
    have hpow_w : (‖w‖ ^ n) ^ 2 = (‖w‖ ^ 2) ^ n := by ring
    rw [hpow_w]
    field_simp [hgb_ne]
  have hwnorm : |‖w‖ ^ 2| < 1 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith [_root_.norm_nonneg w]
  have hsum := (hasSum_genBinom_mul_pow (by positivity : (0 : ℝ) < 2 / p) hwnorm).mul_left
    ((1 - ‖w‖ ^ 2) ^ (2 / p))
  rw [hterm, hsum.tsum_eq, Real.rpow_neg h1w, mul_inv_cancel₀ (Real.rpow_pos_of_pos
    (by nlinarith [_root_.norm_nonneg w] : 0 < 1 - ‖w‖ ^ 2) _).ne',
    norm_hardyReproKernel hp0 w hw, one_pow]

/-! ### 4. Unconditional Multidimensional `\eqref{coef}` and Theorem 5.1 (`main.tex:426--437`) -/

/-- Unconditional finite-sum multidimensional Hardy-space coefficient inequality `\eqref{coef}`
(repaired with `‖f‖ ^ 2` on the right-hand side, `main.tex:428`). -/
theorem polydiscHardy_coeff_ineq {p : ℝ} (hp0 : 0 < p) (hp2 : p < 2) {d : ℕ}
    (f : PolydiscHardy p d) (F : Finset (Fin d → ℕ)) :
    ∑ α ∈ F, ‖polydiscTaylorCoeff f α‖ ^ 2 / (∏ i : Fin d, genBinom (2 / p) (α i)) ≤
      ‖f‖ ^ 2 :=
  polydiscHardy_coeff_ineq_of_oneDim hp0 hp2 (finset_hardy_coeff_ineq hp0 hp2) f F

/-- Summability of the weighted coefficient series in multidimensional `\eqref{coef}`. -/
theorem summable_polydiscHardy_coeff {p : ℝ} (hp0 : 0 < p) (hp2 : p < 2) {d : ℕ}
    (f : PolydiscHardy p d) :
    Summable (fun α : Fin d → ℕ ↦
      ‖polydiscTaylorCoeff f α‖ ^ 2 / (∏ i : Fin d, genBinom (2 / p) (α i))) :=
  summable_polydiscHardy_coeff_of_oneDim hp0 hp2 (finset_hardy_coeff_ineq hp0 hp2) f

/-- **Unconditional multidimensional Hardy coefficient inequality `\eqref{coef}`**
(`arXiv:2203.12349v1`, `main.tex:426--429`, with the squared right-hand side `‖f‖ ^ 2`):
for all `0 < p < 2`, `d : ℕ`, and `f : PolydiscHardy p d`,
`∑' α : Fin d → ℕ, ‖polydiscTaylorCoeff f α‖ ^ 2 / ∏ i, genBinom (2 / p) (α i) ≤ ‖f‖ ^ 2`. -/
theorem tsum_polydiscHardy_coeff_ineq {p : ℝ} (hp0 : 0 < p) (hp2 : p < 2) {d : ℕ}
    (f : PolydiscHardy p d) :
    ∑' α : Fin d → ℕ,
      ‖polydiscTaylorCoeff f α‖ ^ 2 / (∏ i : Fin d, genBinom (2 / p) (α i)) ≤
        ‖f‖ ^ 2 :=
  tsum_polydiscHardy_coeff_ineq_of_oneDim hp0 hp2 (finset_hardy_coeff_ineq hp0 hp2) f

/-- **Unconditional Theorem 5.1 (`arXiv:2203.12349v1`, `main.tex:432--437`)**:
for every Dirichlet polynomial `f(s) = ∑ n ∈ Icc 1 N, a n / n ^ s` and `0 < p < 2`,
`∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 / divisorCoeff (2 / p) n ≤
  dirichletHardyNorm p (dirichletPoly N a) ^ 2`. -/
theorem dirichletPoly_coeff_ineq {p : ℝ} (hp0 : 0 < p) (hp2 : p < 2) (N : ℕ) (a : ℕ → ℂ) :
    ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 / divisorCoeff (2 / p) n ≤
      dirichletHardyNorm p (dirichletPoly N a) ^ 2 :=
  dirichletPoly_coeff_ineq_of_oneDim hp0 hp2 (finset_hardy_coeff_ineq hp0 hp2) N a

/-! ### 5. Standing-Hypothesis Non-Vacuity Witnesses -/

/-- Standing-hypothesis non-vacuity witness for `PolydiscHardy p d` (`0 < p < 2`, `d : ℕ`):
there exists a unit-norm element `f : PolydiscHardy p d`, witnessing that the universal
quantifier refuted by `not_polydisc_coeff_le_norm_without_sq` ranges over a nonempty space. -/
theorem exists_polydiscHardy_unit {p : ℝ} (hp0 : 0 < p) (_hp2 : p < 2) (d : ℕ) :
    ∃ f : PolydiscHardy p d, ‖f‖ = 1 := by
  let _ : Fact (0 < p) := ⟨hp0⟩
  exact ⟨PolydiscHardy.monomial p d 0, PolydiscHardy.norm_monomial p d 0⟩

end Papers.arxiv_2203_12349

end


