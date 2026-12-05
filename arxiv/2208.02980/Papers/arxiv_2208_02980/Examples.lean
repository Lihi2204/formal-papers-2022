module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michio Seto, "A Fock space approach to the
   theory of strictly positive kernels", arXiv:2208.02980, https://arxiv.org/abs/2208.02980.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.CompletelyMonotone.Schoenberg
public import Papers.arxiv_2208_02980.StrictPositivity
public import Mathlib.GroupTheory.FreeGroup.Reduce
public import TauCeti.Analysis.Complex.Conformal.PseudoHyperbolic
public import TauCeti.Analysis.Fourier.Hardy.ReproducingKernel

/-!
# Examples of Strictly Positive Definite Kernels

Formalization of Section 4 of Michio Seto, *An unbounded approach to the theory of kernel
functions* (`arXiv:2208.02980v2`):

## Main declarations

- `Papers.«arxiv-2208.02980».isStrictlyPosDef_gaussian`,
  `Papers.«arxiv-2208.02980».isStrictlyPosDef_gaussian_complex`: Subsection 4.1, strict
  positive definiteness of the Gaussian kernel $\exp(-t \|x - y\|_{\mathcal{H}}^2)$ ($t > 0$) on
  any real or complex inner-product space.
- `Papers.«arxiv-2208.02980».isStrictlyPosDef_druryArveson`,
  `Papers.«arxiv-2208.02980».isStrictlyPosDef_druryArveson_conj`: Subsection 4.2, strict
  positive definiteness of `TauCeti.druryArvesonKernel` $(1 - \langle x, y \rangle)^{-1}$ and its
  conjugate $(1 - \langle y, x \rangle)^{-1}$ on the open unit ball $\mathbb{B}_{\mathcal{H}}$.
- `Papers.«arxiv-2208.02980».isConditionallyNegDef_pseudoHyperbolicExpr_sq`,
  `Papers.«arxiv-2208.02980».posSemidef_exp_neg_mul_pseudoHyperbolicExpr_sq`,
  `Papers.«arxiv-2208.02980».pseudoHyperbolicAuxKernel`,
  `Papers.«arxiv-2208.02980».pseudoHyperbolicAuxKernel_def`,
  `Papers.«arxiv-2208.02980».posSemidef_pseudoHyperbolicAuxKernel`,
  `Papers.«arxiv-2208.02980».isStrictlyPosDef_exp_neg_mul_pseudoHyperbolicExpr_sq`:
  Subsection 4.3, conditional negative definiteness of $d(\lambda, \mu)^2$, Schoenberg
  positive semidefiniteness and strict positive definiteness of $\exp(-t d(\lambda, \mu)^2)$
  ($t > 0$) for the pseudo-hyperbolic distance `TauCeti.pseudoHyperbolicExpr` on $\mathbb{D}$.
- `Papers.«arxiv-2208.02980».wordDist`, `Papers.«arxiv-2208.02980».wordDist_def`,
  `Papers.«arxiv-2208.02980».haagerupEmbedding`,
  `Papers.«arxiv-2208.02980».norm_sq_haagerupEmbedding_sub`,
  `Papers.«arxiv-2208.02980».posSemidef_exp_neg_mul_wordDist`,
  `Papers.«arxiv-2208.02980».isStrictlyPosDef_exp_neg_mul_wordDist`: Subsection 4.4,
  positive semidefiniteness (Haagerup) and strict positive definiteness of
  $\exp(-t |h^{-1} g|)$ ($t > 0$) for the word metric on a free group.
-/

public section

open scoped ComplexOrder ENNReal InnerProductSpace

namespace Papers.arxiv_2208_02980

/-! ### Subsection 4.1: Gaussian kernel -/

section GaussianKernel

/-- Subsection 4.1 (Seto): the Gaussian kernel $\exp(-t \|x - y\|_{\mathcal{H}}^2)$ is strictly
positive definite on any real inner-product space $\mathcal{H}$ for every $t > 0$. -/
theorem isStrictlyPosDef_gaussian
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {t : ℝ} (ht : 0 < t) :
    Matrix.IsStrictlyPosDef (fun x y : H => Real.exp (-t * ‖x - y‖ ^ 2)) :=
  isStrictlyPosDef_exp_neg_mul_norm_sq Function.injective_id ht

/-- Subsection 4.1 (Seto): the Gaussian kernel $\exp(-t \|x - y\|_{\mathcal{H}}^2)$ is strictly
positive definite on any complex inner-product space $\mathcal{H}$ for every $t > 0$. -/
theorem isStrictlyPosDef_gaussian_complex
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {t : ℝ} (ht : 0 < t) :
    Matrix.IsStrictlyPosDef (fun x y : H => Real.exp (-t * ‖x - y‖ ^ 2)) :=
  isStrictlyPosDef_exp_neg_mul_norm_sq_complex Function.injective_id ht

end GaussianKernel

/-! ### Subsection 4.2: Drury–Arveson kernel -/

section DruryArvesonKernel

/-- Subsection 4.2 (Seto, conjugate inner-product order): the kernel
$(1 - \langle y, x \rangle_{\mathcal{H}})^{-1}$ is strictly positive definite on the open unit
ball $\mathbb{B}_{\mathcal{H}}$ of any `RCLike`-inner-product space $\mathcal{H}$. -/
theorem isStrictlyPosDef_druryArveson_conj
    {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] :
    Matrix.IsStrictlyPosDef
      (fun x y : Metric.ball (0 : H) 1 => (1 - ⟪(y : H), (x : H)⟫_𝕜)⁻¹) := by
  let hk := posSemidef_inner_swap (𝕜 := 𝕜) (Subtype.val : Metric.ball (0 : H) 1 → H)
  let Hk := KernelRKHS hk
  let a : ℕ → ℝ := fun _ => 1
  have ha_pos : ∀ n : ℕ, 0 < a n := fun _ => zero_lt_one
  have ha_sum : ∀ x : Metric.ball (0 : H) 1,
      Summable (fun n => a n * (RCLike.re (RKHS.kernel (𝕜 := 𝕜) (V := 𝕜) Hk x x 1)) ^ n) := by
    intro x
    have hx : ‖(x : H)‖ < 1 := by
      simpa only [Metric.mem_ball, dist_zero_right] using x.property
    have hx_sq : ‖(x : H)‖ ^ 2 < 1 := by
      nlinarith [norm_nonneg (x : H)]
    have hre : RCLike.re (RKHS.kernel (𝕜 := 𝕜) (V := 𝕜) Hk x x 1) = ‖(x : H)‖ ^ 2 := by
      rw [kernel_kernelRKHS, inner_self_eq_norm_sq (𝕜 := 𝕜)]
    simp only [a, one_mul, hre]
    exact summable_geometric_of_lt_one (sq_nonneg _) hx_sq
  have hphi := isStrictlyPosDef_powerSeriesKernel_of_isFinitelySeparated Hk a ha_pos ha_sum
    (isFinitelySeparated_kernelRKHS_inner (𝕜 := 𝕜) Subtype.val_injective)
  have heq : (fun x y : Metric.ball (0 : H) 1 => (1 - ⟪(y : H), (x : H)⟫_𝕜)⁻¹) =
      fun x y =>
        TauCeti.powerSeriesKernel a (fun u v => RKHS.kernel (𝕜 := 𝕜) (V := 𝕜) Hk u v 1) x y := by
    ext x y
    rw [TauCeti.powerSeriesKernel_def, kernel_kernelRKHS]
    have hnorm : ‖⟪(y : H), (x : H)⟫_𝕜‖ < 1 := TauCeti.norm_inner_lt_one_of_mem_ball 𝕜 y x
    have hterm : ∀ n : ℕ, (a n : 𝕜) * ⟪(y : H), (x : H)⟫_𝕜 ^ n = ⟪(y : H), (x : H)⟫_𝕜 ^ n :=
      fun n => by simp [a]
    simp_rw [hterm]
    exact (tsum_geometric_of_norm_lt_one hnorm).symm
  rw [heq]
  exact hphi

/-- Subsection 4.2 (Seto): `TauCeti.druryArvesonKernel`
$(1 - \langle x, y \rangle_{\mathcal{H}})^{-1}$ is strictly positive definite on the open unit
ball $\mathbb{B}_{\mathcal{H}}$ of any `RCLike`-inner-product space $\mathcal{H}$. -/
theorem isStrictlyPosDef_druryArveson
    {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] :
    Matrix.IsStrictlyPosDef (TauCeti.druryArvesonKernel 𝕜 (E := H)) := by
  have heq : (TauCeti.druryArvesonKernel 𝕜 (E := H)) =
      fun x y : Metric.ball (0 : H) 1 => starRingEnd 𝕜 (1 - ⟪(y : H), (x : H)⟫_𝕜)⁻¹ := by
    ext x y
    rw [TauCeti.druryArvesonKernel_def, map_inv₀, map_sub, map_one, inner_conj_symm]
  rw [heq]
  exact (isStrictlyPosDef_druryArveson_conj (𝕜 := 𝕜) (H := H)).conj

end DruryArvesonKernel

/-! ### Subsection 4.3: Pseudo-hyperbolic distance on the open unit disk -/

section PseudoHyperbolicDistance

theorem one_sub_pseudoHyperbolicExpr_sq (w z : Metric.ball (0 : ℂ) 1) :
    1 - TauCeti.pseudoHyperbolicExpr (w : ℂ) (z : ℂ) ^ 2 =
      ‖⟪NormedSpace.normalize (TauCeti.HardySpace.reproducingKernel w),
        NormedSpace.normalize (TauCeti.HardySpace.reproducingKernel z)⟫_ℂ‖ ^ 2 := by
  have hw : ‖(w : ℂ)‖ < 1 := by
    simpa only [Metric.mem_ball, dist_zero_right] using w.property
  have hz : ‖(z : ℂ)‖ < 1 := by
    simpa only [Metric.mem_ball, dist_zero_right] using z.property
  have hw1 : 0 < 1 - ‖(w : ℂ)‖ ^ 2 := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hw
  have hz1 : 0 < 1 - ‖(z : ℂ)‖ ^ 2 := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hz
  have hden : 1 - starRingEnd ℂ (z : ℂ) * (w : ℂ) ≠ 0 :=
    TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball w.property z.property
  have hinner :
      ‖⟪NormedSpace.normalize (TauCeti.HardySpace.reproducingKernel w),
        NormedSpace.normalize (TauCeti.HardySpace.reproducingKernel z)⟫_ℂ‖ ^ 2 =
      (1 - ‖(w : ℂ)‖ ^ 2) * (1 - ‖(z : ℂ)‖ ^ 2) /
        ‖1 - starRingEnd ℂ (z : ℂ) * (w : ℂ)‖ ^ 2 := by
    rw [TauCeti.HardySpace.inner_normalize_reproducingKernel,
      TauCeti.HardySpace.diskFunction_normalize_reproducingKernel (w := z) hw]
    rw [norm_mul, norm_mul, norm_inv, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)]
    rw [mul_pow, mul_pow, inv_pow, Real.sq_sqrt hw1.le, Real.sq_sqrt hz1.le]
    ring
  rw [hinner, TauCeti.pseudoHyperbolicExpr_eq_norm_div_norm, div_pow]
  have hden_sq : ‖1 - starRingEnd ℂ (z : ℂ) * (w : ℂ)‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.mpr hden)
  rw [one_sub_div hden_sq]
  congr 1
  exact TauCeti.norm_sq_one_sub_conj_mul_sub_norm_sq_sub (w : ℂ) (z : ℂ)

/-- Subsection 4.3 (Seto): $\psi(\lambda, \mu) = d(\lambda, \mu)^2$ is conditionally negative
definite on the open unit disk $\mathbb{D}$. -/
theorem isConditionallyNegDef_pseudoHyperbolicExpr_sq :
    TauCeti.IsConditionallyNegDef
      (fun w z : Metric.ball (0 : ℂ) 1 => TauCeti.pseudoHyperbolicExpr (w : ℂ) (z : ℂ) ^ 2) := by
  let s : Metric.ball (0 : ℂ) 1 → TauCeti.HardySpace := fun u =>
    NormedSpace.normalize (TauCeti.HardySpace.reproducingKernel u)
  have h1 : Matrix.PosSemidef (fun u v => ⟪s v, s u⟫_ℂ) := posSemidef_inner_swap s
  have hker : Matrix.PosSemidef (fun u v => ((‖⟪s u, s v⟫_ℂ‖ ^ 2 : ℝ) : ℂ)) := by
    have heq : (fun u v => ((‖⟪s u, s v⟫_ℂ‖ ^ 2 : ℝ) : ℂ)) =
        fun u v => starRingEnd ℂ ⟪s v, s u⟫_ℂ * ⟪s v, s u⟫_ℂ := by
      ext u v
      rw [Complex.sq_norm, ← Complex.mul_conj, ← inner_conj_symm (s u) (s v),
        starRingEnd_self_apply]
    rw [heq]
    exact h1.conj.hadamard h1
  refine (TauCeti.isConditionallyNegDef_const_sub_re hker 1).congr fun w z => ?_
  dsimp only [s]
  rw [Complex.ofReal_re, ← one_sub_pseudoHyperbolicExpr_sq w z, sub_sub_cancel]

/-- Subsection 4.3 (Seto, Schoenberg's generator theorem): for any $t > 0$,
$\exp(-t d(\lambda, \mu)^2)$ is positive semidefinite on $\mathbb{D} \times \mathbb{D}$. -/
theorem posSemidef_exp_neg_mul_pseudoHyperbolicExpr_sq
    {t : ℝ} (ht : 0 < t) :
    Matrix.PosSemidef
      (fun w z : Metric.ball (0 : ℂ) 1 =>
        Real.exp (-t * TauCeti.pseudoHyperbolicExpr (w : ℂ) (z : ℂ) ^ 2)) := by
  have h := isConditionallyNegDef_pseudoHyperbolicExpr_sq.posSemidef_real_exp_of_nonneg ht.le
  have heq :
      (fun w z : Metric.ball (0 : ℂ) 1 =>
        Real.exp (-t * TauCeti.pseudoHyperbolicExpr (w : ℂ) (z : ℂ) ^ 2)) =
      fun w z : Metric.ball (0 : ℂ) 1 =>
        Real.exp (-(t * TauCeti.pseudoHyperbolicExpr (w : ℂ) (z : ℂ) ^ 2)) := by
    ext w z
    rw [neg_mul]
  rw [heq]
  exact h

/-- The auxiliary kernel $k(\lambda, \mu) = -d(\lambda, \mu)^2 + |\lambda|^2 + |\mu|^2$
(Equation `(1-1)` in Subsection 4.3 of Seto). -/
noncomputable def pseudoHyperbolicAuxKernel (w z : Metric.ball (0 : ℂ) 1) : ℂ :=
  ((-TauCeti.pseudoHyperbolicExpr (w : ℂ) (z : ℂ) ^ 2 +
    ‖(w : ℂ)‖ ^ 2 + ‖(z : ℂ)‖ ^ 2 : ℝ) : ℂ)

/-- Unfolding formula for `pseudoHyperbolicAuxKernel`. -/
theorem pseudoHyperbolicAuxKernel_def (w z : Metric.ball (0 : ℂ) 1) :
    pseudoHyperbolicAuxKernel w z =
      ((-TauCeti.pseudoHyperbolicExpr (w : ℂ) (z : ℂ) ^ 2 +
        ‖(w : ℂ)‖ ^ 2 + ‖(z : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
  rfl

/-- Subsection 4.3 (Seto): $k(\lambda, \mu) = -d(\lambda, \mu)^2 + |\lambda|^2 + |\mu|^2$ is a
positive-semidefinite kernel on $\mathbb{D} \times \mathbb{D}$. -/
theorem posSemidef_pseudoHyperbolicAuxKernel :
    Matrix.PosSemidef pseudoHyperbolicAuxKernel := by
  rw [TauCeti.posSemidef_iff_finite_sum.{_, _, 0}]
  refine ⟨fun w z => ?_, fun {ι} _ w' c' => ?_⟩
  · simp [pseudoHyperbolicAuxKernel, TauCeti.pseudoHyperbolicExpr_comm (w : ℂ) (z : ℂ),
      add_comm, add_left_comm]
  · let n := Fintype.card ι
    let e : Fin n ≃ ι := (Fintype.equivFin ι).symm
    let w : Fin n → Metric.ball (0 : ℂ) 1 := fun i => w' (e i)
    let c : Fin n → ℂ := fun i => c' (e i)
    let w₀ : Metric.ball (0 : ℂ) 1 := ⟨0, Metric.mem_ball_self zero_lt_one⟩
    let wExt : Fin (n + 1) → Metric.ball (0 : ℂ) 1 := Fin.cons w₀ w
    let cExt : Fin (n + 1) → ℂ := Fin.cons (-∑ j : Fin n, c j) c
    have hsum_c : ∑ i : Fin (n + 1), cExt i = 0 := by
      rw [Fin.sum_univ_succ]
      simp [cExt]
    let s : Metric.ball (0 : ℂ) 1 → TauCeti.HardySpace := fun u =>
      NormedSpace.normalize (TauCeti.HardySpace.reproducingKernel u)
    have hgram : 0 ≤ (∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
        starRingEnd ℂ (cExt i) * cExt j *
          ((‖⟪s (wExt i), s (wExt j)⟫_ℂ‖ ^ 2 : ℝ) : ℂ)).re := by
      have h1 : Matrix.PosSemidef (fun u v => ⟪s v, s u⟫_ℂ) := posSemidef_inner_swap s
      have hker : Matrix.PosSemidef (fun u v => ((‖⟪s u, s v⟫_ℂ‖ ^ 2 : ℝ) : ℂ)) := by
        have heq : (fun u v => ((‖⟪s u, s v⟫_ℂ‖ ^ 2 : ℝ) : ℂ)) =
            fun u v => starRingEnd ℂ ⟪s v, s u⟫_ℂ * ⟪s v, s u⟫_ℂ := by
          ext u v
          rw [Complex.sq_norm, ← Complex.mul_conj, ← inner_conj_symm (s u) (s v),
            starRingEnd_self_apply]
        rw [heq]
        exact h1.conj.hadamard h1
      have hnn := (TauCeti.posSemidef_iff_finite_sum.{_, _, 0}.mp hker).2 wExt cExt
      have hsum_eq :
          (∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
            starRingEnd ℂ (cExt i) * cExt j *
              ((‖⟪s (wExt i), s (wExt j)⟫_ℂ‖ ^ 2 : ℝ) : ℂ)) =
          ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
            star (cExt i) * ((‖⟪s (wExt i), s (wExt j)⟫_ℂ‖ ^ 2 : ℝ) : ℂ) * cExt j := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        simp only [RCLike.star_def]
        ring
      rw [hsum_eq]
      exact (Complex.nonneg_iff.mp hnn).1
    have hpsi_nonpos : (∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
        starRingEnd ℂ (cExt i) * cExt j *
          ((TauCeti.pseudoHyperbolicExpr (wExt i : ℂ) (wExt j : ℂ) ^ 2 : ℝ) : ℂ)).re ≤ 0 := by
      have hid : ∀ i j : Fin (n + 1),
          ((TauCeti.pseudoHyperbolicExpr (wExt i : ℂ) (wExt j : ℂ) ^ 2 : ℝ) : ℂ) =
            1 - ((‖⟪s (wExt i), s (wExt j)⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := fun i j => by
        have h1 := one_sub_pseudoHyperbolicExpr_sq (wExt i) (wExt j)
        have h2 : TauCeti.pseudoHyperbolicExpr (wExt i : ℂ) (wExt j : ℂ) ^ 2 =
            1 - ‖⟪s (wExt i), s (wExt j)⟫_ℂ‖ ^ 2 := by linarith
        rw [h2, Complex.ofReal_sub, Complex.ofReal_one]
      simp_rw [hid, mul_sub, mul_one, Finset.sum_sub_distrib, Complex.sub_re]
      have hzero : (∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
          starRingEnd ℂ (cExt i) * cExt j) = 0 := by
        simp_rw [← Finset.mul_sum, hsum_c, mul_zero, Finset.sum_const_zero]
      rw [hzero, Complex.zero_re]
      linarith
    have hw0_left : ∀ j : Fin n,
        ((TauCeti.pseudoHyperbolicExpr (w₀ : ℂ) (w j : ℂ) ^ 2 : ℝ) : ℂ) =
          ((‖(w j : ℂ)‖ ^ 2 : ℝ) : ℂ) := fun j => by
      simp [w₀, TauCeti.pseudoHyperbolicExpr_zero_left]
    have hw0_right : ∀ i : Fin n,
        ((TauCeti.pseudoHyperbolicExpr (w i : ℂ) (w₀ : ℂ) ^ 2 : ℝ) : ℂ) =
          ((‖(w i : ℂ)‖ ^ 2 : ℝ) : ℂ) := fun i => by
      simp [w₀, TauCeti.pseudoHyperbolicExpr_zero_right]
    have hw0_diag :
        ((TauCeti.pseudoHyperbolicExpr (w₀ : ℂ) (w₀ : ℂ) ^ 2 : ℝ) : ℂ) = 0 := by
      simp [w₀]
    have hexpand : ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
        starRingEnd ℂ (cExt i) * cExt j *
          ((TauCeti.pseudoHyperbolicExpr (wExt i : ℂ) (wExt j : ℂ) ^ 2 : ℝ) : ℂ) =
        -(∑ i : Fin n, ∑ j : Fin n,
          starRingEnd ℂ (c i) * c j * pseudoHyperbolicAuxKernel (w i) (w j)) := by
      rw [Fin.sum_univ_succ]
      simp_rw [Fin.sum_univ_succ]
      simp only [wExt, cExt, Fin.cons_zero, Fin.cons_succ, hw0_diag, hw0_left, hw0_right,
        mul_zero, zero_add, map_neg, map_sum, pseudoHyperbolicAuxKernel,
        Complex.ofReal_add, Complex.ofReal_neg, neg_mul, mul_neg,
        Finset.sum_mul, Finset.mul_sum, Finset.sum_neg_distrib]
      rw [Finset.sum_comm]
      simp only [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hexpand, Complex.neg_re] at hpsi_nonpos
    have hre : 0 ≤ (∑ i : Fin n, ∑ j : Fin n,
        starRingEnd ℂ (c i) * c j * pseudoHyperbolicAuxKernel (w i) (w j)).re := by linarith
    have hconj_S : starRingEnd ℂ (∑ i : Fin n, ∑ j : Fin n,
        starRingEnd ℂ (c i) * c j * pseudoHyperbolicAuxKernel (w i) (w j)) =
        ∑ i : Fin n, ∑ j : Fin n,
          starRingEnd ℂ (c i) * c j * pseudoHyperbolicAuxKernel (w i) (w j) := by
      simp only [map_sum, map_mul, starRingEnd_self_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hsym : starRingEnd ℂ (pseudoHyperbolicAuxKernel (w j) (w i)) =
          pseudoHyperbolicAuxKernel (w i) (w j) := by
        simp [pseudoHyperbolicAuxKernel, TauCeti.pseudoHyperbolicExpr_comm (w j : ℂ) (w i : ℂ),
          add_comm, add_left_comm]
      rw [hsym]
      ring
    have him : (∑ i : Fin n, ∑ j : Fin n,
        starRingEnd ℂ (c i) * c j * pseudoHyperbolicAuxKernel (w i) (w j)).im = 0 :=
      Complex.conj_eq_iff_im.mp hconj_S
    have hnonneg_fin : 0 ≤ ∑ i : Fin n, ∑ j : Fin n,
        starRingEnd ℂ (c i) * c j * pseudoHyperbolicAuxKernel (w i) (w j) :=
      Complex.nonneg_iff.mpr ⟨hre, him.symm⟩
    have hreindex : (∑ i : ι, ∑ j : ι,
        star (c' i) * pseudoHyperbolicAuxKernel (w' i) (w' j) * c' j) =
        ∑ i : Fin n, ∑ j : Fin n,
          starRingEnd ℂ (c i) * c j * pseudoHyperbolicAuxKernel (w i) (w j) := by
      have h1 : (∑ i : Fin n, ∑ j : Fin n,
          starRingEnd ℂ (c i) * c j * pseudoHyperbolicAuxKernel (w i) (w j)) =
          ∑ i : ι, ∑ j : ι,
            star (c' i) * pseudoHyperbolicAuxKernel (w' i) (w' j) * c' j := by
        refine Fintype.sum_equiv e _ _ fun i => ?_
        refine Fintype.sum_equiv e _ _ fun j => ?_
        simp only [w, c, RCLike.star_def]
        ring
      exact h1.symm
    rw [hreindex]
    exact hnonneg_fin

/-- Subsection 4.3 (Seto): for any $t > 0$, $\exp(-t d(\lambda, \mu)^2)$ is strictly positive
definite on $\mathbb{D} \times \mathbb{D}$, where $d$ is the pseudo-hyperbolic distance. -/
theorem isStrictlyPosDef_exp_neg_mul_pseudoHyperbolicExpr_sq
    {t : ℝ} (ht : 0 < t) :
    Matrix.IsStrictlyPosDef
      (fun w z : Metric.ball (0 : ℂ) 1 =>
        Real.exp (-t * TauCeti.pseudoHyperbolicExpr (w : ℂ) (z : ℂ) ^ 2)) := by
  let Hk := KernelRKHS posSemidef_pseudoHyperbolicAuxKernel
  let Φ : Metric.ball (0 : ℂ) 1 → Hk := fun w => RKHS.kerFun Hk w 1
  have hdist : ∀ w z : Metric.ball (0 : ℂ) 1,
      (1 / 2 : ℝ) * ‖Φ w - Φ z‖ ^ 2 = TauCeti.pseudoHyperbolicExpr (w : ℂ) (z : ℂ) ^ 2 := by
    intro w z
    have hnorm : ‖Φ w - Φ z‖ ^ 2 =
        ‖Φ w‖ ^ 2 - 2 * RCLike.re ⟪Φ w, Φ z⟫_ℂ + ‖Φ z‖ ^ 2 :=
      norm_sub_sq (𝕜 := ℂ) (Φ w) (Φ z)
    have hnw : ‖Φ w‖ ^ 2 = 2 * ‖(w : ℂ)‖ ^ 2 := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← rkhs_kernel_apply_one, kernel_kernelRKHS]
      simp [pseudoHyperbolicAuxKernel, sq]
      ring
    have hnz : ‖Φ z‖ ^ 2 = 2 * ‖(z : ℂ)‖ ^ 2 := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← rkhs_kernel_apply_one, kernel_kernelRKHS]
      simp [pseudoHyperbolicAuxKernel, sq]
      ring
    have hwz : RCLike.re ⟪Φ w, Φ z⟫_ℂ =
        -TauCeti.pseudoHyperbolicExpr (w : ℂ) (z : ℂ) ^ 2 + ‖(w : ℂ)‖ ^ 2 + ‖(z : ℂ)‖ ^ 2 := by
      dsimp only [Φ]
      rw [RKHS.kerFun_inner, kerFun_kernelRKHS_apply]
      simp [pseudoHyperbolicAuxKernel, sq]
    rw [hnorm, hnw, hnz, hwz]
    ring
  have hΦ_inj : Function.Injective Φ := by
    intro w z hΦeq
    have hd0 : TauCeti.pseudoHyperbolicExpr (w : ℂ) (z : ℂ) ^ 2 = 0 := by
      rw [← hdist w z, hΦeq, sub_self, norm_zero]
      ring
    have hd_eq0 : TauCeti.pseudoHyperbolicExpr (w : ℂ) (z : ℂ) = 0 := sq_eq_zero_iff.mp hd0
    exact Subtype.ext
      ((TauCeti.pseudoHyperbolicExpr_eq_zero_iff_of_mem_ball w.property z.property).mp hd_eq0)
  have hthm := isStrictlyPosDef_exp_neg_mul_norm_sq_complex hΦ_inj (half_pos ht)
  have heq : (fun w z : Metric.ball (0 : ℂ) 1 =>
        Real.exp (-t * TauCeti.pseudoHyperbolicExpr (w : ℂ) (z : ℂ) ^ 2)) =
      fun w z : Metric.ball (0 : ℂ) 1 => Real.exp (-(t / 2) * ‖Φ w - Φ z‖ ^ 2) := by
    ext w z
    congr 1
    rw [← hdist w z]
    ring
  rw [heq]
  exact hthm

end PseudoHyperbolicDistance

/-! ### Subsection 4.4: Word metric on a free group -/

section WordMetric

variable {α : Type*} [DecidableEq α]

/-- The left-invariant word metric $d(g, h) = |h^{-1} g|$ on a free group `FreeGroup α`. -/
def wordDist (g h : FreeGroup α) : ℝ :=
  (FreeGroup.norm (h⁻¹ * g) : ℝ)

/-- Unfolding formula for `wordDist`. -/
theorem wordDist_def (g h : FreeGroup α) :
    wordDist g h = (FreeGroup.norm (h⁻¹ * g) : ℝ) := by
  rfl

/-- Oriented edge-path sum in $\ell^2(G \times \alpha, \mathbb{R})$ starting at `p` along a word
`w`, realizing Haagerup's isometric embedding into $\mathcal{H}_\Lambda$ (Lemma 1.2 in [H]). -/
noncomputable def haagerupWalk (p : FreeGroup α) :
    List (α × Bool) → lp (fun _ : FreeGroup α × α => ℝ) 2
  | [] => 0
  | (a, true) :: rest =>
      lp.single (2 : ℝ≥0∞) (p, a) (1 : ℝ) + haagerupWalk (p * FreeGroup.of a) rest
  | (a, false) :: rest =>
      -lp.single (2 : ℝ≥0∞) (p * (FreeGroup.of a)⁻¹, a) (1 : ℝ) +
        haagerupWalk (p * (FreeGroup.of a)⁻¹) rest

/-- Haagerup's embedding $\Phi : G \to \mathcal{H}_\Lambda$ sending $g \in G$ to the sum of
oriented edge basis vectors along its reduced word. -/
noncomputable def haagerupEmbedding (g : FreeGroup α) :
    lp (fun _ : FreeGroup α × α => ℝ) 2 :=
  haagerupWalk 1 g.toWord

theorem haagerupWalk_append (p : FreeGroup α) (w₁ w₂ : List (α × Bool)) :
    haagerupWalk p (w₁ ++ w₂) =
      haagerupWalk p w₁ + haagerupWalk (p * FreeGroup.mk w₁) w₂ := by
  induction w₁ generalizing p with
  | nil =>
      change haagerupWalk p w₂ = 0 + haagerupWalk (p * 1) w₂
      rw [zero_add, mul_one]
  | cons s rest ih =>
      rcases s with ⟨a, _ | _⟩
      · simp only [List.cons_append, haagerupWalk]
        have hmk : FreeGroup.mk ((a, false) :: rest) =
            (FreeGroup.of a)⁻¹ * FreeGroup.mk rest := by
          rw [← List.singleton_append, ← FreeGroup.mul_mk]
          rfl
        rw [ih (p * (FreeGroup.of a)⁻¹), hmk, mul_assoc, add_assoc]
      · simp only [List.cons_append, haagerupWalk]
        have hmk : FreeGroup.mk ((a, true) :: rest) =
            FreeGroup.of a * FreeGroup.mk rest := by
          rw [← List.singleton_append, ← FreeGroup.mul_mk]
          rfl
        rw [ih (p * FreeGroup.of a), hmk, mul_assoc, add_assoc]

theorem haagerupWalk_reduce (p : FreeGroup α) (w : List (α × Bool)) :
    haagerupWalk p (FreeGroup.reduce w) = haagerupWalk p w := by
  have hred : ∀ {w₁ w₂ : List (α × Bool)}, FreeGroup.Red w₁ w₂ →
      haagerupWalk p w₁ = haagerupWalk p w₂ := by
    intro w₁ w₂ h
    induction h with
    | refl => rfl
    | tail _ hstep ih =>
        rw [ih]
        rcases hstep with @⟨L₁, L₂, a, b⟩
        rw [haagerupWalk_append, haagerupWalk_append]
        congr 1
        set q := p * FreeGroup.mk L₁
        cases b
        · simp [haagerupWalk, add_comm]
        · simp [haagerupWalk, add_comm]
  exact (hred FreeGroup.reduce.red).symm

theorem haagerupWalk_shift (q p : FreeGroup α) (w : List (α × Bool))
    (g : FreeGroup α) (a : α) :
    haagerupWalk (q * p) w (g, a) = haagerupWalk p w (q⁻¹ * g, a) := by
  induction w generalizing p with
  | nil => simp [haagerupWalk]
  | cons s rest ih =>
      rcases s with ⟨b, _ | _⟩
      · simp only [haagerupWalk, lp.coeFn_add, lp.coeFn_neg, Pi.add_apply, Pi.neg_apply,
          lp.single_apply, mul_assoc, ih]
        have hkey : ((q * (p * (FreeGroup.of b)⁻¹), b) = (g, a)) ↔
            ((p * (FreeGroup.of b)⁻¹, b) = (q⁻¹ * g, a)) := by
          simp only [Prod.mk.injEq, and_congr_left_iff]
          intro _
          exact ⟨fun h => by rw [← h, inv_mul_cancel_left],
            fun h => by rw [h, mul_inv_cancel_left]⟩
        by_cases h : (p * (FreeGroup.of b)⁻¹, b) = (q⁻¹ * g, a)
        · have h' := hkey.mpr h
          rw [h, h', Pi.single_eq_same, Pi.single_eq_same]
        · have h' := mt hkey.mp h
          rw [Pi.single_eq_of_ne (Ne.symm h), Pi.single_eq_of_ne (Ne.symm h')]
      · simp only [haagerupWalk, lp.coeFn_add, Pi.add_apply, lp.single_apply, mul_assoc, ih]
        have hkey : ((q * p, b) = (g, a)) ↔ ((p, b) = (q⁻¹ * g, a)) := by
          simp only [Prod.mk.injEq, and_congr_left_iff]
          intro _
          exact ⟨fun h => by rw [← h, inv_mul_cancel_left],
            fun h => by rw [h, mul_inv_cancel_left]⟩
        by_cases h : (p, b) = (q⁻¹ * g, a)
        · have h' := hkey.mpr h
          rw [h, h', Pi.single_eq_same, Pi.single_eq_same]
        · have h' := mt hkey.mp h
          rw [Pi.single_eq_of_ne (Ne.symm h), Pi.single_eq_of_ne (Ne.symm h')]

theorem haagerupWalk_invRev (u : List (α × Bool)) :
    haagerupWalk (FreeGroup.mk u) (FreeGroup.invRev u) = -haagerupWalk 1 u := by
  induction u with
  | nil => simp [haagerupWalk]
  | cons s rest ih =>
      rcases s with ⟨a, _ | _⟩
      · have hmk : FreeGroup.mk ((a, false) :: rest) =
            (FreeGroup.of a)⁻¹ * FreeGroup.mk rest := by
          rw [← List.singleton_append, ← FreeGroup.mul_mk]
          rfl
        have hinv : FreeGroup.invRev ((a, false) :: rest) =
            FreeGroup.invRev rest ++ [(a, true)] := by
          simp [FreeGroup.invRev]
        rw [hmk, hinv, haagerupWalk_append]
        have hprod : (FreeGroup.of a)⁻¹ * FreeGroup.mk rest *
            FreeGroup.mk (FreeGroup.invRev rest) = (FreeGroup.of a)⁻¹ := by
          rw [mul_assoc, ← FreeGroup.inv_mk, mul_inv_cancel, mul_one]
        rw [hprod]
        ext ⟨g, b⟩
        simp only [haagerupWalk, lp.coeFn_add, lp.coeFn_neg, Pi.add_apply,
          Pi.neg_apply, add_zero, one_mul]
        rw [haagerupWalk_shift (FreeGroup.of a)⁻¹ (FreeGroup.mk rest) (FreeGroup.invRev rest) g b,
          ih, lp.coeFn_neg, Pi.neg_apply]
        conv_rhs => rw [← mul_one (FreeGroup.of a)⁻¹]
        rw [haagerupWalk_shift (FreeGroup.of a)⁻¹ 1 rest g b, mul_one]
        ring
      · have hmk : FreeGroup.mk ((a, true) :: rest) =
            FreeGroup.of a * FreeGroup.mk rest := by
          rw [← List.singleton_append, ← FreeGroup.mul_mk]
          rfl
        have hinv : FreeGroup.invRev ((a, true) :: rest) =
            FreeGroup.invRev rest ++ [(a, false)] := by
          simp [FreeGroup.invRev]
        rw [hmk, hinv, haagerupWalk_append]
        have hprod : FreeGroup.of a * FreeGroup.mk rest *
            FreeGroup.mk (FreeGroup.invRev rest) = FreeGroup.of a := by
          rw [mul_assoc, ← FreeGroup.inv_mk, mul_inv_cancel, mul_one]
        rw [hprod]
        ext ⟨g, b⟩
        simp only [haagerupWalk, lp.coeFn_add, lp.coeFn_neg, Pi.add_apply,
          Pi.neg_apply, add_zero, one_mul, mul_inv_cancel]
        rw [haagerupWalk_shift (FreeGroup.of a) (FreeGroup.mk rest) (FreeGroup.invRev rest) g b,
          ih, lp.coeFn_neg, Pi.neg_apply]
        conv_rhs => rw [← mul_one (FreeGroup.of a)]
        rw [haagerupWalk_shift (FreeGroup.of a) 1 rest g b]
        ring

omit [DecidableEq α] in
private theorem isReduced_prefix {L₁ L₂ : List (α × Bool)}
    (h : FreeGroup.IsReduced (L₁ ++ L₂)) : FreeGroup.IsReduced L₁ := by
  unfold FreeGroup.IsReduced at h ⊢
  exact (List.isChain_append.mp h).1

private theorem haagerupWalk_apply_eq_zero_of_isReduced_append
    (p : FreeGroup α) (a : α) (b : Bool) (pre rest : List (α × Bool))
    (hred : FreeGroup.IsReduced (((a, b) :: pre) ++ rest)) :
    haagerupWalk (p * FreeGroup.mk ((a, b) :: pre)) rest
      (if b then p else p * (FreeGroup.of a)⁻¹, a) = 0 := by
  induction rest generalizing pre with
  | nil => simp [haagerupWalk]
  | cons s tl ih =>
      rcases s with ⟨a', b'⟩
      let w_pre := (a, b) :: pre
      let q := p * FreeGroup.mk w_pre
      have hred_prefix : FreeGroup.IsReduced (w_pre ++ [(a', b')]) := by
        have h1 : FreeGroup.IsReduced ((w_pre ++ [(a', b')]) ++ tl) := by
          simpa [w_pre, List.append_assoc] using hred
        exact isReduced_prefix h1
      have h_ne_step : (if b' then q else q * (FreeGroup.of a')⁻¹, a') ≠
          (if b then p else p * (FreeGroup.of a)⁻¹, a) := by
        intro heq
        have ha_eq : a' = a := (Prod.mk.inj heq).2
        subst ha_eq
        have hp_eq := (Prod.mk.inj heq).1
        cases b <;> cases b' <;> simp only [Bool.false_eq_true, ↓reduceIte, q] at hp_eq
        · have h1 : p * FreeGroup.mk w_pre = p * 1 := by
            simpa [mul_assoc] using (mul_right_cancel hp_eq)
          have hmk1 : FreeGroup.mk w_pre = 1 := mul_left_cancel h1
          have hlen := congrArg List.length (isReduced_prefix hred_prefix).reduce_eq
          rw [← FreeGroup.toWord_mk, hmk1] at hlen
          simp [w_pre] at hlen
        · have h1 : p * FreeGroup.mk w_pre = p * (FreeGroup.of a')⁻¹ := by
            simpa [mul_assoc] using hp_eq
          have hmk_eq : FreeGroup.mk w_pre = (FreeGroup.of a')⁻¹ := mul_left_cancel h1
          have hw_eq : w_pre = [(a', false)] := by
            rw [← (isReduced_prefix hred_prefix).reduce_eq, ← FreeGroup.toWord_mk, hmk_eq,
              FreeGroup.toWord_inv, FreeGroup.toWord_of]
            rfl
          simp [hw_eq, FreeGroup.IsReduced] at hred_prefix
        · have h1 : p * FreeGroup.mk w_pre = p * FreeGroup.of a' := by
            simpa [mul_assoc] using congrArg (· * FreeGroup.of a') hp_eq
          have hmk_eq : FreeGroup.mk w_pre = FreeGroup.of a' := mul_left_cancel h1
          have hw_eq : w_pre = [(a', true)] := by
            rw [← (isReduced_prefix hred_prefix).reduce_eq, ← FreeGroup.toWord_mk, hmk_eq,
              FreeGroup.toWord_of]
          simp [hw_eq, FreeGroup.IsReduced] at hred_prefix
        · have h1 : p * FreeGroup.mk w_pre = p * 1 := by
            simpa [mul_assoc] using hp_eq
          have hmk1 : FreeGroup.mk w_pre = 1 := mul_left_cancel h1
          have hlen := congrArg List.length (isReduced_prefix hred_prefix).reduce_eq
          rw [← FreeGroup.toWord_mk, hmk1] at hlen
          simp [w_pre] at hlen
      have hnext : q * (if b' then FreeGroup.of a' else (FreeGroup.of a')⁻¹) =
          p * FreeGroup.mk ((a, b) :: (pre ++ [(a', b')])) := by
        dsimp only [q, w_pre]
        rw [mul_assoc, ← List.cons_append, ← FreeGroup.mul_mk]
        congr 1
        cases b' <;> rfl
      have hred_next : FreeGroup.IsReduced (((a, b) :: (pre ++ [(a', b')])) ++ tl) := by
        simpa [List.cons_append, List.append_assoc] using hred
      cases b'
      · have hne : (if b then p else p * (FreeGroup.of a)⁻¹, a) ≠
            (p * FreeGroup.mk ((a, b) :: pre) * (FreeGroup.of a')⁻¹, a') := by
          simpa [q, w_pre] using h_ne_step.symm
        simp only [haagerupWalk, lp.coeFn_add, lp.coeFn_neg, Pi.add_apply, Pi.neg_apply,
          lp.single_apply, Pi.single_eq_of_ne hne, neg_zero, zero_add]
        have hih := ih (pre ++ [(a', false)]) hred_next
        rw [← hnext] at hih
        simpa [q, w_pre] using hih
      · have hne : (if b then p else p * (FreeGroup.of a)⁻¹, a) ≠
            (p * FreeGroup.mk ((a, b) :: pre), a') := by
          simpa [q, w_pre] using h_ne_step.symm
        simp only [haagerupWalk, lp.coeFn_add, Pi.add_apply, lp.single_apply,
          Pi.single_eq_of_ne hne, zero_add]
        have hih := ih (pre ++ [(a', true)]) hred_next
        rw [← hnext] at hih
        simpa [q, w_pre] using hih

private theorem norm_sq_haagerupWalk_of_isReduced
    (p : FreeGroup α) (w : List (α × Bool)) (hred : FreeGroup.IsReduced w) :
    ‖haagerupWalk p w‖ ^ 2 = (w.length : ℝ) := by
  induction w generalizing p with
  | nil => simp [haagerupWalk]
  | cons s rest ih =>
      rcases s with ⟨a, b⟩
      let q := p * if b then FreeGroup.of a else (FreeGroup.of a)⁻¹
      let e : FreeGroup α × α := (if b then p else p * (FreeGroup.of a)⁻¹, a)
      let v : lp (fun _ : FreeGroup α × α => ℝ) 2 :=
        if b then lp.single (2 : ℝ≥0∞) (p, a) (1 : ℝ)
        else -lp.single (2 : ℝ≥0∞) (p * (FreeGroup.of a)⁻¹, a) (1 : ℝ)
      have hwalk : haagerupWalk p ((a, b) :: rest) = v + haagerupWalk q rest := by
        cases b <;> rfl
      have horth : ⟪v, haagerupWalk q rest⟫_ℝ = 0 := by
        have hzero : haagerupWalk q rest e = 0 := by
          have h0 := haagerupWalk_apply_eq_zero_of_isReduced_append p a b [] rest hred
          have hmk : FreeGroup.mk [(a, b)] =
              if b then FreeGroup.of a else (FreeGroup.of a)⁻¹ := by
            cases b <;> rfl
          simpa [q, e, hmk] using h0
        cases b
        · have hzero' : haagerupWalk q rest (p * (FreeGroup.of a)⁻¹, a) = 0 := hzero
          simp only [v, Bool.false_eq_true, ↓reduceIte, inner_neg_left, lp.inner_single_left,
            hzero', inner_zero_right, neg_zero]
        · have hzero' : haagerupWalk q rest (p, a) = 0 := hzero
          simp only [v, ↓reduceIte, lp.inner_single_left, hzero', inner_zero_right]
      have hv_norm : ‖v‖ ^ 2 = 1 := by
        cases b <;> simp [v, lp.norm_single]
      have hred_rest : FreeGroup.IsReduced rest := by
        simpa [FreeGroup.IsReduced] using hred.tail
      rw [hwalk, norm_add_sq_real, horth, hv_norm, ih q hred_rest]
      simp
      ring

/-- Haagerup's isometric identity (Lemma 1.2 in [H]):
$\|\Phi(g) - \Phi(h)\|_{\mathcal{H}_\Lambda}^2 = d(g, h) = |h^{-1} g|$. -/
theorem norm_sq_haagerupEmbedding_sub (g h : FreeGroup α) :
    ‖haagerupEmbedding g - haagerupEmbedding h‖ ^ 2 = wordDist g h := by
  have hshift : haagerupEmbedding g - haagerupEmbedding h =
      haagerupWalk h (h⁻¹ * g).toWord := by
    have h1 : haagerupEmbedding g = haagerupWalk 1 (h.toWord ++ (h⁻¹ * g).toWord) := by
      unfold haagerupEmbedding
      rw [← haagerupWalk_reduce 1 (h.toWord ++ (h⁻¹ * g).toWord)]
      congr 1
      rw [← FreeGroup.toWord_mk, ← FreeGroup.mul_mk, FreeGroup.mk_toWord, FreeGroup.mk_toWord,
        mul_inv_cancel_left]
    rw [h1, haagerupWalk_append, FreeGroup.mk_toWord]
    change haagerupWalk 1 h.toWord + haagerupWalk (1 * h) (h⁻¹ * g).toWord -
      haagerupWalk 1 h.toWord = haagerupWalk h (h⁻¹ * g).toWord
    rw [add_sub_cancel_left, one_mul]
  rw [hshift, norm_sq_haagerupWalk_of_isReduced h _ FreeGroup.isReduced_toWord]
  rfl

/-- Haagerup's embedding $\Phi : G \to \mathcal{H}_\Lambda$ is injective on `FreeGroup α`. -/
theorem haagerupEmbedding_injective :
    Function.Injective (haagerupEmbedding (α := α)) := by
  intro g h hgh
  have hd0 : wordDist g h = 0 := by
    rw [← norm_sq_haagerupEmbedding_sub, hgh, sub_self, norm_zero]
    ring
  have hnorm0 : FreeGroup.norm (h⁻¹ * g) = 0 := Nat.cast_eq_zero.mp hd0
  have hw0 : (h⁻¹ * g).toWord = [] := List.length_eq_zero_iff.mp hnorm0
  have h1 : h⁻¹ * g = 1 := by
    rw [← FreeGroup.mk_toWord (x := h⁻¹ * g), hw0]
    rfl
  exact (inv_mul_eq_one.mp h1).symm

/-- Subsection 4.4 (Seto): for any $t > 0$, $\exp(-t d(g, h))$ is strictly positive definite on
`FreeGroup α`, where $d(g, h) = |h^{-1} g|$ is the left-invariant word metric. -/
theorem isStrictlyPosDef_exp_neg_mul_wordDist
    {t : ℝ} (ht : 0 < t) :
    Matrix.IsStrictlyPosDef (fun g h : FreeGroup α => Real.exp (-t * wordDist g h)) := by
  have hthm := isStrictlyPosDef_exp_neg_mul_norm_sq
    (haagerupEmbedding_injective (α := α)) ht
  have heq : (fun g h : FreeGroup α => Real.exp (-t * wordDist g h)) =
      fun x y : FreeGroup α => Real.exp (-t * ‖haagerupEmbedding x - haagerupEmbedding y‖ ^ 2) := by
    ext g h
    rw [norm_sq_haagerupEmbedding_sub]
  rw [heq]
  exact hthm

/-- Subsection 4.4 (Seto, citing Haagerup): for any $t > 0$, $\exp(-t d(g, h))$ is positive
semidefinite on `FreeGroup α`, where $d(g, h) = |h^{-1} g|$ is the left-invariant word metric. -/
theorem posSemidef_exp_neg_mul_wordDist
    {t : ℝ} (ht : 0 < t) :
    Matrix.PosSemidef (fun g h : FreeGroup α => Real.exp (-t * wordDist g h)) :=
  (isStrictlyPosDef_exp_neg_mul_wordDist ht).posSemidef

end WordMetric

end Papers.arxiv_2208_02980
