module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minoru Wakimoto, "Mock theta functions and
   indefinite modular forms II", arXiv:2210.02280, https://arxiv.org/abs/2210.02280. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Complex.UpperHalfPlane.FunctionsBoundedAtInfty
public import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
public import Mathlib.NumberTheory.Modular

import Mathlib.Analysis.Complex.AbsMax
import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices

/-!
# Unitary Weight-Zero Vector-Valued Modular Vanishing

This module establishes under standard Lean axioms the weight-zero vector-valued modular
vanishing theorem used in Section 11 of Minoru Wakimoto, *Mock theta functions and indefinite
modular forms II* (`arXiv:2210.02280v1`).

Given a finite tuple of holomorphic functions $d_0, \dots, d_{n-1} : \mathbb{H} \to \mathbb{C}$
and positive weights $w_0, \dots, w_{n-1} > 0$ such that the weighted squared norm
$\Phi(\tau) = \sum_i w_i |d_i(\tau)|^2$ is invariant under the generators $T$ and $S$ of
$\mathrm{SL}(2, \mathbb{Z})$ and every component $d_i(\tau) \to 0$ as
$\mathrm{Im}(\tau) \to +\infty$, all components vanish identically on $\mathbb{H}$. The proof
combines reduction to a compact truncated fundamental domain for $\mathrm{SL}(2, \mathbb{Z})$ with
the Cauchy--Schwarz inequality and the complex maximum modulus principle applied to the linear
combination $H(z) = \sum_i w_i \overline{d_i(\tau_0)} d_i(z)$ at a global maximizer $\tau_0$.

We then specialize this vanishing principle to the explicit $4 \times 4$ $S$-transformation matrix
`wakimotoM1MatrixS` with invariant positive weights `wakimotoM1Weights` $= (1, 2, 2, 1)$, proving
pair uniqueness for two holomorphic $4$-tuples sharing unitary $T$-multipliers, the
`wakimotoM1MatrixS` $S$-transformation law, and identical polar parts at $i\infty$, together with
sharpness witnesses demonstrating that neither cusp decay at $i\infty$ nor strict positivity of all
weights can be omitted.

## Main declarations

- `eq_zero_of_sl2z_weighted_norm_invariant_tendsto_zero`: vanishing of holomorphic tuples with
  $\mathrm{SL}(2, \mathbb{Z})$-invariant positive weighted norm tending to $0$ at $i\infty$.
- `wakimotoM1MatrixS`, `wakimotoM1Weights`: the $4 \times 4$ $S$-transformation matrix and its
  positive invariant weight tuple $(1, 2, 2, 1)$.
- `sum_wakimotoM1MatrixS_zero`, `sum_wakimotoM1MatrixS_one`, `sum_wakimotoM1MatrixS_two`,
  `sum_wakimotoM1MatrixS_three`, `wakimotoM1MatrixS_mul_self`, `sum_wakimotoM1Weights_norm_sq`:
  row expansions, involutivity, and weighted $\ell^2$-isometry of `wakimotoM1MatrixS`.
- `eq_zero_of_wakimotoM1_tendsto_zero`, `eq_of_wakimotoM1_pair`: vanishing and pair uniqueness for
  holomorphic $4$-tuples under `wakimotoM1MatrixS`.
- `exists_sl2z_weighted_norm_invariant_ne_zero`, `exists_wakimotoM1_invariant_ne_zero`,
  `exists_nonneg_weights_sl2z_invariant_ne_zero`: sharpness witnesses for cusp decay and strict
  weight positivity.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2210.02280v1`):
- Section 11, Lemma 11.1 (`\label{m1:lemma:2022-1002a}`, lines 5765--5825) and Lemma 11.2
  (`\label{m1:lemma:2022-1002b}`, lines 5890--5937): `wakimotoM1MatrixS`, `wakimotoM1Weights`,
  `sum_wakimotoM1Weights_norm_sq`.
- Section 11, proof of Proposition 11.1 (`\label{m1:prop:2022-1002a}`, lines 5989--6015), invoking
  Lemma 4.8 of M. Wakimoto, *Infinite-Dimensional Lie Algebras*, Translations of Mathematical
  Monographs, Vol. 195, American Mathematical Society, 2001 (`\cite{W2001}`):
  `eq_zero_of_sl2z_weighted_norm_invariant_tendsto_zero`, `eq_zero_of_wakimotoM1_tendsto_zero`,
  `eq_of_wakimotoM1_pair`.

## Formalization Notes

None.
-/

public section

open Filter Matrix
open scoped ComplexConjugate Manifold MatrixGroups Modular Topology UpperHalfPlane

namespace Papers.arxiv_2210_02280

/-! ### General weighted-norm `SL(2, ℤ)` vanishing theorem -/

private lemma continuous_of_mdiff {f : ℍ → ℂ} (hf : MDiff f) : Continuous f := by
  have heq : f = (f ∘ UpperHalfPlane.ofComplex) ∘ UpperHalfPlane.coe := by ext τ; simp
  rw [heq]
  exact (UpperHalfPlane.mdifferentiable_iff.mp hf).continuousOn.comp_continuous
    UpperHalfPlane.continuous_coe fun τ ↦ τ.coe_im_pos

private lemma sl2z_weighted_norm_invariant {n : ℕ} (w : Fin n → ℝ) (d : Fin n → ℍ → ℂ)
    (hT : ∀ τ : ℍ, ∑ i, w i * ‖d i (ModularGroup.T • τ)‖ ^ 2 = ∑ i, w i * ‖d i τ‖ ^ 2)
    (hS : ∀ τ : ℍ, ∑ i, w i * ‖d i (ModularGroup.S • τ)‖ ^ 2 = ∑ i, w i * ‖d i τ‖ ^ 2)
    (γ : SL(2, ℤ)) (τ : ℍ) :
    ∑ i, w i * ‖d i (γ • τ)‖ ^ 2 = ∑ i, w i * ‖d i τ‖ ^ 2 := by
  let Φ : ℍ → ℝ := fun z ↦ ∑ i, w i * ‖d i z‖ ^ 2
  change Φ (γ • τ) = Φ τ
  have hmem : γ ∈ Subgroup.closure {ModularGroup.S, ModularGroup.T} := by
    rw [SpecialLinearGroup.SL2Z_generators]; trivial
  revert τ
  refine Subgroup.closure_induction (p := fun g _ ↦ ∀ τ : ℍ, Φ (g • τ) = Φ τ) ?_
    (fun _ ↦ by simp) (fun _ _ _ _ hx hy τ ↦ by rw [mul_smul, hx, hy])
    (fun x _ hx τ ↦ by simpa [smul_inv_smul] using (hx (x⁻¹ • τ)).symm) hmem
  intro g hg τ
  rcases Set.mem_insert_iff.mp hg with rfl | hgT
  · exact hS τ
  · rw [Set.mem_singleton_iff.mp hgT]; exact hT τ

private lemma tendsto_weighted_norm_atImInfty {n : ℕ} (w : Fin n → ℝ) {d : Fin n → ℍ → ℂ}
    (hcusp : ∀ i, Filter.Tendsto (d i) UpperHalfPlane.atImInfty (nhds 0)) :
    Filter.Tendsto (fun τ ↦ ∑ i, w i * ‖d i τ‖ ^ 2) UpperHalfPlane.atImInfty (nhds 0) := by
  simpa using tendsto_finsetSum (a := fun _ ↦ (0 : ℝ)) Finset.univ fun i _ ↦ by
    simpa using tendsto_const_nhds.mul ((hcusp i).norm.pow 2)

private lemma exists_global_max_weighted_norm {n : ℕ} {w : Fin n → ℝ} (hw : ∀ i, 0 < w i)
    {d : Fin n → ℍ → ℂ} (hd : ∀ i, MDiff (d i))
    (hinv : ∀ (γ : SL(2, ℤ)) (τ : ℍ), ∑ i, w i * ‖d i (γ • τ)‖ ^ 2 = ∑ i, w i * ‖d i τ‖ ^ 2)
    (hcusp : ∀ i, Filter.Tendsto (d i) UpperHalfPlane.atImInfty (nhds 0))
    {i₀ : Fin n} {τ₁ : ℍ} (hne : d i₀ τ₁ ≠ 0) :
    ∃ τ₀ : ℍ, 0 < (∑ i, w i * ‖d i τ₀‖ ^ 2) ∧
      ∀ τ : ℍ, (∑ i, w i * ‖d i τ‖ ^ 2) ≤ ∑ i, w i * ‖d i τ₀‖ ^ 2 := by
  let Φ : ℍ → ℝ := fun τ ↦ ∑ i, w i * ‖d i τ‖ ^ 2
  have hinvΦ : ∀ (γ : SL(2, ℤ)) (τ : ℍ), Φ (γ • τ) = Φ τ := hinv
  have hΦ₁ : 0 < Φ τ₁ := by
    dsimp only [Φ]
    exact (mul_pos (hw i₀) (pow_pos (norm_pos_iff.mpr hne) 2)).trans_le
      (Finset.single_le_sum (f := fun i ↦ w i * ‖d i τ₁‖ ^ 2)
        (fun i _ ↦ mul_nonneg (hw i).le (sq_nonneg _)) (Finset.mem_univ i₀))
  obtain ⟨Y, hY⟩ := (UpperHalfPlane.atImInfty_mem _).mp
    (tendsto_weighted_norm_atImInfty w hcusp (Iio_mem_nhds (half_pos hΦ₁)))
  obtain ⟨γ₁, hγ₁⟩ := ModularGroup.exists_smul_mem_fd τ₁
  have hγ₁K : γ₁ • τ₁ ∈ ModularGroup.truncatedFundamentalDomain Y :=
    ⟨hγ₁, le_of_not_gt fun hgt ↦ by
      linarith [show Φ (γ₁ • τ₁) < Φ τ₁ / 2 from hY (γ₁ • τ₁) hgt.le, hinvΦ γ₁ τ₁]⟩
  have hΦ_cont : Continuous Φ :=
    continuous_finsetSum Finset.univ fun i _ ↦
      continuous_const.mul ((continuous_of_mdiff (hd i)).norm.pow 2)
  obtain ⟨τ₀, _, hτ₀max⟩ :=
    (ModularGroup.isCompact_truncatedFundamentalDomain Y).exists_isMaxOn ⟨γ₁ • τ₁, hγ₁K⟩
      hΦ_cont.continuousOn
  have hτ₁_le : Φ τ₁ ≤ Φ τ₀ := (hinvΦ γ₁ τ₁).symm.trans_le (hτ₀max hγ₁K)
  refine ⟨τ₀, hΦ₁.trans_le hτ₁_le, fun τ ↦ ?_⟩
  change Φ τ ≤ Φ τ₀
  obtain ⟨γ, hγ⟩ := ModularGroup.exists_smul_mem_fd τ
  rw [← hinvΦ γ τ]
  rcases le_or_gt (γ • τ).im Y with him | him
  · exact hτ₀max ⟨hγ, him⟩
  · exact (hY (γ • τ) him.le).le.trans ((half_le_self hΦ₁.le).trans hτ₁_le)

/-- **Weighted-norm `SL(2, ℤ)` vanishing theorem**: if $d_0, \dots, d_{n-1} : \mathbb{H} \to
\mathbb{C}$ are holomorphic on the upper half-plane, $w_0, \dots, w_{n-1} > 0$ are positive real
weights such that $\sum_i w_i \|d_i(\tau)\|^2$ is invariant under both $T$ and $S$, and each $d_i$
tends to $0$ along `UpperHalfPlane.atImInfty`, then $d_i(\tau) = 0$ for all $i$ and $\tau$. -/
theorem eq_zero_of_sl2z_weighted_norm_invariant_tendsto_zero {n : ℕ}
    (w : Fin n → ℝ) (hw : ∀ i, 0 < w i) (d : Fin n → ℍ → ℂ) (hd : ∀ i, MDiff (d i))
    (hT : ∀ τ : ℍ, ∑ i, w i * ‖d i (ModularGroup.T • τ)‖ ^ 2 = ∑ i, w i * ‖d i τ‖ ^ 2)
    (hS : ∀ τ : ℍ, ∑ i, w i * ‖d i (ModularGroup.S • τ)‖ ^ 2 = ∑ i, w i * ‖d i τ‖ ^ 2)
    (hcusp : ∀ i, Filter.Tendsto (d i) UpperHalfPlane.atImInfty (nhds 0)) :
    ∀ i (τ : ℍ), d i τ = 0 := by
  by_contra! hne
  obtain ⟨i₀, τ₁, hne⟩ := hne
  obtain ⟨τ₀, hΦ₀_pos, hΦ₀_max⟩ :=
    exists_global_max_weighted_norm hw hd (sl2z_weighted_norm_invariant w d hT hS) hcusp hne
  let Φ : ℍ → ℝ := fun τ ↦ ∑ i, w i * ‖d i τ‖ ^ 2
  let U : Set ℂ := {z : ℂ | 0 < z.im}
  let H : ℂ → ℂ := fun z ↦
    ∑ i, (w i : ℂ) * star (d i τ₀) * d i (UpperHalfPlane.ofComplex z)
  have hH_τ₀ : H (τ₀ : ℂ) = (Φ τ₀ : ℂ) := by
    simp only [H, Φ, UpperHalfPlane.ofComplex_apply, Complex.ofReal_sum, Complex.ofReal_mul,
      Complex.ofReal_pow]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_assoc, Complex.star_def, Complex.conj_mul']
  have hH_diff : DifferentiableOn ℂ H U :=
    DifferentiableOn.fun_sum fun i _ ↦
      (UpperHalfPlane.mdifferentiable_iff.mp (hd i)).const_mul ((w i : ℂ) * star (d i τ₀))
  have hH_max : IsMaxOn (norm ∘ H) U (τ₀ : ℂ) := by
    intro z _
    change ‖H z‖ ≤ ‖H (τ₀ : ℂ)‖
    rw [hH_τ₀, Complex.norm_real, Real.norm_of_nonneg hΦ₀_pos.le]
    let τ : ℍ := UpperHalfPlane.ofComplex z
    have htri : ‖H z‖ ≤ ∑ i, w i * ‖d i τ₀‖ * ‖d i τ‖ := by
      refine (norm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw i).le, norm_star]
    have hcs : (∑ i, w i * ‖d i τ₀‖ * ‖d i τ‖) ^ 2 ≤ Φ τ₀ * Φ τ :=
      Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
        (fun i _ ↦ mul_nonneg (hw i).le (sq_nonneg _))
        (fun i _ ↦ mul_nonneg (hw i).le (sq_nonneg _)) fun _ _ ↦ le_of_eq (by ring)
    exact le_of_sq_le_sq
      ((pow_le_pow_left₀ (norm_nonneg _) htri 2).trans
        (hcs.trans (by rw [sq]; exact mul_le_mul_of_nonneg_left (hΦ₀_max τ) hΦ₀_pos.le)))
      hΦ₀_pos.le
  have hH_const : Set.EqOn H (Function.const ℂ (H (τ₀ : ℂ))) U :=
    Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (convex_halfSpace_im_gt 0).isPreconnected
      UpperHalfPlane.isOpen_upperHalfPlaneSet hH_diff τ₀.coe_im_pos hH_max
  have hF_eq : (fun τ : ℍ ↦ H (τ : ℂ)) = fun _ : ℍ ↦ (Φ τ₀ : ℂ) := by
    ext τ; rw [hH_const τ.coe_im_pos, Function.const_apply, hH_τ₀]
  have hF_zero : Filter.Tendsto (fun τ : ℍ ↦ H (τ : ℂ)) UpperHalfPlane.atImInfty (nhds 0) := by
    have hH_coe : (fun τ : ℍ ↦ H (τ : ℂ)) =
        fun τ : ℍ ↦ ∑ i, ((w i : ℂ) * star (d i τ₀)) * d i τ := by ext τ; simp [H]
    rw [hH_coe]
    simpa using tendsto_finsetSum (a := fun _ ↦ (0 : ℂ)) Finset.univ fun i _ ↦ by
      simpa using tendsto_const_nhds.mul (hcusp i)
  rw [hF_eq] at hF_zero
  exact hΦ₀_pos.ne' (Complex.ofReal_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hF_zero))

/-! ### Specialization to the `4 × 4` Wakimoto `S`-transformation system -/

/-- The $4 \times 4$ $S$-transformation matrix
$\frac{1}{\sqrt{6}} \begin{psmallmatrix} 1 & 2 & 2 & 1 \\ 1 & 1 & -1 & -1 \\
1 & -1 & -1 & 1 \\ 1 & -2 & 2 & -1 \end{psmallmatrix}$ governing the weight-zero normalized
mock-theta and theta-quotient $4$-tuples on $\mathbb{H}$. -/
noncomputable def wakimotoM1MatrixS : Matrix (Fin 4) (Fin 4) ℂ :=
  (1 / Real.sqrt 6 : ℂ) • Matrix.of fun (i j : Fin 4) ↦
    match i, j with
    | 0, 0 => (1 : ℂ) | 0, 1 => 2 | 0, 2 => 2 | 0, 3 => 1
    | 1, 0 => 1 | 1, 1 => 1 | 1, 2 => -1 | 1, 3 => -1
    | 2, 0 => 1 | 2, 1 => -1 | 2, 2 => -1 | 2, 3 => 1
    | 3, 0 => 1 | 3, 1 => -2 | 3, 2 => 2 | 3, 3 => -1

theorem wakimotoM1MatrixS_def :
    wakimotoM1MatrixS = (1 / Real.sqrt 6 : ℂ) • Matrix.of fun (i j : Fin 4) ↦
      match i, j with
      | 0, 0 => (1 : ℂ) | 0, 1 => 2 | 0, 2 => 2 | 0, 3 => 1
      | 1, 0 => 1 | 1, 1 => 1 | 1, 2 => -1 | 1, 3 => -1
      | 2, 0 => 1 | 2, 1 => -1 | 2, 2 => -1 | 2, 3 => 1
      | 3, 0 => 1 | 3, 1 => -2 | 3, 2 => 2 | 3, 3 => -1 := by rfl

@[simp, grind =] theorem wakimotoM1MatrixS_00 : wakimotoM1MatrixS 0 0 = 1 / Real.sqrt 6 := by
  simp [wakimotoM1MatrixS]
@[simp, grind =] theorem wakimotoM1MatrixS_01 : wakimotoM1MatrixS 0 1 = 2 / Real.sqrt 6 := by
  simp [wakimotoM1MatrixS]; ring
@[simp, grind =] theorem wakimotoM1MatrixS_02 : wakimotoM1MatrixS 0 2 = 2 / Real.sqrt 6 := by
  simp [wakimotoM1MatrixS]; ring
@[simp, grind =] theorem wakimotoM1MatrixS_03 : wakimotoM1MatrixS 0 3 = 1 / Real.sqrt 6 := by
  simp [wakimotoM1MatrixS]
@[simp, grind =] theorem wakimotoM1MatrixS_10 : wakimotoM1MatrixS 1 0 = 1 / Real.sqrt 6 := by
  simp [wakimotoM1MatrixS]
@[simp, grind =] theorem wakimotoM1MatrixS_11 : wakimotoM1MatrixS 1 1 = 1 / Real.sqrt 6 := by
  simp [wakimotoM1MatrixS]
@[simp, grind =] theorem wakimotoM1MatrixS_12 : wakimotoM1MatrixS 1 2 = -(1 / Real.sqrt 6) := by
  simp [wakimotoM1MatrixS]
@[simp, grind =] theorem wakimotoM1MatrixS_13 : wakimotoM1MatrixS 1 3 = -(1 / Real.sqrt 6) := by
  simp [wakimotoM1MatrixS]
@[simp, grind =] theorem wakimotoM1MatrixS_20 : wakimotoM1MatrixS 2 0 = 1 / Real.sqrt 6 := by
  simp [wakimotoM1MatrixS]
@[simp, grind =] theorem wakimotoM1MatrixS_21 : wakimotoM1MatrixS 2 1 = -(1 / Real.sqrt 6) := by
  simp [wakimotoM1MatrixS]
@[simp, grind =] theorem wakimotoM1MatrixS_22 : wakimotoM1MatrixS 2 2 = -(1 / Real.sqrt 6) := by
  simp [wakimotoM1MatrixS]
@[simp, grind =] theorem wakimotoM1MatrixS_23 : wakimotoM1MatrixS 2 3 = 1 / Real.sqrt 6 := by
  simp [wakimotoM1MatrixS]
@[simp, grind =] theorem wakimotoM1MatrixS_30 : wakimotoM1MatrixS 3 0 = 1 / Real.sqrt 6 := by
  simp [wakimotoM1MatrixS]
@[simp, grind =] theorem wakimotoM1MatrixS_31 : wakimotoM1MatrixS 3 1 = -(2 / Real.sqrt 6) := by
  simp [wakimotoM1MatrixS]; ring
@[simp, grind =] theorem wakimotoM1MatrixS_32 : wakimotoM1MatrixS 3 2 = 2 / Real.sqrt 6 := by
  simp [wakimotoM1MatrixS]; ring
@[simp, grind =] theorem wakimotoM1MatrixS_33 : wakimotoM1MatrixS 3 3 = -(1 / Real.sqrt 6) := by
  simp [wakimotoM1MatrixS]

/-- Explicit row-$0$ linear combination for `wakimotoM1MatrixS`. -/
theorem sum_wakimotoM1MatrixS_zero (v : Fin 4 → ℂ) :
    ∑ j, wakimotoM1MatrixS 0 j * v j =
      (1 / Real.sqrt 6 : ℂ) * (v 0 + 2 * v 1 + 2 * v 2 + v 3) := by
  rw [Fin.sum_univ_four]
  simp only [Fin.isValue, wakimotoM1MatrixS_00, wakimotoM1MatrixS_01, wakimotoM1MatrixS_02,
    wakimotoM1MatrixS_03]; ring

/-- Explicit row-$1$ linear combination for `wakimotoM1MatrixS`. -/
theorem sum_wakimotoM1MatrixS_one (v : Fin 4 → ℂ) :
    ∑ j, wakimotoM1MatrixS 1 j * v j =
      (1 / Real.sqrt 6 : ℂ) * (v 0 + v 1 - v 2 - v 3) := by
  rw [Fin.sum_univ_four]
  simp only [Fin.isValue, wakimotoM1MatrixS_10, wakimotoM1MatrixS_11, wakimotoM1MatrixS_12,
    wakimotoM1MatrixS_13]; ring

/-- Explicit row-$2$ linear combination for `wakimotoM1MatrixS`. -/
theorem sum_wakimotoM1MatrixS_two (v : Fin 4 → ℂ) :
    ∑ j, wakimotoM1MatrixS 2 j * v j =
      (1 / Real.sqrt 6 : ℂ) * (v 0 - v 1 - v 2 + v 3) := by
  rw [Fin.sum_univ_four]
  simp only [Fin.isValue, wakimotoM1MatrixS_20, wakimotoM1MatrixS_21, wakimotoM1MatrixS_22,
    wakimotoM1MatrixS_23]; ring

/-- Explicit row-$3$ linear combination for `wakimotoM1MatrixS`. -/
theorem sum_wakimotoM1MatrixS_three (v : Fin 4 → ℂ) :
    ∑ j, wakimotoM1MatrixS 3 j * v j =
      (1 / Real.sqrt 6 : ℂ) * (v 0 - 2 * v 1 + 2 * v 2 - v 3) := by
  rw [Fin.sum_univ_four]
  simp only [Fin.isValue, wakimotoM1MatrixS_30, wakimotoM1MatrixS_31, wakimotoM1MatrixS_32,
    wakimotoM1MatrixS_33]; ring

/-- The $S$-transformation matrix `wakimotoM1MatrixS` is an involution: $M^2 = I_4$. -/
@[simp]
theorem wakimotoM1MatrixS_mul_self : wakimotoM1MatrixS * wakimotoM1MatrixS = 1 := by
  have hsq : (Real.sqrt 6 : ℂ) ^ 2 = 6 := mod_cast Real.sq_sqrt (by norm_num)
  have hne : (Real.sqrt 6 : ℂ) ≠ 0 :=
    mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 6)).ne'
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.one_apply,
      wakimotoM1MatrixS_00, wakimotoM1MatrixS_01, wakimotoM1MatrixS_02, wakimotoM1MatrixS_03,
      wakimotoM1MatrixS_10, wakimotoM1MatrixS_11, wakimotoM1MatrixS_12, wakimotoM1MatrixS_13,
      wakimotoM1MatrixS_20, wakimotoM1MatrixS_21, wakimotoM1MatrixS_22, wakimotoM1MatrixS_23,
      wakimotoM1MatrixS_30, wakimotoM1MatrixS_31, wakimotoM1MatrixS_32, wakimotoM1MatrixS_33] <;>
    field_simp [hne] <;> rw [hsq] <;> norm_num

/-- Positive real weights $(1, 2, 2, 1)$ making `wakimotoM1MatrixS` unitary on $\mathbb{C}^4$. -/
def wakimotoM1Weights : Fin 4 → ℝ := fun i ↦
  match i with | 0 => 1 | 1 => 2 | 2 => 2 | 3 => 1

theorem wakimotoM1Weights_def :
    wakimotoM1Weights = fun i ↦
      match i with | 0 => 1 | 1 => 2 | 2 => 2 | 3 => 1 := by rfl

@[simp, grind =] theorem wakimotoM1Weights_zero : wakimotoM1Weights 0 = 1 := by rfl
@[simp, grind =] theorem wakimotoM1Weights_one : wakimotoM1Weights 1 = 2 := by rfl
@[simp, grind =] theorem wakimotoM1Weights_two : wakimotoM1Weights 2 = 2 := by rfl
@[simp, grind =] theorem wakimotoM1Weights_three : wakimotoM1Weights 3 = 1 := by rfl

/-- Every entry of `wakimotoM1Weights` is strictly positive. -/
theorem wakimotoM1Weights_pos (i : Fin 4) : 0 < wakimotoM1Weights i := by
  fin_cases i <;> simp

/-- The $4 \times 4$ matrix `wakimotoM1MatrixS` preserves the weighted squared $\ell^2$-norm with
weights `wakimotoM1Weights` $= (1, 2, 2, 1)$. -/
theorem sum_wakimotoM1Weights_norm_sq (v : Fin 4 → ℂ) :
    ∑ i, wakimotoM1Weights i * ‖∑ j, wakimotoM1MatrixS i j * v j‖ ^ 2 =
      ∑ i, wakimotoM1Weights i * ‖v i‖ ^ 2 := by
  have hscale : ‖(1 / Real.sqrt 6 : ℂ)‖ ^ 2 = (1 / 6 : ℝ) := by
    rw [one_div, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 6), inv_pow,
      Real.sq_sqrt (by norm_num), one_div]
  conv_lhs => rw [Fin.sum_univ_four]
  conv_rhs => rw [Fin.sum_univ_four]
  simp only [Fin.isValue, wakimotoM1Weights_zero, wakimotoM1Weights_one, wakimotoM1Weights_two,
    wakimotoM1Weights_three, sum_wakimotoM1MatrixS_zero, sum_wakimotoM1MatrixS_one,
    sum_wakimotoM1MatrixS_two, sum_wakimotoM1MatrixS_three, norm_mul, mul_pow, hscale]
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.re_ofNat,
    Complex.im_ofNat, zero_mul, sub_zero, add_zero]
  ring

/-- Any holomorphic $4$-tuple $d : \mathrm{Fin}\,4 \to \mathbb{H} \to \mathbb{C}$ with
$T$-invariant componentwise norms, `wakimotoM1MatrixS` $S$-transformation law, and cusp decay
$d_i(\tau) \to 0$ as $\mathrm{Im}(\tau) \to +\infty$ vanishes identically on $\mathbb{H}$. -/
theorem eq_zero_of_wakimotoM1_tendsto_zero
    (d : Fin 4 → ℍ → ℂ) (hd : ∀ i, MDiff (d i))
    (hT : ∀ i (τ : ℍ), ‖d i (ModularGroup.T • τ)‖ = ‖d i τ‖)
    (hS : ∀ i (τ : ℍ), d i (ModularGroup.S • τ) = ∑ j, wakimotoM1MatrixS i j * d j τ)
    (hcusp : ∀ i, Filter.Tendsto (d i) UpperHalfPlane.atImInfty (nhds 0)) :
    ∀ i (τ : ℍ), d i τ = 0 :=
  eq_zero_of_sl2z_weighted_norm_invariant_tendsto_zero
    wakimotoM1Weights wakimotoM1Weights_pos d hd (fun _ ↦ by simp_rw [hT])
    (fun τ ↦ by simp_rw [hS]; exact sum_wakimotoM1Weights_norm_sq (fun j ↦ d j τ)) hcusp

/-- **Pair uniqueness for the `wakimotoM1MatrixS` modular system**: if two holomorphic $4$-tuples
$f, h : \mathrm{Fin}\,4 \to \mathbb{H} \to \mathbb{C}$ transform under $T$ by the same unitary
multipliers $\zeta_i$ ($\|\zeta_i\| = 1$), satisfy the `wakimotoM1MatrixS` $S$-transformation law,
and satisfy $f_i(\tau) - h_i(\tau) \to 0$ along `UpperHalfPlane.atImInfty`, then $f_i(\tau) =
h_i(\tau)$ for all $i$ and $\tau$. -/
theorem eq_of_wakimotoM1_pair
    (f h : Fin 4 → ℍ → ℂ) (ζ : Fin 4 → ℂ)
    (hf : ∀ i, MDiff (f i)) (hh : ∀ i, MDiff (h i))
    (hζ : ∀ i, ‖ζ i‖ = 1)
    (hfT : ∀ i (τ : ℍ), f i (ModularGroup.T • τ) = ζ i * f i τ)
    (hhT : ∀ i (τ : ℍ), h i (ModularGroup.T • τ) = ζ i * h i τ)
    (hfS : ∀ i (τ : ℍ), f i (ModularGroup.S • τ) = ∑ j, wakimotoM1MatrixS i j * f j τ)
    (hhS : ∀ i (τ : ℍ), h i (ModularGroup.S • τ) = ∑ j, wakimotoM1MatrixS i j * h j τ)
    (hcusp : ∀ i, Filter.Tendsto (fun τ ↦ f i τ - h i τ) UpperHalfPlane.atImInfty (nhds 0)) :
    ∀ i (τ : ℍ), f i τ = h i τ := by
  let d : Fin 4 → ℍ → ℂ := fun i τ ↦ f i τ - h i τ
  have hd : ∀ i, MDiff (d i) := fun i ↦
    UpperHalfPlane.mdifferentiable_iff.mpr
      ((UpperHalfPlane.mdifferentiable_iff.mp (hf i)).sub
        (UpperHalfPlane.mdifferentiable_iff.mp (hh i)))
  have hd_zero := eq_zero_of_wakimotoM1_tendsto_zero d hd
    (fun i τ ↦ by simp only [d, hfT i τ, hhT i τ, ← mul_sub, norm_mul, hζ i, one_mul])
    (fun i τ ↦ by simp only [d, hfS i τ, hhS i τ, ← Finset.sum_sub_distrib, ← mul_sub]) hcusp
  exact fun i τ ↦ sub_eq_zero.mp (hd_zero i τ)

/-! ### Sharpness witnesses -/

/-- Without the cusp-vanishing hypothesis `Tendsto (d i) atImInfty (nhds 0)`, nonzero holomorphic
tuples with $\mathrm{SL}(2, \mathbb{Z})$-invariant positive weighted squared norm exist. -/
theorem exists_sl2z_weighted_norm_invariant_ne_zero :
    ∃ (w : Fin 1 → ℝ) (d : Fin 1 → ℍ → ℂ),
      (∀ i, 0 < w i) ∧ (∀ i, MDiff (d i)) ∧
      (∀ τ : ℍ, ∑ i, w i * ‖d i (ModularGroup.T • τ)‖ ^ 2 = ∑ i, w i * ‖d i τ‖ ^ 2) ∧
      (∀ τ : ℍ, ∑ i, w i * ‖d i (ModularGroup.S • τ)‖ ^ 2 = ∑ i, w i * ‖d i τ‖ ^ 2) ∧
      ∃ (i : Fin 1) (τ : ℍ), d i τ ≠ 0 :=
  ⟨fun _ ↦ 1, fun _ _ ↦ 1, fun _ ↦ zero_lt_one,
    fun _ ↦ UpperHalfPlane.mdifferentiable_iff.mpr (differentiableOn_const 1),
    fun _ ↦ rfl, fun _ ↦ rfl, 0, UpperHalfPlane.I, one_ne_zero⟩

/-- Non-degenerate $4$-component sharpness witness on `wakimotoM1MatrixS`: the constant fixed
eigenvector $(\sqrt{6} + 1, 1, 1, 1)$ defines a nowhere-vanishing holomorphic $4$-tuple satisfying
both $T$-invariance and the `wakimotoM1MatrixS` $S$-transformation law, showing that cusp decay at
$i\infty$ cannot be dropped in `eq_zero_of_wakimotoM1_tendsto_zero`. -/
theorem exists_wakimotoM1_invariant_ne_zero :
    ∃ d : Fin 4 → ℍ → ℂ,
      (∀ i, MDiff (d i)) ∧
      (∀ i (τ : ℍ), d i (ModularGroup.T • τ) = d i τ) ∧
      (∀ i (τ : ℍ), d i (ModularGroup.S • τ) = ∑ j, wakimotoM1MatrixS i j * d j τ) ∧
      ∀ i (τ : ℍ), d i τ ≠ 0 := by
  let v : Fin 4 → ℂ := fun i ↦
    match i with | 0 => (Real.sqrt 6 : ℂ) + 1 | 1 => 1 | 2 => 1 | 3 => 1
  have hsq : (Real.sqrt 6 : ℂ) ^ 2 = 6 := mod_cast Real.sq_sqrt (by norm_num)
  have hne6 : (Real.sqrt 6 : ℂ) ≠ 0 :=
    mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 6)).ne'
  refine ⟨fun i _ ↦ v i,
    fun i ↦ UpperHalfPlane.mdifferentiable_iff.mpr (differentiableOn_const (v i)),
    fun _ _ ↦ rfl, fun i _ ↦ ?_, fun i _ ↦ ?_⟩
  · fin_cases i
    · change ((Real.sqrt 6 : ℂ) + 1) = ∑ j, wakimotoM1MatrixS 0 j * v j
      rw [sum_wakimotoM1MatrixS_zero]; dsimp only [v]; field_simp [hne6]; linear_combination hsq
    · change (1 : ℂ) = ∑ j, wakimotoM1MatrixS 1 j * v j
      rw [sum_wakimotoM1MatrixS_one]; dsimp only [v]; field_simp [hne6]; ring
    · change (1 : ℂ) = ∑ j, wakimotoM1MatrixS 2 j * v j
      rw [sum_wakimotoM1MatrixS_two]; dsimp only [v]; field_simp [hne6]; ring
    · change (1 : ℂ) = ∑ j, wakimotoM1MatrixS 3 j * v j
      rw [sum_wakimotoM1MatrixS_three]; dsimp only [v]; field_simp [hne6]; ring
  · fin_cases i
    · change (Real.sqrt 6 + 1 : ℂ) ≠ 0
      exact_mod_cast (by positivity : (0 : ℝ) < Real.sqrt 6 + 1).ne'
    · exact one_ne_zero
    · exact one_ne_zero
    · exact one_ne_zero

/-- Strict positivity of every weight `∀ i, 0 < w i` in
`eq_zero_of_sl2z_weighted_norm_invariant_tendsto_zero` cannot be weakened to nonnegativity
`∀ i, 0 ≤ w i` (even with `∃ i, 0 < w i`): a zero weight permits a nonzero holomorphic component
$\tau \mapsto \tau^{-1}$ decaying to $0$ at $i\infty$. -/
theorem exists_nonneg_weights_sl2z_invariant_ne_zero :
    ∃ (w : Fin 2 → ℝ) (d : Fin 2 → ℍ → ℂ),
      (∀ i, 0 ≤ w i) ∧ (∃ i, 0 < w i) ∧ (∀ i, MDiff (d i)) ∧
      (∀ τ : ℍ, ∑ i, w i * ‖d i (ModularGroup.T • τ)‖ ^ 2 = ∑ i, w i * ‖d i τ‖ ^ 2) ∧
      (∀ τ : ℍ, ∑ i, w i * ‖d i (ModularGroup.S • τ)‖ ^ 2 = ∑ i, w i * ‖d i τ‖ ^ 2) ∧
      (∀ i, Filter.Tendsto (d i) UpperHalfPlane.atImInfty (nhds 0)) ∧
      ∃ (i : Fin 2) (τ : ℍ), d i τ ≠ 0 := by
  let w : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
  let d : Fin 2 → ℍ → ℂ := fun i τ ↦ if i = 0 then 0 else (τ : ℂ)⁻¹
  refine ⟨w, d, fun i ↦ by fin_cases i <;> simp [w], ⟨0, by simp [w]⟩, ?_,
    fun _ ↦ by simp [w, d], fun _ ↦ by simp [w, d], ?_, 1, UpperHalfPlane.I, by simp [d]⟩
  · intro i; fin_cases i
    · simpa [d] using UpperHalfPlane.mdifferentiable_iff.mpr (differentiableOn_const (0 : ℂ))
    · refine UpperHalfPlane.mdifferentiable_iff.mpr
        ((differentiableOn_id.inv fun z hz ↦ ?_).congr fun z hz ↦ ?_)
      · intro h0; rw [id_eq] at h0; simp [h0] at hz
      · simp [d, UpperHalfPlane.ofComplex_apply_of_im_pos hz]
  · intro i; fin_cases i
    · simp [d]
    · change Filter.Tendsto (fun τ : ℍ ↦ (τ : ℂ)⁻¹) UpperHalfPlane.atImInfty (nhds 0)
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun τ ↦ ?_)
        (tendsto_inv_atTop_zero.comp Filter.tendsto_comap)
      rw [norm_inv]; exact inv_anti₀ τ.im_pos (Complex.im_le_norm (τ : ℂ))

end Papers.arxiv_2210_02280
