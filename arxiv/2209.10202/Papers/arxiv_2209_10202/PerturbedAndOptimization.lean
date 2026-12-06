module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramzi May, "Viscosity approximation method
   for a variational problem", arXiv:2209.10202 (v1), https://arxiv.org/abs/2209.10202. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import PaperLib.Optimization.FirstOrder.ConvexGradient
public import Papers.arxiv_2209_10202.ExplicitConvergence

import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Papers.arxiv_2209_10202.TangentialBaillonHaddad

/-!
# Perturbed Viscosity Algorithm and Constrained Convex Minimization (Section 4)

Formalization of the perturbed viscosity iterative method (Theorem 4.2, Eq. `(4.5)`) and its
application to constrained convex optimization over fixed-point sets (Corollary 4.1,
Eq. `(4.6)` and Eq. `(4.7)`) from Section 4 of Ramzi May, *Viscosity approximation method for a
variational problem* (`arXiv:2209.10202v1`), verified under standard Lean axioms:

1. **Perturbed viscosity iteration (`perturbedViscositySeq`)**: recursive sequence
   `x 0 = x₀`, `x (n + 1) = P_Q(α n • f (x n) + (1 - α n) • S (P_Q(x n - λ n • A (x n))) + e n)`,
   with `perturbedViscositySeq_mem`.
2. **Stability under perturbations (`tendsto_perturbedViscositySeq`, Theorem 4.2)**: under
   assumptions (A1)–(A5), parameter conditions (i)–(iv), and perturbation condition (v)
   (`‖e n‖ / α n → 0` or `∑' n, ‖e n‖ < +∞`), `perturbedViscositySeq Q ... S A f α lam e x₀`
   converges strongly in `H` to `variationalSol ...`.
3. **Variational characterization & constrained convex minimization (`viSolSet_grad_eq_argMinOn`,
   `tendsto_perturbedViscositySeq_convexMin_of_cocoerciveOn`,
   `tendsto_perturbedViscositySeq_convexMin`, Corollary 4.1)**: for a differentiable functional
   `φ : H → ℝ` that is convex on `Q` with `L`-Lipschitz gradient `∇φ` on `Q`,
   `S_{VI(∇φ, Q)} = arg min_Q φ` and the perturbed gradient-projection viscosity algorithm
   converges strongly to the unique solution of `(VP)` on `Fix_Q(S) ∩ arg min_Q φ`. Although `∇φ`
   itself need not be `(1 / L)`-cocoercive on `Q`, its orthogonal projection
   `A_V = P_V ∘ ∇φ` onto `V = closure (span ℝ (Q - q₀))` is `(1 / L)`-cocoercive on `Q` and
   produces the exact same iterates and variational inequality solutions, so Theorem 4.2 applies.
4. **Baillon–Haddad intermediate step counterexample
   (`exists_convex_grad_lipschitzOn_not_cocoerciveOn`)**: explicit witness in `ℝ²` showing that
   the paper's proof step claiming `L`-Lipschitzness of `∇φ` on `Q` yields `(1 / L)`-cocoercivity
   of the unprojected ambient gradient `∇φ` on `Q` via Baillon–Haddad is false when `Q` has empty
   interior, even though Corollary 4.1's local-on-`Q` statement itself holds.

## Main declarations

- `Papers.arxiv_2209_10202.perturbedViscositySeq`,
  `Papers.arxiv_2209_10202.perturbedViscositySeq_zero`,
  `Papers.arxiv_2209_10202.perturbedViscositySeq_succ`,
  `Papers.arxiv_2209_10202.perturbedViscositySeq_mem`.
- `Papers.arxiv_2209_10202.tendsto_perturbedViscositySeq`.
- `Papers.arxiv_2209_10202.viSolSet_grad_eq_argMinOn`,
  `Papers.arxiv_2209_10202.tendsto_perturbedViscositySeq_convexMin_of_cocoerciveOn`,
  `Papers.arxiv_2209_10202.tendsto_perturbedViscositySeq_convexMin`.
- `Papers.arxiv_2209_10202.exists_convex_grad_lipschitzOn_not_cocoerciveOn`.

## Source correspondence

Anchored to
`Viscosity_approximation_method_for_a_variational_prblem.tex`
(`arXiv:2209.10202v1`, Section 4):
- Perturbed iterative process and Theorem 4.2:
  `perturbedViscositySeq`, `perturbedViscositySeq_zero`, `perturbedViscositySeq_succ`,
  `perturbedViscositySeq_mem`, `tendsto_perturbedViscositySeq`.
- Constrained convex optimization Corollary 4.1:
  `viSolSet_grad_eq_argMinOn`, `tendsto_perturbedViscositySeq_convexMin`,
  `tendsto_perturbedViscositySeq_convexMin_of_cocoerciveOn`,
  `exists_convex_grad_lipschitzOn_not_cocoerciveOn`.

## Formalization notes

- **Corollary 4.1 proof step vs. theorem statement**
  (`Viscosity_approximation_method_for_a_variational_prblem.tex:863-913`,
  `arXiv:2209.10202v1`): Corollary 4.1 is stated with the minor codomain typo
  `\varphi : Q \to \mathcal{H}` for `\mathbb{R}`, and assumes that `φ` is convex and `C¹` on `Q`
  with `L`-Lipschitz gradient `∇φ` on `Q`. Its proof (lines 904–907) invokes the Baillon–Haddad
  theorem directly on `∇φ : Q → H` to assert `(1 / L)`-cocoercivity on `Q`. That intermediate
  assertion fails on proper subsets `Q ⊂ H` with empty interior, as witnessed by
  `exists_convex_grad_lipschitzOn_not_cocoerciveOn` on `Q = {(x, 0) | x ∈ ℝ} ⊂ ℝ²` with
  `φ(x, y) = (x + y)² / 2` and `L = √2`. Nevertheless, Corollary 4.1 holds as stated under the
  exact local-on-`Q` hypotheses (`tendsto_perturbedViscositySeq_convexMin`), proved by replacing
  `∇φ` with its tangential projection `A_V = P_V ∘ ∇φ` onto `V = closure (span ℝ (Q - q₀))`
  (which preserves `P_Q(z - λ • ∇φ z)` and `viSolSet Q ∇φ` while being `(1 / L)`-cocoercive on
  `Q`). The direct cocoercive-gradient form
  `tendsto_perturbedViscositySeq_convexMin_of_cocoerciveOn` is also retained.
-/

public section

namespace Papers.arxiv_2209_10202

open Filter Set Topology
open PaperLib.Optimization.FirstOrder
open scoped InnerProductSpace NNReal

section PerturbedAndOptimization

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Perturbed explicit viscosity iterative sequence
`x (n + 1) = P_Q(α n • f (x n) + (1 - α n) • S (P_Q(x n - λ n • A (x n))) + e n)`
starting from `x 0 = x₀`. -/
@[expose]
noncomputable def perturbedViscositySeq (Q : Set H) (hQ_ne : Q.Nonempty) (hQ_cl : IsClosed Q)
    (hQ_conv : Convex ℝ Q) (S A f : H → H) (α lam : ℕ → ℝ) (e : ℕ → H) (x₀ : H) : ℕ → H
  | 0 => x₀
  | n + 1 =>
    projSet Q hQ_ne hQ_cl hQ_conv
      (viscosityOp Q hQ_ne hQ_cl hQ_conv S A f (α n) (lam n)
        (perturbedViscositySeq Q hQ_ne hQ_cl hQ_conv S A f α lam e x₀ n) + e n)

/-- Initial value `perturbedViscositySeq ... 0 = x₀`. -/
@[simp]
theorem perturbedViscositySeq_zero (Q : Set H) (hQ_ne : Q.Nonempty) (hQ_cl : IsClosed Q)
    (hQ_conv : Convex ℝ Q) (S A f : H → H) (α lam : ℕ → ℝ) (e : ℕ → H) (x₀ : H) :
    perturbedViscositySeq Q hQ_ne hQ_cl hQ_conv S A f α lam e x₀ 0 = x₀ := rfl

/-- Recursive step `perturbedViscositySeq ... (n + 1)`. -/
@[simp]
theorem perturbedViscositySeq_succ (Q : Set H) (hQ_ne : Q.Nonempty) (hQ_cl : IsClosed Q)
    (hQ_conv : Convex ℝ Q) (S A f : H → H) (α lam : ℕ → ℝ) (e : ℕ → H) (x₀ : H) (n : ℕ) :
    perturbedViscositySeq Q hQ_ne hQ_cl hQ_conv S A f α lam e x₀ (n + 1) =
      projSet Q hQ_ne hQ_cl hQ_conv
        (viscosityOp Q hQ_ne hQ_cl hQ_conv S A f (α n) (lam n)
          (perturbedViscositySeq Q hQ_ne hQ_cl hQ_conv S A f α lam e x₀ n) + e n) := rfl

/-- Every iterate of `perturbedViscositySeq` belongs to `Q` whenever `x₀ ∈ Q`. -/
theorem perturbedViscositySeq_mem {Q : Set H} (hQ_ne : Q.Nonempty) (hQ_cl : IsClosed Q)
    (hQ_conv : Convex ℝ Q) (S A f : H → H) (α lam : ℕ → ℝ) (e : ℕ → H)
    {x₀ : H} (hx₀ : x₀ ∈ Q) (n : ℕ) :
    perturbedViscositySeq Q hQ_ne hQ_cl hQ_conv S A f α lam e x₀ n ∈ Q := by
  cases n with
  | zero => exact hx₀
  | succ n => exact projSet_mem Q hQ_ne hQ_cl hQ_conv _

/-- **Theorem 4.2**: under standing assumptions (A1)–(A5), parameter conditions
(i)–(iv), and perturbation condition (v) (`‖e n‖ / α n → 0` or `∑' n, ‖e n‖ < +∞`), for every
initial point `x₀ ∈ Q`, the perturbed sequence `perturbedViscositySeq Q ... S A f α lam e x₀`
converges strongly in `H` to `variationalSol ...`. -/
theorem tendsto_perturbedViscositySeq {Q : Set H} (hQ_ne : Q.Nonempty) (hQ_cl : IsClosed Q)
    (hQ_conv : Convex ℝ Q) {S A f : H → H}
    (hS_maps : ∀ x ∈ Q, S x ∈ Q) (hS : IsNonexpansiveOn Q S)
    {ν : ℝ} (hν : 0 < ν) (hA : MonotoneOperator.IsCocoerciveOn Q ν A)
    (hf_maps : ∀ x ∈ Q, f x ∈ Q) {ρ : ℝ} (hf : IsContractionOn Q ρ f)
    (hΩ_ne : (commonSolSet Q S A).Nonempty)
    {α lam : ℕ → ℝ} (hα_mem : ∀ n, α n ∈ Set.Ioc (0 : ℝ) 1)
    (hlam_mem : ∀ n, lam n ∈ Set.Icc (0 : ℝ) (2 * ν))
    (hα_lim : Tendsto α atTop (nhds 0)) (hα_div : ¬ Summable α)
    (hlam_liminf : 0 < Filter.liminf lam atTop) (hlam_limsup : Filter.limsup lam atTop < 2 * ν)
    (hα_reg : Tendsto (fun n ↦ (α (n + 1) - α n) / α n) atTop (nhds 0) ∨
      Summable (fun n ↦ |α (n + 1) - α n|))
    (hlam_reg : Tendsto (fun n ↦ (lam (n + 1) - lam n) / α n) atTop (nhds 0) ∨
      Summable (fun n ↦ |lam (n + 1) - lam n|))
    {e : ℕ → H}
    (he_reg : Tendsto (fun n ↦ ‖e n‖ / α n) atTop (nhds 0) ∨ Summable (fun n ↦ ‖e n‖))
    {x₀ : H} (hx₀ : x₀ ∈ Q) :
    Tendsto (perturbedViscositySeq Q hQ_ne hQ_cl hQ_conv S A f α lam e x₀) atTop
      (nhds (variationalSol hQ_ne hQ_cl hQ_conv hS hν hA hf hΩ_ne)) := by
  set x := perturbedViscositySeq Q hQ_ne hQ_cl hQ_conv S A f α lam e x₀
  set y := explicitViscositySeq Q hQ_ne hQ_cl hQ_conv S A f α lam x₀
  set qStar := variationalSol hQ_ne hQ_cl hQ_conv hS hν hA hf hΩ_ne
  have hxQ : ∀ n, x n ∈ Q :=
    perturbedViscositySeq_mem hQ_ne hQ_cl hQ_conv S A f α lam e hx₀
  have hyQ : ∀ n, y n ∈ Q :=
    explicitViscositySeq_mem hQ_ne hQ_cl hQ_conv hS_maps hf_maps
      (fun n ↦ Set.Ioc_subset_Icc_self (hα_mem n)) lam hx₀
  have hσ : 0 < 1 - ρ := sub_pos.mpr hf.2.1
  have hdiff_rec : ∀ n,
      ‖x (n + 1) - y (n + 1)‖ ≤ (1 - (1 - ρ) * α n) * ‖x n - y n‖ + ‖e n‖ := fun n ↦ by
    have hy_proj : projSet Q hQ_ne hQ_cl hQ_conv (y (n + 1)) = y (n + 1) := by
      symm
      refine (eq_projSet_iff hQ_ne hQ_cl hQ_conv).mpr ⟨hyQ (n + 1), fun z _ ↦ ?_⟩
      simp
    have hcontr := norm_viscosityOp_sub_le hQ_ne hQ_cl hQ_conv hS hA hf
      (Set.Ioc_subset_Icc_self (hα_mem n)) (hlam_mem n) (hxQ n) (hyQ n)
    calc
      ‖x (n + 1) - y (n + 1)‖
        = ‖projSet Q hQ_ne hQ_cl hQ_conv
              (viscosityOp Q hQ_ne hQ_cl hQ_conv S A f (α n) (lam n) (x n) + e n) -
            projSet Q hQ_ne hQ_cl hQ_conv (y (n + 1))‖ := by
          change ‖projSet Q hQ_ne hQ_cl hQ_conv
              (viscosityOp Q hQ_ne hQ_cl hQ_conv S A f (α n) (lam n) (x n) + e n) -
            y (n + 1)‖ = _
          rw [hy_proj]
      _ ≤ ‖(viscosityOp Q hQ_ne hQ_cl hQ_conv S A f (α n) (lam n) (x n) + e n) - y (n + 1)‖ :=
          norm_projSet_sub_le Q hQ_ne hQ_cl hQ_conv _ _
      _ = ‖(viscosityOp Q hQ_ne hQ_cl hQ_conv S A f (α n) (lam n) (x n) -
              viscosityOp Q hQ_ne hQ_cl hQ_conv S A f (α n) (lam n) (y n)) + e n‖ := by
          change ‖(viscosityOp Q hQ_ne hQ_cl hQ_conv S A f (α n) (lam n) (x n) + e n) -
              viscosityOp Q hQ_ne hQ_cl hQ_conv S A f (α n) (lam n) (y n)‖ = _
          congr 1
          abel
      _ ≤ ‖viscosityOp Q hQ_ne hQ_cl hQ_conv S A f (α n) (lam n) (x n) -
              viscosityOp Q hQ_ne hQ_cl hQ_conv S A f (α n) (lam n) (y n)‖ + ‖e n‖ :=
          norm_add_le _ _
      _ ≤ (1 - (1 - ρ) * α n) * ‖x n - y n‖ + ‖e n‖ := by linarith
  let γ : ℕ → ℝ := fun n ↦ (1 - ρ) * α n
  have hγ_mem : ∀ n, γ n ∈ Set.Icc (0 : ℝ) 1 := fun n ↦ by
    refine ⟨mul_nonneg hσ.le (hα_mem n).1.le, ?_⟩
    have h1 : 1 - ρ ≤ 1 := by linarith [hf.1]
    have h2 : α n ≤ 1 := (hα_mem n).2
    nlinarith [(hα_mem n).1]
  have hγ_div : ¬ Summable γ := by
    intro hsum
    exact hα_div ((summable_mul_left_iff hσ.ne').mp hsum)
  have hxy_norm_tendsto : Tendsto (fun n ↦ ‖x n - y n‖) atTop (nhds 0) := by
    rcases he_reg with he_lim | he_sum
    · let r : ℕ → ℝ := fun n ↦ ‖e n‖ / ((1 - ρ) * α n)
      have hr_tendsto : Tendsto r atTop (nhds 0) := by
        have heq : r = fun n ↦ (1 - ρ)⁻¹ * (‖e n‖ / α n) := by
          ext n; dsimp [r]; rw [div_mul_eq_div_div, div_eq_inv_mul, mul_comm (1 - ρ)⁻¹]
          field_simp [hσ.ne', (hα_mem n).1.ne']
        rw [heq]
        simpa using tendsto_const_nhds.mul he_lim
      refine tendsto_zero_of_xu_recurrence (fun _ ↦ norm_nonneg _) hγ_mem hγ_div
        (by
          have h0 : (fun _ : ℕ ↦ |(0 : ℝ)|) = fun _ ↦ 0 := funext fun _ ↦ abs_zero
          rw [h0]
          exact summable_zero)
        hr_tendsto.isBoundedUnder_le (le_of_eq hr_tendsto.limsup_eq) fun n ↦ ?_
      have hcancel : γ n * r n + 0 = ‖e n‖ := by
        dsimp [γ, r]
        simp only [add_zero]
        field_simp [hσ.ne', (hα_mem n).1.ne']
      linarith [hdiff_rec n]
    · refine tendsto_zero_of_xu_recurrence (fun _ ↦ norm_nonneg _) hγ_mem hγ_div
        (by
          have heq : (fun n ↦ |‖e n‖|) = fun n ↦ ‖e n‖ :=
            funext fun n ↦ abs_of_nonneg (norm_nonneg _)
          rwa [heq])
        tendsto_const_nhds.isBoundedUnder_le (le_of_eq tendsto_const_nhds.limsup_eq) fun n ↦ ?_
      simpa [γ] using hdiff_rec n
  have hxy_tendsto : Tendsto (fun n ↦ x n - y n) atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hxy_norm_tendsto
  have hy_tendsto : Tendsto y atTop (nhds qStar) :=
    tendsto_explicitViscositySeq hQ_ne hQ_cl hQ_conv hS_maps hS hν hA hf_maps hf hΩ_ne
      hα_mem hlam_mem hα_lim hα_div hlam_liminf hlam_limsup hα_reg hlam_reg hx₀
  have hx_eq : x = fun n ↦ (x n - y n) + y n := by ext n; abel
  rw [hx_eq]
  simpa using hxy_tendsto.add hy_tendsto

/-- **Variational characterization of constrained convex minimizers**
(Corollary 4.1): if `φ : H → ℝ` is convex on a convex set `Q` and admits a gradient
`gradφ x` at every `x ∈ Q`, then `viSolSet Q gradφ = {q ∈ Q | IsMinOn φ Q q}`. -/
theorem viSolSet_grad_eq_argMinOn {Q : Set H} (hQ_conv : Convex ℝ Q)
    {φ : H → ℝ} {gradφ : H → H} (hφ_conv : ConvexOn ℝ Q φ)
    (hφ_grad : ∀ x ∈ Q, HasGradientAt φ (gradφ x) x) :
    viSolSet Q gradφ = {q ∈ Q | IsMinOn φ Q q} := by
  ext q
  rw [mem_viSolSet_iff]
  constructor
  · intro ⟨hqQ, hvi⟩
    refine ⟨hqQ, fun x hx ↦ ?_⟩
    have htan := (convexOn_iff_tangent_le_of_hasGradientAt hQ_conv hφ_grad).mp hφ_conv q hqQ x hx
    exact le_trans (le_add_of_nonneg_right (hvi x hx)) htan
  · intro ⟨hqQ, hmin⟩
    refine ⟨hqQ, fun x hx ↦ ?_⟩
    let g : ℝ → ℝ := fun t ↦ φ (q + t • (x - q))
    have hderiv : HasDerivAt g ⟪gradφ q, x - q⟫_ℝ 0 := by
      have hpath : HasDerivAt (fun t : ℝ ↦ q + t • (x - q)) (x - q) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (x - q)).const_add q
      have hfd : HasFDerivAt φ (innerSL ℝ (gradφ q)) (q + (0 : ℝ) • (x - q)) := by
        simpa using hasGradientAt_iff_hasFDerivAt_innerSL.mp (hφ_grad q hqQ)
      simpa [g, Function.comp_def, innerSL_apply_apply] using
        (hfd.comp 0 hpath.hasFDerivAt).hasDerivAt
    have hsl_tendsto :
        Tendsto (slope g 0) (nhdsWithin 0 (Set.Ioo (0 : ℝ) 1)) (nhds ⟪gradφ q, x - q⟫_ℝ) :=
      (hasDerivAt_iff_tendsto_slope.mp hderiv).mono_left
        (nhdsWithin_mono _ fun t ht ↦ ne_of_gt ht.1)
    have hsl_nonneg : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioo (0 : ℝ) 1), 0 ≤ slope g 0 t := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have hmem : q + t • (x - q) ∈ Q := by
        have hcomb : (1 - t) • q + t • x = q + t • (x - q) := by
          rw [sub_smul, one_smul, smul_sub]
          abel
        rw [← hcomb]
        exact hQ_conv hqQ hx (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
      have hle : g 0 ≤ g t := by
        simpa [g] using hmin hmem
      rw [slope_def_field, sub_zero]
      exact div_nonneg (sub_nonneg.mpr hle) ht.1.le
    have : (nhdsWithin (0 : ℝ) (Set.Ioo (0 : ℝ) 1)).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (by simp [closure_Ioo zero_ne_one])
    exact ge_of_tendsto hsl_tendsto hsl_nonneg

/-- **Corollary 4.1 (direct cocoercive-gradient helper)**: let
`φ : H → ℝ` be convex on `Q` with gradient `gradφ x` at every `x ∈ Q` such that `gradφ` is
`(1 / L)`-cocoercive on `Q` (`L > 0`), and suppose `Fix_Q(S) ∩ arg min_Q φ` is nonempty. Under
conditions (i)–(v) (with `2 / L` in place of `2 * ν`), for every initial point `z₀ ∈ Q`, the
perturbed gradient-projection viscosity sequence
`perturbedViscositySeq Q ... S gradφ f α lam e z₀` converges strongly in `H` to the unique
element `q* ∈ Fix_Q(S) ∩ arg min_Q φ` satisfying `⟪f q* - q*, x - q*⟫_ℝ ≤ 0` for all
`x ∈ Fix_Q(S) ∩ arg min_Q φ`. -/
theorem tendsto_perturbedViscositySeq_convexMin_of_cocoerciveOn {Q : Set H}
    (hQ_ne : Q.Nonempty) (hQ_cl : IsClosed Q)
    (hQ_conv : Convex ℝ Q) {S f : H → H}
    (hS_maps : ∀ x ∈ Q, S x ∈ Q) (hS : IsNonexpansiveOn Q S)
    {φ : H → ℝ} {gradφ : H → H} (hφ_conv : ConvexOn ℝ Q φ)
    (hφ_grad : ∀ x ∈ Q, HasGradientAt φ (gradφ x) x)
    {L : ℝ} (hL : 0 < L) (hgrad_coco : MonotoneOperator.IsCocoerciveOn Q (1 / L) gradφ)
    (hf_maps : ∀ x ∈ Q, f x ∈ Q) {ρ : ℝ} (hf : IsContractionOn Q ρ f)
    (hΩ_min_ne : (fixedPointsOn Q S ∩ {q ∈ Q | IsMinOn φ Q q}).Nonempty)
    {α lam : ℕ → ℝ} (hα_mem : ∀ n, α n ∈ Set.Ioc (0 : ℝ) 1)
    (hlam_mem : ∀ n, lam n ∈ Set.Icc (0 : ℝ) (2 / L))
    (hα_lim : Tendsto α atTop (nhds 0)) (hα_div : ¬ Summable α)
    (hlam_liminf : 0 < Filter.liminf lam atTop) (hlam_limsup : Filter.limsup lam atTop < 2 / L)
    (hα_reg : Tendsto (fun n ↦ (α (n + 1) - α n) / α n) atTop (nhds 0) ∨
      Summable (fun n ↦ |α (n + 1) - α n|))
    (hlam_reg : Tendsto (fun n ↦ (lam (n + 1) - lam n) / α n) atTop (nhds 0) ∨
      Summable (fun n ↦ |lam (n + 1) - lam n|))
    {e : ℕ → H}
    (he_reg : Tendsto (fun n ↦ ‖e n‖ / α n) atTop (nhds 0) ∨ Summable (fun n ↦ ‖e n‖))
    {z₀ : H} (hz₀ : z₀ ∈ Q) :
    ∃ qStar ∈ fixedPointsOn Q S ∩ {q ∈ Q | IsMinOn φ Q q},
      (∀ x ∈ fixedPointsOn Q S ∩ {q ∈ Q | IsMinOn φ Q q},
        ⟪f qStar - qStar, x - qStar⟫_ℝ ≤ 0) ∧
      (∀ y ∈ fixedPointsOn Q S ∩ {q ∈ Q | IsMinOn φ Q q},
        (∀ x ∈ fixedPointsOn Q S ∩ {q ∈ Q | IsMinOn φ Q q}, ⟪f y - y, x - y⟫_ℝ ≤ 0) →
        y = qStar) ∧
      Tendsto (perturbedViscositySeq Q hQ_ne hQ_cl hQ_conv S gradφ f α lam e z₀) atTop
        (nhds qStar) := by
  have hvi_eq : viSolSet Q gradφ = {q ∈ Q | IsMinOn φ Q q} :=
    viSolSet_grad_eq_argMinOn hQ_conv hφ_conv hφ_grad
  have hΩ_eq : commonSolSet Q S gradφ = fixedPointsOn Q S ∩ {q ∈ Q | IsMinOn φ Q q} := by
    rw [commonSolSet_def, hvi_eq]
  have hΩ_ne : (commonSolSet Q S gradφ).Nonempty := by rwa [hΩ_eq]
  have h2L : 2 * (1 / L) = 2 / L := by ring
  set qStar := variationalSol hQ_ne hQ_cl hQ_conv hS (one_div_pos.mpr hL) hgrad_coco hf hΩ_ne
  refine ⟨qStar, ?_, ?_, ?_, ?_⟩
  · rw [← hΩ_eq]
    exact variationalSol_mem hQ_ne hQ_cl hQ_conv hS (one_div_pos.mpr hL) hgrad_coco hf hΩ_ne
  · intro x hx
    rw [← hΩ_eq] at hx
    exact variationalSol_spec hQ_ne hQ_cl hQ_conv hS (one_div_pos.mpr hL) hgrad_coco hf hΩ_ne hx
  · intro y hy hyVI
    rw [← hΩ_eq] at hy
    refine variationalSol_unique hQ_ne hQ_cl hQ_conv hS (one_div_pos.mpr hL) hgrad_coco hf hΩ_ne
      hy ?_
    intro x hx
    rw [hΩ_eq] at hx
    exact hyVI x hx
  · exact tendsto_perturbedViscositySeq hQ_ne hQ_cl hQ_conv hS_maps hS (one_div_pos.mpr hL)
      hgrad_coco hf_maps hf hΩ_ne hα_mem (fun n ↦ by rw [h2L]; exact hlam_mem n) hα_lim hα_div
      hlam_liminf (by rwa [h2L]) hα_reg hlam_reg he_reg hz₀

/-- **Corollary 4.1**: let `φ : H → ℝ` be convex on `Q` with gradient `gradφ x` at every
`x ∈ Q` such that `gradφ` is `L`-Lipschitz on `Q` (`L > 0`), and suppose
`Fix_Q(S) ∩ arg min_Q φ` is nonempty. Under conditions (i)–(v) (with `2 / L` in place of
`2 * ν`), for every initial point `z₀ ∈ Q`, the perturbed gradient-projection viscosity sequence
`perturbedViscositySeq Q ... S gradφ f α lam e z₀` converges strongly in `H` to the unique
element `q* ∈ Fix_Q(S) ∩ arg min_Q φ` satisfying `⟪f q* - q*, x - q*⟫_ℝ ≤ 0` for all
`x ∈ Fix_Q(S) ∩ arg min_Q φ`. -/
theorem tendsto_perturbedViscositySeq_convexMin {Q : Set H} (hQ_ne : Q.Nonempty)
    (hQ_cl : IsClosed Q)
    (hQ_conv : Convex ℝ Q) {S f : H → H}
    (hS_maps : ∀ x ∈ Q, S x ∈ Q) (hS : IsNonexpansiveOn Q S)
    {φ : H → ℝ} {gradφ : H → H} (hφ_conv : ConvexOn ℝ Q φ)
    (hφ_grad : ∀ x ∈ Q, HasGradientAt φ (gradφ x) x)
    {L : ℝ} (hL : 0 < L) (hgrad_lip : ∀ x ∈ Q, ∀ y ∈ Q, ‖gradφ x - gradφ y‖ ≤ L * ‖x - y‖)
    (hf_maps : ∀ x ∈ Q, f x ∈ Q) {ρ : ℝ} (hf : IsContractionOn Q ρ f)
    (hΩ_min_ne : (fixedPointsOn Q S ∩ {q ∈ Q | IsMinOn φ Q q}).Nonempty)
    {α lam : ℕ → ℝ} (hα_mem : ∀ n, α n ∈ Set.Ioc (0 : ℝ) 1)
    (hlam_mem : ∀ n, lam n ∈ Set.Icc (0 : ℝ) (2 / L))
    (hα_lim : Tendsto α atTop (nhds 0)) (hα_div : ¬ Summable α)
    (hlam_liminf : 0 < Filter.liminf lam atTop) (hlam_limsup : Filter.limsup lam atTop < 2 / L)
    (hα_reg : Tendsto (fun n ↦ (α (n + 1) - α n) / α n) atTop (nhds 0) ∨
      Summable (fun n ↦ |α (n + 1) - α n|))
    (hlam_reg : Tendsto (fun n ↦ (lam (n + 1) - lam n) / α n) atTop (nhds 0) ∨
      Summable (fun n ↦ |lam (n + 1) - lam n|))
    {e : ℕ → H}
    (he_reg : Tendsto (fun n ↦ ‖e n‖ / α n) atTop (nhds 0) ∨ Summable (fun n ↦ ‖e n‖))
    {z₀ : H} (hz₀ : z₀ ∈ Q) :
    ∃ qStar ∈ fixedPointsOn Q S ∩ {q ∈ Q | IsMinOn φ Q q},
      (∀ x ∈ fixedPointsOn Q S ∩ {q ∈ Q | IsMinOn φ Q q},
        ⟪f qStar - qStar, x - qStar⟫_ℝ ≤ 0) ∧
      (∀ y ∈ fixedPointsOn Q S ∩ {q ∈ Q | IsMinOn φ Q q},
        (∀ x ∈ fixedPointsOn Q S ∩ {q ∈ Q | IsMinOn φ Q q}, ⟪f y - y, x - y⟫_ℝ ≤ 0) →
        y = qStar) ∧
      Tendsto (perturbedViscositySeq Q hQ_ne hQ_cl hQ_conv S gradφ f α lam e z₀) atTop
        (nhds qStar) := by
  have ⟨q₀, hq₀⟩ := hQ_ne
  let V : Submodule ℝ H := (Submodule.span ℝ ((fun x ↦ x - q₀) '' Q)).topologicalClosure
  let A_V : H → H := fun x ↦ V.starProjection (gradφ x)
  have hA_coco : MonotoneOperator.IsCocoerciveOn Q (1 / L) A_V :=
    isCocoerciveOn_starProjection_grad hQ_conv hφ_conv hφ_grad hL hgrad_lip hq₀
  have hdiff_mem_V : ∀ {x z : H}, x ∈ Q → z ∈ Q → x - z ∈ V := fun {x z} hx hz ↦ by
    have hx' : x - q₀ ∈ V := Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨x, hx, rfl⟩)
    have hz' : z - q₀ ∈ V := Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨z, hz, rfl⟩)
    simpa using V.sub_mem hx' hz'
  have hinner_eq : ∀ {x z : H}, x ∈ Q → z ∈ Q → ⟪A_V z, x - z⟫_ℝ = ⟪gradφ z, x - z⟫_ℝ := by
    intro x z hx hz
    have h0 := Submodule.starProjection_inner_eq_zero (gradφ z) (x - z) (hdiff_mem_V hx hz)
    rw [inner_sub_left] at h0
    change ⟪gradφ z, x - z⟫_ℝ - ⟪A_V z, x - z⟫_ℝ = 0 at h0
    linarith
  have hvi_eq : viSolSet Q A_V = {q ∈ Q | IsMinOn φ Q q} := by
    rw [← viSolSet_grad_eq_argMinOn hQ_conv hφ_conv hφ_grad]
    ext q
    simp only [mem_viSolSet_iff]
    constructor
    · rintro ⟨hqQ, hvi⟩
      exact ⟨hqQ, fun x hx ↦ by rw [← hinner_eq hx hqQ]; exact hvi x hx⟩
    · rintro ⟨hqQ, hvi⟩
      exact ⟨hqQ, fun x hx ↦ by rw [hinner_eq hx hqQ]; exact hvi x hx⟩
  have hΩ_eq : commonSolSet Q S A_V = fixedPointsOn Q S ∩ {q ∈ Q | IsMinOn φ Q q} := by
    rw [commonSolSet_def, hvi_eq]
  have hΩ_ne : (commonSolSet Q S A_V).Nonempty := by rwa [hΩ_eq]
  have hproj_eq : ∀ {z : H} (hz : z ∈ Q) (μ : ℝ),
      projSet Q hQ_ne hQ_cl hQ_conv (z - μ • gradφ z) =
        projSet Q hQ_ne hQ_cl hQ_conv (z - μ • A_V z) := by
    intro z hz μ
    let p := projSet Q hQ_ne hQ_cl hQ_conv (z - μ • A_V z)
    have hpQ : p ∈ Q := projSet_mem Q hQ_ne hQ_cl hQ_conv _
    have hp_char : ∀ w ∈ Q, ⟪(z - μ • A_V z) - p, w - p⟫_ℝ ≤ 0 := fun w hw ↦ by
      have h0 :=
        ((eq_projSet_iff hQ_ne hQ_cl hQ_conv (x := z - μ • A_V z) (p := p)).mp rfl).2 w hw
      simpa only [← neg_sub (z - μ • A_V z) p, ← neg_sub w p, inner_neg_left, inner_neg_right,
        neg_neg] using h0
    symm
    refine (eq_projSet_iff hQ_ne hQ_cl hQ_conv).mpr ⟨hpQ, fun w hw ↦ ?_⟩
    rw [← neg_sub (z - μ • gradφ z) p, ← neg_sub w p, inner_neg_left, inner_neg_right, neg_neg]
    have hwp : w - p ∈ V := hdiff_mem_V hw hpQ
    have horth : ⟪gradφ z - A_V z, w - p⟫_ℝ = 0 :=
      Submodule.starProjection_inner_eq_zero (gradφ z) (w - p) hwp
    have hdiff : (z - μ • gradφ z) - p =
        (z - μ • A_V z) - p - μ • (gradφ z - A_V z) := by
      rw [smul_sub]
      abel
    rw [hdiff, inner_sub_left, inner_smul_left, starRingEnd_apply, star_trivial, horth,
      mul_zero, sub_zero]
    exact hp_char w hw
  have hseq_eq : ∀ n,
      perturbedViscositySeq Q hQ_ne hQ_cl hQ_conv S gradφ f α lam e z₀ n =
        perturbedViscositySeq Q hQ_ne hQ_cl hQ_conv S A_V f α lam e z₀ n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [perturbedViscositySeq_succ, viscosityOp_def, projGradientStep_def]
      have hmem :
          perturbedViscositySeq Q hQ_ne hQ_cl hQ_conv S A_V f α lam e z₀ n ∈ Q :=
        perturbedViscositySeq_mem hQ_ne hQ_cl hQ_conv S A_V f α lam e hz₀ n
      rw [ih, hproj_eq hmem (lam n), ← projGradientStep_def, ← viscosityOp_def,
        ← perturbedViscositySeq_succ]
  have h2L : 2 * (1 / L) = 2 / L := by ring
  set qStar := variationalSol hQ_ne hQ_cl hQ_conv hS (one_div_pos.mpr hL) hA_coco hf hΩ_ne
  refine ⟨qStar, ?_, ?_, ?_, ?_⟩
  · rw [← hΩ_eq]
    exact variationalSol_mem hQ_ne hQ_cl hQ_conv hS (one_div_pos.mpr hL) hA_coco hf hΩ_ne
  · intro x hx
    rw [← hΩ_eq] at hx
    exact variationalSol_spec hQ_ne hQ_cl hQ_conv hS (one_div_pos.mpr hL) hA_coco hf hΩ_ne hx
  · intro y hy hyVI
    rw [← hΩ_eq] at hy
    refine variationalSol_unique hQ_ne hQ_cl hQ_conv hS (one_div_pos.mpr hL) hA_coco hf hΩ_ne
      hy ?_
    intro x hx
    rw [hΩ_eq] at hx
    exact hyVI x hx
  · have hconv := tendsto_perturbedViscositySeq hQ_ne hQ_cl hQ_conv hS_maps hS
      (one_div_pos.mpr hL) hA_coco hf_maps hf hΩ_ne hα_mem
      (fun n ↦ by rw [h2L]; exact hlam_mem n) hα_lim hα_div
      hlam_liminf (by rwa [h2L]) hα_reg hlam_reg he_reg hz₀
    exact hconv.congr (fun n ↦ (hseq_eq n).symm)

/-- **Baillon–Haddad domain counterexample (Corollary 4.1 intermediate step)**: even for a
globally convex smooth function `φ : ℝ² → ℝ` whose gradient `gradφ` is `L`-Lipschitz on a nonempty
closed convex subset `Q ⊂ ℝ²`, the unprojected ambient gradient `gradφ` need not be
`(1 / L)`-cocoercive on `Q`. Witness: `Q = {(x, 0) | x ∈ ℝ}`, `φ(x, y) = (x + y)² / 2`,
`gradφ(x, y) = (x + y, x + y)`, `L = √2`. -/
theorem exists_convex_grad_lipschitzOn_not_cocoerciveOn :
    ∃ (Q : Set (EuclideanSpace ℝ (Fin 2)))
      (φ : EuclideanSpace ℝ (Fin 2) → ℝ)
      (gradφ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (L : ℝ),
      Q.Nonempty ∧ IsClosed Q ∧ Convex ℝ Q ∧
      ConvexOn ℝ Set.univ φ ∧
      (∀ x, HasGradientAt φ (gradφ x) x) ∧
      0 < L ∧
      (∀ x ∈ Q, ∀ y ∈ Q, ‖gradφ x - gradφ y‖ ≤ L * ‖x - y‖) ∧
      ¬ MonotoneOperator.IsCocoerciveOn Q (1 / L) gradφ := by
  let Q : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 1 = 0}
  let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2 : ℝ) * (x 0 + x 1) ^ 2
  let gradφ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ WithLp.toLp 2 ![x 0 + x 1, x 0 + x 1]
  let L : ℝ := Real.sqrt 2
  have hnorm_sq : ∀ v : EuclideanSpace ℝ (Fin 2), ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := fun v ↦ by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two]
  have hinner : ∀ u v : EuclideanSpace ℝ (Fin 2), ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := fun u v ↦ by
    rw [PiLp.inner_apply]
    simp [Fin.sum_univ_two, mul_comm]
  refine ⟨Q, φ, gradφ, L, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨0, by simp [Q]⟩
  · exact isClosed_eq ((continuous_apply (1 : Fin 2)).comp (PiLp.continuous_ofLp 2 _))
      continuous_const
  · intro x hx y hy a b _ _ _
    simp only [Q, mem_ofPred_eq] at hx hy ⊢
    simp [hx, hy]
  · refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    dsimp only [φ, smul_eq_mul]
    have hcoord : (a • x + b • y) 0 + (a • x + b • y) 1 = a * (x 0 + x 1) + b * (y 0 + y 1) := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [hcoord]
    have hdiff :
        a * ((1 / 2 : ℝ) * (x 0 + x 1) ^ 2) + b * ((1 / 2 : ℝ) * (y 0 + y 1) ^ 2) -
          (1 / 2 : ℝ) * (a * (x 0 + x 1) + b * (y 0 + y 1)) ^ 2 =
          (1 / 2 : ℝ) * a * b * ((x 0 + x 1) - (y 0 + y 1)) ^ 2 := by
      have hb' : b = 1 - a := by linarith
      rw [hb']
      ring
    have hnonneg : 0 ≤ (1 / 2 : ℝ) * a * b * ((x 0 + x 1) - (y 0 + y 1)) ^ 2 := by positivity
    linarith
  · intro x
    rw [hasGradientAt_iff_tendsto]
    refine squeeze_zero (fun y ↦ by positivity) (fun y ↦ ?_)
      (by simpa using (continuous_sub_right x).norm.tendsto x)
    have hrem : φ y - φ x - ⟪gradφ x, y - x⟫_ℝ =
        (1 / 2 : ℝ) * ((y 0 - x 0) + (y 1 - x 1)) ^ 2 := by
      dsimp only [φ, gradφ]
      rw [hinner]
      simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      ring
    rw [hrem, Real.norm_of_nonneg (by positivity)]
    have hsq : (1 / 2 : ℝ) * ((y 0 - x 0) + (y 1 - x 1)) ^ 2 ≤ ‖y - x‖ ^ 2 := by
      rw [hnorm_sq]
      simp only [PiLp.sub_apply]
      nlinarith [sq_nonneg ((y 0 - x 0) - (y 1 - x 1))]
    by_cases hyx : ‖y - x‖ = 0
    · simp [hyx]
    · have hpos : 0 < ‖y - x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hyx)
      calc
        ‖y - x‖⁻¹ * ((1 / 2 : ℝ) * ((y 0 - x 0) + (y 1 - x 1)) ^ 2)
          ≤ ‖y - x‖⁻¹ * ‖y - x‖ ^ 2 := mul_le_mul_of_nonneg_left hsq (inv_nonneg.mpr hpos.le)
        _ = ‖y - x‖ := by field_simp [hyx]
  · exact Real.sqrt_pos.mpr (by norm_num)
  · intro x hx y hy
    simp only [Q, mem_ofPred_eq] at hx hy
    have hLnn : 0 ≤ L * ‖x - y‖ := mul_nonneg (Real.sqrt_nonneg 2) (norm_nonneg _)
    have hsq : ‖gradφ x - gradφ y‖ ^ 2 = (L * ‖x - y‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), hnorm_sq, hnorm_sq]
      dsimp only [gradφ]
      simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, hx, hy, add_zero, sub_zero]
      ring
    nlinarith [norm_nonneg (gradφ x - gradφ y)]
  · intro hcoco
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let y : EuclideanSpace ℝ (Fin 2) := 0
    have hx : x ∈ Q := by simp [Q, x]
    have hy : y ∈ Q := by simp [Q, y]
    have h := hcoco hx hy
    have hinner_xy : ⟪gradφ x - gradφ y, x - y⟫_ℝ = 1 := by
      rw [hinner]
      dsimp only [gradφ, x, y]
      simp
    have hnorm_xy : ‖gradφ x - gradφ y‖ ^ 2 = 2 := by
      rw [hnorm_sq]
      dsimp only [gradφ, x, y]
      norm_num
    rw [hinner_xy, hnorm_xy] at h
    have hLpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hle : 2 ≤ Real.sqrt 2 := by
      have h1 : (1 / Real.sqrt 2) * 2 * Real.sqrt 2 ≤ 1 * Real.sqrt 2 :=
        mul_le_mul_of_nonneg_right h hLpos.le
      have h2 : (1 / Real.sqrt 2) * 2 * Real.sqrt 2 = 2 := by field_simp [hLpos.ne']
      linarith
    have hsq : (2 : ℝ) ^ 2 ≤ (Real.sqrt 2) ^ 2 := by nlinarith
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hsq
    norm_num at hsq

end PerturbedAndOptimization

end Papers.arxiv_2209_10202
