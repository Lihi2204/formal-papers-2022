module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. A. R. Horsley, "Tutorial: Topology,
   waves, and the refractive index", arXiv:2202.08643 (v1), https://arxiv.org/abs/2202.08643,
   DOI: https://doi.org/10.1007/s10773-023-05368-y. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Order.Interval.Set.UnorderedInterval
public import Papers.arxiv_2202_08643.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Order.Compact
import Papers.arxiv_2202_08643.CoordCalculus

/-!
# Four-Dimensional Resolvent Chern-Simons Current, Divergence, and Decay Bounds

Formalization of the four-dimensional resolvent connection $A_j = i G_0 \partial_j G_0^{-1}$,
the resolvent Chern-Simons 4-current $J_i$, its vanishing 4D divergence $\sum_i \partial_i J_i = 0$,
and regularity and decay bounds $O(|\lambda|^{-3})$ and $O((1 + \lambda^2)^{-1})$ for Hermitian
operators from Section VI of S. A. R. Horsley, *Tutorial:
Topology, waves, and the refractive index* (`arXiv:2202.08643v1`), under standard Lean axioms.

## Main declarations

* `resolventConnection`, `operatorResolventInv`, `resolventChernSimonsCurrent`.
* `differentiableAt_matrix_inv_entry`, `hermitian_resolvent_isUnit_and_norm_le`,
  `hermitian_operatorResolventInv_det_ne_zero`, `hermitian_matCoordDeriv_isHermitian`.
* `div_resolventChernSimonsCurrent_eq_zero`, `contDiffAt_operatorResolventInv`,
  `matCoordDeriv_operatorResolventInv`, `contDiffAt_resolventChernSimonsCurrent_inv`,
  `div_resolventChernSimonsCurrent_inv_eq_zero`, `continuousAt_resolventChernSimonsCurrent_inv`.
* `resolventChernSimonsCurrent_inv_norm_le_cubic`, `resolventChernSimonsCurrent_inv_bound_tail`,
  `resolventChernSimonsCurrent_inv_bound_sq`.

## Source correspondence

Corresponds to `topology-book.tex` (`arXiv:2202.08643v1`),
Section VI:
* , : `resolventConnection`,
  `operatorResolventInv`, `resolventChernSimonsCurrent`,
  `div_resolventChernSimonsCurrent_eq_zero`, `div_resolventChernSimonsCurrent_inv_eq_zero`,
  `resolventChernSimonsCurrent_inv_norm_le_cubic`, `resolventChernSimonsCurrent_inv_bound_tail`,
  `resolventChernSimonsCurrent_inv_bound_sq`.
-/

public section

namespace Papers.arxiv_2202_08643

open Complex Matrix Filter Electromagnetism
open scoped Matrix Topology

/-! ### Resolvent Connection and 4D Chern-Simons Current -/

/-- Matrix connection component $A_i = i G_0 \partial_i G_0^{-1}$. -/
def resolventConnection {N : ℕ} (G0 dG0Inv : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin N) (Fin N) ℂ := Complex.I • (G0 * dG0Inv)

lemma resolventConnection_def {N : ℕ} (G0 dG0Inv : Matrix (Fin N) (Fin N) ℂ) :
    resolventConnection G0 dG0Inv = Complex.I • (G0 * dG0Inv) := by rfl

@[simp, grind =]
lemma resolventConnection_apply {N : ℕ} (G0 dG0Inv : Matrix (Fin N) (Fin N) ℂ) :
    resolventConnection G0 dG0Inv = Complex.I • (G0 * dG0Inv) := by rfl

/-- Inverse Green operator $G_0^{-1}(\lambda, X, k_x, k) = L(X, k_x, k) - i\lambda I$ on
$\mathbb{R}^4$ with coordinates $x = (\lambda, X, k_x, k)$. -/
noncomputable def operatorResolventInv {N : ℕ} (L : Vec3R → Matrix (Fin N) (Fin N) ℂ)
    (x : Vec4R) : Matrix (Fin N) (Fin N) ℂ :=
  L ![x 1, x 2, x 3] - (Complex.I * (x 0 : ℂ)) • (1 : Matrix (Fin N) (Fin N) ℂ)

lemma operatorResolventInv_def {N : ℕ} (L : Vec3R → Matrix (Fin N) (Fin N) ℂ) :
    operatorResolventInv L = fun x : Vec4R ↦
      L ![x 1, x 2, x 3] - (Complex.I * (x 0 : ℂ)) • (1 : Matrix (Fin N) (Fin N) ℂ) := by rfl

@[simp, grind =]
lemma operatorResolventInv_apply {N : ℕ} (L : Vec3R → Matrix (Fin N) (Fin N) ℂ) (x : Vec4R) :
    operatorResolventInv L x =
      L ![x 1, x 2, x 3] - (Complex.I * (x 0 : ℂ)) • (1 : Matrix (Fin N) (Fin N) ℂ) := by rfl

/-- Four-dimensional Chern-Simons resolvent current
$J_i(x) = \frac{1}{24\pi^2} \mathrm{Im} \sum_{j,k,l} \varepsilon_{ijkl}
\mathrm{tr}[A_j(x) A_k(x) A_l(x)]$ with $A_j = i G_0 \partial_j M$. -/
noncomputable def resolventChernSimonsCurrent {N : ℕ}
    (M G₀ : Vec4R → Matrix (Fin N) (Fin N) ℂ) (i : Fin 4) (x : Vec4R) : ℝ :=
  ((24 * Real.pi ^ 2 : ℝ)⁻¹) *
    (∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4, (leviCivita4 i j k l : ℂ) *
      (resolventConnection (G₀ x) (matCoordDeriv j M x) *
        resolventConnection (G₀ x) (matCoordDeriv k M x) *
        resolventConnection (G₀ x) (matCoordDeriv l M x)).trace).im

lemma resolventChernSimonsCurrent_def {N : ℕ} (M G₀ : Vec4R → Matrix (Fin N) (Fin N) ℂ)
    (i : Fin 4) :
    resolventChernSimonsCurrent M G₀ i = fun x : Vec4R ↦
      ((24 * Real.pi ^ 2 : ℝ)⁻¹) *
        (∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4, (leviCivita4 i j k l : ℂ) *
          (resolventConnection (G₀ x) (matCoordDeriv j M x) *
            resolventConnection (G₀ x) (matCoordDeriv k M x) *
            resolventConnection (G₀ x) (matCoordDeriv l M x)).trace).im := by rfl

lemma resolventChernSimonsCurrent_apply {N : ℕ} (M G₀ : Vec4R → Matrix (Fin N) (Fin N) ℂ)
    (i : Fin 4) (x : Vec4R) :
    resolventChernSimonsCurrent M G₀ i x =
      ((24 * Real.pi ^ 2 : ℝ)⁻¹) *
        (∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4, (leviCivita4 i j k l : ℂ) *
          (resolventConnection (G₀ x) (matCoordDeriv j M x) *
            resolventConnection (G₀ x) (matCoordDeriv k M x) *
            resolventConnection (G₀ x) (matCoordDeriv l M x)).trace).im := by rfl

/-! ### Levi-Civita Antisymmetry and Matrix Inverse Regularity -/

private lemma leviCivita4_perm_self (v : Fin 4 → Fin 4) (σ : Equiv.Perm (Fin 4)) :
    leviCivita4 (v (σ 0)) (v (σ 1)) (v (σ 2)) (v (σ 3)) =
      (Equiv.Perm.sign σ : ℤ) * leviCivita4 (v 0) (v 1) (v 2) (v 3) := by
  simp only [leviCivita4_def]
  have hc : ![v (σ 0), v (σ 1), v (σ 2), v (σ 3)] = v ∘ σ := by ext k; fin_cases k <;> rfl
  have hv : ![v 0, v 1, v 2, v 3] = v := by ext k; fin_cases k <;> rfl
  rw [hc, hv]
  by_cases hinj : Function.Injective v
  · let τ := Equiv.ofBijective v ((Fintype.bijective_iff_injective_and_card v).2 ⟨hinj, rfl⟩)
    have hinj' : Function.Injective (v ∘ σ) := hinj.comp σ.injective
    let τ' := Equiv.ofBijective (v ∘ σ)
      ((Fintype.bijective_iff_injective_and_card (v ∘ σ)).2 ⟨hinj', rfl⟩)
    have hτ' : τ' = τ * σ := by ext k; rfl
    simp only [hinj, ↓reduceDIte, hinj']
    change (Equiv.Perm.sign τ' : ℤ) = (Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign τ : ℤ)
    rw [hτ', Equiv.Perm.sign_mul, mul_comm]; norm_cast
  · have hinj' : ¬Function.Injective (v ∘ σ) := fun h ↦
      hinj fun a b hab ↦ σ.symm.injective (h (by simpa [Function.comp_apply] using hab))
    simp [hinj, hinj']

private lemma sum_leviCivita4_perm_self (σ : Equiv.Perm (Fin 4))
    (g : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℂ) :
    (∑ i, ∑ j, ∑ k, ∑ l, (leviCivita4 i j k l : ℂ) * g i j k l) =
      (Equiv.Perm.sign σ : ℤ) * ∑ i, ∑ j, ∑ k, ∑ l,
        (leviCivita4 i j k l : ℂ) * g (![i, j, k, l] (σ 0)) (![i, j, k, l] (σ 1))
          (![i, j, k, l] (σ 2)) (![i, j, k, l] (σ 3)) := by
  let eT : (((Fin 4 × Fin 4) × Fin 4) × Fin 4) ≃ (Fin 4 → Fin 4) :=
    { toFun := fun p ↦ ![p.1.1.1, p.1.1.2, p.1.2, p.2]
      invFun := fun v ↦ (((v 0, v 1), v 2), v 3)
      left_inv := fun _ ↦ rfl, right_inv := fun v ↦ by ext m; fin_cases m <;> rfl }
  have hflat : ∀ h : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℂ,
      (∑ i, ∑ j, ∑ k, ∑ l, h i j k l) = ∑ v : Fin 4 → Fin 4, h (v 0) (v 1) (v 2) (v 3) :=
    fun h ↦ by
      rw [← Finset.sum_product', ← Finset.sum_product', ← Finset.sum_product']
      simp only [Finset.univ_product_univ]
      exact Fintype.sum_equiv eT _ (fun v ↦ h (v 0) (v 1) (v 2) (v 3)) fun _ ↦ rfl
  let eP : (Fin 4 → Fin 4) ≃ (Fin 4 → Fin 4) :=
    { toFun := fun v ↦ v ∘ σ, invFun := fun v ↦ v ∘ σ.symm,
      left_inv := fun v ↦ by ext m; simp, right_inv := fun v ↦ by ext m; simp }
  rw [hflat, hflat, ← Fintype.sum_equiv eP
    (fun v ↦ (leviCivita4 (v (σ 0)) (v (σ 1)) (v (σ 2)) (v (σ 3)) : ℂ) *
      g (v (σ 0)) (v (σ 1)) (v (σ 2)) (v (σ 3))) _ fun _ ↦ rfl, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hp : (leviCivita4 (v (σ 0)) (v (σ 1)) (v (σ 2)) (v (σ 3)) : ℂ) =
      (Equiv.Perm.sign σ : ℤ) * (leviCivita4 (v 0) (v 1) (v 2) (v 3) : ℂ) := by
    exact_mod_cast leviCivita4_perm_self v σ
  have hv : ![v 0, v 1, v 2, v 3] = v := by ext m; fin_cases m <;> rfl
  rw [hv, hp, mul_assoc]

private lemma leviCivita4_quartic_eq_zero {N : ℕ} (B : Fin 4 → Matrix (Fin N) (Fin N) ℂ) :
    ∑ i, ∑ j, ∑ k, ∑ l, (leviCivita4 i j k l : ℂ) * (B i * B j * B k * B l).trace = 0 := by
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3
  have hs : Equiv.Perm.sign σ = -1 := by
    simp [σ, Equiv.Perm.sign_swap (by decide : (0 : Fin 4) ≠ 1),
      Equiv.Perm.sign_swap (by decide : (1 : Fin 4) ≠ 2),
      Equiv.Perm.sign_swap (by decide : (2 : Fin 4) ≠ 3)]
  have h := sum_leviCivita4_perm_self σ fun i j k l ↦ (B i * B j * B k * B l).trace
  rw [hs, (by decide : σ 0 = 1), (by decide : σ 1 = 2), (by decide : σ 2 = 3),
    (by decide : σ 3 = 0)] at h
  have hrhs : (∑ i, ∑ j, ∑ k, ∑ l, (leviCivita4 i j k l : ℂ) *
        (B (![i, j, k, l] 1) * B (![i, j, k, l] 2) *
          B (![i, j, k, l] 3) * B (![i, j, k, l] 0)).trace) =
      ∑ i, ∑ j, ∑ k, ∑ l, (leviCivita4 i j k l : ℂ) * (B i * B j * B k * B l).trace :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by
        change _ * (B j * B k * B l * B i).trace = _
        rw [← Matrix.trace_mul_comm (B i)]; simp [Matrix.mul_assoc]
  rw [hrhs] at h; push_cast at h; linear_combination (1 / 2 : ℂ) * h

private lemma contDiffAt_matrix_det {d N : ℕ} {n : WithTop ℕ∞}
    {M : (Fin d → ℝ) → Matrix (Fin N) (Fin N) ℂ} {x : Fin d → ℝ}
    (hM : ∀ a b, ContDiffAt ℝ n (fun y ↦ M y a b) x) :
    ContDiffAt ℝ n (fun y ↦ (M y).det) x := by
  simp_rw [Matrix.det_apply]
  refine ContDiffAt.sum fun σ _ ↦ ContDiffAt.const_smul _ ?_
  induction (Finset.univ : Finset (Fin N)) using Finset.induction_on with
  | empty => simp [contDiffAt_const]
  | @insert a s ha ih => simp_rw [Finset.prod_insert ha]; exact (hM (σ a) a).mul ih

private lemma contDiffAt_matrix_inv_entry {d N : ℕ} {n : WithTop ℕ∞}
    {M : (Fin d → ℝ) → Matrix (Fin N) (Fin N) ℂ} {x : Fin d → ℝ}
    (hM : ∀ a b, ContDiffAt ℝ n (fun y ↦ M y a b) x) (hdet : (M x).det ≠ 0) (a b : Fin N) :
    ContDiffAt ℝ n (fun y ↦ (M y)⁻¹ a b) x := by
  have hrew : (fun y ↦ (M y)⁻¹ a b) =
      fun y ↦ ((M y).det)⁻¹ * ((M y).updateRow b (Pi.single a 1)).det := by
    ext y; rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv',
      Matrix.adjugate_apply]
  rw [hrew]
  refine (contDiffAt_matrix_det hM).inv hdet |>.mul (contDiffAt_matrix_det fun i j ↦ ?_)
  by_cases hib : i = b
  · subst hib; simp [Matrix.updateRow_apply, contDiffAt_const]
  · simp [Matrix.updateRow_apply, hib, hM i j]

/-- Entrywise `DifferentiableAt` of `(M ·)⁻¹` when `M` is entrywise differentiable and
`(M x).det ≠ 0`. -/
lemma differentiableAt_matrix_inv_entry {d N : ℕ}
    {M : (Fin d → ℝ) → Matrix (Fin N) (Fin N) ℂ} {x : Fin d → ℝ}
    (hM : ∀ a b, DifferentiableAt ℝ (fun y ↦ M y a b) x) (hdet : (M x).det ≠ 0) (a b : Fin N) :
    DifferentiableAt ℝ (fun y ↦ (M y)⁻¹ a b) x := by
  have hdet_d : ∀ (K : (Fin d → ℝ) → Matrix (Fin N) (Fin N) ℂ),
      (∀ p q, DifferentiableAt ℝ (fun y ↦ K y p q) x) →
      DifferentiableAt ℝ (fun y ↦ (K y).det) x := fun K hK ↦ by
    simp_rw [Matrix.det_apply]
    exact DifferentiableAt.fun_sum fun σ _ ↦ DifferentiableAt.const_smul
      (HasFDerivAt.finsetProd fun i _ ↦ (hK (σ i) i).hasFDerivAt).differentiableAt _
  have hrew : (fun y ↦ (M y)⁻¹ a b) =
      fun y ↦ ((M y).det)⁻¹ * ((M y).updateRow b (Pi.single a 1)).det := by
    ext y; rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv',
      Matrix.adjugate_apply]
  rw [hrew]; refine (hdet_d M hM).inv hdet |>.mul (hdet_d _ fun i j ↦ ?_)
  by_cases hib : i = b
  · subst hib; simp [Matrix.updateRow_apply, differentiableAt_const]
  · simp [Matrix.updateRow_apply, hib, hM i j]

/-! ### Hermitian Resolvent Bounds and Coordinate Derivatives -/

private lemma hermitian_resolvent_norm_im {N : ℕ} {H : Matrix (Fin N) (Fin N) ℂ}
    (hH : H.IsHermitian) (lam : ℝ) (u : Fin N → ℂ) :
    |lam| * ∑ i : Fin N, ‖u i‖ ^ 2 ≤
      ‖hermitianInner u ((H - (Complex.I * (lam : ℂ)) • 1) *ᵥ u)‖ := by
  have hreal : (hermitianInner u (H *ᵥ u)).im = 0 := Complex.conj_eq_iff_im.mp
    ((hermitianInner_conj_symm u (H *ᵥ u)).trans (hermitianInner_hermitian_mulVec hH u u).symm)
  have huu : hermitianInner u u = ∑ i : Fin N, ((‖u i‖ ^ 2 : ℝ) : ℂ) := by
    simp only [hermitianInner_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_comm, Complex.mul_conj', ← Complex.ofReal_pow]
  have him : (hermitianInner u ((H - (Complex.I * (lam : ℂ)) • 1) *ᵥ u)).im =
      -lam * ∑ i : Fin N, ‖u i‖ ^ 2 := by
    have hmul : (H - (Complex.I * (lam : ℂ)) • 1) *ᵥ u =
        H *ᵥ u - (Complex.I * (lam : ℂ)) • u := by
      simp [Matrix.sub_mulVec, Matrix.smul_mulVec]
    have hsub : ∀ v w : Fin N → ℂ,
        hermitianInner u (v - w) = hermitianInner u v - hermitianInner u w :=
      fun v w ↦ by simp only [hermitianInner_apply, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    have hsm : ∀ (c : ℂ) (v : Fin N → ℂ), hermitianInner u (c • v) = c * hermitianInner u v :=
      fun c v ↦ by
        simp only [hermitianInner_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hsum_re : (∑ i : Fin N, ((‖u i‖ ^ 2 : ℝ) : ℂ)).re = ∑ i : Fin N, ‖u i‖ ^ 2 := by
      rw [Complex.re_sum]; simp only [Complex.ofReal_re]
    have hsum_im : (∑ i : Fin N, ((‖u i‖ ^ 2 : ℝ) : ℂ)).im = 0 := by
      rw [Complex.im_sum]; simp only [Complex.ofReal_im, Finset.sum_const_zero]
    rw [hmul, hsub, hsm, Complex.sub_im, hreal, huu, Complex.mul_im, hsum_re, hsum_im]
    simp
  calc |lam| * ∑ i : Fin N, ‖u i‖ ^ 2
      = |-lam| * |∑ i : Fin N, ‖u i‖ ^ 2| := by
        rw [abs_neg]; congr 1
        exact (abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).symm
    _ = |-lam * ∑ i : Fin N, ‖u i‖ ^ 2| := (abs_mul _ _).symm
    _ = |(hermitianInner u ((H - (Complex.I * (lam : ℂ)) • 1) *ᵥ u)).im| := by rw [him]
    _ ≤ ‖hermitianInner u ((H - (Complex.I * (lam : ℂ)) • 1) *ᵥ u)‖ := Complex.abs_im_le_norm _

/-- Invertibility and uniform $O(|\lambda|^{-1})$ entry bound for $(H - i\lambda I)^{-1}$ when
$H$ is Hermitian and $\lambda \neq 0$. -/
lemma hermitian_resolvent_isUnit_and_norm_le {N : ℕ} {H : Matrix (Fin N) (Fin N) ℂ}
    (hH : H.IsHermitian) {lam : ℝ} (hlam : lam ≠ 0) :
    IsUnit (H - (Complex.I * (lam : ℂ)) • (1 : Matrix (Fin N) (Fin N) ℂ)) ∧
      ∀ a b : Fin N,
        ‖((H - (Complex.I * (lam : ℂ)) • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹) a b‖ ≤ |lam|⁻¹ := by
  set M := H - (Complex.I * (lam : ℂ)) • (1 : Matrix (Fin N) (Fin N) ℂ)
  have hunit : IsUnit M := by
    rw [← Matrix.mulVec_injective_iff_isUnit]; intro u v huv; rw [← sub_eq_zero]
    have hle := hermitian_resolvent_norm_im hH lam (u - v)
    rw [show M *ᵥ (u - v) = 0 by rw [Matrix.mulVec_sub, huv, sub_self],
      show hermitianInner (u - v) 0 = 0 by simp [hermitianInner_apply], norm_zero] at hle
    have hsum0 : ∑ i : Fin N, ‖(u - v) i‖ ^ 2 = 0 := by
      nlinarith [abs_pos.mpr hlam,
        Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ sq_nonneg ‖(u - v) i‖]
    rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg _] at hsum0
    ext i; simpa using hsum0 i (Finset.mem_univ i)
  refine ⟨hunit, fun a b ↦ ?_⟩
  let u : Fin N → ℂ := M⁻¹ *ᵥ Pi.single b 1
  have hu : ∀ i, u i = M⁻¹ i b := fun i ↦ by simp [u]
  have hMu : M *ᵥ u = Pi.single b 1 := by
    calc M *ᵥ u = M *ᵥ (M⁻¹ *ᵥ Pi.single b 1) := rfl
      _ = (M * M⁻¹) *ᵥ Pi.single b 1 := Matrix.mulVec_mulVec _ _ _
      _ = Pi.single b 1 := by
          rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit),
            Matrix.one_mulVec]
  have hle := hermitian_resolvent_norm_im hH lam u
  rw [hMu, show hermitianInner u (Pi.single b 1) = starRingEnd ℂ (u b) by
    simp [hermitianInner_apply, Pi.single_apply], Complex.norm_conj] at hle
  have hbb_le : |lam| * ‖u b‖ ^ 2 ≤ ‖u b‖ := le_trans (mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖u i‖) (Finset.mem_univ b)) (abs_nonneg _)) hle
  have hub_le : ‖u b‖ ≤ |lam|⁻¹ := by
    by_cases h0 : ‖u b‖ = 0
    · rw [h0]; positivity
    · have hp : 0 < ‖u b‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      rw [inv_eq_one_div, le_div_iff₀ (abs_pos.mpr hlam)]
      nlinarith
  have hua_le : ‖u a‖ ^ 2 ≤ (|lam|⁻¹) ^ 2 := by
    have hpos : 0 < |lam| := abs_pos.mpr hlam
    have h1 : |lam| * ‖u a‖ ^ 2 ≤ |lam|⁻¹ := le_trans (mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖u i‖) (Finset.mem_univ a)) (abs_nonneg _))
      (le_trans hle hub_le)
    exact le_of_mul_le_mul_left (le_trans h1 (by field_simp [hpos.ne']; rfl)) hpos
  rw [← hu a]
  exact (Real.le_sqrt_of_sq_le hua_le).trans_eq (Real.sqrt_sq (by positivity))

/-- Nonvanishing determinant of `operatorResolventInv L ![lam, q 0, q 1, q 2]` when `L q` is
Hermitian and `lam ≠ 0`. -/
lemma hermitian_operatorResolventInv_det_ne_zero {N : ℕ}
    {L : Vec3R → Matrix (Fin N) (Fin N) ℂ} {q : Vec3R} (hH : (L q).IsHermitian)
    {lam : ℝ} (hlam : lam ≠ 0) :
    (operatorResolventInv L ![lam, q 0, q 1, q 2]).det ≠ 0 := by
  let x : Vec4R := ![lam, q 0, q 1, q 2]
  have hq : ![x 1, x 2, x 3] = q := by ext k; fin_cases k <;> rfl
  change (operatorResolventInv L x).det ≠ 0
  rw [operatorResolventInv_apply, hq]
  exact ((Matrix.isUnit_iff_isUnit_det _).mp
    (hermitian_resolvent_isUnit_and_norm_le hH hlam).1).ne_zero

/-- Coordinate partial derivatives of a locally Hermitian matrix-valued field are Hermitian. -/
lemma hermitian_matCoordDeriv_isHermitian {d N : ℕ} (j : Fin d)
    {L : (Fin d → ℝ) → Matrix (Fin N) (Fin N) ℂ} {q : Fin d → ℝ}
    (hH : (fun y ↦ (L y)ᴴ) =ᶠ[𝓝 q] L) :
    (matCoordDeriv j L q).IsHermitian := by
  change (matCoordDeriv j L q)ᴴ = matCoordDeriv j L q
  rw [← matCoordDeriv_conjTranspose j L q, matCoordDeriv_congr_nhds j hH]

/-! ### Vanishing 4D Divergence of the Resolvent Chern-Simons Current -/

/-- Vanishing 4D divergence $\sum_{i=0}^3 \partial_i J_i(x) = 0$ of the resolvent Chern-Simons
current whenever $M$ is entrywise $C^2$, $G_0$ is entrywise differentiable, and
$G_0 M = 1$ near $x$. -/
theorem div_resolventChernSimonsCurrent_eq_zero {N : ℕ}
    {M G₀ : Vec4R → Matrix (Fin N) (Fin N) ℂ} {x : Vec4R}
    (hM : ∀ a b, ContDiffAt ℝ 2 (fun y ↦ M y a b) x)
    (hG : ∀ a b, DifferentiableAt ℝ (fun y ↦ G₀ y a b) x)
    (hGM : (fun y ↦ G₀ y * M y) =ᶠ[𝓝 x] 1) :
    ∑ i : Fin 4, coordDeriv i (resolventChernSimonsCurrent M G₀ i) x = 0 := by
  let A : Fin 4 → Vec4R → Matrix (Fin N) (Fin N) ℂ :=
    fun j y ↦ resolventConnection (G₀ y) (matCoordDeriv j M y)
  let S : Fin 4 → Vec4R → ℂ := fun i y ↦ ∑ j, ∑ k, ∑ l,
    (leviCivita4 i j k l : ℂ) * (A j y * A k y * A l y).trace
  have hM1 : ∀ a b, DifferentiableAt ℝ (fun y ↦ M y a b) x :=
    fun a b ↦ (hM a b).differentiableAt (by norm_num)
  have hdM1 : ∀ j a b, DifferentiableAt ℝ (fun y ↦ matCoordDeriv j M y a b) x :=
    fun j a b ↦ differentiableAt_matCoordDeriv_entry j hM a b
  have hA1 : ∀ j a b, DifferentiableAt ℝ (fun y ↦ A j y a b) x := fun j a b ↦ by
    simp only [A, resolventConnection_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
    exact (DifferentiableAt.fun_sum fun m _ ↦ (hG a m).mul (hdM1 j m b)).const_mul _
  have htr_d : ∀ j k l : Fin 4,
      DifferentiableAt ℝ (fun y ↦ (A j y * A k y * A l y).trace) x :=
    fun j k l ↦ DifferentiableAt.fun_sum fun a _ ↦ by
      simp only [Matrix.diag_apply, Matrix.mul_apply, Finset.sum_mul]
      exact DifferentiableAt.fun_sum fun b _ ↦ DifferentiableAt.fun_sum fun c _ ↦
        ((hA1 j a c).mul (hA1 k c b)).mul (hA1 l b a)
  have hS1 : ∀ i : Fin 4, DifferentiableAt ℝ (S i) x := fun i ↦
    DifferentiableAt.fun_sum fun j _ ↦ DifferentiableAt.fun_sum fun k _ ↦
      DifferentiableAt.fun_sum fun l _ ↦ (htr_d j k l).const_mul _
  have hJ_im : ∀ i : Fin 4, coordDeriv i (resolventChernSimonsCurrent M G₀ i) x =
      ((24 * Real.pi ^ 2 : ℝ)⁻¹) * (coordDeriv i (S i) x).im := fun i ↦ by
    have him : DifferentiableAt ℝ (fun y ↦ (S i y).im) x :=
      Complex.imCLM.differentiableAt.comp x (hS1 i)
    rw [resolventChernSimonsCurrent_def, coordDeriv_const_mul i _ him, coordDeriv_apply,
      coordDeriv_apply, show (fun y ↦ (S i y).im) = Complex.imCLM ∘ S i from rfl,
      (Complex.imCLM.hasFDerivAt.comp x (hS1 i).hasFDerivAt).fderiv]; rfl
  simp_rw [hJ_im, ← Finset.mul_sum, ← Complex.im_sum]
  suffices hzero : (∑ i : Fin 4, coordDeriv i (S i) x) = 0 by rw [hzero, Complex.zero_im, mul_zero]
  have hdG : ∀ i : Fin 4, matCoordDeriv i G₀ x = -(G₀ x * matCoordDeriv i M x * G₀ x) :=
    fun i ↦ by
      have h0 : matCoordDeriv i (fun y ↦ G₀ y * M y) x = 0 := by
        rw [matCoordDeriv_congr_nhds i hGM,
          show matCoordDeriv i (1 : Vec4R → Matrix (Fin N) (Fin N) ℂ) x = 0 from
            matCoordDeriv_const i 1 x]
      rw [matCoordDeriv_mul i hG hM1] at h0
      calc matCoordDeriv i G₀ x
          = matCoordDeriv i G₀ x * (M x * G₀ x) := by
            rw [mul_eq_one_comm.mp hGM.self_of_nhds, Matrix.mul_one]
        _ = (matCoordDeriv i G₀ x * M x) * G₀ x := by simp [Matrix.mul_assoc]
        _ = -(G₀ x * matCoordDeriv i M x * G₀ x) := by
            rw [eq_neg_of_add_eq_zero_left h0]; simp [Matrix.mul_assoc]
  have hdA : ∀ i j : Fin 4, matCoordDeriv i (A j) x =
      Complex.I • (A i x * A j x) +
        Complex.I • (G₀ x * matCoordDeriv i (matCoordDeriv j M) x) :=
    fun i j ↦ by
      have hGM_d : ∀ a b, DifferentiableAt ℝ (fun y ↦ (G₀ y * matCoordDeriv j M y) a b) x :=
        fun a b ↦ by
          simp only [Matrix.mul_apply]
          exact DifferentiableAt.fun_sum fun m _ ↦ (hG a m).mul (hdM1 j m b)
      have hfun : A j = fun y ↦ Complex.I • (G₀ y * matCoordDeriv j M y) := by
        ext y a b; simp [A, resolventConnection_apply]
      rw [hfun, matCoordDeriv_smul i Complex.I hGM_d, matCoordDeriv_mul i hG (hdM1 j), hdG i]
      simp only [A, resolventConnection_apply, Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_smul,
        smul_add, smul_neg, smul_smul, Matrix.mul_assoc]
      congr 1
      rw [show Complex.I * (Complex.I * Complex.I) = -Complex.I by
        rw [← mul_assoc, Complex.I_mul_I]; ring, neg_smul]
  have hSi : ∀ i : Fin 4, coordDeriv i (S i) x = ∑ j, ∑ k, ∑ l, (leviCivita4 i j k l : ℂ) *
      ((matCoordDeriv i (A j) x * A k x * A l x).trace +
       (A j x * matCoordDeriv i (A k) x * A l x).trace +
       (A j x * A k x * matCoordDeriv i (A l) x).trace) := fun i ↦ by
    simp only [S]
    rw [coordDeriv_finset_sum Finset.univ i fun j _ ↦ DifferentiableAt.fun_sum fun k _ ↦
      DifferentiableAt.fun_sum fun l _ ↦ (htr_d j k l).const_mul _]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [coordDeriv_finset_sum Finset.univ i fun k _ ↦ DifferentiableAt.fun_sum fun l _ ↦
      (htr_d j k l).const_mul _]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [coordDeriv_finset_sum Finset.univ i fun l _ ↦ (htr_d j k l).const_mul _]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [coordDeriv_const_mul i _ (htr_d j k l), coordDeriv_matrix_trace i fun a b ↦ by
      simp only [Matrix.mul_apply, Finset.sum_mul]
      exact DifferentiableAt.fun_sum fun p _ ↦ DifferentiableAt.fun_sum fun q _ ↦
        ((hA1 j a q).mul (hA1 k q p)).mul (hA1 l p b)]
    have hjk : ∀ a b, DifferentiableAt ℝ (fun y ↦ (A j y * A k y) a b) x := fun a b ↦ by
      simp only [Matrix.mul_apply]
      exact DifferentiableAt.fun_sum fun m _ ↦ (hA1 j a m).mul (hA1 k m b)
    rw [matCoordDeriv_mul i hjk (hA1 l), matCoordDeriv_mul i (hA1 j) (hA1 k)]
    simp [Matrix.add_mul, Matrix.mul_assoc, Matrix.trace_add, add_assoc]
  simp_rw [hSi, mul_add, Finset.sum_add_distrib]
  have hperm : ∀ (σ : Equiv.Perm (Fin 4)), Equiv.Perm.sign σ = 1 →
      ∀ g h : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℂ,
      (∀ i j k l, g (![i, j, k, l] (σ 0)) (![i, j, k, l] (σ 1))
        (![i, j, k, l] (σ 2)) (![i, j, k, l] (σ 3)) = h i j k l) →
      (∑ i, ∑ j, ∑ k, ∑ l, (leviCivita4 i j k l : ℂ) * g i j k l) =
      ∑ i, ∑ j, ∑ k, ∑ l, (leviCivita4 i j k l : ℂ) * h i j k l := fun σ hσ g h hgh ↦ by
    have hs := sum_leviCivita4_perm_self σ g
    rw [hσ] at hs
    simp only [Units.val_one, Int.cast_one, one_mul] at hs
    exact hs.trans (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by rw [hgh])
  have ht2 : (∑ i, ∑ j, ∑ k, ∑ l, (leviCivita4 i j k l : ℂ) *
        (A j x * matCoordDeriv i (A k) x * A l x).trace) =
      ∑ i, ∑ j, ∑ k, ∑ l, (leviCivita4 i j k l : ℂ) *
        (matCoordDeriv i (A j) x * A k x * A l x).trace := by
    let σ : Equiv.Perm (Fin 4) := Equiv.swap 1 3 * Equiv.swap 2 3
    refine hperm σ (by simp [σ, Equiv.Perm.sign_swap (by decide : (1 : Fin 4) ≠ 3),
      Equiv.Perm.sign_swap (by decide : (2 : Fin 4) ≠ 3)]) _ _ fun i j k l ↦ ?_
    rw [(by decide : σ 0 = 0), (by decide : σ 1 = 3),
      (by decide : σ 2 = 1), (by decide : σ 3 = 2)]
    exact (Matrix.trace_mul_cycle (matCoordDeriv i (A j) x) (A k x) (A l x)).symm
  have ht3 : (∑ i, ∑ j, ∑ k, ∑ l, (leviCivita4 i j k l : ℂ) *
        (A j x * A k x * matCoordDeriv i (A l) x).trace) =
      ∑ i, ∑ j, ∑ k, ∑ l, (leviCivita4 i j k l : ℂ) *
        (matCoordDeriv i (A j) x * A k x * A l x).trace := by
    let σ : Equiv.Perm (Fin 4) := Equiv.swap 1 2 * Equiv.swap 2 3
    refine hperm σ (by simp [σ, Equiv.Perm.sign_swap (by decide : (1 : Fin 4) ≠ 2),
      Equiv.Perm.sign_swap (by decide : (2 : Fin 4) ≠ 3)]) _ _ fun i j k l ↦ ?_
    rw [(by decide : σ 0 = 0), (by decide : σ 1 = 2),
      (by decide : σ 2 = 3), (by decide : σ 3 = 1)]
    exact Matrix.trace_mul_cycle (A k x) (A l x) (matCoordDeriv i (A j) x)
  have h1t : (∑ i, ∑ j, ∑ k, ∑ l, (leviCivita4 i j k l : ℂ) *
      (matCoordDeriv i (A j) x * A k x * A l x).trace) = 0 := by
    have hs : ∀ i j k l, (matCoordDeriv i (A j) x * A k x * A l x).trace =
        Complex.I * (A i x * A j x * A k x * A l x).trace +
        Complex.I * (G₀ x * matCoordDeriv i (matCoordDeriv j M) x * A k x * A l x).trace :=
      fun i j k l ↦ by
        rw [hdA i j, Matrix.add_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul,
          Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul,
          Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
    simp_rw [hs, mul_add, Finset.sum_add_distrib, ← mul_assoc, mul_comm _ Complex.I, mul_assoc,
      ← Finset.mul_sum]
    have hq0 := leviCivita4_quartic_eq_zero fun m ↦ A m x
    simp only [Matrix.mul_assoc] at hq0
    rw [hq0, mul_zero, zero_add]
    have hsym : (∑ i, ∑ j, ∑ k, ∑ l, (leviCivita4 i j k l : ℂ) *
        (G₀ x * matCoordDeriv i (matCoordDeriv j M) x * A k x * A l x).trace) = 0 := by
      have h := sum_leviCivita4_perm_self (Equiv.swap 0 1) fun i j k l ↦
        (G₀ x * matCoordDeriv i (matCoordDeriv j M) x * A k x * A l x).trace
      rw [Equiv.Perm.sign_swap (by decide : (0 : Fin 4) ≠ 1),
        (by decide : Equiv.swap (0 : Fin 4) 1 0 = 1),
        (by decide : Equiv.swap (0 : Fin 4) 1 1 = 0),
        (by decide : Equiv.swap (0 : Fin 4) 1 2 = 2),
        (by decide : Equiv.swap (0 : Fin 4) 1 3 = 3)] at h
      have heq : ∀ i j k l, (G₀ x * matCoordDeriv (![i, j, k, l] 1)
            (matCoordDeriv (![i, j, k, l] 0) M) x *
            A (![i, j, k, l] 2) x * A (![i, j, k, l] 3) x).trace =
          (G₀ x * matCoordDeriv i (matCoordDeriv j M) x * A k x * A l x).trace :=
        fun i j k l ↦ by
          change (G₀ x * matCoordDeriv j (matCoordDeriv i M) x * A k x * A l x).trace = _
          rw [matCoordDeriv_comm j i hM]
      simp_rw [heq] at h; push_cast at h; linear_combination (1 / 2 : ℂ) * h
    simp only [Matrix.mul_assoc] at hsym
    rw [hsym, mul_zero]
  rw [ht2, ht3, h1t, add_zero, add_zero]

/-! ### Regularity and Derivatives of `operatorResolventInv` and its Chern-Simons Current -/

/-- Entrywise $C^n$ regularity of `operatorResolventInv L` at $x$ from entrywise $C^n$
regularity of $L$ at $(x_1, x_2, x_3)$. -/
lemma contDiffAt_operatorResolventInv {N : ℕ} {n : WithTop ℕ∞}
    {L : Vec3R → Matrix (Fin N) (Fin N) ℂ} {x : Vec4R}
    (hL : ∀ a b, ContDiffAt ℝ n (fun q ↦ L q a b) ![x 1, x 2, x 3]) (a b : Fin N) :
    ContDiffAt ℝ n (fun y ↦ operatorResolventInv L y a b) x := by
  have hpi : ContDiff ℝ n (fun y : Vec4R ↦ ![y 1, y 2, y 3]) := contDiff_pi.mpr fun k ↦ by
    fin_cases k <;> exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) _).contDiff
  have hL4 : ContDiffAt ℝ n (fun y : Vec4R ↦ L ![y 1, y 2, y 3] a b) x :=
    show ContDiffAt ℝ n ((fun q ↦ L q a b) ∘ fun y : Vec4R ↦ ![y 1, y 2, y 3]) x from
      (hL a b).comp x hpi.contDiffAt
  have hlam : ContDiffAt ℝ n (fun y : Vec4R ↦
      ((Complex.I * (y 0 : ℂ)) • (1 : Matrix (Fin N) (Fin N) ℂ)) a b) x := by
    have hp0 : ContDiff ℝ n (fun y : Vec4R ↦ (y 0 : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 0).contDiff
    exact (((contDiffAt_const (c := Complex.I)).mul hp0.contDiffAt).mul
      (contDiffAt_const (c := (1 : Matrix (Fin N) (Fin N) ℂ) a b))).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by simp [Matrix.smul_apply, smul_eq_mul])
  exact hL4.sub hlam

/-- Coordinate partial derivatives of `operatorResolventInv L` with respect to
$(\lambda, X, k_x, k)$. -/
lemma matCoordDeriv_operatorResolventInv {N : ℕ}
    {L : Vec3R → Matrix (Fin N) (Fin N) ℂ} {x : Vec4R}
    (hL : ∀ a b, DifferentiableAt ℝ (fun q ↦ L q a b) ![x 1, x 2, x 3]) :
    matCoordDeriv 0 (operatorResolventInv L) x = -Complex.I • (1 : Matrix (Fin N) (Fin N) ℂ) ∧
      matCoordDeriv 1 (operatorResolventInv L) x = matCoordDeriv 0 L ![x 1, x 2, x 3] ∧
      matCoordDeriv 2 (operatorResolventInv L) x = matCoordDeriv 1 L ![x 1, x 2, x 3] ∧
      matCoordDeriv 3 (operatorResolventInv L) x = matCoordDeriv 2 L ![x 1, x 2, x 3] := by
  have hpi : DifferentiableAt ℝ (fun y : Vec4R ↦ ![y 1, y 2, y 3]) x :=
    differentiableAt_pi.mpr fun k ↦ by
      fin_cases k <;> exact (ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin 4 ↦ ℝ) _).differentiableAt
  have hM : ∀ a b, DifferentiableAt ℝ (fun y ↦ operatorResolventInv L y a b) x := fun a b ↦ by
    have hL4 : DifferentiableAt ℝ (fun y : Vec4R ↦ L ![y 1, y 2, y 3] a b) x :=
      show DifferentiableAt ℝ ((fun q ↦ L q a b) ∘ fun y : Vec4R ↦ ![y 1, y 2, y 3]) x from
        (hL a b).comp x hpi
    have hp0 : DifferentiableAt ℝ (fun y : Vec4R ↦ (y 0 : ℂ)) x :=
      Complex.ofRealCLM.differentiableAt.comp x (ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin 4 ↦ ℝ) 0).differentiableAt
    exact hL4.sub ((hp0.const_mul Complex.I).mul_const ((1 : Matrix (Fin N) (Fin N) ℂ) a b))
  have hsp : ∀ (m : Fin 3), matCoordDeriv m.succ (operatorResolventInv L) x =
      matCoordDeriv m L ![x 1, x 2, x 3] := fun m ↦ by
    ext a b
    have hl : HasDerivAt (fun t : ℝ ↦ ![x 1, x 2, x 3] + t • stdBasis m) (stdBasis m) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (stdBasis m)).const_add ![x 1, x 2, x 3]
    have hf : HasFDerivAt (fun q ↦ L q a b) (fderiv ℝ (fun q ↦ L q a b) ![x 1, x 2, x 3])
        (![x 1, x 2, x 3] + (0 : ℝ) • stdBasis m) := by
      simpa using (hL a b).hasFDerivAt
    have hsub : HasDerivAt (fun t : ℝ ↦ L (![x 1, x 2, x 3] + t • stdBasis m) a b)
        (matCoordDeriv m L ![x 1, x 2, x 3] a b) 0 := by
      rw [matCoordDeriv_apply, coordDeriv_apply]; exact hf.comp_hasDerivAt 0 hl
    have hshift : ∀ t : ℝ,
        ![(x + t • stdBasis m.succ) 1, (x + t • stdBasis m.succ) 2,
          (x + t • stdBasis m.succ) 3] = ![x 1, x 2, x 3] + t • stdBasis m := by
      intro t; ext k; fin_cases m <;> fin_cases k <;> simp [stdBasis_apply]
    have hx0 : ∀ t : ℝ, (x + t • stdBasis m.succ) 0 = x 0 := by
      intro t; fin_cases m <;> simp [stdBasis_apply]
    have hfun : (fun t : ℝ ↦ operatorResolventInv L (x + t • stdBasis m.succ) a b) =
        fun t : ℝ ↦ L (![x 1, x 2, x 3] + t • stdBasis m) a b -
          Complex.I * (x 0 : ℂ) * (1 : Matrix (Fin N) (Fin N) ℂ) a b := by
      ext t; simp only [operatorResolventInv_apply, Matrix.sub_apply, Matrix.smul_apply,
        smul_eq_mul]
      rw [hshift t, hx0 t]
    have hd : HasDerivAt (fun t : ℝ ↦ operatorResolventInv L (x + t • stdBasis m.succ) a b)
        (matCoordDeriv m L ![x 1, x 2, x 3] a b) 0 := by
      rw [hfun]; exact (hsub.sub_const _).congr_deriv (by simp)
    rw [matCoordDeriv_apply]
    exact coordDeriv_eq_of_hasDerivAt_line (hM a b) m.succ hd
  refine ⟨?_, hsp 0, hsp 1, hsp 2⟩
  ext a b
  have h0 : (fun t : ℝ ↦ operatorResolventInv L (x + t • stdBasis 0) a b) =
      fun t : ℝ ↦ L ![x 1, x 2, x 3] a b - Complex.I * ((x 0 : ℂ) + (t : ℂ)) *
        (1 : Matrix (Fin N) (Fin N) ℂ) a b := by
    ext t; simp [operatorResolventInv_apply, stdBasis_apply, Matrix.smul_apply, smul_eq_mul]
  have hd : HasDerivAt (fun t : ℝ ↦ operatorResolventInv L (x + t • stdBasis 0) a b)
      (-Complex.I * (1 : Matrix (Fin N) (Fin N) ℂ) a b) 0 := by
    rw [h0]
    have h := (hasDerivAt_const 0 (L ![x 1, x 2, x 3] a b)).sub
      ((((Complex.ofRealCLM.hasDerivAt).const_add (x 0 : ℂ)).const_mul Complex.I).mul_const
        ((1 : Matrix (Fin N) (Fin N) ℂ) a b))
    exact h.congr_deriv (by simp)
  simpa [matCoordDeriv_apply] using coordDeriv_eq_of_hasDerivAt_line (hM a b) 0 hd

/-- Continuous differentiability ($C^1$) of the inverted resolvent Chern-Simons current when
$L$ is entrywise $C^2$ and $(L - i x_0 I)(x)$ is invertible. -/
lemma contDiffAt_resolventChernSimonsCurrent_inv {N : ℕ}
    {L : Vec3R → Matrix (Fin N) (Fin N) ℂ} {x : Vec4R}
    (hL : ∀ a b, ContDiffAt ℝ 2 (fun q ↦ L q a b) ![x 1, x 2, x 3])
    (hdet : (operatorResolventInv L x).det ≠ 0) (i : Fin 4) :
    ContDiffAt ℝ 1 (resolventChernSimonsCurrent (operatorResolventInv L)
      (fun y ↦ (operatorResolventInv L y)⁻¹) i) x := by
  let M := operatorResolventInv L
  let G₀ := fun y ↦ (M y)⁻¹
  have hM2 : ∀ a b, ContDiffAt ℝ 2 (fun y ↦ M y a b) x := contDiffAt_operatorResolventInv hL
  have hG1 : ∀ a b, ContDiffAt ℝ 1 (fun y ↦ G₀ y a b) x := fun a b ↦
    contDiffAt_matrix_inv_entry (fun p q ↦ (hM2 p q).of_le (by norm_num)) hdet a b
  have hdM1 : ∀ j a b, ContDiffAt ℝ 1 (fun y ↦ matCoordDeriv j M y a b) x := fun j a b ↦ by
    have hf : (fun y ↦ matCoordDeriv j M y a b) =
        fun y ↦ fderiv ℝ (fun z ↦ M z a b) y (stdBasis j) :=
      funext fun y ↦ by simp [matCoordDeriv_apply, coordDeriv_apply]
    rw [hf]
    exact ((ContinuousLinearMap.apply ℝ ℂ (stdBasis j)).contDiff.contDiffAt).comp _
      ((hM2 a b).fderiv_right (m := 1) (by norm_num))
  have hA1 : ∀ j a b,
      ContDiffAt ℝ 1 (fun y ↦ resolventConnection (G₀ y) (matCoordDeriv j M y) a b) x :=
    fun j a b ↦ by
      simp only [resolventConnection_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
      exact contDiffAt_const.mul (ContDiffAt.sum fun m _ ↦ (hG1 a m).mul (hdM1 j m b))
  rw [resolventChernSimonsCurrent_def]
  refine contDiffAt_const.mul ?_
  let S : Vec4R → ℂ := fun y ↦ ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4,
    (leviCivita4 i j k l : ℂ) * (resolventConnection (G₀ y) (matCoordDeriv j M y) *
      resolventConnection (G₀ y) (matCoordDeriv k M y) *
      resolventConnection (G₀ y) (matCoordDeriv l M y)).trace
  change ContDiffAt ℝ 1 (Complex.imCLM ∘ S) x
  refine Complex.imCLM.contDiff.contDiffAt.comp x ?_
  refine ContDiffAt.sum fun j _ ↦ ContDiffAt.sum fun k _ ↦ ContDiffAt.sum fun l _ ↦
    contDiffAt_const.mul (ContDiffAt.sum fun a _ ↦ ?_)
  simp only [Matrix.diag_apply, Matrix.mul_apply, Finset.sum_mul]
  exact ContDiffAt.sum fun b _ ↦ ContDiffAt.sum fun c _ ↦
    ((hA1 j a c).mul (hA1 k c b)).mul (hA1 l b a)

/-- Vanishing 4D divergence of the inverted resolvent Chern-Simons current when $L$ is entrywise
$C^2$ and $(L - i x_0 I)(x)$ is invertible. -/
lemma div_resolventChernSimonsCurrent_inv_eq_zero {N : ℕ}
    {L : Vec3R → Matrix (Fin N) (Fin N) ℂ} {x : Vec4R}
    (hL : ∀ a b, ContDiffAt ℝ 2 (fun q ↦ L q a b) ![x 1, x 2, x 3])
    (hdet : (operatorResolventInv L x).det ≠ 0) :
    ∑ i : Fin 4, coordDeriv i (resolventChernSimonsCurrent (operatorResolventInv L)
      (fun y ↦ (operatorResolventInv L y)⁻¹) i) x = 0 := by
  let M := operatorResolventInv L
  have hM2 : ∀ a b, ContDiffAt ℝ 2 (fun y ↦ M y a b) x := contDiffAt_operatorResolventInv hL
  have hM1 : ∀ a b, DifferentiableAt ℝ (fun y ↦ M y a b) x :=
    fun a b ↦ (hM2 a b).differentiableAt (by norm_num)
  have hG : ∀ a b, DifferentiableAt ℝ (fun y ↦ (M y)⁻¹ a b) x :=
    differentiableAt_matrix_inv_entry hM1 hdet
  have hdet_nhds : ∀ᶠ y in 𝓝 x, (M y).det ≠ 0 :=
    ((contDiffAt_matrix_det hM2).continuousAt).eventually_ne hdet
  have hGM : (fun y ↦ (M y)⁻¹ * M y) =ᶠ[𝓝 x] 1 :=
    hdet_nhds.mono fun y hy ↦ Matrix.nonsing_inv_mul (M y) (Ne.isUnit hy)
  exact div_resolventChernSimonsCurrent_eq_zero hM2 hG hGM

private lemma continuousAt_finset_sum' {α E ι : Type*} [TopologicalSpace α]
    [AddCommMonoid E] [TopologicalSpace E] [ContinuousAdd E] (s : Finset ι)
    {f : ι → α → E} {x : α} (hf : ∀ i ∈ s, ContinuousAt (f i) x) :
    ContinuousAt (fun y ↦ ∑ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousAt_const]
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Continuity of the inverted resolvent Chern-Simons current when $L$ is entrywise $C^1$ near
$(x_1, x_2, x_3)$ and $(L - i x_0 I)(x)$ is invertible. -/
lemma continuousAt_resolventChernSimonsCurrent_inv {N : ℕ}
    {L : Vec3R → Matrix (Fin N) (Fin N) ℂ} {x : Vec4R}
    (hL : ∀ a b, ContDiffAt ℝ 1 (fun q ↦ L q a b) ![x 1, x 2, x 3])
    (hdet : (operatorResolventInv L x).det ≠ 0) (i : Fin 4) :
    ContinuousAt (resolventChernSimonsCurrent (operatorResolventInv L)
      (fun y ↦ (operatorResolventInv L y)⁻¹) i) x := by
  let M := operatorResolventInv L
  let G₀ := fun y ↦ (M y)⁻¹
  have hM1 : ∀ a b, ContDiffAt ℝ 1 (fun y ↦ M y a b) x := contDiffAt_operatorResolventInv hL
  have hG0 : ∀ a b, ContinuousAt (fun y ↦ G₀ y a b) x := fun a b ↦
    (contDiffAt_matrix_inv_entry hM1 hdet a b).continuousAt
  have hdM0 : ∀ j a b, ContinuousAt (fun y ↦ matCoordDeriv j M y a b) x := fun j a b ↦ by
    have hf : (fun y ↦ matCoordDeriv j M y a b) =
        fun y ↦ fderiv ℝ (fun z ↦ M z a b) y (stdBasis j) :=
      funext fun y ↦ by simp [matCoordDeriv_apply, coordDeriv_apply]
    rw [hf]
    exact ((ContinuousLinearMap.apply ℝ ℂ (stdBasis j)).continuous.continuousAt).comp
      ((hM1 a b).continuousAt_fderiv one_ne_zero)
  have hA0 : ∀ j a b, ContinuousAt
      (fun y ↦ resolventConnection (G₀ y) (matCoordDeriv j M y) a b) x := fun j a b ↦ by
    simp only [resolventConnection_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
    exact continuousAt_const.mul (continuousAt_finset_sum' _ fun m _ ↦ (hG0 a m).mul (hdM0 j m b))
  rw [resolventChernSimonsCurrent_def]
  refine continuousAt_const.mul ?_
  let S : Vec4R → ℂ := fun y ↦ ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4,
    (leviCivita4 i j k l : ℂ) * (resolventConnection (G₀ y) (matCoordDeriv j M y) *
      resolventConnection (G₀ y) (matCoordDeriv k M y) *
      resolventConnection (G₀ y) (matCoordDeriv l M y)).trace
  change ContinuousAt (Complex.imCLM ∘ S) x
  refine Complex.imCLM.continuous.continuousAt.comp ?_
  refine continuousAt_finset_sum' _ fun j _ ↦ continuousAt_finset_sum' _ fun k _ ↦
    continuousAt_finset_sum' _ fun l _ ↦
      continuousAt_const.mul (continuousAt_finset_sum' _ fun a _ ↦ ?_)
  simp only [Matrix.diag_apply, Matrix.mul_apply, Finset.sum_mul]
  exact continuousAt_finset_sum' _ fun b _ ↦ continuousAt_finset_sum' _ fun c _ ↦
    ((hA0 j a c).mul (hA0 k c b)).mul (hA0 l b a)

/-! ### Resolvent Decay Bounds in Frequency $\lambda$ -/

private noncomputable def matFrobSq {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  ∑ a : Fin N, ∑ b : Fin N, ‖M a b‖ ^ 2

private lemma matFrobSq_mul_le {N : ℕ} (X Y : Matrix (Fin N) (Fin N) ℂ) :
    matFrobSq (X * Y) ≤ matFrobSq X * matFrobSq Y := by
  simp only [matFrobSq, Matrix.mul_apply]
  calc ∑ a : Fin N, ∑ c : Fin N, ‖∑ b : Fin N, X a b * Y b c‖ ^ 2
      ≤ ∑ a : Fin N, ∑ c : Fin N, (∑ b : Fin N, ‖X a b‖ * ‖Y b c‖) ^ 2 := by
        refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun c _ ↦ ?_
        have h1 : ‖∑ b : Fin N, X a b * Y b c‖ ≤ ∑ b : Fin N, ‖X a b‖ * ‖Y b c‖ :=
          (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun b _ ↦ norm_mul _ _)
        nlinarith [norm_nonneg (∑ b : Fin N, X a b * Y b c), h1]
    _ ≤ ∑ a : Fin N, ∑ c : Fin N, (∑ b : Fin N, ‖X a b‖ ^ 2) * (∑ b : Fin N, ‖Y b c‖ ^ 2) := by
        refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun c _ ↦ ?_
        exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun b ↦ ‖X a b‖) (fun b ↦ ‖Y b c‖)
    _ = (∑ a : Fin N, ∑ b : Fin N, ‖X a b‖ ^ 2) * (∑ b : Fin N, ∑ c : Fin N, ‖Y b c‖ ^ 2) := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
        rw [Finset.sum_comm (f := fun c b ↦ ‖Y b c‖ ^ 2)]

private lemma norm_trace_mul_sq_le {N : ℕ} (X Y : Matrix (Fin N) (Fin N) ℂ) :
    ‖(X * Y).trace‖ ^ 2 ≤ matFrobSq X * matFrobSq Y := by
  have h1 : ‖(X * Y).trace‖ ≤ ∑ p : Fin N × Fin N, ‖X p.1 p.2‖ * ‖Y p.2 p.1‖ := by
    rw [Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
    exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun b _ ↦ norm_mul _ _)
  have h2 : (∑ p : Fin N × Fin N, ‖X p.1 p.2‖ * ‖Y p.2 p.1‖) ^ 2 ≤
      matFrobSq X * matFrobSq Y := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N × Fin N))
      (fun p ↦ ‖X p.1 p.2‖) (fun p ↦ ‖Y p.2 p.1‖)
    have hx : (∑ p : Fin N × Fin N, ‖X p.1 p.2‖ ^ 2) = matFrobSq X := by
      simp [matFrobSq, Fintype.sum_prod_type]
    have hy : (∑ p : Fin N × Fin N, ‖Y p.2 p.1‖ ^ 2) = matFrobSq Y := by
      simp only [matFrobSq, Fintype.sum_prod_type]; exact Finset.sum_comm
    simpa [hx, hy] using hcs
  have hnn : 0 ≤ ‖(X * Y).trace‖ := norm_nonneg _
  nlinarith

private lemma matFrobSq_nonneg {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) : 0 ≤ matFrobSq M :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma matFrobSq_resolvent_mul_le {N : ℕ} {H : Matrix (Fin N) (Fin N) ℂ}
    (hH : H.IsHermitian) {lam : ℝ} (hlam : lam ≠ 0) (B : Matrix (Fin N) (Fin N) ℂ) :
    matFrobSq ((H - (Complex.I * (lam : ℂ)) • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹ * B) ≤
      |lam|⁻¹ ^ 2 * matFrobSq B := by
  set M := H - (Complex.I * (lam : ℂ)) • (1 : Matrix (Fin N) (Fin N) ℂ)
  have hunit : IsUnit M := (hermitian_resolvent_isUnit_and_norm_le hH hlam).1
  have hcol : ∀ b : Fin N, ∑ a : Fin N, ‖(M⁻¹ * B) a b‖ ^ 2 ≤
      |lam|⁻¹ ^ 2 * ∑ a : Fin N, ‖B a b‖ ^ 2 := fun b ↦ by
    let u : Fin N → ℂ := fun a ↦ (M⁻¹ * B) a b
    let v : Fin N → ℂ := fun a ↦ B a b
    have huv : M *ᵥ u = v := by
      have hu : u = M⁻¹ *ᵥ v := by ext a; simp [u, v, Matrix.mulVec, dotProduct, Matrix.mul_apply]
      calc M *ᵥ u = M *ᵥ (M⁻¹ *ᵥ v) := by rw [hu]
        _ = (M * M⁻¹) *ᵥ v := Matrix.mulVec_mulVec _ _ _
        _ = v := by
            rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit),
              Matrix.one_mulVec]
    have hle := hermitian_resolvent_norm_im hH lam u
    rw [huv] at hle
    have hinner : ‖hermitianInner u v‖ ≤ ∑ a : Fin N, ‖u a‖ * ‖v a‖ := by
      simp only [hermitianInner_apply]
      exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun a _ ↦ by
        rw [norm_mul, Complex.norm_conj])
    have hsq : |lam| ^ 2 * (∑ a : Fin N, ‖u a‖ ^ 2) ^ 2 ≤
        (∑ a : Fin N, ‖u a‖ ^ 2) * (∑ a : Fin N, ‖v a‖ ^ 2) := by
      have h0 : 0 ≤ |lam| * ∑ a : Fin N, ‖u a‖ ^ 2 := by positivity
      have h1 : (|lam| * ∑ a : Fin N, ‖u a‖ ^ 2) ^ 2 ≤ (∑ a : Fin N, ‖u a‖ * ‖v a‖) ^ 2 := by
        nlinarith [hle.trans hinner]
      calc |lam| ^ 2 * (∑ a : Fin N, ‖u a‖ ^ 2) ^ 2 = (|lam| * ∑ a : Fin N, ‖u a‖ ^ 2) ^ 2 := by
            ring
        _ ≤ (∑ a : Fin N, ‖u a‖ ^ 2) * (∑ a : Fin N, ‖v a‖ ^ 2) :=
            h1.trans (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun a ↦ ‖u a‖) (fun a ↦ ‖v a‖))
    by_cases hu0 : ∑ a : Fin N, ‖u a‖ ^ 2 = 0
    · dsimp only [u] at hu0; rw [hu0]; positivity
    · have hupos : 0 < ∑ a : Fin N, ‖u a‖ ^ 2 :=
        lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Ne.symm hu0)
      have hdiv : |lam| ^ 2 * ∑ a : Fin N, ‖u a‖ ^ 2 ≤ ∑ a : Fin N, ‖v a‖ ^ 2 := by nlinarith
      have hlam_pos : 0 < |lam| := abs_pos.mpr hlam
      calc ∑ a : Fin N, ‖(M⁻¹ * B) a b‖ ^ 2
          = |lam|⁻¹ ^ 2 * (|lam| ^ 2 * ∑ a : Fin N, ‖u a‖ ^ 2) := by
            dsimp only [u]; field_simp [hlam_pos.ne']
        _ ≤ |lam|⁻¹ ^ 2 * ∑ a : Fin N, ‖B a b‖ ^ 2 := mul_le_mul_of_nonneg_left hdiv (by positivity)
  rw [matFrobSq, matFrobSq, Finset.sum_comm (f := fun a b ↦ ‖(M⁻¹ * B) a b‖ ^ 2),
    Finset.sum_comm (f := fun a b ↦ ‖B a b‖ ^ 2), Finset.mul_sum]
  exact Finset.sum_le_sum fun b _ ↦ hcol b

/-- Cubic decay bound $O(|\lambda|^{-3})$ for the inverted resolvent Chern-Simons current
for a Hermitian operator $L$ with bounded first derivatives at $q$. -/
theorem resolventChernSimonsCurrent_inv_norm_le_cubic {N : ℕ}
    {L : Vec3R → Matrix (Fin N) (Fin N) ℂ} {q : Vec3R} {C_L lam : ℝ}
    (hH : (L q).IsHermitian) (hL : ∀ a b, DifferentiableAt ℝ (fun y ↦ L y a b) q)
    (hbound : ∀ j : Fin 3, ∀ a b : Fin N, ‖matCoordDeriv j L q a b‖ ≤ C_L)
    (hlam : lam ≠ 0) (i : Fin 4) :
    |resolventChernSimonsCurrent (operatorResolventInv L)
      (fun y ↦ (operatorResolventInv L y)⁻¹) i ![lam, q 0, q 1, q 2]| ≤
      (24 * Real.pi ^ 2)⁻¹ * (64 * (N : ℝ) ^ 5 * (max 1 C_L) ^ 3) * (|lam|⁻¹ ^ 3) := by
  let x : Vec4R := ![lam, q 0, q 1, q 2]
  have hqx : ![x 1, x 2, x 3] = q := by ext k; fin_cases k <;> rfl
  have hdM := matCoordDeriv_operatorResolventInv (hqx ▸ hL : _)
  rw [hqx] at hdM
  let M := operatorResolventInv L
  let G₀ : Matrix (Fin N) (Fin N) ℂ := (M x)⁻¹
  have hG₀ : G₀ = (L q - (Complex.I * (lam : ℂ)) • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹ := by
    dsimp [G₀, M]; rw [operatorResolventInv_apply, hqx]; rfl
  let A : Fin 4 → Matrix (Fin N) (Fin N) ℂ :=
    fun j ↦ resolventConnection G₀ (matCoordDeriv j M x)
  have hF_smul : ∀ X : Matrix (Fin N) (Fin N) ℂ, matFrobSq (Complex.I • X) = matFrobSq X :=
    fun X ↦ by simp [matFrobSq, Matrix.smul_apply, smul_eq_mul]
  have hL_frob : ∀ m : Fin 3, matFrobSq (matCoordDeriv m L q) ≤ ((N : ℝ) * max 1 C_L) ^ 2 := by
    intro m
    calc matFrobSq (matCoordDeriv m L q)
        ≤ ∑ _a : Fin N, ∑ _b : Fin N, (max 1 C_L) ^ 2 := by
          refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ ?_
          have hb := (hbound m a b).trans (le_max_right 1 C_L)
          nlinarith [norm_nonneg (matCoordDeriv m L q a b), hb]
      _ = ((N : ℝ) * max 1 C_L) ^ 2 := by simp; ring
  have hF_A : ∀ j : Fin 4, matFrobSq (A j) ≤ ((N : ℝ) * max 1 C_L * |lam|⁻¹) ^ 2 := fun j ↦ by
    dsimp only [A]
    rw [resolventConnection_apply, hF_smul, hG₀]
    refine (matFrobSq_resolvent_mul_le hH hlam _).trans ?_
    have hM_bound : matFrobSq (matCoordDeriv j M x) ≤ ((N : ℝ) * max 1 C_L) ^ 2 := by
      fin_cases j <;> dsimp
      · rw [hdM.1]
        have h1 : matFrobSq (-Complex.I • (1 : Matrix (Fin N) (Fin N) ℂ)) = (N : ℝ) := by
          simp only [matFrobSq, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
          have hent : ∀ a b : Fin N, ‖-Complex.I * (if a = b then (1 : ℂ) else 0)‖ ^ 2 =
              if a = b then 1 else 0 := fun a b ↦ by split_ifs <;> simp
          simp_rw [hent]; simp
        rw [h1]
        rcases Nat.eq_zero_or_pos N with rfl | hN
        · simp
        · have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
          have hprod : (N : ℝ) ≤ (N : ℝ) * max 1 C_L :=
            le_mul_of_one_le_right (by positivity) (le_max_left _ _)
          nlinarith
      · rw [hdM.2.1]; exact hL_frob 0
      · rw [hdM.2.2.1]; exact hL_frob 1
      · rw [hdM.2.2.2]; exact hL_frob 2
    exact (mul_le_mul_of_nonneg_left hM_bound (by positivity)).trans_eq (by ring)
  have htr : ∀ j k l : Fin 4,
      ‖(A j * A k * A l).trace‖ ≤ (N : ℝ) ^ 3 * (max 1 C_L) ^ 3 * (|lam|⁻¹ ^ 3) := fun j k l ↦ by
    have hsq : ‖(A j * A k * A l).trace‖ ^ 2 ≤
        ((N : ℝ) ^ 3 * (max 1 C_L) ^ 3 * (|lam|⁻¹ ^ 3)) ^ 2 := by
      have h1 := (norm_trace_mul_sq_le (A j * A k) (A l)).trans
        (mul_le_mul_of_nonneg_right (matFrobSq_mul_le (A j) (A k)) (matFrobSq_nonneg _))
      have h2 := mul_le_mul (mul_le_mul (hF_A j) (hF_A k) (matFrobSq_nonneg _)
        (by positivity)) (hF_A l) (matFrobSq_nonneg _) (by positivity)
      exact h1.trans (h2.trans_eq (by ring))
    have hC1 : 0 ≤ max 1 C_L := le_trans zero_le_one (le_max_left 1 C_L)
    have hrhs : 0 ≤ (N : ℝ) ^ 3 * (max 1 C_L) ^ 3 * (|lam|⁻¹ ^ 3) := by positivity
    nlinarith [norm_nonneg (A j * A k * A l).trace]
  have hlevi : ∀ j k l : Fin 4, ‖(leviCivita4 i j k l : ℂ)‖ ≤ 1 := fun j k l ↦ by
    rw [Complex.norm_intCast, leviCivita4_def]; split_ifs with h
    · rcases Int.units_eq_one_or (Equiv.Perm.sign (Equiv.ofBijective ![i, j, k, l]
        (Finite.injective_iff_bijective.mp h))) with hs | hs <;> simp [hs]
    · simp
  have hsum : ‖∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4,
      (leviCivita4 i j k l : ℂ) * (A j * A k * A l).trace‖ ≤
      64 * ((N : ℝ) ^ 3 * (max 1 C_L) ^ 3 * (|lam|⁻¹ ^ 3)) := by
    have hb : ∀ j k l : Fin 4, ‖(leviCivita4 i j k l : ℂ) * (A j * A k * A l).trace‖ ≤
        (N : ℝ) ^ 3 * (max 1 C_L) ^ 3 * (|lam|⁻¹ ^ 3) := fun j k l ↦ by
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_right (hlevi j k l) (norm_nonneg _)).trans
        (by simpa using htr j k l)
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ ↦ (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun k _ ↦ (norm_sum_le _ _).trans
        (Finset.sum_le_sum fun l _ ↦ hb j k l))).trans_eq (by simp; ring))
  have hN35 : (N : ℝ) ^ 3 ≤ (N : ℝ) ^ 5 := by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    · exact pow_le_pow_right₀ (by exact_mod_cast hN) (by decide)
  rw [resolventChernSimonsCurrent_apply, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (24 * Real.pi ^ 2 : ℝ)⁻¹)]
  refine (mul_le_mul_of_nonneg_left ((Complex.abs_im_le_norm _).trans hsum)
    (by positivity)).trans ?_
  have hC1 : 0 ≤ max 1 C_L := le_trans zero_le_one (le_max_left 1 C_L)
  have hm : 64 * ((N : ℝ) ^ 3 * (max 1 C_L) ^ 3 * (|lam|⁻¹ ^ 3)) ≤
      64 * (N : ℝ) ^ 5 * (max 1 C_L) ^ 3 * (|lam|⁻¹ ^ 3) := by
    have := mul_le_mul_of_nonneg_right hN35 (by positivity : 0 ≤
      64 * (max 1 C_L) ^ 3 * (|lam|⁻¹ ^ 3))
    linarith
  exact (mul_le_mul_of_nonneg_left hm (by positivity)).trans_eq (by ring)

/-- Uniform $O(|\lambda|^{-3})$ tail bound for the inverted resolvent Chern-Simons current on a
compact 3D box where $L$ is entrywise $C^1$ and Hermitian. -/
theorem resolventChernSimonsCurrent_inv_bound_tail {N : ℕ}
    (L : Vec3R → Matrix (Fin N) (Fin N) ℂ) (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ)
    (hL : ∀ p ∈ (Set.uIcc a₁ b₁ ×ˢ Set.uIcc a₂ b₂) ×ˢ Set.uIcc a₃ b₃,
      ∀ a b, ContDiffAt ℝ 1 (fun q ↦ L q a b) ![p.1.1, p.1.2, p.2])
    (hH : ∀ p ∈ (Set.uIcc a₁ b₁ ×ˢ Set.uIcc a₂ b₂) ×ˢ Set.uIcc a₃ b₃,
      (L ![p.1.1, p.1.2, p.2]).IsHermitian)
    (i : Fin 4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ lam : ℝ, 1 ≤ |lam| →
      ∀ p ∈ (Set.uIcc a₁ b₁ ×ˢ Set.uIcc a₂ b₂) ×ˢ Set.uIcc a₃ b₃,
        |resolventChernSimonsCurrent (operatorResolventInv L)
          (fun y ↦ (operatorResolventInv L y)⁻¹) i ![lam, p.1.1, p.1.2, p.2]| ≤
          C * (|lam|⁻¹) ^ 3 := by
  let B := (Set.uIcc a₁ b₁ ×ˢ Set.uIcc a₂ b₂) ×ˢ Set.uIcc a₃ b₃
  have hB : IsCompact B := (isCompact_uIcc.prod isCompact_uIcc).prod isCompact_uIcc
  let to3 : (ℝ × ℝ) × ℝ → Vec3R := fun r ↦ ![r.1.1, r.1.2, r.2]
  have hto3 : Continuous to3 := continuous_pi fun k ↦ by fin_cases k <;> fun_prop
  have hex : ∀ t : Fin 3 × Fin N × Fin N, ∃ C : ℝ, ∀ p ∈ B,
      ‖matCoordDeriv t.1 L ![p.1.1, p.1.2, p.2] t.2.1 t.2.2‖ ≤ C := fun t ↦ by
    have hcont : ContinuousOn
        (fun p : (ℝ × ℝ) × ℝ ↦ ‖matCoordDeriv t.1 L ![p.1.1, p.1.2, p.2] t.2.1 t.2.2‖) B :=
      fun p hp ↦ by
        have hto3_p : ContinuousAt to3 p := hto3.continuousAt
        have hfd : ContinuousAt (fderiv ℝ (fun q ↦ L q t.2.1 t.2.2)) (to3 p) :=
          (hL p hp t.2.1 t.2.2).continuousAt_fderiv one_ne_zero
        have hf := continuous_norm.continuousAt.comp
          ((ContinuousLinearMap.apply ℝ ℂ (stdBasis t.1)).continuous.continuousAt.comp
            (hfd.comp hto3_p))
        exact (hf.congr (Eventually.of_forall fun r ↦ by
          simp [matCoordDeriv_apply, coordDeriv_apply, to3])).continuousWithinAt
    obtain ⟨C, hC⟩ := hB.exists_bound_of_continuousOn hcont
    exact ⟨C, fun p hp ↦ by simpa [Real.norm_of_nonneg (norm_nonneg _)] using hC p hp⟩
  let C_L : ℝ := ∑ t : Fin 3 × Fin N × Fin N, max 0 (Classical.choose (hex t))
  have hCL_bound : ∀ p ∈ B, ∀ j : Fin 3, ∀ a b : Fin N,
      ‖matCoordDeriv j L ![p.1.1, p.1.2, p.2] a b‖ ≤ C_L := fun p hp j a b ↦
    (Classical.choose_spec (hex (j, a, b)) p hp).trans ((le_max_right 0 _).trans
      (Finset.single_le_sum (fun t _ ↦ le_max_left 0 (Classical.choose (hex t)))
        (Finset.mem_univ (j, a, b))))
  refine ⟨(24 * Real.pi ^ 2)⁻¹ * (64 * (N : ℝ) ^ 5 * (max 1 C_L) ^ 3), by positivity,
    fun lam hlam p hp ↦ ?_⟩
  have hlam0 : lam ≠ 0 := abs_pos.mp (by linarith)
  have hdiff : ∀ a b, DifferentiableAt ℝ (fun y ↦ L y a b) ![p.1.1, p.1.2, p.2] :=
    fun a b ↦ (hL p hp a b).differentiableAt one_ne_zero
  simpa using resolventChernSimonsCurrent_inv_norm_le_cubic (hH p hp) hdiff (hCL_bound p hp) hlam0 i

/-- Global $O((1 + \lambda^2)^{-1})$ bound in $\lambda \in \mathbb{R}$ for the inverted
resolvent Chern-Simons current on a compact 3D box where $L$ is entrywise $C^1$, Hermitian,
and invertible. -/
theorem resolventChernSimonsCurrent_inv_bound_sq {N : ℕ}
    (L : Vec3R → Matrix (Fin N) (Fin N) ℂ) (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ)
    (hL : ∀ p ∈ (Set.uIcc a₁ b₁ ×ˢ Set.uIcc a₂ b₂) ×ˢ Set.uIcc a₃ b₃,
      ∀ a b, ContDiffAt ℝ 1 (fun q ↦ L q a b) ![p.1.1, p.1.2, p.2])
    (hH : ∀ p ∈ (Set.uIcc a₁ b₁ ×ˢ Set.uIcc a₂ b₂) ×ˢ Set.uIcc a₃ b₃,
      (L ![p.1.1, p.1.2, p.2]).IsHermitian)
    (hdet : ∀ p ∈ (Set.uIcc a₁ b₁ ×ˢ Set.uIcc a₂ b₂) ×ˢ Set.uIcc a₃ b₃,
      (L ![p.1.1, p.1.2, p.2]).det ≠ 0)
    (i : Fin 4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ lam : ℝ,
      ∀ p ∈ (Set.uIcc a₁ b₁ ×ˢ Set.uIcc a₂ b₂) ×ˢ Set.uIcc a₃ b₃,
        |resolventChernSimonsCurrent (operatorResolventInv L)
          (fun y ↦ (operatorResolventInv L y)⁻¹) i ![lam, p.1.1, p.1.2, p.2]| ≤
          C / (1 + lam ^ 2) := by
  let B := (Set.uIcc a₁ b₁ ×ˢ Set.uIcc a₂ b₂) ×ˢ Set.uIcc a₃ b₃
  obtain ⟨C₁, hC1_nn, htail⟩ :=
    resolventChernSimonsCurrent_inv_bound_tail L a₁ b₁ a₂ b₂ a₃ b₃ hL hH i
  let K : Set (ℝ × (ℝ × ℝ) × ℝ) := Set.Icc (-1 : ℝ) 1 ×ˢ B
  have hK : IsCompact K :=
    isCompact_Icc.prod ((isCompact_uIcc.prod isCompact_uIcc).prod isCompact_uIcc)
  let toVec4 : ℝ × (ℝ × ℝ) × ℝ → Vec4R := fun r ↦ ![r.1, r.2.1.1, r.2.1.2, r.2.2]
  have hto4 : Continuous toVec4 := continuous_pi fun k ↦ by fin_cases k <;> fun_prop
  have hcont : ContinuousOn (fun r : ℝ × (ℝ × ℝ) × ℝ ↦
      resolventChernSimonsCurrent (operatorResolventInv L)
        (fun y ↦ (operatorResolventInv L y)⁻¹) i (toVec4 r)) K := fun r hr ↦ by
    have hq4 : ![toVec4 r 1, toVec4 r 2, toVec4 r 3] = ![r.2.1.1, r.2.1.2, r.2.2] := by
      ext k; fin_cases k <;> rfl
    have hL_r : ∀ a b, ContDiffAt ℝ 1 (fun q ↦ L q a b) ![toVec4 r 1, toVec4 r 2, toVec4 r 3] :=
      hq4.symm ▸ hL r.2 hr.2
    have hdet_r : (operatorResolventInv L (toVec4 r)).det ≠ 0 := by
      by_cases h0 : r.1 = 0
      · have h0M : operatorResolventInv L (toVec4 r) = L ![r.2.1.1, r.2.1.2, r.2.2] := by
          simp [operatorResolventInv_apply, toVec4, h0]
        rw [h0M]; exact hdet r.2 hr.2
      · exact hermitian_operatorResolventInv_det_ne_zero (hH r.2 hr.2) h0
    exact ((continuousAt_resolventChernSimonsCurrent_inv hL_r hdet_r i).comp
      hto4.continuousAt).continuousWithinAt
  obtain ⟨C₂, hC2⟩ := hK.exists_bound_of_continuousOn hcont
  refine ⟨max (2 * C₁) (2 * max 0 C₂), by positivity, fun lam p hp ↦ ?_⟩
  by_cases hbig : 1 ≤ |lam|
  · have hlam2 : 1 ≤ lam ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ zero_le_one hbig 2
    have hinv3 : (|lam|⁻¹) ^ 3 ≤ 2 / (1 + lam ^ 2) := by
      have h1 : |lam|⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hbig
      have hcube : (|lam|⁻¹) ^ 3 ≤ (|lam|⁻¹) ^ 2 := by nlinarith [sq_nonneg (|lam|⁻¹)]
      have hdiv : (lam ^ 2)⁻¹ ≤ 2 / (1 + lam ^ 2) := by
        rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]; linarith
      exact hcube.trans (by rw [inv_pow, sq_abs]; exact hdiv)
    have h2 : C₁ * (|lam|⁻¹) ^ 3 ≤ (2 * C₁) / (1 + lam ^ 2) :=
      (mul_le_mul_of_nonneg_left hinv3 hC1_nn).trans_eq (by ring)
    exact (htail lam hbig p hp).trans
      (h2.trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)))
  · have hlt : |lam| ≤ 1 := le_of_not_ge hbig
    have hlam2 : lam ^ 2 ≤ 1 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hlt 2
    have h1 : |resolventChernSimonsCurrent (operatorResolventInv L)
        (fun y ↦ (operatorResolventInv L y)⁻¹) i ![lam, p.1.1, p.1.2, p.2]| ≤ max 0 C₂ :=
      le_trans (by simpa [Real.norm_eq_abs, toVec4] using hC2 (lam, p) ⟨abs_le.mp hlt, hp⟩)
        (le_max_right 0 C₂)
    have h2 : max 0 C₂ ≤ (2 * max 0 C₂) / (1 + lam ^ 2) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith [le_max_left 0 C₂]
    exact h1.trans (h2.trans (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)))

end Papers.arxiv_2202_08643
