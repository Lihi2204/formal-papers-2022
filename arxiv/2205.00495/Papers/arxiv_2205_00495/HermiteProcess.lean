module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam W. Marcus, "Finite Free Point
   Processes", arXiv:2205.00495 (v1), https://arxiv.org/abs/2205.00495. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2205_00495.HermiteConvolution

import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Probability.Independence.Integration

/-!
# Hermite Process: Expected Characteristic Polynomials and Root Evolution ODE

This module completes the formalization of Section 2 ("Hermitian eigenvalues") of Adam W. Marcus,
*Finite Free Point Processes* (`arXiv:2205.00495v1`), under standard Lean axioms, building on
`Papers.arxiv_2205_00495.HermiteConvolution`:

1. **Expected characteristic polynomial of symmetric noise and Hermitian perturbations**:
   combinatorial expectation formula `expect_detSubCharPoly_smul_add_transpose` via
   fixed-point-free involutions, the Hermite noise identity `expect_det_hermite_noise`, the
   perturbed matrix identity `expect_det_hermite_perturbation`, and the concrete Rademacher
   realization `expect_det_hermite_rademacher`.
2. **Hermite root evolution ODE and Dyson drift comparison**:
   heat-equation differentiation of `hermiteEvolve`, implicit differentiation along a root path
   `hermite_root_deriv_at_zero`, and matching the root velocity of `nodalPoly` to the classical
   $\beta = 4$ Dyson Brownian motion drift `hermiteDrift 4 lam i`.

## Main declarations

- `Papers.arxiv_2205_00495.expect_detSubCharPoly_smul_add_transpose`,
  `Papers.arxiv_2205_00495.expect_det_hermite_noise`,
  `Papers.arxiv_2205_00495.expect_det_hermite_perturbation`,
  `Papers.arxiv_2205_00495.expect_det_hermite_rademacher`,
  `Papers.arxiv_2205_00495.counterexample_eq_hermite_without_sqrt_theta`
- `Papers.arxiv_2205_00495.hermiteEvolve`,
  `Papers.arxiv_2205_00495.hasDerivAt_eval_hermiteEvolve`,
  `Papers.arxiv_2205_00495.hasDerivAt_eval_hermiteEvolve_theta`,
  `Papers.arxiv_2205_00495.hermite_root_deriv_at_zero`,
  `Papers.arxiv_2205_00495.hermite_root_deriv_at_zero_eq_div`,
  `Papers.arxiv_2205_00495.hermite_nodal_root_deriv_at_zero`

## Source correspondence

Corresponds to `main.super.tex` (`arXiv:2205.00495v1`),
Section 2:
- `\label{lem:hermite}`: `expect_detSubCharPoly_smul_add_transpose`, `expect_det_hermite_noise`
  (proved unconditionally for all `n : ℕ`, generalizing `n > 0`).
- `\label{eq:hermite}`: `expect_det_hermite_perturbation`,
  `counterexample_eq_hermite_without_sqrt_theta`.
- Root evolution ODE and Dyson drift comparison (Section `\label{sec:hermite}`): `hermiteEvolve`,
  `hasDerivAt_eval_hermiteEvolve`, `hasDerivAt_eval_hermiteEvolve_theta`,
  `hermite_root_deriv_at_zero`, `hermite_root_deriv_at_zero_eq_div`,
  `hermite_nodal_root_deriv_at_zero`.

## Formalization Notes

- **Section 2, displayed equation `\label{eq:hermite}` (`arXiv:2205.00495v1`, `main.super.tex`
  line 777)**: the left-hand side is printed as
  $\mathbb{E}[\det(x I - (B + X_{n,n}) - (B + X_{n,n})^{\mathsf{T}})] = e^{-\theta \partial^2}
  \{p_B(x)\}$, omitting the scaling factor $\sqrt{\theta}$ in front of $X_{n,n}$ that appears in
  the preceding display on line 692 and in `\label{lem:hermite}`. Without $\sqrt{\theta}$, the
  left-hand side is independent of $\theta$: for instance, at $n = 2$, $B = 0$, and $\theta = 0$
  on `rademacherMeasure 2 2`, the unscaled left-hand side equals $x^2 - 2$ whereas the right-hand
  side equals $x^2$ (`counterexample_eq_hermite_without_sqrt_theta`). The intended identity with
  $B + \sqrt{\theta} X_{n,n}$ holds for all $\theta \ge 0$ (`expect_det_hermite_perturbation`).
-/

@[expose] public section

namespace Papers.arxiv_2205_00495

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Matrix Nat Polynomial Topology

/-! ### 1. Symmetric Noise Expectation and Hermitian Perturbations -/

section HermiteNoiseAndPerturbation

private def fpfInvolutions {n : ℕ} (u : Finset (Fin n)) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
    (∀ i ∉ u, σ i = i) ∧ (∀ i ∈ u, σ i ≠ i ∧ σ (σ i) = i)

private theorem mem_fpfInvolutions {n : ℕ} {u : Finset (Fin n)} {σ : Equiv.Perm (Fin n)} :
    σ ∈ fpfInvolutions u ↔ (∀ i ∉ u, σ i = i) ∧ (∀ i ∈ u, σ i ≠ i ∧ σ (σ i) = i) := by
  simp [fpfInvolutions]

private theorem swap_mul_mem_fpfInvolutions {n : ℕ} {u : Finset (Fin n)}
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ fpfInvolutions u) {a : Fin n} (ha : a ∈ u) :
    σ * Equiv.swap a (σ a) ∈ fpfInvolutions ((u.erase a).erase (σ a)) := by
  rw [mem_fpfInvolutions] at hσ ⊢
  have hσb : σ (σ a) = a := (hσ.2 a ha).2
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · by_cases hia : i = a
    · subst hia; simp [hσb]
    · by_cases hib : i = σ a
      · subst hib; simp
      · have hiu : i ∉ u := fun hmem ↦ hi (Finset.mem_erase.mpr
          ⟨hib, Finset.mem_erase.mpr ⟨hia, hmem⟩⟩)
        rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hia hib]; exact hσ.1 i hiu
  · have hia : i ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    have hib : i ≠ σ a := (Finset.mem_erase.mp hi).1
    have hiu : i ∈ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).2
    have hσi_ne_a : σ i ≠ a := fun heq ↦ hib (σ.injective (heq.trans hσb.symm))
    have hσi_ne_b : σ i ≠ σ a := fun heq ↦ hia (σ.injective heq)
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hia hib]
    refine ⟨(hσ.2 i hiu).1, ?_⟩
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hσi_ne_a hσi_ne_b]; exact (hσ.2 i hiu).2

private theorem fpfInvolutions_card_and_sign {n : ℕ} :
    ∀ k : ℕ, ∀ u : Finset (Fin n), u.card = k →
      (Even k → (fpfInvolutions u).card = (k - 1)‼ ∧
        ∀ σ ∈ fpfInvolutions u, (Equiv.Perm.sign σ : ℝ) = (-1 : ℝ) ^ (k / 2)) ∧
      (Odd k → fpfInvolutions u = ∅) := by
  intro k
  induction k using Nat.twoStepInduction with
  | zero =>
    intro u hu; obtain rfl : u = ∅ := Finset.card_eq_zero.mp hu
    have h0 : fpfInvolutions (∅ : Finset (Fin n)) = {1} := by
      ext σ; simp [mem_fpfInvolutions, Equiv.Perm.ext_iff]
    refine ⟨fun _ ↦ ⟨by simp [h0], fun σ hσ ↦ ?_⟩, fun hodd ↦ absurd hodd (by decide)⟩
    rw [h0, Finset.mem_singleton] at hσ; subst hσ; simp
  | one =>
    intro u hu; refine ⟨fun hev ↦ absurd hev (by decide), fun _ ↦ ?_⟩
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hu
    rw [Finset.eq_empty_iff_forall_notMem]
    intro σ hσ; rw [mem_fpfInvolutions] at hσ
    have hσa := hσ.2 a (Finset.mem_singleton_self a)
    by_cases hmem : σ a ∈ ({a} : Finset (Fin n))
    · rw [Finset.mem_singleton] at hmem; exact hσa.1 hmem
    · exact hσa.1 ((hσ.1 (σ a) hmem).symm.trans hσa.2)
  | more k ih1 _ =>
    intro u hu
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < u.card)
    have hmap : ∀ σ ∈ fpfInvolutions u, σ a ∈ u.erase a := fun σ hσ ↦ by
      rw [mem_fpfInvolutions] at hσ; refine Finset.mem_erase.mpr ⟨(hσ.2 a ha).1, ?_⟩
      by_contra hnu; exact (hσ.2 a ha).1 ((hσ.1 (σ a) hnu).symm.trans (hσ.2 a ha).2)
    have hfiber : ∀ b ∈ u.erase a,
        ((fpfInvolutions u).filter (fun σ ↦ σ a = b)).card =
          (fpfInvolutions ((u.erase a).erase b)).card := fun b hb ↦ by
      have hba : b ≠ a := (Finset.mem_erase.mp hb).1
      have hbu : b ∈ u := (Finset.mem_erase.mp hb).2
      let u' := (u.erase a).erase b
      refine Finset.card_nbij' (fun σ ↦ σ * Equiv.swap a b) (fun τ ↦ τ * Equiv.swap a b)
        (fun σ hσ ↦ ?_) (fun τ hτ ↦ ?_) (fun _ _ ↦ by simp [mul_assoc])
        (fun _ _ ↦ by simp [mul_assoc])
      · rw [Finset.mem_coe, Finset.mem_filter] at hσ; rw [← hσ.2]
        exact Finset.mem_coe.mpr (swap_mul_mem_fpfInvolutions hσ.1 ha)
      · rw [Finset.mem_coe, mem_fpfInvolutions] at hτ
        rw [Finset.mem_coe, Finset.mem_filter, mem_fpfInvolutions]
        have hτa : τ a = a := hτ.1 a (fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl)
        have hτb : τ b = b := hτ.1 b (fun h ↦ (Finset.mem_erase.mp h).1 rfl)
        refine ⟨⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩, by simp [hτb]⟩
        · have hia : i ≠ a := fun h ↦ hi (h ▸ ha)
          have hib : i ≠ b := fun h ↦ hi (h ▸ hbu)
          have hiu' : i ∉ u' := fun h ↦ hi (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).2
          rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hia hib]; exact hτ.1 i hiu'
        · by_cases hia : i = a
          · subst hia; simp [hτb, hτa, hba]
          · by_cases hib : i = b
            · subst hib; simp [hτa, hτb, hba.symm]
            · have hiu' : i ∈ u' := Finset.mem_erase.mpr ⟨hib, Finset.mem_erase.mpr ⟨hia, hi⟩⟩
              have hτi_ne_a : τ i ≠ a := fun h ↦ hia (τ.injective (h.trans hτa.symm))
              have hτi_ne_b : τ i ≠ b := fun h ↦ hib (τ.injective (h.trans hτb.symm))
              rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hia hib]
              refine ⟨(hτ.2 i hiu').1, ?_⟩
              rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hτi_ne_a hτi_ne_b]
              exact (hτ.2 i hiu').2
    have hcard_total : (fpfInvolutions u).card =
        ∑ b ∈ u.erase a, (fpfInvolutions ((u.erase a).erase b)).card := by
      rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to hmap]
      simp only [Finset.sum_const, smul_eq_mul, mul_one]
      exact Finset.sum_congr rfl fun b hb ↦ hfiber b hb
    have huc' : ∀ b ∈ u.erase a, ((u.erase a).erase b).card = k := fun b hb ↦ by
      rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem ha, hu]; omega
    constructor
    · intro hev
      obtain ⟨m, _⟩ : Even k := by obtain ⟨m, _⟩ := hev; exact ⟨m - 1, by omega⟩
      have hk2m : k = 2 * m := by omega
      subst hk2m
      refine ⟨?_, fun σ hσ ↦ ?_⟩
      · rw [hcard_total]
        have hterm : ∀ b ∈ u.erase a, (fpfInvolutions ((u.erase a).erase b)).card = (2 * m - 1)‼ :=
          fun b hb ↦ ((ih1 ((u.erase a).erase b) (huc' b hb)).1 (even_two_mul m)).1
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_erase_of_mem ha, hu,
          smul_eq_mul, show 2 * m + 2 - 1 = 2 * m + 1 by omega, Nat.doubleFactorial_add_one]
      · have hb : σ a ∈ u.erase a := hmap σ hσ
        have hba : σ a ≠ a := (Finset.mem_erase.mp hb).1
        have hsign := ((ih1 ((u.erase a).erase (σ a)) (huc' _ hb)).1 (even_two_mul m)).2 _
          (swap_mul_mem_fpfInvolutions hσ ha)
        have hmul_s : Equiv.Perm.sign σ =
            Equiv.Perm.sign (σ * Equiv.swap a (σ a)) * Equiv.Perm.sign (Equiv.swap a (σ a)) := by
          rw [map_mul, mul_assoc, ← map_mul, Equiv.swap_mul_self, map_one, mul_one]
        rw [hmul_s, Equiv.Perm.sign_swap hba.symm, Units.val_mul, Int.cast_mul, hsign]
        simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
        rw [show (2 * m + 2) / 2 = m + 1 by omega, show 2 * m / 2 = m by omega, pow_succ]
    · intro hodd; have hodd_k : Odd k := by obtain ⟨m, _⟩ := hodd; exact ⟨m - 1, by omega⟩
      rw [Finset.eq_empty_iff_forall_notMem]; intro σ hσ
      have hzero : (fpfInvolutions u).card = 0 := by
        rw [hcard_total]; exact Finset.sum_eq_zero fun b hb ↦ by
          rw [(ih1 ((u.erase a).erase b) (huc' b hb)).2 hodd_k, Finset.card_empty]
      exact absurd (Finset.card_pos.mpr ⟨σ, hσ⟩) (by omega)

private theorem integral_S_entry_sq_of_ne {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hX : IsSymmetricUnitVarMatrix μ X) {i j : Fin n} (hij : i ≠ j) :
    ∫ ω, (X ω i j + X ω j i) ^ 2 ∂μ = 2 := by
  have hint_sq1 : Integrable (fun ω ↦ (X ω i j) ^ 2) μ :=
    (hX.memLp_entry i j 2).integrable_sq
  have hint_sq2 : Integrable (fun ω ↦ (X ω j i) ^ 2) μ :=
    (hX.memLp_entry j i 2).integrable_sq
  have hind : IndepFun (fun ω ↦ X ω i j) (fun ω ↦ X ω j i) μ :=
    hX.iIndepFun_entries.indepFun (i := (i, j)) (j := (j, i)) (by simp [hij])
  have hint_mul : Integrable (fun ω ↦ 2 * (X ω i j * X ω j i)) μ :=
    (hind.integrable_mul (hX.integrable_entry i j) (hX.integrable_entry j i)).const_mul 2
  have hrew : (fun ω ↦ (X ω i j + X ω j i) ^ 2) =
      fun ω ↦ ((X ω i j) ^ 2 + 2 * (X ω i j * X ω j i)) + (X ω j i) ^ 2 := by ext ω; ring
  rw [hrew, integral_add (hint_sq1.fun_add hint_mul) hint_sq2, integral_add hint_sq1 hint_mul,
    integral_const_mul, hind.integral_fun_mul_eq_mul_integral
      (hX.aemeasurable_entry i j).aestronglyMeasurable
      (hX.aemeasurable_entry j i).aestronglyMeasurable,
    hX.integral_entry_sq_eq_one i j, hX.integral_entry_sq_eq_one j i,
    hX.integral_entry_eq_zero i j, hX.integral_entry_eq_zero j i]
  norm_num

private theorem integrable_symm_prod {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hX : IsSymmetricUnitVarMatrix μ X) (u : Finset (Fin n)) (σ : Equiv.Perm (Fin n)) :
    Integrable (fun ω ↦ ∏ i ∈ u, (X ω i (σ i) + X ω (σ i) i)) μ := by
  let P : MvPolynomial (Fin n × Fin n) ℝ :=
    ∏ i ∈ u, (MvPolynomial.X (i, σ i) + MvPolynomial.X (σ i, i))
  have hev : (fun ω ↦ ∏ i ∈ u, (X ω i (σ i) + X ω (σ i) i)) =
      fun ω ↦ MvPolynomial.eval (fun p ↦ X ω p.1 p.2) P := by ext ω; simp [P, map_prod]
  rw [hev]; exact hX.integrable_mvPolynomial P

private theorem indepFun_symm_prod_of_disjoint {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → Matrix (Fin n) (Fin n) ℝ} (hX : IsSymmetricUnitVarMatrix μ X)
    {S₀ : Finset (Fin n × Fin n)} {fS : (S₀ → ℝ) → ℝ} (hfS : Measurable fS)
    {u' : Finset (Fin n)} {σ : Equiv.Perm (Fin n)}
    (hT : ∀ i ∈ u', (i, σ i) ∉ S₀ ∧ (σ i, i) ∉ S₀) :
    IndepFun (fun ω ↦ fS (fun p ↦ X ω p.1.1 p.1.2))
      (fun ω ↦ ∏ i ∈ u', (X ω i (σ i) + X ω (σ i) i)) μ := by
  classical
  let T : Finset (Fin n × Fin n) := Finset.univ \ S₀
  have hmem_T : ∀ i ∈ u', (i, σ i) ∈ T ∧ (σ i, i) ∈ T := fun i hi ↦
    ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (hT i hi).1⟩,
     Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (hT i hi).2⟩⟩
  let fT : (T → ℝ) → ℝ := fun f ↦ ∏ i ∈ u',
    if hi : i ∈ u' then f ⟨(i, σ i), (hmem_T i hi).1⟩ + f ⟨(σ i, i), (hmem_T i hi).2⟩ else 1
  have hfT : Measurable fT := Finset.measurable_prod _ fun i hi ↦ by
    simp only [dite_eq_left hi]
    fun_prop
  have hcomp : (fun ω ↦ ∏ i ∈ u', (X ω i (σ i) + X ω (σ i) i)) =
      fT ∘ (fun ω (p : T) ↦ X ω p.1.1 p.1.2) := by
    ext ω; simp only [Function.comp_apply, fT]
    exact Finset.prod_congr rfl fun i hi ↦ by simp [hi]
  rw [hcomp]
  exact (hX.iIndepFun_entries.indepFun_finset₀ S₀ T disjoint_sdiff_self_right
    fun p ↦ hX.aemeasurable_entry p.1 p.2).comp hfS hfT

private theorem integral_symm_prod_of_fpf {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hX : IsSymmetricUnitVarMatrix μ X) :
    ∀ k : ℕ, ∀ u : Finset (Fin n), u.card = k → ∀ σ : Equiv.Perm (Fin n),
      σ ∈ fpfInvolutions u →
        (∫ ω, ∏ i ∈ u, (X ω i (σ i) + X ω (σ i) i) ∂μ) = (2 : ℝ) ^ (k / 2) := by
  intro k
  induction k using Nat.twoStepInduction with
  | zero => intro u hu _ _; obtain rfl : u = ∅ := Finset.card_eq_zero.mp hu; simp
  | one =>
    intro u hu σ hσ; exfalso
    rw [(fpfInvolutions_card_and_sign 1 u hu).2 (by decide)] at hσ; exact Finset.notMem_empty σ hσ
  | more k ih1 _ =>
    intro u hu σ hσ
    have hσ' := mem_fpfInvolutions.mp hσ
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < u.card)
    let b := σ a
    have hba : b ≠ a := (hσ'.2 a ha).1
    have hσb : σ b = a := (hσ'.2 a ha).2
    have hbu : b ∈ u := by
      by_contra hnu; exact hba ((hσ'.1 b hnu).symm.trans hσb)
    let u' := (u.erase a).erase b
    have hu' : u'.card = k := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hba, hbu⟩),
        Finset.card_erase_of_mem ha, hu]; omega
    let S₀ : Finset (Fin n × Fin n) := {(a, b), (b, a)}
    let fS : (S₀ → ℝ) → ℝ := fun f ↦
      (f ⟨(a, b), Finset.mem_insert_self _ _⟩ +
        f ⟨(b, a), Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩) ^ 2
    have hfS : Measurable fS := by unfold fS; fun_prop
    have hind := indepFun_symm_prod_of_disjoint hX (S₀ := S₀) (fS := fS) hfS (u' := u') (σ := σ)
      (fun i hi ↦ by
        have hia : i ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        have hib : i ≠ b := (Finset.mem_erase.mp hi).1
        have hσia : σ i ≠ a := fun h ↦ hib (σ.injective (h.trans hσb.symm))
        have hσib : σ i ≠ b := fun h ↦ hia (σ.injective h)
        simp only [S₀, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or, not_and]
        exact ⟨⟨fun h1 _ ↦ hia h1, fun h1 _ ↦ hib h1⟩, ⟨fun h1 _ ↦ hσia h1, fun h1 _ ↦ hσib h1⟩⟩)
    have hsplit : (fun ω ↦ ∏ i ∈ u, (X ω i (σ i) + X ω (σ i) i)) =
        fun ω ↦ (X ω a b + X ω b a) ^ 2 * ∏ i ∈ u', (X ω i (σ i) + X ω (σ i) i) := by
      ext ω; rw [← Finset.mul_prod_erase u _ ha,
        ← Finset.mul_prod_erase (u.erase a) _ (Finset.mem_erase.mpr ⟨hba, hbu⟩), ← mul_assoc]
      congr 1; rw [hσb]; ring
    have hint1 : Integrable (fun ω ↦ (X ω a b + X ω b a) ^ 2) μ := by
      have hev : (fun ω ↦ (X ω a b + X ω b a) ^ 2) =
          fun ω ↦ MvPolynomial.eval (fun p ↦ X ω p.1 p.2)
            ((MvPolynomial.X (a, b) + MvPolynomial.X (b, a)) ^ 2) := by
        ext ω; simp
      rw [hev]; exact hX.integrable_mvPolynomial _
    have hprod_τ : (fun ω ↦ ∏ i ∈ u', (X ω i (σ i) + X ω (σ i) i)) =
        fun ω ↦ ∏ i ∈ u', (X ω i ((σ * Equiv.swap a b) i) + X ω ((σ * Equiv.swap a b) i) i) := by
      ext ω; exact Finset.prod_congr rfl fun i hi ↦ by
        have hia : i ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        have hib : i ≠ b := (Finset.mem_erase.mp hi).1
        simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hia hib]
    rw [hsplit, hind.integral_fun_mul_eq_mul_integral hint1.aestronglyMeasurable
        (integrable_symm_prod hX u' σ).aestronglyMeasurable,
      integral_S_entry_sq_of_ne hX hba.symm, hprod_τ,
      ih1 u' hu' _ (swap_mul_mem_fpfInvolutions hσ ha),
      show (k + 2) / 2 = k / 2 + 1 by omega, pow_succ']

private theorem integral_symm_prod {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hX : IsSymmetricUnitVarMatrix μ X) {u : Finset (Fin n)} {σ : Equiv.Perm (Fin n)}
    (hfix : ∀ i ∉ u, σ i = i) :
    (∫ ω, ∏ i ∈ u, (X ω i (σ i) + X ω (σ i) i) ∂μ) =
      if σ ∈ fpfInvolutions u then (2 : ℝ) ^ (u.card / 2) else 0 := by
  classical
  split_ifs with hσ
  · exact integral_symm_prod_of_fpf hX u.card u rfl σ hσ
  · rw [mem_fpfInvolutions, not_and] at hσ
    have hnot : ¬ ∀ i ∈ u, σ i ≠ i ∧ σ (σ i) = i := fun h ↦ hσ hfix h
    push Not at hnot; obtain ⟨i₀, hi₀, hbad⟩ := hnot
    by_cases hfix0 : σ i₀ = i₀
    · let S₀ : Finset (Fin n × Fin n) := {(i₀, i₀)}
      let fS : (S₀ → ℝ) → ℝ := fun f ↦ 2 * f ⟨(i₀, i₀), Finset.mem_singleton_self _⟩
      have hfS : Measurable fS := by unfold fS; fun_prop
      have hind := indepFun_symm_prod_of_disjoint hX (S₀ := S₀) (fS := fS) hfS
        (u' := u.erase i₀) (σ := σ) (fun i hi ↦ by
          have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
          have hσne : σ i ≠ i₀ := fun h ↦ hne (σ.injective (h.trans hfix0.symm))
          simp [S₀, hne, hσne])
      have hsplit : (fun ω ↦ ∏ i ∈ u, (X ω i (σ i) + X ω (σ i) i)) =
          fun ω ↦ (2 * X ω i₀ i₀) * ∏ i ∈ u.erase i₀, (X ω i (σ i) + X ω (σ i) i) := by
        ext ω; rw [← Finset.mul_prod_erase u _ hi₀, hfix0, two_mul]
      rw [hsplit, hind.integral_fun_mul_eq_mul_integral
          ((hX.integrable_entry i₀ i₀).const_mul 2).aestronglyMeasurable
          (integrable_symm_prod hX (u.erase i₀) σ).aestronglyMeasurable,
        integral_const_mul, hX.integral_entry_eq_zero i₀ i₀, mul_zero, zero_mul]
    · have hσ2 : σ (σ i₀) ≠ i₀ := hbad hfix0
      let j₀ := σ i₀
      let S₀ : Finset (Fin n × Fin n) := {(i₀, j₀), (j₀, i₀)}
      let fS : (S₀ → ℝ) → ℝ := fun f ↦
        f ⟨(i₀, j₀), Finset.mem_insert_self _ _⟩ +
          f ⟨(j₀, i₀), Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
      have hfS : Measurable fS := by unfold fS; fun_prop
      have hind := indepFun_symm_prod_of_disjoint hX (S₀ := S₀) (fS := fS) hfS
        (u' := u.erase i₀) (σ := σ)
        (fun i hi ↦ by
          have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
          simp only [S₀, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or, not_and]
          exact ⟨⟨fun h1 _ ↦ hne h1, fun h1 h2 ↦ by rw [h1] at h2; exact hσ2 h2⟩,
            ⟨fun h1 h2 ↦ by rw [h2] at h1; exact hσ2 h1, fun _ h2 ↦ hne h2⟩⟩)
      have hsplit : (fun ω ↦ ∏ i ∈ u, (X ω i (σ i) + X ω (σ i) i)) =
          fun ω ↦ (X ω i₀ j₀ + X ω j₀ i₀) *
            ∏ i ∈ u.erase i₀, (X ω i (σ i) + X ω (σ i) i) := by
        ext ω; rw [← Finset.mul_prod_erase u _ hi₀]
      rw [hsplit, hind.integral_fun_mul_eq_mul_integral
          ((hX.integrable_entry i₀ j₀).fun_add (hX.integrable_entry j₀ i₀)).aestronglyMeasurable
          (integrable_symm_prod hX (u.erase i₀) σ).aestronglyMeasurable,
        integral_add (hX.integrable_entry i₀ j₀) (hX.integrable_entry j₀ i₀),
        hX.integral_entry_eq_zero i₀ j₀, hX.integral_entry_eq_zero j₀ i₀, add_zero, zero_mul]

private theorem sum_perm_sub_eq_sum_filter_fpf {n : ℕ} (s : Finset (Fin n))
    (f : Fin n → Fin n → ℝ) :
    (∑ π : Equiv.Perm s, (Equiv.Perm.sign π : ℝ) * ∏ i : s, f (π i).1 i.1) =
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ ∀ i ∉ s, σ i = i),
        (Equiv.Perm.sign σ : ℝ) * ∏ i ∈ s, f i (σ i) := by
  classical
  have h1 : (∑ π : Equiv.Perm s, (Equiv.Perm.sign π : ℝ) * ∏ i : s, f (π i).1 i.1) =
      ∑ π : Equiv.Perm s, (Equiv.Perm.sign π : ℝ) * ∏ i : s, f i.1 (π i).1 := by
    refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm s)) _ _ fun π ↦ ?_
    simp only [Equiv.inv_apply, Equiv.Perm.sign_inv]
    congr 1; exact (Fintype.prod_equiv π⁻¹ _ _ fun i ↦ by simp).symm
  rw [h1]
  refine Finset.sum_bij (fun π _ ↦ Equiv.Perm.ofSubtype (p := (· ∈ s)) π) ?_ ?_ ?_ ?_
  · intro π _; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi ↦ ?_⟩
    exact Equiv.Perm.ofSubtype_apply_of_not_mem π hi
  · intro _ _ _ _ h; exact Equiv.Perm.ofSubtype_injective h
  · intro σ hσ
    have hfix : ∀ i ∉ s, σ i = i := (Finset.mem_filter.mp hσ).2
    have hiff : ∀ x, σ x ∈ s ↔ x ∈ s := fun x ↦ ⟨fun hx ↦ by
      by_contra hnx; exact hnx (hfix x hnx ▸ hx), fun hx ↦ by
      by_contra hns; rw [σ.injective (hfix (σ x) hns)] at hns; exact hns hx⟩
    exact ⟨σ.subtypePerm hiff, Finset.mem_univ _,
      Equiv.Perm.ofSubtype_subtypePerm hiff (fun x hne ↦ by_contra fun hnx ↦ hne (hfix x hnx))⟩
  · intro π _; rw [Equiv.Perm.sign_ofSubtype, ← Finset.prod_coe_sort s]
    congr 1; exact Finset.prod_congr rfl fun i _ ↦ by
      rw [Equiv.Perm.ofSubtype_apply_of_mem π i.2]

private theorem two_mul_factorial_eq_doubleFactorial' (m : ℕ) :
    (2 * m)! = 2 ^ m * m ! * (2 * m - 1)‼ := by
  cases m with
  | zero => simp
  | succ m =>
    have h1 := Nat.factorial_eq_mul_doubleFactorial (2 * m + 1)
    rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega, Nat.doubleFactorial_two_mul] at h1
    rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega]
    exact h1

/-- General scaling form of the Hermite noise expected characteristic polynomial: for any
`IsSymmetricUnitVarMatrix` random matrix $X$ and any $t \in \mathbb{R}$,
$\mathbb{E}[\det(x I_n - t (X + X^{\mathsf{T}}))] = e^{-t^2 \partial^2}\{x^n\}$. -/
theorem expect_detSubCharPoly_smul_add_transpose {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hX : IsSymmetricUnitVarMatrix μ X) (t : ℝ) :
    expectPoly μ (fun ω ↦ detSubCharPoly (t • (X ω + (X ω)ᵀ))) =
      powerSeriesDerivApply (expNegThetaDerivSq (t ^ 2)) (Polynomial.X ^ n) := by
  classical
  have hdeg : ∀ ω d, n < d → (detSubCharPoly (t • (X ω + (X ω)ᵀ))).coeff d = 0 :=
    fun ω d hd ↦ Polynomial.coeff_eq_zero_of_natDegree_lt
      (lt_of_le_of_lt (natDegree_detSubCharPoly_le _) hd)
  ext d
  by_cases hd : d ≤ n
  · rw [coeff_expectPoly_of_forall_coeff_eq_zero μ hdeg d, coeff_powerSeriesDerivApply_X_pow,
      ite_eq_left hd]
    have hrew : ∀ ω, (detSubCharPoly (t • (X ω + (X ω)ᵀ))).coeff d =
        (-t) ^ (n - d) * ∑ s ∈ Finset.univ.powersetCard (n - d),
          ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ ∀ i ∉ s, σ i = i),
            (Equiv.Perm.sign σ : ℝ) * ∏ i ∈ s, (X ω i (σ i) + X ω (σ i) i) := fun ω ↦ by
      rw [detSubCharPoly_eq_detAddCharPoly_neg]
      have hc := coeff_detAddCharPoly_eq_perm_sum (-(t • (X ω + (X ω)ᵀ))) hd
      rw [hc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      rw [← sum_perm_sub_eq_sum_filter_fpf s (fun i j ↦ X ω i j + X ω j i), Finset.mul_sum]
      refine Finset.sum_congr rfl fun π _ ↦ ?_
      have hprod : (∏ i : s, (-(t • (X ω + (X ω)ᵀ))) (π i).1 i.1) =
          (-t) ^ (n - d) * ∏ i : s, (X ω (π i).1 i.1 + X ω i.1 (π i).1) := by
        calc (∏ i : s, (-(t • (X ω + (X ω)ᵀ))) (π i).1 i.1)
            = ∏ i : s, ((-t) * (X ω (π i).1 i.1 + X ω i.1 (π i).1)) := by
              refine Finset.prod_congr rfl fun i _ ↦ ?_
              simp only [Matrix.neg_apply, Matrix.smul_apply, Matrix.add_apply,
                Matrix.transpose_apply, smul_eq_mul]
              ring
          _ = (-t) ^ (n - d) * ∏ i : s, (X ω (π i).1 i.1 + X ω i.1 (π i).1) := by
              rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
                (Finset.mem_powersetCard.mp hs).2]
      rw [hprod]; ring
    simp_rw [hrew, integral_const_mul]
    rw [integral_finsetSum _ fun s _ ↦ integrable_finsetSum _ fun σ _ ↦
      (integrable_symm_prod hX s σ).const_mul _]
    have hinner : ∀ s ∈ Finset.univ.powersetCard (n - d),
        (∫ ω, ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ ∀ i ∉ s, σ i = i),
            (Equiv.Perm.sign σ : ℝ) * ∏ i ∈ s, (X ω i (σ i) + X ω (σ i) i) ∂μ) =
          if Even (n - d) then
            ((n - d - 1)‼ : ℝ) * (-1 : ℝ) ^ ((n - d) / 2) * (2 : ℝ) ^ ((n - d) / 2)
          else 0 := fun s hs ↦ by
      have hsc : s.card = n - d := (Finset.mem_powersetCard.mp hs).2
      rw [integral_finsetSum _ fun σ _ ↦ (integrable_symm_prod hX s σ).const_mul _]
      simp_rw [integral_const_mul]
      have hsub : fpfInvolutions s ⊆
          Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ ∀ i ∉ s, σ i = i) := fun σ hσ ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mem_fpfInvolutions.mp hσ).1⟩
      have hfpf_eq : (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ ∀ i ∉ s, σ i = i),
          (Equiv.Perm.sign σ : ℝ) * ∫ ω, ∏ i ∈ s, (X ω i (σ i) + X ω (σ i) i) ∂μ) =
          ∑ σ ∈ fpfInvolutions s, (Equiv.Perm.sign σ : ℝ) * (2 : ℝ) ^ (s.card / 2) := by
        symm; refine Finset.sum_subset_zero_on_sdiff hsub ?_ ?_
        · intro σ hσ; rw [Finset.mem_sdiff, Finset.mem_filter] at hσ
          rw [integral_symm_prod hX hσ.1.2, ite_eq_right hσ.2, mul_zero]
        · intro σ hσ; rw [integral_symm_prod hX (mem_fpfInvolutions.mp hσ).1, ite_eq_left hσ]
      rw [hfpf_eq, hsc]
      rcases Nat.even_or_odd (n - d) with hev | hodd
      · rw [ite_eq_left hev]
        have hcs := (fpfInvolutions_card_and_sign (n - d) s hsc).1 hev
        rw [Finset.sum_congr rfl fun σ hσ ↦ by rw [hcs.2 σ hσ], Finset.sum_const, hcs.1,
          nsmul_eq_mul]; ring
      · rw [ite_eq_right (Nat.not_even_iff_odd.mpr hodd),
          (fpfInvolutions_card_and_sign (n - d) s hsc).2 hodd, Finset.sum_empty]
    rw [Finset.sum_congr rfl hinner]
    rcases Nat.even_or_odd (n - d) with hev | hodd
    · rw [ite_eq_left hev]; obtain ⟨m, hm⟩ := hev; have hnd : n - d = 2 * m := by omega
      rw [hnd, coeff_expNegThetaDerivSq_two_mul, Nat.mul_div_right m two_pos,
        Finset.sum_const, Finset.card_powersetCard, Finset.card_fin, nsmul_eq_mul]
      have hch := congrArg (Nat.cast (R := ℝ))
        (Nat.choose_mul_factorial_mul_factorial (by omega : 2 * m ≤ n))
      rw [two_mul_factorial_eq_doubleFactorial', show n - 2 * m = d by omega] at hch
      push_cast at hch
      have hm_ne : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
      have hd_ne : (d ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr d.factorial_ne_zero
      rw [eq_div_iff hd_ne]
      calc (-t) ^ (2 * m) * ((n.choose (2 * m) : ℝ) *
            (((2 * m - 1)‼ : ℝ) * (-1 : ℝ) ^ m * (2 : ℝ) ^ m)) * (d ! : ℝ)
          = (-(t ^ 2)) ^ m * ((n.choose (2 * m) : ℝ) *
              (2 ^ m * (m ! : ℝ) * ((2 * m - 1)‼ : ℝ)) * (d ! : ℝ)) / (m ! : ℝ) := by
            rw [show (-t) ^ (2 * m) = (t ^ 2) ^ m by rw [pow_mul, neg_sq],
              show (-(t ^ 2)) ^ m = (-1 : ℝ) ^ m * (t ^ 2) ^ m by
                rw [neg_eq_neg_one_mul (t ^ 2), mul_pow]]
            field_simp [hm_ne]
        _ = (-(t ^ 2)) ^ m / (m ! : ℝ) * (n ! : ℝ) := by
            rw [hch, mul_div_right_comm]
    · rw [ite_eq_right (Nat.not_even_iff_odd.mpr hodd)]
      obtain ⟨j, hj⟩ := hodd
      rw [hj, coeff_expNegThetaDerivSq_two_mul_add_one]
      simp
  · have hdn : n < d := Nat.lt_of_not_ge hd
    rw [coeff_expectPoly_of_forall_coeff_eq_zero μ hdeg d]
    have h0 : (fun ω ↦ (detSubCharPoly (t • (X ω + (X ω)ᵀ))).coeff d) = fun _ ↦ 0 :=
      funext fun ω ↦ hdeg ω d hdn
    rw [h0, integral_zero]
    exact (Polynomial.coeff_eq_zero_of_natDegree_lt
      (lt_of_le_of_lt ((natDegree_powerSeriesDerivApply_le _ _).trans
        (Polynomial.natDegree_X_pow_le n)) hdn)).symm

/-- Hermite noise expected characteristic polynomial: for any `IsSymmetricUnitVarMatrix`
random matrix $X$ and any $\theta \ge 0$,
$\mathbb{E}[\det(x I_n - \sqrt{\theta}(X + X^{\mathsf{T}}))] =
e^{-\theta \partial^2}\{x^n\}$. Holds unconditionally for all $n \in \mathbb{N}$
(generalizing $n > 0$). -/
theorem expect_det_hermite_noise {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hX : IsSymmetricUnitVarMatrix μ X) {θ : ℝ} (hθ : 0 ≤ θ) :
    expectPoly μ (fun ω ↦ detSubCharPoly (Real.sqrt θ • (X ω + (X ω)ᵀ))) =
      powerSeriesDerivApply (expNegThetaDerivSq θ) (Polynomial.X ^ n) := by
  simpa [Real.sq_sqrt hθ] using expect_detSubCharPoly_smul_add_transpose hX (Real.sqrt θ)

/-- Expected characteristic polynomial of a Hermitian random perturbation: for any deterministic
$n \times n$ matrix $B$, `IsSymmetricUnitVarMatrix` ensemble $X$, and $\theta \ge 0$,
$\mathbb{E}[\det(x I_n - (B + \sqrt{\theta} X) - (B + \sqrt{\theta} X)^{\mathsf{T}})] =
e^{-\theta \partial^2}\{\det(x I_n - (B + B^{\mathsf{T}}))\}$. -/
theorem expect_det_hermite_perturbation {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → Matrix (Fin n) (Fin n) ℝ} (hX : IsSymmetricUnitVarMatrix μ X)
    {θ : ℝ} (hθ : 0 ≤ θ) :
    expectPoly μ (fun ω ↦
        detSubCharPoly ((B + Real.sqrt θ • X ω) + (B + Real.sqrt θ • X ω)ᵀ)) =
      powerSeriesDerivApply (expNegThetaDerivSq θ) (detSubCharPoly (B + Bᵀ)) := by
  let A_fn : Ω → Matrix (Fin n) (Fin n) ℝ := fun _ ↦ B + Bᵀ
  let B_fn : Ω → Matrix (Fin n) (Fin n) ℝ := fun ω ↦ Real.sqrt θ • (X ω + (X ω)ᵀ)
  have hrew : (fun ω ↦ detSubCharPoly ((B + Real.sqrt θ • X ω) + (B + Real.sqrt θ • X ω)ᵀ)) =
      fun ω ↦ detSubCharPoly (A_fn ω + B_fn ω) := by
    ext ω d; congr 2
    simp only [A_fn, B_fn, Matrix.transpose_add, Matrix.transpose_smul, smul_add,
      add_assoc, add_left_comm]
  have hAP : expectPoly μ (fun ω ↦ detSubCharPoly (A_fn ω)) =
      powerSeriesDerivApply (polyToDerivSeries n (detSubCharPoly (B + Bᵀ))) (Polynomial.X ^ n) := by
    change expectPoly μ (fun _ ↦ detSubCharPoly (B + Bᵀ)) = _
    rw [expectPoly_const, powerSeriesDerivApply_polyToDerivSeries (natDegree_detSubCharPoly_le _)]
  rw [hrew, expect_detSubCharPoly_add_of_isSPMConjInvariant (indepFun_const_left (B + Bᵀ) B_fn)
      (hX.add_transpose_isSPMConjInvariant.smul (Real.sqrt θ))
      (fun i j ↦ memLp_const ((B + Bᵀ) i j))
      (fun i j ↦ by
        simp only [B_fn, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul]
        exact ((hX.memLp_entry i j n).add (hX.memLp_entry j i n)).const_mul (Real.sqrt θ))
      hAP (expect_det_hermite_noise hX hθ),
    mul_comm, powerSeriesDerivApply_mul,
    powerSeriesDerivApply_polyToDerivSeries (natDegree_detSubCharPoly_le _)]

/-- Concrete non-vacuity realization on `rademacherMatrix n n`: the expected characteristic
polynomial of $\sqrt{\theta}(X + X^{\mathsf{T}})$ under `rademacherMeasure n n` equals
$e^{-\theta \partial^2}\{x^n\}$. -/
theorem expect_det_hermite_rademacher (n : ℕ) {θ : ℝ} (hθ : 0 ≤ θ) :
    expectPoly (rademacherMeasure n n) (fun ω ↦
        detSubCharPoly (Real.sqrt θ • (rademacherMatrix ω + (rademacherMatrix ω)ᵀ))) =
      powerSeriesDerivApply (expNegThetaDerivSq θ) (Polynomial.X ^ n) :=
  expect_det_hermite_noise (isSymmetricUnitVarMatrix_rademacher n n) hθ

/-- Counterexample showing that omitting the $\sqrt{\theta}$ scaling factor before $X_{n,n}$ in
the Hermitian perturbation formula fails: on `rademacherMeasure 2 2` (which satisfies
`IsSymmetricUnitVarMatrix` via `isSymmetricUnitVarMatrix_rademacher 2 2`) with $B = 0$ and
$\theta = 0$, the unscaled expectation equals $x^2 - 2$ whereas $e^{-0 \partial^2}\{p_0(x)\}$
equals $x^2$. -/
theorem counterexample_eq_hermite_without_sqrt_theta :
    expectPoly (rademacherMeasure 2 2)
        (fun ω ↦ detSubCharPoly ((0 + rademacherMatrix ω) + (0 + rademacherMatrix ω)ᵀ)) ≠
      powerSeriesDerivApply (expNegThetaDerivSq 0)
        (detSubCharPoly ((0 : Matrix (Fin 2) (Fin 2) ℝ) + 0ᵀ)) := by
  intro heq
  have hLHS_poly : expectPoly (rademacherMeasure 2 2)
      (fun ω ↦ detSubCharPoly ((0 + rademacherMatrix ω) + (0 + rademacherMatrix ω)ᵀ)) =
      powerSeriesDerivApply (expNegThetaDerivSq 1) (Polynomial.X ^ 2) := by
    simpa [zero_add, one_smul] using
      expect_detSubCharPoly_smul_add_transpose (isSymmetricUnitVarMatrix_rademacher 2 2) 1
  have hLHS_c0 :
      (powerSeriesDerivApply (expNegThetaDerivSq 1) (Polynomial.X ^ 2)).coeff 0 = -2 := by
    rw [coeff_powerSeriesDerivApply_X_pow, ite_eq_left (Nat.zero_le 2), Nat.sub_zero,
      show (2 : ℕ) = 2 * 1 from rfl, coeff_expNegThetaDerivSq_two_mul]
    norm_num
  have hRHS_c0 : (powerSeriesDerivApply (expNegThetaDerivSq 0)
      (detSubCharPoly ((0 : Matrix (Fin 2) (Fin 2) ℝ) + 0ᵀ))).coeff 0 = 0 := by
    rw [expNegThetaDerivSq_zero, powerSeriesDerivApply_one, Matrix.transpose_zero, add_zero,
      Polynomial.coeff_zero_eq_eval_zero, eval_detSubCharPoly, zero_smul, sub_zero, Matrix.det_zero]
  have hc := congrArg (fun p : ℝ[X] ↦ p.coeff 0) heq
  rw [hLHS_poly, hLHS_c0, hRHS_c0] at hc
  norm_num at hc

end HermiteNoiseAndPerturbation

/-! ### 2. Hermite Root Evolution ODE and Dyson Drift Comparison -/

section HermiteRootEvolution

/-- Hermite heat evolution of a univariate polynomial $p \in \mathbb{R}[x]$ at parameter
$\theta \in \mathbb{R}$: $q(x, \theta) = e^{-\theta \partial^2}\{p(x)\}$. -/
noncomputable def hermiteEvolve (p : ℝ[X]) (θ : ℝ) : ℝ[X] :=
  powerSeriesDerivApply (expNegThetaDerivSq θ) p

/-- Definitional unfolding of `hermiteEvolve`. -/
theorem hermiteEvolve_def (p : ℝ[X]) (θ : ℝ) :
    hermiteEvolve p θ = powerSeriesDerivApply (expNegThetaDerivSq θ) p := rfl

/-- Initial condition at $\theta = 0$: `hermiteEvolve p 0 = p`. -/
@[simp]
theorem hermiteEvolve_zero (p : ℝ[X]) : hermiteEvolve p 0 = p := by
  rw [hermiteEvolve_def, expNegThetaDerivSq_zero, powerSeriesDerivApply_one]

/-- Semigroup property of `hermiteEvolve`:
`hermiteEvolve p (θ₁ + θ₂) = hermiteEvolve (hermiteEvolve p θ₂) θ₁`. -/
theorem hermiteEvolve_add (p : ℝ[X]) (θ₁ θ₂ : ℝ) :
    hermiteEvolve p (θ₁ + θ₂) = hermiteEvolve (hermiteEvolve p θ₂) θ₁ := by
  rw [hermiteEvolve_def, expNegThetaDerivSq_add, powerSeriesDerivApply_mul,
    ← hermiteEvolve_def, ← hermiteEvolve_def]

/-- Finite sum expansion of `hermiteEvolve p θ`. -/
theorem hermiteEvolve_eq_sum_range (p : ℝ[X]) (θ : ℝ) :
    hermiteEvolve p θ =
      ∑ i ∈ Finset.range (p.natDegree / 2 + 1),
        ((-θ) ^ i / (i ! : ℝ)) • (Polynomial.derivative^[2 * i] p) :=
  powerSeriesDerivApply_expNegThetaDerivSq θ p

/-- Spatial derivative commutes with `hermiteEvolve`. -/
theorem derivative_hermiteEvolve (p : ℝ[X]) (θ : ℝ) :
    Polynomial.derivative (hermiteEvolve p θ) = hermiteEvolve (Polynomial.derivative p) θ :=
  derivative_powerSeriesDerivApply (expNegThetaDerivSq θ) p

private theorem hasDerivAt_neg_pow_div_factorial (k : ℕ) (θ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (-t) ^ (k + 1) / ((k + 1)! : ℝ)) (-((-θ) ^ k / (k ! : ℝ))) θ := by
  have hpow : HasDerivAt (fun t : ℝ ↦ (-t) ^ (k + 1))
      (((k + 1 : ℕ) : ℝ) * (-θ) ^ k * (-1 : ℝ)) θ :=
    (hasDerivAt_pow (k + 1) (-θ)).comp θ (hasDerivAt_id θ).neg
  refine (hpow.div_const (((k + 1)! : ℝ))).congr_deriv ?_
  have hk1 : ((k + 1)! : ℝ) = ((k + 1 : ℕ) : ℝ) * (k ! : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hk_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  rw [hk1]; field_simp [hk_ne, hk1_ne]

/-- Chain-rule differentiation of `(hermiteEvolve p t).eval (r t)` along a differentiable curve
`r : ℝ → ℝ` at any parameter $\theta \in \mathbb{R}$. -/
theorem hasDerivAt_eval_hermiteEvolve_comp (p : ℝ[X]) {r : ℝ → ℝ} {r' θ : ℝ}
    (hr : HasDerivAt r r' θ) :
    HasDerivAt (fun t ↦ (hermiteEvolve p t).eval (r t))
      ((Polynomial.derivative (hermiteEvolve p θ)).eval (r θ) * r' -
        (Polynomial.derivative^[2] (hermiteEvolve p θ)).eval (r θ)) θ := by
  let g : ℕ → ℝ → ℝ := fun i t ↦ (-t) ^ i / (i ! : ℝ)
  let g' : ℕ → ℝ := fun i ↦ match i with | 0 => 0 | k + 1 => -((-θ) ^ k / (k ! : ℝ))
  have hg : ∀ i, HasDerivAt (g i) (g' i) θ := fun i ↦ by
    cases i with
    | zero => simpa [g, g'] using hasDerivAt_const θ (1 : ℝ)
    | succ k => simpa [g, g'] using hasDerivAt_neg_pow_div_factorial k θ
  have hh : ∀ i, HasDerivAt (fun t ↦ (Polynomial.derivative^[2 * i] p).eval (r t))
      ((Polynomial.derivative (Polynomial.derivative^[2 * i] p)).eval (r θ) * r') θ :=
    fun i ↦ ((Polynomial.derivative^[2 * i] p).hasDerivAt (r θ)).comp θ hr
  have hsum : HasDerivAt (fun t ↦ ∑ i ∈ Finset.range (p.natDegree / 2 + 1),
      g i t * (Polynomial.derivative^[2 * i] p).eval (r t))
      (∑ i ∈ Finset.range (p.natDegree / 2 + 1),
        (g' i * (Polynomial.derivative^[2 * i] p).eval (r θ) +
          g i θ * ((Polynomial.derivative (Polynomial.derivative^[2 * i] p)).eval (r θ) * r')))
      θ :=
    HasDerivAt.fun_sum fun i _ ↦ (hg i).mul (hh i)
  have hev : (fun t ↦ (hermiteEvolve p t).eval (r t)) =
      fun t ↦ ∑ i ∈ Finset.range (p.natDegree / 2 + 1),
        g i t * (Polynomial.derivative^[2 * i] p).eval (r t) := by
    ext t; rw [hermiteEvolve_eq_sum_range, Polynomial.eval_finsetSum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Polynomial.eval_smul, smul_eq_mul]
  rw [hev]; refine hsum.congr_deriv ?_; rw [Finset.sum_add_distrib]
  have hpart1 : (∑ i ∈ Finset.range (p.natDegree / 2 + 1),
      g' i * (Polynomial.derivative^[2 * i] p).eval (r θ)) =
      -(Polynomial.derivative^[2] (hermiteEvolve p θ)).eval (r θ) := by
    rw [Finset.sum_range_succ']
    simp only [g', zero_mul, add_zero]
    rw [show Polynomial.derivative^[2] (hermiteEvolve p θ) =
        Polynomial.derivative (Polynomial.derivative (hermiteEvolve p θ)) from rfl,
      derivative_hermiteEvolve, derivative_hermiteEvolve]
    change _ = -(hermiteEvolve (Polynomial.derivative^[2] p) θ).eval (r θ)
    rw [hermiteEvolve_eq_sum_range, Polynomial.eval_finsetSum, ← Finset.sum_neg_distrib]
    have hsplit : (∑ i ∈ Finset.range (p.natDegree / 2),
        -(((-θ) ^ i / (i ! : ℝ)) * (Polynomial.derivative^[2 * (i + 1)] p).eval (r θ))) =
        ∑ i ∈ Finset.range (p.natDegree / 2 + 1),
          -(((-θ) ^ i / (i ! : ℝ)) *
            (Polynomial.derivative^[2 * i] (Polynomial.derivative^[2] p)).eval (r θ)) := by
      rw [Finset.sum_range_succ]
      have htail : (Polynomial.derivative^[2 * (p.natDegree / 2)]
          (Polynomial.derivative^[2] p)) = 0 := by
        rw [← Function.iterate_add_apply]; exact Polynomial.iterate_derivative_eq_zero (by omega)
      simp only [htail, Polynomial.eval_zero, mul_zero, neg_zero, add_zero]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [← Function.iterate_add_apply, show 2 * i + 2 = 2 * (i + 1) by omega]
    simp_rw [neg_mul, Polynomial.eval_smul, smul_eq_mul]
    rw [hsplit]; symm
    refine Finset.sum_subset (Finset.range_mono (by
        have := Polynomial.natDegree_iterate_derivative p 2; omega)) fun i hi hin ↦ ?_
    rw [Finset.mem_range] at hi hin
    rw [Polynomial.iterate_derivative_eq_zero (by omega), Polynomial.eval_zero, mul_zero, neg_zero]
  have hpart2 : (∑ i ∈ Finset.range (p.natDegree / 2 + 1),
      g i θ * ((Polynomial.derivative (Polynomial.derivative^[2 * i] p)).eval (r θ) * r')) =
      (Polynomial.derivative (hermiteEvolve p θ)).eval (r θ) * r' := by
    rw [derivative_hermiteEvolve, hermiteEvolve_eq_sum_range, Polynomial.eval_finsetSum,
      Finset.sum_mul]
    have hrew_summand : ∀ i,
        (((-θ) ^ i / (i ! : ℝ)) •
          (Polynomial.derivative^[2 * i] (Polynomial.derivative p))).eval (r θ) * r' =
        g i θ * ((Polynomial.derivative (Polynomial.derivative^[2 * i] p)).eval (r θ) * r') :=
      fun i ↦ by
        rw [Polynomial.eval_smul, smul_eq_mul,
          ← Function.iterate_succ_apply Polynomial.derivative (2 * i) p,
          Function.iterate_succ_apply' Polynomial.derivative (2 * i) p]
        change ((-θ) ^ i / (i ! : ℝ) *
          (Polynomial.derivative (Polynomial.derivative^[2 * i] p)).eval (r θ)) * r' =
          ((-θ) ^ i / (i ! : ℝ)) *
            ((Polynomial.derivative (Polynomial.derivative^[2 * i] p)).eval (r θ) * r')
        ring
    simp_rw [hrew_summand]
    symm; refine Finset.sum_subset (Finset.range_mono (by
        have := Polynomial.natDegree_derivative_le p; omega)) fun i hi hin ↦ ?_
    rw [Finset.mem_range] at hi hin
    rw [← Function.iterate_succ_apply' Polynomial.derivative (2 * i) p,
      Function.iterate_succ_apply Polynomial.derivative (2 * i) p,
      Polynomial.iterate_derivative_eq_zero (by omega), Polynomial.eval_zero, zero_mul, mul_zero]
  rw [hpart1, hpart2]; ring

/-- Heat PDE for `hermiteEvolve` at arbitrary parameter $\theta \in \mathbb{R}$:
$\frac{\partial}{\partial \theta} q(x, \theta) = -q_{xx}(x, \theta)$. -/
theorem hasDerivAt_eval_hermiteEvolve (p : ℝ[X]) (x θ : ℝ) :
    HasDerivAt (fun t ↦ (hermiteEvolve p t).eval x)
      (-(Polynomial.derivative^[2] (hermiteEvolve p θ)).eval x) θ := by
  simpa using hasDerivAt_eval_hermiteEvolve_comp p (hasDerivAt_const θ x)

/-- Heat PDE for `hermiteEvolve` at $\theta = 0$:
$\left.\frac{\partial}{\partial \theta}\right|_{\theta=0} q(x, \theta) = -p''(x)$. -/
theorem hasDerivAt_eval_hermiteEvolve_theta (p : ℝ[X]) (x : ℝ) :
    HasDerivAt (fun θ ↦ (hermiteEvolve p θ).eval x)
      (-(Polynomial.derivative^[2] p).eval x) 0 := by
  simpa [hermiteEvolve_zero] using hasDerivAt_eval_hermiteEvolve p x 0

/-- Implicit differentiation along a root path $q(r(\theta), \theta) = 0$ near $\theta = 0$:
$p'(r(0)) r'(0) - p''(r(0)) = 0$. -/
theorem hermite_root_deriv_at_zero (p : ℝ[X]) {r : ℝ → ℝ} {r' : ℝ}
    (hr : HasDerivAt r r' 0)
    (hroot : ∀ᶠ θ in 𝓝 0, (hermiteEvolve p θ).eval (r θ) = 0) :
    (Polynomial.derivative p).eval (r 0) * r' - (Polynomial.derivative^[2] p).eval (r 0) = 0 := by
  have h1 : HasDerivAt (fun θ ↦ (hermiteEvolve p θ).eval (r θ))
      ((Polynomial.derivative p).eval (r 0) * r' - (Polynomial.derivative^[2] p).eval (r 0)) 0 := by
    simpa [hermiteEvolve_zero] using hasDerivAt_eval_hermiteEvolve_comp p hr
  exact h1.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hroot)

/-- Explicit root velocity formula $r'(0) = p''(r(0)) / p'(r(0))$ when $r(0)$ is a simple root
($p'(r(0)) \ne 0$). -/
theorem hermite_root_deriv_at_zero_eq_div (p : ℝ[X]) {r : ℝ → ℝ} {r' : ℝ}
    (hr : HasDerivAt r r' 0)
    (hroot : ∀ᶠ θ in 𝓝 0, (hermiteEvolve p θ).eval (r θ) = 0)
    (hp' : (Polynomial.derivative p).eval (r 0) ≠ 0) :
    r' = (Polynomial.derivative^[2] p).eval (r 0) / (Polynomial.derivative p).eval (r 0) :=
  eq_div_of_mul_eq hp' (by linarith [sub_eq_zero.mp (hermite_root_deriv_at_zero p hr hroot)])

/-- Dyson Brownian motion drift comparison for the Hermite process: along any differentiable root
path $r(\theta)$ of $e^{-\theta \partial^2}\{\prod_k (x - \lambda_k)\}$ starting at $\lambda_i$
for pairwise distinct initial nodes $\lambda_0, \dots, \lambda_{n-1}$, the initial velocity
$r'(0)$ equals $\sum_{j \ne i} \frac{2}{\lambda_i - \lambda_j}$ and matches the classical
$\beta = 4$ Hermite drift `hermiteDrift 4 lam i`. -/
theorem hermite_nodal_root_deriv_at_zero {n : ℕ} {lam : Fin n → ℝ}
    (h : Pairwise fun j k ↦ lam j ≠ lam k) (i : Fin n) {r : ℝ → ℝ} {r' : ℝ}
    (hr : HasDerivAt r r' 0)
    (hroot : ∀ᶠ θ in 𝓝 0, (hermiteEvolve (nodalPoly lam) θ).eval (r θ) = 0)
    (hr0 : r 0 = lam i) :
    r' = (∑ j ∈ Finset.univ.erase i, 2 / (lam i - lam j)) ∧ r' = hermiteDrift 4 lam i := by
  have hdiv := hermite_root_deriv_at_zero_eq_div (nodalPoly lam) hr hroot
    (hr0 ▸ eval_derivative_nodalPoly_ne_zero h i)
  rw [hr0] at hdiv
  exact ⟨hdiv.trans (eval_second_derivative_div_derivative_nodalPoly h i),
    hdiv.trans (eval_second_derivative_div_derivative_nodalPoly_eq_hermiteDrift h i)⟩

end HermiteRootEvolution

end Papers.arxiv_2205_00495
