module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arghya Datta, "On the distribution of
   polynomials having a given number of irreducible factors over finite fields",
   arXiv:2206.12743, https://arxiv.org/abs/2206.12743, DOI:
   https://doi.org/10.1007/s40993-022-00423-9. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Papers.arxiv_2206_12743.Defs

import TauCeti.RingTheory.Polynomial.Factors

/-!
# Moments, Polynomial Zeta, and Generating Functions (`arxiv-2206.12743`)

Moment polynomials, Cauchy circle-integral coefficient extraction, polynomial zeta function,
degree-grouped generating series, and Euler products over $\mathbb{F}_q[t]$ from Arghya Datta's
*On the distribution of polynomials having a given number of irreducible factors over finite fields*
(`arXiv:2206.12743`, `main-6.tex`), unified under standard Lean
axioms via a minimum-factor-degree parameter `d₀`. Convergence conditions such as
$|u| < |z|^{-1}$ and $|u|^2 < |z|^{-1}$ (which treat $|0|^{-1} = +\infty$) are written in the
equivalent multiplication form `‖z * u‖ < 1`, `‖z * u ^ 2‖ < 1`, and `‖z * u ^ d₀‖ < 1`.

## Main declarations

* `monicOmegaMoment`, `rootFreeOmegaMoment`, `degGeOmegaMoment`: moment polynomials $M_z(n)$,
  $\widetilde{M}_z(n)$, and degree-$\ge d_0$ moments, with fiberwise expansions, complex
  differentiability, and Cauchy circle-integral coefficient extraction.
* `polyZeta`, `monicOmegaGenFun`, `rootFreeOmegaGenFun`, `degGeOmegaGenFun`: polynomial zeta
  function $\zeta(u) = (1 - q u)^{-1}$, bivariate generating series $G_z(u)$, $\widetilde{G}_z(u)$,
  degree-grouped `HasSum`, and Euler products.

## Source correspondence

* `main-6.tex` (`arXiv:2206.12743`):
  * `\label{la}` & `\label{lb}` (moment definitions): `monicOmegaMoment`, `rootFreeOmegaMoment`,
    `degGeOmegaMoment`.
  * `\label{l40}`: `monicOmegaGenFun`, `degGeOmegaGenFun`, `polyZeta`, `hasSum_monicOmegaMoment`,
    `hasProd_monicIrreducibles_monicOmegaGenFun`, `hasProd_monicIrreducibles_polyZeta`.
  * `\label{lh}` (root-free generating function): `rootFreeOmegaGenFun`,
    `hasSum_rootFreeOmegaMoment`, `hasProd_monicIrreduciblesDegGe_rootFreeOmegaGenFun`.

## Formalization Notes

None.
-/

public section

open Filter Set
open scoped Real Topology

namespace Papers.arxiv_2206_12743

open Polynomial

/-! ### 1. Moment Polynomials and Cauchy Coefficient Extraction -/

section Moments

/-- Moment sum $M_z(n) = \sum_{f \in \mathcal{M}_n} z^{\Omega(f)}$ over monic degree-`n`
polynomials in `F[X]`. -/
noncomputable def monicOmegaMoment (F : Type*) [Field F] [Finite F] (z : ℂ) (n : ℕ) : ℂ :=
  ∑ f ∈ monicPolysOfNatDegree F n, z ^ polyBigOmega f

/-- Definitional unfolding of `monicOmegaMoment`. -/
theorem monicOmegaMoment_def (F : Type*) [Field F] [Finite F] (z : ℂ) (n : ℕ) :
    monicOmegaMoment F z n = ∑ f ∈ monicPolysOfNatDegree F n, z ^ polyBigOmega f := by rfl

/-- Moment sum $\widetilde{M}_z(n) = \sum_{f \in \widetilde{\mathcal{M}}_n} z^{\Omega(f)}$ over
root-free monic degree-`n` polynomials in `F[X]`. -/
noncomputable def rootFreeOmegaMoment (F : Type*) [Field F] [Finite F] (z : ℂ) (n : ℕ) : ℂ :=
  ∑ f ∈ rootFreeMonicPolysOfDegree F n, z ^ polyBigOmega f

/-- Definitional unfolding of `rootFreeOmegaMoment`. -/
theorem rootFreeOmegaMoment_def (F : Type*) [Field F] [Finite F] (z : ℂ) (n : ℕ) :
    rootFreeOmegaMoment F z n = ∑ f ∈ rootFreeMonicPolysOfDegree F n, z ^ polyBigOmega f := by rfl

/-- Moment sum over monic degree-`n` polynomials in `F[X]` all of whose irreducible divisors have
`natDegree` at least `d₀`. -/
noncomputable def degGeOmegaMoment (F : Type*) [Field F] [Finite F] (d₀ : ℕ) (z : ℂ) (n : ℕ) : ℂ :=
  ∑ f ∈ degGeMonicPolysOfDegree F d₀ n, z ^ polyBigOmega f

/-- Definitional unfolding of `degGeOmegaMoment`. -/
theorem degGeOmegaMoment_def (F : Type*) [Field F] [Finite F] (d₀ : ℕ) (z : ℂ) (n : ℕ) :
    degGeOmegaMoment F d₀ z n = ∑ f ∈ degGeMonicPolysOfDegree F d₀ n, z ^ polyBigOmega f := by rfl

variable {F : Type*} [Field F] [Finite F]

@[simp, grind =]
theorem degGeOmegaMoment_zero (z : ℂ) (n : ℕ) :
    degGeOmegaMoment F 0 z n = monicOmegaMoment F z n := by
  rw [degGeOmegaMoment_def, degGeMonicPolysOfDegree_zero, monicOmegaMoment_def]

@[simp, grind =]
theorem degGeOmegaMoment_one (z : ℂ) (n : ℕ) :
    degGeOmegaMoment F 1 z n = monicOmegaMoment F z n := by
  rw [degGeOmegaMoment_def, degGeMonicPolysOfDegree_one, monicOmegaMoment_def]

@[simp, grind =]
theorem degGeOmegaMoment_two (z : ℂ) (n : ℕ) :
    degGeOmegaMoment F 2 z n = rootFreeOmegaMoment F z n := by
  rw [degGeOmegaMoment_def, degGeMonicPolysOfDegree_two, rootFreeOmegaMoment_def]

@[simp, grind =]
theorem degGeOmegaMoment_degree_zero (d₀ : ℕ) (z : ℂ) : degGeOmegaMoment F d₀ z 0 = 1 := by
  simp [degGeOmegaMoment_def]

@[simp, grind =]
theorem monicOmegaMoment_zero (z : ℂ) : monicOmegaMoment F z 0 = 1 := by
  rw [← degGeOmegaMoment_one, degGeOmegaMoment_degree_zero]

@[simp, grind =]
theorem rootFreeOmegaMoment_zero (z : ℂ) : rootFreeOmegaMoment F z 0 = 1 := by
  rw [← degGeOmegaMoment_two, degGeOmegaMoment_degree_zero]

@[simp, grind =]
theorem degGeOmegaMoment_one_left (d₀ n : ℕ) :
    degGeOmegaMoment F d₀ 1 n = ((degGeMonicPolysOfDegree F d₀ n).card : ℂ) := by
  simp [degGeOmegaMoment_def]

@[simp, grind =]
theorem monicOmegaMoment_one_left (n : ℕ) : monicOmegaMoment F 1 n = (Nat.card F : ℂ) ^ n := by
  rw [← degGeOmegaMoment_one, degGeOmegaMoment_one_left, degGeMonicPolysOfDegree_one,
    card_monicPolysOfNatDegree, Nat.cast_pow]

@[simp, grind =]
theorem rootFreeOmegaMoment_one_left (n : ℕ) :
    rootFreeOmegaMoment F 1 n = ((rootFreeMonicPolysOfDegree F n).card : ℂ) := by
  rw [← degGeOmegaMoment_two, degGeOmegaMoment_one_left, degGeMonicPolysOfDegree_two]

/-- Fiberwise polynomial expansion of `degGeOmegaMoment` in powers of `z` weighted by
`degGeMonicOmegaCount`. -/
theorem degGeOmegaMoment_eq_sum_degGeMonicOmegaCount (d₀ : ℕ) (z : ℂ) (n : ℕ) :
    degGeOmegaMoment F d₀ z n =
      ∑ k ∈ Finset.range (n + 1), (degGeMonicOmegaCount F d₀ n k : ℂ) * z ^ k := by
  rw [degGeOmegaMoment_def]
  have hmaps : ∀ f ∈ degGeMonicPolysOfDegree F d₀ n, polyBigOmega f ∈ Finset.range (n + 1) := by
    intro f hf; obtain ⟨hm, hdeg, _⟩ := mem_degGeMonicPolysOfDegree.mp hf
    have hle := polyBigOmega_le_natDegree hm.ne_zero; rw [Finset.mem_range]; omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_congr rfl fun f hf ↦ by rw [(Finset.mem_filter.mp hf).2],
    Finset.sum_const, nsmul_eq_mul, ← degGeMonicOmegaCount_def]

/-- Fiberwise polynomial expansion $M_z(n) = \sum_{k = 0}^n N(n, k) z^k$. -/
theorem monicOmegaMoment_eq_sum_monicOmegaCount (z : ℂ) (n : ℕ) :
    monicOmegaMoment F z n =
      ∑ k ∈ Finset.range (n + 1), (monicOmegaCount F n k : ℂ) * z ^ k := by
  simp_rw [← degGeOmegaMoment_one, degGeOmegaMoment_eq_sum_degGeMonicOmegaCount,
    degGeMonicOmegaCount_one]

/-- Fiberwise polynomial expansion $\widetilde{M}_z(n) = \sum_{k = 0}^n N'(n, k) z^k$. -/
theorem rootFreeOmegaMoment_eq_sum_rootFreeMonicOmegaCount (z : ℂ) (n : ℕ) :
    rootFreeOmegaMoment F z n =
      ∑ k ∈ Finset.range (n + 1), (rootFreeMonicOmegaCount F n k : ℂ) * z ^ k := by
  simp_rw [← degGeOmegaMoment_two, degGeOmegaMoment_eq_sum_degGeMonicOmegaCount,
    degGeMonicOmegaCount_two]

variable (F) in
/-- Complex differentiability of `z ↦ degGeOmegaMoment F d₀ z n` on all of `ℂ`. -/
theorem differentiable_degGeOmegaMoment (d₀ n : ℕ) :
    Differentiable ℂ (fun z : ℂ ↦ degGeOmegaMoment F d₀ z n) := by
  simp_rw [degGeOmegaMoment_def]; fun_prop

variable (F) in
/-- Complex differentiability of `z ↦ monicOmegaMoment F z n` on all of `ℂ`. -/
theorem differentiable_monicOmegaMoment (n : ℕ) :
    Differentiable ℂ (fun z : ℂ ↦ monicOmegaMoment F z n) := by
  simp_rw [← degGeOmegaMoment_one]; exact differentiable_degGeOmegaMoment F 1 n

variable (F) in
/-- Complex differentiability of `z ↦ rootFreeOmegaMoment F z n` on all of `ℂ`. -/
theorem differentiable_rootFreeOmegaMoment (n : ℕ) :
    Differentiable ℂ (fun z : ℂ ↦ rootFreeOmegaMoment F z n) := by
  simp_rw [← degGeOmegaMoment_two]; exact differentiable_degGeOmegaMoment F 2 n

private lemma circleIntegral_pow_div_pow_succ {r : ℝ} (hr : 0 < r) (m k : ℕ) :
    (∮ z in C(0, r), z ^ m / z ^ (k + 1)) =
      if m = k then 2 * (Real.pi : ℂ) * Complex.I else 0 := by
  have hcongr : (∮ z in C(0, r), z ^ m / z ^ (k + 1)) =
      ∮ z in C(0, r), (z - 0) ^ ((m : ℤ) - ((k + 1 : ℕ) : ℤ)) :=
    circleIntegral.integral_congr hr.le fun z hz ↦ by
      have hz0 : z ≠ 0 := fun h0 ↦ hr.ne (by simpa [h0] using hz)
      rw [sub_zero, zpow_sub₀ hz0, zpow_natCast, zpow_natCast]
  rw [hcongr]
  split_ifs with hmk
  · subst hmk; have hexp : (m : ℤ) - ((m + 1 : ℕ) : ℤ) = -1 := by omega
    simp_rw [hexp, zpow_neg_one]; exact circleIntegral.integral_sub_center_inv 0 hr.ne'
  · exact circleIntegral.integral_sub_zpow_of_ne (by omega) 0 0 r

/-- Cauchy circle-integral coefficient extraction for `degGeOmegaMoment` over any circle of radius
`r > 0`, valid for all `d₀, n, k : ℕ`. -/
theorem two_pi_I_inv_mul_circleIntegral_degGeOmegaMoment {r : ℝ} (hr : 0 < r) (d₀ n k : ℕ) :
    (2 * Real.pi * Complex.I)⁻¹ * (∮ z in C(0, r), degGeOmegaMoment F d₀ z n / z ^ (k + 1)) =
      (degGeMonicOmegaCount F d₀ n k : ℂ) := by
  have hint : ∀ f ∈ degGeMonicPolysOfDegree F d₀ n,
      CircleIntegrable (fun z : ℂ ↦ z ^ polyBigOmega f / z ^ (k + 1)) 0 r := fun _ _ ↦
    ContinuousOn.circleIntegrable hr.le <| ContinuousOn.div (by fun_prop) (by fun_prop)
      fun z hz ↦ pow_ne_zero _ fun h0 ↦ hr.ne (by simpa [h0] using hz)
  have hsum_div : (∮ z in C(0, r), degGeOmegaMoment F d₀ z n / z ^ (k + 1)) =
      ∑ f ∈ degGeMonicPolysOfDegree F d₀ n, ∮ z in C(0, r), z ^ polyBigOmega f / z ^ (k + 1) := by
    simp_rw [degGeOmegaMoment_def, Finset.sum_div]; exact circleIntegral.integral_fun_sum hint
  rw [hsum_div]
  simp_rw [circleIntegral_pow_div_pow_succ hr, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, nsmul_eq_mul, ← degGeMonicOmegaCount_def]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  field_simp

/-- Cauchy circle-integral coefficient extraction for `monicOmegaMoment` ($N(n, k)$) over any
circle of radius `r > 0`, valid for all `n, k : ℕ`. -/
theorem two_pi_I_inv_mul_circleIntegral_monicOmegaMoment {r : ℝ} (hr : 0 < r) (n k : ℕ) :
    (2 * Real.pi * Complex.I)⁻¹ * (∮ z in C(0, r), monicOmegaMoment F z n / z ^ (k + 1)) =
      (monicOmegaCount F n k : ℂ) := by
  simpa only [degGeOmegaMoment_one, degGeMonicOmegaCount_one] using
    two_pi_I_inv_mul_circleIntegral_degGeOmegaMoment (F := F) hr 1 n k

/-- Cauchy circle-integral coefficient extraction for `rootFreeOmegaMoment` ($N'(n, k)$) over any
circle of radius `r > 0`, valid for all `n, k : ℕ`. -/
theorem two_pi_I_inv_mul_circleIntegral_rootFreeOmegaMoment {r : ℝ} (hr : 0 < r) (n k : ℕ) :
    (2 * Real.pi * Complex.I)⁻¹ * (∮ z in C(0, r), rootFreeOmegaMoment F z n / z ^ (k + 1)) =
      (rootFreeMonicOmegaCount F n k : ℂ) := by
  simpa only [degGeOmegaMoment_two, degGeMonicOmegaCount_two] using
    two_pi_I_inv_mul_circleIntegral_degGeOmegaMoment (F := F) hr 2 n k

end Moments

/-! ### 2. Polynomial Zeta Function, Generating Functions, and Euler Products -/

section GeneratingFunctions

/-- Polynomial zeta function $\zeta(u) = (1 - q u)^{-1}$ associated to `F`. -/
noncomputable def polyZeta (F : Type*) (u : ℂ) : ℂ :=
  (1 - (Nat.card F : ℂ) * u)⁻¹

/-- Definitional unfolding of `polyZeta`. -/
theorem polyZeta_def (F : Type*) (u : ℂ) :
    polyZeta F u = (1 - (Nat.card F : ℂ) * u)⁻¹ := by rfl

/-- Bivariate generating function $G_z(u) = \sum_{f \in \mathcal{M}} z^{\Omega(f)} u^{\deg(f)}$. -/
noncomputable def monicOmegaGenFun (F : Type*) [Field F] (z u : ℂ) : ℂ :=
  ∑' f : monicPolys F, z ^ polyBigOmega f.1 * u ^ f.1.natDegree

/-- Definitional unfolding of `monicOmegaGenFun`. -/
theorem monicOmegaGenFun_def (F : Type*) [Field F] (z u : ℂ) :
    monicOmegaGenFun F z u = ∑' f : monicPolys F, z ^ polyBigOmega f.1 * u ^ f.1.natDegree := by
  rfl

/-- Bivariate generating function
$\widetilde{G}_z(u) = \sum_{f \in \widetilde{\mathcal{M}}} z^{\Omega(f)} u^{\deg(f)}$. -/
noncomputable def rootFreeOmegaGenFun (F : Type*) [Field F] (z u : ℂ) : ℂ :=
  ∑' f : rootFreeMonicPolys F, z ^ polyBigOmega f.1 * u ^ f.1.natDegree

/-- Definitional unfolding of `rootFreeOmegaGenFun`. -/
theorem rootFreeOmegaGenFun_def (F : Type*) [Field F] (z u : ℂ) :
    rootFreeOmegaGenFun F z u =
      ∑' f : rootFreeMonicPolys F, z ^ polyBigOmega f.1 * u ^ f.1.natDegree := by rfl

/-- Bivariate generating function over monic polynomials in `F[X]` all of whose irreducible
divisors have `natDegree` at least `d₀`. -/
noncomputable def degGeOmegaGenFun (F : Type*) [Field F] (d₀ : ℕ) (z u : ℂ) : ℂ :=
  ∑' f : {f : F[X] | f.Monic ∧ ∀ p : F[X], Irreducible p → p ∣ f → d₀ ≤ p.natDegree},
    z ^ polyBigOmega f.1 * u ^ f.1.natDegree

/-- Definitional unfolding of `degGeOmegaGenFun`. -/
theorem degGeOmegaGenFun_def (F : Type*) [Field F] (d₀ : ℕ) (z u : ℂ) :
    degGeOmegaGenFun F d₀ z u =
      ∑' f : {f : F[X] | f.Monic ∧ ∀ p : F[X], Irreducible p → p ∣ f → d₀ ≤ p.natDegree},
        z ^ polyBigOmega f.1 * u ^ f.1.natDegree := by rfl

variable {F : Type*} [Field F]

@[simp, grind =]
theorem degGeOmegaGenFun_zero (z u : ℂ) :
    degGeOmegaGenFun F 0 z u = monicOmegaGenFun F z u := by
  have hset : {f : F[X] | f.Monic ∧ ∀ p : F[X], Irreducible p → p ∣ f → 0 ≤ p.natDegree} =
      monicPolys F := by ext f; simp
  rw [degGeOmegaGenFun_def, monicOmegaGenFun_def,
    ← (Set.equivOfEq hset).tsum_eq
      (fun f : monicPolys F ↦ z ^ polyBigOmega f.1 * u ^ f.1.natDegree)]
  rfl

@[simp, grind =]
theorem degGeOmegaGenFun_one (z u : ℂ) :
    degGeOmegaGenFun F 1 z u = monicOmegaGenFun F z u := by
  have hset : {f : F[X] | f.Monic ∧ ∀ p : F[X], Irreducible p → p ∣ f → 1 ≤ p.natDegree} =
      monicPolys F := by
    ext f; simp only [Set.mem_ofPred_eq, mem_monicPolys]
    exact and_iff_left_of_imp fun _ _ hp _ ↦ hp.natDegree_pos
  rw [degGeOmegaGenFun_def, monicOmegaGenFun_def,
    ← (Set.equivOfEq hset).tsum_eq
      (fun f : monicPolys F ↦ z ^ polyBigOmega f.1 * u ^ f.1.natDegree)]
  rfl

@[simp, grind =]
theorem degGeOmegaGenFun_two (z u : ℂ) :
    degGeOmegaGenFun F 2 z u = rootFreeOmegaGenFun F z u := by
  have hset : {f : F[X] | f.Monic ∧ ∀ p : F[X], Irreducible p → p ∣ f → 2 ≤ p.natDegree} =
      rootFreeMonicPolys F := by ext f; exact mem_rootFreeMonicPolys_iff_irreducible_natDegree.symm
  rw [degGeOmegaGenFun_def, rootFreeOmegaGenFun_def,
    ← (Set.equivOfEq hset).tsum_eq
      (fun f : rootFreeMonicPolys F ↦ z ^ polyBigOmega f.1 * u ^ f.1.natDegree)]
  rfl

variable [Finite F]

variable (F) in
private noncomputable def monicIrreduciblesDegGeSigmaEquiv (d₀ : ℕ) :
    (Σ d : {d : ℕ // d₀ ≤ d}, monicIrreduciblesFinset F d.1) ≃ monicIrreduciblesDegGe F d₀ where
  toFun dp :=
    have ⟨hm, hi, hdeg⟩ := mem_monicIrreduciblesFinset.mp dp.2.2
    ⟨dp.2.1, mem_monicIrreduciblesDegGe.mpr ⟨hm, hi, by linarith [dp.1.2]⟩⟩
  invFun p :=
    have ⟨hm, hi, hge⟩ := mem_monicIrreduciblesDegGe.mp p.2
    ⟨⟨p.1.natDegree, hge⟩, ⟨p.1, mem_monicIrreduciblesFinset.mpr ⟨hm, hi, rfl⟩⟩⟩
  left_inv := fun ⟨⟨_, _⟩, ⟨_, hp⟩⟩ ↦ by
    have h := (mem_monicIrreduciblesFinset.mp hp).2.2; subst h; rfl
  right_inv _ := Subtype.ext rfl

lemma summable_natDegree_mul_pow_monicIrreduciblesDegGe {r : ℝ} (hr0 : 0 ≤ r)
    (hrq : (Nat.card F : ℝ) * r < 1) (d₀ : ℕ) :
    Summable (fun p : monicIrreduciblesDegGe F d₀ ↦ (p.1.natDegree : ℝ) * r ^ p.1.natDegree) := by
  set e := monicIrreduciblesDegGeSigmaEquiv F d₀
  rw [← e.summable_iff]
  have hsub : Summable (fun d : {d : ℕ // d₀ ≤ d} ↦ ((Nat.card F : ℝ) * r) ^ d.1) :=
    (summable_geometric_of_lt_one (by positivity) hrq).subtype _
  have hnn : ∀ dp : Σ d : {d : ℕ // d₀ ≤ d}, monicIrreduciblesFinset F d.1,
      0 ≤ ((fun p : monicIrreduciblesDegGe F d₀ ↦ (p.1.natDegree : ℝ) * r ^ p.1.natDegree) ∘ e)
        dp := fun _ ↦ by dsimp only [Function.comp_apply]; positivity
  rw [summable_sigma_of_nonneg hnn]
  refine ⟨fun _ ↦ (hasSum_fintype _).summable,
    hsub.of_nonneg_of_le (fun d ↦ tsum_nonneg fun p ↦ hnn ⟨d, p⟩) fun d ↦ ?_⟩
  rw [tsum_fintype]; dsimp only [Function.comp_apply]
  have hconst : (∑ p : monicIrreduciblesFinset F d.1,
      ((e ⟨d, p⟩).1.natDegree : ℝ) * r ^ (e ⟨d, p⟩).1.natDegree) =
      (monicIrreducibleCount F d.1 : ℝ) * ((d.1 : ℝ) * r ^ d.1) := by
    rw [Finset.sum_congr rfl fun p _ ↦ by
      have hdeg := (mem_monicIrreduciblesFinset.mp p.2).2.2
      change (p.1.natDegree : ℝ) * r ^ p.1.natDegree = (d.1 : ℝ) * r ^ d.1; rw [hdeg],
      Finset.sum_const, Finset.card_univ, Fintype.card_coe, card_monicIrreduciblesFinset,
      nsmul_eq_mul]
  rw [hconst]
  rcases Nat.eq_zero_or_pos d.1 with hd0 | hd_pos
  · rw [hd0, monicIrreducibleCount_zero, Nat.cast_zero, zero_mul]; positivity
  · have hbound : (d.1 : ℝ) * (monicIrreducibleCount F d.1 : ℝ) ≤ (Nat.card F : ℝ) ^ d.1 := by
      exact_mod_cast mul_monicIrreducibleCount_le_natCard_pow F hd_pos
    calc (monicIrreducibleCount F d.1 : ℝ) * ((d.1 : ℝ) * r ^ d.1)
        = ((d.1 : ℝ) * (monicIrreducibleCount F d.1 : ℝ)) * r ^ d.1 := by ring
      _ ≤ (Nat.card F : ℝ) ^ d.1 * r ^ d.1 := mul_le_mul_of_nonneg_right hbound (pow_nonneg hr0 _)
      _ = ((Nat.card F : ℝ) * r) ^ d.1 := (mul_pow _ _ _).symm

lemma summable_pow_monicIrreduciblesDegGe {r : ℝ} (hr0 : 0 ≤ r)
    (hrq : (Nat.card F : ℝ) * r < 1) (d₀ : ℕ) :
    Summable (fun p : monicIrreduciblesDegGe F d₀ ↦ r ^ p.1.natDegree) :=
  (summable_natDegree_mul_pow_monicIrreduciblesDegGe (F := F) hr0 hrq d₀).of_nonneg_of_le
    (fun _ ↦ pow_nonneg hr0 _) fun p ↦ le_mul_of_one_le_left (pow_nonneg hr0 _)
      (by exact_mod_cast (mem_monicIrreduciblesDegGe.mp p.2).2.1.natDegree_pos)

private noncomputable def toFinsuppOn {P : Type*} [DecidableEq P] (A : Finset P) (g : A → ℕ) :
    P →₀ ℕ :=
  Finsupp.onFinset A (fun p ↦ if hp : p ∈ A then g ⟨p, hp⟩ else 0) fun p hp ↦ by
    by_contra hnot; simp [hnot] at hp

private lemma toFinsuppOn_injective {P : Type*} [DecidableEq P] (A : Finset P) :
    Function.Injective (toFinsuppOn A) := fun _ _ h ↦ by
  ext q; simpa [toFinsuppOn, q.2] using Finsupp.ext_iff.mp h q.1

private noncomputable def finsuppCube {P : Type*} [DecidableEq P] (A : Finset P) (N : ℕ) :
    Finset (P →₀ ℕ) :=
  (Fintype.piFinset fun _ : A ↦ Finset.range N).map ⟨toFinsuppOn A, toFinsuppOn_injective A⟩

private lemma sum_finsuppCube_prod {P : Type*} [DecidableEq P] {R : Type*} [CommSemiring R]
    (v : P → R) (A : Finset P) (N : ℕ) :
    (∑ e ∈ finsuppCube A N, e.prod (fun p k ↦ v p ^ k)) =
      ∏ p ∈ A, ∑ k ∈ Finset.range N, v p ^ k := by
  rw [finsuppCube, Finset.sum_map]
  have hterm : ∀ g : A → ℕ, (toFinsuppOn A g).prod (fun p k ↦ v p ^ k) = ∏ q : A, v q.1 ^ g q :=
    fun g ↦ by
      have hsub : (toFinsuppOn A g).support ⊆ A := Finsupp.support_onFinset_subset
      rw [Finsupp.prod_of_support_subset (toFinsuppOn A g) hsub _ (fun _ _ ↦ pow_zero _),
        ← A.prod_coe_sort (fun p ↦ v p ^ (toFinsuppOn A g p))]
      exact Finset.prod_congr rfl fun q _ ↦ by simp [toFinsuppOn, q.2]
  simp_rw [Function.Embedding.coeFn_mk, hterm]
  rw [← Finset.prod_univ_sum]
  exact A.prod_coe_sort (fun p ↦ ∑ k ∈ Finset.range N, v p ^ k)

private lemma subset_finsuppCube {P : Type*} [DecidableEq P] {G : Finset (P →₀ ℕ)} {A : Finset P}
    {N : ℕ} (hA : G.biUnion Finsupp.support ⊆ A) (hN : ∀ e ∈ G, ∀ p ∈ A, e p < N) :
    G ⊆ finsuppCube A N := fun e he ↦ by
  rw [finsuppCube, Finset.mem_map]
  refine ⟨fun q ↦ e q.1, Fintype.mem_piFinset.mpr fun q ↦ Finset.mem_range.mpr (hN e he q.1 q.2),
    Finsupp.ext fun p ↦ ?_⟩
  simp only [Function.Embedding.coeFn_mk, toFinsuppOn, Finsupp.onFinset_apply]
  by_cases hp : p ∈ A
  · simp [hp]
  · simp only [hp, ↓reduceDIte]
    exact (Finsupp.notMem_support_iff.mp fun hs ↦ hp (hA (Finset.mem_biUnion.mpr ⟨e, he, hs⟩))).symm

private lemma summable_norm_and_hasProd_finsupp {P : Type*} {w : P → ℂ}
    (hw_lt : ∀ p : P, ‖w p‖ < 1) (hw_sum : Summable (fun p : P ↦ ‖w p‖)) :
    Summable (fun e : P →₀ ℕ ↦ ‖e.prod (fun p k ↦ w p ^ k)‖) ∧
      HasProd (fun p : P ↦ (1 - w p)⁻¹) (∑' e : P →₀ ℕ, e.prod (fun p k ↦ w p ^ k)) := by
  classical
  have hw_div : Summable (fun p : P ↦ ‖w p‖ / (1 - ‖w p‖)) := by
    refine Summable.of_norm_bounded_eventually (hw_sum.mul_left 2) ?_
    filter_upwards [hw_sum.tendsto_cofinite_zero.eventually_le_const one_half_pos] with p hp
    rw [Real.norm_of_nonneg (div_nonneg (norm_nonneg _) (by linarith)), div_le_iff₀ (by linarith)]
    nlinarith [norm_nonneg (w p)]
  set S : ℝ := ∑' p : P, ‖w p‖ / (1 - ‖w p‖)
  have hsum_norm : Summable (fun e : P →₀ ℕ ↦ ‖e.prod (fun p k ↦ w p ^ k)‖) := by
    refine summable_of_sum_le (c := Real.exp S) (fun _ ↦ norm_nonneg _) fun G ↦ ?_
    let A := G.biUnion Finsupp.support
    let N := G.sup (fun e ↦ e.support.sup e) + 1
    have hsub : G ⊆ finsuppCube A N := subset_finsuppCube subset_rfl fun e he p _ ↦ by
      by_cases hp : p ∈ e.support
      · exact Nat.lt_succ_of_le ((Finset.le_sup hp).trans
          (Finset.le_sup (f := fun e : P →₀ ℕ ↦ e.support.sup e) he))
      · rw [Finsupp.notMem_support_iff.mp hp]; exact Nat.succ_pos _
    have hnorm_prod : ∀ e : P →₀ ℕ,
        ‖e.prod (fun p k ↦ w p ^ k)‖ = e.prod (fun p k ↦ ‖w p‖ ^ k) := fun e ↦ by
      rw [Finsupp.prod, norm_prod]; exact Finset.prod_congr rfl fun _ _ ↦ norm_pow _ _
    simp_rw [hnorm_prod]
    calc ∑ e ∈ G, e.prod (fun p k ↦ ‖w p‖ ^ k)
        ≤ ∑ e ∈ finsuppCube A N, e.prod (fun p k ↦ ‖w p‖ ^ k) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
            Finset.prod_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) _
      _ = ∏ p ∈ A, ∑ k ∈ Finset.range N, ‖w p‖ ^ k := sum_finsuppCube_prod _ A N
      _ ≤ ∏ p ∈ A, Real.exp (‖w p‖ / (1 - ‖w p‖)) := by
          refine Finset.prod_le_prod₀ (fun p _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)
            fun p _ ↦ ?_
          have hpos : 0 < 1 - ‖w p‖ := sub_pos.mpr (hw_lt p)
          calc ∑ k ∈ Finset.range N, ‖w p‖ ^ k ≤ ∑' k : ℕ, ‖w p‖ ^ k :=
                (summable_geometric_of_lt_one (norm_nonneg _) (hw_lt p)).sum_le_tsum _
                  fun _ _ ↦ pow_nonneg (norm_nonneg _) _
            _ = ‖w p‖ / (1 - ‖w p‖) + 1 := by
                rw [tsum_geometric_of_lt_one (norm_nonneg _) (hw_lt p)]; field_simp [hpos.ne']; ring
            _ ≤ Real.exp (‖w p‖ / (1 - ‖w p‖)) := Real.add_one_le_exp _
      _ ≤ Real.exp S := by
          rw [← Real.exp_sum, Real.exp_le_exp]
          exact hw_div.sum_le_tsum A fun p _ ↦
            div_nonneg (norm_nonneg _) (sub_nonneg.mpr (hw_lt p).le)
  refine ⟨hsum_norm, ?_⟩
  rw [HasProd, SummationFilter.unconditional_filter, Metric.tendsto_atTop]
  intro ε hε
  have hhas := hsum_norm.of_norm.hasSum
  rw [HasSum, SummationFilter.unconditional_filter, Metric.tendsto_atTop] at hhas
  obtain ⟨F₀, hF₀⟩ := hhas (ε / 2) (half_pos hε)
  refine ⟨F₀.biUnion Finsupp.support, fun A hA₀ ↦ ?_⟩
  have hlimA : Tendsto (fun N : ℕ ↦ ∏ p ∈ A, ∑ k ∈ Finset.range N, w p ^ k) atTop
      (𝓝 (∏ p ∈ A, (1 - w p)⁻¹)) :=
    tendsto_finsetProd A fun p _ ↦ (hasSum_geometric_of_norm_lt_one (hw_lt p)).tendsto_sum_nat
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hlimA (ε / 2) (half_pos hε)
  let N := max (F₀.sup (fun e ↦ e.support.sup e) + 1) N₁
  have hsubF₀ : F₀ ⊆ finsuppCube A N := subset_finsuppCube hA₀ fun e he p _ ↦ by
    by_cases hp : p ∈ e.support
    · exact (Nat.lt_succ_of_le ((Finset.le_sup hp).trans
        (Finset.le_sup (f := fun e : P →₀ ℕ ↦ e.support.sup e) he))).trans_le (le_max_left _ _)
    · rw [Finsupp.notMem_support_iff.mp hp]; exact (Nat.succ_pos _).trans_le (le_max_left _ _)
  have hd1 := hN₁ N (le_max_right _ N₁)
  rw [← sum_finsuppCube_prod w A N, dist_comm] at hd1
  exact (dist_triangle _ (∑ e ∈ finsuppCube A N, e.prod (fun p k ↦ w p ^ k)) _).trans_lt
    (by linarith [hF₀ (finsuppCube A N) hsubF₀])

private lemma multiset_map_val_pmap_subtype {α : Type*} {P : α → Prop} (t : Multiset α)
    (ht : ∀ x ∈ t, P x) :
    (t.pmap (fun x hx ↦ (⟨x, hx⟩ : Subtype P)) ht).map Subtype.val = t := by
  induction t using Multiset.induction with
  | empty => rfl
  | cons _ _ ih => simp [ih]

variable (F) in
private noncomputable def finsuppEquivDegGeMonicPolys (d₀ : ℕ) :
    (monicIrreduciblesDegGe F d₀ →₀ ℕ) ≃
      {f : F[X] | f.Monic ∧ ∀ p : F[X], Irreducible p → p ∣ f → d₀ ≤ p.natDegree} := by
  classical
  refine Multiset.toFinsupp.symm.toEquiv.trans
    { toFun := fun s ↦
        ⟨(s.map Subtype.val).prod,
          monic_multiset_prod_of_monic s Subtype.val fun p _ ↦
            (mem_monicIrreduciblesDegGe.mp p.2).1,
          fun q hq hdvd ↦ by
            obtain ⟨r, hr, hqr⟩ := hq.prime.exists_mem_multiset_dvd hdvd
            obtain ⟨p, _, rfl⟩ := Multiset.mem_map.mp hr
            obtain ⟨_, hp_irr, hp_ge⟩ := mem_monicIrreduciblesDegGe.mp p.2
            rw [natDegree_eq_of_degree_eq
              (degree_eq_degree_of_associated (hq.associated_of_dvd hp_irr hqr))]
            exact hp_ge⟩
      invFun := fun f ↦
        (UniqueFactorizationMonoid.normalizedFactors f.1).pmap
          (fun p hp ↦ (⟨p, hp⟩ : monicIrreduciblesDegGe F d₀)) fun p hp ↦ by
            obtain ⟨hirr, hmon, hdvd⟩ := (Polynomial.mem_normalizedFactors_iff f.2.1.ne_zero).mp hp
            exact mem_monicIrreduciblesDegGe.mpr ⟨hmon, hirr, f.2.2 p hirr hdvd⟩
      left_inv := fun s ↦ by
        have hmon : ∀ p ∈ s.map Subtype.val, p.Monic := fun p hp ↦ by
          obtain ⟨q, _, rfl⟩ := Multiset.mem_map.mp hp; exact (mem_monicIrreduciblesDegGe.mp q.2).1
        have hirr : ∀ p ∈ s.map Subtype.val, Irreducible p := fun p hp ↦ by
          obtain ⟨q, _, rfl⟩ := Multiset.mem_map.mp hp
          exact (mem_monicIrreduciblesDegGe.mp q.2).2.1
        apply Multiset.map_injective Subtype.val_injective; dsimp only
        rw [multiset_map_val_pmap_subtype,
          UniqueFactorizationMonoid.normalizedFactors_prod_eq _ hirr]
        exact (Multiset.map_congr rfl fun p hp ↦ (hmon p hp).normalize_eq_self).trans
          (Multiset.map_id' _)
      right_inv := fun f ↦ Subtype.ext <| by
        dsimp only; rw [multiset_map_val_pmap_subtype]
        refine eq_of_monic_of_associated ?_ f.2.1
          (UniqueFactorizationMonoid.prod_normalizedFactors f.2.1.ne_zero)
        simpa using monic_multiset_prod_of_monic
          (UniqueFactorizationMonoid.normalizedFactors f.1) id fun p hp ↦
            ((Polynomial.mem_normalizedFactors_iff f.2.1.ne_zero).mp hp).2.1 }

omit [Finite F] in
private lemma finsuppEquivDegGeMonicPolys_term {d₀ : ℕ} (z u : ℂ)
    (e : monicIrreduciblesDegGe F d₀ →₀ ℕ) :
    z ^ polyBigOmega (finsuppEquivDegGeMonicPolys F d₀ e).1 *
        u ^ (finsuppEquivDegGeMonicPolys F d₀ e).1.natDegree =
      e.prod (fun p k ↦ (z * u ^ p.1.natDegree) ^ k) := by
  have hval : (finsuppEquivDegGeMonicPolys F d₀ e).1 = e.prod (fun p k ↦ p.1 ^ k) := by
    classical
    change (e.toMultiset.map Subtype.val).prod = e.prod (fun p k ↦ p.1 ^ k)
    rw [Finsupp.toMultiset_map, Finsupp.prod_toMultiset,
      Finsupp.prod_mapDomain_index_inj Subtype.val_injective]
  rw [hval]
  refine e.induction (by simp [Finsupp.prod_zero_index]) fun p k e' _ _ ih ↦ ?_
  have hp_mon : p.1.Monic := (mem_monicIrreduciblesDegGe.mp p.2).1
  have hp_irr : Irreducible p.1 := (mem_monicIrreduciblesDegGe.mp p.2).2.1
  have he'_mon : (e'.prod (fun q m ↦ q.1 ^ m)).Monic :=
    monic_prod_of_monic _ _ fun q _ ↦ ((mem_monicIrreduciblesDegGe.mp q.2).1).pow _
  have hprod_lhs : (Finsupp.single p k + e').prod (fun q m ↦ q.1 ^ m) =
      p.1 ^ k * e'.prod (fun q m ↦ q.1 ^ m) := by
    rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
      Finsupp.prod_single_index]; exact pow_zero _
  have hprod_rhs : (Finsupp.single p k + e').prod (fun q m ↦ (z * u ^ q.1.natDegree) ^ m) =
      (z * u ^ p.1.natDegree) ^ k * e'.prod (fun q m ↦ (z * u ^ q.1.natDegree) ^ m) := by
    rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
      Finsupp.prod_single_index]; exact pow_zero _
  rw [hprod_lhs, hprod_rhs, polyBigOmega_mul (hp_mon.pow k).ne_zero he'_mon.ne_zero,
    polyBigOmega_pow hp_mon.ne_zero k, polyBigOmega_irreducible hp_irr, mul_one,
    (hp_mon.pow k).natDegree_mul he'_mon, hp_mon.natDegree_pow k, pow_add, pow_add,
    mul_pow, pow_mul']
  linear_combination (z ^ k * u ^ (k * p.1.natDegree)) * ih

variable (F) in
private noncomputable def degGeSliceEquiv (d₀ : ℕ) :
    (Σ n : ℕ, degGeMonicPolysOfDegree F d₀ n) ≃
      {f : F[X] | f.Monic ∧ ∀ p : F[X], Irreducible p → p ∣ f → d₀ ≤ p.natDegree} where
  toFun nf :=
    have ⟨hm, _, hge⟩ := mem_degGeMonicPolysOfDegree.mp nf.2.2
    ⟨nf.2.1, hm, hge⟩
  invFun f := ⟨f.1.natDegree, ⟨f.1, mem_degGeMonicPolysOfDegree.mpr ⟨f.2.1, rfl, f.2.2⟩⟩⟩
  left_inv := fun ⟨_, ⟨_, hf⟩⟩ ↦ by
    have h := (mem_degGeMonicPolysOfDegree.mp hf).2.1; subst h; rfl
  right_inv _ := Subtype.ext rfl

lemma norm_mul_pow_lt_one_of_degGe {d₀ : ℕ} {z u : ℂ} (hu : ‖u‖ < (Nat.card F : ℝ)⁻¹)
    (hzu : ‖z * u ^ d₀‖ < 1) (p : monicIrreduciblesDegGe F d₀) :
    ‖z * u ^ p.1.natDegree‖ < 1 := by
  have hq2 : (2 : ℝ) ≤ (Nat.card F : ℝ) := by exact_mod_cast Finite.one_lt_card (α := F)
  have hu1 : ‖u‖ < 1 := hu.trans_le (inv_le_one_of_one_le₀ (by linarith))
  have hd : d₀ ≤ p.1.natDegree := (mem_monicIrreduciblesDegGe.mp p.2).2.2
  rw [show z * u ^ p.1.natDegree = (z * u ^ d₀) * u ^ (p.1.natDegree - d₀) by
    rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hd], norm_mul, norm_pow]
  exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg u) hu1.le)).trans_lt hzu

lemma natCard_mul_lt_one_of_lt_inv {r : ℝ} (hr : r < (Nat.card F : ℝ)⁻¹) :
    (Nat.card F : ℝ) * r < 1 := by
  have hq_pos : (0 : ℝ) < (Nat.card F : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  exact (mul_lt_mul_of_pos_left hr hq_pos).trans_eq (mul_inv_cancel₀ hq_pos.ne')

/-- Absolute summability of the defining series of `degGeOmegaGenFun F d₀ z u` for
`‖u‖ < (Nat.card F : ℝ)⁻¹` and `‖z * u ^ d₀‖ < 1`. -/
theorem summable_norm_degGeOmegaGenFun (d₀ : ℕ) {z u : ℂ}
    (hu : ‖u‖ < (Nat.card F : ℝ)⁻¹) (hzu : ‖z * u ^ d₀‖ < 1) :
    Summable (fun f :
        {f : F[X] | f.Monic ∧ ∀ p : F[X], Irreducible p → p ∣ f → d₀ ≤ p.natDegree} ↦
      ‖z ^ polyBigOmega f.1 * u ^ f.1.natDegree‖) := by
  have hw_sum : Summable (fun p : monicIrreduciblesDegGe F d₀ ↦ ‖z * u ^ p.1.natDegree‖) := by
    simp_rw [norm_mul, norm_pow]
    exact (summable_pow_monicIrreduciblesDegGe (F := F) (norm_nonneg u)
      (natCard_mul_lt_one_of_lt_inv hu) d₀).mul_left ‖z‖
  rw [← (finsuppEquivDegGeMonicPolys F d₀).summable_iff]
  exact (summable_norm_and_hasProd_finsupp
    (norm_mul_pow_lt_one_of_degGe (F := F) hu hzu) hw_sum).1.congr
    fun e ↦ congrArg norm (finsuppEquivDegGeMonicPolys_term z u e).symm

/-- Degree-grouped `HasSum` expansion of `degGeOmegaGenFun F d₀ z u` in terms of
`degGeOmegaMoment F d₀ z n` for `‖u‖ < (Nat.card F : ℝ)⁻¹` and `‖z * u ^ d₀‖ < 1`. -/
theorem hasSum_degGeOmegaMoment (d₀ : ℕ) {z u : ℂ}
    (hu : ‖u‖ < (Nat.card F : ℝ)⁻¹) (hzu : ‖z * u ^ d₀‖ < 1) :
    HasSum (fun n : ℕ ↦ degGeOmegaMoment F d₀ z n * u ^ n) (degGeOmegaGenFun F d₀ z u) := by
  have hsigma : HasSum
      (fun nf : Σ n : ℕ, degGeMonicPolysOfDegree F d₀ n ↦
        z ^ polyBigOmega nf.2.1 * u ^ nf.2.1.natDegree)
      (degGeOmegaGenFun F d₀ z u) := by
    rw [degGeOmegaGenFun_def]
    exact (degGeSliceEquiv F d₀).hasSum_iff.mpr
      (summable_norm_degGeOmegaGenFun d₀ hu hzu).of_norm.hasSum
  refine hsigma.sigma fun n ↦ ?_
  have hfin := hasSum_fintype
    (fun f : degGeMonicPolysOfDegree F d₀ n ↦ z ^ polyBigOmega f.1 * u ^ f.1.natDegree)
  have heq : (∑ f : degGeMonicPolysOfDegree F d₀ n,
      z ^ polyBigOmega f.1 * u ^ f.1.natDegree) = degGeOmegaMoment F d₀ z n * u ^ n := by
    rw [Finset.univ_eq_attach, degGeOmegaMoment_def, Finset.sum_mul,
      ← (degGeMonicPolysOfDegree F d₀ n).sum_attach (fun f ↦ z ^ polyBigOmega f * u ^ n)]
    exact Finset.sum_congr rfl fun f _ ↦ by rw [(mem_degGeMonicPolysOfDegree.mp f.2).2.1]
  rwa [heq] at hfin

/-- Euler product (`HasProd` form) for `degGeOmegaGenFun F d₀ z u` when
`‖u‖ < (Nat.card F : ℝ)⁻¹` and `‖z * u ^ d₀‖ < 1`. -/
theorem hasProd_monicIrreduciblesDegGe_degGeOmegaGenFun (d₀ : ℕ) {z u : ℂ}
    (hu : ‖u‖ < (Nat.card F : ℝ)⁻¹) (hzu : ‖z * u ^ d₀‖ < 1) :
    HasProd (fun p : monicIrreduciblesDegGe F d₀ ↦ (1 - z * u ^ p.1.natDegree)⁻¹)
      (degGeOmegaGenFun F d₀ z u) := by
  have hw_sum : Summable (fun p : monicIrreduciblesDegGe F d₀ ↦ ‖z * u ^ p.1.natDegree‖) := by
    simp_rw [norm_mul, norm_pow]
    exact (summable_pow_monicIrreduciblesDegGe (F := F) (norm_nonneg u)
      (natCard_mul_lt_one_of_lt_inv hu) d₀).mul_left ‖z‖
  have hp := (summable_norm_and_hasProd_finsupp
    (norm_mul_pow_lt_one_of_degGe (F := F) hu hzu) hw_sum).2
  have htsum : (∑' e : monicIrreduciblesDegGe F d₀ →₀ ℕ,
      e.prod (fun p k ↦ (z * u ^ p.1.natDegree) ^ k)) = degGeOmegaGenFun F d₀ z u := by
    rw [degGeOmegaGenFun_def, ← (finsuppEquivDegGeMonicPolys F d₀).tsum_eq]
    exact tsum_congr fun e ↦ (finsuppEquivDegGeMonicPolys_term z u e).symm
  rwa [htsum] at hp

/-- Euler product (`tprod` equality form) for `degGeOmegaGenFun F d₀ z u` when
`‖u‖ < (Nat.card F : ℝ)⁻¹` and `‖z * u ^ d₀‖ < 1`. -/
theorem tprod_monicIrreduciblesDegGe_degGeOmegaGenFun (d₀ : ℕ) {z u : ℂ}
    (hu : ‖u‖ < (Nat.card F : ℝ)⁻¹) (hzu : ‖z * u ^ d₀‖ < 1) :
    (∏' p : monicIrreduciblesDegGe F d₀, (1 - z * u ^ p.1.natDegree)⁻¹) =
      degGeOmegaGenFun F d₀ z u :=
  (hasProd_monicIrreduciblesDegGe_degGeOmegaGenFun d₀ hu hzu).tprod_eq

/-- Absolute summability of `monicOmegaGenFun F z u` when `‖u‖ < (Nat.card F : ℝ)⁻¹` and
`‖z * u‖ < 1`. -/
theorem summable_norm_monicOmegaGenFun {z u : ℂ} (hu : ‖u‖ < (Nat.card F : ℝ)⁻¹)
    (hzu : ‖z * u‖ < 1) :
    Summable (fun f : monicPolys F ↦ ‖z ^ polyBigOmega f.1 * u ^ f.1.natDegree‖) := by
  have hset : {f : F[X] | f.Monic ∧ ∀ p : F[X], Irreducible p → p ∣ f → 1 ≤ p.natDegree} =
      monicPolys F := by
    ext f; simp only [Set.mem_ofPred_eq, mem_monicPolys]
    exact and_iff_left_of_imp fun _ _ hp _ ↦ hp.natDegree_pos
  exact (Set.equivOfEq hset).summable_iff.mp
    (summable_norm_degGeOmegaGenFun (F := F) 1 hu (by simpa using hzu))

/-- Degree-grouped `HasSum` expansion $G_z(u) = \sum_{n = 0}^\infty M_z(n) u^n$ for
`‖u‖ < (Nat.card F : ℝ)⁻¹` and `‖z * u‖ < 1`. -/
theorem hasSum_monicOmegaMoment {z u : ℂ} (hu : ‖u‖ < (Nat.card F : ℝ)⁻¹) (hzu : ‖z * u‖ < 1) :
    HasSum (fun n : ℕ ↦ monicOmegaMoment F z n * u ^ n) (monicOmegaGenFun F z u) := by
  simpa only [degGeOmegaMoment_one, degGeOmegaGenFun_one] using
    hasSum_degGeOmegaMoment (F := F) 1 hu (by simpa using hzu)

/-- Euler product (`HasProd` form) $G_z(u) = \prod_{p \in \mathcal{P}} (1 - z u^{\deg(p)})^{-1}$
for `‖u‖ < (Nat.card F : ℝ)⁻¹` and `‖z * u‖ < 1`. -/
theorem hasProd_monicIrreducibles_monicOmegaGenFun {z u : ℂ} (hu : ‖u‖ < (Nat.card F : ℝ)⁻¹)
    (hzu : ‖z * u‖ < 1) :
    HasProd (fun p : monicIrreducibles F ↦ (1 - z * u ^ p.1.natDegree)⁻¹)
      (monicOmegaGenFun F z u) := by
  have hp := hasProd_monicIrreduciblesDegGe_degGeOmegaGenFun (F := F) 1 hu
    (by simpa using hzu)
  rw [degGeOmegaGenFun_one] at hp
  exact (Set.equivOfEq (monicIrreduciblesDegGe_one F)).hasProd_iff.mp hp

/-- Euler product (`tprod` equality form) for `monicOmegaGenFun F z u` when
`‖u‖ < (Nat.card F : ℝ)⁻¹` and `‖z * u‖ < 1`. -/
theorem tprod_monicIrreducibles_monicOmegaGenFun {z u : ℂ} (hu : ‖u‖ < (Nat.card F : ℝ)⁻¹)
    (hzu : ‖z * u‖ < 1) :
    (∏' p : monicIrreducibles F, (1 - z * u ^ p.1.natDegree)⁻¹) = monicOmegaGenFun F z u :=
  (hasProd_monicIrreducibles_monicOmegaGenFun hu hzu).tprod_eq

/-- Euler product (`HasProd` form) $\zeta(u) = \prod_{p \in \mathcal{P}} (1 - u^{\deg(p)})^{-1}$
for the polynomial zeta function when `‖u‖ < (Nat.card F : ℝ)⁻¹`. -/
theorem hasProd_monicIrreducibles_polyZeta {u : ℂ} (hu : ‖u‖ < (Nat.card F : ℝ)⁻¹) :
    HasProd (fun p : monicIrreducibles F ↦ (1 - u ^ p.1.natDegree)⁻¹) (polyZeta F u) := by
  have hq2 : (2 : ℝ) ≤ (Nat.card F : ℝ) := by exact_mod_cast Finite.one_lt_card (α := F)
  have hu1 : ‖(1 : ℂ) * u‖ < 1 := by
    rw [one_mul]; exact hu.trans_le (inv_le_one_of_one_le₀ (by linarith))
  have hqu : ‖(Nat.card F : ℂ) * u‖ < 1 := by
    rw [norm_mul, Complex.norm_natCast]; exact natCard_mul_lt_one_of_lt_inv hu
  have hgen_eq : monicOmegaGenFun F 1 u = polyZeta F u := by
    refine (hasSum_monicOmegaMoment (F := F) hu hu1).unique ?_
    rw [polyZeta_def]
    exact (hasSum_geometric_of_norm_lt_one hqu).congr_fun fun n ↦ by
      rw [monicOmegaMoment_one_left, mul_pow]
  rw [← hgen_eq]
  simpa only [one_mul] using hasProd_monicIrreducibles_monicOmegaGenFun (F := F) hu hu1

/-- Euler product (`tprod` equality form) for `polyZeta F u` when `‖u‖ < (Nat.card F : ℝ)⁻¹`. -/
theorem tprod_monicIrreducibles_polyZeta {u : ℂ} (hu : ‖u‖ < (Nat.card F : ℝ)⁻¹) :
    (∏' p : monicIrreducibles F, (1 - u ^ p.1.natDegree)⁻¹) = polyZeta F u :=
  (hasProd_monicIrreducibles_polyZeta hu).tprod_eq

/-- Absolute summability of `rootFreeOmegaGenFun F z u` when `‖u‖ < (Nat.card F : ℝ)⁻¹` and
`‖z * u ^ 2‖ < 1`. -/
theorem summable_norm_rootFreeOmegaGenFun {z u : ℂ} (hu : ‖u‖ < (Nat.card F : ℝ)⁻¹)
    (hzu : ‖z * u ^ 2‖ < 1) :
    Summable (fun f : rootFreeMonicPolys F ↦ ‖z ^ polyBigOmega f.1 * u ^ f.1.natDegree‖) := by
  have hset : {f : F[X] | f.Monic ∧ ∀ p : F[X], Irreducible p → p ∣ f → 2 ≤ p.natDegree} =
      rootFreeMonicPolys F := by ext f; exact mem_rootFreeMonicPolys_iff_irreducible_natDegree.symm
  exact (Set.equivOfEq hset).summable_iff.mp
    (summable_norm_degGeOmegaGenFun (F := F) 2 hu hzu)

/-- Degree-grouped `HasSum` expansion
$\widetilde{G}_z(u) = \sum_{n = 0}^\infty \widetilde{M}_z(n) u^n$ for `‖u‖ < (Nat.card F : ℝ)⁻¹`
and `‖z * u ^ 2‖ < 1`. -/
theorem hasSum_rootFreeOmegaMoment {z u : ℂ} (hu : ‖u‖ < (Nat.card F : ℝ)⁻¹)
    (hzu : ‖z * u ^ 2‖ < 1) :
    HasSum (fun n : ℕ ↦ rootFreeOmegaMoment F z n * u ^ n) (rootFreeOmegaGenFun F z u) := by
  simpa only [degGeOmegaMoment_two, degGeOmegaGenFun_two] using
    hasSum_degGeOmegaMoment (F := F) 2 hu hzu

/-- Euler product (`HasProd` form)
$\widetilde{G}_z(u) = \prod_{p \in \mathcal{P}_{\ge 2}} (1 - z u^{\deg(p)})^{-1}$ for
`‖u‖ < (Nat.card F : ℝ)⁻¹` and `‖z * u ^ 2‖ < 1`. -/
theorem hasProd_monicIrreduciblesDegGe_rootFreeOmegaGenFun {z u : ℂ}
    (hu : ‖u‖ < (Nat.card F : ℝ)⁻¹) (hzu : ‖z * u ^ 2‖ < 1) :
    HasProd (fun p : monicIrreduciblesDegGe F 2 ↦ (1 - z * u ^ p.1.natDegree)⁻¹)
      (rootFreeOmegaGenFun F z u) := by
  simpa only [degGeOmegaGenFun_two] using
    hasProd_monicIrreduciblesDegGe_degGeOmegaGenFun (F := F) 2 hu hzu

/-- Euler product (`tprod` equality form) for `rootFreeOmegaGenFun F z u` when
`‖u‖ < (Nat.card F : ℝ)⁻¹` and `‖z * u ^ 2‖ < 1`. -/
theorem tprod_monicIrreduciblesDegGe_rootFreeOmegaGenFun {z u : ℂ}
    (hu : ‖u‖ < (Nat.card F : ℝ)⁻¹) (hzu : ‖z * u ^ 2‖ < 1) :
    (∏' p : monicIrreduciblesDegGe F 2, (1 - z * u ^ p.1.natDegree)⁻¹) =
      rootFreeOmegaGenFun F z u :=
  (hasProd_monicIrreduciblesDegGe_rootFreeOmegaGenFun hu hzu).tprod_eq

end GeneratingFunctions

end Papers.arxiv_2206_12743
