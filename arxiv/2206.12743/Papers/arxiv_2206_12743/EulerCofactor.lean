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

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Papers.arxiv_2206_12743.GenFun

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# Selberg–Delange Co-Factors, Holomorphicity, and Limiting Euler Factors (`arxiv-2206.12743`)

Open convergence domains $\mathcal{R}, \widetilde{\mathcal{R}}$, holomorphic bivariate co-factors
$F_z(u), \widetilde{F}_z(u)$, zeta-power factorization $G_z(u) = \zeta(u)^z F_z(u)$, and the
limiting Euler factors $H(z)$ and $h(z)$ (with real positivity, `ZMod 2` factor extraction, and
Maclaurin power series) from Arghya Datta's
*On the distribution of polynomials having a given number of irreducible factors over finite fields*
(`arXiv:2206.12743`, `main-6.tex`), unified under standard Lean
axioms via a minimum-factor-degree parameter `d₀ ≥ 1`. Domain conditions such as
$|u| < |z|^{-1}$ and $|u|^2 < |z|^{-1}$ (which treat $|0|^{-1} = +\infty$) are expressed in the
equivalent multiplication form `‖z * u‖ < 1`, `‖z * u ^ 2‖ < 1`, and `‖z * u ^ d₀‖ < 1`.

## Main declarations

* `selbergDelangeRegion`, `rootFreeSelbergDelangeRegion`, `degGeSelbergDelangeRegion`,
  `monicOmegaCofactor`, `rootFreeOmegaCofactor`, `degGeOmegaCofactor`: open domains $\mathcal{R}$,
  $\widetilde{\mathcal{R}}$ and co-factors $F_z(u)$, $\widetilde{F}_z(u)$, with compact uniform
  convergence, joint holomorphicity, and $G_z(u) = \zeta(u)^z F_z(u)$.
* `monicEulerH`, `rootFreeEulerH`, `degGeEulerH`, `realMonicEulerH`, `realRootFreeEulerH`,
  `realDegGeEulerH`: limiting Euler factors $H(z)$, $h(z)$ and real counterparts, analyticity on
  open disks, `ZMod 2` quadratic-factor extraction, real-to-complex compatibility, positivity, and
  Maclaurin series.

## Source correspondence

* `main-6.tex` (`arXiv:2206.12743`):
  * `\label{l6}`: `monicEulerH`, `realMonicEulerH`, `differentiableOn_monicEulerH`,
    `analyticOnNhd_monicEulerH`, `realMonicEulerH_pos`.
  * `\label{l55}`, `\label{l621}`: `selbergDelangeRegion`, `monicOmegaCofactor`,
    `isOpen_selbergDelangeRegion`, `tendstoUniformlyOn_monicOmegaCofactor`,
    `differentiableOn_monicOmegaCofactor`, `monicOmegaGenFun_eq_polyZeta_cpow_mul_cofactor`.
  * `\label{lh}`: `rootFreeSelbergDelangeRegion`, `rootFreeOmegaCofactor`, `rootFreeEulerH`,
    `realRootFreeEulerH`, `analyticOnNhd_rootFreeEulerH`, `realRootFreeEulerH_pos`.

## Formalization Notes

None.
-/

public section

open Filter Set
open scoped Real Topology

namespace Papers.arxiv_2206_12743

open Polynomial

/-! ### 1. Regions $\mathcal{R}, \widetilde{\mathcal{R}}$, Co-Factors, and Joint Holomorphicity -/

section CoFactorsAndRegions

/-- Open bivariate region
$\mathcal{R} = \{(u, z) \in \mathbb{C}^2 : \|z\| < q,\; \|z u\| < 1,\; \|u\| < q^{-1/2}\}$. -/
noncomputable def selbergDelangeRegion (F : Type*) : Set (ℂ × ℂ) :=
  {uz : ℂ × ℂ |
    ‖uz.2‖ < (Nat.card F : ℝ) ∧ ‖uz.2 * uz.1‖ < 1 ∧ ‖uz.1‖ < ((Nat.card F : ℝ)) ^ (-(1 / 2 : ℝ))}

/-- Definitional unfolding of `selbergDelangeRegion`. -/
theorem selbergDelangeRegion_def (F : Type*) :
    selbergDelangeRegion F =
      {uz : ℂ × ℂ | ‖uz.2‖ < (Nat.card F : ℝ) ∧ ‖uz.2 * uz.1‖ < 1 ∧
        ‖uz.1‖ < ((Nat.card F : ℝ)) ^ (-(1 / 2 : ℝ))} := by rfl

/-- Open bivariate region
$\widetilde{\mathcal{R}} = \{(u, z) \in \mathbb{C}^2 :
\|z\| < q^2,\; \|z u^2\| < 1,\; \|u\| < q^{-1/2}\}$. -/
noncomputable def rootFreeSelbergDelangeRegion (F : Type*) : Set (ℂ × ℂ) :=
  {uz : ℂ × ℂ | ‖uz.2‖ < (Nat.card F : ℝ) ^ 2 ∧ ‖uz.2 * uz.1 ^ 2‖ < 1 ∧
    ‖uz.1‖ < ((Nat.card F : ℝ)) ^ (-(1 / 2 : ℝ))}

/-- Definitional unfolding of `rootFreeSelbergDelangeRegion`. -/
theorem rootFreeSelbergDelangeRegion_def (F : Type*) :
    rootFreeSelbergDelangeRegion F =
      {uz : ℂ × ℂ | ‖uz.2‖ < (Nat.card F : ℝ) ^ 2 ∧ ‖uz.2 * uz.1 ^ 2‖ < 1 ∧
        ‖uz.1‖ < ((Nat.card F : ℝ)) ^ (-(1 / 2 : ℝ))} := by rfl

/-- Open bivariate region
$\mathcal{R}_{d_0} = \{(u, z) \in \mathbb{C}^2 :
\|z\| < q^{d_0},\; \|z u^{d_0}\| < 1,\; \|u\| < q^{-1/2}\}$. -/
noncomputable def degGeSelbergDelangeRegion (F : Type*) (d₀ : ℕ) :
    Set (ℂ × ℂ) :=
  {uz : ℂ × ℂ | ‖uz.2‖ < (Nat.card F : ℝ) ^ d₀ ∧ ‖uz.2 * uz.1 ^ d₀‖ < 1 ∧
    ‖uz.1‖ < ((Nat.card F : ℝ)) ^ (-(1 / 2 : ℝ))}

/-- Definitional unfolding of `degGeSelbergDelangeRegion`. -/
theorem degGeSelbergDelangeRegion_def (F : Type*) (d₀ : ℕ) :
    degGeSelbergDelangeRegion F d₀ =
      {uz : ℂ × ℂ | ‖uz.2‖ < (Nat.card F : ℝ) ^ d₀ ∧ ‖uz.2 * uz.1 ^ d₀‖ < 1 ∧
        ‖uz.1‖ < ((Nat.card F : ℝ)) ^ (-(1 / 2 : ℝ))} := by rfl

/-- Selberg–Delange Euler-product co-factor
$F_z(u) = \prod_{p \in \mathcal{P}} (1 - z u^{\deg(p)})^{-1} (1 - u^{\deg(p)})^z$. -/
noncomputable def monicOmegaCofactor (F : Type*) [Semiring F] (z u : ℂ) : ℂ :=
  ∏' p : monicIrreducibles F, (1 - z * u ^ p.1.natDegree)⁻¹ * (1 - u ^ p.1.natDegree) ^ z

/-- Definitional unfolding of `monicOmegaCofactor`. -/
theorem monicOmegaCofactor_def (F : Type*) [Semiring F] (z u : ℂ) :
    monicOmegaCofactor F z u =
      ∏' p : monicIrreducibles F, (1 - z * u ^ p.1.natDegree)⁻¹ * (1 - u ^ p.1.natDegree) ^ z := by
  rfl

/-- Root-free Selberg–Delange Euler-product co-factor
$\widetilde{F}_z(u) = (1 - u)^{q z} \prod_{p \in \mathcal{P}_{\ge 2}}
(1 - z u^{\deg(p)})^{-1} (1 - u^{\deg(p)})^z$. -/
noncomputable def rootFreeOmegaCofactor (F : Type*) [Semiring F] (z u : ℂ) : ℂ :=
  (1 - u) ^ ((Nat.card F : ℂ) * z) *
    ∏' p : monicIrreduciblesDegGe F 2, (1 - z * u ^ p.1.natDegree)⁻¹ * (1 - u ^ p.1.natDegree) ^ z

/-- Definitional unfolding of `rootFreeOmegaCofactor`. -/
theorem rootFreeOmegaCofactor_def (F : Type*) [Semiring F] (z u : ℂ) :
    rootFreeOmegaCofactor F z u =
      (1 - u) ^ ((Nat.card F : ℂ) * z) *
        ∏' p : monicIrreduciblesDegGe F 2,
          (1 - z * u ^ p.1.natDegree)⁻¹ * (1 - u ^ p.1.natDegree) ^ z := by rfl

/-- Degree-$\ge d_0$ Selberg–Delange Euler-product co-factor. -/
noncomputable def degGeOmegaCofactor (F : Type*) [Semiring F] (d₀ : ℕ) (z u : ℂ) : ℂ :=
  (∏ d ∈ Finset.Ico 1 d₀, (1 - u ^ d) ^ ((monicIrreducibleCount F d : ℂ) * z)) *
    ∏' p : monicIrreduciblesDegGe F d₀,
      (1 - z * u ^ p.1.natDegree)⁻¹ * (1 - u ^ p.1.natDegree) ^ z

/-- Definitional unfolding of `degGeOmegaCofactor`. -/
theorem degGeOmegaCofactor_def (F : Type*) [Semiring F] (d₀ : ℕ) (z u : ℂ) :
    degGeOmegaCofactor F d₀ z u =
      (∏ d ∈ Finset.Ico 1 d₀, (1 - u ^ d) ^ ((monicIrreducibleCount F d : ℂ) * z)) *
        ∏' p : monicIrreduciblesDegGe F d₀,
          (1 - z * u ^ p.1.natDegree)⁻¹ * (1 - u ^ p.1.natDegree) ^ z := by rfl

section RegionLemmas

variable {F : Type*}

@[simp, grind =]
theorem mem_selbergDelangeRegion {uz : ℂ × ℂ} :
    uz ∈ selbergDelangeRegion F ↔ ‖uz.2‖ < (Nat.card F : ℝ) ∧ ‖uz.2 * uz.1‖ < 1 ∧
      ‖uz.1‖ < ((Nat.card F : ℝ)) ^ (-(1 / 2 : ℝ)) := by rfl

@[simp, grind =]
theorem mem_rootFreeSelbergDelangeRegion {uz : ℂ × ℂ} :
    uz ∈ rootFreeSelbergDelangeRegion F ↔ ‖uz.2‖ < (Nat.card F : ℝ) ^ 2 ∧ ‖uz.2 * uz.1 ^ 2‖ < 1 ∧
      ‖uz.1‖ < ((Nat.card F : ℝ)) ^ (-(1 / 2 : ℝ)) := by rfl

@[simp, grind =]
theorem mem_degGeSelbergDelangeRegion {d₀ : ℕ} {uz : ℂ × ℂ} :
    uz ∈ degGeSelbergDelangeRegion F d₀ ↔ ‖uz.2‖ < (Nat.card F : ℝ) ^ d₀ ∧ ‖uz.2 * uz.1 ^ d₀‖ < 1 ∧
      ‖uz.1‖ < ((Nat.card F : ℝ)) ^ (-(1 / 2 : ℝ)) := by rfl

@[simp, grind =]
theorem degGeSelbergDelangeRegion_one : degGeSelbergDelangeRegion F 1 = selbergDelangeRegion F := by
  ext uz; simp

@[simp, grind =]
theorem degGeSelbergDelangeRegion_two :
    degGeSelbergDelangeRegion F 2 = rootFreeSelbergDelangeRegion F := by rfl

variable (F) in
/-- Openness of `degGeSelbergDelangeRegion F d₀` in `ℂ × ℂ`. -/
theorem isOpen_degGeSelbergDelangeRegion (d₀ : ℕ) : IsOpen (degGeSelbergDelangeRegion F d₀) := by
  rw [degGeSelbergDelangeRegion_def]
  exact IsOpen.inter (isOpen_lt (f := fun uz : ℂ × ℂ ↦ ‖uz.2‖) (by fun_prop) continuous_const)
    (IsOpen.inter
      (isOpen_lt (f := fun uz : ℂ × ℂ ↦ ‖uz.2 * uz.1 ^ d₀‖) (by fun_prop) continuous_const)
      (isOpen_lt (f := fun uz : ℂ × ℂ ↦ ‖uz.1‖) (by fun_prop) continuous_const))

variable (F) in
/-- Openness of `selbergDelangeRegion F` in `ℂ × ℂ`. -/
theorem isOpen_selbergDelangeRegion : IsOpen (selbergDelangeRegion F) :=
  degGeSelbergDelangeRegion_one (F := F) ▸ isOpen_degGeSelbergDelangeRegion F 1

variable (F) in
/-- Openness of `rootFreeSelbergDelangeRegion F` in `ℂ × ℂ`. -/
theorem isOpen_rootFreeSelbergDelangeRegion : IsOpen (rootFreeSelbergDelangeRegion F) :=
  isOpen_degGeSelbergDelangeRegion F 2

@[simp, grind =]
theorem degGeOmegaCofactor_one [Semiring F] (z u : ℂ) :
    degGeOmegaCofactor F 1 z u = monicOmegaCofactor F z u := by
  rw [degGeOmegaCofactor_def, monicOmegaCofactor_def, show Finset.Ico 1 1 = ∅ by simp,
    Finset.prod_empty, one_mul,
    ← (Set.equivOfEq (monicIrreduciblesDegGe_one F)).tprod_eq
      (fun p : monicIrreducibles F ↦ (1 - z * u ^ p.1.natDegree)⁻¹ * (1 - u ^ p.1.natDegree) ^ z)]
  rfl

end RegionLemmas

variable {F : Type*} [Field F] [Finite F]

@[simp, grind =]
theorem degGeOmegaCofactor_two (z u : ℂ) :
    degGeOmegaCofactor F 2 z u = rootFreeOmegaCofactor F z u := by
  rw [degGeOmegaCofactor_def, rootFreeOmegaCofactor_def, show Finset.Ico 1 2 = {1} by decide,
    Finset.prod_singleton, pow_one, monicIrreducibleCount_one]

private lemma natCard_mul_sq_lt_one_of_lt_neg_half {r : ℝ} (hr0 : 0 ≤ r)
    (hr : r < (Nat.card F : ℝ) ^ (-(1 / 2 : ℝ))) :
    (Nat.card F : ℝ) * r ^ 2 < 1 ∧ r < 1 := by
  have hq2 : (2 : ℝ) ≤ (Nat.card F : ℝ) := by exact_mod_cast Finite.one_lt_card (α := F)
  have hq_pos : (0 : ℝ) < (Nat.card F : ℝ) := by linarith
  have hhalf_sq : ((Nat.card F : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = (Nat.card F : ℝ)⁻¹ := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hq_pos.le,
      show -(1 / 2 : ℝ) * (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one]
  exact ⟨natCard_mul_lt_one_of_lt_inv (F := F) (hhalf_sq ▸ pow_lt_pow_left₀ hr hr0 two_ne_zero),
    hr.trans (Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by norm_num))⟩

private noncomputable def cofactorLogTerm (d : ℕ) (uz : ℂ × ℂ) : ℂ :=
  uz.2 * Complex.log (1 - uz.1 ^ d) - Complex.log (1 - uz.2 * uz.1 ^ d)

private lemma one_sub_mem_slitPlane_of_norm_lt_one {w : ℂ} (hw : ‖w‖ < 1) :
    1 - w ∈ Complex.slitPlane := by
  simpa [sub_eq_add_neg] using Complex.mem_slitPlane_of_norm_lt_one (z := -w) (by simpa using hw)

private lemma norm_one_sub_ge_of_norm_lt_one {w : ℂ} : 1 - ‖w‖ ≤ ‖1 - w‖ := by
  simpa using norm_sub_norm_le (1 : ℂ) w

private lemma exp_cofactorLogTerm {d : ℕ} {uz : ℂ × ℂ} (hu : ‖uz.1 ^ d‖ < 1)
    (hzu : ‖uz.2 * uz.1 ^ d‖ < 1) :
    Complex.exp (cofactorLogTerm d uz) =
      (1 - uz.2 * uz.1 ^ d)⁻¹ * (1 - uz.1 ^ d) ^ uz.2 := by
  have hs1 := one_sub_mem_slitPlane_of_norm_lt_one hu
  have hs2 := one_sub_mem_slitPlane_of_norm_lt_one hzu
  rw [cofactorLogTerm, sub_eq_add_neg, add_comm, Complex.exp_add, Complex.exp_neg,
    Complex.exp_log (Complex.slitPlane_ne_zero hs2),
    Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero hs1),
    mul_comm uz.2 (Complex.log (1 - uz.1 ^ d))]

private lemma norm_pow_le_of_le_of_lt_one {u : ℂ} {r₀ : ℝ} {d : ℕ} (hd1 : 1 ≤ d)
    (hr₀0 : 0 ≤ r₀) (hr₀1 : r₀ < 1) (hu : ‖u‖ ≤ r₀) : ‖u‖ ^ d ≤ r₀ := by
  calc ‖u‖ ^ d = ‖u‖ * ‖u‖ ^ (d - 1) := by conv_lhs => rw [← Nat.sub_add_cancel hd1, pow_succ']
    _ ≤ r₀ * 1 := mul_le_mul hu (pow_le_one₀ (norm_nonneg _) (hu.trans hr₀1.le))
      (pow_nonneg (norm_nonneg _) _) hr₀0
    _ = r₀ := mul_one r₀

private lemma norm_cofactorLogTerm_le {d₀ d : ℕ} (hd₀ : 1 ≤ d₀) (hd : d₀ ≤ d)
    {Z r₀ ρ₀ : ℝ} (hZ : 0 ≤ Z) (hr₀0 : 0 ≤ r₀) (hr₀1 : r₀ < 1) (hρ₀1 : ρ₀ < 1)
    {uz : ℂ × ℂ} (hz : ‖uz.2‖ ≤ Z) (hu : ‖uz.1‖ ≤ r₀) (hzu : ‖uz.2 * uz.1 ^ d₀‖ ≤ ρ₀) :
    ‖cofactorLogTerm d uz‖ ≤
      (Z * (1 - r₀)⁻¹ / 2 + Z ^ 2 * (1 - ρ₀)⁻¹ / 2) * (r₀ ^ 2) ^ d := by
  have hud_r₀ : ‖uz.1‖ ^ d ≤ r₀ := norm_pow_le_of_le_of_lt_one (hd₀.trans hd) hr₀0 hr₀1 hu
  have hud_lt1 : ‖-uz.1 ^ d‖ < 1 := by rw [norm_neg, norm_pow]; exact hud_r₀.trans_lt hr₀1
  have hzud_ρ₀ : ‖uz.2 * uz.1 ^ d‖ ≤ ρ₀ := by
    rw [show uz.2 * uz.1 ^ d = (uz.2 * uz.1 ^ d₀) * uz.1 ^ (d - d₀) by
      rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hd], norm_mul, norm_pow]
    exact (mul_le_of_le_one_right (norm_nonneg _)
      (pow_le_one₀ (norm_nonneg _) (hu.trans hr₀1.le))).trans hzu
  have hzud_lt1 : ‖-(uz.2 * uz.1 ^ d)‖ < 1 := by rw [norm_neg]; exact hzud_ρ₀.trans_lt hρ₀1
  have hb1 : ‖Complex.log (1 + (-uz.1 ^ d)) - (-uz.1 ^ d)‖ ≤ (r₀ ^ 2) ^ d * (1 - r₀)⁻¹ / 2 := by
    refine (Complex.norm_log_one_add_sub_self_le hud_lt1).trans ?_
    rw [norm_neg, norm_pow, ← pow_mul, mul_comm d 2, pow_mul]
    exact div_le_div_of_nonneg_right (mul_le_mul
      (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (norm_nonneg _) hu 2) d)
      (inv_anti₀ (sub_pos.mpr hr₀1) (sub_le_sub_left hud_r₀ 1))
      (inv_nonneg.mpr (sub_nonneg.mpr (hud_r₀.trans hr₀1.le))) (by positivity)) zero_le_two
  have hb2 : ‖Complex.log (1 + (-(uz.2 * uz.1 ^ d))) - (-(uz.2 * uz.1 ^ d))‖ ≤
      Z ^ 2 * (r₀ ^ 2) ^ d * (1 - ρ₀)⁻¹ / 2 := by
    refine (Complex.norm_log_one_add_sub_self_le hzud_lt1).trans ?_
    rw [norm_neg]
    have hsq : ‖uz.2 * uz.1 ^ d‖ ^ 2 ≤ Z ^ 2 * (r₀ ^ 2) ^ d := by
      rw [norm_mul, norm_pow, mul_pow, ← pow_mul, mul_comm d 2, pow_mul]
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz 2)
        (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (norm_nonneg _) hu 2) d)
        (by positivity) (by positivity)
    exact div_le_div_of_nonneg_right (mul_le_mul hsq
      (inv_anti₀ (sub_pos.mpr hρ₀1) (sub_le_sub_left hzud_ρ₀ 1))
      (inv_nonneg.mpr (sub_nonneg.mpr (hzud_ρ₀.trans hρ₀1.le))) (by positivity)) zero_le_two
  rw [show cofactorLogTerm d uz = uz.2 * (Complex.log (1 + (-uz.1 ^ d)) - (-uz.1 ^ d)) -
    (Complex.log (1 + (-(uz.2 * uz.1 ^ d))) - (-(uz.2 * uz.1 ^ d))) by
    simp only [cofactorLogTerm, sub_eq_add_neg]; ring]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul]
  exact (add_le_add (mul_le_mul hz hb1 (norm_nonneg _) hZ) hb2).trans_eq (by ring)

private lemma exists_region_bounds_of_compact {d₀ : ℕ} {K : Set (ℂ × ℂ)} (hK : IsCompact K)
    (hKR : K ⊆ degGeSelbergDelangeRegion F d₀) :
    ∃ Z r₀ ρ₀ : ℝ, 0 ≤ Z ∧ 0 ≤ r₀ ∧ r₀ < (Nat.card F : ℝ) ^ (-(1 / 2 : ℝ)) ∧ ρ₀ < 1 ∧
      ∀ uz ∈ K, ‖uz.2‖ ≤ Z ∧ ‖uz.1‖ ≤ r₀ ∧ ‖uz.2 * uz.1 ^ d₀‖ ≤ ρ₀ := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨0, 0, 0, le_rfl, le_rfl,
      Real.rpow_pos_of_pos (Nat.cast_pos.mpr Nat.card_pos) _, zero_lt_one, by simp⟩
  · obtain ⟨uz₁, _, hmaxZ⟩ := hK.exists_isMaxOn hKne (by fun_prop : ContinuousOn (‖·.2‖) K)
    obtain ⟨uz₂, huz₂, hmaxU⟩ := hK.exists_isMaxOn hKne (by fun_prop : ContinuousOn (‖·.1‖) K)
    obtain ⟨uz₃, huz₃, hmaxZU⟩ := hK.exists_isMaxOn hKne
      (by fun_prop : ContinuousOn (fun uz : ℂ × ℂ ↦ ‖uz.2 * uz.1 ^ d₀‖) K)
    exact ⟨‖uz₁.2‖, ‖uz₂.1‖, ‖uz₃.2 * uz₃.1 ^ d₀‖, norm_nonneg _, norm_nonneg _,
      (mem_degGeSelbergDelangeRegion.mp (hKR huz₂)).2.2,
      (mem_degGeSelbergDelangeRegion.mp (hKR huz₃)).2.1,
      fun uz huz ↦ ⟨hmaxZ huz, hmaxU huz, hmaxZU huz⟩⟩

private lemma tendstoUniformlyOn_const_mul_of_bounded {ι α : Type*} {G : ι → α → ℂ} {g h : α → ℂ}
    {l : Filter ι} {K : Set α} {M : ℝ} (hM : 0 ≤ M) (hh : ∀ x ∈ K, ‖h x‖ ≤ M)
    (hG : TendstoUniformlyOn G g l K) :
    TendstoUniformlyOn (fun i x ↦ h x * G i x) (fun x ↦ h x * g x) l K := by
  rw [Metric.tendstoUniformlyOn_iff] at hG ⊢; intro ε hε
  have hMp : 0 < M + 1 := by linarith
  filter_upwards [hG (ε / (M + 1)) (div_pos hε hMp)] with i hi x hx
  rw [dist_eq_norm, ← mul_sub, norm_mul]
  have hd : ‖g x - G i x‖ < ε / (M + 1) := by simpa [dist_eq_norm] using hi x hx
  exact (mul_le_mul (hh x hx) hd.le (norm_nonneg _) hM).trans_lt
    ((mul_lt_mul_of_pos_right (lt_add_one M) (div_pos hε hMp)).trans_eq
      (mul_div_cancel₀ ε hMp.ne'))

private lemma tendstoUniformlyOn_degGe_infinite_prod {d₀ : ℕ} (hd₀ : 1 ≤ d₀) {K : Set (ℂ × ℂ)}
    (hK : IsCompact K) (hKR : K ⊆ degGeSelbergDelangeRegion F d₀) :
    TendstoUniformlyOn
      (fun (s : Finset (monicIrreduciblesDegGe F d₀)) (uz : ℂ × ℂ) ↦
        ∏ p ∈ s, (1 - uz.2 * uz.1 ^ p.1.natDegree)⁻¹ * (1 - uz.1 ^ p.1.natDegree) ^ uz.2)
      (fun uz ↦ ∏' p : monicIrreduciblesDegGe F d₀,
        (1 - uz.2 * uz.1 ^ p.1.natDegree)⁻¹ * (1 - uz.1 ^ p.1.natDegree) ^ uz.2)
      Filter.atTop K := by
  obtain ⟨Z, r₀, ρ₀, hZ, hr₀0, hr₀q, hρ₀1, hbd⟩ := exists_region_bounds_of_compact hK hKR
  obtain ⟨hqr₀, hr₀1⟩ := natCard_mul_sq_lt_one_of_lt_neg_half (F := F) hr₀0 hr₀q
  set C₀ : ℝ := Z * (1 - r₀)⁻¹ / 2 + Z ^ 2 * (1 - ρ₀)⁻¹ / 2
  have hu_sum := (summable_pow_monicIrreduciblesDegGe (F := F) (sq_nonneg r₀) hqr₀ d₀).mul_left C₀
  have hterm_le : ∀ (p : monicIrreduciblesDegGe F d₀) (uz : ℂ × ℂ), uz ∈ K →
      ‖cofactorLogTerm p.1.natDegree uz‖ ≤ C₀ * (r₀ ^ 2) ^ p.1.natDegree := fun p uz huz ↦
    norm_cofactorLogTerm_le hd₀ (mem_monicIrreduciblesDegGe.mp p.2).2.2 hZ hr₀0 hr₀1 hρ₀1
      (hbd uz huz).1 (hbd uz huz).2.1 (hbd uz huz).2.2
  have hbdd_re : BddAbove ((fun uz : ℂ × ℂ ↦
      (∑' p : monicIrreduciblesDegGe F d₀, cofactorLogTerm p.1.natDegree uz).re) '' K) := by
    refine ⟨∑' p : monicIrreduciblesDegGe F d₀, C₀ * (r₀ ^ 2) ^ p.1.natDegree, ?_⟩
    rintro _ ⟨uz, huz, rfl⟩
    have hs := hu_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ hterm_le p uz huz)
    exact (Complex.re_le_norm _).trans ((norm_tsum_le_tsum_norm hs).trans
      (hs.tsum_le_tsum (fun p ↦ hterm_le p uz huz) hu_sum))
  have h_slit : ∀ (p : monicIrreduciblesDegGe F d₀) (uz : ℂ × ℂ), uz ∈ K →
      ‖uz.1 ^ p.1.natDegree‖ < 1 ∧ ‖uz.2 * uz.1 ^ p.1.natDegree‖ < 1 := fun p uz huz ↦ by
    have hd : d₀ ≤ p.1.natDegree := (mem_monicIrreduciblesDegGe.mp p.2).2.2
    have hu_lt : ‖uz.1‖ < 1 := (hbd uz huz).2.1.trans_lt hr₀1
    refine ⟨by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hu_lt (by omega), ?_⟩
    rw [show uz.2 * uz.1 ^ p.1.natDegree =
      (uz.2 * uz.1 ^ d₀) * uz.1 ^ (p.1.natDegree - d₀) by
      rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hd], norm_mul, norm_pow]
    exact (mul_le_of_le_one_right (norm_nonneg _)
      (pow_le_one₀ (norm_nonneg _) hu_lt.le)).trans_lt ((hbd uz huz).2.2.trans_lt hρ₀1)
  refine (((tendstoUniformlyOn_tsum hu_sum hterm_le).comp_cexp hbdd_re).congr ?_).congr_right
    fun uz huz ↦ ?_
  · refine Eventually.of_forall fun s uz huz ↦ ?_
    simp only [Function.comp_apply, Complex.exp_sum]
    exact Finset.prod_congr rfl fun p _ ↦
      exp_cofactorLogTerm (h_slit p uz huz).1 (h_slit p uz huz).2
  · simp only [Function.comp_apply]
    have hs := Summable.of_norm (hu_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun p ↦ hterm_le p uz huz))
    exact ((hs.hasSum.cexp).congr_fun fun p ↦
      (exp_cofactorLogTerm (h_slit p uz huz).1 (h_slit p uz huz).2).symm).tprod_eq.symm

/-- Uniform convergence of the partial Euler products of `degGeOmegaCofactor F d₀` on compact
subsets of `degGeSelbergDelangeRegion F d₀` for `1 ≤ d₀`. -/
theorem tendstoUniformlyOn_degGeOmegaCofactor {d₀ : ℕ} (hd₀ : 1 ≤ d₀) {K : Set (ℂ × ℂ)}
    (hK : IsCompact K) (hKR : K ⊆ degGeSelbergDelangeRegion F d₀) :
    TendstoUniformlyOn
      (fun (s : Finset (monicIrreduciblesDegGe F d₀)) (uz : ℂ × ℂ) ↦
        (∏ d ∈ Finset.Ico 1 d₀, (1 - uz.1 ^ d) ^ ((monicIrreducibleCount F d : ℂ) * uz.2)) *
          ∏ p ∈ s, (1 - uz.2 * uz.1 ^ p.1.natDegree)⁻¹ * (1 - uz.1 ^ p.1.natDegree) ^ uz.2)
      (fun uz ↦ degGeOmegaCofactor F d₀ uz.2 uz.1) Filter.atTop K := by
  have hfin_cont : ContinuousOn
      (fun uz : ℂ × ℂ ↦
        ∏ d ∈ Finset.Ico 1 d₀, (1 - uz.1 ^ d) ^ ((monicIrreducibleCount F d : ℂ) * uz.2)) K :=
    continuousOn_finsetProd _ fun d hd ↦ ContinuousOn.cpow (by fun_prop) (by fun_prop)
      fun uz huz ↦ one_sub_mem_slitPlane_of_norm_lt_one <| by
        rw [norm_pow]; have hd1 := (Finset.mem_Ico.mp hd).1
        exact pow_lt_one₀ (norm_nonneg _) ((natCard_mul_sq_lt_one_of_lt_neg_half (F := F)
          (norm_nonneg _) (mem_degGeSelbergDelangeRegion.mp (hKR huz)).2.2).2) (by omega)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hfin_cont
  exact tendstoUniformlyOn_const_mul_of_bounded (le_max_right M 0)
    (fun uz huz ↦ (hM uz huz).trans (le_max_left M 0))
    (tendstoUniformlyOn_degGe_infinite_prod hd₀ hK hKR)

/-- Uniform convergence of the partial Euler products of `monicOmegaCofactor F` on compact subsets
of `selbergDelangeRegion F`. -/
theorem tendstoUniformlyOn_monicOmegaCofactor {K : Set (ℂ × ℂ)} (hK : IsCompact K)
    (hKR : K ⊆ selbergDelangeRegion F) :
    TendstoUniformlyOn
      (fun (s : Finset (monicIrreducibles F)) (uz : ℂ × ℂ) ↦
        ∏ p ∈ s, (1 - uz.2 * uz.1 ^ p.1.natDegree)⁻¹ * (1 - uz.1 ^ p.1.natDegree) ^ uz.2)
      (fun uz ↦ monicOmegaCofactor F uz.2 uz.1) Filter.atTop K := by
  have h1 := tendstoUniformlyOn_degGe_infinite_prod (F := F) le_rfl hK
    (degGeSelbergDelangeRegion_one (F := F).symm ▸ hKR)
  let e : monicIrreduciblesDegGe F 1 ≃ monicIrreducibles F :=
    Set.equivOfEq (monicIrreduciblesDegGe_one F)
  rw [Metric.tendstoUniformlyOn_iff] at h1 ⊢; intro ε hε
  obtain ⟨s₀, hs₀⟩ := Filter.eventually_atTop.mp (h1 ε hε)
  refine Filter.eventually_atTop.mpr ⟨s₀.map e.toEmbedding, fun t ht uz huz ↦ ?_⟩
  let t' : Finset (monicIrreduciblesDegGe F 1) := t.map e.symm.toEmbedding
  have ht' : s₀ ≤ t' := fun q hq ↦ by
    have hmem : e q ∈ t := ht (Finset.mem_map_of_mem e.toEmbedding hq)
    simpa [t', e.symm_apply_apply] using Finset.mem_map_of_mem e.symm.toEmbedding hmem
  have hprod_eq : (∏ p ∈ t',
      (1 - uz.2 * uz.1 ^ p.1.natDegree)⁻¹ * (1 - uz.1 ^ p.1.natDegree) ^ uz.2) =
      ∏ p ∈ t, (1 - uz.2 * uz.1 ^ p.1.natDegree)⁻¹ * (1 - uz.1 ^ p.1.natDegree) ^ uz.2 := by
    simp only [t', Finset.prod_map]; rfl
  have htprod_eq : (∏' p : monicIrreduciblesDegGe F 1,
      (1 - uz.2 * uz.1 ^ p.1.natDegree)⁻¹ * (1 - uz.1 ^ p.1.natDegree) ^ uz.2) =
      monicOmegaCofactor F uz.2 uz.1 := by rw [monicOmegaCofactor_def, ← e.tprod_eq]; rfl
  simpa only [hprod_eq, htprod_eq] using hs₀ t' ht' uz huz

/-- Uniform convergence of the partial Euler products of `rootFreeOmegaCofactor F` on compact
subsets of `rootFreeSelbergDelangeRegion F`. -/
theorem tendstoUniformlyOn_rootFreeOmegaCofactor {K : Set (ℂ × ℂ)} (hK : IsCompact K)
    (hKR : K ⊆ rootFreeSelbergDelangeRegion F) :
    TendstoUniformlyOn
      (fun (s : Finset (monicIrreduciblesDegGe F 2)) (uz : ℂ × ℂ) ↦
        (1 - uz.1) ^ ((Nat.card F : ℂ) * uz.2) *
          ∏ p ∈ s, (1 - uz.2 * uz.1 ^ p.1.natDegree)⁻¹ * (1 - uz.1 ^ p.1.natDegree) ^ uz.2)
      (fun uz ↦ rootFreeOmegaCofactor F uz.2 uz.1) Filter.atTop K := by
  simpa only [degGeOmegaCofactor_two, show Finset.Ico 1 2 = {1} by decide, Finset.prod_singleton,
    pow_one, monicIrreducibleCount_one] using
    tendstoUniformlyOn_degGeOmegaCofactor (F := F) (by decide : 1 ≤ 2) hK hKR

private noncomputable def cofactorLogFDeriv (d : ℕ) (uz : ℂ × ℂ) : (ℂ × ℂ) →L[ℂ] ℂ :=
  ((d : ℂ) * uz.2 * (uz.2 - 1) * uz.1 ^ (2 * d - 1) /
      ((1 - uz.2 * uz.1 ^ d) * (1 - uz.1 ^ d))) • ContinuousLinearMap.fst ℂ ℂ ℂ +
    (Complex.log (1 - uz.1 ^ d) + uz.1 ^ d / (1 - uz.2 * uz.1 ^ d)) •
      ContinuousLinearMap.snd ℂ ℂ ℂ

private lemma hasFDerivAt_cofactorLogTerm {d : ℕ} (hd1 : 1 ≤ d) {uz : ℂ × ℂ}
    (hu : ‖uz.1 ^ d‖ < 1) (hzu : ‖uz.2 * uz.1 ^ d‖ < 1) :
    HasFDerivAt (cofactorLogTerm d) (cofactorLogFDeriv d uz) uz := by
  have hs1 := one_sub_mem_slitPlane_of_norm_lt_one hu
  have hs2 := one_sub_mem_slitPlane_of_norm_lt_one hzu
  have hne1 : 1 - uz.1 ^ d ≠ 0 := Complex.slitPlane_ne_zero hs1
  have hne2 : 1 - uz.2 * uz.1 ^ d ≠ 0 := Complex.slitPlane_ne_zero hs2
  have hfst : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℂ ℂ ℂ) uz :=
    (ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt
  have hsnd : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℂ ℂ ℂ) uz :=
    (ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt
  have hpow : HasFDerivAt (fun w : ℂ × ℂ ↦ w.1 ^ d)
      (((d : ℂ) * uz.1 ^ (d - 1)) • ContinuousLinearMap.fst ℂ ℂ ℂ) uz :=
    (hasDerivAt_pow d uz.1).comp_hasFDerivAt uz hfst
  have hlog1 := ((hasFDerivAt_const (1 : ℂ) uz).fun_sub hpow).clog hs1
  have hlog2 := ((hasFDerivAt_const (1 : ℂ) uz).fun_sub (hsnd.fun_mul hpow)).clog hs2
  refine ((hsnd.fun_mul hlog1).fun_sub hlog2).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  dsimp only [cofactorLogFDeriv]
  simp only [add_apply, sub_apply, smul_apply, zero_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
  have hpow_comb : uz.1 ^ (d - 1) * uz.1 ^ d = uz.1 ^ (2 * d - 1) := by
    rw [← pow_add, show d - 1 + d = 2 * d - 1 by omega]
  field_simp [hne1, hne2]
  linear_combination (d : ℂ) * uz.2 * (uz.2 - 1) * v.1 * hpow_comb

private lemma norm_cofactorLogFDeriv_le {d₀ d : ℕ} (hd₀ : 1 ≤ d₀) (hd : d₀ ≤ d)
    {Z r₀ ρ₀ : ℝ} (hZ : 0 ≤ Z) (hr₀_pos : 0 < r₀) (hr₀1 : r₀ < 1) (hρ₀1 : ρ₀ < 1)
    {uz : ℂ × ℂ} (hz : ‖uz.2‖ ≤ Z) (hu : ‖uz.1‖ ≤ r₀) (hzu : ‖uz.2 * uz.1 ^ d₀‖ ≤ ρ₀) :
    ‖cofactorLogFDeriv d uz‖ ≤
      (Z * (Z + 1) * r₀⁻¹ / ((1 - ρ₀) * (1 - r₀)) + (1 - r₀)⁻¹ / 2 + Z / (1 - ρ₀)) *
        (d : ℝ) * (r₀ ^ 2) ^ d := by
  have hd1 : 1 ≤ d := hd₀.trans hd
  have h1r₀ : 0 < 1 - r₀ := sub_pos.mpr hr₀1
  have h1ρ₀ : 0 < 1 - ρ₀ := sub_pos.mpr hρ₀1
  have hud_r₀ : ‖uz.1‖ ^ d ≤ r₀ := norm_pow_le_of_le_of_lt_one hd1 hr₀_pos.le hr₀1 hu
  have hzud_ρ₀ : ‖uz.2 * uz.1 ^ d‖ ≤ ρ₀ := by
    rw [show uz.2 * uz.1 ^ d = (uz.2 * uz.1 ^ d₀) * uz.1 ^ (d - d₀) by
      rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hd], norm_mul, norm_pow]
    exact (mul_le_of_le_one_right (norm_nonneg _)
      (pow_le_one₀ (norm_nonneg _) (hu.trans hr₀1.le))).trans hzu
  have hden1 : 1 - r₀ ≤ ‖1 - uz.1 ^ d‖ :=
    (sub_le_sub_left (by rwa [norm_pow]) 1).trans norm_one_sub_ge_of_norm_lt_one
  have hden2 : 1 - ρ₀ ≤ ‖1 - uz.2 * uz.1 ^ d‖ :=
    (sub_le_sub_left hzud_ρ₀ 1).trans norm_one_sub_ge_of_norm_lt_one
  have hA : ‖(d : ℂ) * uz.2 * (uz.2 - 1) * uz.1 ^ (2 * d - 1) /
      ((1 - uz.2 * uz.1 ^ d) * (1 - uz.1 ^ d))‖ ≤
      (Z * (Z + 1) * r₀⁻¹ / ((1 - ρ₀) * (1 - r₀))) * (d : ℝ) * (r₀ ^ 2) ^ d := by
    rw [norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_natCast, norm_pow, norm_mul]
    have hz1 : ‖uz.2 - 1‖ ≤ Z + 1 := (norm_sub_le uz.2 1).trans (by norm_num; linarith)
    have hpow2d : ‖uz.1‖ ^ (2 * d - 1) ≤ r₀⁻¹ * (r₀ ^ 2) ^ d :=
      (pow_le_pow_left₀ (norm_nonneg _) hu (2 * d - 1)).trans_eq <| by
        have h2d : (r₀ ^ 2) ^ d = r₀ ^ (2 * d - 1) * r₀ := by
          rw [← pow_mul, ← pow_succ, show 2 * d - 1 + 1 = 2 * d by omega]
        rw [h2d]; field_simp [hr₀_pos.ne']
    have hnum : (d : ℝ) * ‖uz.2‖ * ‖uz.2 - 1‖ * ‖uz.1‖ ^ (2 * d - 1) ≤
        Z * (Z + 1) * r₀⁻¹ * (d : ℝ) * (r₀ ^ 2) ^ d :=
      (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg d)) hz1
        (norm_nonneg _) (by positivity)) hpow2d (by positivity) (by positivity)).trans_eq (by ring)
    exact (div_le_div₀ (by positivity) hnum (mul_pos h1ρ₀ h1r₀)
      (mul_le_mul hden2 hden1 h1r₀.le (h1ρ₀.le.trans hden2))).trans_eq (by ring)
  have hB : ‖Complex.log (1 - uz.1 ^ d) + uz.1 ^ d / (1 - uz.2 * uz.1 ^ d)‖ ≤
      ((1 - r₀)⁻¹ / 2 + Z / (1 - ρ₀)) * (d : ℝ) * (r₀ ^ 2) ^ d := by
    have hrew : Complex.log (1 - uz.1 ^ d) + uz.1 ^ d / (1 - uz.2 * uz.1 ^ d) =
        (Complex.log (1 + (-uz.1 ^ d)) - (-uz.1 ^ d)) +
          uz.2 * uz.1 ^ (2 * d) / (1 - uz.2 * uz.1 ^ d) := by
      have hne2 : 1 - uz.2 * uz.1 ^ d ≠ 0 :=
        Complex.slitPlane_ne_zero (one_sub_mem_slitPlane_of_norm_lt_one (hzud_ρ₀.trans_lt hρ₀1))
      have h2d : uz.1 ^ (2 * d) = (uz.1 ^ d) ^ 2 := by rw [← pow_mul, mul_comm 2 d]
      have hfrac : uz.1 ^ d / (1 - uz.2 * uz.1 ^ d) =
          uz.1 ^ d + uz.2 * uz.1 ^ (2 * d) / (1 - uz.2 * uz.1 ^ d) := by
        rw [h2d, div_eq_iff hne2, add_mul, div_mul_cancel₀ _ hne2]
        ring
      rw [hfrac, show 1 - uz.1 ^ d = 1 + (-uz.1 ^ d) by ring]
      ring
    have hlog_b : ‖Complex.log (1 + (-uz.1 ^ d)) - (-uz.1 ^ d)‖ ≤
        ((1 - r₀)⁻¹ / 2) * (r₀ ^ 2) ^ d := by
      refine (Complex.norm_log_one_add_sub_self_le
        (by rw [norm_neg, norm_pow]; exact hud_r₀.trans_lt hr₀1)).trans ?_
      rw [norm_neg, norm_pow, ← pow_mul, mul_comm d 2, pow_mul]
      exact (div_le_div_of_nonneg_right (mul_le_mul
        (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (norm_nonneg _) hu 2) d)
        (inv_anti₀ h1r₀ (sub_le_sub_left hud_r₀ 1))
        (inv_nonneg.mpr (sub_nonneg.mpr (hud_r₀.trans hr₀1.le))) (by positivity))
        zero_le_two).trans_eq (by ring)
    have htail_b : ‖uz.2 * uz.1 ^ (2 * d) / (1 - uz.2 * uz.1 ^ d)‖ ≤
        (Z / (1 - ρ₀)) * (r₀ ^ 2) ^ d := by
      rw [norm_div, norm_mul, norm_pow, pow_mul]
      exact (div_le_div₀ (by positivity) (mul_le_mul hz (pow_le_pow_left₀ (by positivity)
        (pow_le_pow_left₀ (norm_nonneg _) hu 2) d) (by positivity) hZ) h1ρ₀ hden2).trans_eq
        (by ring)
    rw [hrew]
    exact ((norm_add_le _ _).trans ((add_le_add hlog_b htail_b).trans_eq (by ring))).trans
      (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right (by positivity) (by exact_mod_cast hd1)) (by positivity))
  have hfst_norm : ‖ContinuousLinearMap.fst ℂ ℂ ℂ‖ ≤ 1 :=
    (ContinuousLinearMap.fst ℂ ℂ ℂ).opNorm_le_bound zero_le_one fun v ↦ by simp [Prod.norm_def]
  have hsnd_norm : ‖ContinuousLinearMap.snd ℂ ℂ ℂ‖ ≤ 1 :=
    (ContinuousLinearMap.snd ℂ ℂ ℂ).opNorm_le_bound zero_le_one fun v ↦ by simp [Prod.norm_def]
  have hbound_sum : ‖cofactorLogFDeriv d uz‖ ≤
      (Z * (Z + 1) * r₀⁻¹ / ((1 - ρ₀) * (1 - r₀))) * (d : ℝ) * (r₀ ^ 2) ^ d * 1 +
        ((1 - r₀)⁻¹ / 2 + Z / (1 - ρ₀)) * (d : ℝ) * (r₀ ^ 2) ^ d * 1 := by
    refine (norm_add_le _ _).trans ?_; rw [norm_smul, norm_smul]
    exact add_le_add (mul_le_mul hA hfst_norm (norm_nonneg _) (by positivity))
      (mul_le_mul hB hsnd_norm (norm_nonneg _) (by positivity))
  exact hbound_sum.trans_eq (by ring)

variable (F) in
/-- Joint complex differentiability (holomorphicity in two complex variables) of
`uz ↦ degGeOmegaCofactor F d₀ uz.2 uz.1` on `degGeSelbergDelangeRegion F d₀` for `1 ≤ d₀`. -/
theorem differentiableOn_degGeOmegaCofactor {d₀ : ℕ} (hd₀ : 1 ≤ d₀) :
    DifferentiableOn ℂ (fun uz : ℂ × ℂ ↦ degGeOmegaCofactor F d₀ uz.2 uz.1)
      (degGeSelbergDelangeRegion F d₀) := by
  intro uz₀ huz₀; refine DifferentiableAt.differentiableWithinAt ?_
  obtain ⟨hz₀, hzu₀, hu₀⟩ := mem_degGeSelbergDelangeRegion.mp huz₀
  set Z : ℝ := (‖uz₀.2‖ + (Nat.card F : ℝ) ^ d₀) / 2
  set ρ₀ : ℝ := (‖uz₀.2 * uz₀.1 ^ d₀‖ + 1) / 2
  set r₀ : ℝ := (‖uz₀.1‖ + (Nat.card F : ℝ) ^ (-(1 / 2 : ℝ))) / 2
  have hZ_gt : ‖uz₀.2‖ < Z := by dsimp [Z]; linarith
  have hZ_pos : 0 < Z := (norm_nonneg _).trans_lt hZ_gt
  have hρ₀_gt : ‖uz₀.2 * uz₀.1 ^ d₀‖ < ρ₀ := by dsimp [ρ₀]; linarith
  have hρ₀1 : ρ₀ < 1 := by dsimp [ρ₀]; linarith
  have hr₀_gt : ‖uz₀.1‖ < r₀ := by dsimp [r₀]; linarith
  have hr₀_pos : 0 < r₀ := (norm_nonneg _).trans_lt hr₀_gt
  obtain ⟨hqr₀, hr₀1⟩ := natCard_mul_sq_lt_one_of_lt_neg_half (F := F) hr₀_pos.le
    (by dsimp [r₀]; linarith)
  let W : Set (ℂ × ℂ) := {uz | ‖uz.2‖ < Z ∧ ‖uz.2 * uz.1 ^ d₀‖ < ρ₀ ∧ ‖uz.1‖ < r₀}
  have hW_open : IsOpen W :=
    IsOpen.inter (isOpen_lt (f := fun uz : ℂ × ℂ ↦ ‖uz.2‖) (by fun_prop) continuous_const)
      (IsOpen.inter
        (isOpen_lt (f := fun uz : ℂ × ℂ ↦ ‖uz.2 * uz.1 ^ d₀‖) (by fun_prop) continuous_const)
        (isOpen_lt (f := fun uz : ℂ × ℂ ↦ ‖uz.1‖) (by fun_prop) continuous_const))
  obtain ⟨δ, hδ_pos, hballW⟩ := Metric.isOpen_iff.mp hW_open uz₀ ⟨hZ_gt, hρ₀_gt, hr₀_gt⟩
  set U := Metric.ball uz₀ δ
  have huz₀U : uz₀ ∈ U := Metric.mem_ball_self hδ_pos
  have hslitU : ∀ (p : monicIrreduciblesDegGe F d₀) (uz : ℂ × ℂ), uz ∈ U →
      ‖uz.1 ^ p.1.natDegree‖ < 1 ∧ ‖uz.2 * uz.1 ^ p.1.natDegree‖ < 1 := fun p uz huz ↦ by
    obtain ⟨_, hzu, hu⟩ := hballW huz
    have hd : d₀ ≤ p.1.natDegree := (mem_monicIrreduciblesDegGe.mp p.2).2.2
    have hu1 : ‖uz.1‖ < 1 := hu.trans hr₀1
    refine ⟨by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hu1 (by omega), ?_⟩
    rw [show uz.2 * uz.1 ^ p.1.natDegree =
      (uz.2 * uz.1 ^ d₀) * uz.1 ^ (p.1.natDegree - d₀) by
      rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hd], norm_mul, norm_pow]
    exact (mul_le_of_le_one_right (norm_nonneg _)
      (pow_le_one₀ (norm_nonneg _) hu1.le)).trans_lt (hzu.trans hρ₀1)
  set C₁ : ℝ := Z * (Z + 1) * r₀⁻¹ / ((1 - ρ₀) * (1 - r₀)) + (1 - r₀)⁻¹ / 2 + Z / (1 - ρ₀)
  have hu_fderiv_sum :=
    (summable_natDegree_mul_pow_monicIrreduciblesDegGe (F := F) (sq_nonneg r₀) hqr₀ d₀).mul_left C₁
  set C₀ : ℝ := Z * (1 - r₀)⁻¹ / 2 + Z ^ 2 * (1 - ρ₀)⁻¹ / 2
  have hsum_uz₀ : Summable
      (fun p : monicIrreduciblesDegGe F d₀ ↦ cofactorLogTerm p.1.natDegree uz₀) :=
    Summable.of_norm (((summable_pow_monicIrreduciblesDegGe (F := F) (sq_nonneg r₀) hqr₀
      d₀).mul_left C₀).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun p ↦
        norm_cofactorLogTerm_le hd₀ (mem_monicIrreduciblesDegGe.mp p.2).2.2
          hZ_pos.le hr₀_pos.le hr₀1 hρ₀1 hZ_gt.le hr₀_gt.le hρ₀_gt.le)
  have hf_has : ∀ (p : monicIrreduciblesDegGe F d₀) (w : ℂ × ℂ), w ∈ U →
      HasFDerivAt (cofactorLogTerm p.1.natDegree) (cofactorLogFDeriv p.1.natDegree w) w :=
    fun p w hw ↦ hasFDerivAt_cofactorLogTerm (hd₀.trans (mem_monicIrreduciblesDegGe.mp p.2).2.2)
      (hslitU p w hw).1 (hslitU p w hw).2
  have hf_bd : ∀ (p : monicIrreduciblesDegGe F d₀) (w : ℂ × ℂ), w ∈ U →
      ‖cofactorLogFDeriv p.1.natDegree w‖ ≤ C₁ * ((p.1.natDegree : ℝ) * (r₀ ^ 2) ^ p.1.natDegree) :=
    fun p w hw ↦ by
      obtain ⟨hz, hzu, hu⟩ := hballW hw
      exact (norm_cofactorLogFDeriv_le hd₀ (mem_monicIrreduciblesDegGe.mp p.2).2.2
        hZ_pos.le hr₀_pos hr₀1 hρ₀1 hz.le hu.le hzu.le).trans_eq (mul_assoc _ _ _)
  have htsum_fderiv := hasFDerivAt_tsum_of_isPreconnected hu_fderiv_sum Metric.isOpen_ball
    (convex_ball uz₀ δ).isPreconnected hf_has hf_bd huz₀U hsum_uz₀ huz₀U
  have hprod_diff : DifferentiableAt ℂ
      (fun uz : ℂ × ℂ ↦ ∏' p : monicIrreduciblesDegGe F d₀,
        (1 - uz.2 * uz.1 ^ p.1.natDegree)⁻¹ * (1 - uz.1 ^ p.1.natDegree) ^ uz.2) uz₀ := by
    refine htsum_fderiv.differentiableAt.cexp.congr_of_eventuallyEq ?_
    filter_upwards [Metric.isOpen_ball.mem_nhds huz₀U] with uz huz
    have hsum_uz := summable_of_summable_hasFDerivAt_of_isPreconnected hu_fderiv_sum
      Metric.isOpen_ball (convex_ball uz₀ δ).isPreconnected hf_has hf_bd huz₀U hsum_uz₀ huz
    exact ((hsum_uz.hasSum.cexp).congr_fun fun p ↦
      (exp_cofactorLogTerm (hslitU p uz huz).1 (hslitU p uz huz).2).symm).tprod_eq
  have hfin_diff : DifferentiableAt ℂ
      (fun uz : ℂ × ℂ ↦
        ∏ d ∈ Finset.Ico 1 d₀, (1 - uz.1 ^ d) ^ ((monicIrreducibleCount F d : ℂ) * uz.2)) uz₀ := by
    let g : ℕ → ℂ × ℂ → ℂ := fun d uz ↦ (1 - uz.1 ^ d) ^ ((monicIrreducibleCount F d : ℂ) * uz.2)
    have hterm : ∀ d ∈ Finset.Ico 1 d₀, DifferentiableAt ℂ (g d) uz₀ := fun d hd ↦
      DifferentiableAt.cpow (by fun_prop) (by fun_prop) <|
        one_sub_mem_slitPlane_of_norm_lt_one <| by
          rw [norm_pow]; have hd1 := (Finset.mem_Ico.mp hd).1
          exact pow_lt_one₀ (norm_nonneg _) (hr₀_gt.trans hr₀1) (by omega)
    exact (HasFDerivAt.finsetProd (g := g) (g' := fun d ↦ fderiv ℂ (g d) uz₀)
      fun d hd ↦ (hterm d hd).hasFDerivAt).differentiableAt
  exact hfin_diff.mul hprod_diff

variable (F) in
/-- Joint complex differentiability (holomorphicity in two complex variables) of
`uz ↦ monicOmegaCofactor F uz.2 uz.1` on `selbergDelangeRegion F`. -/
theorem differentiableOn_monicOmegaCofactor :
    DifferentiableOn ℂ (fun uz : ℂ × ℂ ↦ monicOmegaCofactor F uz.2 uz.1)
      (selbergDelangeRegion F) := by
  simpa only [degGeOmegaCofactor_one, degGeSelbergDelangeRegion_one] using
    differentiableOn_degGeOmegaCofactor F (d₀ := 1) le_rfl

variable (F) in
/-- Joint complex differentiability (holomorphicity in two complex variables) of
`uz ↦ rootFreeOmegaCofactor F uz.2 uz.1` on `rootFreeSelbergDelangeRegion F`. -/
theorem differentiableOn_rootFreeOmegaCofactor :
    DifferentiableOn ℂ (fun uz : ℂ × ℂ ↦ rootFreeOmegaCofactor F uz.2 uz.1)
      (rootFreeSelbergDelangeRegion F) := by
  simpa only [degGeOmegaCofactor_two, degGeSelbergDelangeRegion_two] using
    differentiableOn_degGeOmegaCofactor F (d₀ := 2) (by decide)

private lemma neg_log_one_sub_natCard_mul_eq_tsum {u : ℂ} (hu : ‖u‖ < (Nat.card F : ℝ)⁻¹) :
    -Complex.log (1 - (Nat.card F : ℂ) * u) =
      ∑' p : monicIrreducibles F, (-Complex.log (1 - u ^ p.1.natDegree)) := by
  have hq2 : (2 : ℝ) ≤ (Nat.card F : ℝ) := by exact_mod_cast Finite.one_lt_card (α := F)
  have hq_pos : (0 : ℝ) < (Nat.card F : ℝ) := by linarith
  set r₁ : ℝ := (‖u‖ + (Nat.card F : ℝ)⁻¹) / 2
  have hr₁_gt : ‖u‖ < r₁ := by dsimp [r₁]; linarith
  have hr₁_pos : 0 < r₁ := (norm_nonneg u).trans_lt hr₁_gt
  have hr₁_lt : r₁ < (Nat.card F : ℝ)⁻¹ := by dsimp [r₁]; linarith
  have hr₁_half : r₁ ≤ 1 / 2 :=
    hr₁_lt.le.trans ((by norm_num : (2 : ℝ)⁻¹ = 1 / 2) ▸ (inv_le_inv₀ hq_pos two_pos).mpr hq2)
  let e1 : monicIrreduciblesDegGe F 1 ≃ monicIrreducibles F :=
    Set.equivOfEq (monicIrreduciblesDegGe_one F)
  have hu_maj : Summable (fun p : monicIrreducibles F ↦ (3 / 2 : ℝ) * r₁ ^ p.1.natDegree) :=
    e1.summable_iff.mp ((summable_pow_monicIrreduciblesDegGe (F := F) hr₁_pos.le
      (natCard_mul_lt_one_of_lt_inv hr₁_lt) 1).mul_left (3 / 2))
  have hterm_bound : ∀ (p : monicIrreducibles F) (w : ℂ), w ∈ Metric.ball (0 : ℂ) r₁ →
      ‖-Complex.log (1 - w ^ p.1.natDegree)‖ ≤ (3 / 2 : ℝ) * r₁ ^ p.1.natDegree := fun p w hw ↦ by
    rw [Metric.mem_ball, dist_zero_right] at hw
    have hd_pos := (mem_monicIrreducibles.mp p.2).2.natDegree_pos
    have hwd_r₁ : ‖w ^ p.1.natDegree‖ ≤ r₁ ^ p.1.natDegree := by
      rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg w) hw.le _
    have hwd_half : ‖-w ^ p.1.natDegree‖ ≤ 1 / 2 := by
      rw [norm_neg]
      exact hwd_r₁.trans ((pow_le_of_le_one hr₁_pos.le (by linarith) hd_pos.ne').trans hr₁_half)
    rw [norm_neg, show 1 - w ^ p.1.natDegree = 1 + (-w ^ p.1.natDegree) by ring]
    exact (Complex.norm_log_one_add_half_le_self hwd_half).trans
      (by rw [norm_neg]; exact mul_le_mul_of_nonneg_left hwd_r₁ (by norm_num))
  have hg₂_cont : ContinuousOn
      (fun w : ℂ ↦ ∑' p : monicIrreducibles F, (-Complex.log (1 - w ^ p.1.natDegree)))
      (Metric.ball 0 r₁) :=
    continuousOn_tsum (fun p ↦ (ContinuousOn.clog (by fun_prop) fun w hw ↦ by
      rw [Metric.mem_ball, dist_zero_right] at hw
      have hd_pos := (mem_monicIrreducibles.mp p.2).2.natDegree_pos
      exact one_sub_mem_slitPlane_of_norm_lt_one (by
        rw [norm_pow]
        exact pow_lt_one₀ (norm_nonneg _) (hw.trans_le (hr₁_half.trans (by norm_num)))
          hd_pos.ne')).neg) hu_maj hterm_bound
  have hg₁_cont : ContinuousOn (fun w : ℂ ↦ -Complex.log (1 - (Nat.card F : ℂ) * w))
      (Metric.ball 0 r₁) :=
    (ContinuousOn.clog (by fun_prop) fun w hw ↦ by
      rw [Metric.mem_ball, dist_zero_right] at hw
      exact one_sub_mem_slitPlane_of_norm_lt_one (by
        rw [norm_mul, Complex.norm_natCast]
        exact natCard_mul_lt_one_of_lt_inv (hw.trans hr₁_lt))).neg
  have hexp_eq : ∀ w ∈ Metric.ball (0 : ℂ) r₁,
      Complex.exp (-Complex.log (1 - (Nat.card F : ℂ) * w)) =
        Complex.exp (∑' p : monicIrreducibles F, (-Complex.log (1 - w ^ p.1.natDegree))) := by
    intro w hw; have hw_norm : ‖w‖ < r₁ := by simpa using hw
    have hw_inv : ‖w‖ < (Nat.card F : ℝ)⁻¹ := hw_norm.trans hr₁_lt
    have hslit_q : 1 - (Nat.card F : ℂ) * w ∈ Complex.slitPlane :=
      one_sub_mem_slitPlane_of_norm_lt_one (by
        rw [norm_mul, Complex.norm_natCast]; exact natCard_mul_lt_one_of_lt_inv hw_inv)
    have hsum_w := Summable.of_norm
      (hu_maj.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun p ↦ hterm_bound p w hw)
    have hprod_log : Complex.exp
        (∑' p : monicIrreducibles F, (-Complex.log (1 - w ^ p.1.natDegree))) =
        ∏' p : monicIrreducibles F, (1 - w ^ p.1.natDegree)⁻¹ := by
      refine ((hsum_w.hasSum.cexp).congr_fun fun p ↦ ?_).tprod_eq.symm
      have hslit_p := one_sub_mem_slitPlane_of_norm_lt_one (by
        rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _)
          (hw_norm.trans_le (hr₁_half.trans (by norm_num)))
          (mem_monicIrreducibles.mp p.2).2.natDegree_pos.ne')
      simp only [Function.comp_apply, Complex.exp_neg,
        Complex.exp_log (Complex.slitPlane_ne_zero hslit_p)]
    rw [hprod_log, tprod_monicIrreducibles_polyZeta hw_inv, polyZeta_def,
      Complex.exp_neg, Complex.exp_log (Complex.slitPlane_ne_zero hslit_q)]
  set k : ℂ → ℂ := fun w ↦
    (-Complex.log (1 - (Nat.card F : ℂ) * w) -
      ∑' p : monicIrreducibles F, (-Complex.log (1 - w ^ p.1.natDegree))) /
      (2 * Real.pi * Complex.I)
  have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hk_int : ∀ w ∈ Metric.ball (0 : ℂ) r₁, ∃ m : ℤ, k w = (m : ℂ) := fun w hw ↦ by
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp (hexp_eq w hw)
    refine ⟨m, ?_⟩
    dsimp only [k]
    rw [div_eq_iff h2piI, sub_eq_iff_eq_add', ← hm]
  have hk0 : k 0 = 0 := by
    dsimp only [k]
    simp [fun p : monicIrreducibles F ↦ (mem_monicIrreducibles.mp p.2).2.natDegree_pos.ne']
  have hpre : IsPreconnected ((fun w : ℂ ↦ (k w).re) '' Metric.ball 0 r₁) :=
    (convex_ball (0 : ℂ) r₁).isPreconnected.image _
      (Complex.continuous_re.comp_continuousOn ((hg₁_cont.sub hg₂_cont).div_const _))
  have hu_mem : u ∈ Metric.ball (0 : ℂ) r₁ := by simpa using hr₁_gt
  obtain ⟨m, hku⟩ := hk_int u hu_mem
  have hm0 : m = 0 := by
    by_contra hm_ne
    have h0_mem : (0 : ℝ) ∈ (fun w : ℂ ↦ (k w).re) '' Metric.ball 0 r₁ :=
      ⟨0, Metric.mem_ball_self hr₁_pos, by simp [hk0]⟩
    have hm_mem : (m : ℝ) ∈ (fun w : ℂ ↦ (k w).re) '' Metric.ball 0 r₁ :=
      ⟨u, hu_mem, by simp [hku]⟩
    have hhalf_mem : (if 0 < m then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) ∈
        (fun w : ℂ ↦ (k w).re) '' Metric.ball 0 r₁ := by
      split_ifs with hpos
      · have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hpos
        exact hpre.Icc_subset h0_mem hm_mem ⟨by norm_num, by linarith⟩
      · have hm_neg1 : (m : ℝ) ≤ -1 := by exact_mod_cast (by omega : m ≤ -1)
        exact hpre.Icc_subset hm_mem h0_mem ⟨by linarith, by norm_num⟩
    obtain ⟨w, hw, hw_eq⟩ := hhalf_mem; obtain ⟨n, hn⟩ := hk_int w hw
    dsimp only at hw_eq; rw [hn, Complex.intCast_re] at hw_eq
    split_ifs at hw_eq
    · have : (2 * n : ℤ) = 1 := by exact_mod_cast (by linarith : (2 * (n : ℝ)) = 1)
      omega
    · have : (2 * n : ℤ) = -1 := by exact_mod_cast (by linarith : (2 * (n : ℝ)) = -1)
      omega
  rw [hm0, Int.cast_zero] at hku
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp hku).resolve_right h2piI)

variable (F) in
private noncomputable def monicIrreduciblesLtEquiv (d₀ : ℕ) :
    (Σ d : Finset.Ico 1 d₀, monicIrreduciblesFinset F d.1) ≃
      ({p : monicIrreducibles F | ¬ d₀ ≤ p.1.natDegree} : Set (monicIrreducibles F)) where
  toFun dp :=
    have ⟨hm, hi, hdeg⟩ := mem_monicIrreduciblesFinset.mp dp.2.2
    ⟨⟨dp.2.1, mem_monicIrreducibles.mpr ⟨hm, hi⟩⟩,
      not_le.mpr (hdeg.symm ▸ (Finset.mem_Ico.mp dp.1.2).2)⟩
  invFun p :=
    have ⟨hm, hi⟩ := mem_monicIrreducibles.mp p.1.2
    ⟨⟨p.1.1.natDegree, Finset.mem_Ico.mpr ⟨hi.natDegree_pos, Nat.lt_of_not_le p.2⟩⟩,
      ⟨p.1.1, mem_monicIrreduciblesFinset.mpr ⟨hm, hi, rfl⟩⟩⟩
  left_inv := fun ⟨⟨_, _⟩, ⟨_, hp⟩⟩ ↦ by
    have h := (mem_monicIrreduciblesFinset.mp hp).2.2; subst h; rfl
  right_inv _ := Subtype.ext (Subtype.ext rfl)

/-- Zeta-power co-factor factorization
$G_{d_0, z}(u) = \zeta(u)^z F_{d_0, z}(u)$ for `1 ≤ d₀`, `‖u‖ < (Nat.card F : ℝ)⁻¹`, and
`‖z * u ^ d₀‖ < 1`. -/
theorem degGeOmegaGenFun_eq_polyZeta_cpow_mul_cofactor {d₀ : ℕ} (hd₀ : 1 ≤ d₀) {z u : ℂ}
    (hu : ‖u‖ < (Nat.card F : ℝ)⁻¹) (hzu : ‖z * u ^ d₀‖ < 1) :
    degGeOmegaGenFun F d₀ z u = polyZeta F u ^ z * degGeOmegaCofactor F d₀ z u := by
  have hq2 : (2 : ℝ) ≤ (Nat.card F : ℝ) := by exact_mod_cast Finite.one_lt_card (α := F)
  have hq_pos : (0 : ℝ) < (Nat.card F : ℝ) := by linarith
  have hu_half : ‖u‖ ≤ 1 / 2 :=
    hu.le.trans ((by norm_num : (2 : ℝ)⁻¹ = 1 / 2) ▸ (inv_le_inv₀ hq_pos two_pos).mpr hq2)
  have hu1 : ‖u‖ < 1 := hu_half.trans_lt (by norm_num)
  have hqu1 : ‖(Nat.card F : ℂ) * u‖ < 1 := by
    rw [norm_mul, Complex.norm_natCast]; exact natCard_mul_lt_one_of_lt_inv hu
  let S : Set (monicIrreducibles F) := {p : monicIrreducibles F | d₀ ≤ p.1.natDegree}
  let eGe : monicIrreduciblesDegGe F d₀ ≃ S :=
    { toFun := fun p ↦ have ⟨hm, hi, hge⟩ := mem_monicIrreduciblesDegGe.mp p.2
        ⟨⟨p.1, mem_monicIrreducibles.mpr ⟨hm, hi⟩⟩, hge⟩
      invFun := fun p ↦ have ⟨hm, hi⟩ := mem_monicIrreducibles.mp p.1.2
        ⟨p.1.1, mem_monicIrreduciblesDegGe.mpr ⟨hm, hi, p.2⟩⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl) }
  have hlog_ge_sum : Summable
      (fun p : monicIrreduciblesDegGe F d₀ ↦ -Complex.log (1 - u ^ p.1.natDegree)) := by
    have hmaj := (summable_pow_monicIrreduciblesDegGe (F := F) (norm_nonneg u)
      (natCard_mul_lt_one_of_lt_inv hu) d₀).mul_left (3 / 2)
    refine Summable.of_norm (hmaj.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun p ↦ ?_)
    have hud_half : ‖-u ^ p.1.natDegree‖ ≤ 1 / 2 := by
      rw [norm_neg, norm_pow]
      exact norm_pow_le_of_le_of_lt_one (hd₀.trans (mem_monicIrreduciblesDegGe.mp p.2).2.2)
        (by norm_num) (by norm_num) hu_half
    rw [norm_neg, show 1 - u ^ p.1.natDegree = 1 + (-u ^ p.1.natDegree) by ring]
    refine (Complex.norm_log_one_add_half_le_self hud_half).trans ?_; rw [norm_neg, norm_pow]
  let eLt := monicIrreduciblesLtEquiv F d₀
  let _ : Fintype (Sᶜ : Set (monicIrreducibles F)) := Fintype.ofEquiv _ eLt
  have hSc_hasSum : HasSum (fun p : (Sᶜ : Set (monicIrreducibles F)) ↦
      -Complex.log (1 - u ^ p.1.1.natDegree))
      (∑ d ∈ Finset.Ico 1 d₀, (monicIrreducibleCount F d : ℂ) * (-Complex.log (1 - u ^ d))) := by
    have hfin := hasSum_fintype
      (fun p : (Sᶜ : Set (monicIrreducibles F)) ↦ -Complex.log (1 - u ^ p.1.1.natDegree))
    have hval : (∑ p : (Sᶜ : Set (monicIrreducibles F)),
        -Complex.log (1 - u ^ p.1.1.natDegree)) =
        ∑ d ∈ Finset.Ico 1 d₀, (monicIrreducibleCount F d : ℂ) * (-Complex.log (1 - u ^ d)) := by
      have hcomp : (∑ i : (Σ d : Finset.Ico 1 d₀, monicIrreduciblesFinset F d.1),
          -Complex.log (1 - u ^ (eLt i).1.1.natDegree)) =
          ∑ p : (Sᶜ : Set (monicIrreducibles F)), -Complex.log (1 - u ^ p.1.1.natDegree) :=
        eLt.sum_comp
          (fun p : (Sᶜ : Set (monicIrreducibles F)) ↦ -Complex.log (1 - u ^ p.1.1.natDegree))
      rw [← hcomp, Fintype.sum_sigma, Finset.univ_eq_attach,
        ← (Finset.Ico 1 d₀).sum_attach
          (fun d ↦ (monicIrreducibleCount F d : ℂ) * (-Complex.log (1 - u ^ d)))]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [Finset.sum_congr rfl fun q _ ↦ by
        have hdeg := (mem_monicIrreduciblesFinset.mp q.2).2.2
        change -Complex.log (1 - u ^ q.1.natDegree) = -Complex.log (1 - u ^ d.1); rw [hdeg],
        Finset.sum_const, Finset.card_univ, Fintype.card_coe, card_monicIrreduciblesFinset,
        nsmul_eq_mul]
    rwa [hval] at hfin
  have hlog_split : -Complex.log (1 - (Nat.card F : ℂ) * u) =
      (∑ d ∈ Finset.Ico 1 d₀, (monicIrreducibleCount F d : ℂ) * (-Complex.log (1 - u ^ d))) +
        ∑' p : monicIrreduciblesDegGe F d₀, (-Complex.log (1 - u ^ p.1.natDegree)) := by
    rw [neg_log_one_sub_natCard_mul_eq_tsum hu]
    exact (hSc_hasSum.compl_add (eGe.hasSum_iff.mp hlog_ge_sum.hasSum)).tsum_eq
  have hu_neg_half : ‖u‖ < (Nat.card F : ℝ) ^ (-(1 / 2 : ℝ)) :=
    hu.trans (Real.rpow_neg_one (Nat.card F : ℝ) ▸
      Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by norm_num))
  have hcof_sum : Summable
      (fun p : monicIrreduciblesDegGe F d₀ ↦ cofactorLogTerm p.1.natDegree (u, z)) := by
    obtain ⟨hqu_sq, _⟩ := natCard_mul_sq_lt_one_of_lt_neg_half (F := F) (norm_nonneg u) hu_neg_half
    set C₀ : ℝ := ‖z‖ * (1 - ‖u‖)⁻¹ / 2 + ‖z‖ ^ 2 * (1 - ‖z * u ^ d₀‖)⁻¹ / 2
    exact Summable.of_norm (((summable_pow_monicIrreduciblesDegGe (F := F) (sq_nonneg ‖u‖) hqu_sq
      d₀).mul_left C₀).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun p ↦
        norm_cofactorLogTerm_le hd₀ (mem_monicIrreduciblesDegGe.mp p.2).2.2
          (norm_nonneg z) (norm_nonneg u) hu1 hzu le_rfl le_rfl le_rfl)
  have hzeta_exp : polyZeta F u ^ z =
      Complex.exp (z * (-Complex.log (1 - (Nat.card F : ℂ) * u))) := by
    have hslit := one_sub_mem_slitPlane_of_norm_lt_one hqu1
    rw [polyZeta_def, Complex.inv_cpow _ _ (Complex.slitPlane_arg_ne_pi hslit),
      Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero hslit), ← Complex.exp_neg]
    congr 1; ring
  have hfin_exp : (∏ d ∈ Finset.Ico 1 d₀,
      (1 - u ^ d) ^ ((monicIrreducibleCount F d : ℂ) * z)) =
      Complex.exp (∑ d ∈ Finset.Ico 1 d₀,
        (monicIrreducibleCount F d : ℂ) * z * Complex.log (1 - u ^ d)) := by
    rw [Complex.exp_sum]
    refine Finset.prod_congr rfl fun d hd ↦ ?_
    have hslit := one_sub_mem_slitPlane_of_norm_lt_one (by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg u) hu1
        (Nat.pos_iff_ne_zero.mp (Finset.mem_Ico.mp hd).1))
    rw [Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero hslit), mul_comm]
  have hinf_exp : (∏' p : monicIrreduciblesDegGe F d₀,
      (1 - z * u ^ p.1.natDegree)⁻¹ * (1 - u ^ p.1.natDegree) ^ z) =
      Complex.exp (∑' p : monicIrreduciblesDegGe F d₀, cofactorLogTerm p.1.natDegree (u, z)) := by
    refine ((hcof_sum.hasSum.cexp).congr_fun fun p ↦ ?_).tprod_eq
    have hslit_p : ‖(u : ℂ) ^ p.1.natDegree‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg u) hu1
        (mem_monicIrreduciblesDegGe.mp p.2).2.1.natDegree_pos.ne'
    exact (exp_cofactorLogTerm (uz := (u, z)) hslit_p
      (norm_mul_pow_lt_one_of_degGe (F := F) hu hzu p)).symm
  have hgen_exp : degGeOmegaGenFun F d₀ z u =
      Complex.exp (∑' p : monicIrreduciblesDegGe F d₀,
        (-Complex.log (1 - z * u ^ p.1.natDegree))) := by
    have hsum_gen : Summable
        (fun p : monicIrreduciblesDegGe F d₀ ↦ -Complex.log (1 - z * u ^ p.1.natDegree)) :=
      (hcof_sum.add (hlog_ge_sum.mul_left z)).congr fun p ↦ by simp only [cofactorLogTerm]; ring
    rw [← tprod_monicIrreduciblesDegGe_degGeOmegaGenFun d₀ hu hzu]
    refine ((hsum_gen.hasSum.cexp).congr_fun fun p ↦ ?_).tprod_eq
    have hslit := one_sub_mem_slitPlane_of_norm_lt_one
      (norm_mul_pow_lt_one_of_degGe (F := F) hu hzu p)
    simp only [Function.comp_apply, Complex.exp_neg,
      Complex.exp_log (Complex.slitPlane_ne_zero hslit)]
  rw [degGeOmegaCofactor_def, hzeta_exp, hfin_exp, hinf_exp, hgen_exp,
    ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  rw [hlog_split, mul_add, Finset.mul_sum, ← tsum_mul_left]
  have hadd_tsum := Summable.tsum_add (hlog_ge_sum.mul_left z) hcof_sum
  have hfin_cancel : (∑ x ∈ Finset.Ico 1 d₀,
      z * ((monicIrreducibleCount F x : ℂ) * -Complex.log (1 - u ^ x))) +
      ∑ d ∈ Finset.Ico 1 d₀, (monicIrreducibleCount F d : ℂ) * z * Complex.log (1 - u ^ d) = 0 := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_eq_zero fun _ _ ↦ by ring
  have htsum_eq : (∑' p : monicIrreduciblesDegGe F d₀,
      (z * -Complex.log (1 - u ^ p.1.natDegree) + cofactorLogTerm p.1.natDegree (u, z))) =
      ∑' p : monicIrreduciblesDegGe F d₀, (-Complex.log (1 - z * u ^ p.1.natDegree)) :=
    tsum_congr fun _ ↦ by simp only [cofactorLogTerm]; ring
  linear_combination htsum_eq.symm + hadd_tsum - hfin_cancel

/-- Zeta-power co-factor factorization $G_z(u) = \zeta(u)^z F_z(u)$ for
`‖u‖ < (Nat.card F : ℝ)⁻¹` and `‖z * u‖ < 1`. -/
theorem monicOmegaGenFun_eq_polyZeta_cpow_mul_cofactor {z u : ℂ}
    (hu : ‖u‖ < (Nat.card F : ℝ)⁻¹) (hzu : ‖z * u‖ < 1) :
    monicOmegaGenFun F z u = polyZeta F u ^ z * monicOmegaCofactor F z u := by
  simpa only [degGeOmegaGenFun_one, degGeOmegaCofactor_one] using
    degGeOmegaGenFun_eq_polyZeta_cpow_mul_cofactor (F := F) le_rfl hu (by simpa using hzu)

/-- Zeta-power co-factor factorization $\widetilde{G}_z(u) = \zeta(u)^z \widetilde{F}_z(u)$ for
`‖u‖ < (Nat.card F : ℝ)⁻¹` and `‖z * u ^ 2‖ < 1`. -/
theorem rootFreeOmegaGenFun_eq_polyZeta_cpow_mul_cofactor {z u : ℂ}
    (hu : ‖u‖ < (Nat.card F : ℝ)⁻¹) (hzu : ‖z * u ^ 2‖ < 1) :
    rootFreeOmegaGenFun F z u = polyZeta F u ^ z * rootFreeOmegaCofactor F z u := by
  simpa only [degGeOmegaGenFun_two, degGeOmegaCofactor_two] using
    degGeOmegaGenFun_eq_polyZeta_cpow_mul_cofactor (F := F) (by decide : 1 ≤ 2) hu hzu

end CoFactorsAndRegions

/-! ### 2. Limiting Euler Factors $H(z)$, $h(z)$, Positivity, and Analyticity -/

section EulerH

/-- Limiting Euler factor
$H(z) = \Gamma(z + 1)^{-1}
\prod_{p \in \mathcal{P}} (1 - q^{-\deg(p)})^z (1 - z q^{-\deg(p)})^{-1}$. -/
noncomputable def monicEulerH (F : Type*) [Semiring F] (z : ℂ) : ℂ :=
  (Complex.Gamma (z + 1))⁻¹ *
    ∏' p : monicIrreducibles F,
      (1 - 1 / (Nat.card F : ℂ) ^ p.1.natDegree) ^ z *
        (1 - z / (Nat.card F : ℂ) ^ p.1.natDegree)⁻¹

/-- Definitional unfolding of `monicEulerH`. -/
theorem monicEulerH_def (F : Type*) [Semiring F] (z : ℂ) :
    monicEulerH F z =
      (Complex.Gamma (z + 1))⁻¹ *
        ∏' p : monicIrreducibles F,
          (1 - 1 / (Nat.card F : ℂ) ^ p.1.natDegree) ^ z *
            (1 - z / (Nat.card F : ℂ) ^ p.1.natDegree)⁻¹ := by rfl

/-- Limiting root-free Euler factor
$h(z) = \Gamma(z + 1)^{-1} (1 - q^{-1})^{q z} \prod_{p \in \mathcal{P}_{\ge 2}}
(1 - z q^{-\deg(p)})^{-1} (1 - q^{-\deg(p)})^z$. -/
noncomputable def rootFreeEulerH (F : Type*) [Semiring F] (z : ℂ) : ℂ :=
  (Complex.Gamma (z + 1))⁻¹ * (1 - 1 / (Nat.card F : ℂ)) ^ ((Nat.card F : ℂ) * z) *
    ∏' p : monicIrreduciblesDegGe F 2,
      (1 - z / (Nat.card F : ℂ) ^ p.1.natDegree)⁻¹ *
        (1 - 1 / (Nat.card F : ℂ) ^ p.1.natDegree) ^ z

/-- Definitional unfolding of `rootFreeEulerH`. -/
theorem rootFreeEulerH_def (F : Type*) [Semiring F] (z : ℂ) :
    rootFreeEulerH F z =
      (Complex.Gamma (z + 1))⁻¹ * (1 - 1 / (Nat.card F : ℂ)) ^ ((Nat.card F : ℂ) * z) *
        ∏' p : monicIrreduciblesDegGe F 2,
          (1 - z / (Nat.card F : ℂ) ^ p.1.natDegree)⁻¹ *
            (1 - 1 / (Nat.card F : ℂ) ^ p.1.natDegree) ^ z := by rfl

/-- General degree-$\ge d_0$ limiting Euler factor
$H_{d_0}(z) = \Gamma(z + 1)^{-1} F_{d_0, z}(1 / q)$. -/
noncomputable def degGeEulerH (F : Type*) [Semiring F] (d₀ : ℕ) (z : ℂ) : ℂ :=
  (Complex.Gamma (z + 1))⁻¹ * degGeOmegaCofactor F d₀ z (1 / (Nat.card F : ℂ))

/-- Definitional unfolding of `degGeEulerH`. -/
theorem degGeEulerH_def (F : Type*) [Semiring F] (d₀ : ℕ) (z : ℂ) :
    degGeEulerH F d₀ z =
      (Complex.Gamma (z + 1))⁻¹ * degGeOmegaCofactor F d₀ z (1 / (Nat.card F : ℂ)) := by rfl

/-- Real-valued counterpart of `monicEulerH`. -/
noncomputable def realMonicEulerH (F : Type*) [Semiring F] (r : ℝ) : ℝ :=
  (Real.Gamma (r + 1))⁻¹ *
    ∏' p : monicIrreducibles F,
      (1 - 1 / (Nat.card F : ℝ) ^ p.1.natDegree) ^ r *
        (1 - r / (Nat.card F : ℝ) ^ p.1.natDegree)⁻¹

/-- Definitional unfolding of `realMonicEulerH`. -/
theorem realMonicEulerH_def (F : Type*) [Semiring F] (r : ℝ) :
    realMonicEulerH F r =
      (Real.Gamma (r + 1))⁻¹ *
        ∏' p : monicIrreducibles F,
          (1 - 1 / (Nat.card F : ℝ) ^ p.1.natDegree) ^ r *
            (1 - r / (Nat.card F : ℝ) ^ p.1.natDegree)⁻¹ := by rfl

/-- Real-valued counterpart of `rootFreeEulerH`. -/
noncomputable def realRootFreeEulerH (F : Type*) [Semiring F] (r : ℝ) : ℝ :=
  (Real.Gamma (r + 1))⁻¹ * (1 - 1 / (Nat.card F : ℝ)) ^ ((Nat.card F : ℝ) * r) *
    ∏' p : monicIrreduciblesDegGe F 2,
      (1 - r / (Nat.card F : ℝ) ^ p.1.natDegree)⁻¹ *
        (1 - 1 / (Nat.card F : ℝ) ^ p.1.natDegree) ^ r

/-- Definitional unfolding of `realRootFreeEulerH`. -/
theorem realRootFreeEulerH_def (F : Type*) [Semiring F] (r : ℝ) :
    realRootFreeEulerH F r =
      (Real.Gamma (r + 1))⁻¹ * (1 - 1 / (Nat.card F : ℝ)) ^ ((Nat.card F : ℝ) * r) *
        ∏' p : monicIrreduciblesDegGe F 2,
          (1 - r / (Nat.card F : ℝ) ^ p.1.natDegree)⁻¹ *
            (1 - 1 / (Nat.card F : ℝ) ^ p.1.natDegree) ^ r := by rfl

/-- Real-valued counterpart of `degGeEulerH`. -/
noncomputable def realDegGeEulerH (F : Type*) [Semiring F] (d₀ : ℕ) (r : ℝ) : ℝ :=
  (Real.Gamma (r + 1))⁻¹ *
    (∏ d ∈ Finset.Ico 1 d₀,
      (1 - (1 / (Nat.card F : ℝ)) ^ d) ^ ((monicIrreducibleCount F d : ℝ) * r)) *
      ∏' p : monicIrreduciblesDegGe F d₀,
        (1 - r / (Nat.card F : ℝ) ^ p.1.natDegree)⁻¹ *
          (1 - 1 / (Nat.card F : ℝ) ^ p.1.natDegree) ^ r

/-- Definitional unfolding of `realDegGeEulerH`. -/
theorem realDegGeEulerH_def (F : Type*) [Semiring F] (d₀ : ℕ) (r : ℝ) :
    realDegGeEulerH F d₀ r =
      (Real.Gamma (r + 1))⁻¹ *
        (∏ d ∈ Finset.Ico 1 d₀,
          (1 - (1 / (Nat.card F : ℝ)) ^ d) ^ ((monicIrreducibleCount F d : ℝ) * r)) *
          ∏' p : monicIrreduciblesDegGe F d₀,
            (1 - r / (Nat.card F : ℝ) ^ p.1.natDegree)⁻¹ *
              (1 - 1 / (Nat.card F : ℝ) ^ p.1.natDegree) ^ r := by rfl

section SemiringEulerH

variable {F : Type*} [Semiring F]

/-- Evaluation $H(z) = \Gamma(z + 1)^{-1} F_z(1 / q)$. -/
theorem monicEulerH_eq_inv_Gamma_mul_cofactor (z : ℂ) :
    monicEulerH F z =
      (Complex.Gamma (z + 1))⁻¹ * monicOmegaCofactor F z (1 / (Nat.card F : ℂ)) := by
  rw [monicEulerH_def, monicOmegaCofactor_def]
  congr 1; refine tprod_congr fun p ↦ ?_
  simp only [one_div, inv_pow]; ring

/-- Evaluation $h(z) = \Gamma(z + 1)^{-1} \widetilde{F}_z(1 / q)$. -/
theorem rootFreeEulerH_eq_inv_Gamma_mul_cofactor (z : ℂ) :
    rootFreeEulerH F z =
      (Complex.Gamma (z + 1))⁻¹ * rootFreeOmegaCofactor F z (1 / (Nat.card F : ℂ)) := by
  rw [rootFreeEulerH_def, rootFreeOmegaCofactor_def, mul_assoc]
  congr 2; refine tprod_congr fun p ↦ ?_
  simp only [one_div, inv_pow]; ring

@[simp, grind =]
theorem degGeEulerH_one (z : ℂ) : degGeEulerH F 1 z = monicEulerH F z := by
  rw [degGeEulerH_def, degGeOmegaCofactor_one, monicEulerH_eq_inv_Gamma_mul_cofactor]

@[simp, grind =]
theorem realDegGeEulerH_one (r : ℝ) : realDegGeEulerH F 1 r = realMonicEulerH F r := by
  rw [realDegGeEulerH_def, realMonicEulerH_def, show Finset.Ico 1 1 = ∅ by simp,
    Finset.prod_empty, mul_one]
  congr 1
  rw [← (Set.equivOfEq (monicIrreduciblesDegGe_one F)).tprod_eq
    (fun p : monicIrreducibles F ↦
      (1 - 1 / (Nat.card F : ℝ) ^ p.1.natDegree) ^ r *
        (1 - r / (Nat.card F : ℝ) ^ p.1.natDegree)⁻¹)]
  exact tprod_congr fun p ↦ mul_comm _ _

@[simp, grind =]
theorem monicEulerH_zero : monicEulerH F 0 = 1 := by simp [monicEulerH_def]

@[simp, grind =]
theorem realMonicEulerH_zero : realMonicEulerH F 0 = 1 := by simp [realMonicEulerH_def]

@[simp, grind =]
theorem rootFreeEulerH_zero : rootFreeEulerH F 0 = 1 := by simp [rootFreeEulerH_def]

@[simp, grind =]
theorem realRootFreeEulerH_zero : realRootFreeEulerH F 0 = 1 := by simp [realRootFreeEulerH_def]

end SemiringEulerH

variable {F : Type*} [Field F] [Finite F]

@[simp, grind =]
theorem degGeEulerH_two (z : ℂ) : degGeEulerH F 2 z = rootFreeEulerH F z := by
  rw [degGeEulerH_def, degGeOmegaCofactor_two, rootFreeEulerH_eq_inv_Gamma_mul_cofactor]

@[simp, grind =]
theorem realDegGeEulerH_two (r : ℝ) : realDegGeEulerH F 2 r = realRootFreeEulerH F r := by
  rw [realDegGeEulerH_def, realRootFreeEulerH_def, show Finset.Ico 1 2 = {1} by decide,
    Finset.prod_singleton, pow_one, monicIrreducibleCount_one]

private lemma inv_natCard_mem_degGeSelbergDelangeRegion {d₀ : ℕ} {z : ℂ}
    (hz : ‖z‖ < (Nat.card F : ℝ) ^ d₀) :
    ((1 / (Nat.card F : ℂ) : ℂ), z) ∈ degGeSelbergDelangeRegion F d₀ := by
  have hq2 : (2 : ℝ) ≤ (Nat.card F : ℝ) := by exact_mod_cast Finite.one_lt_card (α := F)
  have hq_pos : (0 : ℝ) < (Nat.card F : ℝ) := by linarith
  rw [mem_degGeSelbergDelangeRegion]
  refine ⟨hz, ?_, ?_⟩
  · rw [norm_mul, norm_pow, one_div, norm_inv, Complex.norm_natCast, inv_pow,
      ← div_eq_mul_inv, div_lt_one (pow_pos hq_pos _)]
    exact hz
  · rw [one_div, norm_inv, Complex.norm_natCast, ← Real.rpow_neg_one (Nat.card F : ℝ)]
    exact Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by norm_num)

variable (F) in
/-- Complex differentiability of `degGeEulerH F d₀` on `Metric.ball 0 ((Nat.card F : ℝ) ^ d₀)`
for `1 ≤ d₀`. -/
theorem differentiableOn_degGeEulerH {d₀ : ℕ} (hd₀ : 1 ≤ d₀) :
    DifferentiableOn ℂ (degGeEulerH F d₀) (Metric.ball 0 ((Nat.card F : ℝ) ^ d₀)) := by
  have hgamma : DifferentiableOn ℂ (fun z : ℂ ↦ (Complex.Gamma (z + 1))⁻¹)
      (Metric.ball 0 ((Nat.card F : ℝ) ^ d₀)) :=
    (Complex.differentiable_one_div_Gamma.comp (differentiable_id.add_const 1)).differentiableOn
  have hpair : DifferentiableOn ℂ (fun z : ℂ ↦ ((1 / (Nat.card F : ℂ) : ℂ), z))
      (Metric.ball 0 ((Nat.card F : ℝ) ^ d₀)) :=
    (differentiableOn_const _).prodMk differentiableOn_id
  have hcof : DifferentiableOn ℂ
      (fun uz : ℂ × ℂ ↦ degGeOmegaCofactor F d₀ uz.2 uz.1)
      (degGeSelbergDelangeRegion F d₀) :=
    differentiableOn_degGeOmegaCofactor F hd₀
  intro z hz
  have hz' := (hcof _ (inv_natCard_mem_degGeSelbergDelangeRegion (by simpa using hz))).comp z
    (hpair z hz) fun w hw ↦ inv_natCard_mem_degGeSelbergDelangeRegion (by simpa using hw)
  exact ((hgamma z hz).mul hz').congr_of_eventuallyEq
    (Eventually.of_forall fun w ↦ degGeEulerH_def F d₀ w) (degGeEulerH_def F d₀ z)

variable (F) in
/-- Analyticity of `degGeEulerH F d₀` on `Metric.ball 0 ((Nat.card F : ℝ) ^ d₀)` for `1 ≤ d₀`. -/
theorem analyticOnNhd_degGeEulerH {d₀ : ℕ} (hd₀ : 1 ≤ d₀) :
    AnalyticOnNhd ℂ (degGeEulerH F d₀) (Metric.ball 0 ((Nat.card F : ℝ) ^ d₀)) :=
  (differentiableOn_degGeEulerH F hd₀).analyticOnNhd Metric.isOpen_ball

variable (F) in
/-- Complex differentiability of `monicEulerH F` ($H(z)$) on `Metric.ball 0 (Nat.card F)`. -/
theorem differentiableOn_monicEulerH :
    DifferentiableOn ℂ (monicEulerH F) (Metric.ball 0 (Nat.card F)) := by
  have h := (differentiableOn_degGeEulerH F (d₀ := 1) le_rfl).congr fun z _ ↦
    (degGeEulerH_one z).symm
  simpa only [pow_one] using h

variable (F) in
/-- Analyticity of `monicEulerH F` ($H(z)$) on `Metric.ball 0 (Nat.card F)`. -/
theorem analyticOnNhd_monicEulerH :
    AnalyticOnNhd ℂ (monicEulerH F) (Metric.ball 0 (Nat.card F)) :=
  (differentiableOn_monicEulerH F).analyticOnNhd Metric.isOpen_ball

variable (F) in
/-- Complex differentiability of `rootFreeEulerH F` ($h(z)$) on
`Metric.ball 0 ((Nat.card F : ℝ) ^ 2)`. -/
theorem differentiableOn_rootFreeEulerH :
    DifferentiableOn ℂ (rootFreeEulerH F) (Metric.ball 0 ((Nat.card F : ℝ) ^ 2)) :=
  (differentiableOn_degGeEulerH F (d₀ := 2) (by decide)).congr fun z _ ↦ (degGeEulerH_two z).symm

variable (F) in
/-- Analyticity of `rootFreeEulerH F` ($h(z)$) on `Metric.ball 0 ((Nat.card F : ℝ) ^ 2)`. -/
theorem analyticOnNhd_rootFreeEulerH :
    AnalyticOnNhd ℂ (rootFreeEulerH F) (Metric.ball 0 ((Nat.card F : ℝ) ^ 2)) :=
  (differentiableOn_rootFreeEulerH F).analyticOnNhd Metric.isOpen_ball

private lemma multipliable_degGe_euler_factor {d₀ : ℕ} (hd₀ : 1 ≤ d₀) {z : ℂ}
    (hz : ‖z‖ < (Nat.card F : ℝ) ^ d₀) :
    Multipliable (fun p : monicIrreduciblesDegGe F d₀ ↦
      (1 - z / (Nat.card F : ℂ) ^ p.1.natDegree)⁻¹ *
        (1 - 1 / (Nat.card F : ℂ) ^ p.1.natDegree) ^ z) := by
  have hK : IsCompact ({((1 / (Nat.card F : ℂ) : ℂ), z)} : Set (ℂ × ℂ)) := isCompact_singleton
  have hKR : ({((1 / (Nat.card F : ℂ) : ℂ), z)} : Set (ℂ × ℂ)) ⊆ degGeSelbergDelangeRegion F d₀ :=
    Set.singleton_subset_iff.mpr (inv_natCard_mem_degGeSelbergDelangeRegion hz)
  have h := (hasProdUniformlyOn_iff_tendstoUniformlyOn.mpr
    (tendstoUniformlyOn_degGe_infinite_prod hd₀ hK hKR)).hasProd (Set.mem_singleton _)
  refine (h.congr_fun fun p ↦ ?_).multipliable
  simp [inv_pow, div_eq_mul_inv]

/-- Over `ZMod 2`, factoring out the unique quadratic irreducible `X ^ 2 + X + 1` gives
`rootFreeEulerH (ZMod 2) z = (1 - z / 4)⁻¹ * degGeEulerH (ZMod 2) 3 z` for `‖z‖ < 4`. -/
theorem rootFreeEulerH_zmod_two_eq {z : ℂ} (hz : ‖z‖ < 4) :
    rootFreeEulerH (ZMod 2) z = (1 - z / 4)⁻¹ * degGeEulerH (ZMod 2) 3 z := by
  classical
  have hhz : ‖z‖ < (Nat.card (ZMod 2) : ℝ) ^ 2 := by rw [Nat.card_zmod]; norm_num; exact hz
  have hmult := multipliable_degGe_euler_factor (F := ZMod 2) (by decide : 1 ≤ 2) hhz
  let f : monicIrreduciblesDegGe (ZMod 2) 2 → ℂ := fun p ↦
    (1 - z / (Nat.card (ZMod 2) : ℂ) ^ p.1.natDegree)⁻¹ *
      (1 - 1 / (Nat.card (ZMod 2) : ℂ) ^ p.1.natDegree) ^ z
  have hq2_deg : (X ^ 2 + X + 1 : (ZMod 2)[X]).natDegree = 2 := by compute_degree!
  have hq2_mon : (X ^ 2 + X + 1 : (ZMod 2)[X]).Monic :=
    (mem_monicIrreduciblesFinset.mp (monicIrreduciblesFinset_zmod_two_two.symm ▸
      Finset.mem_singleton_self (X ^ 2 + X + 1 : (ZMod 2)[X]))).1
  let p₀ : monicIrreduciblesDegGe (ZMod 2) 2 :=
    ⟨X ^ 2 + X + 1, mem_monicIrreduciblesDegGe.mpr
      ⟨hq2_mon, irreducible_X_sq_add_X_add_one_zmod_two, hq2_deg.ge⟩⟩
  let S : Set (monicIrreduciblesDegGe (ZMod 2) 2) := {p₀}
  let e : monicIrreduciblesDegGe (ZMod 2) 3 ≃ (Sᶜ : Set _) :=
    { toFun := fun q ↦
        have ⟨hm, hi, hge⟩ := mem_monicIrreduciblesDegGe.mp q.2
        ⟨⟨q.1, mem_monicIrreduciblesDegGe.mpr ⟨hm, hi, (by omega : 2 ≤ 3).trans hge⟩⟩, by
          simp only [S, Set.mem_compl_iff, Set.mem_singleton_iff]
          intro heq
          have h1 : q.1.natDegree = 2 := congrArg (fun x : (ZMod 2)[X] ↦ x.natDegree)
            (Subtype.ext_iff.mp heq) |>.trans hq2_deg
          omega⟩
      invFun := fun q ↦
        have ⟨hm, hi, hge⟩ := mem_monicIrreduciblesDegGe.mp q.1.2
        have hne : q.1.1 ≠ X ^ 2 + X + 1 := fun h ↦ q.2 (Subtype.ext h)
        have h3 : 3 ≤ q.1.1.natDegree := by
          by_contra! hlt
          have hmem : q.1.1 ∈ monicIrreduciblesFinset (ZMod 2) 2 :=
            mem_monicIrreduciblesFinset.mpr ⟨hm, hi, by omega⟩
          rw [monicIrreduciblesFinset_zmod_two_two, Finset.mem_singleton] at hmem
          exact hne hmem
        ⟨q.1.1, mem_monicIrreduciblesDegGe.mpr ⟨hm, hi, h3⟩⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl) }
  have hhz3 : ‖z‖ < (Nat.card (ZMod 2) : ℝ) ^ 3 := by
    rw [Nat.card_zmod]; norm_num; linarith
  have hmult3 := multipliable_degGe_euler_factor (F := ZMod 2) (by decide : 1 ≤ 3) hhz3
  have h3_hasProd : HasProd (fun q : monicIrreduciblesDegGe (ZMod 2) 3 ↦ f (e q).1)
      (∏' q : monicIrreduciblesDegGe (ZMod 2) 3, f (e q).1) := hmult3.hasProd
  have hS_hasProd : HasProd (f ∘ (↑) : S → ℂ) (f p₀) := by
    have hfin := hasProd_fintype (f ∘ (↑) : S → ℂ)
    have hval : (∏ x : S, (f ∘ (↑)) x) = f p₀ := by
      rw [Finset.univ_unique, Finset.prod_singleton]
      exact congrArg f (default : S).2
    rwa [hval] at hfin
  have htprod : (∏' p : monicIrreduciblesDegGe (ZMod 2) 2, f p) =
      f p₀ * ∏' q : monicIrreduciblesDegGe (ZMod 2) 3, f (e q).1 :=
    (hS_hasProd.mul_compl (e.hasProd_iff.mp h3_hasProd)).tprod_eq
  have hf0 : f p₀ = (1 - z / 4)⁻¹ * (1 - (1 / 4 : ℂ)) ^ z := by
    simp only [f, p₀, hq2_deg, Nat.card_zmod]; norm_num
  have h_lhs : rootFreeEulerH (ZMod 2) z =
      (Complex.Gamma (z + 1))⁻¹ *
        (1 - 1 / (Nat.card (ZMod 2) : ℂ)) ^ ((Nat.card (ZMod 2) : ℂ) * z) *
        (∏' p : monicIrreduciblesDegGe (ZMod 2) 2, f p) :=
    rootFreeEulerH_def (ZMod 2) z
  have hIco : Finset.Ico 1 3 = {1, 2} := by decide
  have hc1 : monicIrreducibleCount (ZMod 2) 1 = 2 := by
    rw [monicIrreducibleCount_one, Nat.card_zmod]
  have hc2 : monicIrreducibleCount (ZMod 2) 2 = 1 := by
    rw [monicIrreducibleCount_two, Nat.card_zmod]; norm_num
  have hpair : (∏ d ∈ Finset.Ico 1 3,
      (1 - (1 / (Nat.card (ZMod 2) : ℂ)) ^ d) ^ ((monicIrreducibleCount (ZMod 2) d : ℂ) * z)) =
      (1 - 1 / (Nat.card (ZMod 2) : ℂ)) ^ ((Nat.card (ZMod 2) : ℂ) * z) *
        (1 - (1 / 4 : ℂ)) ^ z := by
    rw [hIco, Finset.prod_pair (by decide), hc1, hc2, Nat.card_zmod]; norm_num
  have htp : (∏' q : monicIrreduciblesDegGe (ZMod 2) 3,
      (1 - z * (1 / (Nat.card (ZMod 2) : ℂ)) ^ q.1.natDegree)⁻¹ *
        (1 - (1 / (Nat.card (ZMod 2) : ℂ)) ^ q.1.natDegree) ^ z) =
      ∏' q : monicIrreduciblesDegGe (ZMod 2) 3, f (e q).1 :=
    tprod_congr fun q ↦ by simp [f, e, div_eq_mul_inv]
  have h_rhs : degGeEulerH (ZMod 2) 3 z =
      (Complex.Gamma (z + 1))⁻¹ *
        ((1 - 1 / (Nat.card (ZMod 2) : ℂ)) ^ ((Nat.card (ZMod 2) : ℂ) * z) *
          (1 - (1 / 4 : ℂ)) ^ z *
          ∏' q : monicIrreduciblesDegGe (ZMod 2) 3, f (e q).1) := by
    rw [degGeEulerH_def, degGeOmegaCofactor_def, hpair, htp]
  rw [h_lhs, htprod, hf0, h_rhs]; ring

private lemma ofReal_degGeEulerH_aux {d₀ : ℕ} (hd₀ : 1 ≤ d₀) {r : ℝ}
    (hr : |r| < (Nat.card F : ℝ) ^ d₀) :
    (realDegGeEulerH F d₀ r : ℂ) = degGeEulerH F d₀ (r : ℂ) ∧
      (-1 < r → 0 < realDegGeEulerH F d₀ r) := by
  have hq2 : (2 : ℝ) ≤ (Nat.card F : ℝ) := by exact_mod_cast Finite.one_lt_card (α := F)
  have hq_pos : (0 : ℝ) < (Nat.card F : ℝ) := by linarith
  have hz : ‖(r : ℂ)‖ < (Nat.card F : ℝ) ^ d₀ := by rwa [Complex.norm_real, Real.norm_eq_abs]
  have hmult_c := multipliable_degGe_euler_factor (F := F) hd₀ hz
  let fR : monicIrreduciblesDegGe F d₀ → ℝ := fun p ↦
    (1 - r / (Nat.card F : ℝ) ^ p.1.natDegree)⁻¹ *
      (1 - 1 / (Nat.card F : ℝ) ^ p.1.natDegree) ^ r
  have hfR_pos : ∀ p : monicIrreduciblesDegGe F d₀, 0 < fR p := fun p ↦ by
    have hd : d₀ ≤ p.1.natDegree := (mem_monicIrreduciblesDegGe.mp p.2).2.2
    have h1 : 0 < 1 - r / (Nat.card F : ℝ) ^ p.1.natDegree := by
      rw [sub_pos, div_lt_one (pow_pos hq_pos _)]
      exact (le_abs_self r).trans_lt (hr.trans_le (pow_le_pow_right₀ (by linarith) hd))
    have h2 : 0 < 1 - 1 / (Nat.card F : ℝ) ^ p.1.natDegree := by
      rw [sub_pos, one_div, inv_lt_one_iff₀]
      exact Or.inr (one_lt_pow₀ (by linarith) (Nat.pos_iff_ne_zero.mp (hd₀.trans hd)))
    exact mul_pos (inv_pos.mpr h1) (Real.rpow_pos_of_pos h2 r)
  have hfR_cast : ∀ p : monicIrreduciblesDegGe F d₀,
      (fR p : ℂ) = (1 - (r : ℂ) / (Nat.card F : ℂ) ^ p.1.natDegree)⁻¹ *
        (1 - 1 / (Nat.card F : ℂ) ^ p.1.natDegree) ^ (r : ℂ) := fun p ↦ by
    have h2 : 0 ≤ 1 - 1 / (Nat.card F : ℝ) ^ p.1.natDegree := by
      rw [sub_nonneg, one_div]; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
    dsimp [fR]; push_cast; rw [Complex.ofReal_cpow h2]; push_cast; rfl
  have hhas_c : HasProd (fun p : monicIrreduciblesDegGe F d₀ ↦ (fR p : ℂ))
      (∏' p : monicIrreduciblesDegGe F d₀, (fR p : ℂ)) :=
    (hmult_c.congr fun p ↦ (hfR_cast p).symm).hasProd
  have hhas_re : HasProd fR (∏' p : monicIrreduciblesDegGe F d₀, (fR p : ℂ)).re :=
    ((Complex.continuous_re.tendsto _).comp hhas_c).congr fun s ↦ by simp [← Complex.ofReal_prod]
  have him0 : (∏' p : monicIrreduciblesDegGe F d₀, (fR p : ℂ)).im = 0 :=
    tendsto_nhds_unique (((Complex.continuous_im.tendsto _).comp hhas_c).congr
      fun s ↦ by simp [← Complex.ofReal_prod]) tendsto_const_nhds
  have htprod_cast : ((∏' p : monicIrreduciblesDegGe F d₀, fR p : ℝ) : ℂ) =
      ∏' p : monicIrreduciblesDegGe F d₀, (fR p : ℂ) := by
    rw [hhas_re.tprod_eq, Complex.ext_iff]; exact ⟨rfl, him0.symm⟩
  have hfin_cast : (∏ d ∈ Finset.Ico 1 d₀,
      (((1 - (1 / (Nat.card F : ℝ)) ^ d) ^ ((monicIrreducibleCount F d : ℝ) * r) : ℝ) : ℂ)) =
      ∏ d ∈ Finset.Ico 1 d₀,
        (1 - (1 / (Nat.card F : ℂ)) ^ d) ^ ((monicIrreducibleCount F d : ℂ) * (r : ℂ)) := by
    refine Finset.prod_congr rfl fun d _ ↦ ?_
    have h1d : 0 ≤ 1 - (1 / (Nat.card F : ℝ)) ^ d := by
      rw [sub_nonneg, one_div, inv_pow]; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
    rw [Complex.ofReal_cpow h1d]; push_cast; rfl
  have hfin_pos : 0 < ∏ d ∈ Finset.Ico 1 d₀,
      (1 - (1 / (Nat.card F : ℝ)) ^ d) ^ ((monicIrreducibleCount F d : ℝ) * r) := by
    refine Finset.prod_pos fun d hd ↦ Real.rpow_pos_of_pos ?_ _
    rw [sub_pos, one_div, inv_pow, inv_lt_one_iff₀]
    exact Or.inr (one_lt_pow₀ (by linarith) (Nat.pos_iff_ne_zero.mp (Finset.mem_Ico.mp hd).1))
  have hinf_pos : 0 < ∏' p : monicIrreduciblesDegGe F d₀, fR p := by
    have hlog_sum : Summable (fun p : monicIrreduciblesDegGe F d₀ ↦
        cofactorLogTerm p.1.natDegree ((1 / (Nat.card F : ℂ) : ℂ), (r : ℂ))) := by
      have hqr : (Nat.card F : ℝ) * ((Nat.card F : ℝ)⁻¹) ^ 2 < 1 :=
        (natCard_mul_sq_lt_one_of_lt_neg_half (F := F) (by positivity) (by
          rw [← Real.rpow_neg_one (Nat.card F : ℝ)]
          exact Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by norm_num))).1
      have hmaj := (summable_pow_monicIrreduciblesDegGe (F := F) (sq_nonneg _) hqr d₀).mul_left
        (|r| * (1 - (Nat.card F : ℝ)⁻¹)⁻¹ / 2 +
          |r| ^ 2 * (1 - |r| / (Nat.card F : ℝ) ^ d₀)⁻¹ / 2)
      refine Summable.of_norm (hmaj.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun p ↦ ?_)
      have hzu_le : ‖(r : ℂ) * (1 / (Nat.card F : ℂ)) ^ d₀‖ ≤ |r| / (Nat.card F : ℝ) ^ d₀ := by
        rw [norm_mul, norm_pow, one_div, norm_inv, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_natCast, inv_pow, div_eq_mul_inv]
      refine norm_cofactorLogTerm_le hd₀ (mem_monicIrreduciblesDegGe.mp p.2).2.2
        (abs_nonneg r) (by positivity) (inv_lt_one_of_one_lt₀ (by linarith))
        ((div_lt_one (pow_pos hq_pos _)).mpr hr) (by simp) (by simp) hzu_le
    have hexp_tprod : Complex.exp (∑' p : monicIrreduciblesDegGe F d₀,
        cofactorLogTerm p.1.natDegree ((1 / (Nat.card F : ℂ) : ℂ), (r : ℂ))) =
        ∏' p : monicIrreduciblesDegGe F d₀, (fR p : ℂ) := by
      refine ((hlog_sum.hasSum.cexp).congr_fun fun p ↦ ?_).tprod_eq.symm
      have hd : d₀ ≤ p.1.natDegree := (mem_monicIrreduciblesDegGe.mp p.2).2.2
      have h1 : ‖((1 / (Nat.card F : ℂ) : ℂ)) ^ p.1.natDegree‖ < 1 := by
        rw [norm_pow, one_div, norm_inv, Complex.norm_natCast]
        exact pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ (by linarith))
          (Nat.pos_iff_ne_zero.mp (hd₀.trans hd))
      have h2 : ‖(r : ℂ) * ((1 / (Nat.card F : ℂ) : ℂ)) ^ p.1.natDegree‖ < 1 := by
        rw [norm_mul, norm_pow, one_div, norm_inv, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_natCast, inv_pow, ← div_eq_mul_inv, div_lt_one (pow_pos hq_pos _)]
        exact hr.trans_le (pow_le_pow_right₀ (by linarith) hd)
      exact ((exp_cofactorLogTerm (uz := ((1 / (Nat.card F : ℂ) : ℂ), (r : ℂ))) h1 h2).trans
        (by
          have hcast := hfR_cast p
          rw [hcast]
          simp [div_eq_mul_inv])).symm
    have hprod_ne : (∏' p : monicIrreduciblesDegGe F d₀, (fR p : ℂ)) ≠ 0 :=
      hexp_tprod ▸ Complex.exp_ne_zero _
    have hnn : 0 ≤ (∏' p : monicIrreduciblesDegGe F d₀, (fR p : ℂ)).re :=
      ge_of_tendsto' hhas_re fun s ↦ (Finset.prod_pos fun p _ ↦ hfR_pos p).le
    rw [hhas_re.tprod_eq]
    refine lt_of_le_of_ne hnn fun h0 ↦ hprod_ne ?_
    rw [Complex.ext_iff]; exact ⟨h0.symm, him0⟩
  refine ⟨?_, fun hr_neg1 ↦ ?_⟩
  · rw [realDegGeEulerH_def, degGeEulerH_def, degGeOmegaCofactor_def, Complex.ofReal_mul,
      Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_prod, hfin_cast, htprod_cast]
    have hgam : ((Real.Gamma (r + 1) : ℝ) : ℂ) = Complex.Gamma ((r : ℂ) + 1) := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.Gamma_ofReal]
    have hprod_c : (∏' p : monicIrreduciblesDegGe F d₀, (fR p : ℂ)) =
        ∏' p : monicIrreduciblesDegGe F d₀,
          (1 - (r : ℂ) * (1 / (Nat.card F : ℂ)) ^ p.1.natDegree)⁻¹ *
            (1 - (1 / (Nat.card F : ℂ)) ^ p.1.natDegree) ^ (r : ℂ) :=
      tprod_congr fun p ↦ by rw [hfR_cast p]; simp [inv_pow, div_eq_mul_inv]
    rw [hgam, hprod_c]; ring
  · rw [realDegGeEulerH_def]
    exact mul_pos (mul_pos (inv_pos.mpr (Real.Gamma_pos_of_pos (by linarith))) hfin_pos) hinf_pos

/-- Real-to-complex compatibility `(realDegGeEulerH F d₀ r : ℂ) = degGeEulerH F d₀ r` for
`|r| < q ^ d₀`. -/
theorem ofReal_degGeEulerH {d₀ : ℕ} (hd₀ : 1 ≤ d₀) {r : ℝ} (hr : |r| < (Nat.card F : ℝ) ^ d₀) :
    (realDegGeEulerH F d₀ r : ℂ) = degGeEulerH F d₀ (r : ℂ) :=
  (ofReal_degGeEulerH_aux hd₀ hr).1

/-- Real-to-complex compatibility `(realMonicEulerH F r : ℂ) = monicEulerH F r` for
`|r| < q`. -/
theorem ofReal_monicEulerH {r : ℝ} (hr : |r| < (Nat.card F : ℝ)) :
    (realMonicEulerH F r : ℂ) = monicEulerH F (r : ℂ) := by
  simpa only [realDegGeEulerH_one, degGeEulerH_one] using
    ofReal_degGeEulerH (F := F) (d₀ := 1) le_rfl (by simpa using hr)

/-- Real-to-complex compatibility `(realRootFreeEulerH F r : ℂ) = rootFreeEulerH F r` for
`|r| < q ^ 2`. -/
theorem ofReal_rootFreeEulerH {r : ℝ} (hr : |r| < (Nat.card F : ℝ) ^ 2) :
    (realRootFreeEulerH F r : ℂ) = rootFreeEulerH F (r : ℂ) := by
  simpa only [realDegGeEulerH_two, degGeEulerH_two] using
    ofReal_degGeEulerH (F := F) (d₀ := 2) (by decide) hr

/-- Strict positivity `0 < realDegGeEulerH F d₀ r` for `-1 < r` and `|r| < q ^ d₀`. -/
theorem realDegGeEulerH_pos {d₀ : ℕ} (hd₀ : 1 ≤ d₀) {r : ℝ} (hr1 : -1 < r)
    (hr : |r| < (Nat.card F : ℝ) ^ d₀) : 0 < realDegGeEulerH F d₀ r :=
  (ofReal_degGeEulerH_aux hd₀ hr).2 hr1

/-- Strict positivity `0 < realMonicEulerH F r` for `-1 < r` and `|r| < q`. -/
theorem realMonicEulerH_pos {r : ℝ} (hr1 : -1 < r) (hr : |r| < (Nat.card F : ℝ)) :
    0 < realMonicEulerH F r := by
  simpa only [realDegGeEulerH_one] using
    realDegGeEulerH_pos (F := F) (d₀ := 1) le_rfl hr1 (by simpa using hr)

/-- Strict positivity `0 < realRootFreeEulerH F r` for `-1 < r` and `|r| < q ^ 2`. -/
theorem realRootFreeEulerH_pos {r : ℝ} (hr1 : -1 < r) (hr : |r| < (Nat.card F : ℝ) ^ 2) :
    0 < realRootFreeEulerH F r := by
  simpa only [realDegGeEulerH_two] using
    realDegGeEulerH_pos (F := F) (d₀ := 2) (by decide) hr1 hr

/-- Maclaurin power-series convergence for `degGeEulerH F d₀` on `‖z‖ < q ^ d₀`. -/
theorem hasSum_taylorSeries_degGeEulerH {d₀ : ℕ} (hd₀ : 1 ≤ d₀) {z : ℂ}
    (hz : ‖z‖ < (Nat.card F : ℝ) ^ d₀) :
    HasSum (fun m : ℕ ↦ ((Nat.factorial m : ℂ))⁻¹ • z ^ m • iteratedDeriv m (degGeEulerH F d₀) 0)
      (degGeEulerH F d₀ z) := by
  simpa using Complex.hasSum_taylorSeries_on_ball (differentiableOn_degGeEulerH F hd₀)
    (by simpa using hz)

/-- Maclaurin power-series convergence for `monicEulerH F` ($H(z)$) on `‖z‖ < q`. -/
theorem hasSum_taylorSeries_monicEulerH {z : ℂ} (hz : ‖z‖ < (Nat.card F : ℝ)) :
    HasSum (fun m : ℕ ↦ ((Nat.factorial m : ℂ))⁻¹ • z ^ m • iteratedDeriv m (monicEulerH F) 0)
      (monicEulerH F z) := by
  simpa using Complex.hasSum_taylorSeries_on_ball (differentiableOn_monicEulerH F)
    (by simpa using hz)

/-- Maclaurin power-series convergence for `rootFreeEulerH F` ($h(z)$) on `‖z‖ < q ^ 2`. -/
theorem hasSum_taylorSeries_rootFreeEulerH {z : ℂ} (hz : ‖z‖ < (Nat.card F : ℝ) ^ 2) :
    HasSum (fun m : ℕ ↦ ((Nat.factorial m : ℂ))⁻¹ • z ^ m • iteratedDeriv m (rootFreeEulerH F) 0)
      (rootFreeEulerH F z) := by
  simpa using Complex.hasSum_taylorSeries_on_ball (differentiableOn_rootFreeEulerH F)
    (by simpa using hz)

end EulerH

end Papers.arxiv_2206_12743
