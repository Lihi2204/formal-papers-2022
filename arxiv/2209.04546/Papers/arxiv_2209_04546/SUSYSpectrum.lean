/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masao Hirokawa, "Can quantum Rabi model
   with A^2-term avoid no-go theorem for spontaneous SUSY breaking?", arXiv:2209.04546 (v1),
   https://arxiv.org/abs/2209.04546. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_04546.CaiAvoidance
public import Papers.arxiv_2209_04546.SpectralConvergence

import PaperLib.Analysis.Semigroups.ArendtBatty
import PaperLib.Analysis.UnboundedOperator.EssentialSpectrum
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Parseval

/-!
# N = 2 Supersymmetry, Spontaneous SUSY Breaking, and Cai et al. Spectral Convergence

Formalizes the spectral and supersymmetric structure of the quantum Rabi model with $A^2$-term:

1. **Exact Spectrum and Degeneracy of the Limiting Boson Number Operator**:
   orthonormal spin-Hermite basis vectors `rabiSpinUpHermite` (`σ_z = +1`) and
   `rabiSpinDownHermite` (`σ_z = -1`), exact spectrum `n + 1/2` (multiplicity `1`) of
   `bosonNumberHalfOp`, exact spectrum `c (n + 1/2)` and 2-fold bosonic/fermionic degeneracy of
   `((c : ℂ) • rabiBosonNumberHalfOp)` and its unitary conjugates (including `caiLimitH`), and
   spontaneous $N = 2$ SUSY breaking (`0 ∉ spectrum`, ground energy `c / 2 > 0`).
2. **Unbroken `N = 2` SUSY of `H(ω, ω, 0, 0)`**:
   explicit supercharges `susyQ1Schwartz`, `susyQ2Schwartz` and grading `susyGradingSchwartz` on
   `𝓢(ℝ, ℂ) × 𝓢(ℝ, ℂ)` satisfying `Q₁² = Q₂² = H(ω, ω, 0, 0)`, `{Q₁, Q₂} = 0`, `{Γ, Q_j} = 0`,
   `Γ² = 1`, and annihilating `(0, ψ₀)`; plus exact spectrum `{n ħ ω | n ∈ ℕ}` of
   `rabiModelH hbar ω 0 0` with simple zero-energy ground state (`finrank = 1`) and 2-fold
   degenerate excited doublets (`finrank = 2`).
3. **Cai *et al.* Avoidance Spectral Convergence and Energy Gap Elevation**:
   convergence of eigenvalue pairs `E₁(r), E₂(r) → ħ ω̃(1) (n + 1/2)` with total multiplicity `2`
   along `r → 1` in `[0, 1]` (`caiAvoidance_eigenvalue_pair_convergence`), and strict increase of
   ground energy and doublet spacing `ħ ω̃(1) > ħ ω` with `C > 0`
   (`caiAvoidance_energy_gap_increase`).
4. **Unconditional Non-Vacuity Witnesses**:
   concrete numerical instantiations matching Figs. 1 and 2 (`ω = 6.2832`, `g₀ = 6.2832`,
   `C = 0` and `C = 0.3770`).

## Source correspondence

* `hirokawa_comment_rev2.tex` (`arXiv:2209.04546v1`):
  lines 130–135 (`H(ω, ω, 0, 0)` $N = 2$ SUSY), lines 308–310 and 413–415 (bosonic/fermionic
  degeneracy), lines 393–419 (`eq:approx3` spectral convergence and energy gap), and Figs. 1–2
  (lines 327–339, 434–446).

## Formalization notes

None.
-/

public section

noncomputable section

open Complex Filter MeasureTheory SchwartzMap Set Topology
open scoped ComplexConjugate ENNReal InnerProductSpace LinearPMap NNReal

namespace Papers.arxiv_2209_04546

private lemma rabi_ext {ψ φ : RabiHilbert} (h1 : ψ.fst = φ.fst) (h2 : ψ.snd = φ.snd) :
    ψ = φ :=
  WithLp.ofLp_injective 2 (Prod.ext h1 h2)

private lemma rabi_fst_add (a b : RabiHilbert) : (a + b).fst = a.fst + b.fst := rfl
private lemma rabi_snd_add (a b : RabiHilbert) : (a + b).snd = a.snd + b.snd := rfl
private lemma rabi_fst_sub (a b : RabiHilbert) : (a - b).fst = a.fst - b.fst := rfl
private lemma rabi_snd_sub (a b : RabiHilbert) : (a - b).snd = a.snd - b.snd := rfl
private lemma rabi_fst_smul (c : ℂ) (a : RabiHilbert) : (c • a).fst = c • a.fst := rfl
private lemma rabi_snd_smul (c : ℂ) (a : RabiHilbert) : (c • a).snd = c • a.snd := rfl

private lemma finrank_eq_one_of_unit_basis {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {D : Submodule ℂ H} {K : Submodule ℂ D} (u : D) (huK : u ∈ K)
    (hu_norm : ⟪(u : H), (u : H)⟫_ℂ = 1)
    (hspan : ∀ x ∈ K, (x : H) = ⟪(u : H), (x : H)⟫_ℂ • (u : H)) :
    Module.finrank ℂ K = 1 := by
  let e : K ≃ₗ[ℂ] ℂ :=
    { toFun := fun x ↦ ⟪(u : H), ((x : D) : H)⟫_ℂ
      invFun := fun c ↦ c • ⟨u, huK⟩
      map_add' := fun x y ↦ inner_add_right (u : H) (x : D) (y : D)
      map_smul' := fun c x ↦ inner_smul_right (u : H) (x : D) c
      left_inv := fun x ↦ Subtype.ext (Subtype.ext (hspan (x : D) x.2).symm)
      right_inv := fun c ↦ by dsimp; rw [inner_smul_right, hu_norm, mul_one] }
  exact e.finrank_eq.trans (Module.finrank_self ℂ)

private lemma finrank_eq_two_of_orthonormal_basis {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {D : Submodule ℂ H} {K : Submodule ℂ D} (u v : D) (huK : u ∈ K)
    (hvK : v ∈ K) (hu_norm : ⟪(u : H), (u : H)⟫_ℂ = 1) (hv_norm : ⟪(v : H), (v : H)⟫_ℂ = 1)
    (huv_orth : ⟪(u : H), (v : H)⟫_ℂ = 0)
    (hspan : ∀ x ∈ K, (x : H) = ⟪(u : H), (x : H)⟫_ℂ • (u : H) +
      ⟪(v : H), (x : H)⟫_ℂ • (v : H)) :
    Module.finrank ℂ K = 2 := by
  have hvu_orth : ⟪(v : H), (u : H)⟫_ℂ = 0 := by rw [← inner_conj_symm, huv_orth, map_zero]
  let e : K ≃ₗ[ℂ] ℂ × ℂ :=
    { toFun := fun x ↦ (⟪(u : H), ((x : D) : H)⟫_ℂ, ⟪(v : H), ((x : D) : H)⟫_ℂ)
      invFun := fun p ↦ p.1 • ⟨u, huK⟩ + p.2 • ⟨v, hvK⟩
      map_add' := fun x y ↦ Prod.ext (inner_add_right _ _ _) (inner_add_right _ _ _)
      map_smul' := fun c x ↦ Prod.ext (inner_smul_right _ _ _) (inner_smul_right _ _ _)
      left_inv := fun x ↦ Subtype.ext (Subtype.ext (hspan (x : D) x.2).symm)
      right_inv := fun p ↦ Prod.ext
        (by
          dsimp
          rw [inner_add_right, inner_smul_right, inner_smul_right, hu_norm, huv_orth,
            mul_one, mul_zero, add_zero])
        (by
          dsimp
          rw [inner_add_right, inner_smul_right, inner_smul_right, hvu_orth, hv_norm,
            mul_zero, mul_one, zero_add]) }
  exact e.finrank_eq.trans (by simp)

/-! ### 1. Exact Spectrum and Degeneracy of `rabiBosonNumberHalfOp` and Scalings -/

/-- Spin-up Hermite basis vector `(ψ_n, 0)` in `RabiHilbert` (`σ_z = +1`). -/
def rabiSpinUpHermite (n : ℕ) : RabiHilbert :=
  WithLp.toLp 2 (TauCeti.hermiteFunctionLp ℂ n, 0)

/-- Spin-down Hermite basis vector `(0, ψ_n)` in `RabiHilbert` (`σ_z = -1`). -/
def rabiSpinDownHermite (n : ℕ) : RabiHilbert :=
  WithLp.toLp 2 (0, TauCeti.hermiteFunctionLp ℂ n)

theorem rabiSpinUpHermite_def (n : ℕ) :
    rabiSpinUpHermite n = WithLp.toLp 2 (TauCeti.hermiteFunctionLp ℂ n, 0) := by rfl

theorem rabiSpinDownHermite_def (n : ℕ) :
    rabiSpinDownHermite n = WithLp.toLp 2 (0, TauCeti.hermiteFunctionLp ℂ n) := by rfl

@[simp]
theorem rabiSpinUpHermite_fst (n : ℕ) :
    (rabiSpinUpHermite n).fst = TauCeti.hermiteFunctionLp ℂ n := by rfl

@[simp]
theorem rabiSpinUpHermite_snd (n : ℕ) : (rabiSpinUpHermite n).snd = 0 := by rfl

@[simp]
theorem rabiSpinDownHermite_fst (n : ℕ) : (rabiSpinDownHermite n).fst = 0 := by rfl

@[simp]
theorem rabiSpinDownHermite_snd (n : ℕ) :
    (rabiSpinDownHermite n).snd = TauCeti.hermiteFunctionLp ℂ n := by rfl

private lemma inner_hermiteFunctionLp_eq_ite (m n : ℕ) :
    ⟪TauCeti.hermiteFunctionLp ℂ m, TauCeti.hermiteFunctionLp ℂ n⟫_ℂ =
      if m = n then 1 else 0 := by
  by_cases hmn : m = n
  · subst hmn
    have hn : ‖TauCeti.hermiteFunctionLp ℂ m‖ = 1 := by
      simpa only [TauCeti.coe_hermiteHilbertBasis] using
        (TauCeti.hermiteHilbertBasis ℂ).orthonormal.1 m
    rw [inner_self_eq_norm_sq_to_K, hn]; simp
  · have horth : ⟪TauCeti.hermiteFunctionLp ℂ m, TauCeti.hermiteFunctionLp ℂ n⟫_ℂ = 0 := by
      simpa only [TauCeti.coe_hermiteHilbertBasis] using
        (TauCeti.hermiteHilbertBasis ℂ).orthonormal.2 hmn
    simp [hmn, horth]

/-- Orthonormality of the spin-up Hermite states `rabiSpinUpHermite`. -/
theorem inner_rabiSpinUpHermite (m n : ℕ) :
    ⟪rabiSpinUpHermite m, rabiSpinUpHermite n⟫_ℂ = if m = n then 1 else 0 := by
  rw [WithLp.prod_inner_apply]; simp [inner_hermiteFunctionLp_eq_ite]

/-- Orthonormality of the spin-down Hermite states `rabiSpinDownHermite`. -/
theorem inner_rabiSpinDownHermite (m n : ℕ) :
    ⟪rabiSpinDownHermite m, rabiSpinDownHermite n⟫_ℂ = if m = n then 1 else 0 := by
  rw [WithLp.prod_inner_apply]; simp [inner_hermiteFunctionLp_eq_ite]

/-- Orthogonality between spin-up and spin-down Hermite states. -/
theorem inner_rabiSpinUpHermite_rabiSpinDownHermite (m n : ℕ) :
    ⟪rabiSpinUpHermite m, rabiSpinDownHermite n⟫_ℂ = 0 := by
  rw [WithLp.prod_inner_apply]; simp

/-- Spin-up Hermite states have `σ_z = +1` (fermionic sector). -/
theorem sigmaZOp_rabiSpinUpHermite (n : ℕ) :
    sigmaZOp (rabiSpinUpHermite n) = rabiSpinUpHermite n := by
  refine rabi_ext ?_ ?_ <;> simp

/-- Spin-down Hermite states have `σ_z = -1` (bosonic sector). -/
theorem sigmaZOp_rabiSpinDownHermite (n : ℕ) :
    sigmaZOp (rabiSpinDownHermite n) = -rabiSpinDownHermite n := by
  refine rabi_ext ?_ ?_ <;> simp

private lemma inner_rabiSpinUpHermite_left (n : ℕ) (x : RabiHilbert) :
    ⟪rabiSpinUpHermite n, x⟫_ℂ = ⟪TauCeti.hermiteFunctionLp ℂ n, x.fst⟫_ℂ := by
  rw [WithLp.prod_inner_apply]; simp

private lemma inner_rabiSpinDownHermite_left (n : ℕ) (x : RabiHilbert) :
    ⟪rabiSpinDownHermite n, x⟫_ℂ = ⟪TauCeti.hermiteFunctionLp ℂ n, x.snd⟫_ℂ := by
  rw [WithLp.prod_inner_apply]; simp

private lemma hermite_coord_eq_zero_imp_eq_zero {f : BosonHilbert}
    (hf : ∀ j : ℕ, ⟪TauCeti.hermiteFunctionLp ℂ j, f⟫_ℂ = 0) : f = 0 := by
  apply (TauCeti.hermiteHilbertBasis ℂ).repr.injective
  ext j
  rw [TauCeti.hermiteHilbertBasis_repr_apply, map_zero, lp.coeFn_zero, Pi.zero_apply]
  exact hf j

private lemma hermite_coord_single_imp_eq {f : BosonHilbert} (n : ℕ)
    (hf : ∀ j : ℕ, j ≠ n → ⟪TauCeti.hermiteFunctionLp ℂ j, f⟫_ℂ = 0) :
    f = ⟪TauCeti.hermiteFunctionLp ℂ n, f⟫_ℂ • TauCeti.hermiteFunctionLp ℂ n := by
  apply (TauCeti.hermiteHilbertBasis ℂ).repr.injective
  ext j
  rw [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    TauCeti.hermiteHilbertBasis_repr_apply, TauCeti.hermiteHilbertBasis_repr_apply,
    inner_hermiteFunctionLp_eq_ite]
  by_cases hj : j = n
  · subst hj; simp
  · simp [hj, hf j hj]

private lemma mem_spectrum_iff_exists_eigenvector {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →ₗ.[ℂ] H} (hcomp : T.HasCompactResolvent)
    {z₀ : ℂ} (hz₀ : z₀ ∈ T.resolventSet) (z : ℂ) :
    z ∈ T.spectrum ↔ ∃ x : T.domain, (x : H) ≠ 0 ∧ T x = z • (x : H) := by
  have h0 : (0 : ℂ) ∈ (T.subScalar z₀).resolventSet := by
    rw [TauCeti.LinearPMap.mem_resolventSet_subScalar_iff, zero_add]; exact hz₀
  have hcomp0 : IsCompactOperator ((T.subScalar z₀).resolvent 0 : H → H) :=
    (hasCompactResolvent_subScalar hcomp z₀).isCompactOperator_resolvent h0
  have hspec : z ∈ T.spectrum ↔ z - z₀ ∈ (T.subScalar z₀).spectrum := by
    rw [LinearPMap.mem_spectrum_iff, LinearPMap.mem_spectrum_iff,
      TauCeti.LinearPMap.mem_resolventSet_subScalar_iff, sub_add_cancel]
  rw [hspec, LinearPMap.mem_spectrum_iff_of_isCompactOperator_resolvent_zero h0 hcomp0 (z - z₀)]
  constructor
  · rintro ⟨x, hx_ne, hx_eq⟩
    let x' : T.domain := ⟨(x : H), (LinearPMap.subScalar_domain T z₀) ▸ x.2⟩
    have hx_eq' : (⟨(x' : H), (LinearPMap.subScalar_domain T z₀).symm ▸ x'.2⟩ :
        (T.subScalar z₀).domain) = x := Subtype.ext rfl
    rw [← hx_eq', LinearPMap.subScalar_apply, sub_smul] at hx_eq
    exact ⟨x', hx_ne, eq_of_sub_eq_zero (by linear_combination (norm := module) hx_eq)⟩
  · rintro ⟨x, hx_ne, hx_eq⟩
    refine ⟨⟨(x : H), (LinearPMap.subScalar_domain T z₀).symm ▸ x.2⟩, hx_ne, ?_⟩
    rw [LinearPMap.subScalar_apply, hx_eq, sub_smul]

private lemma inner_hermite_bosonNumberHalfOp (f : bosonNumberHalfOp.domain) (j : ℕ) :
    ⟪TauCeti.hermiteFunctionLp ℂ j, bosonNumberHalfOp f⟫_ℂ =
      (((j : ℝ) + 1 / 2 : ℝ) : ℂ) *
        ⟪TauCeti.hermiteFunctionLp ℂ j, (f : BosonHilbert)⟫_ℂ := by
  have h1 : bosonNumberHalfOp f =
      (1 / 2 : ℂ) • TauCeti.harmonicOscillator1D ⟨(f : BosonHilbert),
        bosonNumberHalfOp_domain ▸ f.2⟩ :=
    bosonNumberHalfOp_def.le.2 rfl
  rw [h1, inner_smul_right,
    TauCeti.inner_hermiteFunctionLp_harmonicOscillator1D ⟨_, bosonNumberHalfOp_domain ▸ f.2⟩ j,
    ← mul_assoc]
  congr 1; push_cast; ring

private lemma bosonNumberHalfOp_apply_eq_smul_iff (lam : ℂ) (f : bosonNumberHalfOp.domain) :
    bosonNumberHalfOp f = lam • (f : BosonHilbert) ↔
      ∀ j : ℕ, (lam - (((j : ℝ) + 1 / 2 : ℝ) : ℂ)) *
        ⟪TauCeti.hermiteFunctionLp ℂ j, (f : BosonHilbert)⟫_ℂ = 0 := by
  constructor
  · intro hf j
    have hin := congrArg (fun u : BosonHilbert ↦ ⟪TauCeti.hermiteFunctionLp ℂ j, u⟫_ℂ) hf
    rw [inner_hermite_bosonNumberHalfOp, inner_smul_right] at hin
    linear_combination -hin
  · intro hj
    apply (TauCeti.hermiteHilbertBasis ℂ).repr.injective
    ext j
    rw [TauCeti.hermiteHilbertBasis_repr_apply, TauCeti.hermiteHilbertBasis_repr_apply,
      inner_hermite_bosonNumberHalfOp, inner_smul_right]
    exact eq_of_sub_eq_zero (by linear_combination -(hj j))

private lemma bosonNumberHalf_eigval_inj {m n : ℕ}
    (h : (((m : ℝ) + 1 / 2 : ℝ) : ℂ) = (((n : ℝ) + 1 / 2 : ℝ) : ℂ)) : m = n := by
  have h' : (m : ℝ) + 1 / 2 = (n : ℝ) + 1 / 2 := Complex.ofReal_inj.mp h
  exact Nat.cast_injective (add_right_cancel h')

/-- Exact spectrum of `bosonNumberHalfOp` on `L²(ℝ; ℂ)`: `{n + 1/2 | n ∈ ℕ}`. -/
theorem spectrum_bosonNumberHalfOp :
    bosonNumberHalfOp.spectrum = Set.range (fun n : ℕ ↦ (((n : ℝ) + 1 / 2 : ℝ) : ℂ)) := by
  have h0 : (0 : ℂ) ∈ bosonNumberHalfOp.resolventSet :=
    hasLowerBound_bosonNumberHalfOp.ofReal_mem_resolventSet isSelfAdjoint_bosonNumberHalfOp
      (by norm_num)
  refine Set.ext fun lam ↦ ?_
  rw [mem_spectrum_iff_exists_eigenvector hasCompactResolvent_bosonNumberHalfOp h0 lam]
  constructor
  · rintro ⟨f, hf_ne, hf_eq⟩
    rw [bosonNumberHalfOp_apply_eq_smul_iff] at hf_eq
    by_contra hnot
    apply hf_ne
    refine hermite_coord_eq_zero_imp_eq_zero fun j ↦ ?_
    exact (mul_eq_zero.mp (hf_eq j)).resolve_left
      (sub_ne_zero.mpr fun heq ↦ hnot ⟨j, heq.symm⟩)
  · rintro ⟨n, rfl⟩
    refine ⟨⟨TauCeti.hermiteFunctionLp ℂ n, hermiteFunctionLp_mem_bosonNumberHalfOp_domain n⟩,
      ?_, bosonNumberHalfOp_hermiteFunctionLp n⟩
    intro h0'
    have hin := congrArg (fun u : BosonHilbert ↦ ⟪TauCeti.hermiteFunctionLp ℂ n, u⟫_ℂ) h0'
    rw [inner_hermiteFunctionLp_eq_ite, inner_zero_right] at hin
    simp at hin

/-- Every eigenvalue `n + 1/2` of `bosonNumberHalfOp` has geometric multiplicity `1`. -/
theorem finrank_eigenspace_bosonNumberHalfOp (n : ℕ) :
    Module.finrank ℂ (LinearMap.ker ((((n : ℝ) + 1 / 2 : ℝ) : ℂ) •
      bosonNumberHalfOp.domain.subtype - bosonNumberHalfOp.toFun)) = 1 := by
  let lam : ℂ := (((n : ℝ) + 1 / 2 : ℝ) : ℂ)
  let u : bosonNumberHalfOp.domain :=
    ⟨TauCeti.hermiteFunctionLp ℂ n, hermiteFunctionLp_mem_bosonNumberHalfOp_domain n⟩
  have hu_ker : u ∈ LinearMap.ker (lam • bosonNumberHalfOp.domain.subtype -
      bosonNumberHalfOp.toFun) := by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, Submodule.coe_subtype,
      LinearPMap.toFun_eq_coe, sub_eq_zero, bosonNumberHalfOp_hermiteFunctionLp]
  refine finrank_eq_one_of_unit_basis u hu_ker (by simp [u]) fun f hf ↦ ?_
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, Submodule.coe_subtype,
    LinearPMap.toFun_eq_coe, sub_eq_zero, eq_comm, bosonNumberHalfOp_apply_eq_smul_iff] at hf
  exact hermite_coord_single_imp_eq n fun j hj ↦
    (mul_eq_zero.mp (hf j)).resolve_left
      (sub_ne_zero.mpr fun heq ↦ hj (bosonNumberHalf_eigval_inj heq.symm))

private lemma mem_resolventSet_smul_iff {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (A : H →ₗ.[ℂ] H) {c : ℂ} (hc : c ≠ 0) (z : ℂ) :
    z ∈ (c • A).resolventSet ↔ c⁻¹ * z ∈ A.resolventSet := by
  have hsmul_res : ∀ {B : H →ₗ.[ℂ] H} {k w : ℂ} {R : H →L[ℂ] H},
      k ≠ 0 → B.IsResolventAt w R → (k • B).IsResolventAt (k * w) (k⁻¹ • R) := by
    intro B k w R hk hR
    refine ⟨fun y ↦ B.domain.smul_mem _ (hR.mem_domain y), fun y ↦ ?_, fun x ↦ ?_⟩
    · have hmem : (k⁻¹ • R) y ∈ B.domain := B.domain.smul_mem _ (hR.mem_domain y)
      change (k * w) • (k⁻¹ • R y) - k • B ⟨(k⁻¹ • R) y, hmem⟩ = y
      have hsm : (⟨(k⁻¹ • R) y, hmem⟩ : B.domain) = k⁻¹ • ⟨R y, hR.mem_domain y⟩ := rfl
      rw [hsm, B.map_smul, smul_smul, smul_smul, mul_inv_cancel₀ hk, one_smul,
        show k * w * k⁻¹ = w by field_simp [hk]]
      exact hR.smul_sub_apply y
    · change (k⁻¹ • R) ((k * w) • (x : H) - k • B ⟨(x : H), x.2⟩) = (x : H)
      rw [show (k * w) • (x : H) - k • B ⟨(x : H), x.2⟩ =
          k • (w • (x : H) - B ⟨(x : H), x.2⟩) by module,
        smul_apply, map_smul, smul_smul, inv_mul_cancel₀ hk, one_smul,
        hR.apply_smul_sub ⟨(x : H), x.2⟩]
  rw [LinearPMap.mem_resolventSet_iff, LinearPMap.mem_resolventSet_iff]
  refine ⟨fun ⟨R, hR⟩ ↦ ?_, fun ⟨R, hR⟩ ↦ ?_⟩
  · have hback := hsmul_res (inv_ne_zero hc) hR
    have hA : c⁻¹ • (c • A) = A := LinearPMap.ext rfl fun x hx _ ↦ by
      change c⁻¹ • (c • A ⟨x, hx⟩) = A ⟨x, hx⟩
      rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
    rw [hA] at hback
    exact ⟨(c⁻¹)⁻¹ • R, hback⟩
  · have hfwd := hsmul_res hc hR
    rw [show c * (c⁻¹ * z) = z by field_simp [hc]] at hfwd
    exact ⟨c⁻¹ • R, hfwd⟩

private lemma finrank_eigenspace_smul {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (A : H →ₗ.[ℂ] H) {c : ℂ} (hc : c ≠ 0) (lam : ℂ) :
    Module.finrank ℂ (LinearMap.ker (lam • (c • A).domain.subtype - (c • A).toFun)) =
      Module.finrank ℂ (LinearMap.ker ((c⁻¹ * lam) • A.domain.subtype - A.toFun)) := by
  have hiff : ∀ x : A.domain, lam • (x : H) = c • A x ↔ (c⁻¹ * lam) • (x : H) = A x := fun x ↦
    ⟨fun h ↦ by
      calc (c⁻¹ * lam) • (x : H) = c⁻¹ • (lam • (x : H)) := by rw [smul_smul]
        _ = c⁻¹ • (c • A x) := by rw [h]
        _ = A x := by rw [smul_smul, inv_mul_cancel₀ hc, one_smul],
     fun h ↦ by
      calc lam • (x : H) = c • ((c⁻¹ * lam) • (x : H)) := by
            rw [smul_smul]; congr 1; field_simp [hc]
        _ = c • A x := by rw [h]⟩
  refine (LinearEquiv.finrank_eq ({
    toFun := fun x ↦ ⟨⟨(x.1 : H), x.1.2⟩, by
      have hx := x.2
      simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
        Submodule.coe_subtype, LinearPMap.toFun_eq_coe, sub_eq_zero] at hx ⊢
      exact (hiff ⟨(x.1 : H), x.1.2⟩).mp hx⟩
    invFun := fun y ↦ ⟨⟨(y.1 : H), y.1.2⟩, by
      have hy := y.2
      simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
        Submodule.coe_subtype, LinearPMap.toFun_eq_coe, sub_eq_zero] at hy ⊢
      exact (hiff y.1).mpr hy⟩
    map_add' := fun _ _ ↦ Subtype.ext (Subtype.ext rfl)
    map_smul' := fun _ _ ↦ Subtype.ext (Subtype.ext rfl)
    left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
    right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl) } :
    LinearMap.ker (lam • (c • A).domain.subtype - (c • A).toFun) ≃ₗ[ℂ]
      LinearMap.ker ((c⁻¹ * lam) • A.domain.subtype - A.toFun)))

private lemma mem_resolventSet_rabiBosonNumberHalfOp_iff (z : ℂ) :
    z ∈ rabiBosonNumberHalfOp.resolventSet ↔ z ∈ bosonNumberHalfOp.resolventSet := by
  rw [LinearPMap.mem_resolventSet_iff, LinearPMap.mem_resolventSet_iff]
  constructor
  · rintro ⟨R, hR⟩
    let R₁ : BosonHilbert →L[ℂ] BosonHilbert :=
      (WithLp.fstL 2 ℂ BosonHilbert BosonHilbert).comp
        (R.comp (WithLp.inlL 2 ℂ BosonHilbert BosonHilbert))
    have hdom : ∀ y : BosonHilbert, R₁ y ∈ bosonNumberHalfOp.domain := fun y ↦
      (mem_rabiBosonNumberHalfOp_domain_iff.mp (hR.mem_domain (WithLp.toLp 2 (y, 0)))).1
    refine ⟨R₁, hdom, fun y ↦ ?_, fun x ↦ ?_⟩
    · have hsub := congrArg WithLp.fst (hR.smul_sub_apply (WithLp.toLp 2 (y, 0)))
      rwa [rabi_fst_sub, rabi_fst_smul, rabiBosonNumberHalfOp_apply_fst] at hsub
    · let x0 : rabiBosonNumberHalfOp.domain :=
        ⟨WithLp.toLp 2 ((x : BosonHilbert), 0),
          mem_rabiBosonNumberHalfOp_domain_iff.mpr ⟨x.2, bosonNumberHalfOp.domain.zero_mem⟩⟩
      have happ := congrArg WithLp.fst (hR.apply_smul_sub x0)
      have hfst : z • (x0 : RabiHilbert) - rabiBosonNumberHalfOp x0 =
          WithLp.toLp 2 (z • (x : BosonHilbert) - bosonNumberHalfOp x, 0) := by
        refine rabi_ext ?_ ?_
        · rw [rabi_fst_sub, rabi_fst_smul, rabiBosonNumberHalfOp_apply_fst]; rfl
        · rw [rabi_snd_sub, rabi_snd_smul, rabiBosonNumberHalfOp_apply_snd]
          have hzero : bosonNumberHalfOp ⟨0, bosonNumberHalfOp.domain.zero_mem⟩ = 0 :=
            bosonNumberHalfOp.map_zero
          change z • (0 : BosonHilbert) -
            bosonNumberHalfOp ⟨0, bosonNumberHalfOp.domain.zero_mem⟩ = 0
          rw [smul_zero, hzero, sub_zero]
      rwa [hfst] at happ
  · rintro ⟨R₁, hR₁⟩
    let R : RabiHilbert →L[ℂ] RabiHilbert := ContinuousLinearMap.blockOp R₁ 0 0 R₁
    have hRfst : ∀ y : RabiHilbert, (R y).fst = R₁ y.fst := fun y ↦ by
      rw [ContinuousLinearMap.fst_blockOp_apply]; simp
    have hRsnd : ∀ y : RabiHilbert, (R y).snd = R₁ y.snd := fun y ↦ by
      rw [ContinuousLinearMap.snd_blockOp_apply]; simp
    have hdom : ∀ y : RabiHilbert, R y ∈ rabiBosonNumberHalfOp.domain := fun y ↦
      mem_rabiBosonNumberHalfOp_domain_iff.mpr
        ⟨hRfst y ▸ hR₁.mem_domain y.fst, hRsnd y ▸ hR₁.mem_domain y.snd⟩
    refine ⟨R, hdom, fun y ↦ ?_, fun x ↦ ?_⟩
    · refine rabi_ext ?_ ?_
      · have heq : (⟨(R y).fst, (mem_rabiBosonNumberHalfOp_domain_iff.mp (hdom y)).1⟩ :
            bosonNumberHalfOp.domain) = ⟨R₁ y.fst, hR₁.mem_domain y.fst⟩ := Subtype.ext (hRfst y)
        rw [rabi_fst_sub, rabi_fst_smul, rabiBosonNumberHalfOp_apply_fst, heq, hRfst y]
        exact hR₁.smul_sub_apply y.fst
      · have heq : (⟨(R y).snd, (mem_rabiBosonNumberHalfOp_domain_iff.mp (hdom y)).2⟩ :
            bosonNumberHalfOp.domain) = ⟨R₁ y.snd, hR₁.mem_domain y.snd⟩ := Subtype.ext (hRsnd y)
        rw [rabi_snd_sub, rabi_snd_smul, rabiBosonNumberHalfOp_apply_snd, heq, hRsnd y]
        exact hR₁.smul_sub_apply y.snd
    · refine rabi_ext ?_ ?_
      · rw [hRfst _, rabi_fst_sub, rabi_fst_smul, rabiBosonNumberHalfOp_apply_fst]
        exact hR₁.apply_smul_sub ⟨(x : RabiHilbert).fst,
          (mem_rabiBosonNumberHalfOp_domain_iff.mp x.2).1⟩
      · rw [hRsnd _, rabi_snd_sub, rabi_snd_smul, rabiBosonNumberHalfOp_apply_snd]
        exact hR₁.apply_smul_sub ⟨(x : RabiHilbert).snd,
          (mem_rabiBosonNumberHalfOp_domain_iff.mp x.2).2⟩

/-- Exact spectrum of `rabiBosonNumberHalfOp` on `RabiHilbert`: `{n + 1/2 | n ∈ ℕ}`. -/
theorem spectrum_rabiBosonNumberHalfOp :
    rabiBosonNumberHalfOp.spectrum =
      Set.range (fun n : ℕ ↦ (((n : ℝ) + 1 / 2 : ℝ) : ℂ)) := by
  have heq : rabiBosonNumberHalfOp.spectrum = bosonNumberHalfOp.spectrum := by
    refine Set.ext fun z ↦ ?_
    rw [LinearPMap.mem_spectrum_iff, LinearPMap.mem_spectrum_iff,
      mem_resolventSet_rabiBosonNumberHalfOp_iff]
  exact heq.trans spectrum_bosonNumberHalfOp

/-- Exact spectrum of `((c : ℂ) • rabiBosonNumberHalfOp)` for `0 < c`. -/
theorem spectrum_smul_rabiBosonNumberHalfOp {c : ℝ} (hc : 0 < c) :
    (((c : ℂ) • rabiBosonNumberHalfOp).spectrum) =
      Set.range (fun n : ℕ ↦ (((c * ((n : ℝ) + 1 / 2) : ℝ) : ℂ))) := by
  have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  refine Set.ext fun z ↦ ?_
  rw [LinearPMap.mem_spectrum_iff, mem_resolventSet_smul_iff rabiBosonNumberHalfOp hc',
    ← LinearPMap.mem_spectrum_iff, spectrum_rabiBosonNumberHalfOp, Set.mem_range]
  refine ⟨fun ⟨n, hn⟩ ↦ ⟨n, by
      calc (((c * ((n : ℝ) + 1 / 2) : ℝ) : ℂ)) = (c : ℂ) * ((c : ℂ)⁻¹ * z) := by
            push_cast at hn ⊢; rw [hn]
        _ = z := by field_simp [hc']⟩,
    fun ⟨n, hn⟩ ↦ ⟨n, by rw [← hn]; push_cast; field_simp [hc']⟩⟩

private lemma rabiSpinUpHermite_mem_domain (n : ℕ) :
    rabiSpinUpHermite n ∈ rabiBosonNumberHalfOp.domain :=
  mem_rabiBosonNumberHalfOp_domain_iff.mpr
    ⟨hermiteFunctionLp_mem_bosonNumberHalfOp_domain n, bosonNumberHalfOp.domain.zero_mem⟩

private lemma rabiSpinDownHermite_mem_domain (n : ℕ) :
    rabiSpinDownHermite n ∈ rabiBosonNumberHalfOp.domain :=
  mem_rabiBosonNumberHalfOp_domain_iff.mpr
    ⟨bosonNumberHalfOp.domain.zero_mem, hermiteFunctionLp_mem_bosonNumberHalfOp_domain n⟩

private lemma rabiBosonNumberHalfOp_rabiSpinUpHermite (n : ℕ) :
    rabiBosonNumberHalfOp ⟨rabiSpinUpHermite n, rabiSpinUpHermite_mem_domain n⟩ =
      (((n : ℝ) + 1 / 2 : ℝ) : ℂ) • rabiSpinUpHermite n := by
  refine rabi_ext ?_ ?_
  · rw [rabiBosonNumberHalfOp_apply_fst]
    exact bosonNumberHalfOp_hermiteFunctionLp n
  · have hsub : (⟨(rabiSpinUpHermite n).snd,
        (mem_rabiBosonNumberHalfOp_domain_iff.mp (rabiSpinUpHermite_mem_domain n)).2⟩ :
        bosonNumberHalfOp.domain) = 0 := Subtype.ext (rabiSpinUpHermite_snd n)
    rw [rabiBosonNumberHalfOp_apply_snd, hsub, bosonNumberHalfOp.map_zero,
      rabi_snd_smul, rabiSpinUpHermite_snd, smul_zero]

private lemma rabiBosonNumberHalfOp_rabiSpinDownHermite (n : ℕ) :
    rabiBosonNumberHalfOp ⟨rabiSpinDownHermite n, rabiSpinDownHermite_mem_domain n⟩ =
      (((n : ℝ) + 1 / 2 : ℝ) : ℂ) • rabiSpinDownHermite n := by
  refine rabi_ext ?_ ?_
  · have hsub : (⟨(rabiSpinDownHermite n).fst,
        (mem_rabiBosonNumberHalfOp_domain_iff.mp (rabiSpinDownHermite_mem_domain n)).1⟩ :
        bosonNumberHalfOp.domain) = 0 := Subtype.ext (rabiSpinDownHermite_fst n)
    rw [rabiBosonNumberHalfOp_apply_fst, hsub, bosonNumberHalfOp.map_zero,
      rabi_fst_smul, rabiSpinDownHermite_fst, smul_zero]
  · rw [rabiBosonNumberHalfOp_apply_snd]
    exact bosonNumberHalfOp_hermiteFunctionLp n

private lemma finrank_eigenspace_rabiBosonNumberHalfOp (n : ℕ) :
    Module.finrank ℂ (LinearMap.ker ((((n : ℝ) + 1 / 2 : ℝ) : ℂ) •
      rabiBosonNumberHalfOp.domain.subtype - rabiBosonNumberHalfOp.toFun)) = 2 := by
  let lam : ℂ := (((n : ℝ) + 1 / 2 : ℝ) : ℂ)
  let u : rabiBosonNumberHalfOp.domain := ⟨rabiSpinUpHermite n, rabiSpinUpHermite_mem_domain n⟩
  let v : rabiBosonNumberHalfOp.domain :=
    ⟨rabiSpinDownHermite n, rabiSpinDownHermite_mem_domain n⟩
  have hu_ker : u ∈ LinearMap.ker (lam • rabiBosonNumberHalfOp.domain.subtype -
      rabiBosonNumberHalfOp.toFun) := by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, Submodule.coe_subtype,
      LinearPMap.toFun_eq_coe, sub_eq_zero, rabiBosonNumberHalfOp_rabiSpinUpHermite]
  have hv_ker : v ∈ LinearMap.ker (lam • rabiBosonNumberHalfOp.domain.subtype -
      rabiBosonNumberHalfOp.toFun) := by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, Submodule.coe_subtype,
      LinearPMap.toFun_eq_coe, sub_eq_zero, rabiBosonNumberHalfOp_rabiSpinDownHermite]
  refine finrank_eq_two_of_orthonormal_basis u v hu_ker hv_ker
    (by simpa only [↓reduceIte] using inner_rabiSpinUpHermite n n)
    (by simpa only [↓reduceIte] using inner_rabiSpinDownHermite n n)
    (inner_rabiSpinUpHermite_rabiSpinDownHermite n n) fun x hx ↦ ?_
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, Submodule.coe_subtype,
    LinearPMap.toFun_eq_coe, sub_eq_zero] at hx
  have hx1 : bosonNumberHalfOp
      ⟨(x : RabiHilbert).fst, (mem_rabiBosonNumberHalfOp_domain_iff.mp x.2).1⟩ =
      lam • (x : RabiHilbert).fst := by
    have h := congrArg WithLp.fst hx; rwa [rabiBosonNumberHalfOp_apply_fst, eq_comm] at h
  have hx2 : bosonNumberHalfOp
      ⟨(x : RabiHilbert).snd, (mem_rabiBosonNumberHalfOp_domain_iff.mp x.2).2⟩ =
      lam • (x : RabiHilbert).snd := by
    have h := congrArg WithLp.snd hx; rwa [rabiBosonNumberHalfOp_apply_snd, eq_comm] at h
  rw [bosonNumberHalfOp_apply_eq_smul_iff] at hx1 hx2
  have hne : ∀ j : ℕ, j ≠ n → lam - (((j : ℝ) + 1 / 2 : ℝ) : ℂ) ≠ 0 := fun j hj ↦
    sub_ne_zero.mpr fun heq ↦ hj (bosonNumberHalf_eigval_inj heq.symm)
  have hfst := hermite_coord_single_imp_eq n fun j hj ↦
    (mul_eq_zero.mp (hx1 j)).resolve_left (hne j hj)
  have hsnd := hermite_coord_single_imp_eq n fun j hj ↦
    (mul_eq_zero.mp (hx2 j)).resolve_left (hne j hj)
  refine rabi_ext ?_ ?_
  · rw [rabi_fst_add, rabi_fst_smul, rabi_fst_smul]
    change (x : RabiHilbert).fst =
      ⟪(u : RabiHilbert), (x : RabiHilbert)⟫_ℂ • (rabiSpinUpHermite n).fst +
      ⟪(v : RabiHilbert), (x : RabiHilbert)⟫_ℂ • (rabiSpinDownHermite n).fst
    rw [rabiSpinUpHermite_fst, rabiSpinDownHermite_fst, smul_zero, add_zero,
      inner_rabiSpinUpHermite_left]
    exact hfst
  · rw [rabi_snd_add, rabi_snd_smul, rabi_snd_smul]
    change (x : RabiHilbert).snd =
      ⟪(u : RabiHilbert), (x : RabiHilbert)⟫_ℂ • (rabiSpinUpHermite n).snd +
      ⟪(v : RabiHilbert), (x : RabiHilbert)⟫_ℂ • (rabiSpinDownHermite n).snd
    rw [rabiSpinUpHermite_snd, rabiSpinDownHermite_snd, smul_zero, zero_add,
      inner_rabiSpinDownHermite_left]
    exact hsnd

/-- Every energy level `c * (n + 1/2)` of `((c : ℂ) • rabiBosonNumberHalfOp)` (`0 < c`) has
exact geometric multiplicity `2`. -/
theorem finrank_eigenspace_smul_rabiBosonNumberHalfOp {c : ℝ} (hc : 0 < c) (n : ℕ) :
    Module.finrank ℂ (LinearMap.ker ((((c * ((n : ℝ) + 1 / 2) : ℝ) : ℂ)) •
      (((c : ℂ) • rabiBosonNumberHalfOp).domain.subtype) -
      (((c : ℂ) • rabiBosonNumberHalfOp).toFun))) = 2 := by
  have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  rw [finrank_eigenspace_smul rabiBosonNumberHalfOp hc']
  have hmul : (c : ℂ)⁻¹ * (((c * ((n : ℝ) + 1 / 2) : ℝ) : ℂ)) =
      (((n : ℝ) + 1 / 2 : ℝ) : ℂ) := by push_cast; field_simp [hc']
  rw [hmul]
  exact finrank_eigenspace_rabiBosonNumberHalfOp n

/-- Unitary conjugation preserves the spectrum of `((c : ℂ) • rabiBosonNumberHalfOp)`. -/
theorem spectrum_unitaryConj_smul_rabiBosonNumberHalfOp {H' : Type*}
    [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
    (U : RabiHilbert ≃ₗᵢ[ℂ] H') {c : ℝ} (hc : 0 < c) :
    (LinearPMap.unitaryConj U (((c : ℂ) • rabiBosonNumberHalfOp))).spectrum =
      Set.range (fun n : ℕ ↦ (((c * ((n : ℝ) + 1 / 2) : ℝ) : ℂ))) := by
  rw [LinearPMap.spectrum_unitaryConj, spectrum_smul_rabiBosonNumberHalfOp hc]

/-- Unitary conjugation preserves the 2-fold degeneracy of every eigenvalue of
`((c : ℂ) • rabiBosonNumberHalfOp)`. -/
theorem finrank_eigenspace_unitaryConj_smul_rabiBosonNumberHalfOp {H' : Type*}
    [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
    (U : RabiHilbert ≃ₗᵢ[ℂ] H') {c : ℝ} (hc : 0 < c) (n : ℕ) :
    Module.finrank ℂ (LinearMap.ker
      ((((c * ((n : ℝ) + 1 / 2) : ℝ) : ℂ)) •
        (LinearPMap.unitaryConj U (((c : ℂ) • rabiBosonNumberHalfOp))).domain.subtype -
        (LinearPMap.unitaryConj U (((c : ℂ) • rabiBosonNumberHalfOp))).toFun)) = 2 := by
  rw [finrank_eigenspace_unitaryConj]
  exact finrank_eigenspace_smul_rabiBosonNumberHalfOp hc n

/-- **Spontaneous `N = 2` SUSY breaking in the bosonic limit**: for any `0 < c`,
`((c : ℂ) • rabiBosonNumberHalfOp)` has strictly positive ground-state energy `c / 2 > 0`
(`0 ∉ spectrum`), and every level `c * (n + 1/2)` (`n ∈ ℕ`) is 2-fold degenerate, pairing one
`σ_z = +1` (fermionic) eigenstate and one `σ_z = -1` (bosonic) eigenstate. -/
theorem spontaneous_susy_breaking_bosonLimit {c : ℝ} (hc : 0 < c) :
    (0 : ℂ) ∉ (((c : ℂ) • rabiBosonNumberHalfOp).spectrum) ∧
    0 < c / 2 ∧
    (((c / 2 : ℝ) : ℂ) ∈ (((c : ℂ) • rabiBosonNumberHalfOp).spectrum)) ∧
    ∀ n : ℕ,
      let E : ℂ := (((c * ((n : ℝ) + 1 / 2) : ℝ) : ℂ))
      Module.finrank ℂ (LinearMap.ker (E • (((c : ℂ) • rabiBosonNumberHalfOp).domain.subtype) -
        (((c : ℂ) • rabiBosonNumberHalfOp).toFun))) = 2 ∧
      ∃ (hup : rabiSpinUpHermite n ∈ ((c : ℂ) • rabiBosonNumberHalfOp).domain)
        (hdown : rabiSpinDownHermite n ∈ ((c : ℂ) • rabiBosonNumberHalfOp).domain),
        ((c : ℂ) • rabiBosonNumberHalfOp) ⟨rabiSpinUpHermite n, hup⟩ = E • rabiSpinUpHermite n ∧
        sigmaZOp (rabiSpinUpHermite n) = rabiSpinUpHermite n ∧
        ((c : ℂ) • rabiBosonNumberHalfOp) ⟨rabiSpinDownHermite n, hdown⟩ =
          E • rabiSpinDownHermite n ∧
        sigmaZOp (rabiSpinDownHermite n) = -rabiSpinDownHermite n ∧
        ⟪rabiSpinUpHermite n, rabiSpinDownHermite n⟫_ℂ = 0 := by
  refine ⟨?_, half_pos hc, ?_, fun n ↦ ?_⟩
  · rw [spectrum_smul_rabiBosonNumberHalfOp hc]
    rintro ⟨n, hn⟩
    linarith [Complex.ofReal_inj.mp hn, mul_pos hc (by positivity : (0 : ℝ) < (n : ℝ) + 1 / 2)]
  · rw [spectrum_smul_rabiBosonNumberHalfOp hc]
    exact ⟨0, by simp [div_eq_mul_inv]⟩
  · refine ⟨finrank_eigenspace_smul_rabiBosonNumberHalfOp hc n,
      rabiSpinUpHermite_mem_domain n, rabiSpinDownHermite_mem_domain n, ?_,
      sigmaZOp_rabiSpinUpHermite n, ?_, sigmaZOp_rabiSpinDownHermite n,
      inner_rabiSpinUpHermite_rabiSpinDownHermite n n⟩
    · change (c : ℂ) • rabiBosonNumberHalfOp
        ⟨rabiSpinUpHermite n, rabiSpinUpHermite_mem_domain n⟩ = _
      rw [rabiBosonNumberHalfOp_rabiSpinUpHermite, smul_smul, ← Complex.ofReal_mul]
    · change (c : ℂ) • rabiBosonNumberHalfOp
        ⟨rabiSpinDownHermite n, rabiSpinDownHermite_mem_domain n⟩ = _
      rw [rabiBosonNumberHalfOp_rabiSpinDownHermite, smul_smul, ← Complex.ofReal_mul]

/-- Exact spectrum of the Cai *et al.* limiting Hamiltonian `caiLimitH hbar ω g₀ C`. -/
theorem spectrum_caiLimitH {hbar ω C : ℝ} (hh : 0 < hbar) (hω : 0 < ω) (hC : 0 ≤ C)
    (g₀ : ℝ) :
    (caiLimitH hbar ω g₀ C).spectrum =
      Set.range (fun n : ℕ ↦
        (((hbar * caiOmegaTilde ω g₀ C 1 * ((n : ℝ) + 1 / 2) : ℝ) : ℂ))) := by
  rw [caiLimitH_def]
  exact spectrum_unitaryConj_smul_rabiBosonNumberHalfOp (caiLimitUnitary ω g₀ C)
    (mul_pos hh (caiOmegaTilde_pos hω hC g₀ 1))

/-- Every limiting energy level `ħ ω̃(1) (n + 1/2)` of `caiLimitH` has multiplicity `2`. -/
theorem finrank_eigenspace_caiLimitH {hbar ω C : ℝ} (hh : 0 < hbar) (hω : 0 < ω)
    (hC : 0 ≤ C) (g₀ : ℝ) (n : ℕ) :
    Module.finrank ℂ (LinearMap.ker
      ((((hbar * caiOmegaTilde ω g₀ C 1 * ((n : ℝ) + 1 / 2) : ℝ) : ℂ)) •
        (caiLimitH hbar ω g₀ C).domain.subtype - (caiLimitH hbar ω g₀ C).toFun)) = 2 := by
  rw [caiLimitH_def]
  exact finrank_eigenspace_unitaryConj_smul_rabiBosonNumberHalfOp (caiLimitUnitary ω g₀ C)
    (mul_pos hh (caiOmegaTilde_pos hω hC g₀ 1)) n

/-! ### 2. Unbroken `N = 2` SUSY of `H(ω, ω, 0, 0)` -/

/-- First `N = 2` SUSY supercharge `Q₁ = √(ħω) (σ₊ a + σ₋ a†)` on `𝓢(ℝ, ℂ) × 𝓢(ℝ, ℂ)`. -/
def susyQ1Schwartz (hbar ω : ℝ) :
    (𝓢(ℝ, ℂ) × 𝓢(ℝ, ℂ)) →ₗ[ℂ] (𝓢(ℝ, ℂ) × 𝓢(ℝ, ℂ)) where
  toFun p :=
    ( ((Real.sqrt (hbar * ω) : ℝ) : ℂ) • annihilationSchwartz p.2,
      ((Real.sqrt (hbar * ω) : ℝ) : ℂ) • creationSchwartz p.1 )
  map_add' p q := by
    refine Prod.ext (SchwartzMap.ext fun x ↦ ?_) (SchwartzMap.ext fun x ↦ ?_) <;>
    · simp only [Prod.fst_add, Prod.snd_add, map_add, add_apply, smul_apply, smul_eq_mul]; ring
  map_smul' c p := by
    refine Prod.ext (SchwartzMap.ext fun x ↦ ?_) (SchwartzMap.ext fun x ↦ ?_)
    · change ((Real.sqrt (hbar * ω) : ℝ) : ℂ) * (annihilationSchwartz (c • p.2)) x =
        c * (((Real.sqrt (hbar * ω) : ℝ) : ℂ) * (annihilationSchwartz p.2) x)
      rw [map_smul, smul_apply, smul_eq_mul]; ring
    · change ((Real.sqrt (hbar * ω) : ℝ) : ℂ) * (creationSchwartz (c • p.1)) x =
        c * (((Real.sqrt (hbar * ω) : ℝ) : ℂ) * (creationSchwartz p.1) x)
      rw [map_smul, smul_apply, smul_eq_mul]; ring

/-- Second `N = 2` SUSY supercharge `Q₂ = i √(ħω) (σ₋ a† - σ₊ a)` on `𝓢(ℝ, ℂ) × 𝓢(ℝ, ℂ)`. -/
def susyQ2Schwartz (hbar ω : ℝ) :
    (𝓢(ℝ, ℂ) × 𝓢(ℝ, ℂ)) →ₗ[ℂ] (𝓢(ℝ, ℂ) × 𝓢(ℝ, ℂ)) where
  toFun p :=
    ( (-Complex.I * ((Real.sqrt (hbar * ω) : ℝ) : ℂ)) • annihilationSchwartz p.2,
      (Complex.I * ((Real.sqrt (hbar * ω) : ℝ) : ℂ)) • creationSchwartz p.1 )
  map_add' p q := by
    refine Prod.ext (SchwartzMap.ext fun x ↦ ?_) (SchwartzMap.ext fun x ↦ ?_) <;>
    · simp only [Prod.fst_add, Prod.snd_add, map_add, add_apply, smul_apply, smul_eq_mul]; ring
  map_smul' c p := by
    refine Prod.ext (SchwartzMap.ext fun x ↦ ?_) (SchwartzMap.ext fun x ↦ ?_)
    · change (-Complex.I * ((Real.sqrt (hbar * ω) : ℝ) : ℂ)) *
          (annihilationSchwartz (c • p.2)) x =
        c * ((-Complex.I * ((Real.sqrt (hbar * ω) : ℝ) : ℂ)) * (annihilationSchwartz p.2) x)
      rw [map_smul, smul_apply, smul_eq_mul]; ring
    · change (Complex.I * ((Real.sqrt (hbar * ω) : ℝ) : ℂ)) * (creationSchwartz (c • p.1)) x =
        c * ((Complex.I * ((Real.sqrt (hbar * ω) : ℝ) : ℂ)) * (creationSchwartz p.1) x)
      rw [map_smul, smul_apply, smul_eq_mul]; ring

/-- Spin-parity grading operator `Γ = σ_z` on `𝓢(ℝ, ℂ) × 𝓢(ℝ, ℂ)`. -/
def susyGradingSchwartz : (𝓢(ℝ, ℂ) × 𝓢(ℝ, ℂ)) →ₗ[ℂ] (𝓢(ℝ, ℂ) × 𝓢(ℝ, ℂ)) where
  toFun p := (p.1, -p.2)
  map_add' p q := Prod.ext rfl (neg_add p.2 q.2)
  map_smul' c p := Prod.ext rfl (smul_neg c p.2).symm

theorem susyQ1Schwartz_def (hbar ω : ℝ) (p : 𝓢(ℝ, ℂ) × 𝓢(ℝ, ℂ)) :
    susyQ1Schwartz hbar ω p =
      ( ((Real.sqrt (hbar * ω) : ℝ) : ℂ) • annihilationSchwartz p.2,
        ((Real.sqrt (hbar * ω) : ℝ) : ℂ) • creationSchwartz p.1 ) := by rfl

theorem susyQ2Schwartz_def (hbar ω : ℝ) (p : 𝓢(ℝ, ℂ) × 𝓢(ℝ, ℂ)) :
    susyQ2Schwartz hbar ω p =
      ( (-Complex.I * ((Real.sqrt (hbar * ω) : ℝ) : ℂ)) • annihilationSchwartz p.2,
        (Complex.I * ((Real.sqrt (hbar * ω) : ℝ) : ℂ)) • creationSchwartz p.1 ) := by rfl

theorem susyGradingSchwartz_def (p : 𝓢(ℝ, ℂ) × 𝓢(ℝ, ℂ)) :
    susyGradingSchwartz p = (p.1, -p.2) := by rfl

@[simp]
theorem susyQ1Schwartz_apply (hbar ω : ℝ) (p : 𝓢(ℝ, ℂ) × 𝓢(ℝ, ℂ)) :
    susyQ1Schwartz hbar ω p =
      ( ((Real.sqrt (hbar * ω) : ℝ) : ℂ) • annihilationSchwartz p.2,
        ((Real.sqrt (hbar * ω) : ℝ) : ℂ) • creationSchwartz p.1 ) := by rfl

@[simp]
theorem susyQ2Schwartz_apply (hbar ω : ℝ) (p : 𝓢(ℝ, ℂ) × 𝓢(ℝ, ℂ)) :
    susyQ2Schwartz hbar ω p =
      ( (-Complex.I * ((Real.sqrt (hbar * ω) : ℝ) : ℂ)) • annihilationSchwartz p.2,
        (Complex.I * ((Real.sqrt (hbar * ω) : ℝ) : ℂ)) • creationSchwartz p.1 ) := by rfl

@[simp]
theorem susyGradingSchwartz_apply (p : 𝓢(ℝ, ℂ) × 𝓢(ℝ, ℂ)) :
    susyGradingSchwartz p = (p.1, -p.2) := by rfl

private lemma annihilationSchwartz_comp_creationSchwartz (f : 𝓢(ℝ, ℂ)) :
    annihilationSchwartz (creationSchwartz f) =
      bosonNumberHalfSchwartz f + (1 / 2 : ℂ) • f := by
  have h2 : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ^ 2 = 1 / 2 := by
    rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hccr := MeasureTheory.positionSchwartzCLM_comm_momentumSchwartzCLM
  ext x
  have hfx := DFunLike.congr_fun (DFunLike.congr_fun hccr f) x
  simp only [sub_apply, ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul] at hfx
  have hfx1 : -((1 / 2 : ℂ) * Complex.I) *
      ((positionSchwartzCLM (momentumSchwartzCLM f)) x -
        (momentumSchwartzCLM (positionSchwartzCLM f)) x) = (1 / 2 : ℂ) * f x := by
    rw [hfx]; linear_combination -((1 / 2 : ℂ) * f x) * Complex.I_mul_I
  have hbh := DFunLike.congr_fun
    (DFunLike.congr_fun bosonNumberHalfSchwartz_eq_half_oscillator f) x
  simp only [smul_apply, add_apply, ContinuousLinearMap.comp_apply, smul_eq_mul] at hbh
  rw [add_apply, smul_apply, smul_eq_mul, hbh]
  simp only [annihilationSchwartz_def, creationSchwartz_def, smul_apply, add_apply, sub_apply,
    map_smul, map_sub, smul_eq_mul]
  ring_nf; rw [h2, Complex.I_sq]; linear_combination hfx1

private lemma creationSchwartz_comp_annihilationSchwartz (f : 𝓢(ℝ, ℂ)) :
    creationSchwartz (annihilationSchwartz f) =
      bosonNumberHalfSchwartz f - (1 / 2 : ℂ) • f := by
  rw [bosonNumberHalfSchwartz_def, add_apply, ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.id_apply, add_sub_cancel_right]

private lemma rabiSchwartzLin_free_eq (hbar ω : ℝ) (p : 𝓢(ℝ, ℂ) × 𝓢(ℝ, ℂ)) :
    rabiSchwartzLin hbar ω ω 0 0 p =
      ( ((hbar * ω : ℝ) : ℂ) • annihilationSchwartz (creationSchwartz p.1),
        ((hbar * ω : ℝ) : ℂ) • creationSchwartz (annihilationSchwartz p.2) ) := by
  rw [annihilationSchwartz_comp_creationSchwartz, creationSchwartz_comp_annihilationSchwartz]
  refine Prod.ext (SchwartzMap.ext fun x ↦ ?_) (SchwartzMap.ext fun x ↦ ?_)
  · simp only [rabiSchwartzLin_fst, mul_zero, zero_mul, Complex.ofReal_zero, zero_smul, add_zero,
      add_apply, smul_apply, smul_eq_mul]; push_cast; ring
  · simp only [rabiSchwartzLin_snd, mul_zero, zero_mul, Complex.ofReal_zero, zero_smul, add_zero,
      add_apply, sub_apply, smul_apply, smul_eq_mul]; push_cast; ring

/-- Supercharge square identity `Q₁² = H(ω, ω, 0, 0)` on `𝓢(ℝ, ℂ) × 𝓢(ℝ, ℂ)`. -/
theorem susyQ1Schwartz_sq {hbar ω : ℝ} (h : 0 ≤ hbar * ω) :
    susyQ1Schwartz hbar ω ∘ₗ susyQ1Schwartz hbar ω = rabiSchwartzLin hbar ω ω 0 0 := by
  have hsq : ((Real.sqrt (hbar * ω) : ℝ) : ℂ) * ((Real.sqrt (hbar * ω) : ℝ) : ℂ) =
      ((hbar * ω : ℝ) : ℂ) := by rw [← Complex.ofReal_mul, Real.mul_self_sqrt h]
  refine LinearMap.ext fun p ↦ Prod.ext (SchwartzMap.ext fun x ↦ ?_)
    (SchwartzMap.ext fun x ↦ ?_) <;>
  · simp only [LinearMap.comp_apply, susyQ1Schwartz_apply, map_smul, smul_smul, hsq,
      rabiSchwartzLin_free_eq]

/-- Supercharge square identity `Q₂² = H(ω, ω, 0, 0)` on `𝓢(ℝ, ℂ) × 𝓢(ℝ, ℂ)`. -/
theorem susyQ2Schwartz_sq {hbar ω : ℝ} (h : 0 ≤ hbar * ω) :
    susyQ2Schwartz hbar ω ∘ₗ susyQ2Schwartz hbar ω = rabiSchwartzLin hbar ω ω 0 0 := by
  have hsq : ((Real.sqrt (hbar * ω) : ℝ) : ℂ) * ((Real.sqrt (hbar * ω) : ℝ) : ℂ) =
      ((hbar * ω : ℝ) : ℂ) := by rw [← Complex.ofReal_mul, Real.mul_self_sqrt h]
  have h1 : (-Complex.I * ((Real.sqrt (hbar * ω) : ℝ) : ℂ)) *
      (Complex.I * ((Real.sqrt (hbar * ω) : ℝ) : ℂ)) = ((hbar * ω : ℝ) : ℂ) := by
    calc (-Complex.I * ((Real.sqrt (hbar * ω) : ℝ) : ℂ)) *
          (Complex.I * ((Real.sqrt (hbar * ω) : ℝ) : ℂ))
        = -(Complex.I * Complex.I) *
            (((Real.sqrt (hbar * ω) : ℝ) : ℂ) * ((Real.sqrt (hbar * ω) : ℝ) : ℂ)) := by ring
      _ = ((hbar * ω : ℝ) : ℂ) := by rw [Complex.I_mul_I, neg_neg, one_mul, hsq]
  have h2 : (Complex.I * ((Real.sqrt (hbar * ω) : ℝ) : ℂ)) *
      (-Complex.I * ((Real.sqrt (hbar * ω) : ℝ) : ℂ)) = ((hbar * ω : ℝ) : ℂ) := by
    calc (Complex.I * ((Real.sqrt (hbar * ω) : ℝ) : ℂ)) *
          (-Complex.I * ((Real.sqrt (hbar * ω) : ℝ) : ℂ))
        = -(Complex.I * Complex.I) *
            (((Real.sqrt (hbar * ω) : ℝ) : ℂ) * ((Real.sqrt (hbar * ω) : ℝ) : ℂ)) := by ring
      _ = ((hbar * ω : ℝ) : ℂ) := by rw [Complex.I_mul_I, neg_neg, one_mul, hsq]
  refine LinearMap.ext fun p ↦ Prod.ext (SchwartzMap.ext fun x ↦ ?_) (SchwartzMap.ext fun x ↦ ?_)
  · simp only [LinearMap.comp_apply, susyQ2Schwartz_apply, map_smul, smul_smul, h1,
      rabiSchwartzLin_free_eq]
  · simp only [LinearMap.comp_apply, susyQ2Schwartz_apply, map_smul, smul_smul, h2,
      rabiSchwartzLin_free_eq]

/-- Supercharge anticommutation relation `{Q₁, Q₂} = 0` on `𝓢(ℝ, ℂ) × 𝓢(ℝ, ℂ)`. -/
theorem susyQ1_susyQ2_anticomm (hbar ω : ℝ) :
    susyQ1Schwartz hbar ω ∘ₗ susyQ2Schwartz hbar ω +
      susyQ2Schwartz hbar ω ∘ₗ susyQ1Schwartz hbar ω = 0 := by
  refine LinearMap.ext fun p ↦ Prod.ext (SchwartzMap.ext fun x ↦ ?_) (SchwartzMap.ext fun x ↦ ?_)
  · simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply, Prod.fst_add,
      Prod.fst_zero, susyQ1Schwartz_apply, susyQ2Schwartz_apply, map_smul, smul_smul,
      ← add_smul, zero_apply]
    have hc : ((Real.sqrt (hbar * ω) : ℝ) : ℂ) * (Complex.I * ((Real.sqrt (hbar * ω) : ℝ) : ℂ)) +
        (-Complex.I * ((Real.sqrt (hbar * ω) : ℝ) : ℂ)) * ((Real.sqrt (hbar * ω) : ℝ) : ℂ) = 0 :=
      by ring
    rw [hc, zero_smul, zero_apply]
  · simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply, Prod.snd_add,
      Prod.snd_zero, susyQ1Schwartz_apply, susyQ2Schwartz_apply, map_smul, smul_smul,
      ← add_smul, zero_apply]
    have hc : ((Real.sqrt (hbar * ω) : ℝ) : ℂ) *
          (-Complex.I * ((Real.sqrt (hbar * ω) : ℝ) : ℂ)) +
        (Complex.I * ((Real.sqrt (hbar * ω) : ℝ) : ℂ)) * ((Real.sqrt (hbar * ω) : ℝ) : ℂ) = 0 :=
      by ring
    rw [hc, zero_smul, zero_apply]

/-- Grading anticommutation `{Γ, Q₁} = 0` on `𝓢(ℝ, ℂ) × 𝓢(ℝ, ℂ)`. -/
theorem susyGrading_anticomm_Q1 (hbar ω : ℝ) :
    susyGradingSchwartz ∘ₗ susyQ1Schwartz hbar ω +
      susyQ1Schwartz hbar ω ∘ₗ susyGradingSchwartz = 0 := by
  refine LinearMap.ext fun p ↦ Prod.ext (SchwartzMap.ext fun x ↦ ?_)
    (SchwartzMap.ext fun x ↦ ?_) <;>
  · simp

/-- Grading anticommutation `{Γ, Q₂} = 0` on `𝓢(ℝ, ℂ) × 𝓢(ℝ, ℂ)`. -/
theorem susyGrading_anticomm_Q2 (hbar ω : ℝ) :
    susyGradingSchwartz ∘ₗ susyQ2Schwartz hbar ω +
      susyQ2Schwartz hbar ω ∘ₗ susyGradingSchwartz = 0 := by
  refine LinearMap.ext fun p ↦ Prod.ext (SchwartzMap.ext fun x ↦ ?_)
    (SchwartzMap.ext fun x ↦ ?_) <;>
  · simp

/-- Involution property `Γ² = 1` of the spin-parity grading on `𝓢(ℝ, ℂ) × 𝓢(ℝ, ℂ)`. -/
theorem susyGradingSchwartz_sq :
    susyGradingSchwartz ∘ₗ susyGradingSchwartz = LinearMap.id := by
  refine LinearMap.ext fun p ↦ Prod.ext (SchwartzMap.ext fun x ↦ ?_)
    (SchwartzMap.ext fun x ↦ ?_) <;>
  · simp

/-- `Q₁` annihilates the spin-down vacuum `(0, ψ₀)` (unbroken `N = 2` SUSY). -/
theorem susyQ1_annihilates_ground (hbar ω : ℝ) :
    susyQ1Schwartz hbar ω (0, MeasureTheory.hermiteComplexSchwartz 0) = 0 := by
  ext x <;> simp

/-- `Q₂` annihilates the spin-down vacuum `(0, ψ₀)` (unbroken `N = 2` SUSY). -/
theorem susyQ2_annihilates_ground (hbar ω : ℝ) :
    susyQ2Schwartz hbar ω (0, MeasureTheory.hermiteComplexSchwartz 0) = 0 := by
  ext x <;> simp

/-- Direct-sum decomposition `H(ω, ω, 0, 0) = (ħω/2) σ_z + ħω (a† a + 1/2)`. -/
theorem rabiModelH_free_eq_vadd {hbar ω : ℝ} (hh : 0 < hbar) (hω : 0 < ω) :
    rabiModelH hbar ω 0 0 =
      ((((hbar * ω / 2 : ℝ) : ℂ) • sigmaZOp : RabiHilbert →L[ℂ] RabiHilbert) :
        RabiHilbert →ₗ[ℂ] RabiHilbert) +ᵥ
        (((hbar * ω : ℝ) : ℂ) • rabiBosonNumberHalfOp) := by
  let B : RabiHilbert →L[ℂ] RabiHilbert := ((hbar * ω / 2 : ℝ) : ℂ) • sigmaZOp
  let H_free : RabiHilbert →ₗ.[ℂ] RabiHilbert :=
    (B : RabiHilbert →ₗ[ℂ] RabiHilbert) +ᵥ (((hbar * ω : ℝ) : ℂ) • rabiBosonNumberHalfOp)
  have hB_sa : IsSelfAdjoint B := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x y
    change ⟪((hbar * ω / 2 : ℝ) : ℂ) • sigmaZOp x, y⟫_ℂ =
      ⟪x, ((hbar * ω / 2 : ℝ) : ℂ) • sigmaZOp y⟫_ℂ
    have hsym : ⟪sigmaZOp x, y⟫_ℂ = ⟪x, sigmaZOp y⟫_ℂ :=
      (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp isSelfAdjoint_sigmaZOp) x y
    rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, hsym]
  have hH_sa : IsSelfAdjoint H_free := isSelfAdjoint_vadd
    (LinearPMap.isSelfAdjoint_real_smul isSelfAdjoint_rabiBosonNumberHalfOp (mul_pos hh hω).ne')
    hB_sa
  have hle : rabiCoreH hbar ω ω 0 0 ≤ H_free := by
    refine ⟨fun ψ hψ ↦ ?_, fun {ψ φ} heq ↦ ?_⟩
    · rw [rabiCoreH_domain, mem_schwartzSpinSubmodule_iff] at hψ
      obtain ⟨f, k, rfl⟩ := hψ
      rw [LinearPMap.vadd_domain, LinearPMap.smul_domain, mem_rabiBosonNumberHalfOp_domain_iff]
      exact ⟨toLp_mem_bosonNumberHalfOp_domain f, toLp_mem_bosonNumberHalfOp_domain k⟩
    · have hψS : (ψ : RabiHilbert) ∈ schwartzSpinSubmodule := rabiCoreH_domain hbar ω ω 0 0 ▸ ψ.2
      rw [mem_schwartzSpinSubmodule_iff] at hψS
      obtain ⟨f, k, hfk⟩ := hψS
      have hdom_fk : WithLp.toLp 2 (f.toLp 2 volume, k.toLp 2 volume) ∈
          rabiBosonNumberHalfOp.domain := mem_rabiBosonNumberHalfOp_domain_iff.mpr
        ⟨toLp_mem_bosonNumberHalfOp_domain f, toLp_mem_bosonNumberHalfOp_domain k⟩
      rw [show ψ = ⟨_, toLp_mem_rabiCoreH_domain hbar ω ω 0 0 f k⟩ from Subtype.ext hfk,
        rabiCoreH_apply_toLp,
        show φ = ⟨_, by rw [LinearPMap.vadd_domain, LinearPMap.smul_domain]; exact hdom_fk⟩
          from Subtype.ext (heq.symm.trans hfk)]
      change _ = B (WithLp.toLp 2 (f.toLp 2 volume, k.toLp 2 volume)) +
        ((hbar * ω : ℝ) : ℂ) • rabiBosonNumberHalfOp ⟨_, hdom_fk⟩
      refine rabi_ext ?_ ?_
      · rw [rabi_fst_add, rabi_fst_smul, rabiBosonNumberHalfOp_apply_fst]
        have hbh : bosonNumberHalfOp ⟨(WithLp.toLp 2 (f.toLp 2 volume, k.toLp 2 volume)).fst,
            (mem_rabiBosonNumberHalfOp_domain_iff.mp hdom_fk).1⟩ =
            (bosonNumberHalfSchwartz f).toLp 2 volume := bosonNumberHalfOp_toLp f
        rw [hbh]
        change ((rabiSchwartzLin hbar ω ω 0 0 (f, k)).1).toLp 2 volume =
          (B (WithLp.toLp 2 (f.toLp 2 volume, k.toLp 2 volume))).fst +
            ((hbar * ω : ℝ) : ℂ) • (bosonNumberHalfSchwartz f).toLp 2 volume
        rw [rabiSchwartzLin_fst]
        simp only [mul_zero, zero_mul, Complex.ofReal_zero, zero_smul, add_zero]
        rw [← SchwartzMap.toLpCLM_apply (𝕜 := ℂ) (p := 2) (μ := volume), map_add, map_smul,
          map_smul, SchwartzMap.toLpCLM_apply, SchwartzMap.toLpCLM_apply]
        dsimp only [B]
        rw [smul_apply, rabi_fst_smul, sigmaZOp_apply, WithLp.toLp_fst]
        rfl
      · rw [rabi_snd_add, rabi_snd_smul, rabiBosonNumberHalfOp_apply_snd]
        have hbh : bosonNumberHalfOp ⟨(WithLp.toLp 2 (f.toLp 2 volume, k.toLp 2 volume)).snd,
            (mem_rabiBosonNumberHalfOp_domain_iff.mp hdom_fk).2⟩ =
            (bosonNumberHalfSchwartz k).toLp 2 volume := bosonNumberHalfOp_toLp k
        rw [hbh]
        change ((rabiSchwartzLin hbar ω ω 0 0 (f, k)).2).toLp 2 volume =
          (B (WithLp.toLp 2 (f.toLp 2 volume, k.toLp 2 volume))).snd +
            ((hbar * ω : ℝ) : ℂ) • (bosonNumberHalfSchwartz k).toLp 2 volume
        rw [rabiSchwartzLin_snd]
        simp only [mul_zero, zero_mul, Complex.ofReal_zero, zero_smul, add_zero]
        rw [← SchwartzMap.toLpCLM_apply (𝕜 := ℂ) (p := 2) (μ := volume), map_add, map_smul,
          map_smul, SchwartzMap.toLpCLM_apply, SchwartzMap.toLpCLM_apply]
        dsimp only [B]
        rw [smul_apply, rabi_snd_smul, sigmaZOp_apply, WithLp.toLp_snd, smul_neg, neg_smul]
        rfl
  rw [rabiModelH_def, rabiHamiltonian_def]
  change (rabiCoreH hbar ω ω 0 0).closure = H_free
  exact ((isEssentiallySelfAdjoint_rabiCoreH hh hω le_rfl ω 0).eq_closure_of_le_of_isSelfAdjoint
    hH_sa hle).symm

private lemma inner_hermite_rabiModelH_free {hbar ω : ℝ} (hh : 0 < hbar) (hω : 0 < ω)
    (x : (rabiModelH hbar ω 0 0).domain) (j : ℕ) :
    ⟪TauCeti.hermiteFunctionLp ℂ j, (rabiModelH hbar ω 0 0 x).fst⟫_ℂ =
      (((hbar * ω * ((j + 1 : ℕ) : ℝ) : ℝ) : ℂ)) *
        ⟪TauCeti.hermiteFunctionLp ℂ j, (x : RabiHilbert).fst⟫_ℂ ∧
    ⟪TauCeti.hermiteFunctionLp ℂ j, (rabiModelH hbar ω 0 0 x).snd⟫_ℂ =
      (((hbar * ω * (j : ℝ) : ℝ) : ℂ)) *
        ⟪TauCeti.hermiteFunctionLp ℂ j, (x : RabiHilbert).snd⟫_ℂ := by
  have heq := rabiModelH_free_eq_vadd hh hω
  have hx_dom : (x : RabiHilbert) ∈ rabiBosonNumberHalfOp.domain := by
    have hx' : (x : RabiHilbert) ∈
        (((((hbar * ω / 2 : ℝ) : ℂ) • sigmaZOp : RabiHilbert →L[ℂ] RabiHilbert) :
          RabiHilbert →ₗ[ℂ] RabiHilbert) +ᵥ
          (((hbar * ω : ℝ) : ℂ) • rabiBosonNumberHalfOp)).domain := heq ▸ x.2
    simpa only [LinearPMap.vadd_domain, LinearPMap.smul_domain] using hx'
  have hx_apply : rabiModelH hbar ω 0 0 x =
      ((hbar * ω / 2 : ℝ) : ℂ) • sigmaZOp (x : RabiHilbert) +
        ((hbar * ω : ℝ) : ℂ) • rabiBosonNumberHalfOp ⟨(x : RabiHilbert), hx_dom⟩ := heq.le.2 rfl
  rw [hx_apply]
  refine ⟨?_, ?_⟩
  · rw [rabi_fst_add, rabi_fst_smul, rabi_fst_smul, sigmaZOp_apply, WithLp.toLp_fst,
      rabiBosonNumberHalfOp_apply_fst, inner_add_right, inner_smul_right, inner_smul_right,
      inner_hermite_bosonNumberHalfOp]
    push_cast; ring
  · rw [rabi_snd_add, rabi_snd_smul, rabi_snd_smul, sigmaZOp_apply, WithLp.toLp_snd, smul_neg,
      rabiBosonNumberHalfOp_apply_snd, inner_add_right, inner_neg_right, inner_smul_right,
      inner_smul_right, inner_hermite_bosonNumberHalfOp]
    push_cast; ring

private lemma rabiModelH_free_apply_eq_smul_iff {hbar ω : ℝ} (hh : 0 < hbar) (hω : 0 < ω)
    (lam : ℂ) (x : (rabiModelH hbar ω 0 0).domain) :
    rabiModelH hbar ω 0 0 x = lam • (x : RabiHilbert) ↔
      (∀ j : ℕ, (lam - (((hbar * ω * ((j + 1 : ℕ) : ℝ) : ℝ) : ℂ))) *
          ⟪TauCeti.hermiteFunctionLp ℂ j, (x : RabiHilbert).fst⟫_ℂ = 0) ∧
      (∀ j : ℕ, (lam - (((hbar * ω * (j : ℝ) : ℝ) : ℂ))) *
          ⟪TauCeti.hermiteFunctionLp ℂ j, (x : RabiHilbert).snd⟫_ℂ = 0) := by
  constructor
  · intro hx
    refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
    · have h1 := congrArg (fun u : RabiHilbert ↦ ⟪TauCeti.hermiteFunctionLp ℂ j, u.fst⟫_ℂ) hx
      rw [(inner_hermite_rabiModelH_free hh hω x j).1, rabi_fst_smul, inner_smul_right] at h1
      linear_combination -h1
    · have h2 := congrArg (fun u : RabiHilbert ↦ ⟪TauCeti.hermiteFunctionLp ℂ j, u.snd⟫_ℂ) hx
      rw [(inner_hermite_rabiModelH_free hh hω x j).2, rabi_snd_smul, inner_smul_right] at h2
      linear_combination -h2
  · rintro ⟨h1, h2⟩
    refine rabi_ext ?_ ?_
    · apply (TauCeti.hermiteHilbertBasis ℂ).repr.injective
      ext j
      rw [TauCeti.hermiteHilbertBasis_repr_apply, TauCeti.hermiteHilbertBasis_repr_apply,
        (inner_hermite_rabiModelH_free hh hω x j).1, rabi_fst_smul, inner_smul_right]
      exact eq_of_sub_eq_zero (by linear_combination -(h1 j))
    · apply (TauCeti.hermiteHilbertBasis ℂ).repr.injective
      ext j
      rw [TauCeti.hermiteHilbertBasis_repr_apply, TauCeti.hermiteHilbertBasis_repr_apply,
        (inner_hermite_rabiModelH_free hh hω x j).2, rabi_snd_smul, inner_smul_right]
      exact eq_of_sub_eq_zero (by linear_combination -(h2 j))

private lemma rabiSpinUpHermite_mem_free_domain {hbar ω : ℝ} (hh : 0 < hbar) (hω : 0 < ω)
    (n : ℕ) : rabiSpinUpHermite n ∈ (rabiModelH hbar ω 0 0).domain := by
  rw [rabiModelH_free_eq_vadd hh hω, LinearPMap.vadd_domain, LinearPMap.smul_domain]
  exact rabiSpinUpHermite_mem_domain n

private lemma rabiSpinDownHermite_mem_free_domain {hbar ω : ℝ} (hh : 0 < hbar) (hω : 0 < ω)
    (n : ℕ) : rabiSpinDownHermite n ∈ (rabiModelH hbar ω 0 0).domain := by
  rw [rabiModelH_free_eq_vadd hh hω, LinearPMap.vadd_domain, LinearPMap.smul_domain]
  exact rabiSpinDownHermite_mem_domain n

private lemma rabiModelH_free_rabiSpinUpHermite {hbar ω : ℝ} (hh : 0 < hbar) (hω : 0 < ω)
    (n : ℕ) :
    rabiModelH hbar ω 0 0
        ⟨rabiSpinUpHermite n, rabiSpinUpHermite_mem_free_domain hh hω n⟩ =
      (((hbar * ω * ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ)) • rabiSpinUpHermite n := by
  rw [rabiModelH_free_apply_eq_smul_iff hh hω]
  refine ⟨fun j ↦ ?_, fun j ↦ by simp⟩
  by_cases hj : j = n
  · subst hj; simp
  · simp [inner_hermiteFunctionLp_eq_ite, hj]

private lemma rabiModelH_free_rabiSpinDownHermite {hbar ω : ℝ} (hh : 0 < hbar) (hω : 0 < ω)
    (n : ℕ) :
    rabiModelH hbar ω 0 0
        ⟨rabiSpinDownHermite n, rabiSpinDownHermite_mem_free_domain hh hω n⟩ =
      (((hbar * ω * (n : ℝ) : ℝ) : ℂ)) • rabiSpinDownHermite n := by
  rw [rabiModelH_free_apply_eq_smul_iff hh hω]
  refine ⟨fun j ↦ by simp, fun j ↦ ?_⟩
  by_cases hj : j = n
  · subst hj; simp
  · simp [inner_hermiteFunctionLp_eq_ite, hj]

private lemma free_eigval_inj {hbar ω : ℝ} (hh : 0 < hbar) (hω : 0 < ω) {m n : ℕ}
    (h : (((hbar * ω * (m : ℝ) : ℝ) : ℂ)) = (((hbar * ω * (n : ℝ) : ℝ) : ℂ))) : m = n :=
  Nat.cast_injective (mul_left_cancel₀ (mul_pos hh hω).ne' (Complex.ofReal_inj.mp h))

/-- Exact spectrum of `rabiModelH hbar ω 0 0` (`H(ω, ω, 0, 0)`): `{n ħ ω | n ∈ ℕ}`. -/
theorem spectrum_rabiModelH_free {hbar ω : ℝ} (hh : 0 < hbar) (hω : 0 < ω) :
    (rabiModelH hbar ω 0 0).spectrum =
      Set.range (fun n : ℕ ↦ (((hbar * ω * (n : ℝ) : ℝ) : ℂ))) := by
  have hI : Complex.I ∈ (rabiModelH hbar ω 0 0).resolventSet := by
    rw [rabiModelH_def]; exact (isSelfAdjoint_rabiHamiltonian hh hω le_rfl ω 0).I_mem_resolventSet
  have hcomp : (rabiModelH hbar ω 0 0).HasCompactResolvent := by
    rw [rabiModelH_def]; exact hasCompactResolvent_rabiHamiltonian hh hω le_rfl ω 0
  ext lam
  rw [mem_spectrum_iff_exists_eigenvector hcomp hI lam]
  constructor
  · rintro ⟨x, hx_ne, hx_eq⟩
    rw [rabiModelH_free_apply_eq_smul_iff hh hω] at hx_eq
    by_contra hnot
    apply hx_ne
    refine rabi_ext ?_ ?_
    · exact hermite_coord_eq_zero_imp_eq_zero fun j ↦
        (mul_eq_zero.mp (hx_eq.1 j)).resolve_left
          (sub_ne_zero.mpr fun heq ↦ hnot ⟨j + 1, heq.symm⟩)
    · exact hermite_coord_eq_zero_imp_eq_zero fun j ↦
        (mul_eq_zero.mp (hx_eq.2 j)).resolve_left
          (sub_ne_zero.mpr fun heq ↦ hnot ⟨j, heq.symm⟩)
  · rintro ⟨n, rfl⟩
    refine ⟨⟨rabiSpinDownHermite n, rabiSpinDownHermite_mem_free_domain hh hω n⟩, ?_,
      rabiModelH_free_rabiSpinDownHermite hh hω n⟩
    intro h0
    have hin := congrArg (fun u : RabiHilbert ↦ ⟪rabiSpinDownHermite n, u⟫_ℂ) h0
    rw [inner_rabiSpinDownHermite, inner_zero_right] at hin
    simp at hin

/-- Unbroken `N = 2` SUSY ground-state signature: `0` is in the spectrum of `H(ω, ω, 0, 0)`
with geometric multiplicity `1`. -/
theorem rabiModelH_free_ground_zero_simple {hbar ω : ℝ} (hh : 0 < hbar) (hω : 0 < ω) :
    (0 : ℂ) ∈ (rabiModelH hbar ω 0 0).spectrum ∧
    Module.finrank ℂ (LinearMap.ker ((0 : ℂ) • (rabiModelH hbar ω 0 0).domain.subtype -
      (rabiModelH hbar ω 0 0).toFun)) = 1 := by
  refine ⟨(spectrum_rabiModelH_free hh hω).symm ▸ ⟨0, by simp⟩, ?_⟩
  let u : (rabiModelH hbar ω 0 0).domain :=
    ⟨rabiSpinDownHermite 0, rabiSpinDownHermite_mem_free_domain hh hω 0⟩
  have hu_ker : u ∈ LinearMap.ker ((0 : ℂ) • (rabiModelH hbar ω 0 0).domain.subtype -
      (rabiModelH hbar ω 0 0).toFun) := by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, Submodule.coe_subtype,
      LinearPMap.toFun_eq_coe, sub_eq_zero, rabiModelH_free_rabiSpinDownHermite hh hω 0]
    simp
  refine finrank_eq_one_of_unit_basis u hu_ker
    (by simpa only [↓reduceIte] using inner_rabiSpinDownHermite 0 0) fun x hx ↦ ?_
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, Submodule.coe_subtype,
    LinearPMap.toFun_eq_coe, sub_eq_zero, eq_comm, rabiModelH_free_apply_eq_smul_iff hh hω] at hx
  have hfst : (x : RabiHilbert).fst = 0 := hermite_coord_eq_zero_imp_eq_zero fun j ↦
    (mul_eq_zero.mp (hx.1 j)).resolve_left (fun heq ↦ by
      rw [zero_sub, neg_eq_zero, Complex.ofReal_eq_zero] at heq
      exact (mul_pos (mul_pos hh hω) (by positivity)).ne' heq)
  have hsnd := hermite_coord_single_imp_eq 0 fun j hj ↦
    (mul_eq_zero.mp (hx.2 j)).resolve_left
      (sub_ne_zero.mpr fun heq ↦ hj (free_eigval_inj hh hω (by simpa using heq.symm)).symm)
  refine rabi_ext ?_ ?_
  · rw [rabi_fst_smul]
    change (x : RabiHilbert).fst =
      ⟪(u : RabiHilbert), (x : RabiHilbert)⟫_ℂ • (rabiSpinDownHermite 0).fst
    rw [rabiSpinDownHermite_fst, smul_zero]
    exact hfst
  · rw [rabi_snd_smul]
    change (x : RabiHilbert).snd =
      ⟪(u : RabiHilbert), (x : RabiHilbert)⟫_ℂ • (rabiSpinDownHermite 0).snd
    rw [rabiSpinDownHermite_snd, inner_rabiSpinDownHermite_left]
    exact hsnd

/-- Unbroken `N = 2` SUSY excited-state degeneracy: every positive level `(n + 1) ħ ω` of
`H(ω, ω, 0, 0)` has geometric multiplicity `2`, pairing `rabiSpinUpHermite n` (`σ_z = +1`) with
`rabiSpinDownHermite (n + 1)` (`σ_z = -1`). -/
theorem rabiModelH_free_excited_deg_two {hbar ω : ℝ} (hh : 0 < hbar) (hω : 0 < ω) (n : ℕ) :
    (((hbar * ω * ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ)) ∈ (rabiModelH hbar ω 0 0).spectrum ∧
    Module.finrank ℂ (LinearMap.ker
      ((((hbar * ω * ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ)) • (rabiModelH hbar ω 0 0).domain.subtype -
        (rabiModelH hbar ω 0 0).toFun)) = 2 := by
  let lam : ℂ := (((hbar * ω * ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ))
  refine ⟨(spectrum_rabiModelH_free hh hω).symm ▸ ⟨n + 1, rfl⟩, ?_⟩
  let u : (rabiModelH hbar ω 0 0).domain :=
    ⟨rabiSpinUpHermite n, rabiSpinUpHermite_mem_free_domain hh hω n⟩
  let v : (rabiModelH hbar ω 0 0).domain :=
    ⟨rabiSpinDownHermite (n + 1), rabiSpinDownHermite_mem_free_domain hh hω (n + 1)⟩
  have hu_ker : u ∈ LinearMap.ker (lam • (rabiModelH hbar ω 0 0).domain.subtype -
      (rabiModelH hbar ω 0 0).toFun) := by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, Submodule.coe_subtype,
      LinearPMap.toFun_eq_coe, sub_eq_zero, rabiModelH_free_rabiSpinUpHermite hh hω n]
  have hv_ker : v ∈ LinearMap.ker (lam • (rabiModelH hbar ω 0 0).domain.subtype -
      (rabiModelH hbar ω 0 0).toFun) := by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, Submodule.coe_subtype,
      LinearPMap.toFun_eq_coe, sub_eq_zero, rabiModelH_free_rabiSpinDownHermite hh hω (n + 1)]
  refine finrank_eq_two_of_orthonormal_basis u v hu_ker hv_ker
    (by simpa only [↓reduceIte] using inner_rabiSpinUpHermite n n)
    (by simpa only [↓reduceIte] using inner_rabiSpinDownHermite (n + 1) (n + 1))
    (inner_rabiSpinUpHermite_rabiSpinDownHermite n (n + 1)) fun x hx ↦ ?_
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, Submodule.coe_subtype,
    LinearPMap.toFun_eq_coe, sub_eq_zero, eq_comm, rabiModelH_free_apply_eq_smul_iff hh hω] at hx
  have hfst := hermite_coord_single_imp_eq n fun j hj ↦
    (mul_eq_zero.mp (hx.1 j)).resolve_left
      (sub_ne_zero.mpr fun heq ↦ hj (Nat.succ_inj.mp (free_eigval_inj hh hω heq.symm)))
  have hsnd := hermite_coord_single_imp_eq (n + 1) fun j hj ↦
    (mul_eq_zero.mp (hx.2 j)).resolve_left
      (sub_ne_zero.mpr fun heq ↦ hj (free_eigval_inj hh hω heq.symm))
  refine rabi_ext ?_ ?_
  · rw [rabi_fst_add, rabi_fst_smul, rabi_fst_smul]
    change (x : RabiHilbert).fst =
      ⟪(u : RabiHilbert), (x : RabiHilbert)⟫_ℂ • (rabiSpinUpHermite n).fst +
      ⟪(v : RabiHilbert), (x : RabiHilbert)⟫_ℂ • (rabiSpinDownHermite (n + 1)).fst
    rw [rabiSpinUpHermite_fst, rabiSpinDownHermite_fst, smul_zero, add_zero,
      inner_rabiSpinUpHermite_left]
    exact hfst
  · rw [rabi_snd_add, rabi_snd_smul, rabi_snd_smul]
    change (x : RabiHilbert).snd =
      ⟪(u : RabiHilbert), (x : RabiHilbert)⟫_ℂ • (rabiSpinUpHermite n).snd +
      ⟪(v : RabiHilbert), (x : RabiHilbert)⟫_ℂ • (rabiSpinDownHermite (n + 1)).snd
    rw [rabiSpinUpHermite_snd, rabiSpinDownHermite_snd, smul_zero, zero_add,
      inner_rabiSpinDownHermite_left]
    exact hsnd

/-! ### 3. Cai *et al.* Avoidance Spectral Convergence and Energy Gap Elevation -/

private lemma isolated_inv_neg_caiLimitH {hbar ω C : ℝ} (hh : 0 < hbar) (hω : 0 < ω)
    (hC : 0 ≤ C) (g₀ : ℝ) (n : ℕ) :
    ∃ r > 0,
      Metric.ball
          (((0 - hbar * caiOmegaTilde ω g₀ C 1 * ((n : ℝ) + 1 / 2))⁻¹ : ℝ) : ℂ) r ∩
        spectrum ℂ ((caiLimitH hbar ω g₀ C).resolvent ((0 : ℝ) : ℂ)) =
      {(((0 - hbar * caiOmegaTilde ω g₀ C 1 * ((n : ℝ) + 1 / 2))⁻¹ : ℝ) : ℂ)} := by
  let c₁ : ℝ := hbar * caiOmegaTilde ω g₀ C 1
  have hc₁ : 0 < c₁ := mul_pos hh (caiOmegaTilde_pos hω hC g₀ 1)
  let E : ℕ → ℝ := fun m ↦ c₁ * ((m : ℝ) + 1 / 2)
  have hE_pos : ∀ m : ℕ, 0 < E m := fun m ↦ mul_pos hc₁ (by positivity)
  have hE_ne : ∀ m : ℕ, E m ≠ 0 := fun m ↦ (hE_pos m).ne'
  have hT₀_z₀ : ((0 : ℝ) : ℂ) ∈ (caiLimitH hbar ω g₀ C).resolventSet :=
    (hasLowerBound_caiLimitH hh hω hC g₀).ofReal_mem_resolventSet
      (isSelfAdjoint_caiLimitH hh hω hC g₀) (half_pos hc₁)
  let r : ℝ := 1 / (c₁ * ((n : ℝ) + 1 / 2) * ((n : ℝ) + 3 / 2))
  have hr : 0 < r := div_pos one_pos (mul_pos (mul_pos hc₁ (by positivity)) (by positivity))
  have hr_eq : r = c₁ / (E n * E (n + 1)) := by
    dsimp only [r, E]; push_cast; field_simp [hc₁.ne']; ring
  refine ⟨r, hr, Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨Metric.mem_ball_self hr, ?_⟩)⟩
  · rintro μ ⟨hball, hspec⟩
    rw [Metric.mem_ball, Complex.dist_eq] at hball
    rw [Set.mem_singleton_iff]
    by_cases hμ0 : μ = 0
    · exfalso
      have hzero_dist :
          ‖(0 : ℂ) - (((0 - hbar * caiOmegaTilde ω g₀ C 1 * ((n : ℝ) + 1 / 2))⁻¹ : ℝ) : ℂ)‖ =
            (E n)⁻¹ := by
        have hsub : (0 - hbar * caiOmegaTilde ω g₀ C 1 * ((n : ℝ) + 1 / 2))⁻¹ = -(E n)⁻¹ := by
          rw [zero_sub, inv_neg]
        rw [zero_sub, norm_neg, Complex.norm_real, Real.norm_eq_abs, hsub, abs_neg,
          abs_of_pos (inv_pos.mpr (hE_pos n))]
      rw [hμ0, hzero_dist] at hball
      have hle : r ≤ (E n)⁻¹ := by
        dsimp only [r, E]
        rw [one_div, inv_le_inv₀ (mul_pos (mul_pos hc₁ (by positivity)) (by positivity))
          (mul_pos hc₁ (by positivity))]
        nlinarith [mul_pos hc₁ (by positivity : (0 : ℝ) < (n : ℝ) + 1 / 2),
          Nat.cast_nonneg (α := ℝ) n]
      linarith
    · have hnot_res : ((0 : ℂ) - μ⁻¹) ∉ (caiLimitH hbar ω g₀ C).resolventSet := fun hres ↦
        ((TauCeti.LinearPMap.notMem_spectrum_resolvent_iff hT₀_z₀ hμ0).mpr hres) hspec
      have hmem_spec : ((0 : ℂ) - μ⁻¹) ∈ (caiLimitH hbar ω g₀ C).spectrum :=
        (LinearPMap.mem_spectrum_iff _ _).mpr hnot_res
      rw [spectrum_caiLimitH hh hω hC g₀] at hmem_spec
      obtain ⟨m, hm⟩ := hmem_spec
      have hμ_eq : μ = (((0 - E m)⁻¹ : ℝ) : ℂ) := by
        have hsub : (0 : ℂ) - μ⁻¹ = ((E m : ℝ) : ℂ) := hm.symm
        rw [zero_sub] at hsub
        have hinv : μ⁻¹ = -((E m : ℝ) : ℂ) := neg_eq_iff_eq_neg.mp hsub
        rw [← inv_inv μ, hinv, ← Complex.ofReal_neg, ← Complex.ofReal_inv]
        congr 1; ring
      rw [hμ_eq] at hball ⊢
      congr 1
      by_contra hne
      have hmn : m ≠ n := fun h ↦ hne (by subst h; rfl)
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hball
      have hdist_ge : r ≤ |(0 - E m)⁻¹ - (0 - E n)⁻¹| := by
        rw [zero_sub, zero_sub, inv_neg, inv_neg, neg_sub_neg]
        rcases lt_or_gt_of_ne hmn with hlt | hgt
        · rw [inv_sub_inv (hE_ne n) (hE_ne m), hr_eq]
          have hm_lt : E m < E n := by dsimp only [E]; gcongr
          have hn_lt : E n < E (n + 1) := by dsimp only [E]; gcongr; omega
          have hnum : c₁ ≤ E n - E m := by
            dsimp only [E]; have hle : (m : ℝ) + 1 ≤ n := by exact_mod_cast hlt
            nlinarith
          have hden : E n * E m ≤ E n * E (n + 1) :=
            mul_le_mul_of_nonneg_left (hm_lt.trans hn_lt).le (hE_pos n).le
          rw [abs_of_neg (div_neg_of_neg_of_pos (sub_neg.mpr hm_lt)
            (mul_pos (hE_pos n) (hE_pos m))), ← neg_div, neg_sub]
          exact div_le_div₀ (sub_pos.mpr hm_lt).le hnum (mul_pos (hE_pos n) (hE_pos m)) hden
        · have hn_le : E (n + 1) ≤ E m := by dsimp only [E]; gcongr; omega
          have hn_lt : E n < E (n + 1) := by dsimp only [E]; gcongr; omega
          have hm_gt : E n < E m := hn_lt.trans_le hn_le
          rw [abs_of_pos (sub_pos.mpr (inv_strictAnti₀ (hE_pos n) hm_gt))]
          have h1 : (E n)⁻¹ - (E (n + 1))⁻¹ ≤ (E n)⁻¹ - (E m)⁻¹ :=
            sub_le_sub_left (inv_anti₀ (hE_pos (n + 1)) hn_le) _
          have h2 : (E n)⁻¹ - (E (n + 1))⁻¹ = r := by
            rw [inv_sub_inv (hE_ne n) (hE_ne (n + 1)), hr_eq]
            congr 1; dsimp only [E]; push_cast; ring
          exact h2 ▸ h1
      linarith
  · change (((0 - E n)⁻¹ : ℝ) : ℂ) ∈ spectrum ℂ ((caiLimitH hbar ω g₀ C).resolvent ((0 : ℝ) : ℂ))
    rw [← mem_realSpectrum_iff_mem_spectrum_resolvent hT₀_z₀ (hE_ne n),
      spectrum_caiLimitH hh hω hC g₀]
    exact ⟨n, rfl⟩

/-- **Cai *et al.* eigenvalue pair convergence (`eq:approx3`)**: along `r → 1` in `[0, 1]` with
`ω_a(r) → ω_a(1) = 0`, for every `n : ℕ`, `caiShiftedH hbar ω_a ω g₀ C r` eventually possesses two
real eigenvalues `E₁(r), E₂(r)` of total multiplicity `2` that exhaust the spectrum in a ball
around `E_lim = ħ ω̃(1) (n + 1/2)` and both converge to `E_lim`. -/
theorem caiAvoidance_eigenvalue_pair_convergence {hbar ω C : ℝ}
    (hh : 0 < hbar) (hω : 0 < ω) (hC : 0 ≤ C) {ω_a : ℝ → ℝ} (g₀ : ℝ)
    (hωa_cont : ContinuousWithinAt ω_a (Set.Icc 0 1) 1) (hωa_one : ω_a 1 = 0) (n : ℕ) :
    let E_lim : ℝ := hbar * caiOmegaTilde ω g₀ C 1 * ((n : ℝ) + 1 / 2)
    ∃ E₁ E₂ : ℝ → ℝ,
      (∀ᶠ r in 𝓝[Set.Icc 0 1] 1,
        (E₁ r : ℂ) ∈ (caiShiftedH hbar ω_a ω g₀ C r).spectrum ∧
        (E₂ r : ℂ) ∈ (caiShiftedH hbar ω_a ω g₀ C r).spectrum ∧
        (if E₁ r = E₂ r then
          Module.finrank ℂ (LinearMap.ker ((E₁ r : ℂ) •
            (caiShiftedH hbar ω_a ω g₀ C r).domain.subtype -
            (caiShiftedH hbar ω_a ω g₀ C r).toFun)) = 2
        else
          Module.finrank ℂ (LinearMap.ker ((E₁ r : ℂ) •
            (caiShiftedH hbar ω_a ω g₀ C r).domain.subtype -
            (caiShiftedH hbar ω_a ω g₀ C r).toFun)) = 1 ∧
          Module.finrank ℂ (LinearMap.ker ((E₂ r : ℂ) •
            (caiShiftedH hbar ω_a ω g₀ C r).domain.subtype -
            (caiShiftedH hbar ω_a ω g₀ C r).toFun)) = 1)) ∧
      (∃ δ > 0, ∀ᶠ r in 𝓝[Set.Icc 0 1] 1,
        Metric.ball (E_lim : ℂ) δ ∩ (caiShiftedH hbar ω_a ω g₀ C r).spectrum =
          {(E₁ r : ℂ), (E₂ r : ℂ)}) ∧
      Tendsto E₁ (𝓝[Set.Icc 0 1] 1) (𝓝 E_lim) ∧
      Tendsto E₂ (𝓝[Set.Icc 0 1] 1) (𝓝 E_lim) := by
  intro E_lim
  have hc₁ : 0 < hbar * caiOmegaTilde ω g₀ C 1 := mul_pos hh (caiOmegaTilde_pos hω hC g₀ 1)
  have hE_ne : E_lim ≠ 0 := (mul_pos hc₁ (by positivity)).ne'
  have hT_sa : ∀ᶠ r in 𝓝[Set.Icc 0 1] 1, IsSelfAdjoint (caiShiftedH hbar ω_a ω g₀ C r) :=
    Eventually.of_forall (isSelfAdjoint_caiShiftedH hh hω hC ω_a g₀)
  have hωa_abs : Tendsto (fun r ↦ |hbar * ω_a r / 2|) (𝓝[Set.Icc 0 1] 1) (𝓝 0) := by
    have h1 : Tendsto (fun r ↦ hbar * ω_a r / 2) (𝓝[Set.Icc 0 1] 1) (𝓝 0) := by
      simpa [hωa_one] using ((hωa_cont.tendsto).const_mul hbar).div_const 2
    simpa only [abs_zero] using h1.abs
  have hz₀ : ∀ᶠ r in 𝓝[Set.Icc 0 1] 1,
      ((0 : ℝ) : ℂ) ∈ (caiShiftedH hbar ω_a ω g₀ C r).resolventSet := by
    filter_upwards [hωa_abs.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < hbar * ω / 2))]
      with r hr_lt
    have hge := caiOmegaTilde_ge hω.le hC g₀ r
    have hlb : (caiShiftedH hbar ω_a ω g₀ C r).HasLowerBound
        (hbar * ω / 2 - |hbar * ω_a r / 2|) :=
      (hasLowerBound_caiShiftedH hh hω hC ω_a g₀ r).mono (by nlinarith)
    exact hlb.ofReal_mem_resolventSet (isSelfAdjoint_caiShiftedH hh hω hC ω_a g₀ r) (by linarith)
  have hT₀_z₀ : ((0 : ℝ) : ℂ) ∈ (caiLimitH hbar ω g₀ C).resolventSet :=
    (hasLowerBound_caiLimitH hh hω hC g₀).ofReal_mem_resolventSet
      (isSelfAdjoint_caiLimitH hh hω hC g₀) (half_pos hc₁)
  have hS₀_sa : IsSelfAdjoint ((caiLimitH hbar ω g₀ C).resolvent ((0 : ℝ) : ℂ)) :=
    (isSelfAdjoint_caiLimitH hh hω hC g₀).isSelfAdjoint_resolvent hT₀_z₀ (Complex.ofReal_im 0)
  have hres : Tendsto (fun r : ℝ ↦ (caiShiftedH hbar ω_a ω g₀ C r).resolvent ((0 : ℝ) : ℂ))
      (𝓝[Set.Icc 0 1] 1) (𝓝 ((caiLimitH hbar ω g₀ C).resolvent ((0 : ℝ) : ℂ))) :=
    tendsto_norm_resolvent_caiShiftedH_ofReal hh hω hC g₀ hωa_cont hωa_one (by positivity)
  obtain ⟨rad, hrad, hiso⟩ := isolated_inv_neg_caiLimitH hh hω hC g₀ n
  have hdim : Module.finrank ℂ (LinearMap.ker (((((0 - E_lim)⁻¹ : ℝ) : ℂ) •
      (1 : RabiHilbert →L[ℂ] RabiHilbert) -
      (caiLimitH hbar ω g₀ C).resolvent ((0 : ℝ) : ℂ)).toLinearMap)) = 2 := by
    rw [Complex.ofReal_inv, Complex.ofReal_sub,
      finrank_eigenspace_resolvent_eq hT₀_z₀ (mt Complex.ofReal_inj.mp hE_ne)]
    exact finrank_eigenspace_caiLimitH hh hω hC g₀ n
  exact eventually_unbounded_pair_eigenvalues_of_tendsto_resolvent
    hT_sa hz₀ hS₀_sa hres hE_ne hrad hiso hdim

/-- **Energy gap increase from the `A²`-term**: for `0 < ħ, ω, g₀, C`:
1. The limiting ground-state energy `ħ ω̃(1) / 2` strictly exceeds the `C = 0` value `ħ ω / 2`.
2. Consecutive doublet spacing `E_{n+1} - E_n` equals `ħ ω̃(1)`, strictly exceeding `ħ ω`.
3. Both the ground energy and doublet spacing are strictly increasing in `C ≥ 0`. -/
theorem caiAvoidance_energy_gap_increase {hbar ω g₀ C : ℝ}
    (hh : 0 < hbar) (hω : 0 < ω) (hg₀ : 0 < g₀) (hC : 0 < C) :
    hbar * ω / 2 < hbar * caiOmegaTilde ω g₀ C 1 / 2 ∧
    (∀ n : ℕ,
      hbar * caiOmegaTilde ω g₀ C 1 * (((n + 1 : ℕ) : ℝ) + 1 / 2) -
        hbar * caiOmegaTilde ω g₀ C 1 * ((n : ℝ) + 1 / 2) =
      hbar * caiOmegaTilde ω g₀ C 1) ∧
    hbar * ω < hbar * caiOmegaTilde ω g₀ C 1 ∧
    StrictMonoOn (fun c ↦ hbar * caiOmegaTilde ω g₀ c 1 / 2) (Set.Ici 0) ∧
    StrictMonoOn (fun c ↦ hbar * caiOmegaTilde ω g₀ c 1) (Set.Ici 0) := by
  have hgap := hbar_mul_caiOmegaTilde_one_gt_of_pos hh hω hg₀ hC
  have hmono : StrictMonoOn (fun c ↦ hbar * caiOmegaTilde ω g₀ c 1) (Set.Ici 0) :=
    fun c₁ hc₁ c₂ hc₂ hlt ↦
      mul_lt_mul_of_pos_left (caiOmegaTilde_one_strictMono hω hg₀.ne' hc₁ hc₂ hlt) hh
  refine ⟨by linarith, fun n ↦ by push_cast; ring, hgap,
    fun c₁ hc₁ c₂ hc₂ hlt ↦ div_lt_div_of_pos_right (hmono hc₁ hc₂ hlt) two_pos, hmono⟩

/-! ### 4. Concrete Unconditional Non-Vacuity Witnesses (Figs. 1 & 2) -/

/-- Unconditional non-vacuity witness verifying all hypotheses simultaneously on the exact
numerical parameters from Figs. 1 and 2 (`ħ = 1`, `ω = 6.2832`, `g₀ = 6.2832`, `C = 0.3770`,
linear path `ω_a(r) = ω (1 - r)`). -/
theorem fig1_fig2_params_nonvacuous :
    (0 : ℝ) < 1 ∧ (0 : ℝ) < 6.2832 ∧ (0 : ℝ) < 0.3770 ∧
    ContinuousWithinAt (fun r : ℝ ↦ (6.2832 : ℝ) * (1 - r)) (Set.Icc 0 1) 1 ∧
    (fun r : ℝ ↦ (6.2832 : ℝ) * (1 - r)) 0 = 6.2832 ∧
    (fun r : ℝ ↦ (6.2832 : ℝ) * (1 - r)) 1 = 0 ∧
    (6.2832 : ℝ) < caiOmegaTilde 6.2832 6.2832 0.3770 1 := by
  have hcont : Continuous (fun r : ℝ ↦ (6.2832 : ℝ) * (1 - r)) := by fun_prop
  refine ⟨by norm_num, by norm_num, by norm_num, hcont.continuousWithinAt,
    by norm_num, by norm_num,
    caiOmegaTilde_one_gt_of_pos (by norm_num) (by norm_num) (by norm_num)⟩

/-- Concrete instantiation of `caiAvoidance_eigenvalue_pair_convergence` for Fig. 2a
(`ħ = 1`, `ω = 6.2832`, `g₀ = 6.2832`, `C = 0`). -/
theorem fig2a_caiAvoidance_eigenvalue_pair_convergence (n : ℕ) :
    let ω_a : ℝ → ℝ := fun r ↦ 6.2832 * (1 - r)
    let E_lim : ℝ := 1 * caiOmegaTilde 6.2832 6.2832 0 1 * ((n : ℝ) + 1 / 2)
    ∃ E₁ E₂ : ℝ → ℝ,
      (∀ᶠ r in 𝓝[Set.Icc 0 1] 1,
        (E₁ r : ℂ) ∈ (caiShiftedH 1 ω_a 6.2832 6.2832 0 r).spectrum ∧
        (E₂ r : ℂ) ∈ (caiShiftedH 1 ω_a 6.2832 6.2832 0 r).spectrum ∧
        (if E₁ r = E₂ r then
          Module.finrank ℂ (LinearMap.ker ((E₁ r : ℂ) •
            (caiShiftedH 1 ω_a 6.2832 6.2832 0 r).domain.subtype -
            (caiShiftedH 1 ω_a 6.2832 6.2832 0 r).toFun)) = 2
        else
          Module.finrank ℂ (LinearMap.ker ((E₁ r : ℂ) •
            (caiShiftedH 1 ω_a 6.2832 6.2832 0 r).domain.subtype -
            (caiShiftedH 1 ω_a 6.2832 6.2832 0 r).toFun)) = 1 ∧
          Module.finrank ℂ (LinearMap.ker ((E₂ r : ℂ) •
            (caiShiftedH 1 ω_a 6.2832 6.2832 0 r).domain.subtype -
            (caiShiftedH 1 ω_a 6.2832 6.2832 0 r).toFun)) = 1)) ∧
      (∃ δ > 0, ∀ᶠ r in 𝓝[Set.Icc 0 1] 1,
        Metric.ball (E_lim : ℂ) δ ∩ (caiShiftedH 1 ω_a 6.2832 6.2832 0 r).spectrum =
          {(E₁ r : ℂ), (E₂ r : ℂ)}) ∧
      Tendsto E₁ (𝓝[Set.Icc 0 1] 1) (𝓝 E_lim) ∧
      Tendsto E₂ (𝓝[Set.Icc 0 1] 1) (𝓝 E_lim) :=
  caiAvoidance_eigenvalue_pair_convergence (by norm_num) (by norm_num) le_rfl 6.2832
    (by fun_prop) (by norm_num) n

/-- Concrete instantiation of `caiAvoidance_eigenvalue_pair_convergence` for Fig. 2b
(`ħ = 1`, `ω = 6.2832`, `g₀ = 6.2832`, `C = 0.3770`). -/
theorem fig2b_caiAvoidance_eigenvalue_pair_convergence (n : ℕ) :
    let ω_a : ℝ → ℝ := fun r ↦ 6.2832 * (1 - r)
    let E_lim : ℝ := 1 * caiOmegaTilde 6.2832 6.2832 0.3770 1 * ((n : ℝ) + 1 / 2)
    ∃ E₁ E₂ : ℝ → ℝ,
      (∀ᶠ r in 𝓝[Set.Icc 0 1] 1,
        (E₁ r : ℂ) ∈ (caiShiftedH 1 ω_a 6.2832 6.2832 0.3770 r).spectrum ∧
        (E₂ r : ℂ) ∈ (caiShiftedH 1 ω_a 6.2832 6.2832 0.3770 r).spectrum ∧
        (if E₁ r = E₂ r then
          Module.finrank ℂ (LinearMap.ker ((E₁ r : ℂ) •
            (caiShiftedH 1 ω_a 6.2832 6.2832 0.3770 r).domain.subtype -
            (caiShiftedH 1 ω_a 6.2832 6.2832 0.3770 r).toFun)) = 2
        else
          Module.finrank ℂ (LinearMap.ker ((E₁ r : ℂ) •
            (caiShiftedH 1 ω_a 6.2832 6.2832 0.3770 r).domain.subtype -
            (caiShiftedH 1 ω_a 6.2832 6.2832 0.3770 r).toFun)) = 1 ∧
          Module.finrank ℂ (LinearMap.ker ((E₂ r : ℂ) •
            (caiShiftedH 1 ω_a 6.2832 6.2832 0.3770 r).domain.subtype -
            (caiShiftedH 1 ω_a 6.2832 6.2832 0.3770 r).toFun)) = 1)) ∧
      (∃ δ > 0, ∀ᶠ r in 𝓝[Set.Icc 0 1] 1,
        Metric.ball (E_lim : ℂ) δ ∩ (caiShiftedH 1 ω_a 6.2832 6.2832 0.3770 r).spectrum =
          {(E₁ r : ℂ), (E₂ r : ℂ)}) ∧
      Tendsto E₁ (𝓝[Set.Icc 0 1] 1) (𝓝 E_lim) ∧
      Tendsto E₂ (𝓝[Set.Icc 0 1] 1) (𝓝 E_lim) :=
  caiAvoidance_eigenvalue_pair_convergence (by norm_num) (by norm_num) (by norm_num) 6.2832
    (by fun_prop) (by norm_num) n

/-- Concrete instantiation of unbroken `N = 2` SUSY ground state at `r = 0` for Fig. 2
(`ħ = 1`, `ω = 6.2832`). -/
theorem fig2_rabiModelH_free_ground_zero_simple :
    (0 : ℂ) ∈ (rabiModelH 1 6.2832 0 0).spectrum ∧
    Module.finrank ℂ (LinearMap.ker ((0 : ℂ) • (rabiModelH 1 6.2832 0 0).domain.subtype -
      (rabiModelH 1 6.2832 0 0).toFun)) = 1 :=
  rabiModelH_free_ground_zero_simple (by norm_num) (by norm_num)

end Papers.arxiv_2209_04546

end
