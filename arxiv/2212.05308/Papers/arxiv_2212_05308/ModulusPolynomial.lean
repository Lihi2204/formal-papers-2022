/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fritz Colonius, Alexandre Santana, Juliana
   Setti, "Controllability of periodic linear systems, the Poincare sphere, and quasi-affine
   systems", arXiv:2212.05308, https://arxiv.org/abs/2212.05308, DOI:
   https://doi.org/10.1007/s00498-023-00369-y. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import TauCeti.LinearAlgebra.Complex.Conjugation

import PaperLib.LinearAlgebra.Eigenspace.BaseChange
import PaperLib.LinearAlgebra.Eigenspace.Transport
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Real Polynomial Modulus Factorization and Real Generalized Eigenspaces

Develops the polynomial and complexification prerequisites for real modulus-spectral splittings:

1. **Modulus factorization of real polynomials**:
   all complex roots of an irreducible real polynomial share the same modulus
   (`irreducible_norm_eq_of_aeval_eq_zero`), so any nonzero `p : ℝ[X]` factors into coprime real
   polynomials separating any modulus predicate `S : ℝ → Prop`
   (`exists_isCoprime_mul_eq_of_norm`) and into stable (`‖z‖ < 1`), center (`‖z‖ = 1`), and
   unstable (`1 < ‖z‖`) factors (`exists_trichotomy_mul_eq_of_ne_zero`), over the finite modulus
   spectrum `moduliSet p`.
2. **Real generalized eigenspaces (`realGenEigenspace`)**:
   the real-part projection `realGenEigenspace f μ k` of `genEigenspace (f.baseChange ℂ) μ k`,
   its complexification `(realGenEigenspace f μ k).baseChange ℂ = genEigenspace ... μ k ⊔ ...`,
   conjugation invariance, monotonicity in `k : ℕ∞`, finite-dimensional stabilization, and real
   specialization `realGenEigenspace_ofReal`.

## Main declarations

- `Papers.arxiv_2212_05308.irreducible_norm_eq_of_aeval_eq_zero`,
  `Papers.arxiv_2212_05308.exists_isCoprime_mul_eq_of_norm`,
  `Papers.arxiv_2212_05308.moduliSet`, `Papers.arxiv_2212_05308.moduliSet_def`,
  `Papers.arxiv_2212_05308.mem_moduliSet`,
  `Papers.arxiv_2212_05308.pos_of_mem_moduliSet_of_eval_zero_ne_zero`,
  `Papers.arxiv_2212_05308.exists_trichotomy_mul_eq_of_ne_zero`
- `Papers.arxiv_2212_05308.realGenEigenspace`,
  `Papers.arxiv_2212_05308.realGenEigenspace_def`,
  `Papers.arxiv_2212_05308.mem_realGenEigenspace_iff_exists_realPart`,
  `Papers.arxiv_2212_05308.realGenEigenspace_conj_scalar`,
  `Papers.arxiv_2212_05308.realGenEigenspace_monotone`,
  `Papers.arxiv_2212_05308.realGenEigenspace_eq_top_nat`,
  `Papers.arxiv_2212_05308.realPart_mem_realGenEigenspace`,
  `Papers.arxiv_2212_05308.imaginaryPart_mem_realGenEigenspace`,
  `Papers.arxiv_2212_05308.mem_realGenEigenspace_iff_one_tmul_mem`,
  `Papers.arxiv_2212_05308.baseChange_realGenEigenspace`,
  `Papers.arxiv_2212_05308.realGenEigenspace_ofReal`,
  `Papers.arxiv_2212_05308.mapsTo_realGenEigenspace`,
  `Papers.arxiv_2212_05308.realGenEigenspace_conj`

## Source correspondence

- `main.tex` (`arXiv:2212.05308v1`):
  - Section 4 (`lines 823–838`): `realGenEigenspace`, `realGenEigenspace_monotone`,
    `realPart_mem_realGenEigenspace`, `imaginaryPart_mem_realGenEigenspace`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_05308

open Module Polynomial Module.End
open scoped TensorProduct

/-! ### Real polynomial factorization by complex-root modulus -/

section PolynomialModulus

/-- All complex roots of an irreducible real polynomial have the same modulus. -/
theorem irreducible_norm_eq_of_aeval_eq_zero {p : ℝ[X]} (hp : Irreducible p)
    {z w : ℂ} (hz : aeval z p = 0) (hw : aeval w p = 0) : ‖z‖ = ‖w‖ := by
  have hdvd {q : ℝ[X]} (hq : ¬IsUnit q) (hqp : q ∣ p) : aeval w q = 0 := by
    obtain ⟨r, rfl⟩ := hqp
    have hr : IsUnit r := (hp.isUnit_or_isUnit rfl).resolve_left hq
    rw [map_mul] at hw
    exact (mul_eq_zero.mp hw).resolve_right ((hr.map (aeval w)).ne_zero)
  by_cases him : z.im = 0
  · have hzr : z = (z.re : ℂ) := Complex.ext rfl (by simp [him])
    have hXdvd : X - C z.re ∣ p := by
      rw [dvd_iff_isRoot, IsRoot, ← Complex.ofReal_eq_zero, ← Complex.coe_algebraMap,
        ← aeval_algebraMap_apply_eq_algebraMap_eval, Complex.coe_algebraMap, ← hzr, hz]
    have hw0 := hdvd (not_isUnit_X_sub_C _) hXdvd
    rw [map_sub, aeval_X, aeval_C, Complex.coe_algebraMap, sub_eq_zero] at hw0
    rw [hw0, ← hzr]
  · have hQ (u : ℂ) : aeval u (X ^ 2 - C (2 * z.re) * X + C (‖z‖ ^ 2) : ℝ[X]) =
        (u - z) * (u - (starRingEnd ℂ) z) := by
      simp only [map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C, Complex.coe_algebraMap,
        Complex.ofReal_ofNat]
      have h2 : ((2 * z.re : ℝ) : ℂ) = 2 * z.re := by push_cast; rfl
      linear_combination u * Complex.add_conj z - Complex.mul_conj' z + u * h2
    have hunit : ¬IsUnit (X ^ 2 - C (2 * z.re) * X + C (‖z‖ ^ 2) : ℝ[X]) := fun hu ↦
      (hu.map (aeval z)).ne_zero (by rw [hQ, sub_self, zero_mul])
    have hw0 := hdvd hunit (quadratic_dvd_of_aeval_eq_zero_im_ne_zero p hz him)
    rcases mul_eq_zero.mp ((hQ w).symm.trans hw0) with h | h
    · rw [sub_eq_zero.mp h]
    · rw [sub_eq_zero.mp h, Complex.norm_conj]

/-- Any nonzero real polynomial splits into two coprime real factors whose complex roots have
moduli satisfying `S` and `¬ S`, respectively. -/
theorem exists_isCoprime_mul_eq_of_norm {p : ℝ[X]} (hp : p ≠ 0) (S : ℝ → Prop) :
    ∃ pS pC : ℝ[X], IsCoprime pS pC ∧ pS * pC = p ∧
      (∀ z : ℂ, aeval z pS = 0 → S ‖z‖) ∧
      (∀ z : ℂ, aeval z pC = 0 → ¬ S ‖z‖) := by
  classical
  let P : ℝ[X] → Prop := fun q ↦ ∀ z : ℂ, aeval z q = 0 → S ‖z‖
  let F := UniqueFactorizationMonoid.normalizedFactors p
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.prod_normalizedFactors hp
  have hroot (s : Multiset ℝ[X]) (z : ℂ) (h : aeval z s.prod = 0) : ∃ q ∈ s, aeval z q = 0 := by
    rw [map_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.mem_map] at h
    exact h
  have hS (z : ℂ) (h : aeval z ((F.filter P).prod * (u : ℝ[X])) = 0) : S ‖z‖ := by
    rw [map_mul] at h
    obtain ⟨q, hq, hqz⟩ :=
      hroot _ z ((mul_eq_zero.mp h).resolve_right (u.isUnit.map (aeval z)).ne_zero)
    exact (Multiset.mem_filter.mp hq).2 z hqz
  have hC (z : ℂ) (h : aeval z (F.filter (¬P ·)).prod = 0) : ¬ S ‖z‖ := by
    obtain ⟨q, hq, hqz⟩ := hroot _ z h
    obtain ⟨hqF, hqP⟩ := Multiset.mem_filter.mp hq
    obtain ⟨w, hw, hwS⟩ : ∃ w : ℂ, aeval w q = 0 ∧ ¬ S ‖w‖ := by
      simpa [P] using hqP
    have hzw := irreducible_norm_eq_of_aeval_eq_zero
      (UniqueFactorizationMonoid.irreducible_of_normalized_factor q hqF) hqz hw
    exact hzw ▸ hwS
  refine ⟨(F.filter P).prod * (u : ℝ[X]), (F.filter (¬P ·)).prod, ?_, ?_, hS, hC⟩
  · refine (isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℝ ℂ _ _).2 fun z ↦ ?_
    by_cases hz : aeval z ((F.filter P).prod * (u : ℝ[X])) = 0
    · exact .inr fun hz' ↦ hC z hz' (hS z hz)
    · exact .inl hz
  · rw [mul_right_comm, Multiset.prod_filter_mul_prod_filter_not, hu]

/-- The finite set of complex-root moduli of a real polynomial `p : ℝ[X]`. -/
noncomputable def moduliSet (p : ℝ[X]) : Finset ℝ :=
  ((p.map (algebraMap ℝ ℂ)).roots.toFinset).image norm

/-- Definitional unfolding of `moduliSet`. -/
theorem moduliSet_def (p : ℝ[X]) :
    moduliSet p = ((p.map (algebraMap ℝ ℂ)).roots.toFinset).image norm := by rfl

/-- For a nonzero real polynomial `p`, `r ∈ moduliSet p` if and only if `p` has a complex root of
modulus `r`. -/
@[simp, grind =]
theorem mem_moduliSet {p : ℝ[X]} (hp : p ≠ 0) {r : ℝ} :
    r ∈ moduliSet p ↔ ∃ z : ℂ, aeval z p = 0 ∧ ‖z‖ = r := by
  have hpC : p.map (algebraMap ℝ ℂ) ≠ 0 := Polynomial.map_ne_zero hp
  simp only [moduliSet_def, Finset.mem_image, Multiset.mem_toFinset, mem_roots hpC, IsRoot.def,
    eval_map_algebraMap]

/-- If `p.eval 0 ≠ 0`, then every modulus in `moduliSet p` is strictly positive. -/
theorem pos_of_mem_moduliSet_of_eval_zero_ne_zero {p : ℝ[X]} (hp0 : p.eval 0 ≠ 0)
    {r : ℝ} (hr : r ∈ moduliSet p) : 0 < r := by
  have hp : p ≠ 0 := fun h ↦ hp0 (by simp [h])
  obtain ⟨z, hz, rfl⟩ := (mem_moduliSet hp).mp hr
  rw [norm_pos_iff]
  rintro rfl
  rw [aeval_def, eval₂_at_zero, Complex.coe_algebraMap, Complex.ofReal_eq_zero,
    coeff_zero_eq_eval_zero] at hz
  exact hp0 hz

/-- Every nonzero real polynomial splits into three pairwise coprime real factors whose complex
roots have moduli `< 1`, `= 1`, and `> 1`, respectively. -/
theorem exists_trichotomy_mul_eq_of_ne_zero {p : ℝ[X]} (hp : p ≠ 0) :
    ∃ pNeg pZero pPos : ℝ[X],
      IsCoprime pNeg (pZero * pPos) ∧ IsCoprime pZero pPos ∧
      pNeg * pZero * pPos = p ∧
      (∀ z : ℂ, aeval z pNeg = 0 → ‖z‖ < 1) ∧
      (∀ z : ℂ, aeval z pZero = 0 → ‖z‖ = 1) ∧
      (∀ z : ℂ, aeval z pPos = 0 → 1 < ‖z‖) := by
  obtain ⟨pNeg, pGe, hcop1, hmul1, hNeg, hGe⟩ := exists_isCoprime_mul_eq_of_norm hp (· < 1)
  have hpGe : pGe ≠ 0 := fun h0 ↦ hp (by rw [← hmul1, h0, mul_zero])
  obtain ⟨pZero, pPos, hcop2, hmul2, hZero, hPos⟩ := exists_isCoprime_mul_eq_of_norm hpGe (· = 1)
  refine ⟨pNeg, pZero, pPos, hmul2 ▸ hcop1, hcop2, ?_, hNeg, hZero, fun z hz ↦ ?_⟩
  · rw [mul_assoc, hmul2, hmul1]
  · have h1 : ¬ ‖z‖ < 1 := hGe z (by rw [← hmul2, map_mul, hz, mul_zero])
    exact lt_of_le_of_ne (not_lt.mp h1) (Ne.symm (hPos z hz))

end PolynomialModulus

/-! ### Real generalized eigenspaces -/

section RealGenEigenspace

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The real generalized eigenspace `J_k^{\mathbb{R}}(\mu) = \mathrm{Re}(J_k(\mu))` of a real
linear endomorphism `f` at a complex scalar `μ` and index `k : ℕ∞`, defined as the image under
`TauCeti.realPart E` of `genEigenspace (f.baseChange ℂ) μ k`. -/
noncomputable def realGenEigenspace (f : End ℝ E) (μ : ℂ) (k : ℕ∞) : Submodule ℝ E :=
  ((genEigenspace (f.baseChange ℂ) μ k).restrictScalars ℝ).map (TauCeti.realPart E)

/-- Definitional unfolding of `realGenEigenspace`. -/
theorem realGenEigenspace_def (f : End ℝ E) (μ : ℂ) (k : ℕ∞) :
    realGenEigenspace f μ k =
      ((genEigenspace (f.baseChange ℂ) μ k).restrictScalars ℝ).map (TauCeti.realPart E) := by rfl

/-- Membership in `realGenEigenspace f μ k` as being the real part of a complex generalized
eigenvector. -/
theorem mem_realGenEigenspace_iff_exists_realPart {f : End ℝ E} {μ : ℂ} {k : ℕ∞} {x : E} :
    x ∈ realGenEigenspace f μ k ↔
      ∃ z ∈ genEigenspace (f.baseChange ℂ) μ k, TauCeti.realPart E z = x := by
  rw [realGenEigenspace_def]
  exact Submodule.mem_map

private lemma tmulConj_sub_smul_pow (f : End ℝ E) (μ : ℂ) (m : ℕ) (z : ℂ ⊗[ℝ] E) :
    TauCeti.tmulConj E (((f.baseChange ℂ - μ • (1 : End ℂ (ℂ ⊗[ℝ] E))) ^ m) z) =
      ((f.baseChange ℂ - star μ • (1 : End ℂ (ℂ ⊗[ℝ] E))) ^ m) (TauCeti.tmulConj E z) := by
  induction m generalizing z with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp]
    have h1 (w : ℂ ⊗[ℝ] E) :
        TauCeti.tmulConj E ((f.baseChange ℂ - μ • (1 : End ℂ (ℂ ⊗[ℝ] E))) w) =
          (f.baseChange ℂ - star μ • (1 : End ℂ (ℂ ⊗[ℝ] E))) (TauCeti.tmulConj E w) := by
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, map_sub,
        TauCeti.tmulConj_baseChange, map_smulₛₗ, starRingEnd_apply]
    rw [h1, ih]

private lemma tmulConj_mem_genEigenspace {f : End ℝ E} {μ : ℂ} {k : ℕ∞} {z : ℂ ⊗[ℝ] E}
    (hz : z ∈ genEigenspace (f.baseChange ℂ) μ k) :
    TauCeti.tmulConj E z ∈ genEigenspace (f.baseChange ℂ) (star μ) k := by
  simp only [mem_genEigenspace, LinearMap.mem_ker] at hz ⊢
  rcases hz with ⟨m, hm, hzm⟩
  exact ⟨m, hm, by rw [← tmulConj_sub_smul_pow, hzm, map_zero]⟩

/-- Conjugating the complex scalar leaves `realGenEigenspace` unchanged. -/
@[simp]
theorem realGenEigenspace_conj_scalar (f : End ℝ E) (μ : ℂ) (k : ℕ∞) :
    realGenEigenspace f (starRingEnd ℂ μ) k = realGenEigenspace f μ k := by
  ext x
  simp only [mem_realGenEigenspace_iff_exists_realPart, ← RCLike.star_def]
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨TauCeti.tmulConj E z, ?_, TauCeti.realPart_tmulConj z⟩
    simpa only [star_star] using tmulConj_mem_genEigenspace hz
  · rintro ⟨z, hz, rfl⟩
    exact ⟨TauCeti.tmulConj E z, tmulConj_mem_genEigenspace hz, TauCeti.realPart_tmulConj z⟩

/-- `realGenEigenspace f μ` is monotone in the index `k : ℕ∞`. -/
theorem realGenEigenspace_monotone (f : End ℝ E) (μ : ℂ) : Monotone (realGenEigenspace f μ) := by
  intro k l hkl
  rw [realGenEigenspace_def, realGenEigenspace_def]
  exact Submodule.map_mono ((genEigenspace (f.baseChange ℂ) μ).monotone hkl)

/-- In finite dimension `d = finrank ℝ E`, `realGenEigenspace f μ` stabilizes at `k = d`. -/
theorem realGenEigenspace_eq_top_nat [FiniteDimensional ℝ E] (f : End ℝ E) (μ : ℂ) :
    realGenEigenspace f μ (Module.finrank ℝ E) = realGenEigenspace f μ ⊤ := by
  rw [realGenEigenspace_def, realGenEigenspace_def]
  have hfin : Module.finrank ℂ (ℂ ⊗[ℝ] E) = Module.finrank ℝ E := Module.finrank_baseChange
  rw [← hfin, ← maxGenEigenspace_eq_genEigenspace_finrank]

/-- If `z ∈ genEigenspace (f.baseChange ℂ) μ k`, then its real part belongs to
`realGenEigenspace f μ k`. -/
theorem realPart_mem_realGenEigenspace {f : End ℝ E} {μ : ℂ} {k : ℕ∞} {z : ℂ ⊗[ℝ] E}
    (hz : z ∈ genEigenspace (f.baseChange ℂ) μ k) :
    TauCeti.realPart E z ∈ realGenEigenspace f μ k :=
  mem_realGenEigenspace_iff_exists_realPart.mpr ⟨z, hz, rfl⟩

/-- If `z ∈ genEigenspace (f.baseChange ℂ) μ k`, then its imaginary part belongs to
`realGenEigenspace f μ k`. -/
theorem imaginaryPart_mem_realGenEigenspace {f : End ℝ E} {μ : ℂ} {k : ℕ∞} {z : ℂ ⊗[ℝ] E}
    (hz : z ∈ genEigenspace (f.baseChange ℂ) μ k) :
    TauCeti.imaginaryPart E z ∈ realGenEigenspace f μ k := by
  refine mem_realGenEigenspace_iff_exists_realPart.mpr
    ⟨(-Complex.I) • z, (genEigenspace (f.baseChange ℂ) μ k).smul_mem (-Complex.I) hz, ?_⟩
  rw [TauCeti.realPart_smul]
  simp

/-- `x ∈ realGenEigenspace f μ k` if and only if `1 ⊗ₜ x` lies in the sum of the complex
generalized eigenspaces at `μ` and `star μ`. -/
theorem mem_realGenEigenspace_iff_one_tmul_mem (f : End ℝ E) (μ : ℂ) (k : ℕ∞) (x : E) :
    x ∈ realGenEigenspace f μ k ↔
      (1 : ℂ) ⊗ₜ[ℝ] x ∈
        genEigenspace (f.baseChange ℂ) μ k ⊔ genEigenspace (f.baseChange ℂ) (star μ) k := by
  constructor
  · intro hx
    obtain ⟨z, hz, rfl⟩ := mem_realGenEigenspace_iff_exists_realPart.mp hx
    have hsum : (1 : ℂ) ⊗ₜ[ℝ] TauCeti.realPart E z =
        (2⁻¹ : ℂ) • (z + TauCeti.tmulConj E z) := by
      have hadd : z + TauCeti.tmulConj E z =
          (2 : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] TauCeti.realPart E z) := by
        calc z + TauCeti.tmulConj E z
            = ((1 : ℂ) ⊗ₜ[ℝ] TauCeti.realPart E z +
                Complex.I ⊗ₜ[ℝ] TauCeti.imaginaryPart E z) +
              ((1 : ℂ) ⊗ₜ[ℝ] TauCeti.realPart E z -
                Complex.I ⊗ₜ[ℝ] TauCeti.imaginaryPart E z) := by
              nth_rewrite 1 [← TauCeti.one_tmul_realPart_add_I_tmul_imaginaryPart E z]
              rw [TauCeti.tmulConj_eq_one_tmul_sub_I_tmul z]
          _ = (1 : ℂ) ⊗ₜ[ℝ] TauCeti.realPart E z + (1 : ℂ) ⊗ₜ[ℝ] TauCeti.realPart E z := by
              abel
          _ = (2 : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] TauCeti.realPart E z) := (two_smul ℂ _).symm
      rw [hadd, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
    rw [hsum]
    exact Submodule.smul_mem _ _ (Submodule.add_mem_sup hz (tmulConj_mem_genEigenspace hz))
  · intro hx
    obtain ⟨z₁, hz₁, z₂, hz₂, hsum⟩ := Submodule.mem_sup.mp hx
    have hre := congrArg (TauCeti.realPart E) hsum
    rw [map_add, TauCeti.realPart_one_tmul] at hre
    rw [← hre]
    refine Submodule.add_mem _ (realPart_mem_realGenEigenspace hz₁) ?_
    rw [← realGenEigenspace_conj_scalar f μ k]
    exact realPart_mem_realGenEigenspace hz₂

/-- Scalar extension of `realGenEigenspace f μ k` to `ℂ` equals the sum of the complex generalized
eigenspaces at `μ` and `star μ`. -/
theorem baseChange_realGenEigenspace (f : End ℝ E) (μ : ℂ) (k : ℕ∞) :
    (realGenEigenspace f μ k).baseChange ℂ =
      genEigenspace (f.baseChange ℂ) μ k ⊔ genEigenspace (f.baseChange ℂ) (star μ) k := by
  refine le_antisymm ?_ ?_
  · rw [Submodule.baseChange_le_iff_le_comap]
    intro x hx
    exact (mem_realGenEigenspace_iff_one_tmul_mem f μ k x).mp hx
  · refine sup_le (fun z hz ↦ ?_) (fun z hz ↦ ?_)
    · rw [← TauCeti.one_tmul_realPart_add_I_tmul_imaginaryPart E z]
      exact Submodule.add_mem _
        (Submodule.tmul_mem_baseChange_of_mem 1 (realPart_mem_realGenEigenspace hz))
        (Submodule.tmul_mem_baseChange_of_mem Complex.I (imaginaryPart_mem_realGenEigenspace hz))
    · rw [← TauCeti.one_tmul_realPart_add_I_tmul_imaginaryPart E z,
        ← realGenEigenspace_conj_scalar f μ k]
      exact Submodule.add_mem _
        (Submodule.tmul_mem_baseChange_of_mem 1 (realPart_mem_realGenEigenspace hz))
        (Submodule.tmul_mem_baseChange_of_mem Complex.I (imaginaryPart_mem_realGenEigenspace hz))

/-- At a real scalar `r : ℝ`, `realGenEigenspace f (r : ℂ) k` coincides with `f.genEigenspace r k`.
-/
theorem realGenEigenspace_ofReal (f : End ℝ E) (r : ℝ) (k : ℕ∞) :
    realGenEigenspace f (r : ℂ) k = f.genEigenspace r k := by
  apply (Submodule.baseChange_inj (R := ℝ) (A := ℂ)).mp
  rw [baseChange_realGenEigenspace, show star (r : ℂ) = (r : ℂ) by simp, sup_idem,
    ← genEigenspace_baseChange_of_flat]
  rfl

/-- `realGenEigenspace f μ k` is `f`-invariant. -/
theorem mapsTo_realGenEigenspace (f : End ℝ E) (μ : ℂ) (k : ℕ∞) :
    Set.MapsTo f (realGenEigenspace f μ k) (realGenEigenspace f μ k) := by
  intro x hx
  obtain ⟨z, hz, rfl⟩ := mem_realGenEigenspace_iff_exists_realPart.mp hx
  rw [← TauCeti.realPart_baseChange]
  exact realPart_mem_realGenEigenspace
    (Module.End.mapsTo_genEigenspace_of_comm (Commute.refl _) μ k hz)

/-- Conjugating a real endomorphism `f` by `e : E ≃ₗ[ℝ] E'` maps `realGenEigenspace f μ k` onto
`realGenEigenspace (e.conj f) μ k`. -/
theorem realGenEigenspace_conj {E' : Type*} [AddCommGroup E'] [Module ℝ E']
    (e : E ≃ₗ[ℝ] E') (f : End ℝ E) (μ : ℂ) (k : ℕ∞) :
    realGenEigenspace (e.conj f) μ k = (realGenEigenspace f μ k).map (e : E →ₗ[ℝ] E') := by
  let eℂ : (ℂ ⊗[ℝ] E) ≃ₗ[ℂ] (ℂ ⊗[ℝ] E') :=
    TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl ℂ ℂ) e
  have heℂ : (eℂ : (ℂ ⊗[ℝ] E) →ₗ[ℂ] (ℂ ⊗[ℝ] E')) = (e : E →ₗ[ℝ] E').baseChange ℂ := by
    apply LinearMap.ext
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul c v => simp [eℂ]
    | add x y hx hy => simp [map_add, hx, hy]
  have hconj : (e.conj f).baseChange ℂ = eℂ.conj (f.baseChange ℂ) := by
    apply LinearMap.ext
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul c v => simp [eℂ, LinearEquiv.conj_apply]
    | add x y hx hy => simp [map_add, hx, hy]
  have hre (z : ℂ ⊗[ℝ] E) : TauCeti.realPart E' (eℂ z) = e (TauCeti.realPart E z) := by
    rw [show eℂ z = (e : E →ₗ[ℝ] E').baseChange ℂ z from congrArg (· z) heℂ,
      TauCeti.realPart_baseChange]
    rfl
  ext y
  rw [Submodule.mem_map]
  constructor
  · intro hy
    obtain ⟨w, hw, rfl⟩ := mem_realGenEigenspace_iff_exists_realPart.mp hy
    rw [hconj, genEigenspace_conj, Submodule.mem_map] at hw
    obtain ⟨z, hz, rfl⟩ := hw
    exact ⟨TauCeti.realPart E z, realPart_mem_realGenEigenspace hz, (hre z).symm⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨z, hz, rfl⟩ := mem_realGenEigenspace_iff_exists_realPart.mp hx
    refine mem_realGenEigenspace_iff_exists_realPart.mpr ⟨eℂ z, ?_, hre z⟩
    rw [hconj, genEigenspace_conj]
    exact Submodule.mem_map_of_mem hz

end RealGenEigenspace

end Papers.arxiv_2212_05308
