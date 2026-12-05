module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Kariane Calta and Lauren L. Rose, "Determinantal Conditions for Modules of Generalized Splines",
   arXiv:2208.13062 (v1), https://arxiv.org/abs/2208.13062 (DOI: 10.1142/s0219498824502360).
   Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2208_13062.NoFlowUpBasis

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Division

/-!
# Polynomial Spline Examples on the 3-Cycle and Intended-Domain Witnesses

Formalization of Proposition 5.2 and Example 5.3 of Kariane Calta and Lauren L. Rose,
*Determinantal Conditions for Modules of Generalized Splines* (arXiv:2208.13062), together with
concrete intended-domain joint non-vacuity witnesses:

1. **Free spline module over $k[x, y]$ without a flow-up class basis (Proposition 5.2)**:
   - `Papers.arxiv_2208_13062.prop52Label`, `Papers.arxiv_2208_13062.prop52BasisFamily`,
     `Papers.arxiv_2208_13062.isBasisFamily_prop52BasisFamily`,
     `Papers.arxiv_2208_13062.moduleFree_prop52`,
     `Papers.arxiv_2208_13062.not_hasFlowUpBasis_prop52`,
     `Papers.arxiv_2208_13062.prop5_2_free_and_not_hasFlowUpBasis`: over $k[x, y]$ with
     $\mathrm{char}(k) \ne 2$, the spline module on $C_3$ with labels $(x^2, y^2, (x + y)^2)$ has
     an explicit 3-element basis of determinant $2 x^2 y^2 (x + y)^2$ (hence is free), while
     admitting no flow-up class basis.
2. **Explicit flow-up class basis over $k[x, y]$ (Example 5.3)**:
   - `Papers.arxiv_2208_13062.example53Label`, `Papers.arxiv_2208_13062.example53BasisFamily`,
     `Papers.arxiv_2208_13062.example53BasisFamily_def`,
     `Papers.arxiv_2208_13062.familyDet_example53BasisFamily`,
     `Papers.arxiv_2208_13062.example5_3_isFlowUpBasis`,
     `Papers.arxiv_2208_13062.example5_3_hasFlowUpBasis`: the explicit flow-up class basis
     $\{(1, 1, 1), (0, x, x + y), (0, 0, y(x + y))\}$ on $(C_3, (x, y, x + y))$ over $k[x, y]$.
3. **Intended-domain joint non-vacuity witnesses**:
   - `Papers.arxiv_2208_13062.witness_pid_int_cycleThree`,
     `Papers.arxiv_2208_13062.witness_gcd_rat_mvPolynomial_cycleThree`,
     `Papers.arxiv_2208_13062.witness_thm4_14_gcd_cycleThree`.

## Main declarations

* `Papers.arxiv_2208_13062.prop52Label`, `Papers.arxiv_2208_13062.prop52BasisFamily`,
  `Papers.arxiv_2208_13062.isBasisFamily_prop52BasisFamily`,
  `Papers.arxiv_2208_13062.prop5_2_free_and_not_hasFlowUpBasis`: Proposition 5.2 with explicit
  basis.
* `Papers.arxiv_2208_13062.example53Label`, `Papers.arxiv_2208_13062.example53BasisFamily`,
  `Papers.arxiv_2208_13062.example53BasisFamily_def`,
  `Papers.arxiv_2208_13062.familyDet_example53BasisFamily`,
  `Papers.arxiv_2208_13062.example5_3_isFlowUpBasis`,
  `Papers.arxiv_2208_13062.example5_3_hasFlowUpBasis`: Example 5.3 over $k[x, y]$.
* `Papers.arxiv_2208_13062.witness_pid_int_cycleThree`,
  `Papers.arxiv_2208_13062.witness_gcd_rat_mvPolynomial_cycleThree`,
  `Papers.arxiv_2208_13062.witness_thm4_14_gcd_cycleThree`: concrete intended-domain
  witnesses.

## Source correspondence

* Section 4 (`main.tex`, Theorem 4.14): concrete intended-domain
  joint witness `witness_thm4_14_gcd_cycleThree` over $\mathbb{Q}[x, y]$ using Example 5.3.
* Section 5 (Spline Modules with no Flow-up Class Bases,
  `main.tex`, lines 746–772):
  - Proposition 5.2 (`main.tex`, line 753): `prop52Label`, `prop52BasisFamily`,
    `isBasisFamily_prop52BasisFamily`, `moduleFree_prop52`, `not_hasFlowUpBasis_prop52`,
    `prop5_2_free_and_not_hasFlowUpBasis`.
  - Example 5.3 (`main.tex`, line 769): `example53Label`, `example53BasisFamily`,
    `example53BasisFamily_def`, `familyDet_example53BasisFamily`, `example5_3_isFlowUpBasis`,
    `example5_3_hasFlowUpBasis`, `witness_thm4_14_gcd_cycleThree`.
-/

@[expose] public section

namespace Papers.arxiv_2208_13062

/-! ### 1. Polynomial spline modules on the 3-cycle over $k[x, y]$ -/

section PolynomialExamples

private theorem mvPolynomial_fin2_two_ne_zero {k : Type*} [Field k] (hchar : ringChar k ≠ 2) :
    (2 : k) ≠ 0 := by
  intro h2
  have hdiv : ringChar k ∣ 2 := (ringChar.spec k 2).mp (by simpa using h2)
  rcases CharP.char_is_prime_or_zero k (ringChar k) with hp | hz
  · have hle : ringChar k ≤ 2 := Nat.le_of_dvd (by decide) hdiv
    have hge : 2 ≤ ringChar k := hp.two_le
    exact hchar (le_antisymm hle hge)
  · rw [hz, zero_dvd_iff] at hdiv
    exact absurd hdiv (by decide)

/-- Helper: in `MvPolynomial (Fin 2) k` over a field $k$, $X_0$, $X_1$, and $X_0 + X_1$ are all
nonzero. -/
private theorem X0_X1_add_ne_zero {k : Type*} [Field k] :
    (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) k) ≠ 0 ∧
      (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) k) ≠ 0 ∧
      (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X 1 : MvPolynomial (Fin 2) k) ≠ 0 := by
  refine ⟨MvPolynomial.X_ne_zero 0, MvPolynomial.X_ne_zero 1, ?_⟩
  intro h0
  have h := congrArg (MvPolynomial.eval ![(1 : k), 0]) h0
  simp at h

/-- Helper: in `MvPolynomial (Fin 2) k` over a field $k$, the variables $X_0$, $X_1$, and
$X_0 + X_1$ are pairwise relatively prime. -/
private theorem isRelPrime_X0_X1_add {k : Type*} [Field k] :
    IsRelPrime (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) k) (MvPolynomial.X 1) ∧
      IsRelPrime (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) k)
        (MvPolynomial.X 0 + MvPolynomial.X 1) ∧
      IsRelPrime (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X 1 : MvPolynomial (Fin 2) k)
        (MvPolynomial.X 0) := by
  have hp0 : Prime (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) k) := MvPolynomial.prime_X
  have h0_ndvd_1 : ¬ (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) k) ∣ MvPolynomial.X 1 := by
    rintro ⟨q, hq⟩
    have h := congrArg (MvPolynomial.eval ![0, (1 : k)]) hq
    simp at h
  have hrel01 :
      IsRelPrime (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) k) (MvPolynomial.X 1) := by
    intro d hd0 hd1
    rcases hd0 with ⟨r, hr⟩
    rcases hp0.irreducible.isUnit_or_isUnit hr with hu | hru
    · exact hu
    · exfalso
      obtain ⟨u, rfl⟩ := hru
      have hX_dvd_d : MvPolynomial.X (0 : Fin 2) ∣ d :=
        ⟨(u⁻¹ : (MvPolynomial (Fin 2) k)ˣ), by rw [hr, mul_assoc, Units.mul_inv, mul_one]⟩
      exact h0_ndvd_1 (dvd_trans hX_dvd_d hd1)
  have hrel1add :
      IsRelPrime (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) k)
        (MvPolynomial.X 0 + MvPolynomial.X 1) := by
    intro d hd1 hdadd
    have hd0 : d ∣ MvPolynomial.X (0 : Fin 2) := by
      have hsub := dvd_sub hdadd hd1
      simpa [add_sub_cancel_right] using hsub
    exact hrel01 hd0 hd1
  have hreladd0 :
      IsRelPrime (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X 1 : MvPolynomial (Fin 2) k)
        (MvPolynomial.X 0) := by
    intro d hdadd hd0
    have hd1 : d ∣ MvPolynomial.X (1 : Fin 2) := by
      have hsub := dvd_sub hdadd hd0
      simpa [add_sub_cancel_left] using hsub
    exact hrel01 hd0 hd1
  exact ⟨hrel01, hrel1add, hreladd0⟩

/-- Edge labeling $(x^2, y^2, (x + y)^2)$ on `cycleThree` over $k[x, y]$. -/
noncomputable def prop52Label (k : Type*) [CommRing k] :
    cycleThree.edgeSet → MvPolynomial (Fin 2) k :=
  cycleThreeLabel (MvPolynomial.X 0 ^ 2) (MvPolynomial.X 1 ^ 2)
    ((MvPolynomial.X 0 + MvPolynomial.X 1) ^ 2)

/-- Definitional unfolding lemma for `prop52Label`. -/
theorem prop52Label_def (k : Type*) [CommRing k] :
    prop52Label k =
      cycleThreeLabel (MvPolynomial.X 0 ^ 2) (MvPolynomial.X 1 ^ 2)
        ((MvPolynomial.X 0 + MvPolynomial.X 1) ^ 2) :=
  rfl

/-- Explicit $3$-element basis family for the spline module on $(C_3, (x^2, y^2, (x + y)^2))$ over
$k[x, y]$, consisting of $(1, 1, 1)$, $(0, x^2(x + 2y), x(x + y)^2)$, and
$(0, x^2 y, y(x + y)^2)$. -/
noncomputable def prop52BasisFamily (k : Type*) [CommRing k] :
    Fin 3 → splineModule cycleThree (prop52Label k) :=
  let x : MvPolynomial (Fin 2) k := MvPolynomial.X 0
  let y : MvPolynomial (Fin 2) k := MvPolynomial.X 1
  ![⟨![1, 1, 1], by
      rw [prop52Label_def, mem_splineModule_cycleThree_iff]
      simp⟩,
    ⟨![0, x ^ 2 * (x + 2 * y), x * (x + y) ^ 2], by
      rw [prop52Label_def, mem_splineModule_cycleThree_iff]
      refine ⟨⟨-(x + 2 * y), by simp [x, y]; ring⟩,
        ⟨-x, by simp [x, y]; ring⟩,
        ⟨x, by simp [x, y, mul_comm]⟩⟩⟩,
    ⟨![0, x ^ 2 * y, y * (x + y) ^ 2], by
      rw [prop52Label_def, mem_splineModule_cycleThree_iff]
      refine ⟨⟨-y, by simp [x, y]⟩,
        ⟨-(2 * x + y), by simp [x, y]; ring⟩,
        ⟨y, by simp [x, y, mul_comm]⟩⟩⟩]

/-- Definitional evaluation of `prop52BasisFamily` at each index. -/
theorem prop52BasisFamily_def (k : Type*) [CommRing k] :
    (prop52BasisFamily k 0 : Fin 3 → MvPolynomial (Fin 2) k) = ![1, 1, 1] ∧
      (prop52BasisFamily k 1 : Fin 3 → MvPolynomial (Fin 2) k) =
        ![0, MvPolynomial.X 0 ^ 2 * (MvPolynomial.X 0 + 2 * MvPolynomial.X 1),
          MvPolynomial.X 0 * (MvPolynomial.X 0 + MvPolynomial.X 1) ^ 2] ∧
      (prop52BasisFamily k 2 : Fin 3 → MvPolynomial (Fin 2) k) =
        ![0, MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1,
          MvPolynomial.X 1 * (MvPolynomial.X 0 + MvPolynomial.X 1) ^ 2] :=
  ⟨rfl, rfl, rfl⟩

/-- The determinant of `prop52BasisFamily` equals $2 x^2 y^2 (x + y)^2$. -/
theorem familyDet_prop52BasisFamily (k : Type*) [CommRing k] :
    familyDet (prop52BasisFamily k) =
      2 * (MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2 *
        (MvPolynomial.X 0 + MvPolynomial.X 1) ^ 2) := by
  rcases prop52BasisFamily_def k with ⟨h0, h1, h2⟩
  rw [familyDet_def, Matrix.det_fin_three]
  simp [h0, h1, h2]
  ring

/-- Over a field $k$ with $\mathrm{char}(k) \ne 2$, `prop52BasisFamily k` is a basis family of the
spline module on $(C_3, (x^2, y^2, (x + y)^2))$ over $k[x, y]$. -/
theorem isBasisFamily_prop52BasisFamily {k : Type*} [Field k] (hchar : ringChar k ≠ 2) :
    Module.IsBasisFamily (MvPolynomial (Fin 2) k) (prop52BasisFamily k) := by
  have h2k : (2 : k) ≠ 0 := mvPolynomial_fin2_two_ne_zero hchar
  have h2unit : IsUnit (2 : MvPolynomial (Fin 2) k) := by
    have h2eq : (2 : MvPolynomial (Fin 2) k) = MvPolynomial.C (2 : k) := by
      rw [map_ofNat]
    rw [h2eq]
    exact (IsUnit.mk0 (2 : k) h2k).map MvPolynomial.C
  obtain ⟨u, hu⟩ := h2unit
  obtain ⟨hx_ne, hy_ne, hxy_ne⟩ := X0_X1_add_ne_zero (k := k)
  have hne : ∀ e : cycleThree.edgeSet, prop52Label k e ≠ 0 := by
    rw [prop52Label_def, cycleThreeLabel_ne_zero_iff]
    exact ⟨pow_ne_zero 2 hx_ne, pow_ne_zero 2 hy_ne, pow_ne_zero 2 hxy_ne⟩
  have hcop2 : Pairwise (Function.onFun IsRelPrime (prop52Label k)) := by
    have hcop := isRelPrime_X0_X1_add (k := k)
    rw [prop52Label_def, pairwise_isRelPrime_cycleThreeLabel_iff]
    exact ⟨hcop.1.pow_left.pow_right, hcop.2.1.pow_left.pow_right, hcop.2.2.pow_left.pow_right⟩
  refine (isBasisFamily_splineModule_iff_exists_unit_mul_edgeLabelProd hne hcop2
    (prop52BasisFamily k)).mpr ⟨u, ?_⟩
  have hprod : edgeLabelProd cycleThree (prop52Label k) =
      MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2 *
        (MvPolynomial.X 0 + MvPolynomial.X 1) ^ 2 := by
    rw [prop52Label_def, edgeLabelProd_cycleThreeLabel]
  rw [hprod, familyDet_prop52BasisFamily, hu]

/-- Over a field $k$ with $\mathrm{char}(k) \ne 2$, the spline module on
$(C_3, (x^2, y^2, (x + y)^2))$ over $k[x, y]$ is a free $k[x, y]$-module. -/
theorem moduleFree_prop52 {k : Type*} [Field k] (hchar : ringChar k ≠ 2) :
    Module.Free (MvPolynomial (Fin 2) k) (splineModule cycleThree (prop52Label k)) :=
  Module.Free.of_basis (isBasisFamily_prop52BasisFamily hchar).toBasis

/-- Over a field $k$ with $\mathrm{char}(k) \ne 2$, $x^2 \notin \langle y^2, (x + y)^2 \rangle$
in $k[x, y]$. -/
private theorem X0_sq_not_mem_span_X1_sq_add_sq {k : Type*} [Field k] (hchar : ringChar k ≠ 2) :
    (MvPolynomial.X (0 : Fin 2) ^ 2 : MvPolynomial (Fin 2) k) ∉
      Ideal.span ({MvPolynomial.X 1 ^ 2, (MvPolynomial.X 0 + MvPolynomial.X 1) ^ 2} :
        Set (MvPolynomial (Fin 2) k)) := by
  intro hmem
  rw [Ideal.mem_span_pair] at hmem
  obtain ⟨p, q, hpq⟩ := hmem
  let e20 : Fin 2 →₀ ℕ := Finsupp.single 0 2
  let e11 : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
  have hcoeff_py2 : ∀ (d : Fin 2 →₀ ℕ), d 1 < 2 →
      (p * MvPolynomial.X 1 ^ 2).coeff d = 0 := by
    intro d hd
    have hX : (MvPolynomial.X (1 : Fin 2) ^ 2 : MvPolynomial (Fin 2) k) =
        MvPolynomial.monomial (Finsupp.single 1 2) 1 := MvPolynomial.X_pow_eq_monomial
    rw [hX, MvPolynomial.coeff_mul_monomial']
    have hnot : ¬ (Finsupp.single (1 : Fin 2) 2 ≤ d) := by
      intro hle
      have h1 : 2 ≤ d 1 := by simpa using hle 1
      omega
    simp [hnot]
  have hX0_sq_eq : (MvPolynomial.X (0 : Fin 2) ^ 2 : MvPolynomial (Fin 2) k) =
      MvPolynomial.monomial e20 1 := MvPolynomial.X_pow_eq_monomial
  have hexpand : (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X 1 : MvPolynomial (Fin 2) k) ^ 2 =
      MvPolynomial.monomial e20 1 + MvPolynomial.monomial e11 2 +
        MvPolynomial.monomial (Finsupp.single 1 2) 1 := by
    have h11 : (MvPolynomial.monomial e11 (2 : k) : MvPolynomial (Fin 2) k) =
        2 * (MvPolynomial.X 0 * MvPolynomial.X 1) := by
      rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one,
        show (2 : MvPolynomial (Fin 2) k) = MvPolynomial.C (2 : k) from (map_ofNat _ 2).symm,
        MvPolynomial.C_mul_monomial, mul_one]
    rw [h11, ← MvPolynomial.X_pow_eq_monomial, ← MvPolynomial.X_pow_eq_monomial]
    ring
  have h20 : (q * (MvPolynomial.X 0 + MvPolynomial.X 1) ^ 2).coeff e20 = q.coeff 0 := by
    rw [hexpand, mul_add, mul_add]
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_mul_monomial']
    have h1 : ¬ (e11 ≤ e20) := by
      intro hle
      have : 1 ≤ (0 : ℕ) := by simpa [e11, e20] using hle 1
      omega
    have h2 : ¬ (Finsupp.single (1 : Fin 2) 2 ≤ e20) := by
      intro hle
      have : 2 ≤ (0 : ℕ) := by simpa [e20] using hle 1
      omega
    simp [h1, h2]
  have h11 : (q * (MvPolynomial.X 0 + MvPolynomial.X 1) ^ 2).coeff e11 = q.coeff 0 * 2 := by
    rw [hexpand, mul_add, mul_add]
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_mul_monomial']
    have h1 : ¬ (e20 ≤ e11) := by
      intro hle
      have : 2 ≤ (1 : ℕ) := by simpa [e11, e20] using hle 0
      omega
    have h2 : ¬ (Finsupp.single (1 : Fin 2) 2 ≤ e11) := by
      intro hle
      have : 2 ≤ (1 : ℕ) := by simpa [e11] using hle 1
      omega
    simp [h1, h2]
  have hq0 : q.coeff 0 = 1 := by
    have hc := congrArg (fun f : MvPolynomial (Fin 2) k ↦ f.coeff e20) hpq
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hcoeff_py2 e20 (by simp [e20]), zero_add,
      h20, hX0_sq_eq, MvPolynomial.coeff_monomial] at hc
    simpa using hc
  have htwo0 : (2 : k) = 0 := by
    have hc := congrArg (fun f : MvPolynomial (Fin 2) k ↦ f.coeff e11) hpq
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hcoeff_py2 e11 (by simp [e11]), zero_add,
      h11, hq0, one_mul, hX0_sq_eq, MvPolynomial.coeff_monomial] at hc
    have hne : e20 ≠ e11 := by
      intro heq
      have : (2 : ℕ) = 1 := by simpa [e20, e11] using congrFun (congrArg DFunLike.coe heq) 0
      omega
    simpa [hne] using hc
  exact mvPolynomial_fin2_two_ne_zero hchar htwo0

/-- Over a field $k$ with $\mathrm{char}(k) \ne 2$, the spline module on
$(C_3, (x^2, y^2, (x + y)^2))$ over $k[x, y]$ has no flow-up class basis. -/
theorem not_hasFlowUpBasis_prop52 {k : Type*} [Field k] (hchar : ringChar k ≠ 2) :
    ¬ HasFlowUpBasis (splineModule cycleThree (prop52Label k)) := by
  obtain ⟨hx_ne, hy_ne, hxy_ne⟩ := X0_X1_add_ne_zero (k := k)
  have hcop := isRelPrime_X0_X1_add (k := k)
  rw [prop52Label_def]
  exact not_hasFlowUpBasis_cycleThree_of_not_mem_span
    (pow_ne_zero 2 hx_ne) (pow_ne_zero 2 hy_ne) (pow_ne_zero 2 hxy_ne)
    hcop.1.pow_left.pow_right hcop.2.1.pow_left.pow_right hcop.2.2.pow_left.pow_right
    (X0_sq_not_mem_span_X1_sq_add_sq hchar)

/-- Over a field $k$ with $\mathrm{char}(k) \ne 2$, the spline module on the $3$-cycle with edge
labels $(x^2, y^2, (x + y)^2)$ over $k[x, y]$ is a free $k[x, y]$-module yet admits no flow-up
class basis. -/
theorem prop5_2_free_and_not_hasFlowUpBasis {k : Type*} [Field k] (hchar : ringChar k ≠ 2) :
    Module.Free (MvPolynomial (Fin 2) k) (splineModule cycleThree (prop52Label k)) ∧
      ¬ HasFlowUpBasis (splineModule cycleThree (prop52Label k)) :=
  ⟨moduleFree_prop52 hchar, not_hasFlowUpBasis_prop52 hchar⟩

/-- Edge labeling $(x, y, x + y)$ on `cycleThree` over $k[x, y]$. -/
noncomputable def example53Label (k : Type*) [CommRing k] :
    cycleThree.edgeSet → MvPolynomial (Fin 2) k :=
  cycleThreeLabel (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 0 + MvPolynomial.X 1)

/-- Definitional unfolding lemma for `example53Label`. -/
theorem example53Label_def (k : Type*) [CommRing k] :
    example53Label k =
      cycleThreeLabel (MvPolynomial.X 0) (MvPolynomial.X 1)
        (MvPolynomial.X 0 + MvPolynomial.X 1) :=
  rfl

/-- The explicit flow-up family $\{(1, 1, 1), (0, x, x + y), (0, 0, y(x + y))\}$ in the spline
module on $(C_3, (x, y, x + y))$ over $k[x, y]$. -/
noncomputable def example53BasisFamily (k : Type*) [CommRing k] :
    Fin 3 → splineModule cycleThree (example53Label k) :=
  let x : MvPolynomial (Fin 2) k := MvPolynomial.X 0
  let y : MvPolynomial (Fin 2) k := MvPolynomial.X 1
  ![⟨![1, 1, 1], by
      rw [example53Label_def, mem_splineModule_cycleThree_iff]
      simp⟩,
    ⟨![0, x, x + y], by
      rw [example53Label_def, mem_splineModule_cycleThree_iff]
      refine ⟨⟨-1, by simp [x]⟩, ⟨-1, by simp [x, y]⟩, ⟨1, by simp [x, y]⟩⟩⟩,
    ⟨![0, 0, y * (x + y)], by
      rw [example53Label_def, mem_splineModule_cycleThree_iff]
      refine ⟨by simp, ⟨-(x + y), by simp [x, y]; ring⟩, ⟨y, by simp [x, y]; ring⟩⟩⟩]

/-- Definitional evaluation of `example53BasisFamily` at each index. -/
theorem example53BasisFamily_def (k : Type*) [CommRing k] :
    (example53BasisFamily k 0 : Fin 3 → MvPolynomial (Fin 2) k) = ![1, 1, 1] ∧
      (example53BasisFamily k 1 : Fin 3 → MvPolynomial (Fin 2) k) =
        ![0, MvPolynomial.X 0, MvPolynomial.X 0 + MvPolynomial.X 1] ∧
      (example53BasisFamily k 2 : Fin 3 → MvPolynomial (Fin 2) k) =
        ![0, 0, MvPolynomial.X 1 * (MvPolynomial.X 0 + MvPolynomial.X 1)] :=
  ⟨rfl, rfl, rfl⟩

/-- The determinant of `example53BasisFamily` equals $x y (x + y)$. -/
theorem familyDet_example53BasisFamily (k : Type*) [CommRing k] :
    familyDet (example53BasisFamily k) =
      MvPolynomial.X 0 * MvPolynomial.X 1 * (MvPolynomial.X 0 + MvPolynomial.X 1) := by
  rcases example53BasisFamily_def k with ⟨h0, h1, h2⟩
  rw [familyDet_def, Matrix.det_fin_three]
  simp [h0, h1, h2]
  ring

/-- Over any field $k$, the explicit family $\{(1, 1, 1), (0, x, x + y), (0, 0, y(x + y))\}$ is a
flow-up class basis for the spline module on $(C_3, (x, y, x + y))$ over $k[x, y]$. -/
theorem example5_3_isFlowUpBasis (k : Type*) [Field k] :
    IsFlowUpBasis (splineModule cycleThree (example53Label k)) (example53BasisFamily k) := by
  obtain ⟨hx_ne, hy_ne, hxy_ne⟩ := X0_X1_add_ne_zero (k := k)
  have hne : ∀ e : cycleThree.edgeSet, example53Label k e ≠ 0 := by
    rw [example53Label_def, cycleThreeLabel_ne_zero_iff]
    exact ⟨hx_ne, hy_ne, hxy_ne⟩
  have hcop : Pairwise (Function.onFun IsRelPrime (example53Label k)) := by
    rw [example53Label_def, pairwise_isRelPrime_cycleThreeLabel_iff]
    exact isRelPrime_X0_X1_add
  rw [isFlowUpBasis_iff]
  refine ⟨fun i ↦ ?_, ?_⟩
  · fin_cases i
    · rw [mem_flowUpClass_iff]
      exact ⟨fun j hj ↦ absurd hj (Fin.not_lt_zero j), one_ne_zero⟩
    · rw [mem_flowUpClass_iff]
      refine ⟨fun j hj ↦ ?_, hx_ne⟩
      fin_cases j
      · rfl
      · exact absurd hj (by decide)
      · exact absurd hj (by decide)
    · rw [mem_flowUpClass_iff]
      refine ⟨fun j hj ↦ ?_, mul_ne_zero hy_ne hxy_ne⟩
      fin_cases j
      · rfl
      · rfl
      · exact absurd hj (by decide)
  · refine (isBasisFamily_splineModule_iff_exists_unit_mul_edgeLabelProd hne hcop
      (example53BasisFamily k)).mpr ⟨1, ?_⟩
    have hprod : edgeLabelProd cycleThree (example53Label k) =
        MvPolynomial.X 0 * MvPolynomial.X 1 * (MvPolynomial.X 0 + MvPolynomial.X 1) := by
      rw [example53Label_def, edgeLabelProd_cycleThreeLabel]
    rw [hprod, familyDet_example53BasisFamily]
    simp

/-- Over any field $k$, the spline module on $(C_3, (x, y, x + y))$ over $k[x, y]$ admits a flow-up
class basis. -/
theorem example5_3_hasFlowUpBasis (k : Type*) [Field k] :
    HasFlowUpBasis (splineModule cycleThree (example53Label k)) :=
  (example5_3_isFlowUpBasis k).hasFlowUpBasis

end PolynomialExamples

/-! ### 2. Concrete intended-domain joint non-vacuity witnesses -/

section Witnesses

/-- Concrete joint witness over the PID $\mathbb{Z}$: the $3$-cycle with edge labels $(4, 5, 1)$
has nonzero edge labels, is connected, and its integer spline module admits a flow-up class basis
and is free. -/
theorem witness_pid_int_cycleThree :
    cycleThree.Connected ∧
      (∀ e : cycleThree.edgeSet, cycleThreeLabel (4 : ℤ) 5 1 e ≠ 0) ∧
      HasFlowUpBasis (splineModule cycleThree (cycleThreeLabel (4 : ℤ) 5 1)) ∧
      Module.Free ℤ (splineModule cycleThree (cycleThreeLabel (4 : ℤ) 5 1)) := by
  have hne : ∀ e : cycleThree.edgeSet, cycleThreeLabel (4 : ℤ) 5 1 e ≠ 0 := by
    rw [cycleThreeLabel_ne_zero_iff]
    norm_num
  exact ⟨cycleThree_connected, hne,
    hasFlowUpBasis_splineModule_of_isPrincipalIdealRing cycleThree _ hne,
    moduleFree_splineModule_of_isPrincipalIdealRing cycleThree _⟩

/-- Concrete joint witness over the non-PID GCD domain $\mathbb{Q}[x, y]$: the $3$-cycle with edge
labels $(x^2, y^2, (x + y)^2)$ has a free spline module with no flow-up class basis, while the
$3$-cycle with edge labels $(x, y, x + y)$ admits an explicit flow-up class basis. -/
theorem witness_gcd_rat_mvPolynomial_cycleThree :
    Module.Free (MvPolynomial (Fin 2) ℚ) (splineModule cycleThree (prop52Label ℚ)) ∧
      ¬ HasFlowUpBasis (splineModule cycleThree (prop52Label ℚ)) ∧
      HasFlowUpBasis (splineModule cycleThree (example53Label ℚ)) := by
  have hchar : ringChar ℚ ≠ 2 := by
    rw [ringChar.eq_zero]
    decide
  exact ⟨moduleFree_prop52 hchar, not_hasFlowUpBasis_prop52 hchar, example5_3_hasFlowUpBasis ℚ⟩

/-- Concrete joint witness for Theorem 4.14 over the non-PID GCD domain $\mathbb{Q}[x, y]$: on
the connected $3$-cycle with edge labels $(x, y, x + y)$, the edge labels are nonzero and pairwise
relatively prime, `example53BasisFamily ℚ` is a basis family, and its determinant equals
$1 \cdot \mathrm{edgeLabelProd}$. -/
theorem witness_thm4_14_gcd_cycleThree :
    cycleThree.Connected ∧
      (∀ e : cycleThree.edgeSet, example53Label ℚ e ≠ 0) ∧
      Pairwise (Function.onFun IsRelPrime (example53Label ℚ)) ∧
      Module.IsBasisFamily (MvPolynomial (Fin 2) ℚ) (example53BasisFamily ℚ) ∧
      familyDet (example53BasisFamily ℚ) =
        ((1 : (MvPolynomial (Fin 2) ℚ)ˣ) : MvPolynomial (Fin 2) ℚ) *
          edgeLabelProd cycleThree (example53Label ℚ) := by
  have hne : ∀ e : cycleThree.edgeSet, example53Label ℚ e ≠ 0 := by
    rw [example53Label_def, cycleThreeLabel_ne_zero_iff]
    exact X0_X1_add_ne_zero
  have hcop : Pairwise (Function.onFun IsRelPrime (example53Label ℚ)) := by
    rw [example53Label_def, pairwise_isRelPrime_cycleThreeLabel_iff]
    exact isRelPrime_X0_X1_add
  have hdet :
      familyDet (example53BasisFamily ℚ) =
        ((1 : (MvPolynomial (Fin 2) ℚ)ˣ) : MvPolynomial (Fin 2) ℚ) *
          edgeLabelProd cycleThree (example53Label ℚ) := by
    rw [familyDet_example53BasisFamily, example53Label_def, edgeLabelProd_cycleThreeLabel,
      Units.val_one, one_mul]
  exact ⟨cycleThree_connected, hne, hcop, (example5_3_isFlowUpBasis ℚ).isBasisFamily, hdet⟩

end Witnesses

end Papers.arxiv_2208_13062
