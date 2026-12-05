module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kunal Abhishek, E. George Dharma Prakash
   Raj, "Evaluation of Computational Approaches of Short Weierstrass Elliptic Curves for
   Cryptography", arXiv:2208.01634, https://arxiv.org/abs/2208.01634, DOI:
   https://doi.org/10.2478/cait-2021-0045. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.Basic.Complex.Basic
public import Mathlib.FieldTheory.IntermediateField.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.Algebraic.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Ring

import Mathlib.AlgebraicGeometry.EllipticCurve.IsomOfJ
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.Liouville
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.NumberTheory.Modular
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Papers.arxiv_2208_01634.Defs
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Eval
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Translation.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Translation.Place
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Place
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.IsSepClosed
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.VariableChange
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Velu.Exhaustive
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Velu.Isogeny
import TauCeti.Analysis.SpecialFunctions.Elliptic.LatticeClassification
import TauCeti.FieldTheory.FunctionField.Divisor.ProductFormula

/-!
# Complex Multiplication Elliptic Curves and Descent to Number Fields

Constructs, for any prime `p ≥ 5` and integer `t` with `t² < 4p`, a complex elliptic curve `E / ℂ`
admitting an endomorphism `φ_π` of degree `p` satisfying `φ_π² - t φ_π + p = 0`, proves that its
`j`-invariant is algebraic over `ℚ`, and descends `(E, φ_π)` to a number field `M ⊂ ℚ̄`.

These results form Steps 1–3 of the unconditional proof of Theorem 2 (Atkin–Morain / Deuring) in
`Papers/arxiv_2208_01634/AtkinMorain.lean`.
-/

public section

namespace Papers.arxiv_2208_01634

open Complex Filter PeriodPair Topology WeierstrassCurve TauCeti

/-! ### Section 1: Algebraicity from a Finite Automorphism Orbit -/

section FiniteOrbitAlgebraic

/-- A complex number whose orbit under `ℚ`-automorphisms of `ℂ` is finite is algebraic over `ℚ`. -/
theorem isAlgebraic_of_finite_aut_orbit {x : ℂ}
    (hfin : Set.Finite { y : ℂ | ∃ σ : ℂ ≃ₐ[ℚ] ℂ, σ x = y }) :
    IsAlgebraic ℚ x := by
  classical
  by_contra hnot
  have htr : Transcendental ℚ x := hnot
  have hx0 : x ≠ 0 := htr.ne_zero
  have hind_x : AlgebraicIndepOn ℚ id ({x} : Set ℂ) := by
    rw [AlgebraicIndepOn, algebraicIndependent_singleton_iff (i := ⟨x, Set.mem_singleton x⟩)]
    exact htr
  obtain ⟨B, hxB, hB_tb⟩ := exists_isTranscendenceBasis_superset (R := ℚ) hind_x
  have hx_mem : x ∈ B := hxB (Set.mem_singleton x)
  have hB_ind : AlgebraicIndependent ℚ ((↑) : B → ℂ) :=
    (isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic.mp hB_tb).1
  have hB_alg : Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range ((↑) : B → ℂ))) ℂ :=
    (isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic.mp hB_tb).2
  have hrange : Set.range ((↑) : B → ℂ) = B := Subtype.range_coe
  let R := Algebra.adjoin ℚ B
  let K := IntermediateField.adjoin ℚ B
  have hle : R.toSubring ≤ K.toSubring := by
    intro z hz
    induction hz using Algebra.adjoin_induction with
    | mem w hw => exact IntermediateField.subset_adjoin ℚ B hw
    | algebraMap q => exact K.algebraMap_mem q
    | add u v _ _ hu hv => exact K.add_mem hu hv
    | mul u v _ _ hu hv => exact K.mul_mem hu hv
  let _ : Algebra R K := (Subring.inclusion hle).toAlgebra
  have _ : IsScalarTower R K ℂ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let fracSubfield : Subfield ℂ :=
    { carrier := { z : ℂ | ∃ a b : R, (b : ℂ) ≠ 0 ∧ z = (a : ℂ) / (b : ℂ) }
      mul_mem' := by
        rintro _ _ ⟨a₁, b₁, hb₁, rfl⟩ ⟨a₂, b₂, hb₂, rfl⟩
        exact ⟨a₁ * a₂, b₁ * b₂, mul_ne_zero hb₁ hb₂, by push_cast; ring⟩
      one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
      add_mem' := by
        rintro _ _ ⟨a₁, b₁, hb₁, rfl⟩ ⟨a₂, b₂, hb₂, rfl⟩
        refine ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂, mul_ne_zero hb₁ hb₂, ?_⟩
        push_cast
        field_simp
      zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
      neg_mem' := by
        rintro _ ⟨a, b, hb, rfl⟩
        exact ⟨-a, b, hb, by push_cast; ring⟩
      inv_mem' := by
        rintro _ ⟨a, b, hb, rfl⟩
        by_cases ha : (a : ℂ) = 0
        · exact ⟨0, 1, one_ne_zero, by simp [ha]⟩
        · exact ⟨b, a, ha, by rw [inv_div]⟩ }
  have hfrac : IsFractionRing R K := by
    refine ⟨?_, ?_, ?_⟩
    · intro r
      have hr0 : ((r : R) : ℂ) ≠ 0 :=
        fun h0 => (mem_nonZeroDivisors_iff_ne_zero.mp r.2) (Subtype.ext h0)
      exact isUnit_iff_ne_zero.mpr fun h => hr0 (congrArg Subtype.val h)
    · intro z
      have hK_le : K.toSubfield ≤ fracSubfield := by
        change IntermediateField.toSubfield (IntermediateField.adjoin ℚ B) ≤ _
        rw [IntermediateField.adjoin_toSubfield, Subfield.closure_le]
        rintro w (⟨q, rfl⟩ | hw)
        · exact ⟨⟨algebraMap ℚ ℂ q, R.algebraMap_mem q⟩, 1, one_ne_zero, by simp⟩
        · exact ⟨⟨w, Algebra.subset_adjoin hw⟩, 1, one_ne_zero, by simp⟩
      obtain ⟨a, b, hb, hab⟩ := hK_le z.2
      refine ⟨⟨a, ⟨b, mem_nonZeroDivisors_iff_ne_zero.mpr
        (fun h0 => hb (congrArg Subtype.val h0))⟩⟩, ?_⟩
      apply Subtype.ext
      change (z : ℂ) * (b : ℂ) = (a : ℂ)
      rw [hab, div_mul_cancel₀ _ hb]
    · intro a b h
      exact ⟨1, by
        rw [Submonoid.coe_one, one_mul, one_mul]
        exact Subtype.ext (congrArg (Subtype.val : K → ℂ) h)⟩
  have hK_alg : Algebra.IsAlgebraic K ℂ := by
    refine ⟨fun z => ?_⟩
    have hzR : IsAlgebraic R z := by
      have := hB_alg.isAlgebraic z
      rwa [hrange] at this
    obtain ⟨P, hP0, hPz⟩ := hzR
    have hinjRK : Function.Injective (algebraMap R K) :=
      fun a b h => Subtype.ext (congrArg (Subtype.val : K → ℂ) h)
    refine ⟨P.map (algebraMap R K),
      fun h0 => hP0 (Polynomial.map_injective (algebraMap R K) hinjRK (by simpa using h0)), ?_⟩
    rwa [Polynomial.aeval_map_algebraMap]
  have hK_ac : IsAlgClosure K ℂ := ⟨inferInstance, hK_alg⟩
  have hex_aut : ∀ n : ℕ, ∃ σ : ℂ ≃ₐ[ℚ] ℂ, σ x = ((n + 1 : ℕ) : ℂ) * x := by
    intro n
    let q : ℚ := (n + 1 : ℕ)
    have hq : q ≠ 0 := by positivity
    let f : B → MvPolynomial B ℚ := fun b =>
      if b.1 = x then MvPolynomial.C q * MvPolynomial.X b else MvPolynomial.X b
    let g : B → MvPolynomial B ℚ := fun b =>
      if b.1 = x then MvPolynomial.C q⁻¹ * MvPolynomial.X b else MvPolynomial.X b
    let ePoly : MvPolynomial B ℚ ≃ₐ[ℚ] MvPolynomial B ℚ :=
      AlgEquiv.ofAlgHom (MvPolynomial.aeval f) (MvPolynomial.aeval g)
        (by
          apply MvPolynomial.algHom_ext
          intro b
          by_cases hb : b.1 = x
          · simp only [AlgHom.comp_apply, AlgHom.id_apply, MvPolynomial.aeval_X, g, hb, ↓reduceIte,
              map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, f]
            rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hq, map_one, one_mul]
          · simp [f, g, hb])
        (by
          apply MvPolynomial.algHom_ext
          intro b
          by_cases hb : b.1 = x
          · simp only [AlgHom.comp_apply, AlgHom.id_apply, MvPolynomial.aeval_X, f, hb, ↓reduceIte,
              map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, g]
            rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hq, map_one, one_mul]
          · simp [f, g, hb])
    have heqR : Algebra.adjoin ℚ (Set.range ((↑) : B → ℂ)) = R := by rw [hrange]
    let eqv : MvPolynomial B ℚ ≃ₐ[ℚ] R :=
      hB_ind.aevalEquiv.trans (Subalgebra.equivOfEq _ _ heqR)
    let eR : R ≃ₐ[ℚ] R := eqv.symm.trans (ePoly.trans eqv)
    let eK : K ≃ₐ[ℚ] K :=
      { toRingEquiv := IsFractionRing.ringEquivOfRingEquiv eR.toRingEquiv
        commutes' := fun r => by
          change IsFractionRing.ringEquivOfRingEquiv eR.toRingEquiv
            (algebraMap R K (algebraMap ℚ R r)) = algebraMap R K (algebraMap ℚ R r)
          rw [IsFractionRing.ringEquivOfRingEquiv_algebraMap]
          congr 1
          exact eR.commutes r }
    let σR : ℂ ≃+* ℂ := IsAlgClosure.equivOfEquiv ℂ ℂ eK.toRingEquiv
    let σ : ℂ ≃ₐ[ℚ] ℂ :=
      { toRingEquiv := σR
        commutes' := fun r => by
          have h1 := IsAlgClosure.equivOfEquiv_algebraMap (L := ℂ) (M := ℂ) eK.toRingEquiv
            (algebraMap ℚ K r)
          have h2 : eK.toRingEquiv (algebraMap ℚ K r) = algebraMap ℚ K r := eK.commutes r
          simp only [RingEquiv.toEquiv_eq_coe, Equiv.toFun_as_coe, RingEquiv.coe_toEquiv]
          exact h1.trans (by rw [h2]; rfl) }
    refine ⟨σ, ?_⟩
    have h1 := IsAlgClosure.equivOfEquiv_algebraMap (L := ℂ) (M := ℂ) eK.toRingEquiv
      ⟨x, IntermediateField.subset_adjoin ℚ B hx_mem⟩
    have h2 : eR ⟨x, Algebra.subset_adjoin hx_mem⟩ =
        ⟨((n + 1 : ℕ) : ℂ) * x, R.mul_mem (R.algebraMap_mem q) (Algebra.subset_adjoin hx_mem)⟩ := by
      have hX : eqv (MvPolynomial.X ⟨x, hx_mem⟩) = ⟨x, Algebra.subset_adjoin hx_mem⟩ := by
        apply Subtype.ext
        simp [eqv, AlgebraicIndependent.aevalEquiv]
      rw [← hX]
      dsimp [eR]
      rw [AlgEquiv.symm_apply_apply]
      apply Subtype.ext
      simp [eqv, ePoly, f, q, AlgebraicIndependent.aevalEquiv]
    have h3 : eK ⟨x, IntermediateField.subset_adjoin ℚ B hx_mem⟩ =
        ⟨((n + 1 : ℕ) : ℂ) * x, K.mul_mem (K.algebraMap_mem q)
          (IntermediateField.subset_adjoin ℚ B hx_mem)⟩ := by
      have h4 := IsFractionRing.ringEquivOfRingEquiv_algebraMap (K := K) (L := K) eR.toRingEquiv
        ⟨x, Algebra.subset_adjoin hx_mem⟩
      apply Subtype.ext
      change ((IsFractionRing.ringEquivOfRingEquiv eR.toRingEquiv
        (algebraMap R K ⟨x, Algebra.subset_adjoin hx_mem⟩) : K) : ℂ) = ((n + 1 : ℕ) : ℂ) * x
      rw [h4]
      exact congrArg Subtype.val h2
    simpa [σ, σR, h3] using h1
  have hinj : Function.Injective (fun n : ℕ => ((n + 1 : ℕ) : ℂ) * x) := by
    intro m n hmn
    have h1 : ((m + 1 : ℕ) : ℂ) = ((n + 1 : ℕ) : ℂ) := mul_right_cancel₀ hx0 hmn
    exact Nat.succ_injective (Nat.cast_injective h1)
  have hsub : Set.range (fun n : ℕ => ((n + 1 : ℕ) : ℂ) * x) ⊆
      { y : ℂ | ∃ σ : ℂ ≃ₐ[ℚ] ℂ, σ x = y } := by
    rintro _ ⟨n, rfl⟩
    exact hex_aut n
  exact (Set.infinite_range_of_injective hinj) (hfin.subset hsub)

end FiniteOrbitAlgebraic

/-! ### Section 2: Complex CM Elliptic Curve via Vélu's Isogeny -/

section ComplexCMCurve

/-- For a prime `p ≥ 5` and integer `t` with `t² < 4p`, construct the upper-half-plane point
`τ = (t + i √(4p - t²)) / 2`, which satisfies `τ² - t τ + p = 0`. -/
private noncomputable def cmTau {p : ℕ} {t : ℤ} (ht : t ^ 2 < 4 * (p : ℤ)) :
    UpperHalfPlane :=
  ⟨((t : ℂ) + Complex.I * (Real.sqrt ((4 * (p : ℤ) - t ^ 2 : ℤ) : ℝ) : ℂ)) / 2, by
    have hpos : (0 : ℝ) < ((4 * (p : ℤ) - t ^ 2 : ℤ) : ℝ) := by
      exact_mod_cast (sub_pos.mpr ht)
    simp only [div_ofNat_im, add_im, intCast_im, zero_add, mul_im, I_re, ofReal_im, mul_zero,
      I_im, ofReal_re, one_mul, zero_add]
    exact half_pos (Real.sqrt_pos.mpr hpos)⟩

private lemma cmTau_sq_sub_mul_add {p : ℕ} {t : ℤ} (ht : t ^ 2 < 4 * (p : ℤ)) :
    ((cmTau ht : ℂ)) ^ 2 - (t : ℂ) * (cmTau ht : ℂ) + (p : ℂ) = 0 := by
  have hnn : (0 : ℝ) ≤ ((4 * (p : ℤ) - t ^ 2 : ℤ) : ℝ) := by
    exact_mod_cast (sub_nonneg.mpr ht.le)
  have hsq : ((Real.sqrt ((4 * (p : ℤ) - t ^ 2 : ℤ) : ℝ) : ℂ)) ^ 2 =
      4 * (p : ℂ) - (t : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hnn]
    push_cast
    ring
  have h1 : (((t : ℂ) + Complex.I * (Real.sqrt ((4 * (p : ℤ) - t ^ 2 : ℤ) : ℝ) : ℂ)) / 2) ^ 2 -
      (t : ℂ) * (((t : ℂ) + Complex.I * (Real.sqrt ((4 * (p : ℤ) - t ^ 2 : ℤ) : ℝ) : ℂ)) / 2) +
      (p : ℂ) =
      ((t : ℂ) ^ 2 + Complex.I ^ 2 * ((Real.sqrt ((4 * (p : ℤ) - t ^ 2 : ℤ) : ℝ) : ℂ)) ^ 2) / 4 -
      (t : ℂ) ^ 2 / 2 + (p : ℂ) := by ring
  change (((t : ℂ) + Complex.I * (Real.sqrt ((4 * (p : ℤ) - t ^ 2 : ℤ) : ℝ) : ℂ)) / 2) ^ 2 -
    (t : ℂ) * (((t : ℂ) + Complex.I * (Real.sqrt ((4 * (p : ℤ) - t ^ 2 : ℤ) : ℝ) : ℂ)) / 2) +
    (p : ℂ) = 0
  rw [h1, Complex.I_sq, hsq]
  ring

private lemma cmTau_ne_zero {p : ℕ} {t : ℤ} (ht : t ^ 2 < 4 * (p : ℤ)) :
    (cmTau ht : ℂ) ≠ 0 :=
  (cmTau ht).ne_zero

/-- For `L₀ = (cmTau ht).periodPair` and `L₁ = π⁻¹ • L₀`, the lattice `L₀.lattice` is contained
in `L₁.lattice`, and `L₁.lattice` is the union of cosets `k * π⁻¹ + L₀.lattice` for `k < p`. -/
private lemma cm_mem_inv_lattice_iff {p : ℕ} (hp : p.Prime) {t : ℤ}
    (ht : t ^ 2 < 4 * (p : ℤ)) (z : ℂ) :
    z ∈ ((Units.mk0 (cmTau ht : ℂ) (cmTau_ne_zero ht))⁻¹ • (cmTau ht).periodPair).lattice ↔
      ∃ k : ℕ, k < p ∧ z - (k : ℂ) * (cmTau ht : ℂ)⁻¹ ∈ (cmTau ht).periodPair.lattice := by
  set π : ℂ := (cmTau ht : ℂ)
  set uπ : ℂˣ := Units.mk0 π (cmTau_ne_zero ht)
  set L₀ : PeriodPair := (cmTau ht).periodPair
  set L₁ : PeriodPair := uπ⁻¹ • L₀
  have hπ0 : π ≠ 0 := cmTau_ne_zero ht
  have hquad : π ^ 2 - (t : ℂ) * π + (p : ℂ) = 0 := cmTau_sq_sub_mul_add ht
  have hp_inv : (p : ℂ) * π⁻¹ = (t : ℂ) - π := by
    field_simp
    linear_combination hquad
  have hmem_L₀ : ∀ w : ℂ, w ∈ L₀.lattice ↔ ∃ a b : ℤ, w = (a : ℂ) * π + (b : ℂ) := by
    intro w
    constructor
    · intro hw
      obtain ⟨⟨a, b⟩, hab⟩ := L₀.latticeEquivProd.symm.surjective ⟨w, hw⟩
      refine ⟨a, b, ?_⟩
      have h1 := congrArg Subtype.val hab
      simpa [L₀, PeriodPair.latticeEquiv_symm_apply] using h1.symm
    · rintro ⟨a, b, rfl⟩
      have h1 := (L₀.latticeEquivProd.symm (a, b)).2
      simpa [L₀, PeriodPair.latticeEquiv_symm_apply] using h1
  have hp_inv_mem : (p : ℂ) * π⁻¹ ∈ L₀.lattice := by
    rw [hp_inv, hmem_L₀]
    exact ⟨-1, t, by push_cast; ring⟩
  constructor
  · intro hz
    have hπz : π * z ∈ L₀.lattice := by
      have hz' : ((uπ⁻¹ : ℂˣ) : ℂ) * (π * z) ∈ L₁.lattice := by
        simpa [uπ, inv_mul_cancel_left₀ hπ0] using hz
      exact (PeriodPair.mul_mem_lattice_smul_iff (c := uπ⁻¹) (L := L₀) (x := π * z)).mp hz'
    obtain ⟨a, b, hab⟩ := (hmem_L₀ (π * z)).mp hπz
    let q : ℤ := b / (p : ℤ)
    let r : ℤ := b % (p : ℤ)
    have hr_nn : 0 ≤ r := Int.emod_nonneg b (Nat.cast_ne_zero.mpr hp.ne_zero)
    have hr_lt : r < (p : ℤ) := Int.emod_lt_of_pos b (Nat.cast_pos.mpr hp.pos)
    refine ⟨r.toNat, by omega, ?_⟩
    have hzr : z - ((r.toNat : ℕ) : ℂ) * π⁻¹ = (a : ℂ) + (q : ℂ) * ((p : ℂ) * π⁻¹) := by
      have hb_eq : (b : ℂ) = (q : ℂ) * (p : ℂ) + ((r.toNat : ℕ) : ℂ) := by
        have h1 : b = (p : ℤ) * q + r := by
          dsimp [q, r]
          linarith [Int.emod_add_mul_ediv b (p : ℤ)]
        have h2 : ((r.toNat : ℕ) : ℤ) = r := Int.toNat_of_nonneg hr_nn
        exact_mod_cast (by linarith : b = q * (p : ℤ) + ((r.toNat : ℕ) : ℤ))
      have hz_eq : z = (a : ℂ) + (b : ℂ) * π⁻¹ := by
        have := congrArg (fun w => w * π⁻¹) hab
        simp only [mul_comm π z, mul_assoc, mul_inv_cancel₀ hπ0, mul_one, add_mul] at this
        exact this
      rw [hz_eq, hb_eq]
      ring
    rw [hzr, hp_inv, hmem_L₀]
    exact ⟨-q, a + q * t, by push_cast; ring⟩
  · rintro ⟨k, -, hk⟩
    obtain ⟨a, b, hab⟩ := (hmem_L₀ _).mp hk
    have hπz : π * z ∈ L₀.lattice := by
      have hz : z = (a : ℂ) * π + (b : ℂ) + (k : ℂ) * π⁻¹ := by linear_combination hab
      have hmul : π * z = (a : ℂ) * π ^ 2 + (b : ℂ) * π + (k : ℂ) := by
        rw [hz]
        field_simp
      rw [hmul, show π ^ 2 = (t : ℂ) * π - (p : ℂ) by linear_combination hquad, hmem_L₀]
      exact ⟨a * t + b, (k : ℤ) - a * (p : ℤ), by push_cast; ring⟩
    have h1 := (PeriodPair.mul_mem_lattice_smul_iff (c := uπ⁻¹) (L := L₀) (x := π * z)).mpr hπz
    simpa [L₁, uπ, inv_mul_cancel_left₀ hπ0] using h1

private lemma cm_k_mul_inv_mem_lattice_iff {p : ℕ} {t : ℤ}
    (ht : t ^ 2 < 4 * (p : ℤ)) (k : ℤ) :
    (k : ℂ) * (cmTau ht : ℂ)⁻¹ ∈ (cmTau ht).periodPair.lattice ↔ (p : ℤ) ∣ k := by
  set π : ℂ := (cmTau ht : ℂ)
  set L₀ : PeriodPair := (cmTau ht).periodPair
  have hπ0 : π ≠ 0 := cmTau_ne_zero ht
  have hquad : π ^ 2 - (t : ℂ) * π + (p : ℂ) = 0 := cmTau_sq_sub_mul_add ht
  have him_pos : 0 < π.im := (cmTau ht).im_pos
  have hmem_L₀ : ∀ w : ℂ, w ∈ L₀.lattice ↔ ∃ a b : ℤ, w = (a : ℂ) * π + (b : ℂ) := by
    intro w
    constructor
    · intro hw
      obtain ⟨⟨a, b⟩, hab⟩ := L₀.latticeEquivProd.symm.surjective ⟨w, hw⟩
      refine ⟨a, b, ?_⟩
      have h1 := congrArg Subtype.val hab
      simpa [L₀, PeriodPair.latticeEquiv_symm_apply] using h1.symm
    · rintro ⟨a, b, rfl⟩
      have h1 := (L₀.latticeEquivProd.symm (a, b)).2
      simpa [L₀, PeriodPair.latticeEquiv_symm_apply] using h1
  constructor
  · intro hk
    obtain ⟨a, b, hab⟩ := (hmem_L₀ _).mp hk
    have hmul : (k : ℂ) = ((a * t + b : ℤ) : ℂ) * π - ((a * p : ℤ) : ℂ) := by
      have h1 := congrArg (fun w => w * π) hab
      rw [inv_mul_cancel_right₀ hπ0] at h1
      have h2 : π ^ 2 = (t : ℂ) * π - (p : ℂ) := by linear_combination hquad
      calc (k : ℂ) = (a : ℂ) * π ^ 2 + (b : ℂ) * π := by linear_combination h1
        _ = (a : ℂ) * ((t : ℂ) * π - (p : ℂ)) + (b : ℂ) * π := by rw [h2]
        _ = ((a * t + b : ℤ) : ℂ) * π - ((a * p : ℤ) : ℂ) := by push_cast; ring
    have him := congrArg Complex.im hmul
    simp only [intCast_im, sub_im, mul_im, intCast_re, zero_mul, add_zero, sub_zero] at him
    have hab0 : (a * t + b : ℤ) = 0 := by
      have h0 : ((a * t + b : ℤ) : ℝ) = 0 := (mul_eq_zero.mp him.symm).resolve_right him_pos.ne'
      exact_mod_cast h0
    have hre := congrArg Complex.re hmul
    rw [hab0] at hre
    simp only [Int.cast_zero, zero_mul, zero_sub, neg_re, intCast_re] at hre
    have hk_eq : k = -(a * (p : ℤ)) := by exact_mod_cast hre
    exact ⟨-a, by linarith⟩
  · rintro ⟨m, rfl⟩
    have hp_inv : (p : ℂ) * π⁻¹ = (t : ℂ) - π := by
      field_simp
      linear_combination hquad
    rw [hmem_L₀]
    refine ⟨-m, m * t, ?_⟩
    push_cast
    calc (p : ℂ) * (m : ℂ) * π⁻¹ = (m : ℂ) * ((p : ℂ) * π⁻¹) := by ring
      _ = (m : ℂ) * ((t : ℂ) - π) := by rw [hp_inv]
      _ = -(m : ℂ) * π + (m : ℂ) * (t : ℂ) := by ring

/-- Analytic Vélu identity for `℘` on the `p`-isogeny `L₀ ⊂ L₁ = π⁻¹ L₀`:
`℘_{L₁}(z) = ℘_{L₀}(z) + ∑_{k=1}^{p-1} (℘_{L₀}(z + k π⁻¹) - ℘_{L₀}(k π⁻¹))` for `z ∉ L₁`. -/
private lemma weierstrassP_inv_smul_eq_sum {p : ℕ} (hp : p.Prime) {t : ℤ}
    (ht : t ^ 2 < 4 * (p : ℤ)) {z : ℂ}
    (hz : z ∉ ((Units.mk0 (cmTau ht : ℂ) (cmTau_ne_zero ht))⁻¹ • (cmTau ht).periodPair).lattice) :
    ℘[(Units.mk0 (cmTau ht : ℂ) (cmTau_ne_zero ht))⁻¹ • (cmTau ht).periodPair] z =
      ℘[(cmTau ht).periodPair] z + ∑ k ∈ Finset.Ico 1 p,
        (℘[(cmTau ht).periodPair] (z + (k : ℂ) * (cmTau ht : ℂ)⁻¹) -
          ℘[(cmTau ht).periodPair] ((k : ℂ) * (cmTau ht : ℂ)⁻¹)) := by
  classical
  set π : ℂ := (cmTau ht : ℂ)
  set uπ : ℂˣ := Units.mk0 π (cmTau_ne_zero ht)
  set L₀ : PeriodPair := (cmTau ht).periodPair
  set L₁ : PeriodPair := uπ⁻¹ • L₀
  have hπ0 : π ≠ 0 := cmTau_ne_zero ht
  have hL0_le : L₀.lattice ≤ L₁.lattice := by
    intro w hw
    rw [cm_mem_inv_lattice_iff hp ht]
    exact ⟨0, hp.pos, by simpa using hw⟩
  have hkp_notMem : ∀ k ∈ Finset.Ico 1 p, (k : ℂ) * π⁻¹ ∉ L₀.lattice := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    have hnot : ¬ (p : ℤ) ∣ (k : ℤ) := by
      intro hd
      have hd' : p ∣ k := Int.natCast_dvd_natCast.mp hd
      exact Nat.not_dvd_of_pos_of_lt (by omega) hk.2 hd'
    simpa using (cm_k_mul_inv_mem_lattice_iff ht k).not.mpr hnot
  have hp_inv_mem : (p : ℂ) * π⁻¹ ∈ L₀.lattice := by
    simpa using (cm_k_mul_inv_mem_lattice_iff ht p).mpr dvd_rfl
  let F : ℂ → ℂ := fun w =>
    if w ∈ L₁.lattice then 0
    else ℘[L₁] w - (℘[L₀] w + ∑ k ∈ Finset.Ico 1 p,
      (℘[L₀] (w + (k : ℂ) * π⁻¹) - ℘[L₀] ((k : ℂ) * π⁻¹)))
  have hsum_shift : ∀ w ∉ L₁.lattice,
      ℘[L₀] (w + π⁻¹) + ∑ k ∈ Finset.Ico 1 p,
        (℘[L₀] (w + π⁻¹ + (k : ℂ) * π⁻¹) - ℘[L₀] ((k : ℂ) * π⁻¹)) =
      ℘[L₀] w + ∑ k ∈ Finset.Ico 1 p,
        (℘[L₀] (w + (k : ℂ) * π⁻¹) - ℘[L₀] ((k : ℂ) * π⁻¹)) := by
    intro w _
    have hsplit : ∀ f : ℕ → ℂ,
        f 0 + ∑ k ∈ Finset.Ico 1 p, f k = ∑ k ∈ Finset.range p, f k := by
      intro f
      rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot hp.pos]
    have h_const_cancel :
        (℘[L₀] (w + π⁻¹) + ∑ k ∈ Finset.Ico 1 p, ℘[L₀] (w + π⁻¹ + (k : ℂ) * π⁻¹)) =
        (℘[L₀] w + ∑ k ∈ Finset.Ico 1 p, ℘[L₀] (w + (k : ℂ) * π⁻¹)) := by
      have hlhs : ℘[L₀] (w + π⁻¹) + ∑ k ∈ Finset.Ico 1 p, ℘[L₀] (w + π⁻¹ + (k : ℂ) * π⁻¹) =
          ∑ k ∈ Finset.range p, ℘[L₀] (w + ((k + 1 : ℕ) : ℂ) * π⁻¹) := by
        rw [← hsplit (fun k => ℘[L₀] (w + ((k + 1 : ℕ) : ℂ) * π⁻¹))]
        congr 1
        · simp
        · refine Finset.sum_congr rfl fun k _ => ?_
          congr 1
          push_cast
          ring
      have hrhs : ℘[L₀] w + ∑ k ∈ Finset.Ico 1 p, ℘[L₀] (w + (k : ℂ) * π⁻¹) =
          ∑ k ∈ Finset.range p, ℘[L₀] (w + (k : ℂ) * π⁻¹) := by
        rw [← hsplit (fun k => ℘[L₀] (w + (k : ℂ) * π⁻¹))]
        simp
      rw [hlhs, hrhs]
      obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, (Nat.sub_add_cancel hp.one_le).symm⟩
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, add_zero]
      have hlast : ℘[L₀] (w + ((m + 1 : ℕ) : ℂ) * π⁻¹) = ℘[L₀] w :=
        L₀.weierstrassP_add_coe w ⟨((m + 1 : ℕ) : ℂ) * π⁻¹, hp_inv_mem⟩
      rw [hlast]
    simp only [Finset.sum_sub_distrib]
    linear_combination h_const_cancel
  have hper_inv : ∀ w : ℂ, F (w + π⁻¹) = F w := by
    intro w
    have hπ_mem : π⁻¹ ∈ L₁.lattice := by
      rw [cm_mem_inv_lattice_iff hp ht]
      exact ⟨1, hp.one_lt, by simp [π]⟩
    have hmem_iff : w + π⁻¹ ∈ L₁.lattice ↔ w ∈ L₁.lattice :=
      L₁.lattice.add_mem_iff_left hπ_mem
    by_cases hw : w ∈ L₁.lattice
    · simp [F, hw, hmem_iff.mpr hw]
    · have hw' : w + π⁻¹ ∉ L₁.lattice := mt hmem_iff.mp hw
      simp only [F, hw, hw', ↓reduceIte]
      rw [L₁.weierstrassP_add_coe w ⟨π⁻¹, hπ_mem⟩, hsum_shift w hw]
  have hper_L₀ : ∀ w : ℂ, ∀ l ∈ L₀.lattice, F (w + l) = F w := by
    intro w l hl
    have hl1 : l ∈ L₁.lattice := hL0_le hl
    have hmem_iff : w + l ∈ L₁.lattice ↔ w ∈ L₁.lattice :=
      L₁.lattice.add_mem_iff_left hl1
    by_cases hw : w ∈ L₁.lattice
    · simp [F, hw, hmem_iff.mpr hw]
    · have hw' : w + l ∉ L₁.lattice := mt hmem_iff.mp hw
      simp only [F, hw, hw', ↓reduceIte]
      rw [L₁.weierstrassP_add_coe w ⟨l, hl1⟩, L₀.weierstrassP_add_coe w ⟨l, hl⟩]
      congr 2
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [add_right_comm, L₀.weierstrassP_add_coe _ ⟨l, hl⟩]
  have hper_L₁ : ∀ w l : ℂ, l ∈ L₁.lattice → F (w + l) = F w := by
    intro w l hl
    obtain ⟨k, -, hlk⟩ := (cm_mem_inv_lattice_iff hp ht l).mp hl
    have hdecomp : w + l = (w + (k : ℂ) * π⁻¹) + (l - (k : ℂ) * π⁻¹) := by ring
    rw [hdecomp, hper_L₀ _ _ hlk]
    clear hdecomp hlk hl l
    induction k with
    | zero => simp
    | succ m ih =>
      rw [show w + ((m + 1 : ℕ) : ℂ) * π⁻¹ = (w + (m : ℂ) * π⁻¹) + π⁻¹ by push_cast; ring,
        hper_inv, ih]
  have hdiff0 : DifferentiableAt ℂ F 0 := by
    let g : ℂ → ℂ := fun w =>
      L₁.weierstrassPExcept 0 w - (L₀.weierstrassPExcept 0 w + ∑ k ∈ Finset.Ico 1 p,
        (℘[L₀] (w + (k : ℂ) * π⁻¹) - ℘[L₀] ((k : ℂ) * π⁻¹)))
    have hg_an : AnalyticAt ℂ g 0 := by
      have h1 : AnalyticAt ℂ (L₁.weierstrassPExcept 0) 0 := L₁.analyticAt_weierstrassPExcept 0
      have h2 : AnalyticAt ℂ (L₀.weierstrassPExcept 0) 0 := L₀.analyticAt_weierstrassPExcept 0
      have h3 : AnalyticAt ℂ (fun w => ∑ k ∈ Finset.Ico 1 p,
          (℘[L₀] (w + (k : ℂ) * π⁻¹) - ℘[L₀] ((k : ℂ) * π⁻¹))) 0 := by
        refine Finset.analyticAt_fun_sum _ fun k hk => ?_
        have hcomp : AnalyticAt ℂ (fun w => ℘[L₀] (w + (k : ℂ) * π⁻¹)) 0 := by
          have ha : AnalyticAt ℂ ℘[L₀] ((fun w : ℂ => w + (k : ℂ) * π⁻¹) 0) := by
            simpa using L₀.analyticOnNhd_weierstrassP ((k : ℂ) * π⁻¹) (hkp_notMem k hk)
          exact AnalyticAt.comp (g := ℘[L₀]) (f := fun w : ℂ => w + (k : ℂ) * π⁻¹) ha
            (analyticAt_id.add analyticAt_const)
        exact hcomp.sub analyticAt_const
      exact h1.sub (h2.add h3)
    refine hg_an.differentiableAt.congr_of_eventuallyEq ?_
    filter_upwards [L₁.compl_lattice_sdiff_singleton_mem_nhds 0] with w hw
    rcases eq_or_ne w 0 with rfl | hw0
    · simp [F, g]
    · have hwl : w ∉ L₁.lattice := fun h => hw ⟨h, hw0⟩
      simp only [F, hwl, ↓reduceIte, g]
      have h1 : L₁.weierstrassPExcept 0 w + 1 / w ^ 2 = ℘[L₁] w := by
        simpa using L₁.weierstrassPExcept_add ⟨0, zero_mem _⟩ w
      have h2 : L₀.weierstrassPExcept 0 w + 1 / w ^ 2 = ℘[L₀] w := by
        simpa using L₀.weierstrassPExcept_add ⟨0, zero_mem _⟩ w
      linear_combination h2 - h1
  have hdiff : Differentiable ℂ F := by
    intro z₀
    by_cases hz₀ : z₀ ∈ L₁.lattice
    · have hshift : (fun w => F (w - z₀)) = F := by
        funext w
        have : w = (w - z₀) + z₀ := by ring
        conv_rhs => rw [this, hper_L₁ _ _ hz₀]
      rw [← hshift]
      exact DifferentiableAt.comp (g := F) (f := fun w : ℂ => w - z₀) z₀
        (by simpa using hdiff0) (differentiableAt_id.sub (differentiableAt_const z₀))
    · have h1 : DifferentiableAt ℂ ℘[L₁] z₀ :=
        (L₁.analyticOnNhd_weierstrassP z₀ hz₀).differentiableAt
      have h2 : DifferentiableAt ℂ ℘[L₀] z₀ :=
        (L₀.analyticOnNhd_weierstrassP z₀ fun h => hz₀ (hL0_le h)).differentiableAt
      have h3 : DifferentiableAt ℂ (fun w => ∑ k ∈ Finset.Ico 1 p,
          (℘[L₀] (w + (k : ℂ) * π⁻¹) - ℘[L₀] ((k : ℂ) * π⁻¹))) z₀ := by
        refine DifferentiableAt.fun_sum fun k hk => ?_
        have hnot : z₀ + (k : ℂ) * π⁻¹ ∉ L₀.lattice := by
          intro hmem
          apply hz₀
          rw [cm_mem_inv_lattice_iff hp ht]
          have hk_le : k ≤ p := (Finset.mem_Ico.mp hk).2.le
          have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
          have hneg : z₀ - ((p - k : ℕ) : ℂ) * π⁻¹ ∈ L₀.lattice := by
            have heq : z₀ - ((p - k : ℕ) : ℂ) * π⁻¹ =
                (z₀ + (k : ℂ) * π⁻¹) - (p : ℂ) * π⁻¹ := by
              rw [Nat.cast_sub hk_le]; ring
            rw [heq]
            exact L₀.lattice.sub_mem hmem hp_inv_mem
          exact ⟨p - k, by omega, hneg⟩
        exact ((L₀.analyticOnNhd_weierstrassP _ hnot).differentiableAt.comp z₀
          (differentiableAt_id.add (differentiableAt_const _))).sub (differentiableAt_const _)
      refine (h1.sub (h2.add h3)).congr_of_eventuallyEq ?_
      filter_upwards [L₁.isClosed_lattice.isOpen_compl.mem_nhds hz₀] with w hw
      simp [F, show w ∉ L₁.lattice from hw]
  have hconst := hdiff.apply_eq_apply_of_bounded
    (IsZLattice.isCompact_range_of_periodic L₁.lattice F hdiff.continuous hper_L₁).isBounded z 0
  simp only [F, hz, zero_mem, ↓reduceIte] at hconst
  exact sub_eq_zero.mp hconst

/-- Analytic Vélu identity for `℘'` on the `p`-isogeny `L₀ ⊂ L₁ = π⁻¹ L₀`. -/
private lemma derivWeierstrassP_inv_smul_eq_sum {p : ℕ} (hp : p.Prime) {t : ℤ}
    (ht : t ^ 2 < 4 * (p : ℤ)) {z : ℂ}
    (hz : z ∉ ((Units.mk0 (cmTau ht : ℂ) (cmTau_ne_zero ht))⁻¹ • (cmTau ht).periodPair).lattice) :
    ℘'[(Units.mk0 (cmTau ht : ℂ) (cmTau_ne_zero ht))⁻¹ • (cmTau ht).periodPair] z =
      ℘'[(cmTau ht).periodPair] z + ∑ k ∈ Finset.Ico 1 p,
        ℘'[(cmTau ht).periodPair] (z + (k : ℂ) * (cmTau ht : ℂ)⁻¹) := by
  set π : ℂ := (cmTau ht : ℂ)
  set uπ : ℂˣ := Units.mk0 π (cmTau_ne_zero ht)
  set L₀ : PeriodPair := (cmTau ht).periodPair
  set L₁ : PeriodPair := uπ⁻¹ • L₀
  have hL0_le : L₀.lattice ≤ L₁.lattice := by
    intro w hw
    rw [cm_mem_inv_lattice_iff hp ht]
    exact ⟨0, hp.pos, by simpa using hw⟩
  have hp_inv_mem : (p : ℂ) * π⁻¹ ∈ L₀.lattice := by
    simpa using (cm_k_mul_inv_mem_lattice_iff ht p).mpr dvd_rfl
  have heq : ℘[L₁] =ᶠ[𝓝 z] fun w => ℘[L₀] w + ∑ k ∈ Finset.Ico 1 p,
      (℘[L₀] (w + (k : ℂ) * π⁻¹) - ℘[L₀] ((k : ℂ) * π⁻¹)) := by
    filter_upwards [L₁.isClosed_lattice.isOpen_compl.mem_nhds hz] with w hw
    exact weierstrassP_inv_smul_eq_sum hp ht hw
  have h1 : HasDerivAt ℘[L₁] (℘'[L₁] z) z := L₁.hasDerivAt_weierstrassP hz
  have h2 : HasDerivAt (fun w => ℘[L₀] w + ∑ k ∈ Finset.Ico 1 p,
      (℘[L₀] (w + (k : ℂ) * π⁻¹) - ℘[L₀] ((k : ℂ) * π⁻¹)))
      (℘'[L₀] z + ∑ k ∈ Finset.Ico 1 p, ℘'[L₀] (z + (k : ℂ) * π⁻¹)) z := by
    refine (L₀.hasDerivAt_weierstrassP (fun h => hz (hL0_le h))).add ?_
    refine HasDerivAt.fun_sum fun k hk => ?_
    have hnot : z + (k : ℂ) * π⁻¹ ∉ L₀.lattice := by
      intro hmem
      apply hz
      rw [cm_mem_inv_lattice_iff hp ht]
      have hk_le : k ≤ p := (Finset.mem_Ico.mp hk).2.le
      have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
      have hneg : z - ((p - k : ℕ) : ℂ) * π⁻¹ ∈ L₀.lattice := by
        have hsub : z - ((p - k : ℕ) : ℂ) * π⁻¹ =
            (z + (k : ℂ) * π⁻¹) - (p : ℂ) * π⁻¹ := by
          rw [Nat.cast_sub hk_le]; ring
        rw [hsub]
        exact L₀.lattice.sub_mem hmem hp_inv_mem
      exact ⟨p - k, by omega, hneg⟩
    exact ((L₀.hasDerivAt_weierstrassP hnot).comp_add_const z ((k : ℂ) * π⁻¹)).sub_const _
  exact (h1.congr_of_eventuallyEq heq.symm).unique h2

/-- The sum of `℘'(k π⁻¹)` over `1 ≤ k < p` vanishes by oddness of `℘'` and pairing `k ↔ p - k`. -/
private lemma sum_derivWeierstrassP_inv_eq_zero {p : ℕ} {t : ℤ}
    (ht : t ^ 2 < 4 * (p : ℤ)) :
    ∑ k ∈ Finset.Ico 1 p, ℘'[(cmTau ht).periodPair] ((k : ℂ) * (cmTau ht : ℂ)⁻¹) = 0 := by
  set π : ℂ := (cmTau ht : ℂ)
  set L₀ : PeriodPair := (cmTau ht).periodPair
  have hp_inv_mem : (p : ℂ) * π⁻¹ ∈ L₀.lattice := by
    simpa using (cm_k_mul_inv_mem_lattice_iff ht p).mpr dvd_rfl
  have hneg : ∑ k ∈ Finset.Ico 1 p, ℘'[L₀] ((k : ℂ) * π⁻¹) =
      -(∑ k ∈ Finset.Ico 1 p, ℘'[L₀] ((k : ℂ) * π⁻¹)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_nbij (fun k => p - k) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_Ico] at hk ⊢
      omega
    · intro a ha b hb hab
      rw [Finset.mem_coe, Finset.mem_Ico] at ha hb
      dsimp only at hab
      omega
    · intro b hb
      rw [Finset.mem_coe, Finset.mem_Ico] at hb
      exact ⟨p - b, Finset.mem_coe.mpr (Finset.mem_Ico.mpr (by omega)), by dsimp only; omega⟩
    · intro k hk
      rw [Finset.mem_Ico] at hk
      have heq : ((p - k : ℕ) : ℂ) * π⁻¹ = -((k : ℂ) * π⁻¹) + (p : ℂ) * π⁻¹ := by
        rw [Nat.cast_sub hk.2.le]; ring
      rw [heq, L₀.derivWeierstrassP_add_coe _ ⟨(p : ℂ) * π⁻¹, hp_inv_mem⟩,
        L₀.derivWeierstrassP_neg, neg_neg]
  have h2 : (2 : ℂ) * (∑ k ∈ Finset.Ico 1 p, ℘'[L₀] ((k : ℂ) * π⁻¹)) = 0 := by
    linear_combination hneg
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-- A function in `W.FunctionField` that has valuation `< 1` at infinitely many rational places
must vanish. -/
private lemma eq_zero_of_infinite_valuation_lt_one {F : Type*} [Field F]
    {W : WeierstrassCurve.Affine F} [W.IsElliptic] {f : W.FunctionField}
    (hinf : { P : W.Point | (W.pointEquivDegreeOnePlace P).1.valuation f < 1 }.Infinite) :
    f = 0 := by
  classical
  by_contra hf
  let D := Divisor.zeros W.isFunctionField (Units.mk0 f hf)
  have hsub : (fun P : W.Point => (W.pointEquivDegreeOnePlace P).1) ''
      { P : W.Point | (W.pointEquivDegreeOnePlace P).1.valuation f < 1 } ⊆ (D.support : Set _) := by
    rintro v ⟨P, hP, rfl⟩
    rw [Finset.mem_coe, Divisor.mem_support_zeros_iff]
    set w := (W.pointEquivDegreeOnePlace P).1
    have hP' : w.valuation f < 1 := hP
    have hord := (w.ord_eq_iff_valuation_eq_exp_neg hf).mp rfl
    rw [hord, ← WithZero.exp_zero, WithZero.exp_lt_exp] at hP'
    change 0 < w.ord f
    omega
  have hinj : Function.Injective (fun P : W.Point => (W.pointEquivDegreeOnePlace P).1) :=
    fun _ _ h => (W.pointEquivDegreeOnePlace).injective (Subtype.ext h)
  exact (hinf.image hinj.injOn) (D.support.finite_toSet.subset hsub)

/-- Action of a pure scaling variable-change isogeny `⟨u, 0, 0, 0⟩` on affine points. -/
private lemma pointMap_variableChangeIsogeny_mk_u_some {F : Type*} [Field F] [DecidableEq F]
    {W₁ W₂ : WeierstrassCurve.Affine F} [W₁.IsElliptic] [W₂.IsElliptic]
    (u : Fˣ) (h : (⟨u, 0, 0, 0⟩ : VariableChange F) • W₁ = W₂)
    {x y : F} (hP : W₁.Nonsingular x y)
    (hQ : W₂.Nonsingular ((u : F)⁻¹ ^ 2 * x) ((u : F)⁻¹ ^ 3 * y)) :
    (Isogeny.Hom.ofIsogeny (Isogeny.variableChangeIsogeny ⟨u, 0, 0, 0⟩ h)).pointMap
        (.some x y hP) = .some ((u : F)⁻¹ ^ 2 * x) ((u : F)⁻¹ ^ 3 * y) hQ := by
  rw [Isogeny.Hom.pointMap_eq_iff, Isogeny.Hom.tautologicalPoint_ofIsogeny,
    Isogeny.tautologicalPoint_eq_map_genericPoint, Affine.genericPoint_eq_some,
    Affine.Point.map_some, Affine.Point.equivBaseChangeSelf_some,
    Affine.some_sub_baseChange_mem_polePoints_iff]
  set v := (W₁.pointEquivDegreeOnePlace (.some x y hP)).1
  have hvx : v.valuation (W₁.genericX - algebraMap F W₁.FunctionField x) < 1 := by
    dsimp only [v]
    rw [Affine.coe_pointEquivDegreeOnePlace_some]
    exact Affine.valuation_pointPlace_genericX_sub_lt_one W₁ hP.1
  have hvy : v.valuation (W₁.genericY - algebraMap F W₁.FunctionField y) < 1 := by
    dsimp only [v]
    rw [Affine.coe_pointEquivDegreeOnePlace_some]
    exact Affine.valuation_pointPlace_genericY_sub_lt_one W₁ hP.1
  have hpbX : (Isogeny.variableChangeIsogeny ⟨u, 0, 0, 0⟩ h).fieldPullback W₂.genericX =
      algebraMap F W₁.FunctionField ((u : F)⁻¹ ^ 2) * W₁.genericX := by
    rw [Affine.genericX_def, Isogeny.fieldPullback_algebraMap,
      Isogeny.variableChangeIsogeny_pullback, Isogeny.variableChangePullback_apply,
      Affine.CoordinateRing.mk, AdjoinRoot.mk_C,
      Affine.CoordinateRing.variableChangeEquiv_symm_of_X]
    simp only [VariableChange.inv_def, Units.val_inv_eq_inv_val, map_mul, map_pow,
      map_zero, neg_zero, zero_mul, add_zero, ← IsScalarTower.algebraMap_apply]
    rw [Affine.genericX_def, Affine.CoordinateRing.mk, AdjoinRoot.mk_C]
  have hpbY : (Isogeny.variableChangeIsogeny ⟨u, 0, 0, 0⟩ h).fieldPullback W₂.genericY =
      algebraMap F W₁.FunctionField ((u : F)⁻¹ ^ 3) * W₁.genericY := by
    rw [Affine.genericY_def, Isogeny.fieldPullback_algebraMap,
      Isogeny.variableChangeIsogeny_pullback, Isogeny.variableChangePullback_apply,
      Affine.CoordinateRing.mk, AdjoinRoot.mk_X,
      Affine.CoordinateRing.variableChangeEquiv_symm_root]
    simp only [VariableChange.inv_def, Units.val_inv_eq_inv_val, map_mul, map_pow,
      map_zero, neg_zero, sub_self, zero_mul, mul_zero, add_zero, ← IsScalarTower.algebraMap_apply]
    rw [Affine.genericY_def, Affine.CoordinateRing.mk, AdjoinRoot.mk_X]
  constructor
  · rw [hpbX, map_mul, ← mul_sub, map_mul]
    exact (mul_le_of_le_one_left' (Valuation.IsTrivialOn.valuation_algebraMap_le_one _ _)).trans_lt
      hvx
  · rw [hpbY, map_mul, ← mul_sub, map_mul]
    exact (mul_le_of_le_one_left' (Valuation.IsTrivialOn.valuation_algebraMap_le_one _ _)).trans_lt
      hvy

/-- **Step 1 (Existence of complex CM curve)**: For any prime `p` and integer `t` with `t² < 4p`,
the complex elliptic curve `E = (cmTau ht).periodPair.weierstrassCurve` admits an endomorphism
`φ_π` of degree `p` satisfying `φ_π² - t φ_π + p = 0`. -/
theorem exists_complex_cm_curve {p : ℕ} (hp : p.Prime) {t : ℤ} (ht : t ^ 2 < 4 * (p : ℤ)) :
    ∃ (E : WeierstrassCurve ℂ) (_ : E.IsElliptic) (φ : Isogeny E.toAffine E.toAffine),
      φ.degree = p ∧
      (Isogeny.Hom.ofIsogeny φ) ^ 2 - t • Isogeny.Hom.ofIsogeny φ + (p : ℤ) • 1 = 0 := by
  classical
  set π : ℂ := (cmTau ht : ℂ)
  set uπ : ℂˣ := Units.mk0 π (cmTau_ne_zero ht)
  set L₀ : PeriodPair := (cmTau ht).periodPair
  set L₁ : PeriodPair := uπ⁻¹ • L₀
  set E : WeierstrassCurve ℂ := L₀.weierstrassCurve
  set E₁ : WeierstrassCurve ℂ := L₁.weierstrassCurve
  have hπ0 : π ≠ 0 := cmTau_ne_zero ht
  have hL0_le : L₀.lattice ≤ L₁.lattice := by
    intro w hw
    rw [cm_mem_inv_lattice_iff hp ht]
    exact ⟨0, hp.pos, by simpa using hw⟩
  have hp_inv_mem : (p : ℂ) * π⁻¹ ∈ L₀.lattice := by
    simpa using (cm_k_mul_inv_mem_lattice_iff ht p).mpr dvd_rfl
  let eSelf : E.toAffine.Point ≃+ (E.toAffine⁄ℂ).toAffine.Point :=
    Affine.Point.equivBaseChangeSelf E.toAffine
  let Q : ℕ → (E.toAffine⁄ℂ).toAffine.Point :=
    fun k => eSelf (L₀.weierstrassPoint ((k : ℂ) * π⁻¹))
  let Φ : AddSubgroup (E.toAffine⁄ℂ).toAffine.Point := AddSubgroup.zmultiples (Q 1)
  have hQ_zsmul : ∀ n : ℤ, n • Q 1 = eSelf (L₀.weierstrassPoint ((n : ℂ) * π⁻¹)) := by
    intro n
    rw [← map_zsmul]
    congr 1
    have h1 := L₀.weierstrassPointHom.map_zsmul n π⁻¹
    simpa [zsmul_eq_mul] using h1.symm
  have hQ_mem : ∀ k : ℕ, Q k ∈ Φ := by
    intro k
    refine ⟨(k : ℤ), ?_⟩
    simpa [Q] using hQ_zsmul (k : ℤ)
  have hΦ_eq_Q : ∀ R ∈ Φ, ∃ k : Fin p, R = Q k.1 := by
    rintro R ⟨n, rfl⟩
    let r : ℤ := n % (p : ℤ)
    have hr_nn : 0 ≤ r := Int.emod_nonneg n (Nat.cast_ne_zero.mpr hp.ne_zero)
    have hr_lt : r < (p : ℤ) := Int.emod_lt_of_pos n (Nat.cast_pos.mpr hp.pos)
    refine ⟨⟨r.toNat, by omega⟩, ?_⟩
    dsimp only
    rw [hQ_zsmul]
    congr 1
    have hdiff : ((n : ℂ) * π⁻¹) - ((r.toNat : ℕ) : ℂ) * π⁻¹ ∈ L₀.lattice := by
      have hdvd : (p : ℤ) ∣ n - (r.toNat : ℕ) := by
        have h1 : ((r.toNat : ℕ) : ℤ) = r := Int.toNat_of_nonneg hr_nn
        have h2 : n - r = (p : ℤ) * (n / (p : ℤ)) := by
          dsimp [r]
          linarith [Int.emod_add_mul_ediv n (p : ℤ)]
        exact ⟨n / (p : ℤ), by linarith⟩
      have h1 := (cm_k_mul_inv_mem_lattice_iff ht (n - (r.toNat : ℕ))).mpr hdvd
      rw [Int.cast_sub, Int.cast_natCast, sub_mul] at h1
      exact h1
    have heq : (n : ℂ) * π⁻¹ = ((r.toNat : ℕ) : ℂ) * π⁻¹ +
        ((n : ℂ) * π⁻¹ - ((r.toNat : ℕ) : ℂ) * π⁻¹) := by ring
    rw [heq, L₀.weierstrassPoint_add_coe _ ⟨_, hdiff⟩]
  have hQ_inj : Function.Injective (fun k : Fin p => (⟨Q k.1, hQ_mem k.1⟩ : Φ)) := by
    intro a b hab
    have h1 : L₀.weierstrassPoint ((a.1 : ℂ) * π⁻¹) = L₀.weierstrassPoint ((b.1 : ℂ) * π⁻¹) :=
      eSelf.injective (congrArg Subtype.val hab)
    have h2 : L₀.weierstrassPoint ((((a.1 : ℤ) - (b.1 : ℤ) : ℤ) : ℂ) * π⁻¹) = 0 := by
      have hsub : ((((a.1 : ℤ) - (b.1 : ℤ) : ℤ) : ℂ) * π⁻¹) =
          (a.1 : ℂ) * π⁻¹ + -((b.1 : ℂ) * π⁻¹) := by push_cast; ring
      rw [hsub, L₀.weierstrassPoint_add, L₀.weierstrassPoint_neg, h1, add_neg_cancel]
    have hdvd : (p : ℤ) ∣ (a.1 : ℤ) - (b.1 : ℤ) :=
      (cm_k_mul_inv_mem_lattice_iff ht _).mp (L₀.weierstrassPoint_eq_zero_iff.mp h2)
    obtain ⟨m, hm⟩ := hdvd
    have : a.1 = b.1 := by
      have ha : (a.1 : ℤ) < (p : ℤ) := Int.ofNat_lt.mpr a.2
      have hb : (b.1 : ℤ) < (p : ℤ) := Int.ofNat_lt.mpr b.2
      have hm0 : m = 0 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
      subst hm0
      omega
    exact Fin.ext this
  let eΦ : Fin p ≃ Φ :=
    Equiv.ofBijective (fun k : Fin p => ⟨Q k.1, hQ_mem k.1⟩)
      ⟨hQ_inj, fun ⟨R, hR⟩ => by
        obtain ⟨k, rfl⟩ := hΦ_eq_Q R hR
        exact ⟨k, rfl⟩⟩
  have hΦ_fin : Finite Φ := Finite.of_equiv (Fin p) eΦ
  let _ : Fintype Φ := Fintype.ofFinite Φ
  have hΦ_card : Nat.card Φ = p := by
    rw [Nat.card_congr eΦ.symm, Nat.card_fin]
  have hkp_notMem : ∀ k ∈ Finset.Ico 1 p, (k : ℂ) * π⁻¹ ∉ L₀.lattice := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    have hnot : ¬ (p : ℤ) ∣ (k : ℤ) := by
      intro hd
      have hd' : p ∣ k := Int.natCast_dvd_natCast.mp hd
      exact Nat.not_dvd_of_pos_of_lt (by omega) hk.2 hd'
    simpa using (cm_k_mul_inv_mem_lattice_iff ht k).not.mpr hnot
  -- Evaluate `veluX` and `veluY` at every `P = L₀.weierstrassPoint z` with `z ∉ L₁.lattice`.
  have hvelu_val : ∀ z ∉ L₁.lattice,
      let v := (E.toAffine.pointEquivDegreeOnePlace (L₀.weierstrassPoint z)).1
      v.valuation (Affine.veluX E.toAffine Φ - algebraMap ℂ _ (℘[L₁] z)) < 1 ∧
      v.valuation (Affine.veluY E.toAffine Φ - algebraMap ℂ _ (℘'[L₁] z / 2)) < 1 := by
    intro z hz
    set P := L₀.weierstrassPoint z
    set v := (E.toAffine.pointEquivDegreeOnePlace P).1
    have hnot_zk : ∀ k : ℕ, k < p → z + (k : ℂ) * π⁻¹ ∉ L₀.lattice := by
      intro k hk hmem
      apply hz
      rw [cm_mem_inv_lattice_iff hp ht]
      rcases eq_or_ne k 0 with rfl | hk0
      · exact ⟨0, hp.pos, by simpa using hmem⟩
      · have hneg : z - ((p - k : ℕ) : ℂ) * π⁻¹ ∈ L₀.lattice := by
          have hsub : z - ((p - k : ℕ) : ℂ) * π⁻¹ =
              (z + (k : ℂ) * π⁻¹) - (p : ℂ) * π⁻¹ := by
            rw [Nat.cast_sub hk.le]; ring
          rw [hsub]
          exact L₀.lattice.sub_mem hmem hp_inv_mem
        exact ⟨p - k, by omega, hneg⟩
    have htermX : ∀ k : ℕ, k < p →
        v.valuation (Affine.translation E.toAffine (Q k) E.toAffine.genericX -
          algebraMap ℂ _ (℘[L₀] (z + (k : ℂ) * π⁻¹))) < 1 := by
      intro k hk
      set σ := Affine.translation E.toAffine (Q k)
      have hcomm : σ (E.toAffine.genericX - algebraMap ℂ _ (℘[L₀] (z + (k : ℂ) * π⁻¹))) =
          Affine.translation E.toAffine (Q k) E.toAffine.genericX -
          algebraMap ℂ _ (℘[L₀] (z + (k : ℂ) * π⁻¹)) := by
        rw [map_sub, AlgEquiv.commutes]
      rw [← hcomm]
      have hsmul : (σ⁻¹ • v).valuation
          (E.toAffine.genericX - algebraMap ℂ _ (℘[L₀] (z + (k : ℂ) * π⁻¹))) =
          v.valuation (σ (E.toAffine.genericX - algebraMap ℂ _ (℘[L₀] (z + (k : ℂ) * π⁻¹)))) := by
        simp [Place.valuation_smul, AlgEquiv.aut_inv, AlgEquiv.symm_symm]
      rw [← hsmul]
      have hinv : σ⁻¹ = Affine.translation E.toAffine
          (eSelf (-(L₀.weierstrassPoint ((k : ℂ) * π⁻¹)))) := by
        rw [show σ⁻¹ = Affine.translation E.toAffine (-(Q k)) from
          (Affine.translation_neg E.toAffine (Q k)).symm, map_neg]
      rw [hinv, Affine.translation_smul_pointEquivDegreeOnePlace, sub_neg_eq_add,
        ← L₀.weierstrassPoint_add, L₀.weierstrassPoint_of_notMem (hnot_zk k hk),
        Affine.coe_pointEquivDegreeOnePlace_some]
      exact Affine.valuation_pointPlace_genericX_sub_lt_one E.toAffine
        (L₀.equation_weierstrassP (hnot_zk k hk))
    have htermY : ∀ k : ℕ, k < p →
        v.valuation (Affine.translation E.toAffine (Q k) E.toAffine.genericY -
          algebraMap ℂ _ (℘'[L₀] (z + (k : ℂ) * π⁻¹) / 2)) < 1 := by
      intro k hk
      set σ := Affine.translation E.toAffine (Q k)
      have hcomm : σ (E.toAffine.genericY - algebraMap ℂ _ (℘'[L₀] (z + (k : ℂ) * π⁻¹) / 2)) =
          Affine.translation E.toAffine (Q k) E.toAffine.genericY -
          algebraMap ℂ _ (℘'[L₀] (z + (k : ℂ) * π⁻¹) / 2) := by
        rw [map_sub, AlgEquiv.commutes]
      rw [← hcomm]
      have hsmul : (σ⁻¹ • v).valuation
          (E.toAffine.genericY - algebraMap ℂ _ (℘'[L₀] (z + (k : ℂ) * π⁻¹) / 2)) =
          v.valuation
            (σ (E.toAffine.genericY - algebraMap ℂ _ (℘'[L₀] (z + (k : ℂ) * π⁻¹) / 2))) := by
        simp [Place.valuation_smul, AlgEquiv.aut_inv, AlgEquiv.symm_symm]
      rw [← hsmul]
      have hinv : σ⁻¹ = Affine.translation E.toAffine
          (eSelf (-(L₀.weierstrassPoint ((k : ℂ) * π⁻¹)))) := by
        rw [show σ⁻¹ = Affine.translation E.toAffine (-(Q k)) from
          (Affine.translation_neg E.toAffine (Q k)).symm, map_neg]
      rw [hinv, Affine.translation_smul_pointEquivDegreeOnePlace, sub_neg_eq_add,
        ← L₀.weierstrassPoint_add, L₀.weierstrassPoint_of_notMem (hnot_zk k hk),
        Affine.coe_pointEquivDegreeOnePlace_some]
      exact Affine.valuation_pointPlace_genericY_sub_lt_one E.toAffine
        (L₀.equation_weierstrassP (hnot_zk k hk))
    have hsplit : ∀ f : ℕ → ℂ,
        f 0 + ∑ k ∈ Finset.Ico 1 p, f k = ∑ k ∈ Finset.range p, f k := by
      intro f
      rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot hp.pos]
    have hxCoord_Q : ∀ k : ℕ, k < p →
        Affine.Point.xCoord (Q k) = if k = 0 then 0 else ℘[L₀] ((k : ℂ) * π⁻¹) := by
      intro k hk
      by_cases hk0 : k = 0
      · subst hk0
        simp [Q, eSelf]
      · have hmem : k ∈ Finset.Ico 1 p := Finset.mem_Ico.mpr ⟨by omega, hk⟩
        simp [Q, eSelf, hk0, L₀.weierstrassPoint_of_notMem (hkp_notMem k hmem)]
    have hyCoord_Q : ∀ k : ℕ, k < p →
        Affine.Point.yCoord (Q k) = if k = 0 then 0 else ℘'[L₀] ((k : ℂ) * π⁻¹) / 2 := by
      intro k hk
      by_cases hk0 : k = 0
      · subst hk0
        simp [Q, eSelf]
      · have hmem : k ∈ Finset.Ico 1 p := Finset.mem_Ico.mpr ⟨by omega, hk⟩
        simp [Q, eSelf, hk0, L₀.weierstrassPoint_of_notMem (hkp_notMem k hmem)]
    have hsum_val_lt : ∀ (s : Finset (Fin p)) (g : Fin p → E.toAffine.FunctionField),
        (∀ i ∈ s, v.valuation (g i) < 1) → v.valuation (∑ i ∈ s, g i) < 1 := by
      intro s g hg
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        exact v.valuation.map_add_lt (hg a (Finset.mem_insert_self a s))
          (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))
    have heΦ_apply : ∀ i : Fin p, (eΦ i : (E.toAffine⁄ℂ).toAffine.Point) = Q i.1 := fun _ => rfl
    constructor
    · have hXeq : Affine.veluX E.toAffine Φ - algebraMap ℂ _ (℘[L₁] z) =
          ∑ i : Fin p, (Affine.translation E.toAffine (Q i.1) E.toAffine.genericX -
            algebraMap ℂ _ (℘[L₀] (z + (i.1 : ℂ) * π⁻¹))) := by
        rw [Affine.veluX_def, ← eΦ.sum_comp, ← eΦ.sum_comp]
        have h℘ : ℘[L₁] z = ℘[L₀] z + ∑ k ∈ Finset.Ico 1 p,
            (℘[L₀] (z + (k : ℂ) * π⁻¹) - ℘[L₀] ((k : ℂ) * π⁻¹)) :=
          weierstrassP_inv_smul_eq_sum hp ht hz
        have hconst : ∑ i : Fin p, Affine.Point.xCoord (Q i.1) =
            ∑ k ∈ Finset.Ico 1 p, ℘[L₀] ((k : ℂ) * π⁻¹) := by
          rw [Fin.sum_univ_eq_sum_range (fun k => Affine.Point.xCoord (Q k)),
            ← hsplit (fun k => Affine.Point.xCoord (Q k))]
          rw [hxCoord_Q 0 hp.pos]
          simp only [↓reduceIte, zero_add]
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [hxCoord_Q k (Finset.mem_Ico.mp hk).2]
          have : k ≠ 0 := by have := (Finset.mem_Ico.mp hk).1; omega
          simp [this]
        have hsum_℘ : ∑ i : Fin p, ℘[L₀] (z + (i.1 : ℂ) * π⁻¹) =
            ℘[L₀] z + ∑ k ∈ Finset.Ico 1 p, ℘[L₀] (z + (k : ℂ) * π⁻¹) := by
          rw [Fin.sum_univ_eq_sum_range (fun k => ℘[L₀] (z + (k : ℂ) * π⁻¹)),
            ← hsplit (fun k => ℘[L₀] (z + (k : ℂ) * π⁻¹))]
          simp
        simp only [heΦ_apply, Finset.sum_sub_distrib, ← map_sum]
        rw [hconst, hsum_℘, h℘, Finset.sum_sub_distrib, map_add, map_add, map_sub]
        ring
      rw [hXeq]
      exact hsum_val_lt Finset.univ _ fun i _ => htermX i.1 i.2
    · have hYeq : Affine.veluY E.toAffine Φ - algebraMap ℂ _ (℘'[L₁] z / 2) =
          ∑ i : Fin p, (Affine.translation E.toAffine (Q i.1) E.toAffine.genericY -
            algebraMap ℂ _ (℘'[L₀] (z + (i.1 : ℂ) * π⁻¹) / 2)) := by
        rw [Affine.veluY_def, ← eΦ.sum_comp, ← eΦ.sum_comp]
        have h℘' := derivWeierstrassP_inv_smul_eq_sum hp ht hz
        have hconst : ∑ i : Fin p, Affine.Point.yCoord (Q i.1) = 0 := by
          rw [Fin.sum_univ_eq_sum_range (fun k => Affine.Point.yCoord (Q k)),
            ← hsplit (fun k => Affine.Point.yCoord (Q k))]
          rw [hyCoord_Q 0 hp.pos]
          simp only [↓reduceIte, zero_add]
          have hsum_eq : ∑ k ∈ Finset.Ico 1 p, Affine.Point.yCoord (Q k) =
              (∑ k ∈ Finset.Ico 1 p, ℘'[L₀] ((k : ℂ) * π⁻¹)) / 2 := by
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun k hk => ?_
            rw [hyCoord_Q k (Finset.mem_Ico.mp hk).2]
            have : k ≠ 0 := by have := (Finset.mem_Ico.mp hk).1; omega
            simp [this]
          rw [hsum_eq, sum_derivWeierstrassP_inv_eq_zero ht, zero_div]
        have hsum_℘' : ∑ i : Fin p, ℘'[L₀] (z + (i.1 : ℂ) * π⁻¹) / 2 =
            ℘'[L₁] z / 2 := by
          rw [Fin.sum_univ_eq_sum_range (fun k => ℘'[L₀] (z + (k : ℂ) * π⁻¹) / 2),
            ← hsplit (fun k => ℘'[L₀] (z + (k : ℂ) * π⁻¹) / 2)]
          simp only [Nat.cast_zero, zero_mul, add_zero, ← Finset.sum_div, ← add_div]
          rw [h℘']
        simp only [heΦ_apply, Finset.sum_sub_distrib, ← map_sum]
        rw [hconst, map_zero, sub_zero, hsum_℘']
      rw [hYeq]
      exact hsum_val_lt Finset.univ _ fun i _ => htermY i.1 i.2
  -- Deduce `E₁ = veluCurve E.toAffine Φ`.
  have hvelu_eq : (E₁.baseChange E.toAffine.FunctionField).toAffine.Equation
      (Affine.veluX E.toAffine Φ) (Affine.veluY E.toAffine Φ) := by
    rw [Affine.equation_baseChange_iff]
    simp only [E₁, PeriodPair.weierstrassCurve_a₁, PeriodPair.weierstrassCurve_a₂,
      PeriodPair.weierstrassCurve_a₃, map_zero, zero_mul, add_zero]
    set δ : E.toAffine.FunctionField :=
      Affine.veluY E.toAffine Φ ^ 2 - Affine.veluX E.toAffine Φ ^ 3 -
      algebraMap ℂ _ E₁.a₄ * Affine.veluX E.toAffine Φ - algebraMap ℂ _ E₁.a₆
    suffices hδ : δ = 0 by linear_combination hδ
    apply eq_zero_of_infinite_valuation_lt_one
    have hinf_compl : { P : E.toAffine.Point | eSelf P ∉ Φ }.Infinite := by
      have hfin_pre : { P : E.toAffine.Point | eSelf P ∈ Φ }.Finite :=
        (Set.finite_coe_iff.mp hΦ_fin).preimage eSelf.injective.injOn
      intro hfin
      exact Set.infinite_univ ((hfin.union hfin_pre).subset fun P _ => by
        by_cases h : eSelf P ∈ Φ
        · exact Or.inr h
        · exact Or.inl h)
    refine hinf_compl.mono fun P hP => ?_
    obtain ⟨z, rfl⟩ := L₀.weierstrassPoint_surjective P
    have hz : z ∉ L₁.lattice := by
      intro hmem
      obtain ⟨k, hk, hzk⟩ := (cm_mem_inv_lattice_iff hp ht z).mp hmem
      apply hP
      have heq : z = (k : ℂ) * π⁻¹ + (z - (k : ℂ) * π⁻¹) := by ring
      rw [heq, L₀.weierstrassPoint_add_coe _ ⟨_, hzk⟩]
      exact hQ_mem k
    obtain ⟨hvx, hvy⟩ := hvelu_val z hz
    set v := (E.toAffine.pointEquivDegreeOnePlace (L₀.weierstrassPoint z)).1
    set x₁ := algebraMap ℂ E.toAffine.FunctionField (℘[L₁] z)
    set y₁ := algebraMap ℂ E.toAffine.FunctionField (℘'[L₁] z / 2)
    set dx := Affine.veluX E.toAffine Φ - x₁
    set dy := Affine.veluY E.toAffine Φ - y₁
    have heq₁ : y₁ ^ 2 - x₁ ^ 3 - algebraMap ℂ _ E₁.a₄ * x₁ - algebraMap ℂ _ E₁.a₆ = 0 := by
      have h1 := (Affine.equation_iff ..).mp (L₁.equation_weierstrassP hz)
      simp only [PeriodPair.weierstrassCurve_a₁, PeriodPair.weierstrassCurve_a₂,
        PeriodPair.weierstrassCurve_a₃, zero_mul, add_zero] at h1
      have h2 : (℘'[L₁] z / 2) ^ 2 - (℘[L₁] z) ^ 3 - E₁.a₄ * (℘[L₁] z) - E₁.a₆ = 0 := by
        linear_combination h1
      simpa only [x₁, y₁, map_sub, map_pow, map_mul, map_zero] using
        congrArg (algebraMap ℂ E.toAffine.FunctionField) h2
    have hδ_eq : δ = dy * (2 * y₁ + dy) -
        dx * (3 * x₁ ^ 2 + 3 * x₁ * dx + dx ^ 2 + algebraMap ℂ _ E₁.a₄) := by
      have hx : Affine.veluX E.toAffine Φ = x₁ + dx := by simp [dx]
      have hy : Affine.veluY E.toAffine Φ = y₁ + dy := by simp [dy]
      dsimp only [δ]
      rw [hx, hy]
      linear_combination heq₁
    have hc : ∀ c : ℂ, v.valuation (algebraMap ℂ E.toAffine.FunctionField c) ≤ 1 :=
      Valuation.IsTrivialOn.valuation_algebraMap_le_one _
    have hv2 : v.valuation (2 : E.toAffine.FunctionField) ≤ 1 := by
      simpa only [map_ofNat] using hc 2
    have hv3 : v.valuation (3 : E.toAffine.FunctionField) ≤ 1 := by
      simpa only [map_ofNat] using hc 3
    have hterm1 : v.valuation (dy * (2 * y₁ + dy)) < 1 := by
      rw [map_mul]
      refine (mul_le_of_le_one_right' ?_).trans_lt hvy
      refine v.valuation.map_add_le ?_ hvy.le
      rw [map_mul]
      exact mul_le_one' hv2 (hc _)
    have hterm2 : v.valuation
        (dx * (3 * x₁ ^ 2 + 3 * x₁ * dx + dx ^ 2 + algebraMap ℂ _ E₁.a₄)) < 1 := by
      rw [map_mul]
      refine (mul_le_of_le_one_right' ?_).trans_lt hvx
      refine v.valuation.map_add_le
        (v.valuation.map_add_le (v.valuation.map_add_le ?_ ?_) ?_) (hc _)
      · rw [map_mul, map_pow]
        exact mul_le_one' hv3 (pow_le_one' (hc _) 2)
      · rw [map_mul, map_mul]
        exact mul_le_one' (mul_le_one' hv3 (hc _)) hvx.le
      · rw [map_pow]
        exact pow_le_one' hvx.le 2
    rw [hδ_eq]
    exact v.valuation.map_sub_lt hterm1 hterm2
  have hE₁_eq : E₁ = Affine.veluCurve E.toAffine Φ :=
    Affine.eq_veluCurve_of_equation E.toAffine Φ hvelu_eq
  -- Compose `veluIsogeny E Φ` with the rescaling `⟨uπ, 0, 0, 0⟩ : E₁ → E`.
  have hsmul : (⟨uπ, 0, 0, 0⟩ : VariableChange ℂ) • (Affine.veluCurve E.toAffine Φ).toAffine =
      E.toAffine := by
    rw [← hE₁_eq]
    have hL : L₀.weierstrassCurve = (⟨uπ, 0, 0, 0⟩ : VariableChange ℂ) • L₁.weierstrassCurve := by
      have : L₀ = uπ • L₁ := by simp [L₁]
      conv_lhs => rw [this, PeriodPair.weierstrassCurve_smul]
    exact congrArg WeierstrassCurve.toAffine hL.symm
  let φ : Isogeny E.toAffine E.toAffine :=
    (Isogeny.variableChangeIsogeny ⟨uπ, 0, 0, 0⟩ hsmul).comp (Affine.veluIsogeny E.toAffine Φ)
  have hdeg : φ.degree = p := by
    simp only [φ, Isogeny.degree_comp, Isogeny.degree_variableChangeIsogeny,
      Affine.degree_veluIsogeny, one_mul, hΦ_card]
  have hact_off : ∀ z ∉ L₁.lattice,
      (Isogeny.Hom.ofIsogeny φ).pointMap (L₀.weierstrassPoint z) =
        L₀.weierstrassPoint (π * z) := by
    intro z hz
    have hvelu_pt : (Isogeny.Hom.ofIsogeny (Affine.veluIsogeny E.toAffine Φ)).pointMap
        (L₀.weierstrassPoint z) =
        .some (℘[L₁] z) (℘'[L₁] z / 2) (hE₁_eq ▸ L₁.nonsingular_weierstrassP hz) := by
      rw [Isogeny.Hom.pointMap_eq_iff, Isogeny.Hom.tautologicalPoint_ofIsogeny,
        Isogeny.tautologicalPoint_eq_map_genericPoint, Affine.genericPoint_eq_some,
        Affine.Point.map_some, Affine.Point.equivBaseChangeSelf_some,
        Affine.some_sub_baseChange_mem_polePoints_iff,
        Affine.fieldPullback_veluIsogeny_genericX, Affine.fieldPullback_veluIsogeny_genericY]
      exact hvelu_val z hz
    have hπz_notMem : π * z ∉ L₀.lattice := by
      intro hmem
      apply hz
      have h1 := (PeriodPair.mul_mem_lattice_smul_iff (c := uπ⁻¹) (L := L₀) (x := π * z)).mpr hmem
      simpa [L₁, uπ, inv_mul_cancel_left₀ hπ0] using h1
    have hL0_eq : L₀ = uπ • L₁ := by simp [L₁]
    have hx_eq : ((uπ : ℂ)⁻¹ ^ 2) * ℘[L₁] z = ℘[L₀] (π * z) := by
      have h1 := PeriodPair.weierstrassP_smul (c := uπ) (L := L₁) z
      rw [← hL0_eq] at h1
      simp only [uπ, Units.val_mk0] at h1 ⊢
      rw [h1, div_eq_inv_mul, inv_pow]
    have hy_eq : ((uπ : ℂ)⁻¹ ^ 3) * (℘'[L₁] z / 2) = ℘'[L₀] (π * z) / 2 := by
      have h1 := PeriodPair.derivWeierstrassP_smul (c := uπ) (L := L₁) z
      rw [← hL0_eq] at h1
      simp only [uπ, Units.val_mk0] at h1 ⊢
      rw [h1]
      field_simp
    rw [show Isogeny.Hom.ofIsogeny φ =
        (Isogeny.Hom.ofIsogeny (Isogeny.variableChangeIsogeny ⟨uπ, 0, 0, 0⟩ hsmul)).comp
          (Isogeny.Hom.ofIsogeny (Affine.veluIsogeny E.toAffine Φ)) from
        (Isogeny.Hom.ofIsogeny_comp_ofIsogeny _ _).symm,
      Isogeny.Hom.comp_pointMap, hvelu_pt,
      pointMap_variableChangeIsogeny_mk_u_some uπ hsmul _
        (by rw [hx_eq, hy_eq]; exact L₀.nonsingular_weierstrassP hπz_notMem),
      L₀.weierstrassPoint_of_notMem hπz_notMem]
    simp only [hx_eq, hy_eq]
  have hact_all : ∀ z : ℂ,
      (Isogeny.Hom.ofIsogeny φ).pointMap (L₀.weierstrassPoint z) =
        L₀.weierstrassPoint (π * z) := by
    intro z
    have hcnt : (L₁.lattice.carrier ∪ ((fun w => z - w) ⁻¹' L₁.lattice.carrier)).Countable := by
      refine L₁.countable_lattice.union ?_
      exact L₁.countable_lattice.preimage (fun a b h => by linear_combination -h)
    have hne : (L₁.lattice.carrier ∪ ((fun w => z - w) ⁻¹' L₁.lattice.carrier))ᶜ.Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hempty
      have h1 : Countable ℂ := Set.countable_univ_iff.mp (hempty ▸ hcnt)
      exact Cardinal.not_countable_real
        (Set.countable_univ_iff.mpr Complex.ofReal_injective.countable)
    obtain ⟨w, hw⟩ := hne
    have hw1 : w ∉ L₁.lattice := fun h => hw (Or.inl h)
    have hw2 : z - w ∉ L₁.lattice := fun h => hw (Or.inr h)
    have hsplit : z = w + (z - w) := by ring
    rw [hsplit, L₀.weierstrassPoint_add, Isogeny.Hom.pointMap_add,
      hact_off w hw1, hact_off (z - w) hw2, ← L₀.weierstrassPoint_add, mul_add]
  refine ⟨E, inferInstance, φ, hdeg, ?_⟩
  apply Isogeny.Hom.ext_pointMap
  intro P
  obtain ⟨z, rfl⟩ := L₀.weierstrassPoint_surjective P
  simp only [Isogeny.Hom.add_pointMap, Isogeny.Hom.sub_pointMap, Isogeny.Hom.zsmul_pointMap,
    Isogeny.Hom.pow_pointMap, Function.iterate_succ, Function.iterate_zero, Function.comp_apply,
    id_eq, Isogeny.Hom.one_def, Isogeny.Hom.id_pointMap, Isogeny.Hom.zero_pointMap, hact_all]
  have h1 : L₀.weierstrassPoint (π * (π * z)) - t • L₀.weierstrassPoint (π * z) +
      (p : ℤ) • L₀.weierstrassPoint z =
      L₀.weierstrassPoint ((π ^ 2 - (t : ℂ) * π + (p : ℂ)) * z) := by
    have hmul : (π ^ 2 - (t : ℂ) * π + (p : ℂ)) * z =
        π * (π * z) - (t : ℂ) * (π * z) + (p : ℂ) * z := by ring
    rw [hmul, show (t : ℂ) * (π * z) = t • (π * z) from by simp [zsmul_eq_mul],
      show (p : ℂ) * z = (p : ℤ) • z from by simp [zsmul_eq_mul]]
    simp only [← PeriodPair.weierstrassPointHom_apply]
    rw [map_add, map_sub, map_zsmul, map_zsmul]
  rw [h1, cmTau_sq_sub_mul_add ht, zero_mul, L₀.weierstrassPoint_zero]

end ComplexCMCurve

end Papers.arxiv_2208_01634
