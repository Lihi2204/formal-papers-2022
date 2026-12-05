module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Kafshdar Goharshady, S. Hitarth,
   Fatemeh Mohammadi, Harshit J Motwani, "Template-based Program Synthesis using Stellensätze",
   arXiv:2209.03602, https://arxiv.org/abs/2209.03602. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Basic.Real.Basic
public import Mathlib.Geometry.Convex.Cone.Pointed
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.GelfandDuality
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.StarAlgebra.GNS.Bounded

/-!
# Algebraic Cone Separation and GNS–Gelfand Positivity Engine

This module provides the two functional-analytic engines underlying our unconditional proof of
Putinar's Positivstellensatz (**Theorem 3**) and Schmüdgen Archimedianity in
`Papers.arxiv_2209_03602.Putinar`:

1. `exists_linear_sep_of_order_unit`: purely algebraic M. Riesz cone separation (`riesz_extension`)
   for any pointed convex cone `M` in a real vector space with an algebraic order unit `u`.
2. `gns_positivity_of_pos_on_semialgebraic`: given a linear functional `L : ℝ[x₁, …, xₙ] →ₗ[ℝ] ℝ`
   that is nonnegative on squares and `gᵢ p²`, positive at `1`, and has bounded coordinate
   multiplications `L((xⱼ p)²) ≤ C L(p²)`, any polynomial `f` strictly positive on
   `{x | ∀ i, gᵢ(x) ≥ 0}` satisfies `0 < L f`. Proved via the bounded GNS representation
   (`TauCeti.Analysis.StarAlgebra.GNS.Bounded`), commutative C*-algebra Gelfand duality
   (`Mathlib.Analysis.CStarAlgebra.GelfandDuality`), and strict positivity
   (`CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self`).

## Main results

* `Papers.arxiv_2209_03602.exists_linear_sep_of_order_unit`: M. Riesz order-unit cone separation.
* `Papers.arxiv_2209_03602.gns_positivity_of_pos_on_semialgebraic`: GNS–Gelfand positivity
  theorem for bounded polynomial moment functionals.
-/

namespace Papers.arxiv_2209_03602

open MvPolynomial
open scoped InnerProductSpace NNReal ComplexOrder

public section

/-! ### Part 1: Algebraic Order-Unit Cone Separation via M. Riesz Extension -/

section OrderUnitSeparation

/-- Purely algebraic M. Riesz separation for a pointed convex cone `M` with an algebraic order
unit `u ∈ M`: if `-u ∉ M` and `h + δ • u ∉ M`, then there exists an `ℝ`-linear functional
`L : E →ₗ[ℝ] ℝ` with `L u = 1`, `L h ≤ -δ`, and `∀ m ∈ M, 0 ≤ L m`. -/
theorem exists_linear_sep_of_order_unit {E : Type*} [AddCommGroup E] [Module ℝ E]
    (M : PointedCone ℝ E) (u h : E) {δ : ℝ}
    (hu : u ∈ M) (hunit : ∀ y : E, ∃ c : ℝ, c • u + y ∈ M)
    (hnot_negu : -u ∉ M) (hnot : h + δ • u ∉ M) :
    ∃ L : E →ₗ[ℝ] ℝ, L u = 1 ∧ L h ≤ -δ ∧ ∀ m ∈ M, 0 ≤ L m := by
  classical
  have hu_ne : u ≠ 0 := by
    intro h0; apply hnot_negu; rw [h0, neg_zero]; exact M.zero_mem
  have hscalar_nonneg : ∀ α : ℝ, α • u ∈ M → 0 ≤ α := by
    intro α hα
    by_contra hlt
    push Not at hlt
    have hpos : 0 < -α := neg_pos.2 hlt
    have hmem : (-α)⁻¹ • (α • u) ∈ M := M.smul_mem (inv_nonneg.2 (le_of_lt hpos)) hα
    rw [smul_smul, show (-α)⁻¹ * α = -1 by rw [inv_neg, neg_mul, inv_mul_cancel₀ (ne_of_lt hlt)],
      neg_one_smul] at hmem
    exact hnot_negu hmem
  by_cases hdep : ∃ a : ℝ, h = a • u
  · rcases hdep with ⟨a, rfl⟩
    have ha_lt : a ≤ -δ := by
      by_contra hgt
      push Not at hgt
      have hnonneg : 0 ≤ a + δ := by linarith
      have hmem : (a + δ) • u ∈ M := M.smul_mem hnonneg hu
      rw [add_smul] at hmem
      exact hnot hmem
    let v : Fin 1 → E := fun _ ↦ u
    have hv : LinearIndependent ℝ v := by
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      fin_cases i
      simp only [Fin.sum_univ_one, v] at hg
      exact (smul_eq_zero.1 hg).resolve_right hu_ne
    let V : Submodule ℝ E := Submodule.span ℝ (Set.range v)
    let b : Module.Basis (Fin 1) ℝ V := Module.Basis.span hv
    let f₀ : V →ₗ[ℝ] ℝ := b.constr ℝ (fun _ ↦ (1 : ℝ))
    have huV : u ∈ V := Submodule.subset_span ⟨0, rfl⟩
    have hbu : b 0 = ⟨u, huV⟩ := Module.Basis.span_apply hv 0
    have hf₀_u : f₀ ⟨u, huV⟩ = 1 := by rw [← hbu]; simp [f₀]
    let p : E →ₗ.[ℝ] ℝ := ⟨V, f₀⟩
    have hnonneg : ∀ x : p.domain, (x : E) ∈ M → 0 ≤ p x := by
      intro x hxM
      have hx_eq : x = (b.repr x 0) • b 0 := by
        have := (b.sum_repr x).symm
        simpa using this
      have hval : (x : E) = (b.repr x 0) • u := by
        have := congrArg Subtype.val hx_eq
        simpa [hbu] using this
      have hα : 0 ≤ b.repr x 0 := hscalar_nonneg _ (hval ▸ hxM)
      change 0 ≤ f₀ x
      rw [hx_eq, map_smul, show f₀ (b 0) = 1 from by rw [hbu]; exact hf₀_u]
      simpa using hα
    have hdense : ∀ y : E, ∃ x : p.domain, (x : E) + y ∈ M := by
      intro y
      obtain ⟨c, hc⟩ := hunit y
      exact ⟨⟨c • u, V.smul_mem c huV⟩, hc⟩
    obtain ⟨L, hLext, hLM⟩ := riesz_extension M p hnonneg hdense
    have hLu : L u = 1 := by simpa [p, hf₀_u] using hLext ⟨u, huV⟩
    refine ⟨L, hLu, ?_, hLM⟩
    rw [map_smul, hLu, smul_eq_mul, mul_one]
    exact ha_lt
  · push Not at hdep
    let v : Fin 2 → E := ![u, h]
    have hv : LinearIndependent ℝ v := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      simp only [Fin.sum_univ_two, v, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] at hg
      have hg1 : g 1 = 0 := by
        by_contra h1
        have hEq : h = (-(g 0 / g 1)) • u := by
          have : g 1 • h = (-g 0) • u := by
            rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hg
          have := congrArg (fun z : E ↦ (g 1)⁻¹ • z) this
          simp only [smul_smul, inv_mul_cancel₀ h1, one_smul] at this
          rw [this]
          congr 1; field_simp
        exact hdep (-(g 0 / g 1)) hEq
      have hg0 : g 0 = 0 := by
        rw [hg1, zero_smul, add_zero] at hg
        exact (smul_eq_zero.1 hg).resolve_right hu_ne
      intro i
      fin_cases i
      · exact hg0
      · exact hg1
    let S : Set ℝ := { c : ℝ | c • u + h ∈ M }
    have hSne : S.Nonempty := hunit h
    have hS_lb : ∀ c ∈ S, δ ≤ c := by
      intro c hc
      by_contra hlt
      push Not at hlt
      have hmem : (c • u + h) + (δ - c) • u ∈ M :=
        M.add_mem hc (M.smul_mem (by linarith) hu)
      have heq : (c • u + h) + (δ - c) • u = h + δ • u := by
        rw [sub_smul]; abel
      exact hnot (heq ▸ hmem)
    have hSbdd : BddBelow S := ⟨δ, hS_lb⟩
    let α₀ : ℝ := sInf S
    have hα₀_ge : δ ≤ α₀ := le_csInf hSne hS_lb
    let V : Submodule ℝ E := Submodule.span ℝ (Set.range v)
    let b : Module.Basis (Fin 2) ℝ V := Module.Basis.span hv
    let f₀ : V →ₗ[ℝ] ℝ := b.constr ℝ ![1, -α₀]
    have huV : u ∈ V := Submodule.subset_span ⟨0, rfl⟩
    have hhV : h ∈ V := Submodule.subset_span ⟨1, rfl⟩
    have hb0 : b 0 = ⟨u, huV⟩ := Module.Basis.span_apply hv 0
    have hb1 : b 1 = ⟨h, hhV⟩ := Module.Basis.span_apply hv 1
    have hf₀_u : f₀ ⟨u, huV⟩ = 1 := by rw [← hb0]; simp [f₀]
    have hf₀_h : f₀ ⟨h, hhV⟩ = -α₀ := by rw [← hb1]; simp [f₀]
    let p : E →ₗ.[ℝ] ℝ := ⟨V, f₀⟩
    have hnonneg : ∀ x : p.domain, (x : E) ∈ M → 0 ≤ p x := by
      intro x hxM
      set α := b.repr x 0
      set β := b.repr x 1
      have hx_eq : x = α • b 0 + β • b 1 := by
        rw [← b.sum_repr x, Fin.sum_univ_two]
      have hval : (x : E) = α • u + β • h := by
        have := congrArg Subtype.val hx_eq
        simpa [hb0, hb1] using this
      have hfval : p x = α - β * α₀ := by
        change f₀ x = α - β * α₀
        rw [hx_eq, map_add, map_smul, map_smul, hb0, hb1, hf₀_u, hf₀_h]
        simp only [smul_eq_mul]; ring
      rw [hfval]
      rcases lt_trichotomy β 0 with hβ | hβ | hβ
      · have hpos : 0 < -β := neg_pos.2 hβ
        have hmem_neg : (-(α / β)) • u - h ∈ M := by
          have hm := M.smul_mem (inv_nonneg.2 (le_of_lt hpos)) (hval ▸ hxM)
          rw [smul_add, smul_smul, smul_smul] at hm
          have h1 : (-β)⁻¹ * α = -(α / β) := by field_simp [ne_of_lt hβ]
          have h2 : (-β)⁻¹ * β = -1 := by rw [inv_neg, neg_mul, inv_mul_cancel₀ (ne_of_lt hβ)]
          rw [h1, h2, neg_one_smul, ← sub_eq_add_neg] at hm
          exact hm
        have hle_all : ∀ c ∈ S, α / β ≤ c := by
          intro c hc
          have hsum := M.add_mem hc hmem_neg
          have heq : (c • u + h) + ((-(α / β)) • u - h) = (c - α / β) • u := by
            rw [sub_smul, neg_smul]; abel
          have hnn := hscalar_nonneg _ (heq ▸ hsum)
          linarith
        have hle_inf : α / β ≤ α₀ := le_csInf hSne hle_all
        have hmul := mul_le_mul_of_nonpos_left hle_inf (le_of_lt hβ)
        have hcancel : β * (α / β) = α := mul_div_cancel₀ α (ne_of_lt hβ)
        linarith
      · rw [hβ, zero_smul, add_zero] at hval
        rw [hβ, zero_mul, sub_zero]
        exact hscalar_nonneg α (hval ▸ hxM)
      · have hmemS : (α / β) ∈ S := by
          change (α / β) • u + h ∈ M
          have hm := M.smul_mem (inv_nonneg.2 (le_of_lt hβ)) (hval ▸ hxM)
          rw [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ (ne_of_gt hβ), one_smul,
            ← div_eq_inv_mul] at hm
          exact hm
        have hle : α₀ ≤ α / β := csInf_le hSbdd hmemS
        have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt hβ)
        have hcancel : β * (α / β) = α := mul_div_cancel₀ α (ne_of_gt hβ)
        linarith
    have hdense : ∀ y : E, ∃ x : p.domain, (x : E) + y ∈ M := by
      intro y
      obtain ⟨c, hc⟩ := hunit y
      exact ⟨⟨c • u, V.smul_mem c huV⟩, hc⟩
    obtain ⟨L, hLext, hLM⟩ := riesz_extension M p hnonneg hdense
    have hLu : L u = 1 := by simpa [p, hf₀_u] using hLext ⟨u, huV⟩
    have hLh : L h = -α₀ := by simpa [p, hf₀_h] using hLext ⟨h, hhV⟩
    exact ⟨L, hLu, by linarith, hLM⟩

end OrderUnitSeparation

/-! ### Part 2: Complex Polynomial Star-Algebra Wrapper and GNS–Gelfand Positivity -/

section GNSPositivity

/-- Private wrapper around `MvPolynomial (Fin n) ℂ` equipping it with the canonical complex-
conjugation `*`-algebra structure (`star (X j) = X j`, `star (C z) = C (star z)`) without adding
any orphan instances on `MvPolynomial`. -/
private structure ComplexPoly (n : ℕ) where
  toPoly : MvPolynomial (Fin n) ℂ

private theorem ComplexPoly.ext {n : ℕ} {a b : ComplexPoly n} (h : a.toPoly = b.toPoly) :
    a = b := by
  cases a; cases b; congr

private noncomputable local instance instComplexPolyCommRing (n : ℕ) :
    CommRing (ComplexPoly n) where
  add a b := ⟨a.toPoly + b.toPoly⟩
  add_assoc a b c := ComplexPoly.ext (add_assoc _ _ _)
  zero := ⟨0⟩
  zero_add a := ComplexPoly.ext (zero_add _)
  add_zero a := ComplexPoly.ext (add_zero _)
  nsmul k a := ⟨k • a.toPoly⟩
  nsmul_zero a := ComplexPoly.ext (zero_nsmul _)
  nsmul_succ k a := ComplexPoly.ext (succ_nsmul _ _)
  neg a := ⟨-a.toPoly⟩
  zsmul k a := ⟨k • a.toPoly⟩
  zsmul_zero' a := ComplexPoly.ext (zero_zsmul _)
  zsmul_succ' k a := ComplexPoly.ext (SubNegMonoid.zsmul_succ' k a.toPoly)
  zsmul_neg' k a := ComplexPoly.ext (SubNegMonoid.zsmul_neg' k a.toPoly)
  neg_add_cancel a := ComplexPoly.ext (neg_add_cancel _)
  add_comm a b := ComplexPoly.ext (add_comm _ _)
  mul a b := ⟨a.toPoly * b.toPoly⟩
  left_distrib a b c := ComplexPoly.ext (left_distrib _ _ _)
  right_distrib a b c := ComplexPoly.ext (right_distrib _ _ _)
  zero_mul a := ComplexPoly.ext (zero_mul _)
  mul_zero a := ComplexPoly.ext (mul_zero _)
  mul_assoc a b c := ComplexPoly.ext (mul_assoc _ _ _)
  one := ⟨1⟩
  one_mul a := ComplexPoly.ext (one_mul _)
  mul_one a := ComplexPoly.ext (mul_one _)
  mul_comm a b := ComplexPoly.ext (mul_comm _ _)

private noncomputable local instance instComplexPolyAlgebra (n : ℕ) :
    Algebra ℂ (ComplexPoly n) where
  smul z a := ⟨z • a.toPoly⟩
  algebraMap :=
    { toFun := fun z ↦ ⟨C z⟩
      map_one' := ComplexPoly.ext (map_one C)
      map_mul' := fun x y ↦ ComplexPoly.ext (map_mul C x y)
      map_zero' := ComplexPoly.ext (map_zero C)
      map_add' := fun x y ↦ ComplexPoly.ext (map_add C x y) }
  commutes' _ _ := mul_comm _ _
  smul_def' z a := ComplexPoly.ext (Algebra.smul_def z a.toPoly)

private noncomputable local instance instComplexPolyStarRing (n : ℕ) :
    StarRing (ComplexPoly n) where
  star a := ⟨MvPolynomial.map (starRingEnd ℂ) a.toPoly⟩
  star_involutive a := ComplexPoly.ext <| by
    change MvPolynomial.map (starRingEnd ℂ) (MvPolynomial.map (starRingEnd ℂ) a.toPoly) = a.toPoly
    rw [MvPolynomial.map_map]
    have hcomp : (starRingEnd ℂ).comp (starRingEnd ℂ) = RingHom.id ℂ := by
      ext z; simp
    rw [hcomp, MvPolynomial.map_id]
  star_mul a b := ComplexPoly.ext <| by
    change MvPolynomial.map (starRingEnd ℂ) (a.toPoly * b.toPoly) =
      MvPolynomial.map (starRingEnd ℂ) b.toPoly * MvPolynomial.map (starRingEnd ℂ) a.toPoly
    rw [map_mul, mul_comm]
  star_add a b := ComplexPoly.ext (map_add (MvPolynomial.map (starRingEnd ℂ)) a.toPoly b.toPoly)

private local instance instComplexPolyStarModule (n : ℕ) : StarModule ℂ (ComplexPoly n) where
  star_smul z a := ComplexPoly.ext <| by
    change MvPolynomial.map (starRingEnd ℂ) (z • a.toPoly) =
      (star z) • MvPolynomial.map (starRingEnd ℂ) a.toPoly
    rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.map_C]
    rfl

/-- Canonical `ℝ`-algebra embedding `ℝ[x₁, …, xₙ] →+* ComplexPoly n`. -/
private noncomputable def realToComplexPoly {n : ℕ} :
    MvPolynomial (Fin n) ℝ →+* ComplexPoly n where
  toFun p := ⟨MvPolynomial.map Complex.ofRealHom p⟩
  map_one' := ComplexPoly.ext (map_one _)
  map_mul' p q := ComplexPoly.ext (map_mul _ p q)
  map_zero' := ComplexPoly.ext (map_zero _)
  map_add' p q := ComplexPoly.ext (map_add _ p q)

private theorem star_realToComplexPoly {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    star (realToComplexPoly p) = realToComplexPoly p := by
  apply ComplexPoly.ext
  change MvPolynomial.map (starRingEnd ℂ) (MvPolynomial.map Complex.ofRealHom p) =
    MvPolynomial.map Complex.ofRealHom p
  rw [MvPolynomial.map_map]
  have hcomp : (starRingEnd ℂ).comp Complex.ofRealHom = Complex.ofRealHom := by
    ext r; simp
  rw [hcomp]

private noncomputable def rePoly {n : ℕ} (p : ComplexPoly n) : MvPolynomial (Fin n) ℝ :=
  ∑ α ∈ p.toPoly.support, MvPolynomial.monomial α (p.toPoly.coeff α).re

private noncomputable def imPoly {n : ℕ} (p : ComplexPoly n) : MvPolynomial (Fin n) ℝ :=
  ∑ α ∈ p.toPoly.support, MvPolynomial.monomial α (p.toPoly.coeff α).im

private theorem coeff_rePoly {n : ℕ} (p : ComplexPoly n) (α : Fin n →₀ ℕ) :
    (rePoly p).coeff α = (p.toPoly.coeff α).re := by
  simp only [rePoly, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [MvPolynomial.notMem_support_iff.1 h, Complex.zero_re]

private theorem coeff_imPoly {n : ℕ} (p : ComplexPoly n) (α : Fin n →₀ ℕ) :
    (imPoly p).coeff α = (p.toPoly.coeff α).im := by
  simp only [imPoly, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [MvPolynomial.notMem_support_iff.1 h, Complex.zero_im]

private theorem mv_coeff_add {R : Type*} [CommRing R] {n : ℕ}
    (a b : MvPolynomial (Fin n) R) (α : Fin n →₀ ℕ) :
    (a + b).coeff α = a.coeff α + b.coeff α := by simp

private theorem mv_coeff_sub {R : Type*} [CommRing R] {n : ℕ}
    (a b : MvPolynomial (Fin n) R) (α : Fin n →₀ ℕ) :
    (a - b).coeff α = a.coeff α - b.coeff α := by simp

private theorem complexPoly_eq_re_add_I_im {n : ℕ} (p : ComplexPoly n) :
    p = realToComplexPoly (rePoly p) + Complex.I • realToComplexPoly (imPoly p) := by
  apply ComplexPoly.ext
  change p.toPoly = MvPolynomial.map Complex.ofRealHom (rePoly p) +
    Complex.I • MvPolynomial.map Complex.ofRealHom (imPoly p)
  ext α
  rw [mv_coeff_add, MvPolynomial.coeff_smul, MvPolynomial.coeff_map,
    MvPolynomial.coeff_map, coeff_rePoly, coeff_imPoly]
  change p.toPoly.coeff α = (p.toPoly.coeff α).re + Complex.I * (p.toPoly.coeff α).im
  rw [mul_comm, Complex.re_add_im]

private theorem star_mul_self_eq_real {n : ℕ} (p : ComplexPoly n) :
    star p * p = realToComplexPoly (rePoly p * rePoly p + imPoly p * imPoly p) := by
  have hp := complexPoly_eq_re_add_I_im p
  have hstar : star p = realToComplexPoly (rePoly p) -
      Complex.I • realToComplexPoly (imPoly p) := by
    conv_lhs => rw [hp]
    rw [star_add, star_smul, star_realToComplexPoly, star_realToComplexPoly,
      show star Complex.I = -Complex.I by simp, neg_smul, sub_eq_add_neg]
  have hI2 : (algebraMap ℂ (ComplexPoly n) Complex.I) ^ 2 = -1 := by
    rw [sq, ← map_mul, Complex.I_mul_I, map_neg, map_one]
  calc star p * p
      = (realToComplexPoly (rePoly p) - Complex.I • realToComplexPoly (imPoly p)) *
          (realToComplexPoly (rePoly p) + Complex.I • realToComplexPoly (imPoly p)) :=
        congrArg₂ (· * ·) hstar hp
    _ = realToComplexPoly (rePoly p) * realToComplexPoly (rePoly p) -
        (algebraMap ℂ (ComplexPoly n) Complex.I) ^ 2 *
          (realToComplexPoly (imPoly p) * realToComplexPoly (imPoly p)) := by
        rw [Algebra.smul_def]; ring
    _ = realToComplexPoly (rePoly p) * realToComplexPoly (rePoly p) +
        realToComplexPoly (imPoly p) * realToComplexPoly (imPoly p) := by
        rw [hI2]; ring
    _ = realToComplexPoly (rePoly p * rePoly p + imPoly p * imPoly p) := by
        rw [map_add, map_mul, map_mul]

/-- Extend an `ℝ`-linear functional `L : ℝ[x₁, …, xₙ] →ₗ[ℝ] ℝ` to a `ℂ`-linear functional
`ComplexPoly n →ₗ[ℂ] ℂ` by complex linearity on monomials. -/
private noncomputable def complexifyLinear {n : ℕ} (L : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ) :
    ComplexPoly n →ₗ[ℂ] ℂ where
  toFun p := (L (rePoly p) : ℂ) + Complex.I * (L (imPoly p) : ℂ)
  map_add' p q := by
    have hre : rePoly (p + q) = rePoly p + rePoly q := by
      ext α
      rw [coeff_rePoly, mv_coeff_add, coeff_rePoly, coeff_rePoly]
      change ((p.toPoly + q.toPoly).coeff α).re = _
      rw [mv_coeff_add, Complex.add_re]
    have him : imPoly (p + q) = imPoly p + imPoly q := by
      ext α
      rw [coeff_imPoly, mv_coeff_add, coeff_imPoly, coeff_imPoly]
      change ((p.toPoly + q.toPoly).coeff α).im = _
      rw [mv_coeff_add, Complex.add_im]
    rw [hre, him, map_add, map_add]
    push_cast
    ring
  map_smul' z p := by
    have hre : rePoly (z • p) = z.re • rePoly p - z.im • imPoly p := by
      ext α
      rw [coeff_rePoly, mv_coeff_sub, MvPolynomial.coeff_smul,
        MvPolynomial.coeff_smul, coeff_rePoly, coeff_imPoly]
      change ((z • p.toPoly).coeff α).re = _
      rw [MvPolynomial.coeff_smul, smul_eq_mul, Complex.mul_re]; rfl
    have him : imPoly (z • p) = z.re • imPoly p + z.im • rePoly p := by
      ext α
      rw [coeff_imPoly, mv_coeff_add, MvPolynomial.coeff_smul,
        MvPolynomial.coeff_smul, coeff_rePoly, coeff_imPoly]
      change ((z • p.toPoly).coeff α).im = _
      rw [MvPolynomial.coeff_smul, smul_eq_mul, Complex.mul_im]
      simp only [smul_eq_mul]
    rw [hre, him, map_sub, map_add, map_smul, map_smul, map_smul, map_smul]
    simp only [RingHom.id_apply, smul_eq_mul]
    apply Complex.ext
    · simp
    · simp

private theorem complexifyLinear_real {n : ℕ} (L : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ)
    (p : MvPolynomial (Fin n) ℝ) :
    complexifyLinear L (realToComplexPoly p) = (L p : ℂ) := by
  have hre : rePoly (realToComplexPoly p) = p := by
    ext α
    simp only [rePoly, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_ite_eq']
    split_ifs with h
    · change ((MvPolynomial.map Complex.ofRealHom p).coeff α).re = p.coeff α
      simp [MvPolynomial.coeff_map]
    · have h0 := MvPolynomial.notMem_support_iff.1 h
      change (MvPolynomial.map Complex.ofRealHom p).coeff α = 0 at h0
      rw [MvPolynomial.coeff_map] at h0
      have : p.coeff α = 0 := Complex.ofReal_eq_zero.1 h0
      exact this.symm
  have him : imPoly (realToComplexPoly p) = 0 := by
    ext α
    simp only [imPoly, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_ite_eq']
    split_ifs with h
    · change ((MvPolynomial.map Complex.ofRealHom p).coeff α).im = 0
      simp [MvPolynomial.coeff_map]
    · rfl
  simp [complexifyLinear, hre, him]

private lemma cstar_mem_spectrum_iff_exists_char {A : Type*} [CStarAlgebra A]
    [IsMulCommutative A] {a : A} {z : ℂ} :
    z ∈ spectrum ℂ a ↔ ∃ χ : A →ₐ[ℂ] ℂ, χ a = z := by
  open scoped IsMulCommutative in
  rw [WeakDual.CharacterSpace.mem_spectrum_iff_exists]
  exact ⟨fun ⟨χ, hχ⟩ ↦ ⟨WeakDual.CharacterSpace.equivAlgHom χ, hχ⟩,
    fun ⟨χ, hχ⟩ ↦ ⟨WeakDual.CharacterSpace.equivAlgHom.symm χ, by simpa using hχ⟩⟩

private lemma cstar_exists_unit_sq_of_eval_pos {n k : ℕ} {B : Type*}
    [CStarAlgebra B] [IsMulCommutative B]
    (ψ : ComplexPoly n →⋆ₐ[ℂ] B)
    (g : Fin k → MvPolynomial (Fin n) ℝ)
    (hspec_gi : ∀ (i : Fin k) (r : ℝ),
      (r : ℂ) ∈ spectrum ℂ (ψ (realToComplexPoly (g i))) → 0 ≤ r)
    (f : MvPolynomial (Fin n) ℝ)
    (hf : ∀ x : Fin n → ℝ, (∀ i, 0 ≤ eval x (g i)) → 0 < eval x f) :
    ∃ b : B, IsUnit b ∧ ψ (realToComplexPoly f) = star b * b := by
  have hspec_f_pos : ∀ r ∈ spectrum ℝ (ψ (realToComplexPoly f)), 0 < r := by
    intro r hr
    have hrC : (r : ℂ) ∈ spectrum ℂ (ψ (realToComplexPoly f)) :=
      (spectrum.algebraMap_mem_iff ℂ).2 hr
    obtain ⟨χ, hχ⟩ := cstar_mem_spectrum_iff_exists_char.1 hrC
    have hχ_real : ∀ p : MvPolynomial (Fin n) ℝ,
        (χ (ψ (realToComplexPoly p))).im = 0 := by
      intro p
      have hsa : IsSelfAdjoint (ψ (realToComplexPoly p)) := by
        rw [IsSelfAdjoint, ← map_star, star_realToComplexPoly]
      have hmem : χ (ψ (realToComplexPoly p)) ∈ spectrum ℂ (ψ (realToComplexPoly p)) :=
        AlgHom.apply_mem_spectrum χ _
      have heq := hsa.mem_spectrum_eq_re hmem
      have := congrArg Complex.im heq
      simpa using this
    let xχ : Fin n → ℝ := fun j ↦ (χ (ψ (realToComplexPoly (X j)))).re
    have hχ_eval : ∀ p : MvPolynomial (Fin n) ℝ,
        χ (ψ (realToComplexPoly p)) = (eval xχ p : ℂ) := by
      let evC : MvPolynomial (Fin n) ℝ →+* ℂ :=
        (χ.toRingHom.comp ψ.toRingHom).comp realToComplexPoly
      let evR : MvPolynomial (Fin n) ℝ →+* ℂ := Complex.ofRealHom.comp (eval xχ)
      have hring : evC = evR := by
        apply MvPolynomial.ringHom_ext'
        · ext c
          have hCeq : realToComplexPoly (C c : MvPolynomial (Fin n) ℝ) =
              algebraMap ℂ (ComplexPoly n) (c : ℂ) := by
            apply ComplexPoly.ext
            simp [realToComplexPoly]
            rfl
          simp only [evC, evR, RingHom.comp_apply, eval_C, Complex.ofRealHom_eq_coe]
          rw [hCeq]
          change χ (ψ (algebraMap ℂ (ComplexPoly n) (c : ℂ))) = (c : ℂ)
          rw [AlgHomClass.commutes ψ, AlgHomClass.commutes χ]
          rfl
        · intro j
          simp only [evC, evR, RingHom.comp_apply, eval_X, Complex.ofRealHom_eq_coe]
          apply Complex.ext
          · rfl
          · simpa using hχ_real (X j)
      exact fun p ↦ RingHom.congr_fun hring p
    have hxχ_mem : ∀ i : Fin k, 0 ≤ eval xχ (g i) := by
      intro i
      apply hspec_gi i (eval xχ (g i))
      rw [← hχ_eval (g i)]
      exact AlgHom.apply_mem_spectrum χ _
    have hfx : 0 < eval xχ f := hf xχ hxχ_mem
    have hreq : (eval xχ f : ℂ) = (r : ℂ) := by rw [← hχ_eval f, hχ]
    have : eval xχ f = r := Complex.ofReal_injective hreq
    linarith
  let : PartialOrder B := CStarAlgebra.spectralOrder B
  let : StarOrderedRing B := CStarAlgebra.spectralOrderedRing B
  have hsa_f : IsSelfAdjoint (ψ (realToComplexPoly f)) := by
    rw [IsSelfAdjoint, ← map_star, star_realToComplexPoly]
  have hsp : IsStrictlyPositive (ψ (realToComplexPoly f)) :=
    CStarAlgebra.isStrictlyPositive_iff_isSelfAdjoint_and_spectrum_pos.2 ⟨hsa_f, hspec_f_pos⟩
  exact CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.1 hsp

/-- **GNS–Gelfand Positivity Theorem**: if `L : ℝ[x₁, …, xₙ] →ₗ[ℝ] ℝ` is nonnegative on all
squares and all `gᵢ p²`, positive at `1`, and has bounded coordinate multiplication
`L((xⱼ p)²) ≤ C L(p²)`, then every polynomial `f` strictly positive on `{x | ∀ i, gᵢ(x) ≥ 0}`
satisfies `0 < L f`. -/
theorem gns_positivity_of_pos_on_semialgebraic {n k : ℕ}
    (L : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ)
    (hsq : ∀ p, 0 ≤ L (p * p))
    (hpos1 : 0 < L 1)
    {C : ℝ} (hC : 0 ≤ C)
    (hbdd : ∀ (j : Fin n) (p : MvPolynomial (Fin n) ℝ),
      L ((X j * p) * (X j * p)) ≤ C * L (p * p))
    (g : Fin k → MvPolynomial (Fin n) ℝ)
    (hg_pos : ∀ (i : Fin k) (p : MvPolynomial (Fin n) ℝ), 0 ≤ L (g i * (p * p)))
    (f : MvPolynomial (Fin n) ℝ)
    (hf : ∀ x : Fin n → ℝ, (∀ i, 0 ≤ eval x (g i)) → 0 < eval x f) :
    0 < L f := by
  classical
  -- Step 1: Complexify `L` into a `TauCeti.StarPositiveFunctional (ComplexPoly n)`.
  let φ : TauCeti.StarPositiveFunctional (ComplexPoly n) :=
    { toLinearMap := complexifyLinear L
      square_nonneg := fun p ↦ by
        rw [star_mul_self_eq_real, complexifyLinear_real, map_add]
        rw [Complex.le_def]
        exact ⟨add_nonneg (hsq (rePoly p)) (hsq (imPoly p)), by simp⟩ }
  -- Step 2: Check boundedness of coordinate multiplication `X j`, hence of all `ComplexPoly n`.
  let Xc : Fin n → ComplexPoly n := fun j ↦ realToComplexPoly (X j)
  have hcont_X : ∀ j : Fin n, Continuous (φ.leftMul (Xc j)) := by
    intro j
    rw [φ.continuous_leftMul_iff]
    refine ⟨Real.sqrt C, Real.sqrt_nonneg C, fun b ↦ ?_⟩
    have hmul : star b * star (Xc j) * Xc j * b = star (Xc j * b) * (Xc j * b) := by
      rw [star_mul]; ring
    have hreX : rePoly (Xc j * b) = X j * rePoly b := by
      have h1 : Xc j * b = realToComplexPoly (X j * rePoly b) +
          Complex.I • realToComplexPoly (X j * imPoly b) := by
        conv_lhs => rw [complexPoly_eq_re_add_I_im b]
        simp only [Xc, mul_add, mul_smul_comm, map_mul]
      ext α
      rw [coeff_rePoly, h1]
      change ((MvPolynomial.map Complex.ofRealHom (X j * rePoly b) +
        Complex.I • MvPolynomial.map Complex.ofRealHom (X j * imPoly b)).coeff α).re = _
      rw [mv_coeff_add, MvPolynomial.coeff_smul, MvPolynomial.coeff_map,
        MvPolynomial.coeff_map]
      simp
    have himX : imPoly (Xc j * b) = X j * imPoly b := by
      have h1 : Xc j * b = realToComplexPoly (X j * rePoly b) +
          Complex.I • realToComplexPoly (X j * imPoly b) := by
        conv_lhs => rw [complexPoly_eq_re_add_I_im b]
        simp only [Xc, mul_add, mul_smul_comm, map_mul]
      ext α
      rw [coeff_imPoly, h1]
      change ((MvPolynomial.map Complex.ofRealHom (X j * rePoly b) +
        Complex.I • MvPolynomial.map Complex.ofRealHom (X j * imPoly b)).coeff α).im = _
      rw [mv_coeff_add, MvPolynomial.coeff_smul, MvPolynomial.coeff_map,
        MvPolynomial.coeff_map]
      simp
    rw [hmul, star_mul_self_eq_real, star_mul_self_eq_real, hreX, himX]
    change complexifyLinear L _ ≤ (Real.sqrt C : ℂ) ^ 2 * complexifyLinear L _
    rw [complexifyLinear_real, complexifyLinear_real, ← Complex.ofReal_pow, Real.sq_sqrt hC,
      ← Complex.ofReal_mul, Complex.le_def]
    refine ⟨?_, by simp⟩
    simp only [Complex.ofReal_re, map_add]
    linarith [hbdd j (rePoly b), hbdd j (imPoly b)]
  have hadjoin : StarAlgebra.adjoin ℂ (Set.range Xc) = ⊤ := by
    have hmem : ∀ q : MvPolynomial (Fin n) ℂ,
        (⟨q⟩ : ComplexPoly n) ∈ StarAlgebra.adjoin ℂ (Set.range Xc) := by
      intro q
      induction q using MvPolynomial.induction_on with
      | C z =>
        exact StarSubalgebra.algebraMap_mem _ z
      | add p₁ p₂ h₁ h₂ =>
        exact add_mem h₁ h₂
      | mul_X p₁ j h₁ =>
        have hXj : (⟨X j⟩ : ComplexPoly n) = Xc j := by
          apply ComplexPoly.ext; simp [Xc, realToComplexPoly]
        have hmul : (⟨p₁ * X j⟩ : ComplexPoly n) = ⟨p₁⟩ * Xc j := by
          rw [← hXj]; rfl
        rw [hmul]
        exact mul_mem h₁ (StarAlgebra.subset_adjoin ℂ (Set.range Xc) ⟨j, rfl⟩)
    rw [eq_top_iff]
    rintro ⟨q⟩ _
    exact hmem q
  have hA : ∀ a : ComplexPoly n, Continuous (φ.leftMul a) :=
    φ.continuous_leftMul_of_adjoin_eq_top hadjoin (by rintro _ ⟨j, rfl⟩; exact hcont_X j)
  -- Step 3: Form the bounded GNS representation `π` and its closed commutative C*-subalgebra `ℬ`.
  let H := φ.HilbertGNS
  let π : ComplexPoly n →⋆ₐ[ℂ] (H →L[ℂ] H) := φ.boundedRepresentation hA
  let ℬ : StarSubalgebra ℂ (H →L[ℂ] H) := π.range.topologicalClosure
  have : IsClosed (ℬ : Set (H →L[ℂ] H)) := isClosed_closure
  have : IsMulCommutative ℬ := ⟨⟨by
    intro a b
    apply Subtype.ext
    have hmul_comm : ∀ x ∈ (π.range : Set (H →L[ℂ] H)), ∀ y ∈ (π.range : Set (H →L[ℂ] H)),
        x * y = y * x := by
      rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩
      rw [← map_mul, ← map_mul, mul_comm]
    -- Lift commutativity from `π.range` to its closure `ℬ` by continuity of multiplication.
    have h1 : ∀ x ∈ (π.range : Set (H →L[ℂ] H)), ∀ y ∈ (ℬ : Set (H →L[ℂ] H)), x * y = y * x := by
      intro x hx y hy
      have hcl : IsClosed { z : H →L[ℂ] H | x * z = z * x } :=
        isClosed_eq (continuous_const.mul continuous_id) (continuous_id.mul continuous_const)
      exact closure_minimal (fun z hz ↦ hmul_comm x hx z hz) hcl hy
    have hcl2 : IsClosed { z : H →L[ℂ] H | z * (b : H →L[ℂ] H) = (b : H →L[ℂ] H) * z } :=
      isClosed_eq (continuous_id.mul continuous_const) (continuous_const.mul continuous_id)
    exact closure_minimal (fun z hz ↦ h1 z hz b b.2) hcl2 a.2⟩⟩
  let πB : ComplexPoly n →⋆ₐ[ℂ] ℬ :=
    { toFun := fun a ↦ ⟨π a, subset_closure ⟨a, rfl⟩⟩
      map_one' := Subtype.ext (map_one π)
      map_mul' := fun a b ↦ Subtype.ext (map_mul π a b)
      map_zero' := Subtype.ext (map_zero π)
      map_add' := fun a b ↦ Subtype.ext (map_add π a b)
      commutes' := fun z ↦ Subtype.ext (π.commutes z)
      map_star' := fun a ↦ Subtype.ext (map_star π a) }
  -- Step 4: Every `g i` has nonnegative spectrum in `H →L[ℂ] H` (hence in `ℬ`).
  have hspec_gi : ∀ (i : Fin k) (r : ℝ), (r : ℂ) ∈ spectrum ℂ (πB (realToComplexPoly (g i))) →
      0 ≤ r := by
    intro i r hr
    rw [StarSubalgebra.mem_spectrum_iff] at hr
    change (r : ℂ) ∈ spectrum ℂ (π (realToComplexPoly (g i))) at hr
    by_contra hlt
    push Not at hlt
    have hT_pos : ∀ x : H, (⟪π (realToComplexPoly (g i)) x, x⟫_ℂ).im = 0 ∧
        0 ≤ (⟪π (realToComplexPoly (g i)) x, x⟫_ℂ).re := by
      intro x
      refine UniformSpace.Completion.induction_on x ?_ ?_
      · have hc : Continuous (fun v : H ↦ ⟪π (realToComplexPoly (g i)) v, v⟫_ℂ) :=
          (π (realToComplexPoly (g i))).continuous.inner continuous_id
        exact (isClosed_eq (Complex.continuous_im.comp hc) continuous_const).inter
          (isClosed_le continuous_const (Complex.continuous_re.comp hc))
      · intro v
        obtain ⟨b, rfl⟩ := φ.classMap_surjective v
        have hcoe : ((φ.classMap b : φ.GNS) : H) = φ.hilbertClassMap b :=
          (φ.hilbertClassMap_apply b).symm
        rw [hcoe, φ.boundedRepresentation_hilbertClassMap, φ.inner_hilbertClassMap]
        have harg : star (realToComplexPoly (g i) * b) * b =
            realToComplexPoly (g i * (rePoly b * rePoly b) + g i * (imPoly b * imPoly b)) := by
          rw [star_mul, star_realToComplexPoly, mul_comm (star b), mul_assoc,
            star_mul_self_eq_real, ← map_mul, mul_add]
        rw [harg]
        change (complexifyLinear L (realToComplexPoly _)).im = 0 ∧
          0 ≤ (complexifyLinear L (realToComplexPoly _)).re
        rw [complexifyLinear_real, Complex.ofReal_im, Complex.ofReal_re, map_add]
        exact ⟨rfl, add_nonneg (hg_pos i (rePoly b)) (hg_pos i (imPoly b))⟩
    -- Use `isUnit_of_forall_le_norm_inner_map` to show `r • 1 - π (g i)` is a unit.
    let c : ℝ≥0 := ⟨-r, by linarith⟩
    have hc : 0 < c := by change (0 : ℝ) < -r; linarith
    have hunit : IsUnit (algebraMap ℂ (H →L[ℂ] H) (r : ℂ) - π (realToComplexPoly (g i))) := by
      apply ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map _ hc
      intro x
      obtain ⟨_, hre_nn⟩ := hT_pos x
      have hinner : ⟪(algebraMap ℂ (H →L[ℂ] H) (r : ℂ) - π (realToComplexPoly (g i))) x, x⟫_ℂ =
          (r : ℂ) * (‖x‖ ^ 2 : ℂ) - ⟪π (realToComplexPoly (g i)) x, x⟫_ℂ := by
        rw [sub_apply, inner_sub_left]
        congr 1
        rw [Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self, inner_smul_left,
          starRingEnd_apply, Complex.star_def, Complex.conj_ofReal, inner_self_eq_norm_sq_to_K]
        simp
      have hre_le : (⟪(algebraMap ℂ (H →L[ℂ] H) (r : ℂ) -
          π (realToComplexPoly (g i))) x, x⟫_ℂ).re ≤ -(‖x‖ ^ 2 * (c : ℝ)) := by
        rw [hinner, Complex.sub_re, show ((r : ℂ) * (‖x‖ ^ 2 : ℂ)).re = r * ‖x‖ ^ 2 by
          rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]]
        change r * ‖x‖ ^ 2 - (⟪π (realToComplexPoly (g i)) x, x⟫_ℂ).re ≤ -(‖x‖ ^ 2 * (-r))
        linarith
      calc ‖x‖ ^ 2 * (c : ℝ) ≤ -(⟪(algebraMap ℂ (H →L[ℂ] H) (r : ℂ) -
            π (realToComplexPoly (g i))) x, x⟫_ℂ).re := by linarith
        _ ≤ |(⟪(algebraMap ℂ (H →L[ℂ] H) (r : ℂ) -
            π (realToComplexPoly (g i))) x, x⟫_ℂ).re| := neg_le_abs _
        _ ≤ ‖⟪(algebraMap ℂ (H →L[ℂ] H) (r : ℂ) -
            π (realToComplexPoly (g i))) x, x⟫_ℂ‖ := Complex.abs_re_le_norm _
    exact (spectrum.mem_iff.1 hr) hunit
  -- Step 5–6: Gelfand characters evaluate on `K`, giving `b ∈ ℬˣ` with `π f = b* b`.
  obtain ⟨b, hb_unit, hb_eq⟩ :=
    cstar_exists_unit_sq_of_eval_pos πB g hspec_gi f hf
  -- Step 7: Evaluate `⟪ξ₀, π f ξ₀⟫ = ‖b ξ₀‖² > 0` using `ξ₀ ≠ 0` and invertibility of `b`.
  let ξ₀ : H := φ.hilbertCyclicVector
  have hξ₀_ne : ξ₀ ≠ 0 := by
    intro h0
    have hnorm : ‖ξ₀‖ ^ 2 = (φ 1).re := φ.norm_hilbertCyclicVector_sq
    rw [h0, norm_zero, zero_pow two_ne_zero] at hnorm
    have hφ1 : (φ 1).re = L 1 := by
      have : (1 : ComplexPoly n) = realToComplexPoly 1 := (map_one realToComplexPoly).symm
      change (complexifyLinear L 1).re = L 1
      rw [this, complexifyLinear_real, Complex.ofReal_re]
    linarith
  have hbξ_ne : (b : H →L[ℂ] H) ξ₀ ≠ 0 := by
    intro h0
    obtain ⟨u, rfl⟩ := hb_unit
    have h1 : ((u⁻¹ : ℬˣ) : H →L[ℂ] H) (((u : ℬˣ) : H →L[ℂ] H) ξ₀) = ξ₀ := by
      have hmul : (((u⁻¹ : ℬˣ) : ℬ) * ((u : ℬˣ) : ℬ) : ℬ) = 1 := u.inv_mul
      have hcoe := congrArg (fun T : ℬ ↦ (T : H →L[ℂ] H) ξ₀) hmul
      change ((u⁻¹ : ℬˣ) : H →L[ℂ] H) (((u : ℬˣ) : H →L[ℂ] H) ξ₀) = (1 : H →L[ℂ] H) ξ₀ at hcoe
      rw [hcoe]; rfl
    rw [h0, map_zero] at h1
    exact hξ₀_ne h1.symm
  have hLf : (L f : ℂ) = ⟪(b : H →L[ℂ] H) ξ₀, (b : H →L[ℂ] H) ξ₀⟫_ℂ := by
    calc (L f : ℂ) = φ (realToComplexPoly f) := (complexifyLinear_real L f).symm
      _ = φ.hilbertPositiveLinearMap (π (realToComplexPoly f)) :=
          (φ.hilbertPositiveLinearMap_boundedRepresentation hA _).symm
      _ = ⟪ξ₀, (π (realToComplexPoly f)) ξ₀⟫_ℂ := φ.hilbertPositiveLinearMap_apply _
      _ = ⟪ξ₀, ((star b * b : ℬ) : H →L[ℂ] H) ξ₀⟫_ℂ := by
          have := congrArg Subtype.val hb_eq
          change ⟪ξ₀, ((πB (realToComplexPoly f) : ℬ) : H →L[ℂ] H) ξ₀⟫_ℂ = _
          rw [this]
      _ = ⟪ξ₀, (ContinuousLinearMap.adjoint (b : H →L[ℂ] H)) ((b : H →L[ℂ] H) ξ₀)⟫_ℂ := by
          simp [ContinuousLinearMap.star_eq_adjoint]
      _ = ⟪(b : H →L[ℂ] H) ξ₀, (b : H →L[ℂ] H) ξ₀⟫_ℂ :=
          ContinuousLinearMap.adjoint_inner_right _ _ _
  have hLf_re : L f = ‖(b : H →L[ℂ] H) ξ₀‖ ^ 2 := by
    have := congrArg Complex.re hLf
    rw [Complex.ofReal_re, inner_self_eq_norm_sq_to_K] at this
    simpa [← Complex.ofReal_pow] using this
  rw [hLf_re]
  exact sq_pos_of_pos (norm_pos_iff.2 hbξ_ne)

end GNSPositivity

end

end Papers.arxiv_2209_03602
