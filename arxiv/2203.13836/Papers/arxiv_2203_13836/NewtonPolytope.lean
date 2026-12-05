module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter G. Doyle, "Let's reinvent
   subtraction", arXiv:2203.13836, https://arxiv.org/abs/2203.13836. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Algebra.Tropical.NewtonPolytope
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Topology.Constructions.SumProd
public import Papers.arxiv_2203_13836.GradedXDivisibility

import PaperLib.Analysis.PolyhedralBanach.Polytope
import PaperLib.Geometry.Convex.Polytope.NormalCone

import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Analysis.Convex.Exposed
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Finsupp.Antidiagonal

/-!
# Multinomials, Newton Polytopes, and Proposition (`xdiv`)

Formalizes the multinomial extreme-division theorem (, Proposition: Extreme
division) and the Newton polytope characterization of extreme monomials from Section 5 of Peter
G. Doyle, *Let's reinvent subtraction* (`arXiv:2203.13836`), on the canonical
`MvPolynomial.newtonPolytope` carrier, together with the boundary-vs-vertex counterexample
clarifying the parenthetical remark at `lrs.tex:523`.

## Main declarations

- `Papers.arxiv_2203_13836.PolyTerm`, `Papers.arxiv_2203_13836.polyTermDeg`,
  `Papers.arxiv_2203_13836.polyTermMulEquiv`: finite type of monomial terms (with
  multiplicities) of a nonnegative-coefficient multinomial `P : MvPolynomial σ ℕ`, degree
  projection, and product decomposition `PolyTerm A × PolyTerm C ≃ PolyTerm (A * C)`.
- `Papers.arxiv_2203_13836.IsExtremeMonomial`,
  `Papers.arxiv_2203_13836.isExtremeMonomial_iff_coeff_one_and_mem_extremePoints`: equivalence
  between having multiplicity `1` and strictly maximizing a real linear functional vs. being a
  singleton vertex (`Set.extremePoints ℝ`) of `C.newtonPolytope`
  (`MvPolynomial.newtonPolytope C`).
- `Papers.arxiv_2203_13836.extreme_division_multinomial_prod`,
  `Papers.arxiv_2203_13836.extreme_division_multinomial`,
  `extreme_division_multinomial_bijections`: Proposition, X-divisibility and explicit
  degree-preserving bijections for any extreme
  monomial of `C`.
- `Papers.arxiv_2203_13836.boundaryNonExtremeCounterexample`: for $C = 1 + x^2 + xy + y^2$
  and $A = B = x + y$, $\omega = xy$ is a singleton monomial on the boundary (`frontier`) of the
  full-dimensional triangle `C.newtonPolytope` in $\mathbb{R}^2$ yet is not an extreme point and
  fails X-divisibility.

## Source correspondence

- `lrs.tex:518-526` (linear functional vs. Newton polytope): `MvPolynomial.newtonPolytope`,
  `IsExtremeMonomial`, `isExtremeMonomial_iff_coeff_one_and_mem_extremePoints`.
- `lrs.tex:581-585` (, Proposition: Extreme division):
  `extreme_division_multinomial_prod`, `extreme_division_multinomial`,
  `extreme_division_multinomial_bijections`.

## Formalization Notes

- `lrs.tex:521-524`: the parenthetical equivalence `"having a unique extreme monomial ω for
  some linear function on the space of degrees (in other words a singleton monomial on the
  boundary of its Newton polytope)"` holds for singleton **vertices** (`Set.extremePoints ℝ`) of
  `C.newtonPolytope`, not arbitrary singleton boundary points (`frontier`); see
  `boundaryNonExtremeCounterexample`.
-/

public section

namespace Papers.arxiv_2203_13836

section PolyTerms

open MvPolynomial

/-- The finite set of terms (monomial exponents counted with natural-number multiplicities) of a
multinomial `P : MvPolynomial σ ℕ`. -/
abbrev PolyTerm {σ : Type*} (P : MvPolynomial σ ℕ) : Type _ :=
  Σ α : { α : σ →₀ ℕ // α ∈ P.support }, Fin (P.coeff α.1)

/-- The exponent degree `σ →₀ ℕ` of a term of `P`. -/
@[expose] def polyTermDeg {σ : Type*} {P : MvPolynomial σ ℕ} (t : PolyTerm P) : σ →₀ ℕ :=
  t.1.1

/-- Definitional unfolding of `polyTermDeg`. -/
theorem polyTermDeg_def {σ : Type*} {P : MvPolynomial σ ℕ} (t : PolyTerm P) :
    polyTermDeg t = t.1.1 := rfl

/-- Degree of an explicitly constructed `PolyTerm`. -/
@[simp]
theorem polyTermDeg_mk {σ : Type*} {P : MvPolynomial σ ℕ} (α : { α : σ →₀ ℕ // α ∈ P.support })
    (i : Fin (P.coeff α.1)) : polyTermDeg (⟨α, i⟩ : PolyTerm P) = α.1 := rfl

/-- The unique term of `C` at exponent `ω` when `C.coeff ω = 1`. -/
@[expose] def extremeTerm {σ : Type*} (C : MvPolynomial σ ℕ) (ω : σ →₀ ℕ)
    (hω : ω ∈ C.support) (hc : C.coeff ω = 1) : PolyTerm C :=
  ⟨⟨ω, hω⟩, ⟨0, hc ▸ Nat.zero_lt_one⟩⟩

/-- Definitional unfolding of `extremeTerm`. -/
theorem extremeTerm_def {σ : Type*} (C : MvPolynomial σ ℕ) (ω : σ →₀ ℕ)
    (hω : ω ∈ C.support) (hc : C.coeff ω = 1) :
    extremeTerm C ω hω hc = ⟨⟨ω, hω⟩, ⟨0, hc ▸ Nat.zero_lt_one⟩⟩ := rfl

/-- The degree of `extremeTerm C ω hω hc` is `ω`. -/
@[simp]
theorem polyTermDeg_extremeTerm {σ : Type*} (C : MvPolynomial σ ℕ) (ω : σ →₀ ℕ)
    (hω : ω ∈ C.support) (hc : C.coeff ω = 1) :
    polyTermDeg (extremeTerm C ω hω hc) = ω := rfl

private noncomputable def polyTermFiberEquiv {σ : Type*} (P : MvPolynomial σ ℕ)
    (γ : σ →₀ ℕ) : { t : PolyTerm P // polyTermDeg t = γ } ≃ Fin (P.coeff γ) := by
  classical
  exact
    { toFun := fun ⟨⟨⟨α, _⟩, i⟩, hαγ⟩ ↦
        have h : P.coeff α = P.coeff γ := congrArg P.coeff hαγ
        ⟨i.1, h ▸ i.2⟩
      invFun := fun j ↦
        have hsupp : γ ∈ P.support := MvPolynomial.mem_support_iff.mpr (by
          intro h0; exact absurd j.2 (by simp [h0]))
        ⟨⟨⟨γ, hsupp⟩, j⟩, rfl⟩
      left_inv := by
        rintro ⟨⟨⟨α, hα⟩, i⟩, hαγ⟩
        dsimp only [polyTermDeg] at hαγ
        subst hαγ
        rfl
      right_inv := fun _ ↦ rfl }

private noncomputable def prodTermFiberEquiv {σ : Type*} [DecidableEq σ]
    (A C : MvPolynomial σ ℕ) (γ : σ →₀ ℕ) :
    { p : PolyTerm A × PolyTerm C // polyTermDeg p.1 + polyTermDeg p.2 = γ } ≃
      Σ x : Finset.antidiagonal γ, Fin (A.coeff x.1.1) × Fin (C.coeff x.1.2) := by
  classical
  exact
    { toFun := fun ⟨⟨⟨⟨α, _⟩, i⟩, ⟨⟨β, _⟩, j⟩⟩, hdeg⟩ ↦
        have hanti : (α, β) ∈ Finset.antidiagonal γ :=
          Finset.mem_antidiagonal.mpr hdeg
        ⟨⟨(α, β), hanti⟩, i, j⟩
      invFun := fun ⟨⟨⟨α, β⟩, hanti⟩, i, j⟩ ↦
        have hA : α ∈ A.support := MvPolynomial.mem_support_iff.mpr (by
          intro h0; exact absurd i.2 (by simp [h0]))
        have hC : β ∈ C.support := MvPolynomial.mem_support_iff.mpr (by
          intro h0; exact absurd j.2 (by simp [h0]))
        ⟨(⟨⟨α, hA⟩, i⟩, ⟨⟨β, hC⟩, j⟩), Finset.mem_antidiagonal.mp hanti⟩
      left_inv := by
        rintro ⟨⟨⟨⟨α, hα⟩, i⟩, ⟨⟨β, hβ⟩, j⟩⟩, hdeg⟩
        rfl
      right_inv := by
        rintro ⟨⟨⟨α, β⟩, hanti⟩, i, j⟩
        rfl }

private noncomputable def polyTermFiberProdEquiv {σ : Type*} [DecidableEq σ]
    (A C : MvPolynomial σ ℕ) (γ : σ →₀ ℕ) :
    { p : PolyTerm A × PolyTerm C // polyTermDeg p.1 + polyTermDeg p.2 = γ } ≃
      { t : PolyTerm (A * C) // polyTermDeg t = γ } := by
  classical
  let e1 := prodTermFiberEquiv A C γ
  let e3 := (polyTermFiberEquiv (A * C) γ).symm
  have hcard :
      Fintype.card (Σ x : Finset.antidiagonal γ, Fin (A.coeff x.1.1) × Fin (C.coeff x.1.2)) =
        Fintype.card (Fin ((A * C).coeff γ)) := by
    rw [Fintype.card_sigma, Fintype.card_fin, MvPolynomial.coeff_mul A C γ]
    rw [← Finset.sum_attach (Finset.antidiagonal γ) (fun x ↦ A.coeff x.1 * C.coeff x.2)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  exact e1.trans ((Fintype.equivOfCardEq hcard).trans e3)

/-- Canonical degree-preserving bijection between `PolyTerm A × PolyTerm C` and
`PolyTerm (A * C)`. -/
noncomputable def polyTermMulEquiv {σ : Type*} (A C : MvPolynomial σ ℕ) :
    PolyTerm A × PolyTerm C ≃ PolyTerm (A * C) := by
  classical
  exact (Equiv.sigmaFiberEquiv (fun p : PolyTerm A × PolyTerm C ↦
    polyTermDeg p.1 + polyTermDeg p.2)).symm.trans
    ((Equiv.sigmaCongrRight (polyTermFiberProdEquiv A C)).trans
      (Equiv.sigmaFiberEquiv (polyTermDeg (P := A * C))))

/-- `polyTermMulEquiv` preserves total exponent degree. -/
theorem polyTermMulEquiv_deg {σ : Type*} (A C : MvPolynomial σ ℕ)
    (p : PolyTerm A × PolyTerm C) :
    polyTermDeg (polyTermMulEquiv A C p) = polyTermDeg p.1 + polyTermDeg p.2 := by
  classical
  exact ((polyTermFiberProdEquiv A C (polyTermDeg p.1 + polyTermDeg p.2)) ⟨p, rfl⟩).2

end PolyTerms

section NewtonPolytope

open MvPolynomial
open scoped RealInnerProductSpace

/-- An exponent `ω` is an **extreme monomial** of `C` (`lrs.tex:521-524`) if `ω` appears in `C`
with multiplicity `1` and strictly maximizes some real linear functional `ℓ : (σ → ℝ) →ₗ[ℝ] ℝ`
over all exponents in `C.support`. -/
@[expose] def IsExtremeMonomial {σ : Type*} (C : MvPolynomial σ ℕ) (ω : σ →₀ ℕ) : Prop :=
  ω ∈ C.support ∧ C.coeff ω = 1 ∧
    ∃ ℓ : (σ → ℝ) →ₗ[ℝ] ℝ,
      ∀ α ∈ C.support, α ≠ ω → ℓ (exponentCast α) < ℓ (exponentCast ω)

/-- Definitional unfolding of `IsExtremeMonomial`. -/
theorem isExtremeMonomial_def {σ : Type*} (C : MvPolynomial σ ℕ) (ω : σ →₀ ℕ) :
    IsExtremeMonomial C ω =
      (ω ∈ C.support ∧ C.coeff ω = 1 ∧
        ∃ ℓ : (σ → ℝ) →ₗ[ℝ] ℝ,
          ∀ α ∈ C.support, α ≠ ω → ℓ (exponentCast α) < ℓ (exponentCast ω)) :=
  rfl

/-- Characterization of `IsExtremeMonomial`. -/
@[simp]
theorem isExtremeMonomial_iff {σ : Type*} {C : MvPolynomial σ ℕ} {ω : σ →₀ ℕ} :
    IsExtremeMonomial C ω ↔
      ω ∈ C.support ∧ C.coeff ω = 1 ∧
        ∃ ℓ : (σ → ℝ) →ₗ[ℝ] ℝ,
          ∀ α ∈ C.support, α ≠ ω → ℓ (exponentCast α) < ℓ (exponentCast ω) :=
  Iff.rfl

private lemma mem_extremePoints_of_strictMax {σ : Type*} (C : MvPolynomial σ ℕ) {ω : σ →₀ ℕ}
    (hω : ω ∈ C.support) (ℓ : (σ → ℝ) →ₗ[ℝ] ℝ)
    (hmax : ∀ α ∈ C.support, α ≠ ω → ℓ (exponentCast α) < ℓ (exponentCast ω)) :
    exponentCast ω ∈ C.newtonPolytope.extremePoints ℝ := by
  rw [mem_extremePoints]
  refine ⟨C.exponentCast_mem_newtonPolytope hω, ?_⟩
  let v : σ → ℝ := exponentCast ω
  let K : Set (σ → ℝ) := { y | y = v ∨ ℓ y < ℓ v }
  have hKconv : Convex ℝ K := by
    intro y₁ hy₁ y₂ hy₂ a b ha hb hab
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1
      simpa using hy₂
    · rcases eq_or_lt_of_le hb with rfl | hb_pos
      · have ha1 : a = 1 := by linarith
        subst ha1
        simpa using hy₁
      · have hv_comb : a * ℓ v + b * ℓ v = ℓ v := by rw [← add_mul, hab, one_mul]
        rcases hy₁ with rfl | h1 <;> rcases hy₂ with rfl | h2
        · left; rw [← add_smul, hab, one_smul]
        · right
          rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
          linarith [mul_lt_mul_of_pos_left h2 hb_pos]
        · right
          rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
          linarith [mul_lt_mul_of_pos_left h1 ha_pos]
        · right
          rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
          linarith [mul_lt_mul_of_pos_left h1 ha_pos, mul_lt_mul_of_pos_left h2 hb_pos]
  have hsubK : C.newtonPolytope ⊆ K := by
    rw [newtonPolytope_def]
    apply convexHull_min _ hKconv
    rintro _ ⟨α, hα, rfl⟩
    by_cases hαω : α = ω
    · left; subst hαω; rfl
    · right; exact hmax α hα hαω
  have hle : ∀ x ∈ C.newtonPolytope, ℓ x ≤ ℓ v := fun x hx ↦ by
    rcases hsubK hx with rfl | hlt
    · exact le_rfl
    · exact le_of_lt hlt
  intro x₁ hx₁ x₂ hx₂ hseg
  rcases hseg with ⟨a, b, ha, hb, hab, heq⟩
  have hℓeq : a * ℓ x₁ + b * ℓ x₂ = ℓ v := by
    have := congrArg ℓ heq
    simpa [smul_eq_mul] using this
  have h1le : ℓ x₁ ≤ ℓ v := hle x₁ hx₁
  have h2le : ℓ x₂ ≤ ℓ v := hle x₂ hx₂
  have hv_comb : a * ℓ v + b * ℓ v = ℓ v := by rw [← add_mul, hab, one_mul]
  have h1eq : ℓ x₁ = ℓ v := le_antisymm h1le (by
    by_contra hlt
    push Not at hlt
    linarith [mul_lt_mul_of_pos_left hlt ha, mul_le_mul_of_nonneg_left h2le hb.le])
  have h2eq : ℓ x₂ = ℓ v := le_antisymm h2le (by
    by_contra hlt
    push Not at hlt
    linarith [mul_le_mul_of_nonneg_left h1le ha.le, mul_lt_mul_of_pos_left hlt hb])
  constructor
  · rcases hsubK hx₁ with h | h
    · exact h
    · exact absurd h1eq (ne_of_lt h)
  · rcases hsubK hx₂ with h | h
    · exact h
    · exact absurd h2eq (ne_of_lt h)

private lemma exists_strictMax_of_mem_extremePoints {σ : Type*}
    (C : MvPolynomial σ ℕ) {ω : σ →₀ ℕ} (hω : ω ∈ C.support)
    (hext : exponentCast ω ∈ C.newtonPolytope.extremePoints ℝ) :
    ∃ ℓ : (σ → ℝ) →ₗ[ℝ] ℝ,
      ∀ α ∈ C.support, α ≠ ω → ℓ (exponentCast α) < ℓ (exponentCast ω) := by
  classical
  let S : Finset σ := C.vars
  let E := EuclideanSpace ℝ S
  let res : (σ → ℝ) →ₗ[ℝ] E :=
    { toFun := fun f ↦ WithLp.toLp 2 (fun i : S ↦ f i.1)
      map_add' := fun _ _ ↦ by ext i; rfl
      map_smul' := fun _ _ ↦ by ext i; rfl }
  let incl : E →ₗ[ℝ] (σ → ℝ) :=
    { toFun := fun x i ↦ if hi : i ∈ S then x ⟨i, hi⟩ else 0
      map_add' := fun x y ↦ by
        ext i
        by_cases hi : i ∈ S <;> simp [hi]; rfl
      map_smul' := fun r x ↦ by
        ext i
        by_cases hi : i ∈ S <;> simp [hi]; rfl }
  have hincl_res_of_supp :
      ∀ α ∈ C.support, incl (res (exponentCast α)) = exponentCast α := by
    intro α hα
    ext i
    change (if hi : i ∈ S then (α i : ℝ) else 0) = (α i : ℝ)
    split_ifs with hi
    · rfl
    · simp [MvPolynomial.mem_support_notMem_vars_zero hα hi]
  have hincl_res_hull : ∀ x ∈ C.newtonPolytope, incl (res x) = x := by
    intro x hx
    have hsub : C.newtonPolytope ⊆ { y : σ → ℝ | incl (res y) = y } := by
      rw [newtonPolytope_def]
      refine convexHull_min ?_ ?_
      · rintro _ ⟨α, hα, rfl⟩
        exact hincl_res_of_supp α hα
      · intro y₁ hy₁ y₂ hy₂ a b _ _ _
        simp only [Set.mem_ofPred_eq] at hy₁ hy₂ ⊢
        rw [map_add, map_smul, map_smul, map_add, map_smul, map_smul, hy₁, hy₂]
    exact hsub hx
  let P : Set E := res '' C.newtonPolytope
  have hP_hull : P = convexHull ℝ ((C.support.image (fun α ↦ res (exponentCast α)) : Finset E) :
      Set E) := by
    dsimp only [P]
    rw [newtonPolytope_def, exponentSupport_def, LinearMap.image_convexHull, Finset.coe_image,
      Set.image_image]
  have hP_poly : Convex.IsPolytope P := by
    refine (Convex.isPolytope_and_nonempty_iff.mpr ?_).1
    refine ⟨C.support.image (fun α ↦ res (exponentCast α)),
      ⟨res (exponentCast ω), Finset.mem_image_of_mem _ hω⟩, hP_hull.symm⟩
  let w : E := res (exponentCast ω)
  have hwP : w ∈ P := ⟨exponentCast ω, C.exponentCast_mem_newtonPolytope hω, rfl⟩
  have hw_ext : w ∈ P.extremePoints ℝ := by
    rw [mem_extremePoints]
    refine ⟨hwP, ?_⟩
    rintro y₁ ⟨x₁, hx₁, rfl⟩ y₂ ⟨x₂, hx₂, rfl⟩ ⟨a, b, ha, hb, hab, heq⟩
    have heq' : a • x₁ + b • x₂ = exponentCast ω := by
      have h := congrArg incl heq
      simpa only [w, map_add, map_smul, hincl_res_hull x₁ hx₁, hincl_res_hull x₂ hx₂,
        hincl_res_hull (exponentCast ω) (C.exponentCast_mem_newtonPolytope hω)] using h
    have hx_ext := (mem_extremePoints.mp hext).2 x₁ hx₁ x₂ hx₂ ⟨a, b, ha, hb, hab, heq'⟩
    exact ⟨congrArg res hx_ext.1, congrArg res hx_ext.2⟩
  have hmin : Convex.minimalFace P w = {w} :=
    (Convex.minimalFace_eq_singleton_iff hP_poly hwP).mpr hw_ext
  have hface : Convex.IsFace P {w} := hmin ▸ Convex.isFace_minimalFace hP_poly hwP
  obtain ⟨u, hu⟩ := (Convex.isFace_iff_exists_supportFaceSet (Set.singleton_nonempty w)).mp hface
  let ℓ : (σ → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f ↦ ⟪res f, u⟫
      map_add' := fun f g ↦ by simp [inner_add_left]
      map_smul' := fun r f ↦ by simp [inner_smul_left] }
  refine ⟨ℓ, fun α hα hαω ↦ ?_⟩
  have hw_mem : w ∈ Convex.supportFaceSet P u := hu ▸ Set.mem_singleton w
  have hyP : res (exponentCast α) ∈ P :=
    ⟨exponentCast α, C.exponentCast_mem_newtonPolytope hα, rfl⟩
  have hy_ne : res (exponentCast α) ≠ w := by
    intro h
    have hi := congrArg incl h
    rw [hincl_res_of_supp α hα, hincl_res_of_supp ω hω] at hi
    exact hαω (exponentCast_injective hi)
  have hle : ⟪res (exponentCast α), u⟫ ≤ ⟪w, u⟫ :=
    (Convex.mem_supportFaceSet_iff.mp hw_mem).2 _ hyP
  have hlt : ⟪res (exponentCast α), u⟫ < ⟪w, u⟫ := by
    refine lt_of_le_of_ne hle fun heq ↦ hy_ne ?_
    have hy_face : res (exponentCast α) ∈ Convex.supportFaceSet P u := by
      rw [Convex.mem_supportFaceSet_iff]
      exact ⟨hyP, fun z hz ↦ heq ▸ (Convex.mem_supportFaceSet_iff.mp hw_mem).2 z hz⟩
    rw [← hu] at hy_face
    exact Set.mem_singleton_iff.mp hy_face
  exact hlt

/-- **Newton polytope equivalence** (`lrs.tex:521-524`):
an exponent `ω` is an extreme monomial of `C` (multiplicity `1` and strictly maximizing a real
linear functional over `C.support`) if and only if `C.coeff ω = 1` and `exponentCast ω` is an
extreme point (vertex) of `C.newtonPolytope`. -/
theorem isExtremeMonomial_iff_coeff_one_and_mem_extremePoints {σ : Type*}
    (C : MvPolynomial σ ℕ) (ω : σ →₀ ℕ) :
    IsExtremeMonomial C ω ↔
      C.coeff ω = 1 ∧ exponentCast ω ∈ C.newtonPolytope.extremePoints ℝ := by
  constructor
  · rintro ⟨hω, hcoeff, ℓ, hmax⟩
    exact ⟨hcoeff, mem_extremePoints_of_strictMax C hω ℓ hmax⟩
  · rintro ⟨hcoeff, hext⟩
    have himg : exponentCast ω ∈ C.exponentSupport :=
      extremePoints_newtonPolytope_subset C hext
    obtain ⟨ω', hω', hω_eq⟩ := mem_exponentSupport_iff.mp himg
    obtain rfl : ω' = ω := exponentCast_injective hω_eq
    exact ⟨hω', hcoeff, exists_strictMax_of_mem_extremePoints C hω' hext⟩

end NewtonPolytope

section ExtremeDivisionProp

open MvPolynomial

private lemma strictMax_extremeTerm {σ : Type*} (C : MvPolynomial σ ℕ) {ω : σ →₀ ℕ}
    (hω_supp : ω ∈ C.support) (hω_coeff : C.coeff ω = 1) (ℓ : (σ → ℝ) →ₗ[ℝ] ℝ)
    (hmax : ∀ α ∈ C.support, α ≠ ω → ℓ (exponentCast α) < ℓ (exponentCast ω)) :
    ∀ c : PolyTerm C, c ≠ extremeTerm C ω hω_supp hω_coeff →
      (ℓ.toAddMonoidHom.comp (exponentCastAddMonoidHom σ)) (polyTermDeg c) <
        (ℓ.toAddMonoidHom.comp (exponentCastAddMonoidHom σ))
          (polyTermDeg (extremeTerm C ω hω_supp hω_coeff)) := by
  intro c hc
  by_cases hdeg : polyTermDeg c = ω
  · exfalso
    apply hc
    rcases c with ⟨⟨α, hα⟩, i⟩
    dsimp only [polyTermDeg] at hdeg
    subst hdeg
    refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
    exact Nat.lt_one_iff.mp (hω_coeff ▸ i.2)
  · exact hmax c.1.1 c.1.2 hdeg

/-- **Proposition (Extreme division, product-term form)** (, `lrs.tex:581-585`):
for multinomials `A, B, C : MvPolynomial σ ℕ` and any extreme monomial `ω` of `C`, any pair of
degree-preserving bijections `F : PolyTerm A × PolyTerm C ≃ PolyTerm B × PolyTerm C` and
`G : PolyTerm B × PolyTerm C ≃ PolyTerm A × PolyTerm C` is X-divisible for the unique term
`extremeTerm C ω`. -/
theorem extreme_division_multinomial_prod {σ : Type*} (A B C : MvPolynomial σ ℕ)
    {ω : σ →₀ ℕ} (hω : IsExtremeMonomial C ω)
    (F : PolyTerm A × PolyTerm C ≃ PolyTerm B × PolyTerm C)
    (G : PolyTerm B × PolyTerm C ≃ PolyTerm A × PolyTerm C)
    (hF : ∀ a c, polyTermDeg (F (a, c)).1 + polyTermDeg (F (a, c)).2 =
      polyTermDeg a + polyTermDeg c)
    (hG : ∀ b c, polyTermDeg (G (b, c)).1 + polyTermDeg (G (b, c)).2 =
      polyTermDeg b + polyTermDeg c) :
    IsXDivisible F G (extremeTerm C ω hω.1 hω.2.1) := by
  rcases hω with ⟨hω_supp, hω_coeff, ℓ, hmax⟩
  exact isXDivisible_of_graded polyTermDeg polyTermDeg polyTermDeg F G
    (extremeTerm C ω hω_supp hω_coeff) hF hG
    (ℓ.toAddMonoidHom.comp (exponentCastAddMonoidHom σ))
    (strictMax_extremeTerm C hω_supp hω_coeff ℓ hmax)

/-- **Proposition (Extreme division, explicit degree-preserving bijections)** (,
`lrs.tex:581-585`): for any extreme monomial `ω` of `C` and degree-preserving bijections `F` and
`G` between `PolyTerm A × PolyTerm C` and `PolyTerm B × PolyTerm C`, `xdiv` produces total
degree-preserving bijections `f : PolyTerm A ≃ PolyTerm B` and `g : PolyTerm B ≃ PolyTerm A`
computing `xdivF` and `xdivG` at `extremeTerm C ω`. -/
theorem extreme_division_multinomial_bijections {σ : Type*} (A B C : MvPolynomial σ ℕ)
    {ω : σ →₀ ℕ} (hω : IsExtremeMonomial C ω)
    (F : PolyTerm A × PolyTerm C ≃ PolyTerm B × PolyTerm C)
    (G : PolyTerm B × PolyTerm C ≃ PolyTerm A × PolyTerm C)
    (hF : ∀ a c, polyTermDeg (F (a, c)).1 + polyTermDeg (F (a, c)).2 =
      polyTermDeg a + polyTermDeg c)
    (hG : ∀ b c, polyTermDeg (G (b, c)).1 + polyTermDeg (G (b, c)).2 =
      polyTermDeg b + polyTermDeg c) :
    ∃ (f : PolyTerm A ≃ PolyTerm B) (g : PolyTerm B ≃ PolyTerm A),
      (∀ a : PolyTerm A,
        f a ∈ xdivF F G (extremeTerm C ω hω.1 hω.2.1) a ∧
          polyTermDeg (f a) = polyTermDeg a) ∧
      (∀ b : PolyTerm B,
        g b ∈ xdivG F G (extremeTerm C ω hω.1 hω.2.1) b ∧
          polyTermDeg (g b) = polyTermDeg b) := by
  rcases hω with ⟨hω_supp, hω_coeff, ℓ, hmax⟩
  exact exists_xdiv_bijections_of_graded polyTermDeg polyTermDeg polyTermDeg F G
    (extremeTerm C ω hω_supp hω_coeff) hF hG
    (ℓ.toAddMonoidHom.comp (exponentCastAddMonoidHom σ))
    (strictMax_extremeTerm C hω_supp hω_coeff ℓ hmax)

/-- **Proposition (Extreme division, `A * C` and `B * C` form)** (,
`lrs.tex:581-585`): transporting degree-preserving bijections between `PolyTerm (A * C)` and
`PolyTerm (B * C)` across `polyTermMulEquiv` gives an X-divisible pair for any extreme monomial
`ω` of `C`. -/
theorem extreme_division_multinomial {σ : Type*} (A B C : MvPolynomial σ ℕ)
    {ω : σ →₀ ℕ} (hω : IsExtremeMonomial C ω)
    (F₀ : PolyTerm (A * C) ≃ PolyTerm (B * C))
    (G₀ : PolyTerm (B * C) ≃ PolyTerm (A * C))
    (hF₀ : ∀ p, polyTermDeg (F₀ p) = polyTermDeg p)
    (hG₀ : ∀ q, polyTermDeg (G₀ q) = polyTermDeg q) :
    let F : PolyTerm A × PolyTerm C ≃ PolyTerm B × PolyTerm C :=
      (polyTermMulEquiv A C).trans (F₀.trans (polyTermMulEquiv B C).symm)
    let G : PolyTerm B × PolyTerm C ≃ PolyTerm A × PolyTerm C :=
      (polyTermMulEquiv B C).trans (G₀.trans (polyTermMulEquiv A C).symm)
    IsXDivisible F G (extremeTerm C ω hω.1 hω.2.1) := by
  intro F G
  refine extreme_division_multinomial_prod A B C hω F G ?_ ?_
  · intro a c
    have hmul : polyTermDeg ((polyTermMulEquiv B C) (F (a, c))) =
        polyTermDeg (F (a, c)).1 + polyTermDeg (F (a, c)).2 :=
      polyTermMulEquiv_deg B C (F (a, c))
    dsimp only [F, Equiv.trans_apply] at hmul
    rw [Equiv.apply_symm_apply, hF₀, polyTermMulEquiv_deg] at hmul
    exact hmul.symm
  · intro b c
    have hmul : polyTermDeg ((polyTermMulEquiv A C) (G (b, c))) =
        polyTermDeg (G (b, c)).1 + polyTermDeg (G (b, c)).2 :=
      polyTermMulEquiv_deg A C (G (b, c))
    dsimp only [G, Equiv.trans_apply] at hmul
    rw [Equiv.apply_symm_apply, hG₀, polyTermMulEquiv_deg] at hmul
    exact hmul.symm

end ExtremeDivisionProp

section BoundaryCounterexample

open MvPolynomial

/-- Degree-preserving involution on `PolyTerm A × PolyTerm C` for `A = X 0 + X 1` and
`C = 1 + (X 0)^2 + X 0 * X 1 + (X 1)^2` that swaps the two pairs of degree `(2, 1)` and swaps
the two pairs of degree `(1, 2)`, creating an infinite `xdiv` cycle at `ω = X 0 * X 1`. -/
private noncomputable def counterSwap {A C : MvPolynomial (Fin 2) ℕ}
    (tX tY : PolyTerm A) (tX2 tXY tY2 : PolyTerm C) :
    PolyTerm A × PolyTerm C ≃ PolyTerm A × PolyTerm C :=
  (Equiv.swap (tX, tXY) (tY, tX2)).trans (Equiv.swap (tY, tXY) (tX, tY2))

mutual
  private theorem noCycleF {A B C : Type*} {F : A × C ≃ B × C} {G : B × C ≃ A × C} {ω : C}
      {tX : A} {tY : B} {z1 z2 : C} (hF : F (tX, ω) = (tY, z1)) (hG : G (tY, ω) = (tX, z2))
      (hz1 : z1 ≠ ω) (hz2 : z2 ≠ ω) {a : A} {b : B} (h : XDivF F G ω a b) : a ≠ tX :=
    match h with
    | .intro hw => fun ha ↦
      noCycleWF hF hG hz1 hz2 hw ((congrArg (fun x ↦ F (x, ω)) ha).trans hF)
  termination_by structural h

  private theorem noCycleG {A B C : Type*} {F : A × C ≃ B × C} {G : B × C ≃ A × C} {ω : C}
      {tX : A} {tY : B} {z1 z2 : C} (hF : F (tX, ω) = (tY, z1)) (hG : G (tY, ω) = (tX, z2))
      (hz1 : z1 ≠ ω) (hz2 : z2 ≠ ω) {b : B} {a : A} (h : XDivG F G ω b a) : b ≠ tY :=
    match h with
    | .intro hw => fun hb ↦
      noCycleWG hF hG hz1 hz2 hw ((congrArg (fun y ↦ G (y, ω)) hb).trans hG)
  termination_by structural h

  private theorem noCycleWF {A B C : Type*} {F : A × C ≃ B × C} {G : B × C ≃ A × C} {ω : C}
      {tX : A} {tY : B} {z1 z2 : C} (hF : F (tX, ω) = (tY, z1)) (hG : G (tY, ω) = (tX, z2))
      (hz1 : z1 ≠ ω) (hz2 : z2 ≠ ω) {p : B × C} {b : B} (h : XDivWhileF F G ω p b) :
      p ≠ (tY, z1) :=
    match h with
    | .stop _ => fun h ↦ hz1 (congrArg Prod.snd h).symm
    | .step _ hg _ => fun h ↦ noCycleG hF hG hz1 hz2 hg (congrArg Prod.fst h)
  termination_by structural h

  private theorem noCycleWG {A B C : Type*} {F : A × C ≃ B × C} {G : B × C ≃ A × C} {ω : C}
      {tX : A} {tY : B} {z1 z2 : C} (hF : F (tX, ω) = (tY, z1)) (hG : G (tY, ω) = (tX, z2))
      (hz1 : z1 ≠ ω) (hz2 : z2 ≠ ω) {p : A × C} {a : A} (h : XDivWhileG F G ω p a) :
      p ≠ (tX, z2) :=
    match h with
    | .stop _ => fun h ↦ hz2 (congrArg Prod.snd h).symm
    | .step _ hf _ => fun h ↦ noCycleF hF hG hz1 hz2 hf (congrArg Prod.fst h)
  termination_by structural h
end

/-- **Boundary vs. extreme point counterexample** (`lrs.tex:523` / `README.md#formalization-notes`):
for $C = 1 + x^2 + xy + y^2$, $A = B = x + y$, and $\omega = xy$:
1. $\omega$ has multiplicity $1$ in $C$ (`C.coeff ω = 1`);
2. `C.newtonPolytope` is the full-dimensional triangle $\mathrm{conv}\{(0,0), (2,0), (0,2)\}$ in
   $\mathbb{R}^2$ with nonempty interior;
3. `exponentCast ω` lies on the topological boundary (`frontier`) of `C.newtonPolytope` in
   $\mathbb{R}^2$;
4. `exponentCast ω` is neither an extreme point (`Set.extremePoints ℝ`) of `C.newtonPolytope` nor
   is `ω` an extreme monomial (`IsExtremeMonomial C ω`);
5. there exists a degree-preserving bijection
   `F : PolyTerm A × PolyTerm C ≃ PolyTerm A × PolyTerm C` such that `(F, F.symm)` is NOT
   X-divisible for `extremeTerm C ω`. -/
theorem boundaryNonExtremeCounterexample :
    let C : MvPolynomial (Fin 2) ℕ := 1 + X 0 ^ 2 + X 0 * X 1 + X 1 ^ 2
    let A : MvPolynomial (Fin 2) ℕ := X 0 + X 1
    let ω : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
    ∃ (hω : ω ∈ C.support) (hcoeff : C.coeff ω = 1),
      (interior C.newtonPolytope).Nonempty ∧
      exponentCast ω ∈ frontier C.newtonPolytope ∧
      exponentCast ω ∉ C.newtonPolytope.extremePoints ℝ ∧
      ¬ IsExtremeMonomial C ω ∧
      ∃ F : PolyTerm A × PolyTerm C ≃ PolyTerm A × PolyTerm C,
        (∀ a c, polyTermDeg (F (a, c)).1 + polyTermDeg (F (a, c)).2 =
          polyTermDeg a + polyTermDeg c) ∧
        ¬ IsXDivisible F F.symm (extremeTerm C ω hω hcoeff) := by
  intro C A ω
  let dX : Fin 2 →₀ ℕ := Finsupp.single 0 1
  let dY : Fin 2 →₀ ℕ := Finsupp.single 1 1
  let dX2 : Fin 2 →₀ ℕ := Finsupp.single 0 2
  let dY2 : Fin 2 →₀ ℕ := Finsupp.single 1 2
  have h1_eq : (1 : MvPolynomial (Fin 2) ℕ) = monomial 0 1 := by
    rw [← map_one MvPolynomial.C, ← congrFun MvPolynomial.monomial_zero' 1]
  have hX0 : (X 0 : MvPolynomial (Fin 2) ℕ) = monomial dX 1 := by
    simpa only [pow_one] using (X_pow_eq_monomial (R := ℕ) (n := (0 : Fin 2)) (e := 1))
  have hX1 : (X 1 : MvPolynomial (Fin 2) ℕ) = monomial dY 1 := by
    simpa only [pow_one] using (X_pow_eq_monomial (R := ℕ) (n := (1 : Fin 2)) (e := 1))
  have hC : C = monomial 0 1 + monomial dX2 1 + monomial ω 1 + monomial dY2 1 := by
    dsimp only [C, dX2, dY2, ω]
    rw [h1_eq, X_pow_eq_monomial, X_pow_eq_monomial, hX0, hX1, monomial_mul_monomial, mul_one]
  have hA : A = monomial dX 1 + monomial dY 1 := by dsimp only [A]; rw [hX0, hX1]
  have hC_coeff : ∀ m, C.coeff m = (if 0 = m then 1 else 0) + (if dX2 = m then 1 else 0) +
      (if ω = m then 1 else 0) + (if dY2 = m then 1 else 0) := by
    intro m
    rw [← lcoeff_apply ℕ m C, hC, map_add, map_add, map_add]
    simp only [lcoeff_apply, coeff_monomial]
  have hA_coeff : ∀ m, A.coeff m = (if dX = m then 1 else 0) + (if dY = m then 1 else 0) := by
    intro m
    rw [← lcoeff_apply ℕ m A, hA, map_add]
    simp only [lcoeff_apply, coeff_monomial]
  have hdXY : dX ≠ dY := fun h ↦ by have := DFunLike.congr_fun h 0; simp [dX, dY] at this
  have h0_ω : (0 : Fin 2 →₀ ℕ) ≠ ω := fun h ↦ by
    have := DFunLike.congr_fun h 0; simp [ω] at this
  have hdX2_ω : dX2 ≠ ω := fun h ↦ by have := DFunLike.congr_fun h 1; simp [dX2, ω] at this
  have hdY2_ω : dY2 ≠ ω := fun h ↦ by have := DFunLike.congr_fun h 0; simp [dY2, ω] at this
  have h0_dX2 : (0 : Fin 2 →₀ ℕ) ≠ dX2 := fun h ↦ by
    have := DFunLike.congr_fun h 0; simp [dX2] at this
  have h0_dY2 : (0 : Fin 2 →₀ ℕ) ≠ dY2 := fun h ↦ by
    have := DFunLike.congr_fun h 1; simp [dY2] at this
  have hdX2_dY2 : dX2 ≠ dY2 := fun h ↦ by
    have := DFunLike.congr_fun h 0; simp [dX2, dY2] at this
  have hcoeff : C.coeff ω = 1 := by rw [hC_coeff]; simp [h0_ω, hdX2_ω, hdY2_ω]
  have h0_coeff : C.coeff 0 = 1 := by
    rw [hC_coeff]; simp [h0_dX2.symm, h0_ω.symm, h0_dY2.symm]
  have hdX2_coeff : C.coeff dX2 = 1 := by
    rw [hC_coeff]; simp [h0_dX2, hdX2_ω.symm, hdX2_dY2.symm]
  have hdY2_coeff : C.coeff dY2 = 1 := by
    rw [hC_coeff]; simp [h0_dY2, hdX2_dY2, hdY2_ω.symm]
  have hdX_coeff : A.coeff dX = 1 := by rw [hA_coeff]; simp [hdXY.symm]
  have hdY_coeff : A.coeff dY = 1 := by rw [hA_coeff]; simp [hdXY]
  have hω_supp : ω ∈ C.support := MvPolynomial.mem_support_iff.mpr (by simp [hcoeff])
  have h0_supp : (0 : Fin 2 →₀ ℕ) ∈ C.support :=
    MvPolynomial.mem_support_iff.mpr (by simp [h0_coeff])
  have hdX2_supp : dX2 ∈ C.support := MvPolynomial.mem_support_iff.mpr (by simp [hdX2_coeff])
  have hdY2_supp : dY2 ∈ C.support := MvPolynomial.mem_support_iff.mpr (by simp [hdY2_coeff])
  have hdX_supp : dX ∈ A.support := MvPolynomial.mem_support_iff.mpr (by simp [hdX_coeff])
  have hdY_supp : dY ∈ A.support := MvPolynomial.mem_support_iff.mpr (by simp [hdY_coeff])
  have hint_nonempty : (interior C.newtonPolytope).Nonempty := by
    refine ⟨fun _ ↦ (1 / 2 : ℝ), mem_interior.mpr ⟨Metric.ball (fun _ ↦ (1 / 2 : ℝ)) (1 / 4),
      ?_, Metric.isOpen_ball, Metric.mem_ball_self (by norm_num)⟩⟩
    intro y hy
    rw [Metric.mem_ball, dist_pi_lt_iff (by norm_num : (0 : ℝ) < 1 / 4)] at hy
    have hy0 := abs_lt.mp (Real.dist_eq (y 0) (1 / 2) ▸ hy 0)
    have hy1 := abs_lt.mp (Real.dist_eq (y 1) (1 / 2) ▸ hy 1)
    let w : Fin 3 → ℝ := fun k ↦
      if k = 0 then 1 - (y 0 + y 1) / 2 else if k = 1 then y 0 / 2 else y 1 / 2
    let z : Fin 3 → (Fin 2 → ℝ) := fun k ↦
      if k = 0 then exponentCast 0 else if k = 1 then exponentCast dX2 else exponentCast dY2
    have hw_nonneg : ∀ k ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ w k := by
      intro k _
      fin_cases k <;> dsimp only [w] <;> norm_num <;> linarith
    have hw_sum : ∑ k : Fin 3, w k = 1 := by
      rw [Fin.sum_univ_three]
      dsimp only [w]
      norm_num
      ring
    have hz_mem : ∀ k ∈ (Finset.univ : Finset (Fin 3)), z k ∈ C.newtonPolytope := by
      intro k _
      fin_cases k
      · exact C.exponentCast_mem_newtonPolytope h0_supp
      · exact C.exponentCast_mem_newtonPolytope hdX2_supp
      · exact C.exponentCast_mem_newtonPolytope hdY2_supp
    have hsum_eq : ∑ k : Fin 3, w k • z k = y := by
      ext i
      rw [Fin.sum_univ_three]
      fin_cases i <;> simp [w, z, dX2, dY2]
    exact hsum_eq ▸ (C.convex_newtonPolytope.sum_mem hw_nonneg hw_sum hz_mem)
  have hfront : exponentCast ω ∈ frontier C.newtonPolytope := by
    have hmem : exponentCast ω ∈ C.newtonPolytope := C.exponentCast_mem_newtonPolytope hω_supp
    have hsub_half : ∀ x ∈ C.newtonPolytope, x 0 + x 1 ≤ 2 := by
      intro x hx
      have hH_conv : Convex ℝ { y : Fin 2 → ℝ | y 0 + y 1 ≤ 2 } := by
        intro y₁ hy₁ y₂ hy₂ a b ha hb hab
        simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hy₁ hy₂ ⊢
        have h1 := mul_le_mul_of_nonneg_left hy₁ ha
        have h2 := mul_le_mul_of_nonneg_left hy₂ hb
        have h3 : a * 2 + b * 2 = 2 := by rw [← add_mul, hab, one_mul]
        linarith
      have hsub : C.newtonPolytope ⊆ { y : Fin 2 → ℝ | y 0 + y 1 ≤ 2 } := by
        rw [newtonPolytope_def]
        refine convexHull_min ?_ hH_conv
        rintro _ ⟨α, hα, rfl⟩
        have hne0 : C.coeff α ≠ 0 := MvPolynomial.mem_support_iff.mp hα
        rw [hC_coeff] at hne0
        by_cases ha0 : (0 : Fin 2 →₀ ℕ) = α
        · subst ha0; simp [Set.mem_ofPred_eq]
        · by_cases ha1 : dX2 = α
          · subst ha1; simp [Set.mem_ofPred_eq, dX2]
          · by_cases ha2 : ω = α
            · subst ha2; simp [Set.mem_ofPred_eq, ω]; norm_num
            · by_cases ha3 : dY2 = α
              · subst ha3; simp [Set.mem_ofPred_eq, dY2]
              · exfalso; apply hne0; simp [ha0, ha1, ha2, ha3]
      exact hsub hx
    refine ⟨subset_closure hmem, fun hint ↦ ?_⟩
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior _ hint
    let p : Fin 2 → ℝ := exponentCast ω
    let q : Fin 2 → ℝ := fun i ↦ p i + r / 2
    have hq_dist : dist q p < r := by
      rw [dist_pi_lt_iff hr]
      intro i
      dsimp only [q]
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hr)]
      exact half_lt_self hr
    have hq_le : q 0 + q 1 ≤ 2 := hsub_half q (interior_subset (hball hq_dist))
    have hp0 : p 0 = 1 := by simp [p, ω]
    have hp1 : p 1 = 1 := by simp [p, ω]
    dsimp only [q] at hq_le
    linarith
  have hnot_ext : exponentCast ω ∉ C.newtonPolytope.extremePoints ℝ := by
    intro h
    rw [mem_extremePoints] at h
    have hx1 : exponentCast dX2 ∈ C.newtonPolytope := C.exponentCast_mem_newtonPolytope hdX2_supp
    have hx2 : exponentCast dY2 ∈ C.newtonPolytope := C.exponentCast_mem_newtonPolytope hdY2_supp
    have hseg : exponentCast ω ∈ openSegment ℝ (exponentCast dX2) (exponentCast dY2) := by
      refine ⟨(1 / 2 : ℝ), (1 / 2 : ℝ), by norm_num, by norm_num, by norm_num, ?_⟩
      ext i
      fin_cases i <;> simp [ω, dX2, dY2]
    have heq := (h.2 (exponentCast dX2) hx1 (exponentCast dY2) hx2 hseg).1
    have := congrFun heq 0
    simp [dX2, ω] at this
  have hnot_ext_mon : ¬ IsExtremeMonomial C ω :=
    fun h ↦ hnot_ext ((isExtremeMonomial_iff_coeff_one_and_mem_extremePoints C ω).mp h).2
  refine ⟨hω_supp, hcoeff, hint_nonempty, hfront, hnot_ext, hnot_ext_mon, ?_⟩
  let tX : PolyTerm A := extremeTerm A dX hdX_supp hdX_coeff
  let tY : PolyTerm A := extremeTerm A dY hdY_supp hdY_coeff
  let tX2 : PolyTerm C := extremeTerm C dX2 hdX2_supp hdX2_coeff
  let tXY : PolyTerm C := extremeTerm C ω hω_supp hcoeff
  let tY2 : PolyTerm C := extremeTerm C dY2 hdY2_supp hdY2_coeff
  have hXY_ne1 : tXY ≠ tX2 := fun h ↦ hdX2_ω (congrArg polyTermDeg h).symm
  have hXY_ne2 : tXY ≠ tY2 := fun h ↦ hdY2_ω (congrArg polyTermDeg h).symm
  have hX_ne_Y : tX ≠ tY := fun h ↦ hdXY (congrArg polyTermDeg h)
  let F : PolyTerm A × PolyTerm C ≃ PolyTerm A × PolyTerm C :=
    counterSwap tX tY tX2 tXY tY2
  have hF_deg : ∀ a c, polyTermDeg (F (a, c)).1 + polyTermDeg (F (a, c)).2 =
      polyTermDeg a + polyTermDeg c := by
    intro a c
    have hd1 : polyTermDeg tX + polyTermDeg tXY = polyTermDeg tY + polyTermDeg tX2 := by
      ext i; fin_cases i <;> simp [tX, tY, tX2, tXY, dX, dY, dX2, ω]
    have hd2 : polyTermDeg tY + polyTermDeg tXY = polyTermDeg tX + polyTermDeg tY2 := by
      ext i; fin_cases i <;> simp [tX, tY, tY2, tXY, dX, dY, dY2, ω]
    have hp1 : (tX, tXY) ≠ (tY, tXY) := fun h ↦ hX_ne_Y (Prod.ext_iff.mp h).1
    have hp2 : (tX, tXY) ≠ (tX, tY2) := fun h ↦ hXY_ne2 (Prod.ext_iff.mp h).2
    have hp3 : (tY, tX2) ≠ (tY, tXY) := fun h ↦ hXY_ne1 (Prod.ext_iff.mp h).2.symm
    have hp4 : (tY, tX2) ≠ (tX, tY2) := fun h ↦ hX_ne_Y (Prod.ext_iff.mp h).1.symm
    dsimp only [F, counterSwap, Equiv.trans_apply]
    by_cases h1 : (a, c) = (tX, tXY)
    · rcases Prod.ext_iff.mp h1 with ⟨rfl, rfl⟩
      rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hp3 hp4]
      exact hd1.symm
    · by_cases h2 : (a, c) = (tY, tX2)
      · rcases Prod.ext_iff.mp h2 with ⟨rfl, rfl⟩
        rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hp1 hp2]
        exact hd1
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
        by_cases h3 : (a, c) = (tY, tXY)
        · rcases Prod.ext_iff.mp h3 with ⟨rfl, rfl⟩
          rw [Equiv.swap_apply_left]; exact hd2.symm
        · by_cases h4 : (a, c) = (tX, tY2)
          · rcases Prod.ext_iff.mp h4 with ⟨rfl, rfl⟩
            rw [Equiv.swap_apply_right]; exact hd2
          · rw [Equiv.swap_apply_of_ne_of_ne h3 h4]
  have hF_tX : F (tX, tXY) = (tY, tX2) := by
    have hp3 : (tY, tX2) ≠ (tY, tXY) := fun h ↦ hXY_ne1 (Prod.ext_iff.mp h).2.symm
    have hp4 : (tY, tX2) ≠ (tX, tY2) := fun h ↦ hX_ne_Y (Prod.ext_iff.mp h).1.symm
    dsimp only [F, counterSwap, Equiv.trans_apply]
    rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hp3 hp4]
  have hFs_tY : F.symm (tY, tXY) = (tX, tY2) := by
    have hp1 : (tX, tY2) ≠ (tX, tXY) := fun h ↦ hXY_ne2 (Prod.ext_iff.mp h).2.symm
    have hp2 : (tX, tY2) ≠ (tY, tX2) := fun h ↦ hX_ne_Y (Prod.ext_iff.mp h).1
    dsimp only [F, counterSwap, Equiv.trans_apply, Equiv.symm_trans_apply, Equiv.symm_swap]
    rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hp1 hp2]
  have hdiv_false : ¬ IsXDivisible F F.symm tXY := by
    intro hdiv
    rw [isXDivisible_iff] at hdiv
    obtain ⟨b, hb⟩ := hdiv.1 tX
    exact noCycleF hF_tX hFs_tY hXY_ne1.symm hXY_ne2.symm hb rfl
  exact ⟨F, hF_deg, hdiv_false⟩

end BoundaryCounterexample

end Papers.arxiv_2203_13836
