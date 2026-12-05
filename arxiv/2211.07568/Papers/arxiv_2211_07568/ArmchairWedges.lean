module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael D. Benguria, Edgardo Stockmeyer,
   Cristóbal Vallejos, Hanne Van Den Bosch, "A Block-diagonal form for four-component operators
   describing Graphene Quantum Dots", arXiv:2211.07568 (v1), https://arxiv.org/abs/2211.07568.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_07568.BoundaryMatrices
public import Papers.arxiv_2211_07568.HoneycombTightBinding

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Armchair Boundary Conditions and Hexagon-Center Wedges for Graphene Quantum Dots

Formalization of Section 3 (`\label{sec:armchair}`, `paper.tex:315-424`), the armchair edge table
(`paper.tex:387-393`), Figure 2 (`Corner_anotated.pdf`), and Figure 3 (`60-degree-corner.pdf`,
`120-degree-corner.pdf`, `240-degree-corner.pdf`, `300-degree-corner.pdf`) from
`arXiv:2211.07568v1` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2211_07568.armchairPhase`, `armchairPhase_eq_of_sub_mod_three`:
  tight-binding armchair valley-mixing phase `-exp(i (4π / 3) (m - n))` and its invariance when
  `n - m` is constant modulo `3` (`\label{eq:armchair_tb}`, `paper.tex:324-326`, `348`).
* `Papers.arxiv_2211_07568.armchairBoundaryMat`,
  `armchairBoundaryMat_mulVec_toFourSpinor_iff`: anti-diagonal `4 × 4` armchair boundary matrix
  and equivalence of `M Ψ = Ψ` with valley cancellation (`paper.tex:335-347`).
* `Papers.arxiv_2211_07568.boundaryMat4Lat_armchair_eq`, `armchairNu`,
  `armchair_compatible_iff`, `armchair_reduces_to_infiniteMass`: embedding of armchair boundary
  matrices into `M_Γ` at `(Λ, Θ, θ_ν) = (0, π / 2, 0)`, compatibility criterion
  `δ_A / δ_B = t²` with unique `ν = t^* δ_A`, and reduction to two infinite-mass two-component
  operators (`paper.tex:349-360`, `381`).
* `Papers.arxiv_2211_07568.ArmchairEdgeDir`, `armchairEdgeEq`, `armchairEdgeTangent`,
  `armchairEdgePhaseRatio`, `IsSameArmchairLine`, `armchairEdge_ratio_eq_tangent_sq`,
  `armchairPhase_div_eq_ratio_of_isSameArmchairLine`: armchair edge table (`paper.tex:387-393`)
  and collinearity verification across sublattices.
* `Papers.arxiv_2211_07568.armchairWedge_same_nu_iff`, `no_nontrivial_corner_at_siteA`,
  `no_nontrivial_corner_at_siteB`, `fig2_corner_armchairNu_ne`: wedge corner matching criterion
  `δ_A(e₁) / δ_A(e₂) = t(e₁) / t(e₂)`, impossibility of nontrivial corners at an `A`- or `B`-site,
  and explicit verification on Figure 2 (`paper.tex:376-378`, `Corner_anotated.pdf`).
* `Papers.arxiv_2211_07568.hexagonCenter`, `ArmchairWedgeType`, `wedge_armchairNu_eq`,
  `wedge_geomTangent_boundaryMat_eq`: geometric construction of the four hexagon-center armchair
  wedges (`60°`, `120°`, `240°`, `300°`, Figure 3) and proof that `ν` matches across both edges
  (`paper.tex:378-381`, `405-423`).
-/

@[expose] public section

open Matrix Complex
open scoped Kronecker Real

namespace Papers.arxiv_2211_07568

/-! ### Unit-modulus complex helpers -/

private lemma unit_mul_star {z : ℂ} (hz : ‖z‖ = 1) : z * star z = 1 := by
  have hsq : Complex.normSq z = 1 := by
    rw [Complex.normSq_eq_norm_sq, hz, one_pow]
  rw [Complex.star_def, Complex.mul_conj, hsq, Complex.ofReal_one]

private lemma unit_star_mul {z : ℂ} (hz : ‖z‖ = 1) : star z * z = 1 := by
  rw [mul_comm, unit_mul_star hz]

private lemma unit_ne_zero {z : ℂ} (hz : ‖z‖ = 1) : z ≠ 0 := by
  intro h0
  rw [h0, norm_zero] at hz
  norm_num at hz

private lemma unit_star_ne_zero {z : ℂ} (hz : ‖z‖ = 1) : star z ≠ 0 := by
  rw [star_ne_zero]
  exact unit_ne_zero hz

private lemma unit_norm_star {z : ℂ} (hz : ‖z‖ = 1) : ‖star z‖ = 1 := by
  rw [norm_star, hz]

private lemma norm_exp_I_mul_ofReal (x : ℝ) : ‖Complex.exp (Complex.I * (x : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

private lemma star_exp_I_mul_ofReal (x : ℝ) :
    star (Complex.exp (Complex.I * (x : ℂ))) = Complex.exp (-Complex.I * (x : ℂ)) := by
  rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]

/-! ### Armchair valley-mixing phase and boundary matrix (`paper.tex:324`, `333-348`) -/

/-- Tight-binding armchair valley-mixing phase `-exp(i (4π / 3) (m - n))` for an edge site in unit
cell `(n, m)` (`\label{eq:armchair_tb}`, `paper.tex:324`, `348`). -/
noncomputable def armchairPhase (n m : ℤ) : ℂ :=
  -Complex.exp (Complex.I * (4 * Real.pi / 3 * ((m : ℝ) - (n : ℝ))))

theorem armchairPhase_def (n m : ℤ) :
    armchairPhase n m = -Complex.exp (Complex.I * (4 * Real.pi / 3 * ((m : ℝ) - (n : ℝ)))) :=
  rfl

@[simp]
theorem norm_armchairPhase (n m : ℤ) : ‖armchairPhase n m‖ = 1 := by
  rw [armchairPhase_def, norm_neg]
  simpa using norm_exp_I_mul_ofReal (4 * Real.pi / 3 * ((m : ℝ) - (n : ℝ)))

theorem armchairPhase_ne_zero (n m : ℤ) : armchairPhase n m ≠ 0 :=
  unit_ne_zero (norm_armchairPhase n m)

/-- Mod-3 invariance of `armchairPhase` along armchair edges (`paper.tex:326`). -/
theorem armchairPhase_eq_of_sub_mod_three {n₁ m₁ n₂ m₂ : ℤ}
    (hmod : ∃ k : ℤ, (n₁ - m₁) - (n₂ - m₂) = 3 * k) :
    armchairPhase n₁ m₁ = armchairPhase n₂ m₂ := by
  rcases hmod with ⟨k, hk⟩
  simp only [armchairPhase_def]
  push_cast
  congr 1
  have hkC : ((m₁ : ℂ) - (n₁ : ℂ)) = ((m₂ : ℂ) - (n₂ : ℂ)) + 3 * ((-k : ℤ) : ℂ) := by
    have hZ : m₁ - n₁ = (m₂ - n₂) + 3 * (-k) := by omega
    exact_mod_cast hZ
  have hdiff :
      Complex.I * (4 * (Real.pi : ℂ) / 3 * ((m₁ : ℂ) - (n₁ : ℂ))) =
        Complex.I * (4 * (Real.pi : ℂ) / 3 * ((m₂ : ℂ) - (n₂ : ℂ))) +
          ((-2 * k : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    rw [hkC]
    push_cast
    ring
  rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Anti-diagonal `4 × 4` armchair boundary matrix (`paper.tex:341-346`) on `Fin 2 × Fin 2`:
entries `(0,0),(1,1) = star δA`, `(0,1),(1,0) = star δB`, `(1,0),(0,1) = δB`,
`(1,1),(0,0) = δA`. -/
def armchairBoundaryMat (δA δB : ℂ) : Mat4 :=
  Matrix.of fun p q ↦
    match p, q with
    | (0, 0), (1, 1) => star δA
    | (0, 1), (1, 0) => star δB
    | (1, 0), (0, 1) => δB
    | (1, 1), (0, 0) => δA
    | _, _ => 0

@[simp]
theorem armchairBoundaryMat_apply_zero_zero_one_one (δA δB : ℂ) :
    armchairBoundaryMat δA δB (0, 0) (1, 1) = star δA := rfl

@[simp]
theorem armchairBoundaryMat_apply_zero_one_one_zero (δA δB : ℂ) :
    armchairBoundaryMat δA δB (0, 1) (1, 0) = star δB := rfl

@[simp]
theorem armchairBoundaryMat_apply_one_zero_zero_one (δA δB : ℂ) :
    armchairBoundaryMat δA δB (1, 0) (0, 1) = δB := rfl

@[simp]
theorem armchairBoundaryMat_apply_one_one_zero_zero (δA δB : ℂ) :
    armchairBoundaryMat δA δB (1, 1) (0, 0) = δA := rfl

theorem armchairBoundaryMat_eq_iff (δA₁ δB₁ δA₂ δB₂ : ℂ) :
    armchairBoundaryMat δA₁ δB₁ = armchairBoundaryMat δA₂ δB₂ ↔ δA₁ = δA₂ ∧ δB₁ = δB₂ := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · simpa using congrFun (congrFun h (1, 1)) (0, 0)
    · simpa using congrFun (congrFun h (1, 0)) (0, 1)
  · rintro ⟨rfl, rfl⟩
    rfl

@[simp]
theorem isHermitian_armchairBoundaryMat (δA δB : ℂ) :
    (armchairBoundaryMat δA δB).IsHermitian := by
  ext ⟨i, j⟩ ⟨k, l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [armchairBoundaryMat, conjTranspose_apply]

theorem armchairBoundaryMat_mul_self {δA δB : ℂ} (hA : ‖δA‖ = 1) (hB : ‖δB‖ = 1) :
    armchairBoundaryMat δA δB * armchairBoundaryMat δA δB = 1 := by
  have hAA : starRingEnd ℂ δA * δA = 1 := by
    rw [← Complex.star_def]
    exact unit_star_mul hA
  have hAA' : δA * starRingEnd ℂ δA = 1 := by
    rw [← Complex.star_def]
    exact unit_mul_star hA
  have hBB : starRingEnd ℂ δB * δB = 1 := by
    rw [← Complex.star_def]
    exact unit_star_mul hB
  have hBB' : δB * starRingEnd ℂ δB = 1 := by
    rw [← Complex.star_def]
    exact unit_mul_star hB
  ext ⟨i, j⟩ ⟨k, l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [armchairBoundaryMat, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      hAA, hAA', hBB, hBB']

/-- Equivalence of `M Ψ = Ψ` for `M = armchairBoundaryMat δA δB` with valley cancellation in the
four-spinor basis `toFourSpinor` (`paper.tex:335-347`; note that placing `δ_A^*, δ_B^*` in the top
two rows of `M` yields `Ψ_X^+ = -δ_X^* Ψ_X^-`, equivalently `Ψ_X^- = -δ_X Ψ_X^+` on the unit
circle). -/
theorem armchairBoundaryMat_mulVec_toFourSpinor_iff {δA δB : ℂ}
    (hA : ‖δA‖ = 1) (hB : ‖δB‖ = 1) (ΨAPlus ΨBPlus ΨAMinus ΨBMinus : ℂ) :
    (armchairBoundaryMat δA δB).mulVec (toFourSpinor ΨAPlus ΨBPlus ΨAMinus ΨBMinus) =
        toFourSpinor ΨAPlus ΨBPlus ΨAMinus ΨBMinus ↔
      ΨAPlus = -star δA * ΨAMinus ∧ ΨBPlus = -star δB * ΨBMinus := by
  have hAA : δA * starRingEnd ℂ δA = 1 := by
    rw [← Complex.star_def]
    exact unit_mul_star hA
  have hBB : δB * starRingEnd ℂ δB = 1 := by
    rw [← Complex.star_def]
    exact unit_mul_star hB
  constructor
  · intro h
    have h00 : -((starRingEnd ℂ) δA * ΨAMinus) = ΨAPlus := by
      simpa [armchairBoundaryMat, mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two] using
        congrFun h (0, 0)
    have h01 : (starRingEnd ℂ) δB * (Complex.I * ΨBMinus) = -(Complex.I * ΨBPlus) := by
      simpa [armchairBoundaryMat, mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two] using
        congrFun h (0, 1)
    refine ⟨?_, ?_⟩
    · rw [Complex.star_def, ← h00]
      ring
    · apply mul_left_cancel₀ Complex.I_ne_zero
      rw [Complex.star_def]
      calc
        Complex.I * ΨBPlus = -(-(Complex.I * ΨBPlus)) := by ring
        _ = -((starRingEnd ℂ) δB * (Complex.I * ΨBMinus)) := by rw [← h01]
        _ = Complex.I * (-(starRingEnd ℂ) δB * ΨBMinus) := by ring
  · rintro ⟨h1, h2⟩
    simp only [Complex.star_def] at h1 h2
    ext ⟨i, j⟩
    fin_cases i <;> fin_cases j <;>
      simp [armchairBoundaryMat, mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
        h1, h2]
    · ring
    · linear_combination (Complex.I * ΨBMinus) * hBB
    · linear_combination ΨAMinus * hAA

/-- Equivalent valley-cancellation form `Ψ_X^- = -δ_X Ψ_X^+` of
`armchairBoundaryMat_mulVec_toFourSpinor_iff` (`paper.tex:335-347`). -/
theorem armchairBoundaryMat_mulVec_toFourSpinor_iff_minus {δA δB : ℂ}
    (hA : ‖δA‖ = 1) (hB : ‖δB‖ = 1) (ΨAPlus ΨBPlus ΨAMinus ΨBMinus : ℂ) :
    (armchairBoundaryMat δA δB).mulVec (toFourSpinor ΨAPlus ΨBPlus ΨAMinus ΨBMinus) =
        toFourSpinor ΨAPlus ΨBPlus ΨAMinus ΨBMinus ↔
      ΨAMinus = -δA * ΨAPlus ∧ ΨBMinus = -δB * ΨBPlus := by
  rw [armchairBoundaryMat_mulVec_toFourSpinor_iff hA hB]
  have hAA : δA * star δA = 1 := unit_mul_star hA
  have hAA' : star δA * δA = 1 := unit_star_mul hA
  have hBB : δB * star δB = 1 := unit_mul_star hB
  have hBB' : star δB * δB = 1 := unit_star_mul hB
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · calc
        ΨAMinus = (δA * star δA) * ΨAMinus := by rw [hAA, one_mul]
        _ = -δA * (-star δA * ΨAMinus) := by ring
        _ = -δA * ΨAPlus := by rw [h1]
    · calc
        ΨBMinus = (δB * star δB) * ΨBMinus := by rw [hBB, one_mul]
        _ = -δB * (-star δB * ΨBMinus) := by ring
        _ = -δB * ΨBPlus := by rw [h2]
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · calc
        ΨAPlus = (star δA * δA) * ΨAPlus := by rw [hAA', one_mul]
        _ = -star δA * (-δA * ΨAPlus) := by ring
        _ = -star δA * ΨAMinus := by rw [h1]
    · calc
        ΨBPlus = (star δB * δB) * ΨBPlus := by rw [hBB', one_mul]
        _ = -star δB * (-δB * ΨBPlus) := by ring
        _ = -star δB * ΨBMinus := by rw [h2]

/-! ### Compatibility with `M_Γ` and reduction to infinite-mass operators (`paper.tex:349-360`) -/

/-- For `Λ = 0`, `Θ = π / 2`, `θ_ν = 0` (so `cos Λ = 1`, `vec(ν) = (cos φ_ν, sin φ_ν, 0)ᵀ`, and
`vec(n)_2 = (t_1, t_2, 0)ᵀ`) with `t = (cos α, sin α)ᵀ`, `M_Γ` coincides with
`armchairBoundaryMat (ν t) (ν t^*)` where `ν = e^{i φ_ν}` and `t = e^{i α}`
(`paper.tex:349-358`). -/
theorem boundaryMat4Lat_armchair_eq (φν α : ℝ) :
    boundaryMat4Lat 0 (Real.pi / 2) 0 φν ![Real.cos α, Real.sin α] =
      armchairBoundaryMat
        (Complex.exp (Complex.I * φν) * Complex.exp (Complex.I * α))
        (Complex.exp (Complex.I * φν) * star (Complex.exp (Complex.I * α))) := by
  have hnu :
      Complex.exp (Complex.I * (φν : ℂ)) =
        (Real.cos φν : ℂ) + (Real.sin φν : ℂ) * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have ht :
      Complex.exp (Complex.I * (α : ℂ)) =
        (Real.cos α : ℂ) + (Real.sin α : ℂ) * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hstar_nu :
      starRingEnd ℂ (Complex.exp (Complex.I * (φν : ℂ))) =
        (Real.cos φν : ℂ) - (Real.sin φν : ℂ) * Complex.I := by
    have hneg : -Complex.I * (φν : ℂ) = ((-φν : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [← Complex.star_def, star_exp_I_mul_ofReal, hneg, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  have hstar_t :
      starRingEnd ℂ (Complex.exp (Complex.I * (α : ℂ))) =
        (Real.cos α : ℂ) - (Real.sin α : ℂ) * Complex.I := by
    have hneg : -Complex.I * (α : ℂ) = ((-α : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [← Complex.star_def, star_exp_I_mul_ofReal, hneg, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  change (Real.sin 0 : ℂ) • kron2 sigma0
      (pauli3D ![![Real.cos α, Real.sin α] 0 * Real.cos (Real.pi / 2),
        ![Real.cos α, Real.sin α] 1 * Real.cos (Real.pi / 2), -Real.sin (Real.pi / 2)]) +
    (Real.cos 0 : ℂ) • kron2
      (pauli3D ![Real.cos φν * Real.cos 0, Real.sin φν * Real.cos 0, Real.sin 0])
      (pauli3D ![![Real.cos α, Real.sin α] 0 * Real.sin (Real.pi / 2),
        ![Real.cos α, Real.sin α] 1 * Real.sin (Real.pi / 2), Real.cos (Real.pi / 2)]) = _
  ext ⟨i, j⟩ ⟨k, l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp only [Real.sin_zero, ofReal_zero, sigma0_apply, Nat.succ_eq_add_one, Nat.reduceAdd,
      Fin.isValue, cons_val_zero, Real.cos_pi_div_two, mul_zero, cons_val_one, cons_val_fin_one,
      Real.sin_pi_div_two, zero_smul, Real.cos_zero, ofReal_one, mul_one, one_smul, Fin.zero_eta,
      Fin.mk_one, Matrix.add_apply, Matrix.zero_apply, kron2_apply, zero_add, RCLike.star_def,
      armchairBoundaryMat, Matrix.of_apply, pauli3D_apply, cons_val_two, tail_cons, head_cons,
      star_mul', RingHomCompTriple.comp_apply, RingHom.id_apply] <;>
    (try simp only [hstar_nu, hstar_t]) <;>
    (try simp only [hnu, ht]) <;>
    ring

/-- Unique valley-rotation phase `ν = t^* δ_A` realizing an armchair boundary matrix inside `M_Γ`
(`paper.tex:360`). -/
def armchairNu (δA tC : ℂ) : ℂ :=
  star tC * δA

theorem armchairNu_def (δA tC : ℂ) : armchairNu δA tC = star tC * δA := rfl

@[simp]
theorem norm_armchairNu {δA tC : ℂ} (hA : ‖δA‖ = 1) (ht : ‖tC‖ = 1) :
    ‖armchairNu δA tC‖ = 1 := by
  rw [armchairNu_def, norm_mul, unit_norm_star ht, hA, mul_one]

theorem armchairBoundaryMat_eq_armchairNu {δA δB tC : ℂ}
    (hB : ‖δB‖ = 1) (ht : ‖tC‖ = 1) (hcompat : δA / δB = tC ^ 2) :
    armchairBoundaryMat δA δB =
      armchairBoundaryMat (armchairNu δA tC * tC) (armchairNu δA tC * star tC) := by
  have hB_ne : δB ≠ 0 := unit_ne_zero hB
  have hA_eq : δA = tC ^ 2 * δB := (div_eq_iff hB_ne).mp hcompat
  have ht1 : star tC * tC = 1 := unit_star_mul ht
  have ht2 : tC * star tC = 1 := unit_mul_star ht
  rw [armchairBoundaryMat_eq_iff]
  refine ⟨?_, ?_⟩
  · calc
      δA = (star tC * tC) * δA := by rw [ht1, one_mul]
      _ = armchairNu δA tC * tC := by simp only [armchairNu_def]; ring
  · calc
      δB = (star tC * tC) * (tC * star tC) * δB := by rw [ht1, ht2, mul_one, one_mul]
      _ = star tC * (tC ^ 2 * δB) * star tC := by ring
      _ = armchairNu δA tC * star tC := by simp only [armchairNu_def, ← hA_eq]

theorem armchairNu_unique {δA δB tC νC : ℂ} (ht : ‖tC‖ = 1)
    (heq : armchairBoundaryMat δA δB = armchairBoundaryMat (νC * tC) (νC * star tC)) :
    νC = armchairNu δA tC := by
  have hA : δA = νC * tC := ((armchairBoundaryMat_eq_iff _ _ _ _).mp heq).1
  have ht1 : tC * star tC = 1 := unit_mul_star ht
  calc
    νC = νC * (tC * star tC) := by rw [ht1, mul_one]
    _ = star tC * (νC * tC) := by ring
    _ = armchairNu δA tC := by simp only [armchairNu_def, ← hA]

/-- Exact compatibility criterion (`paper.tex:360`): an armchair boundary matrix with unit
coefficients `δ_A, δ_B` can be written in the form `armchairBoundaryMat (ν t) (ν t^*)` with
`|ν| = 1` if and only if `δ_A / δ_B = t²`, in which case `ν = t^* δ_A` uniquely. -/
theorem armchair_compatible_iff {δA δB tC : ℂ} (hA : ‖δA‖ = 1) (hB : ‖δB‖ = 1) (ht : ‖tC‖ = 1) :
    (∃ νC : ℂ, ‖νC‖ = 1 ∧
        armchairBoundaryMat δA δB = armchairBoundaryMat (νC * tC) (νC * star tC)) ↔
      δA / δB = tC ^ 2 := by
  constructor
  · rintro ⟨νC, hν, heq⟩
    obtain ⟨h1, h2⟩ := (armchairBoundaryMat_eq_iff _ _ _ _).mp heq
    have hν_ne : νC ≠ 0 := unit_ne_zero hν
    have ht_star_ne : star tC ≠ 0 := unit_star_ne_zero ht
    have ht_mul : tC * star tC = 1 := unit_mul_star ht
    rw [h1, h2, mul_div_mul_left _ _ hν_ne, div_eq_iff ht_star_ne]
    calc
      tC = tC * (tC * star tC) := by rw [ht_mul, mul_one]
      _ = tC ^ 2 * star tC := by ring
  · intro hcompat
    exact ⟨armchairNu δA tC, norm_armchairNu hA ht,
      armchairBoundaryMat_eq_armchairNu hB ht hcompat⟩

/-- Reduction of the armchair parameters `(Λ, Θ) = (0, π / 2)` in Proposition 2.1 to two
infinite-mass two-component operators `m_0 = σ · t` and `m_{-π} = -(σ · t)` (`paper.tex:381`). -/
theorem armchair_reduces_to_infiniteMass (t : Fin 2 → ℝ) :
    etaPlus 0 (Real.pi / 2) = 0 ∧
      etaMinus 0 (Real.pi / 2) = -Real.pi ∧
      boundaryMat2 (etaPlus 0 (Real.pi / 2)) t = pauli2D t ∧
      boundaryMat2 (etaMinus 0 (Real.pi / 2)) t = -pauli2D t := by
  have hp : etaPlus 0 (Real.pi / 2) = 0 := by
    change -(Real.pi / 2) + (Real.pi / 2 - 0) = 0
    ring
  have hm : etaMinus 0 (Real.pi / 2) = -Real.pi := by
    change -(Real.pi / 2) - (Real.pi / 2 - 0) = -Real.pi
    ring
  refine ⟨hp, hm, ?_, ?_⟩
  · rw [hp, boundaryMat2_def, Real.cos_zero, Real.sin_zero]
    simp
  · rw [hm, boundaryMat2_def, Real.cos_neg, Real.cos_pi, Real.sin_neg, Real.sin_pi]
    simp

/-- Complementary angle evaluation at `(Λ, Θ) = (0, 0)`, giving `η_± = ±π / 2` and
`m_{η_±} = ±σ₃`. -/
theorem armchair_eta_zero_zero (t : Fin 2 → ℝ) :
    etaPlus 0 0 = Real.pi / 2 ∧
      etaMinus 0 0 = -(Real.pi / 2) ∧
      boundaryMat2 (etaPlus 0 0) t = sigma3 ∧
      boundaryMat2 (etaMinus 0 0) t = -sigma3 := by
  have hp : etaPlus 0 0 = Real.pi / 2 := by
    change -0 + (Real.pi / 2 - 0) = Real.pi / 2
    ring
  have hm : etaMinus 0 0 = -(Real.pi / 2) := by
    change -0 - (Real.pi / 2 - 0) = -(Real.pi / 2)
    ring
  refine ⟨hp, hm, ?_, ?_⟩
  · rw [hp, boundaryMat2_def, Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  · rw [hm, boundaryMat2_def, Real.cos_neg, Real.cos_pi_div_two, Real.sin_neg, Real.sin_pi_div_two]
    simp

/-! ### Armchair edge directions, table (`paper.tex:387-393`), and collinearity -/

/-- The three armchair edge directions of the honeycomb lattice (`paper.tex:390-392`):
horizontal (`0°`), `60°`, and `120°`. -/
inductive ArmchairEdgeDir : Type
  | horizontal
  | deg60
  | deg120
  deriving DecidableEq, Repr

/-- Integer cell-index linear form constant along an armchair edge of direction `d`:
`n - m` (horizontal), `n + 2m` (`60°`), and `2n + m` (`120°`; note that `paper.tex:391-392`
prints `2n + m` and `2m + n` with `n, m` transposed relative to Figure 2). -/
def armchairEdgeEq : ArmchairEdgeDir → ℤ → ℤ → ℤ
  | .horizontal, n, m => n - m
  | .deg60, n, m => n + 2 * m
  | .deg120, n, m => 2 * n + m

/-- Unit complex tangent `t_1 + i t_2` along an armchair edge (`paper.tex:390-392`):
`± 1` (horizontal), `± e^{i π / 3}` (`60°`), and `± e^{i 2π / 3}` (`120°`). -/
noncomputable def armchairEdgeTangent (d : ArmchairEdgeDir) (sgn : Bool) : ℂ :=
  let base : ℂ :=
    match d with
    | .horizontal => 1
    | .deg60 => Complex.exp (Complex.I * (Real.pi / 3))
    | .deg120 => Complex.exp (Complex.I * (2 * Real.pi / 3))
  if sgn then base else -base

@[simp]
theorem norm_armchairEdgeTangent (d : ArmchairEdgeDir) (sgn : Bool) :
    ‖armchairEdgeTangent d sgn‖ = 1 := by
  cases d <;> cases sgn <;>
    simp only [armchairEdgeTangent, ite_true, Bool.false_eq_true, ite_false, norm_one, norm_neg]
  · simpa using norm_exp_I_mul_ofReal (Real.pi / 3)
  · simpa using norm_exp_I_mul_ofReal (Real.pi / 3)
  · simpa using norm_exp_I_mul_ofReal (2 * Real.pi / 3)
  · simpa using norm_exp_I_mul_ofReal (2 * Real.pi / 3)

/-- Expected sublattice phase ratio `δ_A / δ_B` for each armchair edge direction
(`paper.tex:390-392`): `1`, `e^{-i 4π / 3}`, and `e^{i 4π / 3}`. -/
noncomputable def armchairEdgePhaseRatio : ArmchairEdgeDir → ℂ
  | .horizontal => 1
  | .deg60 => Complex.exp (-Complex.I * (4 * Real.pi / 3))
  | .deg120 => Complex.exp (Complex.I * (4 * Real.pi / 3))

/-- Verification of the table identity `δ_A / δ_B = t²` across all three armchair edge
directions and both orientations (`paper.tex:390-392`). -/
theorem armchairEdge_ratio_eq_tangent_sq (d : ArmchairEdgeDir) (sgn : Bool) :
    armchairEdgePhaseRatio d = (armchairEdgeTangent d sgn) ^ 2 := by
  cases d <;> cases sgn <;> simp only [armchairEdgePhaseRatio, armchairEdgeTangent, ite_true,
    Bool.false_eq_true, ite_false, neg_sq, one_pow]
  · rw [← Complex.exp_nat_mul]
    have hdiff :
        -Complex.I * (4 * (Real.pi : ℂ) / 3) =
          (2 : ℕ) * (Complex.I * ((Real.pi : ℂ) / 3)) +
            ((-1 : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      push_cast
      ring
    rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  · rw [← Complex.exp_nat_mul]
    have hdiff :
        -Complex.I * (4 * (Real.pi : ℂ) / 3) =
          (2 : ℕ) * (Complex.I * ((Real.pi : ℂ) / 3)) +
            ((-1 : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      push_cast
      ring
    rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  · rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  · rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring

/-- Condition for an `A`-site in cell `(nA, mA)` and a `B`-site in cell `(nB, mB)` to lie on the
same armchair line of direction `d` (`paper.tex:326`, `388-393`). -/
def IsSameArmchairLine (d : ArmchairEdgeDir) (nA mA nB mB : ℤ) : Prop :=
  match d with
  | .horizontal => armchairEdgeEq .horizontal nA mA = armchairEdgeEq .horizontal nB mB
  | .deg60 => armchairEdgeEq .deg60 nA mA = armchairEdgeEq .deg60 nB mB + 1
  | .deg120 => armchairEdgeEq .deg120 nA mA = armchairEdgeEq .deg120 nB mB + 1

/-- Unit direction vector in `ℝ²` corresponding to an `ArmchairEdgeDir`. -/
noncomputable def armchairEdgeDirVec : ArmchairEdgeDir → Fin 2 → ℝ
  | .horizontal => ![1, 0]
  | .deg60 => ![1 / 2, Real.sqrt 3 / 2]
  | .deg120 => ![-(1 / 2), Real.sqrt 3 / 2]

private lemma sqrt_three_ne_zero' : Real.sqrt 3 ≠ 0 :=
  Real.sqrt_ne_zero'.mpr (by norm_num)

private lemma siteAPos_coords (a : ℝ) (n m : ℤ) :
    siteAPos a n m 0 = (3 * ((n : ℝ) + (m : ℝ)) - 1) * a / (2 * Real.sqrt 3) ∧
      siteAPos a n m 1 = ((n : ℝ) - (m : ℝ)) * a / 2 := by
  have h3 := sqrt_three_ne_zero'
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, ?_⟩
  · change ((n : ℝ) • (![a * Real.sqrt 3 / 2, a / 2] : Fin 2 → ℝ) +
      (m : ℝ) • (![a * Real.sqrt 3 / 2, -(a / 2)] : Fin 2 → ℝ) -
      (![a / (2 * Real.sqrt 3), 0] : Fin 2 → ℝ)) 0 = _
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, cons_val_zero]
    field_simp
    linear_combination (((n : ℝ) + (m : ℝ)) * a) * hsq
  · change ((n : ℝ) • (![a * Real.sqrt 3 / 2, a / 2] : Fin 2 → ℝ) +
      (m : ℝ) • (![a * Real.sqrt 3 / 2, -(a / 2)] : Fin 2 → ℝ) -
      (![a / (2 * Real.sqrt 3), 0] : Fin 2 → ℝ)) 1 = _
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, cons_val_one,
      cons_val_fin_one]
    ring

private lemma siteBPos_coords (a : ℝ) (n m : ℤ) :
    siteBPos a n m 0 = (3 * ((n : ℝ) + (m : ℝ)) + 1) * a / (2 * Real.sqrt 3) ∧
      siteBPos a n m 1 = ((n : ℝ) - (m : ℝ)) * a / 2 := by
  have h3 := sqrt_three_ne_zero'
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, ?_⟩
  · change ((n : ℝ) • (![a * Real.sqrt 3 / 2, a / 2] : Fin 2 → ℝ) +
      (m : ℝ) • (![a * Real.sqrt 3 / 2, -(a / 2)] : Fin 2 → ℝ) +
      (![a / (2 * Real.sqrt 3), 0] : Fin 2 → ℝ)) 0 = _
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, cons_val_zero]
    field_simp
    linear_combination (((n : ℝ) + (m : ℝ)) * a) * hsq
  · change ((n : ℝ) • (![a * Real.sqrt 3 / 2, a / 2] : Fin 2 → ℝ) +
      (m : ℝ) • (![a * Real.sqrt 3 / 2, -(a / 2)] : Fin 2 → ℝ) +
      (![a / (2 * Real.sqrt 3), 0] : Fin 2 → ℝ)) 1 = _
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, cons_val_one, cons_val_fin_one]
    ring

/-- Geometric characterization of `IsSameArmchairLine`: for `a ≠ 0`, `siteAPos a nA mA` and
`siteBPos a nB mB` lie on the same line parallel to `armchairEdgeDirVec d` in `ℝ²` if and only if
`IsSameArmchairLine d nA mA nB mB`. -/
theorem isSameArmchairLine_iff_collinear (d : ArmchairEdgeDir) {a : ℝ} (ha : a ≠ 0)
    (nA mA nB mB : ℤ) :
    IsSameArmchairLine d nA mA nB mB ↔
      ∃ s : ℝ, siteBPos a nB mB - siteAPos a nA mA = s • armchairEdgeDirVec d := by
  obtain ⟨hxA, hyA⟩ := siteAPos_coords a nA mA
  obtain ⟨hxB, hyB⟩ := siteBPos_coords a nB mB
  have h3 := sqrt_three_ne_zero'
  cases d
  · simp only [IsSameArmchairLine, armchairEdgeEq, armchairEdgeDirVec]
    constructor
    · intro heq
      refine ⟨siteBPos a nB mB 0 - siteAPos a nA mA 0, ?_⟩
      ext i; fin_cases i
      · simp
      · have heqR : (nA : ℝ) - (mA : ℝ) = (nB : ℝ) - (mB : ℝ) := by exact_mod_cast heq
        simp [hyA, hyB, heqR]
    · rintro ⟨s, hs⟩
      have h1 := congrFun hs 1
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, cons_val_one, cons_val_fin_one,
        mul_zero, hyA, hyB] at h1
      have hsub : ((nB : ℝ) - (mB : ℝ)) - ((nA : ℝ) - (mA : ℝ)) = 0 := by
        apply mul_left_cancel₀ ha
        linear_combination 2 * h1
      have hZ : (nB - mB) - (nA - mA) = 0 := by exact_mod_cast hsub
      omega
  · simp only [IsSameArmchairLine, armchairEdgeEq, armchairEdgeDirVec]
    constructor
    · intro heq
      refine ⟨2 * (siteBPos a nB mB 0 - siteAPos a nA mA 0), ?_⟩
      have heqR : (nA : ℝ) + 2 * (mA : ℝ) = (nB : ℝ) + 2 * (mB : ℝ) + 1 := by exact_mod_cast heq
      ext i; fin_cases i
      · simp
        ring
      · simp only [Fin.mk_one, Fin.isValue, Pi.sub_apply, one_div, Pi.smul_apply, cons_val_one,
          cons_val_fin_one, smul_eq_mul, hxA, hyA, hxB, hyB]
        have hcancel :
            (2 * ((3 * ((nB : ℝ) + (mB : ℝ)) + 1) * a / (2 * Real.sqrt 3) -
              (3 * ((nA : ℝ) + (mA : ℝ)) - 1) * a / (2 * Real.sqrt 3))) * (Real.sqrt 3 / 2) =
              ((3 * ((nB : ℝ) + (mB : ℝ)) + 1) * a - (3 * ((nA : ℝ) + (mA : ℝ)) - 1) * a) / 2 := by
          field_simp
        rw [hcancel]
        linear_combination a * heqR
    · rintro ⟨s, hs⟩
      have h0 := congrFun hs 0
      have h1 := congrFun hs 1
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, cons_val_zero, cons_val_one,
        cons_val_fin_one, one_div, hxA, hyA, hxB, hyB] at h0 h1
      have hcomb : Real.sqrt 3 * (((nB : ℝ) + 2 * (mB : ℝ) + 1) - ((nA : ℝ) + 2 * (mA : ℝ))) * a =
          0 := by
        have hstep :
            Real.sqrt 3 *
                ((3 * ((nB : ℝ) + (mB : ℝ)) + 1) * a / (2 * Real.sqrt 3) -
                  (3 * ((nA : ℝ) + (mA : ℝ)) - 1) * a / (2 * Real.sqrt 3)) -
              (((nB : ℝ) - (mB : ℝ)) * a / 2 - ((nA : ℝ) - (mA : ℝ)) * a / 2) = 0 := by
          linear_combination Real.sqrt 3 * h0 - h1
        field_simp at hstep
        linear_combination (Real.sqrt 3 / 2) * hstep
      have hzero : ((nB : ℝ) + 2 * (mB : ℝ) + 1) - ((nA : ℝ) + 2 * (mA : ℝ)) = 0 := by
        have hmul : (Real.sqrt 3 * a) *
            (((nB : ℝ) + 2 * (mB : ℝ) + 1) - ((nA : ℝ) + 2 * (mA : ℝ))) = 0 := by
          linear_combination hcomb
        exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero h3 ha)
      have hZ : (nB + 2 * mB + 1) - (nA + 2 * mA) = 0 := by exact_mod_cast hzero
      omega
  · simp only [IsSameArmchairLine, armchairEdgeEq, armchairEdgeDirVec]
    constructor
    · intro heq
      refine ⟨-2 * (siteBPos a nB mB 0 - siteAPos a nA mA 0), ?_⟩
      have heqR : 2 * (nA : ℝ) + (mA : ℝ) = 2 * (nB : ℝ) + (mB : ℝ) + 1 := by exact_mod_cast heq
      ext i; fin_cases i
      · simp
        ring
      · simp only [Fin.mk_one, Fin.isValue, Pi.sub_apply, neg_mul, one_div, Pi.smul_apply,
          cons_val_one, cons_val_fin_one, smul_eq_mul, hxA, hyA, hxB, hyB]
        have hcancel :
            (2 * ((3 * ((nB : ℝ) + (mB : ℝ)) + 1) * a / (2 * Real.sqrt 3) -
              (3 * ((nA : ℝ) + (mA : ℝ)) - 1) * a / (2 * Real.sqrt 3))) * (Real.sqrt 3 / 2) =
              ((3 * ((nB : ℝ) + (mB : ℝ)) + 1) * a - (3 * ((nA : ℝ) + (mA : ℝ)) - 1) * a) / 2 := by
          field_simp
        rw [hcancel]
        linear_combination (-a) * heqR
    · rintro ⟨s, hs⟩
      have h0 := congrFun hs 0
      have h1 := congrFun hs 1
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, cons_val_zero, cons_val_one,
        cons_val_fin_one, one_div, hxA, hyA, hxB, hyB] at h0 h1
      have hcomb : Real.sqrt 3 * (((2 * (nB : ℝ) + (mB : ℝ) + 1) - (2 * (nA : ℝ) + (mA : ℝ)))) * a =
          0 := by
        have hstep :
            Real.sqrt 3 *
                ((3 * ((nB : ℝ) + (mB : ℝ)) + 1) * a / (2 * Real.sqrt 3) -
                  (3 * ((nA : ℝ) + (mA : ℝ)) - 1) * a / (2 * Real.sqrt 3)) +
              (((nB : ℝ) - (mB : ℝ)) * a / 2 - ((nA : ℝ) - (mA : ℝ)) * a / 2) = 0 := by
          linear_combination Real.sqrt 3 * h0 + h1
        field_simp at hstep
        linear_combination (Real.sqrt 3 / 2) * hstep
      have hzero : (2 * (nB : ℝ) + (mB : ℝ) + 1) - (2 * (nA : ℝ) + (mA : ℝ)) = 0 := by
        have hmul : (Real.sqrt 3 * a) *
            ((2 * (nB : ℝ) + (mB : ℝ) + 1) - (2 * (nA : ℝ) + (mA : ℝ))) = 0 := by
          linear_combination hcomb
        exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero h3 ha)
      have hZ : (2 * nB + mB + 1) - (2 * nA + mA) = 0 := by exact_mod_cast hzero
      omega

/-- Adjacent edge `A`- and `B`-sites along any armchair edge direction `d` produce the exact
phase ratio `δ_A / δ_B = armchairEdgePhaseRatio d` of the table (`paper.tex:390-392`). -/
theorem armchairPhase_div_eq_ratio_of_isSameArmchairLine {d : ArmchairEdgeDir}
    {nA mA nB mB : ℤ} (h : IsSameArmchairLine d nA mA nB mB) :
    armchairPhase nA mA / armchairPhase nB mB = armchairEdgePhaseRatio d := by
  have hB_ne : armchairPhase nB mB ≠ 0 := armchairPhase_ne_zero nB mB
  rw [div_eq_iff hB_ne]
  cases d
  · simp only [IsSameArmchairLine, armchairEdgeEq, armchairEdgePhaseRatio] at h ⊢
    rw [one_mul]
    exact armchairPhase_eq_of_sub_mod_three ⟨0, by omega⟩
  · simp only [IsSameArmchairLine, armchairEdgeEq, armchairEdgePhaseRatio, armchairPhase_def] at h ⊢
    push_cast
    rw [mul_neg, ← Complex.exp_add]
    congr 1
    have hZ : mA - nA = (mB - nB) - 1 + 3 * (mA - mB) := by omega
    have hC : ((mA : ℂ) - (nA : ℂ)) = ((mB : ℂ) - (nB : ℂ)) - 1 + 3 * ((mA - mB : ℤ) : ℂ) := by
      exact_mod_cast hZ
    have hdiff :
        Complex.I * (4 * (Real.pi : ℂ) / 3 * ((mA : ℂ) - (nA : ℂ))) =
          -Complex.I * (4 * (Real.pi : ℂ) / 3) +
              Complex.I * (4 * (Real.pi : ℂ) / 3 * ((mB : ℂ) - (nB : ℂ))) +
            ((2 * (mA - mB) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      rw [hC]
      push_cast
      ring
    rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  · simp only [IsSameArmchairLine, armchairEdgeEq, armchairEdgePhaseRatio, armchairPhase_def] at h ⊢
    push_cast
    rw [mul_neg, ← Complex.exp_add]
    congr 1
    have hZ : mA - nA = (mB - nB) + 1 + 3 * (nB - nA) := by omega
    have hC : ((mA : ℂ) - (nA : ℂ)) = ((mB : ℂ) - (nB : ℂ)) + 1 + 3 * ((nB - nA : ℤ) : ℂ) := by
      exact_mod_cast hZ
    have hdiff :
        Complex.I * (4 * (Real.pi : ℂ) / 3 * ((mA : ℂ) - (nA : ℂ))) =
          Complex.I * (4 * (Real.pi : ℂ) / 3) +
              Complex.I * (4 * (Real.pi : ℂ) / 3 * ((mB : ℂ) - (nB : ℂ))) +
            ((2 * (nB - nA) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      rw [hC]
      push_cast
      ring
    rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Combining `armchairPhase_div_eq_ratio_of_isSameArmchairLine` and
`armchairEdge_ratio_eq_tangent_sq`, every pair of edge `A`- and `B`-sites on an armchair line of
direction `d` satisfies `δ_A / δ_B = t²`. -/
theorem armchairPhase_div_eq_tangent_sq_of_isSameArmchairLine (d : ArmchairEdgeDir) (sgn : Bool)
    {nA mA nB mB : ℤ} (h : IsSameArmchairLine d nA mA nB mB) :
    armchairPhase nA mA / armchairPhase nB mB = (armchairEdgeTangent d sgn) ^ 2 := by
  rw [armchairPhase_div_eq_ratio_of_isSameArmchairLine h, armchairEdge_ratio_eq_tangent_sq]

/-! ### Armchair wedge corner compatibility, Figure 2, and Figure 3 (`paper.tex:375-381`) -/

/-- Corner matching criterion (`paper.tex:377`): two compatible armchair edges `(δ_{A,1}, t_1)` and
`(δ_{A,2}, t_2)` share the same unitary rotation parameter `ν = t^* δ_A` if and only if
`δ_A(e_1) / δ_A(e_2) = t(e_1) / t(e_2)`. -/
theorem armchairWedge_same_nu_iff {δA₁ δA₂ t₁ t₂ : ℂ}
    (hA₂ : ‖δA₂‖ = 1) (ht₁ : ‖t₁‖ = 1) (ht₂ : ‖t₂‖ = 1) :
    armchairNu δA₁ t₁ = armchairNu δA₂ t₂ ↔ δA₁ / δA₂ = t₁ / t₂ := by
  have hA₂_ne : δA₂ ≠ 0 := unit_ne_zero hA₂
  have ht₂_ne : t₂ ≠ 0 := unit_ne_zero ht₂
  have ht₁_mul : t₁ * star t₁ = 1 := unit_mul_star ht₁
  have ht₂_mul : t₂ * star t₂ = 1 := unit_mul_star ht₂
  simp only [armchairNu_def]
  constructor
  · intro hnu
    rw [div_eq_div_iff hA₂_ne ht₂_ne]
    calc
      δA₁ * t₂ = (t₁ * star t₁) * δA₁ * t₂ := by rw [ht₁_mul, one_mul]
      _ = t₁ * t₂ * (star t₁ * δA₁) := by ring
      _ = t₁ * t₂ * (star t₂ * δA₂) := by rw [hnu]
      _ = t₁ * (t₂ * star t₂) * δA₂ := by ring
      _ = t₁ * δA₂ := by rw [ht₂_mul, mul_one]
  · intro hdiv
    have hcross : δA₁ * t₂ = t₁ * δA₂ := (div_eq_div_iff hA₂_ne ht₂_ne).mp hdiv
    calc
      star t₁ * δA₁ = star t₁ * δA₁ * (t₂ * star t₂) := by rw [ht₂_mul, mul_one]
      _ = star t₁ * star t₂ * (δA₁ * t₂) := by ring
      _ = star t₁ * star t₂ * (t₁ * δA₂) := by rw [hcross]
      _ = (t₁ * star t₁) * (star t₂ * δA₂) := by ring
      _ = star t₂ * δA₂ := by rw [ht₁_mul, one_mul]

/-- Impossibility at an `A`-site (`paper.tex:378`): if two armchair edges meet at a shared
`A`-site (so `δ_{A,1} = δ_{A,2}`), then `ν_1 = ν_2` forces `t_1 = t_2` (no corner). -/
theorem no_nontrivial_corner_at_siteA {δA t₁ t₂ : ℂ} (hA : ‖δA‖ = 1)
    (ht₁ : ‖t₁‖ = 1) (ht₂ : ‖t₂‖ = 1)
    (hnu : armchairNu δA t₁ = armchairNu δA t₂) :
    t₁ = t₂ := by
  have hdiv := (armchairWedge_same_nu_iff hA ht₁ ht₂).mp hnu
  rw [div_self (unit_ne_zero hA), eq_comm, div_eq_one_iff_eq (unit_ne_zero ht₂)] at hdiv
  exact hdiv

/-- Impossibility at a `B`-site (`paper.tex:378`): if two compatible armchair edges meet at a
shared `B`-site (`δ_{B,1} = δ_{B,2} = δ_B`), then `ν_1 = ν_2` forces `t_1 = t_2`. -/
theorem no_nontrivial_corner_at_siteB {δA₁ δA₂ δB t₁ t₂ : ℂ}
    (hB : ‖δB‖ = 1) (ht₁ : ‖t₁‖ = 1) (ht₂ : ‖t₂‖ = 1)
    (hc₁ : δA₁ / δB = t₁ ^ 2) (hc₂ : δA₂ / δB = t₂ ^ 2)
    (hnu : armchairNu δA₁ t₁ = armchairNu δA₂ t₂) :
    t₁ = t₂ := by
  have hB_ne : δB ≠ 0 := unit_ne_zero hB
  have ht₂_ne : t₂ ≠ 0 := unit_ne_zero ht₂
  have hA₁_eq : δA₁ = t₁ ^ 2 * δB := (div_eq_iff hB_ne).mp hc₁
  have hA₂_eq : δA₂ = t₂ ^ 2 * δB := (div_eq_iff hB_ne).mp hc₂
  have hA₂ : ‖δA₂‖ = 1 := by
    rw [hA₂_eq, norm_mul, norm_pow, ht₂, hB]
    norm_num
  have hdiv := (armchairWedge_same_nu_iff hA₂ ht₁ ht₂).mp hnu
  have hsq : (t₁ / t₂) ^ 2 = t₁ / t₂ := by
    calc
      (t₁ / t₂) ^ 2 = (t₁ ^ 2 * δB) / (t₂ ^ 2 * δB) := by
        rw [div_pow, mul_div_mul_right _ _ hB_ne]
      _ = δA₁ / δA₂ := by rw [← hA₁_eq, ← hA₂_eq]
      _ = t₁ / t₂ := hdiv
  have hratio_ne : t₁ / t₂ ≠ 0 := div_ne_zero (unit_ne_zero ht₁) ht₂_ne
  have hratio_one : t₁ / t₂ = 1 := by
    apply mul_left_cancel₀ hratio_ne
    calc
      (t₁ / t₂) * (t₁ / t₂) = (t₁ / t₂) ^ 2 := by rw [sq]
      _ = t₁ / t₂ := hsq
      _ = (t₁ / t₂) * 1 := by rw [mul_one]
  exact (div_eq_one_iff_eq ht₂_ne).mp hratio_one

private lemma exp_I_pi_div_three_val :
    Complex.exp (Complex.I * (Real.pi / 3)) = (1 / 2 : ℂ) + Complex.I * (Real.sqrt 3 / 2) := by
  have h1 : Complex.I * ((Real.pi / 3 : ℝ) : ℂ) = ((Real.pi / 3 : ℝ) : ℂ) * Complex.I :=
    mul_comm _ _
  rw [show Complex.I * (Real.pi / 3) = Complex.I * ((Real.pi / 3 : ℝ) : ℂ) by push_cast; ring,
    h1, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_three, Real.sin_pi_div_three]
  push_cast
  ring

/-- Figure 2 (`Corner_anotated.pdf`, `paper.tex:397-402`): the `60°` edge (passing through
`A(1, 0)` and `B(2, -1)` with `t_1 = -e^{i π / 3}`) and the horizontal edge (passing through
`A(1, 0)` and `B(1, 0)` with `t_2 = 1`) meet at the `A`-site `(1, 0)` and yield distinct values
of `ν = t^* δ_A`. -/
theorem fig2_corner_armchairNu_ne :
    IsSameArmchairLine .deg60 1 0 2 (-1) ∧
      IsSameArmchairLine .horizontal 1 0 1 0 ∧
      armchairNu (armchairPhase 1 0) (armchairEdgeTangent .deg60 false) ≠
        armchairNu (armchairPhase 1 0) (armchairEdgeTangent .horizontal true) := by
  refine ⟨rfl, rfl, ?_⟩
  intro hnu
  have ht_eq := no_nontrivial_corner_at_siteA (norm_armchairPhase 1 0)
    (norm_armchairEdgeTangent .deg60 false) (norm_armchairEdgeTangent .horizontal true) hnu
  simp only [armchairEdgeTangent, Bool.false_eq_true, ite_false, ite_true,
    exp_I_pi_div_three_val] at ht_eq
  have him := congrArg Complex.im ht_eq
  simp at him

/-! ### Hexagon-center armchair wedges (`Figure 3`: `60°`, `120°`, `240°`, `300°` corners) -/

/-- Geometric center `r_{n_0 m_0} + (1 / 2)(a_1 + a_2)` of the hexagonal plaquette associated to
unit cell `(n_0, m_0)` (`Figure 3`, `paper.tex:378-381`). -/
noncomputable def hexagonCenter (a : ℝ) (n₀ m₀ : ℤ) : Fin 2 → ℝ :=
  unitCellCenter a n₀ m₀ + (1 / 2 : ℝ) • (latticeVec1 a + latticeVec2 a)

private lemma hexagonCenter_coords (a : ℝ) (n₀ m₀ : ℤ) :
    hexagonCenter a n₀ m₀ 0 = (3 * ((n₀ : ℝ) + (m₀ : ℝ)) + 3) * a / (2 * Real.sqrt 3) ∧
      hexagonCenter a n₀ m₀ 1 = ((n₀ : ℝ) - (m₀ : ℝ)) * a / 2 := by
  have h3 := sqrt_three_ne_zero'
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, ?_⟩
  · change ((n₀ : ℝ) • (![a * Real.sqrt 3 / 2, a / 2] : Fin 2 → ℝ) +
      (m₀ : ℝ) • (![a * Real.sqrt 3 / 2, -(a / 2)] : Fin 2 → ℝ) +
      (1 / 2 : ℝ) • ((![a * Real.sqrt 3 / 2, a / 2] : Fin 2 → ℝ) +
        (![a * Real.sqrt 3 / 2, -(a / 2)] : Fin 2 → ℝ))) 0 = _
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, cons_val_zero]
    field_simp
    linear_combination (2 * ((n₀ : ℝ) + (m₀ : ℝ) + 1) * a) * hsq
  · change ((n₀ : ℝ) • (![a * Real.sqrt 3 / 2, a / 2] : Fin 2 → ℝ) +
      (m₀ : ℝ) • (![a * Real.sqrt 3 / 2, -(a / 2)] : Fin 2 → ℝ) +
      (1 / 2 : ℝ) • ((![a * Real.sqrt 3 / 2, a / 2] : Fin 2 → ℝ) +
        (![a * Real.sqrt 3 / 2, -(a / 2)] : Fin 2 → ℝ))) 1 = _
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, cons_val_one, cons_val_fin_one]
    ring

/-- The four hexagon-center armchair wedge corners shown in Figure 3 (`60°`, `120°`, `240°`, and
`300°`). -/
inductive ArmchairWedgeType : Type
  | deg60
  | deg120
  | deg240
  | deg300
  deriving DecidableEq, Repr

/-- Armchair edge direction of the first (incoming) ray of each hexagon-center wedge. -/
def wedgeEdge1Dir : ArmchairWedgeType → ArmchairEdgeDir
  | .deg60 => .deg60
  | .deg120 => .deg60
  | .deg240 => .deg120
  | .deg300 => .horizontal

/-- Armchair edge direction of the second (outgoing) ray of each hexagon-center wedge. -/
def wedgeEdge2Dir : ArmchairWedgeType → ArmchairEdgeDir
  | .deg60 => .horizontal
  | .deg120 => .deg120
  | .deg240 => .deg60
  | .deg300 => .deg60

/-- Unit ray direction in `ℝ²` pointing from `hexagonCenter a n₀ m₀` along edge 1. -/
noncomputable def wedgeEdge1RayDir : ArmchairWedgeType → Fin 2 → ℝ
  | .deg60 => ![1 / 2, Real.sqrt 3 / 2]
  | .deg120 => ![1 / 2, Real.sqrt 3 / 2]
  | .deg240 => ![1 / 2, -(Real.sqrt 3 / 2)]
  | .deg300 => ![1, 0]

/-- Unit ray direction in `ℝ²` pointing from `hexagonCenter a n₀ m₀` along edge 2. -/
noncomputable def wedgeEdge2RayDir : ArmchairWedgeType → Fin 2 → ℝ
  | .deg60 => ![1, 0]
  | .deg120 => ![1 / 2, -(Real.sqrt 3 / 2)]
  | .deg240 => ![1 / 2, Real.sqrt 3 / 2]
  | .deg300 => ![1 / 2, Real.sqrt 3 / 2]

/-- Cell indices `(n_A, m_A)` of the first `A`-site along edge 1 from `hexagonCenter a n₀ m₀`. -/
def wedgeEdge1SiteA (w : ArmchairWedgeType) (n₀ m₀ : ℤ) : ℤ × ℤ :=
  match w with
  | .deg60 => (n₀ + 2, m₀)
  | .deg120 => (n₀ + 2, m₀)
  | .deg240 => (n₀, m₀ + 2)
  | .deg300 => (n₀ + 1, m₀ + 1)

/-- Cell indices `(n_B, m_B)` of the first `B`-site along edge 1 from `hexagonCenter a n₀ m₀`. -/
def wedgeEdge1SiteB (w : ArmchairWedgeType) (n₀ m₀ : ℤ) : ℤ × ℤ :=
  match w with
  | .deg60 => (n₀ + 1, m₀)
  | .deg120 => (n₀ + 1, m₀)
  | .deg240 => (n₀, m₀ + 1)
  | .deg300 => (n₀ + 1, m₀ + 1)

/-- Cell indices `(n_A, m_A)` of the first `A`-site along edge 2 from `hexagonCenter a n₀ m₀`. -/
def wedgeEdge2SiteA (w : ArmchairWedgeType) (n₀ m₀ : ℤ) : ℤ × ℤ :=
  match w with
  | .deg60 => (n₀ + 1, m₀ + 1)
  | .deg120 => (n₀, m₀ + 2)
  | .deg240 => (n₀ + 2, m₀)
  | .deg300 => (n₀ + 2, m₀)

/-- Cell indices `(n_B, m_B)` of the first `B`-site along edge 2 from `hexagonCenter a n₀ m₀`. -/
def wedgeEdge2SiteB (w : ArmchairWedgeType) (n₀ m₀ : ℤ) : ℤ × ℤ :=
  match w with
  | .deg60 => (n₀ + 1, m₀ + 1)
  | .deg120 => (n₀, m₀ + 1)
  | .deg240 => (n₀ + 1, m₀)
  | .deg300 => (n₀ + 1, m₀)

/-- Continuous boundary-oriented unit tangent along edge 1 (pointing toward the corner). -/
noncomputable def wedgeEdge1GeomTangent : ArmchairWedgeType → ℂ
  | .deg60 => armchairEdgeTangent .deg60 false
  | .deg120 => armchairEdgeTangent .deg60 false
  | .deg240 => armchairEdgeTangent .deg120 true
  | .deg300 => armchairEdgeTangent .horizontal false

/-- Continuous boundary-oriented unit tangent along edge 2 (pointing away from the corner). -/
noncomputable def wedgeEdge2GeomTangent : ArmchairWedgeType → ℂ
  | .deg60 => armchairEdgeTangent .horizontal true
  | .deg120 => armchairEdgeTangent .deg120 false
  | .deg240 => armchairEdgeTangent .deg60 true
  | .deg300 => armchairEdgeTangent .deg60 true

/-- Table tangent sign choice (`paper.tex:390-392`) making `armchairNu` strictly equal on both
edges of every hexagon-center wedge (`60°`, `120°`, `240°`, `300°`). -/
noncomputable def wedgeEdge1CompatTangent : ArmchairWedgeType → ℂ
  | .deg60 => armchairEdgeTangent .deg60 false
  | .deg120 => armchairEdgeTangent .deg60 false
  | .deg240 => armchairEdgeTangent .deg120 false
  | .deg300 => armchairEdgeTangent .horizontal false

/-- Table tangent sign choice (`paper.tex:390-392`) on edge 2 matching
`wedgeEdge1CompatTangent`. -/
noncomputable def wedgeEdge2CompatTangent : ArmchairWedgeType → ℂ
  | .deg60 => armchairEdgeTangent .horizontal true
  | .deg120 => armchairEdgeTangent .deg120 true
  | .deg240 => armchairEdgeTangent .deg60 true
  | .deg300 => armchairEdgeTangent .deg60 true

private lemma sub_hexagonCenter_eq_smul {p d : Fin 2 → ℝ} {a s : ℝ} {n₀ m₀ : ℤ}
    (hx : p 0 - (3 * ((n₀ : ℝ) + (m₀ : ℝ)) + 3) * a / (2 * Real.sqrt 3) = s * d 0)
    (hy : p 1 - ((n₀ : ℝ) - (m₀ : ℝ)) * a / 2 = s * d 1) :
    p - hexagonCenter a n₀ m₀ = s • d := by
  obtain ⟨hxC, hyC⟩ := hexagonCenter_coords a n₀ m₀
  ext i; fin_cases i
  · simp only [Fin.zero_eta, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hxC, hx]
  · simp only [Fin.mk_one, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hyC, hy]

private lemma ray0_siteA_sub_hexagonCenter (a : ℝ) (n₀ m₀ : ℤ) :
    siteAPos a (n₀ + 1) (m₀ + 1) - hexagonCenter a n₀ m₀ =
      (a / Real.sqrt 3) • (![1, 0] : Fin 2 → ℝ) := by
  obtain ⟨hxA, hyA⟩ := siteAPos_coords a (n₀ + 1) (m₀ + 1)
  have h3 := sqrt_three_ne_zero'
  refine sub_hexagonCenter_eq_smul ?_ ?_
  · rw [hxA, cons_val_zero]; push_cast; field_simp; ring
  · rw [hyA, cons_val_one, cons_val_fin_one]; push_cast; ring

private lemma ray0_siteB_sub_hexagonCenter (a : ℝ) (n₀ m₀ : ℤ) :
    siteBPos a (n₀ + 1) (m₀ + 1) - hexagonCenter a n₀ m₀ =
      (2 * a / Real.sqrt 3) • (![1, 0] : Fin 2 → ℝ) := by
  obtain ⟨hxB, hyB⟩ := siteBPos_coords a (n₀ + 1) (m₀ + 1)
  have h3 := sqrt_three_ne_zero'
  refine sub_hexagonCenter_eq_smul ?_ ?_
  · rw [hxB, cons_val_zero]; push_cast; field_simp; ring
  · rw [hyB, cons_val_one, cons_val_fin_one]; push_cast; ring

private lemma ray60_siteB_sub_hexagonCenter (a : ℝ) (n₀ m₀ : ℤ) :
    siteBPos a (n₀ + 1) m₀ - hexagonCenter a n₀ m₀ =
      (a / Real.sqrt 3) • (![1 / 2, Real.sqrt 3 / 2] : Fin 2 → ℝ) := by
  obtain ⟨hxB, hyB⟩ := siteBPos_coords a (n₀ + 1) m₀
  have h3 := sqrt_three_ne_zero'
  refine sub_hexagonCenter_eq_smul ?_ ?_
  · rw [hxB, cons_val_zero]; push_cast; field_simp; ring
  · rw [hyB, cons_val_one, cons_val_fin_one]; push_cast; field_simp; ring

private lemma ray60_siteA_sub_hexagonCenter (a : ℝ) (n₀ m₀ : ℤ) :
    siteAPos a (n₀ + 2) m₀ - hexagonCenter a n₀ m₀ =
      (2 * a / Real.sqrt 3) • (![1 / 2, Real.sqrt 3 / 2] : Fin 2 → ℝ) := by
  obtain ⟨hxA, hyA⟩ := siteAPos_coords a (n₀ + 2) m₀
  have h3 := sqrt_three_ne_zero'
  refine sub_hexagonCenter_eq_smul ?_ ?_
  · rw [hxA, cons_val_zero]; push_cast; field_simp; ring
  · rw [hyA, cons_val_one, cons_val_fin_one]; push_cast; field_simp; ring

private lemma ray300_siteB_sub_hexagonCenter (a : ℝ) (n₀ m₀ : ℤ) :
    siteBPos a n₀ (m₀ + 1) - hexagonCenter a n₀ m₀ =
      (a / Real.sqrt 3) • (![1 / 2, -(Real.sqrt 3 / 2)] : Fin 2 → ℝ) := by
  obtain ⟨hxB, hyB⟩ := siteBPos_coords a n₀ (m₀ + 1)
  have h3 := sqrt_three_ne_zero'
  refine sub_hexagonCenter_eq_smul ?_ ?_
  · rw [hxB, cons_val_zero]; push_cast; field_simp; ring
  · rw [hyB, cons_val_one, cons_val_fin_one]; push_cast; field_simp; ring

private lemma ray300_siteA_sub_hexagonCenter (a : ℝ) (n₀ m₀ : ℤ) :
    siteAPos a n₀ (m₀ + 2) - hexagonCenter a n₀ m₀ =
      (2 * a / Real.sqrt 3) • (![1 / 2, -(Real.sqrt 3 / 2)] : Fin 2 → ℝ) := by
  obtain ⟨hxA, hyA⟩ := siteAPos_coords a n₀ (m₀ + 2)
  have h3 := sqrt_three_ne_zero'
  refine sub_hexagonCenter_eq_smul ?_ ?_
  · rw [hxA, cons_val_zero]; push_cast; field_simp; ring
  · rw [hyA, cons_val_one, cons_val_fin_one]; push_cast; field_simp; ring

/-- Both edges of each hexagon-center wedge (`60°`, `120°`, `240°`, `300°`) satisfy the armchair
edge sublattice condition `IsSameArmchairLine`, and their `A`- and `B`-sites lie collinearly on
the rays from `hexagonCenter a n₀ m₀` in `ℝ²` (`Figure 3`, `paper.tex:378-381`). -/
theorem wedge_edges_collinear_hexagonCenter (w : ArmchairWedgeType) (a : ℝ) (n₀ m₀ : ℤ) :
    IsSameArmchairLine (wedgeEdge1Dir w)
        (wedgeEdge1SiteA w n₀ m₀).1 (wedgeEdge1SiteA w n₀ m₀).2
        (wedgeEdge1SiteB w n₀ m₀).1 (wedgeEdge1SiteB w n₀ m₀).2 ∧
      IsSameArmchairLine (wedgeEdge2Dir w)
        (wedgeEdge2SiteA w n₀ m₀).1 (wedgeEdge2SiteA w n₀ m₀).2
        (wedgeEdge2SiteB w n₀ m₀).1 (wedgeEdge2SiteB w n₀ m₀).2 ∧
      (∃ s₁ : ℝ, siteAPos a (wedgeEdge1SiteA w n₀ m₀).1 (wedgeEdge1SiteA w n₀ m₀).2 -
        hexagonCenter a n₀ m₀ = s₁ • wedgeEdge1RayDir w) ∧
      (∃ s₂ : ℝ, siteBPos a (wedgeEdge1SiteB w n₀ m₀).1 (wedgeEdge1SiteB w n₀ m₀).2 -
        hexagonCenter a n₀ m₀ = s₂ • wedgeEdge1RayDir w) ∧
      (∃ s₃ : ℝ, siteAPos a (wedgeEdge2SiteA w n₀ m₀).1 (wedgeEdge2SiteA w n₀ m₀).2 -
        hexagonCenter a n₀ m₀ = s₃ • wedgeEdge2RayDir w) ∧
      (∃ s₄ : ℝ, siteBPos a (wedgeEdge2SiteB w n₀ m₀).1 (wedgeEdge2SiteB w n₀ m₀).2 -
        hexagonCenter a n₀ m₀ = s₄ • wedgeEdge2RayDir w) := by
  cases w
  · refine ⟨by simp [wedgeEdge1Dir, wedgeEdge1SiteA, wedgeEdge1SiteB, IsSameArmchairLine,
        armchairEdgeEq]; omega,
      by simp [wedgeEdge2Dir, wedgeEdge2SiteA, wedgeEdge2SiteB, IsSameArmchairLine,
        armchairEdgeEq],
      ⟨2 * a / Real.sqrt 3, ray60_siteA_sub_hexagonCenter a n₀ m₀⟩,
      ⟨a / Real.sqrt 3, ray60_siteB_sub_hexagonCenter a n₀ m₀⟩,
      ⟨a / Real.sqrt 3, ray0_siteA_sub_hexagonCenter a n₀ m₀⟩,
      ⟨2 * a / Real.sqrt 3, ray0_siteB_sub_hexagonCenter a n₀ m₀⟩⟩
  · refine ⟨by simp [wedgeEdge1Dir, wedgeEdge1SiteA, wedgeEdge1SiteB, IsSameArmchairLine,
        armchairEdgeEq]; omega,
      by simp [wedgeEdge2Dir, wedgeEdge2SiteA, wedgeEdge2SiteB, IsSameArmchairLine,
        armchairEdgeEq]; omega,
      ⟨2 * a / Real.sqrt 3, ray60_siteA_sub_hexagonCenter a n₀ m₀⟩,
      ⟨a / Real.sqrt 3, ray60_siteB_sub_hexagonCenter a n₀ m₀⟩,
      ⟨2 * a / Real.sqrt 3, ray300_siteA_sub_hexagonCenter a n₀ m₀⟩,
      ⟨a / Real.sqrt 3, ray300_siteB_sub_hexagonCenter a n₀ m₀⟩⟩
  · refine ⟨by simp [wedgeEdge1Dir, wedgeEdge1SiteA, wedgeEdge1SiteB, IsSameArmchairLine,
        armchairEdgeEq]; omega,
      by simp [wedgeEdge2Dir, wedgeEdge2SiteA, wedgeEdge2SiteB, IsSameArmchairLine,
        armchairEdgeEq]; omega,
      ⟨2 * a / Real.sqrt 3, ray300_siteA_sub_hexagonCenter a n₀ m₀⟩,
      ⟨a / Real.sqrt 3, ray300_siteB_sub_hexagonCenter a n₀ m₀⟩,
      ⟨2 * a / Real.sqrt 3, ray60_siteA_sub_hexagonCenter a n₀ m₀⟩,
      ⟨a / Real.sqrt 3, ray60_siteB_sub_hexagonCenter a n₀ m₀⟩⟩
  · refine ⟨by simp [wedgeEdge1Dir, wedgeEdge1SiteA, wedgeEdge1SiteB, IsSameArmchairLine,
        armchairEdgeEq],
      by simp [wedgeEdge2Dir, wedgeEdge2SiteA, wedgeEdge2SiteB, IsSameArmchairLine,
        armchairEdgeEq]; omega,
      ⟨a / Real.sqrt 3, ray0_siteA_sub_hexagonCenter a n₀ m₀⟩,
      ⟨2 * a / Real.sqrt 3, ray0_siteB_sub_hexagonCenter a n₀ m₀⟩,
      ⟨2 * a / Real.sqrt 3, ray60_siteA_sub_hexagonCenter a n₀ m₀⟩,
      ⟨a / Real.sqrt 3, ray60_siteB_sub_hexagonCenter a n₀ m₀⟩⟩

private lemma exp_I_two_pi_div_three_val :
    Complex.exp (Complex.I * (2 * Real.pi / 3)) =
      -(1 / 2 : ℂ) + Complex.I * (Real.sqrt 3 / 2) := by
  have h1 : Complex.I * ((2 * Real.pi / 3 : ℝ) : ℂ) = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I :=
    mul_comm _ _
  have hcos : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
    have : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [this, Real.cos_pi_sub, Real.cos_pi_div_three]
  have hsin : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    have : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [this, Real.sin_pi_sub, Real.sin_pi_div_three]
  rw [show Complex.I * (2 * Real.pi / 3) = Complex.I * ((2 * Real.pi / 3 : ℝ) : ℂ) by
      push_cast; ring,
    h1, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]
  push_cast
  ring

/-- Continuous boundary orientation check for all four hexagon-center wedges:
`wedgeEdge1GeomTangent w` equals `-wedgeEdge1RayDir w` (incoming to `hexagonCenter`) and
`wedgeEdge2GeomTangent w` equals `+wedgeEdge2RayDir w` (outgoing from `hexagonCenter`). -/
theorem wedge_geomTangent_orientation (w : ArmchairWedgeType) :
    Complex.ofReal (wedgeEdge1RayDir w 0) + Complex.I * Complex.ofReal (wedgeEdge1RayDir w 1) =
        -wedgeEdge1GeomTangent w ∧
      Complex.ofReal (wedgeEdge2RayDir w 0) + Complex.I * Complex.ofReal (wedgeEdge2RayDir w 1) =
        wedgeEdge2GeomTangent w := by
  cases w <;>
    simp [wedgeEdge1RayDir, wedgeEdge2RayDir, wedgeEdge1GeomTangent, wedgeEdge2GeomTangent,
      armchairEdgeTangent, exp_I_pi_div_three_val, exp_I_two_pi_div_three_val] <;> ring

private lemma nu_ray0 (n₀ m₀ : ℤ) :
    armchairNu (armchairPhase (n₀ + 1) (m₀ + 1)) (armchairEdgeTangent .horizontal true) =
      armchairPhase n₀ m₀ := by
  simp only [armchairNu_def, armchairEdgeTangent, ite_true, star_one, one_mul]
  exact armchairPhase_eq_of_sub_mod_three ⟨0, by omega⟩

private lemma nu_ray0_neg (n₀ m₀ : ℤ) :
    armchairNu (armchairPhase (n₀ + 1) (m₀ + 1)) (armchairEdgeTangent .horizontal false) =
      -armchairPhase n₀ m₀ := by
  have h := nu_ray0 n₀ m₀
  simp only [armchairNu_def, armchairEdgeTangent, Bool.false_eq_true, ite_false, ite_true,
    star_neg, neg_mul] at h ⊢
  rw [h]

private lemma nu_ray60 (n₀ m₀ : ℤ) :
    armchairNu (armchairPhase (n₀ + 2) m₀) (armchairEdgeTangent .deg60 false) =
      armchairPhase n₀ m₀ := by
  have hstar :
      star (Complex.exp (Complex.I * ((Real.pi / 3 : ℝ) : ℂ))) =
        Complex.exp (-Complex.I * ((Real.pi / 3 : ℝ) : ℂ)) :=
    star_exp_I_mul_ofReal (Real.pi / 3)
  push_cast at hstar
  simp only [armchairNu_def, armchairEdgeTangent, Bool.false_eq_true, ite_false, star_neg,
    armchairPhase_def]
  rw [hstar, neg_mul_neg, ← Complex.exp_add]
  push_cast
  have hdiff :
      -Complex.I * ((Real.pi : ℂ) / 3) +
          Complex.I * (4 * (Real.pi : ℂ) / 3 * ((m₀ : ℂ) - ((n₀ : ℂ) + 2))) =
        Complex.I * (4 * (Real.pi : ℂ) / 3 * ((m₀ : ℂ) - (n₀ : ℂ))) +
          ((-1 : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) +
            (-Complex.I * (Real.pi : ℂ)) := by
    push_cast
    ring
  rw [hdiff, Complex.exp_add, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hpi : -Complex.I * (Real.pi : ℂ) = ((-1 : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) +
      (Real.pi : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hpi, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul, Complex.exp_pi_mul_I]
  ring

private lemma nu_ray60_pos (n₀ m₀ : ℤ) :
    armchairNu (armchairPhase (n₀ + 2) m₀) (armchairEdgeTangent .deg60 true) =
      -armchairPhase n₀ m₀ := by
  have h := nu_ray60 n₀ m₀
  simp only [armchairNu_def, armchairEdgeTangent, Bool.false_eq_true, ite_false, ite_true,
    star_neg, neg_mul] at h ⊢
  linear_combination -h

private lemma nu_ray300 (n₀ m₀ : ℤ) :
    armchairNu (armchairPhase n₀ (m₀ + 2)) (armchairEdgeTangent .deg120 true) =
      armchairPhase n₀ m₀ := by
  have hstar :
      star (Complex.exp (Complex.I * ((2 * Real.pi / 3 : ℝ) : ℂ))) =
        Complex.exp (-Complex.I * ((2 * Real.pi / 3 : ℝ) : ℂ)) :=
    star_exp_I_mul_ofReal (2 * Real.pi / 3)
  push_cast at hstar
  simp only [armchairNu_def, armchairEdgeTangent, ite_true, armchairPhase_def]
  rw [hstar, mul_neg, ← Complex.exp_add]
  push_cast
  congr 1
  have hdiff :
      -Complex.I * (2 * (Real.pi : ℂ) / 3) +
          Complex.I * (4 * (Real.pi : ℂ) / 3 * (((m₀ : ℂ) + 2) - (n₀ : ℂ))) =
        Complex.I * (4 * (Real.pi : ℂ) / 3 * ((m₀ : ℂ) - (n₀ : ℂ))) +
          ((1 : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma nu_ray300_neg (n₀ m₀ : ℤ) :
    armchairNu (armchairPhase n₀ (m₀ + 2)) (armchairEdgeTangent .deg120 false) =
      -armchairPhase n₀ m₀ := by
  have h := nu_ray300 n₀ m₀
  simp only [armchairNu_def, armchairEdgeTangent, Bool.false_eq_true, ite_false, ite_true,
    star_neg, neg_mul] at h ⊢
  rw [h]

/-- Main hexagon-center wedge theorem (`Figure 3`, `paper.tex:378-381`): for every `(n_0, m_0)`
and every one of the four hexagon-center armchair wedges (`60°`, `120°`, `240°`, `300°`), the
unitary rotation parameter `ν = t^* δ_A` is identical on both edges. -/
theorem wedge_armchairNu_eq (w : ArmchairWedgeType) (n₀ m₀ : ℤ) :
    armchairNu (armchairPhase (wedgeEdge1SiteA w n₀ m₀).1 (wedgeEdge1SiteA w n₀ m₀).2)
        (wedgeEdge1CompatTangent w) =
      armchairNu (armchairPhase (wedgeEdge2SiteA w n₀ m₀).1 (wedgeEdge2SiteA w n₀ m₀).2)
        (wedgeEdge2CompatTangent w) := by
  cases w
  · simp only [wedgeEdge1SiteA, wedgeEdge2SiteA, wedgeEdge1CompatTangent, wedgeEdge2CompatTangent]
    rw [nu_ray60, nu_ray0]
  · simp only [wedgeEdge1SiteA, wedgeEdge2SiteA, wedgeEdge1CompatTangent, wedgeEdge2CompatTangent]
    rw [nu_ray60, nu_ray300]
  · simp only [wedgeEdge1SiteA, wedgeEdge2SiteA, wedgeEdge1CompatTangent, wedgeEdge2CompatTangent]
    rw [nu_ray300_neg, nu_ray60_pos]
  · simp only [wedgeEdge1SiteA, wedgeEdge2SiteA, wedgeEdge1CompatTangent, wedgeEdge2CompatTangent]
    rw [nu_ray0_neg, nu_ray60_pos]

/-- Compatibility under continuous boundary orientation `wedgeEdge{1,2}GeomTangent` across all
four hexagon-center wedges (`Figure 3`): both edges admit the decomposition
`M = armchairBoundaryMat (ν_i t_i) (ν_i t_i^*)`, with `ν_1 = ν_2` on `60°` and `300°` wedges and
`ν_1 = -ν_2` (leaving `M_Γ = (σ · ν) ⊗ (σ · t)` invariant under `(ν, t) ↦ (-ν, -t)`) on `120°`
and `240°` wedges. -/
theorem wedge_geomTangent_boundaryMat_eq (w : ArmchairWedgeType) (n₀ m₀ : ℤ) :
    let δA₁ := armchairPhase (wedgeEdge1SiteA w n₀ m₀).1 (wedgeEdge1SiteA w n₀ m₀).2
    let δB₁ := armchairPhase (wedgeEdge1SiteB w n₀ m₀).1 (wedgeEdge1SiteB w n₀ m₀).2
    let δA₂ := armchairPhase (wedgeEdge2SiteA w n₀ m₀).1 (wedgeEdge2SiteA w n₀ m₀).2
    let δB₂ := armchairPhase (wedgeEdge2SiteB w n₀ m₀).1 (wedgeEdge2SiteB w n₀ m₀).2
    let t₁ := wedgeEdge1GeomTangent w
    let t₂ := wedgeEdge2GeomTangent w
    let ν₁ := armchairNu δA₁ t₁
    let ν₂ := armchairNu δA₂ t₂
    armchairBoundaryMat δA₁ δB₁ = armchairBoundaryMat (ν₁ * t₁) (ν₁ * star t₁) ∧
      armchairBoundaryMat δA₂ δB₂ = armchairBoundaryMat (ν₂ * t₂) (ν₂ * star t₂) ∧
      (ν₁ = ν₂ ∨ ν₁ = -ν₂) := by
  intro δA₁ δB₁ δA₂ δB₂ t₁ t₂ ν₁ ν₂
  obtain ⟨hline1, hline2, _⟩ := wedge_edges_collinear_hexagonCenter w 1 n₀ m₀
  have ht₁ : ‖t₁‖ = 1 := by
    cases w <;> simp [t₁, wedgeEdge1GeomTangent]
  have ht₂ : ‖t₂‖ = 1 := by
    cases w <;> simp [t₂, wedgeEdge2GeomTangent]
  have hcomp1 : δA₁ / δB₁ = t₁ ^ 2 := by
    cases w <;>
      exact armchairPhase_div_eq_tangent_sq_of_isSameArmchairLine _ _ hline1
  have hcomp2 : δA₂ / δB₂ = t₂ ^ 2 := by
    cases w <;>
      exact armchairPhase_div_eq_tangent_sq_of_isSameArmchairLine _ _ hline2
  refine ⟨armchairBoundaryMat_eq_armchairNu (norm_armchairPhase _ _) ht₁ hcomp1,
    armchairBoundaryMat_eq_armchairNu (norm_armchairPhase _ _) ht₂ hcomp2, ?_⟩
  cases w
  · left
    simp only [ν₁, ν₂, δA₁, δA₂, t₁, t₂, wedgeEdge1SiteA, wedgeEdge2SiteA,
      wedgeEdge1GeomTangent, wedgeEdge2GeomTangent]
    rw [nu_ray60, nu_ray0]
  · right
    simp only [ν₁, ν₂, δA₁, δA₂, t₁, t₂, wedgeEdge1SiteA, wedgeEdge2SiteA,
      wedgeEdge1GeomTangent, wedgeEdge2GeomTangent]
    rw [nu_ray60, nu_ray300_neg, neg_neg]
  · right
    simp only [ν₁, ν₂, δA₁, δA₂, t₁, t₂, wedgeEdge1SiteA, wedgeEdge2SiteA,
      wedgeEdge1GeomTangent, wedgeEdge2GeomTangent]
    rw [nu_ray300, nu_ray60_pos, neg_neg]
  · left
    simp only [ν₁, ν₂, δA₁, δA₂, t₁, t₂, wedgeEdge1SiteA, wedgeEdge2SiteA,
      wedgeEdge1GeomTangent, wedgeEdge2GeomTangent]
    rw [nu_ray0_neg, nu_ray60_pos]

end Papers.arxiv_2211_07568
