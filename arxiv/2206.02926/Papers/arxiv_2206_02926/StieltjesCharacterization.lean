module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Graeme W. Milton, Mihai Putinar, "A theory
   of composites perspective on matrix valued Stieltjes functions", arXiv:2206.02926,
   https://arxiv.org/abs/2206.02926, DOI: https://doi.org/10.1016/j.exmath.2022.12.005. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_02926.Reduction
public import TauCeti.Analysis.CompletelyMonotone.Stieltjes.Basic

/-!
# Stieltjes Function Characterization, Two-Kernel Certificate & Point-Mass Extraction (Section 4)

Formalizes the first half of Section 4 of Milton and Putinar (`arXiv:2206.02926`,
`RationalFunction11.tex`, lines 803–847):

* `RationalStieltjesRep` & `IsRationalStieltjes`: rational matrix-valued Stieltjes functions
  `h(z) = A + A₀/z + ∑_{j=1}^d A_j/(z + λ_j)` (`\eqref{Stieltjes}`, lines 806–819), non-positive
  imaginary part in the upper half-plane (`im_nonpos_of_im_pos`), positivity on `(0, ∞)`
  (`posSemidef_of_pos`), and direct bridge to `TauCeti.IsStieltjesFunction` on all scalar quadratic
  forms (`quadForm_isStieltjesFunction`).
* `isInClassG_iff_div_z_stieltjes`: **Proposition 4.1** (`lines 822–828`) — `f ∈ 𝒢` if and only
  if `h(z) = f(z)/z` is a rational matrix-valued Stieltjes function with `f(0) = A₀ ≥ 0`.
* `classG_two_kernel_pos` & `isInClassG_of_rational_two_kernel_pos`: **Corollary 4.2**
  (`lines 832–835`) — pointwise two-kernel positivity characterization
  `(f(z) - f(z)ᴴ)/(z - conj z) ≥ 0` and `(conj z · f(z) - z · f(z)ᴴ)/(z - conj z) ≤ 0` for all
  `z ≠ conj z`.
* `ClassGRep.pointMass_decomposition`, `ClassGRep.eval_zero_eq_pointMass_zero` &
  `erratum_pointmass_printed_formula_false`: **Corollary 4.3 (`\ref{pointmass}`)**
  (`lines 837–846`) — point-mass extraction at `t = 0`, repaired zero-value identity
  `f(0) = Σ({0}) = Σ([0, ∞)) - ∫_{(0, ∞)} t⁻¹ dΣ₁(t)`, and counterexample to the printed
  expression `Σ([0, ∞)) - Σ₁([0, ∞))` at `RationalFunction11.tex:845`.

## Main declarations

* `Papers.«arxiv-2206.02926».RationalStieltjesRep`: partial-fraction representation
  `\eqref{Stieltjes}`.
* `Papers.«arxiv-2206.02926».IsRationalStieltjes`: predicate for rational Stieltjes functions.
* `Papers.«arxiv-2206.02926».isInClassG_iff_div_z_stieltjes`: **Proposition 4.1**.
* `Papers.«arxiv-2206.02926».classG_two_kernel_pos` and
  `Papers.«arxiv-2206.02926».isInClassG_of_rational_two_kernel_pos`: **Corollary 4.2**.
* `Papers.«arxiv-2206.02926».ClassGRep.pointMass_decomposition`,
  `Papers.«arxiv-2206.02926».ClassGRep.eval_zero_eq_pointMass_zero`, and
  `Papers.«arxiv-2206.02926».erratum_pointmass_printed_formula_false`: **Corollary 4.3** and
  its zero-value identity clarification.

## Source correspondence

* `RationalFunction11.tex`, Section 4 (equation `\eqref{Stieltjes}`, Proposition 4.1, Corollary 4.2,
  and Corollary 4.3 / `\label{pointmass}`, lines 803–847).

## Formalization notes

* In Corollary 4.3 (`RationalFunction11.tex`, line 845), evaluating `\eqref{pointmass}` at `z = 0`
  yields `f(0) = Σ({0}) = Σ([0, ∞)) - ∫_{(0, ∞)} t⁻¹ dΣ₁(t)`, whereas the unscaled expression
  `Σ([0, ∞)) - Σ₁([0, ∞))` differs whenever the support of `Σ₁` is not concentrated at `t = 1`.
  Both the exact identity (`ClassGRep.eval_zero_eq_pointMass_zero`) and the witness separating the
  two expressions (`erratum_pointmass_printed_formula_false`) are proved below.
-/

@[expose] public section

namespace Papers.arxiv_2206_02926

open scoped ComplexOrder Matrix NNReal
open Filter Topology

section RationalStieltjes

private lemma posSemidef_quad_re_nonneg {n : Type*} [Fintype n]
    {M : Matrix n n ℂ} (hM : M.PosSemidef) (v : n → ℂ) :
    0 ≤ (star v ⬝ᵥ M.mulVec v).re :=
  (Complex.nonneg_iff.mp (posSemidef_dotProduct_mulVec_nonneg hM v)).1

/-- Partial-fraction representation of a rational `M_n(ℂ)`-valued Stieltjes function
`h(z) = A + A₀ / z + ∑_{j=1}^d A_j / (z + λ_j)` (`\eqref{Stieltjes}`, lines 809–814), with
`A, A₀, A_j ≥ 0` and distinct poles `0 < λ_j`. -/
structure RationalStieltjesRep (n : Type*) [Fintype n] (d : ℕ) where
  /-- Constant asymptotic term `A ≥ 0`. -/
  A : Matrix n n ℂ
  /-- Residue at `z = 0`, `A₀ ≥ 0`. -/
  A₀ : Matrix n n ℂ
  /-- Positive pole parameters `λ_j > 0`. -/
  lam : Fin d → ℝ
  /-- Positive semidefinite pole residues `A_j ≥ 0`. -/
  A_pole : Fin d → Matrix n n ℂ
  /-- Nonnegativity `A ≥ 0`. -/
  A_posSemidef : A.PosSemidef
  /-- Nonnegativity `A₀ ≥ 0`. -/
  A₀_posSemidef : A₀.PosSemidef
  /-- Positivity of `λ_j > 0`. -/
  lam_pos : ∀ j, 0 < lam j
  /-- Distinctness of pole locations. -/
  lam_injective : Function.Injective lam
  /-- Nonnegativity `A_j ≥ 0` for each `j`. -/
  A_pole_posSemidef : ∀ j, (A_pole j).PosSemidef

namespace RationalStieltjesRep

variable {n : Type*} [Fintype n] {d : ℕ} (srep : RationalStieltjesRep n d)

/-- Finite nonzero negative real poles `{-λ_1, …, -λ_d}` of `srep`. -/
def poleSet : Set ℂ :=
  Set.range (fun j => -(srep.lam j : ℂ))

/-- Evaluation of the rational Stieltjes partial-fraction representation
`h(z) = A + z⁻¹ • A₀ + ∑_{j=1}^d (z + λ_j)⁻¹ • A_j`. -/
noncomputable def eval (z : ℂ) : Matrix n n ℂ :=
  srep.A + z⁻¹ • srep.A₀ + ∑ j, (z + (srep.lam j : ℂ))⁻¹ • srep.A_pole j

theorem eval_def (z : ℂ) :
    srep.eval z = srep.A + z⁻¹ • srep.A₀ + ∑ j, (z + (srep.lam j : ℂ))⁻¹ • srep.A_pole j :=
  rfl

lemma not_mem_poleSet_of_nonneg {x : ℝ} (hx : 0 ≤ x) : (x : ℂ) ∉ srep.poleSet := by
  rintro ⟨j, hj⟩
  have hre := congrArg Complex.re hj
  simp only [Complex.ofReal_re, Complex.neg_re] at hre
  linarith [srep.lam_pos j]

/-- Formula for `hermIm ((z + l)⁻¹ • M)` when `M` is Hermitian (`l : ℝ`):
`hermIm ((z + l)⁻¹ • M) = -(z.im / normSq (z + l)) • M`. -/
private lemma hermIm_inv_add_smul {m : Type*} {M : Matrix m m ℂ} (hM : M.IsHermitian)
    (z : ℂ) (l : ℝ) :
    hermIm ((z + (l : ℂ))⁻¹ • M) =
      ((-(z.im / Complex.normSq (z + (l : ℂ))) : ℝ) : ℂ) • M := by
  have him : (z + (l : ℂ))⁻¹.im = -(z.im / Complex.normSq (z + (l : ℂ))) := by
    simp [Complex.inv_im, Complex.add_im, Complex.ofReal_im, div_eq_mul_inv]
  have hsub : (z + (l : ℂ))⁻¹ - starRingEnd ℂ (z + (l : ℂ))⁻¹ =
      2 * Complex.I * ((z + (l : ℂ))⁻¹.im : ℂ) := by
    set w : ℂ := (z + (l : ℂ))⁻¹
    apply Complex.ext
    · simp [Complex.mul_re]
    · simp [Complex.mul_im]
      ring
  ext i j
  simp only [hermIm_def, Matrix.smul_apply, Matrix.sub_apply, Matrix.conjTranspose_apply,
    smul_eq_mul, star_mul', RCLike.star_def, Matrix.IsHermitian.apply hM i j]
  rw [← sub_mul, hsub, him, Complex.ofReal_neg, Complex.ofReal_div]
  have hI : (2 * Complex.I) ≠ 0 := by simp [Complex.I_ne_zero]
  field_simp [hI]

/-- Non-positive imaginary part in the upper half-plane (lines 815–816): for `0 < z.im`,
`-hermIm (srep.eval z) ≥ 0`. -/
theorem im_nonpos_of_im_pos {z : ℂ} (hz : 0 < z.im) :
    (-hermIm (srep.eval z)).PosSemidef := by
  have hA_im : hermIm srep.A = 0 :=
    hermIm_eq_zero_of_isHermitian srep.A_posSemidef.isHermitian
  have h0_im : hermIm (z⁻¹ • srep.A₀) =
      ((-(z.im / Complex.normSq z) : ℝ) : ℂ) • srep.A₀ := by
    simpa using hermIm_inv_add_smul srep.A₀_posSemidef.isHermitian z 0
  have hpole_im : hermIm (∑ j, (z + (srep.lam j : ℂ))⁻¹ • srep.A_pole j) =
      ∑ j, ((-(z.im / Complex.normSq (z + (srep.lam j : ℂ))) : ℝ) : ℂ) • srep.A_pole j := by
    rw [hermIm_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact hermIm_inv_add_smul (srep.A_pole_posSemidef k).isHermitian z (srep.lam k)
  have hneg : -hermIm (srep.eval z) =
      (((z.im / Complex.normSq z) : ℝ) : ℂ) • srep.A₀ +
        ∑ j, (((z.im / Complex.normSq (z + (srep.lam j : ℂ))) : ℝ) : ℂ) • srep.A_pole j := by
    have hsplit : hermIm (srep.eval z) =
        hermIm srep.A + hermIm (z⁻¹ • srep.A₀) +
          hermIm (∑ j, (z + (srep.lam j : ℂ))⁻¹ • srep.A_pole j) := by
      rw [eval_def, hermIm_add, hermIm_add]
    rw [hsplit, hA_im, zero_add, h0_im, hpole_im]
    simp only [Complex.ofReal_neg, neg_smul, neg_add_rev, neg_neg, Finset.sum_neg_distrib, add_comm]
  rw [hneg]
  refine (posSemidef_smul_real srep.A₀_posSemidef
    (div_nonneg hz.le (Complex.normSq_nonneg z))).add ?_
  refine Matrix.posSemidef_sum _ fun j _ => ?_
  exact posSemidef_smul_real (srep.A_pole_posSemidef j)
    (div_nonneg hz.le (Complex.normSq_nonneg _))

/-- Positivity on the positive semiaxis `(0, ∞)` (line 817): for `0 < x`, `srep.eval x ≥ 0`. -/
theorem posSemidef_of_pos {x : ℝ} (hx : 0 < x) :
    (srep.eval (x : ℂ)).PosSemidef := by
  dsimp only [eval]
  refine (srep.A_posSemidef.add ?_).add (Matrix.posSemidef_sum _ fun j _ => ?_)
  · have hr := posSemidef_smul_real srep.A₀_posSemidef (inv_nonneg.mpr hx.le)
    simpa only [Complex.ofReal_inv] using hr
  · have hr := posSemidef_smul_real (srep.A_pole_posSemidef j)
      (inv_nonneg.mpr (add_pos hx (srep.lam_pos j)).le)
    simpa only [Complex.ofReal_add, Complex.ofReal_inv] using hr

/-- **Bridge to `TauCeti.IsStieltjesFunction`**: for every vector `v : n → ℂ`, the scalar
quadratic form `t ↦ Re ⟨v, h(t) v⟩` is a `TauCeti.IsStieltjesFunction` on `(0, ∞)`. -/
theorem quadForm_isStieltjesFunction (v : n → ℂ) :
    TauCeti.IsStieltjesFunction
      (fun t : ℝ => (star v ⬝ᵥ (srep.eval (t : ℂ)).mulVec v).re) := by
  let cA : ℝ := (star v ⬝ᵥ srep.A.mulVec v).re
  let c₀ : ℝ := (star v ⬝ᵥ srep.A₀.mulVec v).re
  let cPole : Fin d → ℝ := fun j => (star v ⬝ᵥ (srep.A_pole j).mulVec v).re
  have hcA : 0 ≤ cA := posSemidef_quad_re_nonneg srep.A_posSemidef v
  have hc₀ : 0 ≤ c₀ := posSemidef_quad_re_nonneg srep.A₀_posSemidef v
  have hcPole : ∀ j, 0 ≤ cPole j := fun j =>
    posSemidef_quad_re_nonneg (srep.A_pole_posSemidef j) v
  have hconst : TauCeti.IsStieltjesFunction (fun _ : ℝ => cA) :=
    TauCeti.isStieltjesFunction_const hcA
  have hinv : TauCeti.IsStieltjesFunction (fun t : ℝ => c₀ * t⁻¹) :=
    TauCeti.isStieltjesFunction_inv.smul hc₀
  have hsum : TauCeti.IsStieltjesFunction
      (fun t : ℝ => ∑ j, cPole j * (srep.lam j + t)⁻¹) := by
    have hfin : ∀ s : Finset (Fin d), TauCeti.IsStieltjesFunction
        (fun t : ℝ => ∑ j ∈ s, cPole j * (srep.lam j + t)⁻¹) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using TauCeti.isStieltjesFunction_zero
      | @insert a s ha ih =>
        have ha_st : TauCeti.IsStieltjesFunction (fun t : ℝ => cPole a * (srep.lam a + t)⁻¹) :=
          (TauCeti.isStieltjesFunction_inv_const_add (srep.lam_pos a).le).smul (hcPole a)
        have hadd := ha_st.add ih
        refine hadd.congr fun t _ => ?_
        simp [Finset.sum_insert ha]
    exact hfin Finset.univ
  have htot := (hconst.add hinv).add hsum
  refine htot.congr fun t _ => ?_
  simp only [Pi.add_apply, eval, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.sum_mulVec,
    dotProduct_add, dotProduct_smul, dotProduct_sum, Complex.add_re, Complex.re_sum,
    smul_eq_mul, ← Complex.ofReal_inv, ← Complex.ofReal_add, Complex.re_ofReal_mul, cA, c₀, cPole]
  simp only [add_comm t, mul_comm (t⁻¹), mul_comm ((srep.lam _ + t)⁻¹)]

end RationalStieltjesRep

/-- Predicate asserting that `h : ℂ → Matrix n n ℂ` is a rational matrix-valued Stieltjes
function away from its finite pole set `{0} ∪ {-λ_1, …, -λ_d}`. -/
def IsRationalStieltjes {n : Type*} [Fintype n] (h : ℂ → Matrix n n ℂ) : Prop :=
  ∃ (d : ℕ) (srep : RationalStieltjesRep n d),
    ∀ z : ℂ, z ≠ 0 → z ∉ srep.poleSet → h z = srep.eval z

/-- Every `RationalStieltjesRep` produces a witness of `IsRationalStieltjes`. -/
theorem RationalStieltjesRep.isRationalStieltjes {n : Type*} [Fintype n] {d : ℕ}
    (srep : RationalStieltjesRep n d) : IsRationalStieltjes srep.eval :=
  ⟨d, srep, fun _ _ _ => rfl⟩

end RationalStieltjes

section Proposition4_1

variable {n : Type*} [Fintype n]

/-- Convert a `ClassGRep n d` into its rational Stieltjes quotient representation
`h(z) = f(z)/z = A + f(0)/z + ∑_{j=1}^d (C_j / λ_j)/(z + λ_j)` (`\eqref{Stieltjes}`). -/
noncomputable def ClassGRep.toRationalStieltjesRep {d : ℕ} (rep : ClassGRep n d) :
    RationalStieltjesRep n d where
  A := rep.A
  A₀ := rep.eval 0
  lam := rep.lam
  A_pole := fun j => ((rep.lam j : ℂ)⁻¹) • rep.C j
  A_posSemidef := rep.A_posSemidef
  A₀_posSemidef := by
    rw [rep.eval_zero]
    exact rep.at_zero_posSemidef
  lam_pos := rep.lam_pos
  lam_injective := rep.lam_injective
  A_pole_posSemidef := fun j => by
    have h := posSemidef_smul_real (rep.C_posSemidef j) (inv_nonneg.mpr (rep.lam_pos j).le)
    simpa only [Complex.ofReal_inv] using h

@[simp]
theorem ClassGRep.toRationalStieltjesRep_lam {d : ℕ} (rep : ClassGRep n d) :
    rep.toRationalStieltjesRep.lam = rep.lam :=
  rfl

/-- Identity `\eqref{Stieltjes}` (lines 807–811):
`z • (rep.toRationalStieltjesRep.eval z) = rep.eval z` for all `z ≠ 0` away from `{-λ_j}`. -/
theorem ClassGRep.smul_toRationalStieltjesRep_eval {d : ℕ} (rep : ClassGRep n d) {z : ℂ}
    (hz : z ≠ 0) (hpole : ∀ j, z + (rep.lam j : ℂ) ≠ 0) :
    z • rep.toRationalStieltjesRep.eval z = rep.eval z := by
  have hmat :
      z • rep.toRationalStieltjesRep.eval z =
        z • rep.A + (z * z⁻¹) • rep.eval 0 +
          ∑ j, (z * ((z + (rep.lam j : ℂ))⁻¹ * (rep.lam j : ℂ)⁻¹)) • rep.C j := by
    simp only [RationalStieltjesRep.eval_def, ClassGRep.toRationalStieltjesRep, smul_add,
      smul_smul, Finset.smul_sum]
  rw [hmat, mul_inv_cancel₀ hz, one_smul, rep.eval_zero, ClassGRep.eval_def]
  have hsum :
      ∑ j : Fin d, ((rep.lam j : ℂ)⁻¹) • rep.C j -
        ∑ j : Fin d, (z * ((z + (rep.lam j : ℂ))⁻¹ * (rep.lam j : ℂ)⁻¹)) • rep.C j =
        ∑ j : Fin d, ((z + (rep.lam j : ℂ))⁻¹) • rep.C j := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← sub_smul]
    congr 1
    have hl : (rep.lam j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (rep.lam_pos j).ne'
    have hzl : z + (rep.lam j : ℂ) ≠ 0 := hpole j
    calc (rep.lam j : ℂ)⁻¹ - z * ((z + (rep.lam j : ℂ))⁻¹ * (rep.lam j : ℂ)⁻¹)
        = (1 - z * (z + (rep.lam j : ℂ))⁻¹) * (rep.lam j : ℂ)⁻¹ := by ring
      _ = ((z + (rep.lam j : ℂ) - z) * (z + (rep.lam j : ℂ))⁻¹) * (rep.lam j : ℂ)⁻¹ := by
          congr 1
          rw [sub_mul, mul_inv_cancel₀ hzl]
      _ = ((rep.lam j : ℂ) * (rep.lam j : ℂ)⁻¹) * (z + (rep.lam j : ℂ))⁻¹ := by ring
      _ = (z + (rep.lam j : ℂ))⁻¹ := by rw [mul_inv_cancel₀ hl, one_mul]
  calc z • rep.A + (rep.B - ∑ j, ((rep.lam j : ℂ)⁻¹) • rep.C j) +
        ∑ j, (z * ((z + (rep.lam j : ℂ))⁻¹ * (rep.lam j : ℂ)⁻¹)) • rep.C j
      = z • rep.A + rep.B -
          (∑ j, ((rep.lam j : ℂ)⁻¹) • rep.C j -
            ∑ j, (z * ((z + (rep.lam j : ℂ))⁻¹ * (rep.lam j : ℂ)⁻¹)) • rep.C j) := by
          abel
    _ = z • rep.A + rep.B - ∑ j, ((z + (rep.lam j : ℂ))⁻¹) • rep.C j := by rw [hsum]

/-- Convert a `RationalStieltjesRep n d` into a `ClassGRep n d` via `f(z) = z h(z)`
(lines 825–828). -/
noncomputable def RationalStieltjesRep.toClassGRep {d : ℕ} (srep : RationalStieltjesRep n d) :
    ClassGRep n d where
  A := srep.A
  B := srep.A₀ + ∑ j, srep.A_pole j
  lam := srep.lam
  C := fun j => (srep.lam j : ℂ) • srep.A_pole j
  A_posSemidef := srep.A_posSemidef
  B_posSemidef :=
    srep.A₀_posSemidef.add (Matrix.posSemidef_sum _ fun j _ => srep.A_pole_posSemidef j)
  lam_pos := srep.lam_pos
  lam_injective := srep.lam_injective
  C_posSemidef := fun j => posSemidef_smul_real (srep.A_pole_posSemidef j) (srep.lam_pos j).le
  at_zero_posSemidef := by
    have hsum : ∑ j, ((srep.lam j : ℂ)⁻¹) • ((srep.lam j : ℂ) • srep.A_pole j) =
        ∑ j, srep.A_pole j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have hl : (srep.lam j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (srep.lam_pos j).ne'
      rw [smul_smul, inv_mul_cancel₀ hl, one_smul]
    rw [hsum, add_sub_cancel_right]
    exact srep.A₀_posSemidef

theorem RationalStieltjesRep.toClassGRep_eval_zero {d : ℕ} (srep : RationalStieltjesRep n d) :
    srep.toClassGRep.eval 0 = srep.A₀ := by
  rw [ClassGRep.eval_zero]
  dsimp only [toClassGRep]
  have hsum : ∑ j, ((srep.lam j : ℂ)⁻¹) • ((srep.lam j : ℂ) • srep.A_pole j) =
      ∑ j, srep.A_pole j := by
    refine Finset.sum_congr rfl fun j _ => ?_
    have hl : (srep.lam j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (srep.lam_pos j).ne'
    rw [smul_smul, inv_mul_cancel₀ hl, one_smul]
  rw [hsum, add_sub_cancel_right]

theorem RationalStieltjesRep.toClassGRep_eval_eq_smul {d : ℕ} (srep : RationalStieltjesRep n d)
    {z : ℂ} (hz : z ≠ 0) (hzpole : z ∉ srep.poleSet) :
    srep.toClassGRep.eval z = z • srep.eval z := by
  rw [ClassGRep.eval_def, RationalStieltjesRep.eval_def]
  dsimp only [toClassGRep]
  simp only [smul_add, smul_smul, Finset.smul_sum]
  have hsum :
      ∑ j : Fin d, srep.A_pole j -
        ∑ j : Fin d, ((z + (srep.lam j : ℂ))⁻¹ * (srep.lam j : ℂ)) • srep.A_pole j =
        ∑ j : Fin d, (z * (z + (srep.lam j : ℂ))⁻¹) • srep.A_pole j := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hzl : z + (srep.lam j : ℂ) ≠ 0 := fun h0 =>
      hzpole ⟨j, (eq_neg_of_add_eq_zero_left h0).symm⟩
    have hsc : (1 : ℂ) - (z + (srep.lam j : ℂ))⁻¹ * (srep.lam j : ℂ) =
        z * (z + (srep.lam j : ℂ))⁻¹ := by
      field_simp [hzl]
      ring
    calc srep.A_pole j - ((z + (srep.lam j : ℂ))⁻¹ * (srep.lam j : ℂ)) • srep.A_pole j
        = ((1 : ℂ) - (z + (srep.lam j : ℂ))⁻¹ * (srep.lam j : ℂ)) • srep.A_pole j := by
            rw [sub_smul, one_smul]
      _ = (z * (z + (srep.lam j : ℂ))⁻¹) • srep.A_pole j := by rw [hsc]
  calc z • srep.A + (srep.A₀ + ∑ j, srep.A_pole j) -
        ∑ j, ((z + (srep.lam j : ℂ))⁻¹ * (srep.lam j : ℂ)) • srep.A_pole j
      = z • srep.A + srep.A₀ +
          (∑ j, srep.A_pole j -
            ∑ j, ((z + (srep.lam j : ℂ))⁻¹ * (srep.lam j : ℂ)) • srep.A_pole j) := by
          abel
    _ = z • srep.A + (z * z⁻¹) • srep.A₀ +
          ∑ j, (z * (z + (srep.lam j : ℂ))⁻¹) • srep.A_pole j := by
          rw [hsum, mul_inv_cancel₀ hz, one_smul]

/-- **Proposition 4.1 (`RationalFunction11.tex`, lines 822–828)**:
A rational `M_n(ℂ)`-valued function `f` belongs to the class `𝒢` if and only if `h(z) = f(z)/z` is
a rational matrix-valued Stieltjes function (`f(0) = A₀ ≥ 0` and `z⁻¹ • f(z) = srep.eval z` away
from `{0}` and the poles). -/
theorem isInClassG_iff_div_z_stieltjes (f : ℂ → Matrix n n ℂ) :
    IsInClassG f ↔
      ∃ (d : ℕ) (srep : RationalStieltjesRep n d),
        f 0 = srep.A₀ ∧ ∀ z : ℂ, z ≠ 0 → z ∉ srep.poleSet → z⁻¹ • f z = srep.eval z := by
  constructor
  · rintro ⟨d, rep, hrep⟩
    refine ⟨d, rep.toRationalStieltjesRep, ?_, fun z hz0 hzpole => ?_⟩
    · exact hrep 0 (rep.not_mem_poleSet_of_nonneg le_rfl)
    · have hzpole' : z ∉ rep.poleSet := hzpole
      have hpole : ∀ j, z + (rep.lam j : ℂ) ≠ 0 := fun j h0 =>
        hzpole' ⟨j, (eq_neg_of_add_eq_zero_left h0).symm⟩
      rw [hrep z hzpole', ← rep.smul_toRationalStieltjesRep_eval hz0 hpole, smul_smul,
        inv_mul_cancel₀ hz0, one_smul]
  · rintro ⟨d, srep, hf0, hdiv⟩
    refine ⟨d, srep.toClassGRep, fun z hzpole => ?_⟩
    by_cases hz0 : z = 0
    · subst hz0
      rw [hf0, srep.toClassGRep_eval_zero]
    · have hzpole' : z ∉ srep.poleSet := hzpole
      rw [srep.toClassGRep_eval_eq_smul hz0 hzpole', ← hdiv z hz0 hzpole', smul_smul,
        mul_inv_cancel₀ hz0, one_smul]

/-- Every quadratic form `t ↦ t⁻¹ Re ⟨v, f(t) v⟩` of `f ∈ 𝒢` is a `TauCeti.IsStieltjesFunction`
on `(0, ∞)`. -/
theorem classG_quadForm_div_isStieltjesFunction {d : ℕ} (rep : ClassGRep n d) (v : n → ℂ) :
    TauCeti.IsStieltjesFunction
      (fun t : ℝ => t⁻¹ * (star v ⬝ᵥ (rep.eval (t : ℂ)).mulVec v).re) := by
  refine (rep.toRationalStieltjesRep.quadForm_isStieltjesFunction v).congr fun t ht => ?_
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hpole : ∀ j, (t : ℂ) + (rep.lam j : ℂ) ≠ 0 := by
    intro j h0
    have hre := congrArg Complex.re h0
    simp at hre
    linarith [ht.out, rep.lam_pos j]
  have h1 : rep.eval (t : ℂ) = (t : ℂ) • rep.toRationalStieltjesRep.eval (t : ℂ) :=
    (rep.smul_toRationalStieltjesRep_eval htC hpole).symm
  rw [h1, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]
  field_simp [ht.ne']

end Proposition4_1

section Corollary4_2

variable {n : Type*} [Fintype n]

/-- First Nevanlinna–Stieltjes divided-difference kernel `(M - Mᴴ) / (z - conj z)` (`line 833`). -/
noncomputable def firstKernel (M : Matrix n n ℂ) (z : ℂ) : Matrix n n ℂ :=
  (z - star z)⁻¹ • (M - Mᴴ)

/-- Second Stieltjes divided-difference kernel `(conj z · M - z · Mᴴ) / (z - conj z)`
(`line 833`). -/
noncomputable def secondKernel (M : Matrix n n ℂ) (z : ℂ) : Matrix n n ℂ :=
  (z - star z)⁻¹ • (star z • M - z • Mᴴ)

/-- Shared algebraic kernel formula for any Hermitian coefficients `A, B, C_j` and real `lam j`:
`(f(z) - f(z)ᴴ)/(z - conj z) = A + ∑_j C_j / |z + λ_j|^2`. -/
private lemma firstKernel_rational_formula {m : Type*} {d : ℕ}
    (A B : Matrix m m ℂ) (lam : Fin d → ℝ) (C : Fin d → Matrix m m ℂ)
    (hA_herm : A.IsHermitian) (hB_herm : B.IsHermitian) (hC_herm : ∀ j, (C j).IsHermitian)
    {z : ℂ} (hzim : z.im ≠ 0) :
    firstKernel (z • A + B - ∑ j, (z + (lam j : ℂ))⁻¹ • C j) z =
      A + ∑ j, (((Complex.normSq (z + (lam j : ℂ)))⁻¹ : ℝ) : ℂ) • C j := by
  let f : ℂ → Matrix m m ℂ := fun w => w • A + B - ∑ j, (w + (lam j : ℂ))⁻¹ • C j
  have hzdiff : z - star z = 2 * Complex.I * (z.im : ℂ) := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]; ring
  have hdiff_ne : z - star z ≠ 0 := by
    rw [hzdiff]
    exact mul_ne_zero (by simp [Complex.I_ne_zero]) (Complex.ofReal_ne_zero.mpr hzim)
  have hM : f z - (f z)ᴴ =
      (z - star z) • (A + ∑ j, (((Complex.normSq (z + (lam j : ℂ)))⁻¹ : ℝ) : ℂ) • C j) := by
    have hf_star : (f z)ᴴ = star z • A + B - ∑ j, (star z + (lam j : ℂ))⁻¹ • C j := by
      simp only [f, Matrix.conjTranspose_sub, Matrix.conjTranspose_add,
        Matrix.conjTranspose_smul, Matrix.conjTranspose_sum,
        star_inv₀, star_add, Complex.star_def, Complex.conj_ofReal]
      rw [hA_herm, hB_herm]
      congr 1
      exact Finset.sum_congr rfl fun j _ => by rw [hC_herm j]
    have hsum_mat :
        ∑ j : Fin d, ((star z + (lam j : ℂ))⁻¹) • C j -
          ∑ j : Fin d, ((z + (lam j : ℂ))⁻¹) • C j =
          (z - star z) •
            ∑ j : Fin d, (((Complex.normSq (z + (lam j : ℂ)))⁻¹ : ℝ) : ℂ) • C j := by
      rw [← Finset.sum_sub_distrib, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← sub_smul, smul_smul]
      congr 1
      have hnsq_ne : ((Complex.normSq (z + (lam j : ℂ)) : ℝ) : ℂ) ≠ 0 := by
        refine Complex.ofReal_ne_zero.mpr (ne_of_gt (Complex.normSq_pos.mpr ?_))
        intro h0
        have him := congrArg Complex.im h0
        simp only [Complex.add_im, Complex.ofReal_im, add_zero, Complex.zero_im] at him
        exact hzim him
      have hprod : (z + (lam j : ℂ)) * (star z + (lam j : ℂ)) =
          ((Complex.normSq (z + (lam j : ℂ)) : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [Complex.normSq, Complex.mul_re, Complex.mul_im]; ring
      have h1 : (z + (lam j : ℂ)) ≠ 0 := left_ne_zero_of_mul (hprod.symm ▸ hnsq_ne)
      have h2 : (star z + (lam j : ℂ)) ≠ 0 := right_ne_zero_of_mul (hprod.symm ▸ hnsq_ne)
      have hnum : (z + (lam j : ℂ)) - (star z + (lam j : ℂ)) = z - star z := by ring
      calc (star z + (lam j : ℂ))⁻¹ - (z + (lam j : ℂ))⁻¹
          = ((z + (lam j : ℂ)) - (star z + (lam j : ℂ))) *
              ((z + (lam j : ℂ)) * (star z + (lam j : ℂ)))⁻¹ := by
              field_simp [h1, h2]
        _ = (z - star z) * (((Complex.normSq (z + (lam j : ℂ)))⁻¹ : ℝ) : ℂ) := by
              rw [hnum, hprod, Complex.ofReal_inv]
    calc f z - (f z)ᴴ
        = (z • A + B - ∑ j, (z + (lam j : ℂ))⁻¹ • C j) -
            (star z • A + B - ∑ j, (star z + (lam j : ℂ))⁻¹ • C j) := by rw [hf_star]
      _ = (z - star z) • A +
            (∑ j, ((star z + (lam j : ℂ))⁻¹) • C j -
              ∑ j, ((z + (lam j : ℂ))⁻¹) • C j) := by
            rw [sub_smul]
            abel
      _ = (z - star z) • (A + ∑ j, (((Complex.normSq (z + (lam j : ℂ)))⁻¹ : ℝ) : ℂ) • C j) := by
            rw [hsum_mat, smul_add]
  rw [firstKernel, hM, smul_smul, inv_mul_cancel₀ hdiff_ne, one_smul]

/-- Shared algebraic kernel formula for `-secondKernel`:
`-(conj z · f(z) - z · f(z)ᴴ)/(z - conj z)` equals
`(B - ∑_j C_j / λ_j) + ∑_j (|z|^2 / (λ_j |z + λ_j|^2)) C_j`. -/
private lemma neg_secondKernel_rational_formula {m : Type*} {d : ℕ}
    (A B : Matrix m m ℂ) (lam : Fin d → ℝ) (C : Fin d → Matrix m m ℂ)
    (hA_herm : A.IsHermitian) (hB_herm : B.IsHermitian) (hC_herm : ∀ j, (C j).IsHermitian)
    (hlam_ne : ∀ j, lam j ≠ 0) {z : ℂ} (hzim : z.im ≠ 0) :
    -secondKernel (z • A + B - ∑ j, (z + (lam j : ℂ))⁻¹ • C j) z =
      (B - ∑ j, ((lam j : ℂ)⁻¹) • C j) +
        ∑ j, (((Complex.normSq z /
          (lam j * Complex.normSq (z + (lam j : ℂ)))) : ℝ) : ℂ) • C j := by
  let f : ℂ → Matrix m m ℂ := fun w => w • A + B - ∑ j, (w + (lam j : ℂ))⁻¹ • C j
  have hzdiff : z - star z = 2 * Complex.I * (z.im : ℂ) := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]; ring
  have hdiff_ne : z - star z ≠ 0 := by
    rw [hzdiff]
    exact mul_ne_zero (by simp [Complex.I_ne_zero]) (Complex.ofReal_ne_zero.mpr hzim)
  have hf_star : (f z)ᴴ = star z • A + B - ∑ j, (star z + (lam j : ℂ))⁻¹ • C j := by
    simp only [f, Matrix.conjTranspose_sub, Matrix.conjTranspose_add,
      Matrix.conjTranspose_smul, Matrix.conjTranspose_sum,
      star_inv₀, star_add, Complex.star_def, Complex.conj_ofReal]
    rw [hA_herm, hB_herm]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by rw [hC_herm j]
  have hsum_mat :
      ∑ j : Fin d, (star z * (z + (lam j : ℂ))⁻¹) • C j -
        ∑ j : Fin d, (z * (star z + (lam j : ℂ))⁻¹) • C j =
        -∑ j : Fin d, ((z - star z) *
          (((2 * z.re + lam j) / Complex.normSq (z + (lam j : ℂ)) : ℝ) : ℂ)) • C j := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← sub_smul, ← neg_smul]
    congr 1
    have hnsq_ne : ((Complex.normSq (z + (lam j : ℂ)) : ℝ) : ℂ) ≠ 0 := by
      refine Complex.ofReal_ne_zero.mpr (ne_of_gt (Complex.normSq_pos.mpr ?_))
      intro h0
      have him := congrArg Complex.im h0
      simp only [Complex.add_im, Complex.ofReal_im, add_zero, Complex.zero_im] at him
      exact hzim him
    have hprod : (z + (lam j : ℂ)) * (star z + (lam j : ℂ)) =
        ((Complex.normSq (z + (lam j : ℂ)) : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [Complex.normSq, Complex.mul_re, Complex.mul_im] ; ring
    have h1 : (z + (lam j : ℂ)) ≠ 0 := left_ne_zero_of_mul (hprod.symm ▸ hnsq_ne)
    have h2 : (star z + (lam j : ℂ)) ≠ 0 := right_ne_zero_of_mul (hprod.symm ▸ hnsq_ne)
    have hnum : star z * (star z + (lam j : ℂ)) - z * (z + (lam j : ℂ)) =
        -((z - star z) * (((2 * z.re + lam j : ℝ) : ℂ))) := by
      apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] ; ring
    calc star z * (z + (lam j : ℂ))⁻¹ - z * (star z + (lam j : ℂ))⁻¹
        = (star z * (star z + (lam j : ℂ)) - z * (z + (lam j : ℂ))) *
            ((z + (lam j : ℂ)) * (star z + (lam j : ℂ)))⁻¹ := by
            field_simp [h1, h2]
      _ = (-((z - star z) * (((2 * z.re + lam j : ℝ) : ℂ)))) *
            ((Complex.normSq (z + (lam j : ℂ)) : ℝ) : ℂ)⁻¹ := by
            rw [hnum, hprod]
      _ = -((z - star z) *
            (((2 * z.re + lam j) / Complex.normSq (z + (lam j : ℂ)) : ℝ) : ℂ)) := by
            rw [Complex.ofReal_div]
            ring
  have hM : star z • f z - z • (f z)ᴴ =
      -(z - star z) • B +
        ∑ j, ((z - star z) *
          (((2 * z.re + lam j) / Complex.normSq (z + (lam j : ℂ)) : ℝ) : ℂ)) • C j := by
    have h1 : star z • f z =
        (star z * z) • A + star z • B -
          ∑ j, (star z * (z + (lam j : ℂ))⁻¹) • C j := by
      simp only [f, smul_sub, smul_add, smul_smul, Finset.smul_sum]
    have h2 : z • (f z)ᴴ =
        (z * star z) • A + z • B -
          ∑ j, (z * (star z + (lam j : ℂ))⁻¹) • C j := by
      rw [hf_star]
      simp only [smul_sub, smul_add, smul_smul, Finset.smul_sum]
    calc star z • f z - z • (f z)ᴴ
        = ((star z * z) • A + star z • B - ∑ j, (star z * (z + (lam j : ℂ))⁻¹) • C j) -
            ((z * star z) • A + z • B - ∑ j, (z * (star z + (lam j : ℂ))⁻¹) • C j) := by
            rw [h1, h2]
      _ = -(z - star z) • B -
            (∑ j, (star z * (z + (lam j : ℂ))⁻¹) • C j -
              ∑ j, (z * (star z + (lam j : ℂ))⁻¹) • C j) := by
            rw [mul_comm (star z) z, neg_smul, sub_smul]
            abel
      _ = -(z - star z) • B +
            ∑ j, ((z - star z) *
              (((2 * z.re + lam j) / Complex.normSq (z + (lam j : ℂ)) : ℝ) : ℂ)) • C j := by
            rw [hsum_mat, sub_neg_eq_add]
  rw [secondKernel, hM, smul_add, smul_smul, Finset.smul_sum]
  have hsc1 : (z - star z)⁻¹ * -(z - star z) = -1 := by
    rw [mul_neg, inv_mul_cancel₀ hdiff_ne]
  have hsum2 : ∑ j, (z - star z)⁻¹ • ((z - star z) *
      (((2 * z.re + lam j) / Complex.normSq (z + (lam j : ℂ)) : ℝ) : ℂ)) • C j =
      ∑ j, (((2 * z.re + lam j) / Complex.normSq (z + (lam j : ℂ)) : ℝ) : ℂ) • C j := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_smul, ← mul_assoc, inv_mul_cancel₀ hdiff_ne, one_mul]
  rw [hsc1, neg_one_smul, hsum2, neg_add_rev, neg_neg]
  have hdiff_coeff : ∀ j,
      ((lam j : ℂ)⁻¹) • C j -
        (((2 * z.re + lam j) / Complex.normSq (z + (lam j : ℂ)) : ℝ) : ℂ) • C j =
      (((Complex.normSq z /
        (lam j * Complex.normSq (z + (lam j : ℂ)))) : ℝ) : ℂ) • C j := by
    intro j
    rw [← sub_smul]
    congr 1
    rw [← Complex.ofReal_inv, ← Complex.ofReal_sub]
    congr 1
    have hl : lam j ≠ 0 := hlam_ne j
    have hnsq : Complex.normSq (z + (lam j : ℂ)) ≠ 0 := by
      refine ne_of_gt (Complex.normSq_pos.mpr ?_)
      intro h0
      have him := congrArg Complex.im h0
      simp only [Complex.add_im, Complex.ofReal_im, add_zero, Complex.zero_im] at him
      exact hzim him
    field_simp [hl, hnsq]
    simp [Complex.normSq]
    ring
  calc -∑ j, (((2 * z.re + lam j) / Complex.normSq (z + (lam j : ℂ)) : ℝ) : ℂ) • C j + B
      = (B - ∑ j, ((lam j : ℂ)⁻¹) • C j) +
          (∑ j, ((lam j : ℂ)⁻¹) • C j -
            ∑ j, (((2 * z.re + lam j) / Complex.normSq (z + (lam j : ℂ)) : ℝ) : ℂ) • C j) := by
          simp only [sub_eq_add_neg]
          abel
    _ = (B - ∑ j, ((lam j : ℂ)⁻¹) • C j) +
          ∑ j, (((Complex.normSq z /
            (lam j * Complex.normSq (z + (lam j : ℂ)))) : ℝ) : ℂ) • C j := by
          rw [← Finset.sum_sub_distrib]
          congr 1
          exact Finset.sum_congr rfl fun j _ => hdiff_coeff j

/-- Exact positive-semidefinite expansion of `firstKernel (rep.eval z) z` for `z.im ≠ 0`. -/
theorem firstKernel_classGRep {d : ℕ} (rep : ClassGRep n d) {z : ℂ} (hz : z.im ≠ 0) :
    firstKernel (rep.eval z) z =
      rep.A + ∑ j, (((Complex.normSq (z + (rep.lam j : ℂ)))⁻¹ : ℝ) : ℂ) • rep.C j :=
  firstKernel_rational_formula rep.A rep.B rep.lam rep.C
    rep.A_posSemidef.isHermitian rep.B_posSemidef.isHermitian
    (fun j => (rep.C_posSemidef j).isHermitian) hz

/-- Exact positive-semidefinite expansion of `-secondKernel (rep.eval z) z` for `z.im ≠ 0`. -/
theorem neg_secondKernel_classGRep {d : ℕ} (rep : ClassGRep n d) {z : ℂ} (hz : z.im ≠ 0) :
    -secondKernel (rep.eval z) z =
      rep.eval 0 +
        ∑ j, (((Complex.normSq z /
          (rep.lam j * Complex.normSq (z + (rep.lam j : ℂ)))) : ℝ) : ℂ) • rep.C j := by
  rw [ClassGRep.eval_zero]
  exact neg_secondKernel_rational_formula rep.A rep.B rep.lam rep.C
    rep.A_posSemidef.isHermitian rep.B_posSemidef.isHermitian
    (fun j => (rep.C_posSemidef j).isHermitian) (fun j => (rep.lam_pos j).ne') hz

/-- **Corollary 4.2 (Forward Direction, `RationalFunction11.tex`, lines 832–835)**:
If `f ∈ 𝒢` is represented by `rep : ClassGRep n d`, then for every `z ≠ conj z` (`z.im ≠ 0`),
`(f(z) - f(z)ᴴ)/(z - conj z) ≥ 0` and `(conj z · f(z) - z · f(z)ᴴ)/(z - conj z) ≤ 0`. -/
theorem classG_two_kernel_pos {f : ℂ → Matrix n n ℂ} {d : ℕ} {rep : ClassGRep n d}
    (hrep : ∀ z ∉ rep.poleSet, f z = rep.eval z) {z : ℂ} (hz : z ≠ star z) :
    (firstKernel (f z) z).PosSemidef ∧ (-secondKernel (f z) z).PosSemidef := by
  have hzim : z.im ≠ 0 := by
    intro him
    apply hz
    apply Complex.ext <;> simp [him]
  have hzpole : z ∉ rep.poleSet := by
    rintro ⟨j, hj⟩
    have him := congrArg Complex.im hj
    simp at him
    exact hzim him.symm
  rw [hrep z hzpole, firstKernel_classGRep rep hzim, neg_secondKernel_classGRep rep hzim]
  refine ⟨rep.A_posSemidef.add (Matrix.posSemidef_sum _ fun j _ => ?_), ?_⟩
  · exact posSemidef_smul_real (rep.C_posSemidef j)
      (inv_nonneg.mpr (Complex.normSq_nonneg _))
  · have hf0 : (rep.eval 0).PosSemidef := by
      rw [ClassGRep.eval_zero]
      exact rep.at_zero_posSemidef
    refine hf0.add (Matrix.posSemidef_sum _ fun j _ => ?_)
    exact posSemidef_smul_real (rep.C_posSemidef j)
      (div_nonneg (Complex.normSq_nonneg z)
        (mul_nonneg (rep.lam_pos j).le (Complex.normSq_nonneg _)))

private lemma tendsto_sum_zero_of_forall {ι α : Type*} {l : Filter α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 0)) :
    Tendsto (fun x => ∑ i ∈ s, f i x) l (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using
      (tendsto_const_nhds : Tendsto (fun _ : α => (0 : ℝ)) l (𝓝 0))
  | @insert a s ha ih =>
    have hadd : Tendsto (fun x => f a x + ∑ i ∈ s, f i x) l (𝓝 (0 + 0)) :=
      (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
    rw [add_zero] at hadd
    refine hadd.congr fun x => ?_
    simp only [Finset.sum_insert ha]

private lemma hermitian_quad_im_eq_zero {M : Matrix n n ℂ} (hM : M.IsHermitian) (v : n → ℂ) :
    (star v ⬝ᵥ M.mulVec v).im = 0 := by
  have heq : star (star v ⬝ᵥ M.mulVec v) = star v ⬝ᵥ M.mulVec v := by
    calc star (star v ⬝ᵥ M.mulVec v)
        = (star (M.mulVec v)) ⬝ᵥ star (star v) := by
            simp only [dotProduct, star_sum, star_mul', Pi.star_apply, mul_comm]
      _ = (star v ᵥ* Mᴴ) ⬝ᵥ v := by rw [Matrix.star_mulVec, star_star]
      _ = star v ⬝ᵥ (Mᴴ *ᵥ v) := (Matrix.dotProduct_mulVec _ _ _).symm
      _ = star v ⬝ᵥ (M *ᵥ v) := by rw [hM]
  have him := congrArg Complex.im heq
  simp at him
  linarith

private lemma eventually_pos_nhdsWithin_Ioi :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε :=
  self_mem_nhdsWithin

/-- **Corollary 4.2 (Converse Direction for Rational Functions with Negative Real Poles)**:
If a rational function `f(z) = A z + B - ∑_{j=1}^d C_j / (z + λ_j)` with Hermitian coefficients
`A, B, C_j` and distinct poles `-λ_j < 0` satisfies `(f(z) - f(z)ᴴ)/(z - conj z) ≥ 0` and
`-(conj z · f(z) - z · f(z)ᴴ)/(z - conj z) ≥ 0` for all `z ≠ conj z`, then `f ∈ 𝒢`. -/
theorem isInClassG_of_rational_two_kernel_pos {d : ℕ}
    (A B : Matrix n n ℂ) (lam : Fin d → ℝ) (C : Fin d → Matrix n n ℂ)
    (hA_herm : A.IsHermitian) (hB_herm : B.IsHermitian) (hC_herm : ∀ j, (C j).IsHermitian)
    (hlam_pos : ∀ j, 0 < lam j) (hlam_inj : Function.Injective lam)
    (hk1 : ∀ z : ℂ, z ≠ star z →
      (firstKernel (z • A + B - ∑ j, (z + (lam j : ℂ))⁻¹ • C j) z).PosSemidef)
    (hk2 : ∀ z : ℂ, z ≠ star z →
      (-secondKernel (z • A + B - ∑ j, (z + (lam j : ℂ))⁻¹ • C j) z).PosSemidef) :
    IsInClassG (fun z => z • A + B - ∑ j, (z + (lam j : ℂ))⁻¹ • C j) := by
  -- Step 1: `A.PosSemidef` by letting `y → +∞` along `z = i y`.
  have hA_pos : A.PosSemidef := by
    refine posSemidef_of_isHermitian_of_forall_dotProduct hA_herm fun v => ?_
    let qA : ℝ := (star v ⬝ᵥ A.mulVec v).re
    let qC : Fin d → ℝ := fun j => (star v ⬝ᵥ (C j).mulVec v).re
    have hq_nonneg : ∀ y : ℝ, y ≠ 0 →
        0 ≤ qA + ∑ j, (Complex.normSq ((y : ℂ) * Complex.I + (lam j : ℂ)))⁻¹ * qC j := by
      intro y hy
      have hzim : ((y : ℂ) * Complex.I).im ≠ 0 := by simp [hy]
      have hzne : ((y : ℂ) * Complex.I) ≠ star ((y : ℂ) * Complex.I) := by
        intro h0
        have him := congrArg Complex.im h0
        simp at him
        have hy0 : y = 0 := by linarith
        exact hy hy0
      have hk := posSemidef_quad_re_nonneg (hk1 _ hzne) v
      rw [firstKernel_rational_formula A B lam C hA_herm hB_herm hC_herm hzim] at hk
      simp only [Matrix.add_mulVec, Matrix.sum_mulVec, Matrix.smul_mulVec,
        dotProduct_add, dotProduct_sum, dotProduct_smul, Complex.add_re, Complex.re_sum,
        smul_eq_mul, Complex.re_ofReal_mul] at hk
      exact hk
    have htend : Tendsto (fun y : ℝ =>
        qA + ∑ j, (Complex.normSq ((y : ℂ) * Complex.I + (lam j : ℂ)))⁻¹ * qC j)
        atTop (𝓝 qA) := by
      have hsum0 : Tendsto (fun y : ℝ =>
          ∑ j, (Complex.normSq ((y : ℂ) * Complex.I + (lam j : ℂ)))⁻¹ * qC j)
          atTop (𝓝 0) := by
        refine tendsto_sum_zero_of_forall Finset.univ _ fun j _ => ?_
        have hnsq : ∀ y : ℝ,
            Complex.normSq ((y : ℂ) * Complex.I + (lam j : ℂ)) = (lam j) ^ 2 + y ^ 2 := by
          intro y; simp [Complex.normSq, sq]
        simp_rw [hnsq]
        have hinv0 : Tendsto (fun y : ℝ => ((lam j) ^ 2 + y ^ 2)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp
            (tendsto_atTop_add_const_left atTop ((lam j) ^ 2) (tendsto_pow_atTop (by norm_num)))
        simpa using hinv0.mul_const (qC j)
      simpa using tendsto_const_nhds.add hsum0
    have hge : (0 : ℝ) ≤ qA :=
      ge_of_tendsto htend ((eventually_gt_atTop (0 : ℝ)).mono fun y hy => hq_nonneg y hy.ne')
    exact Complex.nonneg_iff.mpr ⟨hge, (hermitian_quad_im_eq_zero hA_herm v).symm⟩
  -- Step 2: `(C j).PosSemidef` by letting `ε → 0⁺` along `z = -λ_j + i ε`.
  have hC_pos : ∀ j, (C j).PosSemidef := by
    intro j
    refine posSemidef_of_isHermitian_of_forall_dotProduct (hC_herm j) fun v => ?_
    let qA : ℝ := (star v ⬝ᵥ A.mulVec v).re
    let qC : Fin d → ℝ := fun i => (star v ⬝ᵥ (C i).mulVec v).re
    let z_eps : ℝ → ℂ := fun ε => -(lam j : ℂ) + (ε : ℂ) * Complex.I
    have hq_nonneg : ∀ ε : ℝ, 0 < ε →
        0 ≤ ε ^ 2 * (qA + ∑ i, (Complex.normSq (z_eps ε + (lam i : ℂ)))⁻¹ * qC i) := by
      intro ε hε
      have hzim : (z_eps ε).im ≠ 0 := by simp [z_eps, hε.ne']
      have hzne : z_eps ε ≠ star (z_eps ε) := by
        intro h0
        have him := congrArg Complex.im h0
        simp [z_eps] at him
        have hε0 : ε = 0 := by linarith
        exact hε.ne' hε0
      have hk := posSemidef_quad_re_nonneg (hk1 _ hzne) v
      rw [firstKernel_rational_formula A B lam C hA_herm hB_herm hC_herm hzim] at hk
      simp only [Matrix.add_mulVec, Matrix.sum_mulVec, Matrix.smul_mulVec,
        dotProduct_add, dotProduct_sum, dotProduct_smul, Complex.add_re, Complex.re_sum,
        smul_eq_mul, Complex.re_ofReal_mul] at hk
      exact mul_nonneg (sq_nonneg ε) hk
    have hsq0 : Tendsto (fun ε : ℝ => ε ^ 2) (𝓝[>] 0) (𝓝 0) := by
      have h0 : Tendsto (fun ε : ℝ => ε ^ 2) (𝓝[>] 0) (𝓝 ((0 : ℝ) ^ 2)) :=
        ((continuous_pow 2).continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      simpa using h0
    have htend : Tendsto (fun ε : ℝ =>
        ε ^ 2 * (qA + ∑ i, (Complex.normSq (z_eps ε + (lam i : ℂ)))⁻¹ * qC i))
        (𝓝[>] 0) (𝓝 (qC j)) := by
      have hA0 : Tendsto (fun ε : ℝ => ε ^ 2 * qA) (𝓝[>] 0) (𝓝 0) := by
        simpa using hsq0.mul_const qA
      have hsum_erase : Tendsto (fun ε : ℝ =>
          ∑ i ∈ Finset.univ.erase j,
            ε ^ 2 * ((Complex.normSq (z_eps ε + (lam i : ℂ)))⁻¹ * qC i))
          (𝓝[>] 0) (𝓝 0) := by
        refine tendsto_sum_zero_of_forall (Finset.univ.erase j) _ fun i hi => ?_
        have hij : i ≠ j := (Finset.mem_erase.mp hi).1
        have hdiff_pos : 0 < (lam i - lam j) ^ 2 :=
          sq_pos_of_ne_zero (sub_ne_zero.mpr fun h => hij (hlam_inj h))
        have hnsq : ∀ ε : ℝ,
            Complex.normSq (z_eps ε + (lam i : ℂ)) = (lam i - lam j) ^ 2 + ε ^ 2 := by
          intro ε; simp [z_eps, Complex.normSq, sq]; ring
        simp_rw [hnsq]
        have hden : Tendsto (fun ε : ℝ => ((lam i - lam j) ^ 2 + ε ^ 2)⁻¹ * qC i)
            (𝓝[>] 0) (𝓝 (((lam i - lam j) ^ 2 + 0)⁻¹ * qC i)) := by
          refine ((Tendsto.inv₀ ?_ (by positivity)).mul_const (qC i))
          exact tendsto_const_nhds.add hsq0
        simpa using hsq0.mul hden
      have hdiag : Tendsto (fun ε : ℝ =>
          ε ^ 2 * ((Complex.normSq (z_eps ε + (lam j : ℂ)))⁻¹ * qC j))
          (𝓝[>] 0) (𝓝 (qC j)) := by
        have hnsq : ∀ ε : ℝ, Complex.normSq (z_eps ε + (lam j : ℂ)) = ε ^ 2 := by
          intro ε; simp [z_eps, Complex.normSq, sq]
        simp_rw [hnsq]
        refine tendsto_const_nhds.congr'
          (eventually_pos_nhdsWithin_Ioi.mono fun ε hε => ?_)
        have hε2 : ε ^ 2 ≠ 0 := pow_ne_zero 2 hε.ne'
        field_simp [hε2]
      have htot := hA0.add (hdiag.add hsum_erase)
      simp only [zero_add, add_zero] at htot
      refine htot.congr fun ε => ?_
      rw [mul_add, Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ j), add_assoc]
    have hge : (0 : ℝ) ≤ qC j :=
      ge_of_tendsto htend (eventually_pos_nhdsWithin_Ioi.mono fun ε hε => hq_nonneg ε hε)
    exact Complex.nonneg_iff.mpr ⟨hge, (hermitian_quad_im_eq_zero (hC_herm j) v).symm⟩
  -- Step 3: `(B - ∑ j, ((lam j : ℂ)⁻¹) • C j).PosSemidef` by letting `ε → 0⁺` along `z = i ε`.
  have hf0_pos : (B - ∑ j, ((lam j : ℂ)⁻¹) • C j).PosSemidef := by
    have hf0_herm : (B - ∑ j, ((lam j : ℂ)⁻¹) • C j).IsHermitian := by
      ext a b
      simp [Matrix.conjTranspose_apply, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply,
        Matrix.IsHermitian.apply hB_herm, Matrix.IsHermitian.apply (hC_herm _)]
    refine posSemidef_of_isHermitian_of_forall_dotProduct hf0_herm fun v => ?_
    let q0 : ℝ := (star v ⬝ᵥ (B - ∑ j, ((lam j : ℂ)⁻¹) • C j).mulVec v).re
    let qC : Fin d → ℝ := fun j => (star v ⬝ᵥ (C j).mulVec v).re
    have hq_nonneg : ∀ ε : ℝ, 0 < ε →
        0 ≤ q0 + ∑ j, (Complex.normSq ((ε : ℂ) * Complex.I) /
          (lam j * Complex.normSq ((ε : ℂ) * Complex.I + (lam j : ℂ)))) * qC j := by
      intro ε hε
      have hzim : ((ε : ℂ) * Complex.I).im ≠ 0 := by simp [hε.ne']
      have hzne : ((ε : ℂ) * Complex.I) ≠ star ((ε : ℂ) * Complex.I) := by
        intro h0
        have him := congrArg Complex.im h0
        simp at him
        have hε0 : ε = 0 := by linarith
        exact hε.ne' hε0
      have hk := posSemidef_quad_re_nonneg (hk2 _ hzne) v
      rw [neg_secondKernel_rational_formula A B lam C hA_herm hB_herm hC_herm
        (fun j => (hlam_pos j).ne') hzim] at hk
      simp only [Matrix.add_mulVec, Matrix.sum_mulVec, Matrix.smul_mulVec,
        dotProduct_add, dotProduct_sum, dotProduct_smul, Complex.add_re, Complex.re_sum,
        smul_eq_mul, Complex.re_ofReal_mul] at hk
      exact hk
    have hsq0 : Tendsto (fun ε : ℝ => ε ^ 2) (𝓝[>] 0) (𝓝 0) := by
      have h0 : Tendsto (fun ε : ℝ => ε ^ 2) (𝓝[>] 0) (𝓝 ((0 : ℝ) ^ 2)) :=
        ((continuous_pow 2).continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      simpa using h0
    have htend : Tendsto (fun ε : ℝ =>
        q0 + ∑ j, (Complex.normSq ((ε : ℂ) * Complex.I) /
          (lam j * Complex.normSq ((ε : ℂ) * Complex.I + (lam j : ℂ)))) * qC j)
        (𝓝[>] 0) (𝓝 q0) := by
      have hsum0 : Tendsto (fun ε : ℝ =>
          ∑ j, (Complex.normSq ((ε : ℂ) * Complex.I) /
            (lam j * Complex.normSq ((ε : ℂ) * Complex.I + (lam j : ℂ)))) * qC j)
          (𝓝[>] 0) (𝓝 0) := by
        refine tendsto_sum_zero_of_forall Finset.univ _ fun j _ => ?_
        have hnsq1 : ∀ ε : ℝ, Complex.normSq ((ε : ℂ) * Complex.I) = ε ^ 2 := by
          intro ε; simp [Complex.normSq, sq]
        have hnsq2 : ∀ ε : ℝ,
            Complex.normSq ((ε : ℂ) * Complex.I + (lam j : ℂ)) = (lam j) ^ 2 + ε ^ 2 := by
          intro ε; simp [Complex.normSq, sq]
        simp_rw [hnsq1, hnsq2]
        have hlpos := hlam_pos j
        have hdiv0 : Tendsto (fun ε : ℝ => ε ^ 2 / (lam j * ((lam j) ^ 2 + ε ^ 2)))
            (𝓝[>] 0) (𝓝 (0 / (lam j * ((lam j) ^ 2 + 0)))) := by
          refine hsq0.div ?_ (by positivity)
          exact tendsto_const_nhds.mul (tendsto_const_nhds.add hsq0)
        simpa using hdiv0.mul_const (qC j)
      simpa using tendsto_const_nhds.add hsum0
    have hge : (0 : ℝ) ≤ q0 :=
      ge_of_tendsto htend (eventually_pos_nhdsWithin_Ioi.mono fun ε hε => hq_nonneg ε hε)
    exact Complex.nonneg_iff.mpr ⟨hge, (hermitian_quad_im_eq_zero hf0_herm v).symm⟩
  -- Step 4: `B.PosSemidef` follows from `B = (B - ∑ C_j / λ_j) + ∑ C_j / λ_j`.
  have hB_pos : B.PosSemidef := by
    have hBeq : B = (B - ∑ j, ((lam j : ℂ)⁻¹) • C j) + ∑ j, ((lam j : ℂ)⁻¹) • C j := by abel
    rw [hBeq]
    refine hf0_pos.add (Matrix.posSemidef_sum _ fun j _ => ?_)
    have h := posSemidef_smul_real (hC_pos j) (inv_nonneg.mpr (hlam_pos j).le)
    simpa only [Complex.ofReal_inv] using h
  refine ⟨d, {
    A := A
    B := B
    lam := lam
    C := C
    A_posSemidef := hA_pos
    B_posSemidef := hB_pos
    lam_pos := hlam_pos
    lam_injective := hlam_inj
    C_posSemidef := hC_pos
    at_zero_posSemidef := hf0_pos }, fun _ _ => rfl⟩

end Corollary4_2

section Corollary4_3AndErratum

variable {n : Type*} [Fintype n]

/-- Total mass `Σ([0, ∞)) = Σ({0}) + ∑_{j=1}^d C_j / λ_j = B` of the positive matrix-valued
representing measure `dΣ` (`RationalFunction11.tex`, lines 842–845). -/
noncomputable def ClassGRep.sigmaMassTotal {d : ℕ} (rep : ClassGRep n d) : Matrix n n ℂ :=
  rep.eval 0 + ∑ j, ((rep.lam j : ℂ)⁻¹) • rep.C j

/-- Point mass `Σ({0}) = f(0)` at `t = 0` (`RationalFunction11.tex`, line 845). -/
noncomputable def ClassGRep.sigmaAtomZero {d : ℕ} (rep : ClassGRep n d) : Matrix n n ℂ :=
  rep.eval 0

lemma ClassGRep.sigmaMassTotal_eq_B {d : ℕ} (rep : ClassGRep n d) :
    rep.sigmaMassTotal = rep.B := by
  simp only [sigmaMassTotal, ClassGRep.eval_zero, sub_add_cancel]

/-- **Corollary 4.3 (`\ref{pointmass}`, `RationalFunction11.tex`, lines 841–843)**:
Extracting the point mass at `t = 0` yields
`f(z) = A z + Σ([0, ∞)) - ∫_{(0, ∞)} (t + z)⁻¹ dΣ₁(t)`
with `dΣ₁(t) = t dΣ(t)` (discrete atoms `C_j = λ_j (C_j / λ_j)` at `t = λ_j > 0`,
with no atom at `0`). -/
theorem ClassGRep.pointMass_decomposition {d : ℕ} (rep : ClassGRep n d) (z : ℂ) :
    rep.eval z =
      z • rep.A + rep.sigmaMassTotal - ∑ j, (z + (rep.lam j : ℂ))⁻¹ • rep.C j := by
  rw [rep.sigmaMassTotal_eq_B, ClassGRep.eval_def]

/-- **Corollary 4.3 (Repaired Zero-Value Identity, `RationalFunction11.tex`, line 845)**:
Evaluating `\eqref{pointmass}` at `z = 0` gives
`f(0) = Σ({0}) = Σ([0, ∞)) - ∫_{(0, ∞)} t⁻¹ dΣ₁(t)` (`= Σ([0, ∞)) - ∑_{j=1}^d C_j / λ_j`). -/
theorem ClassGRep.eval_zero_eq_pointMass_zero {d : ℕ} (rep : ClassGRep n d) :
    rep.eval 0 = rep.sigmaAtomZero ∧
      rep.eval 0 = rep.sigmaMassTotal - ∑ j, ((rep.lam j : ℂ)⁻¹) • rep.C j := by
  refine ⟨rfl, ?_⟩
  simp only [sigmaMassTotal, add_sub_cancel_right]

/-- **Counterexample to the printed expression `Σ([0, ∞)) - Σ₁([0, ∞))` at
`RationalFunction11.tex:845`**: for `n = Fin 1`, `d = 1`, `A = 1`, `B = 1`, `λ₁ = 2`, `C₁ = 1`,
we have `f ∈ 𝒢`, `f(0) = Σ({0}) = 1/2`, `Σ([0, ∞)) = 1`, and `Σ₁([0, ∞)) = ∑_{j=1}^d C_j = 1`,
so `Σ([0, ∞)) - Σ₁([0, ∞)) = 0 ≠ 1/2 = f(0)`. -/
theorem erratum_pointmass_printed_formula_false :
    ∃ (rep : ClassGRep (Fin 1) 1),
      IsInClassG rep.eval ∧
      rep.eval 0 0 0 = (2 : ℂ)⁻¹ ∧
      rep.sigmaMassTotal 0 0 = 1 ∧
      (∑ j, rep.C j) 0 0 = 1 ∧
      rep.eval 0 0 0 ≠ rep.sigmaMassTotal 0 0 - (∑ j, rep.C j) 0 0 := by
  let rep : ClassGRep (Fin 1) 1 :=
    { A := 1
      B := 1
      lam := fun _ => 2
      C := fun _ => 1
      A_posSemidef := Matrix.PosSemidef.one
      B_posSemidef := Matrix.PosSemidef.one
      lam_pos := fun _ => by norm_num
      lam_injective := fun i j _ => Subsingleton.elim i j
      C_posSemidef := fun _ => Matrix.PosSemidef.one
      at_zero_posSemidef := by
        refine posSemidef_of_isHermitian_of_forall_dotProduct ?_ fun x => ?_
        · ext i j; fin_cases i; fin_cases j; simp [Matrix.conjTranspose_apply]
        · simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, dotProduct,
            Matrix.mulVec, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
            ↓reduceIte]
          rw [Complex.nonneg_iff]
          refine ⟨?_, ?_⟩
          · simp [Complex.mul_re, Complex.sub_re, Complex.conj_re, Complex.conj_im]
            linarith [sq_nonneg (x 0).re, sq_nonneg (x 0).im]
          · simp [Complex.mul_im, Complex.sub_im, Complex.conj_re, Complex.conj_im]
            ring }
  refine ⟨rep, ⟨1, rep, fun _ _ => rfl⟩, ?_, ?_, ?_, ?_⟩
  · simp [rep, ClassGRep.eval_zero]
    norm_num
  · simp [rep, ClassGRep.sigmaMassTotal_eq_B]
  · simp [rep]
  · simp [rep, ClassGRep.eval_zero, ClassGRep.sigmaMassTotal_eq_B]
    norm_num

end Corollary4_3AndErratum

section Section2LaminateRealization

private lemma psd1_im0 {M : Matrix (Fin 1) (Fin 1) ℂ} (hM : M.PosSemidef) : (M 0 0).im = 0 := by
  have him := congrArg Complex.im (by simpa using Matrix.IsHermitian.apply hM.isHermitian 0 0)
  simp only [Complex.conj_im] at him; linarith

private lemma psd1_re_nn {M : Matrix (Fin 1) (Fin 1) ℂ} (hM : M.PosSemidef) : 0 ≤ (M 0 0).re :=
  (Complex.nonneg_iff.mp (hM.diag_nonneg (i := 0))).1

/-- **Section 2 Two-Step Simple-Laminate Realization (`RationalFunction11.tex`, lines 602–605,
Figure 2)**: every normalized scalar function `f ∈ 𝒢` (`f(1) = 1`) is realized as the parallel
effective conductivity `laminateParallelConductivity Finset.univ a q z 1` of a two-step simple
laminate with `d + 2` layers, volume fractions `a α ≥ 0` summing to `1`, and proportions
`q α ∈ [0, 1]`. -/
theorem exists_laminateParallelConductivity_of_scalar_classG
    {d : ℕ} (rep : ClassGRep (Fin 1) d) (h1 : rep.eval 1 0 0 = 1) :
    ∃ (a q : Fin (d + 2) → ℝ), (∀ α, 0 ≤ a α) ∧ (∑ α, a α = 1) ∧ (∀ α, 0 ≤ q α ∧ q α ≤ 1) ∧
      ∀ z : ℂ, z ≠ 0 → z ∉ rep.poleSet →
        rep.eval z 0 0 = laminateParallelConductivity Finset.univ a q z 1 := by
  let a : Fin (d + 2) → ℝ := Fin.cons (rep.A 0 0).re (Fin.cons (rep.eval 0 0 0).re
    (fun j : Fin d => (rep.C j 0 0).re / (rep.lam j * (1 + rep.lam j))))
  let q : Fin (d + 2) → ℝ := Fin.cons 1 (Fin.cons 0 (fun j : Fin d => rep.lam j / (1 + rep.lam j)))
  have hA_im := psd1_im0 rep.A_posSemidef
  have h0_pos : (rep.eval 0).PosSemidef := by rw [ClassGRep.eval_zero]; exact rep.at_zero_posSemidef
  have h0_im := psd1_im0 h0_pos
  have hC_im : ∀ j, (rep.C j 0 0).im = 0 := fun j => psd1_im0 (rep.C_posSemidef j)
  have hlam_def : ∀ (s : Finset (Fin (d + 2))) (a' q' : Fin (d + 2) → ℝ) (z w : ℂ),
      laminateParallelConductivity s a' q' z w =
        ∑ α ∈ s, (a' α : ℂ) * simpleLaminatePerpConductivity (q' α) z w := fun _ _ _ _ _ => rfl
  have hperp_def : ∀ (q' z w : ℂ),
      simpleLaminatePerpConductivity q' z w = (q' / z + (1 - q') / w)⁻¹ := fun _ _ _ => rfl
  have ha_nonneg : ∀ α, 0 ≤ a α := by
    rw [Fin.forall_fin_succ, Fin.forall_fin_succ]
    exact ⟨psd1_re_nn rep.A_posSemidef, psd1_re_nn h0_pos, fun j => div_nonneg
      (psd1_re_nn (rep.C_posSemidef j))
      (mul_nonneg (rep.lam_pos j).le (by linarith [rep.lam_pos j]))⟩
  have hq_mem : ∀ α, 0 ≤ q α ∧ q α ≤ 1 := by
    rw [Fin.forall_fin_succ, Fin.forall_fin_succ]
    refine ⟨⟨zero_le_one, le_rfl⟩, ⟨le_rfl, zero_le_one⟩, fun j => ?_⟩
    have hl := rep.lam_pos j
    exact ⟨div_nonneg hl.le (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩
  have heval_eq : ∀ z : ℂ, z ≠ 0 → z ∉ rep.poleSet →
      rep.eval z 0 0 = laminateParallelConductivity Finset.univ a q z 1 := by
    intro z hz0 hzpole
    have hpole : ∀ j, z + (rep.lam j : ℂ) ≠ 0 :=
      fun j h0 => hzpole ⟨j, (eq_neg_of_add_eq_zero_left h0).symm⟩
    have hsm := congrFun (congrFun (rep.smul_toRationalStieltjesRep_eval hz0 hpole) 0) 0
    have htoR_A : rep.toRationalStieltjesRep.A = rep.A := rfl
    have htoR_A₀ : rep.toRationalStieltjesRep.A₀ = rep.eval 0 := rfl
    have htoR_Ap : ∀ j, rep.toRationalStieltjesRep.A_pole j =
        ((rep.lam j : ℝ)⁻¹ : ℂ) • rep.C j := fun _ => rfl
    rw [RationalStieltjesRep.eval_def, rep.toRationalStieltjesRep_lam, htoR_A, htoR_A₀] at hsm
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.sum_apply, htoR_Ap] at hsm
    rw [← hsm, hlam_def, Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, a, q]
    have hp1 : simpleLaminatePerpConductivity (1 : ℝ) z 1 = z := by rw [hperp_def]; simp
    have hp0 : simpleLaminatePerpConductivity (0 : ℝ) z 1 = 1 := by rw [hperp_def]; simp
    have hA_eq : ((rep.A 0 0).re : ℂ) = rep.A 0 0 := Complex.ext rfl (by simp [hA_im])
    have h0_eq : ((rep.eval 0 0 0).re : ℂ) = rep.eval 0 0 0 := Complex.ext rfl (by simp [h0_im])
    rw [hp1, hp0, hA_eq, h0_eq, mul_add, mul_add, ← mul_assoc, mul_inv_cancel₀ hz0, one_mul,
      Finset.mul_sum, add_assoc, mul_one, mul_comm (rep.A 0 0) z]
    refine congrArg (z * rep.A 0 0 + ·) (congrArg (rep.eval 0 0 0 + ·)
      (Finset.sum_congr rfl fun j _ => ?_))
    have hl_ne := Complex.ofReal_ne_zero.mpr (rep.lam_pos j).ne'
    have h1l_ne : (1 + (rep.lam j : ℂ)) ≠ 0 := by
      exact_mod_cast (by linarith [rep.lam_pos j] : 1 + rep.lam j ≠ 0)
    have hzl := hpole j
    have hC_eq : ((rep.C j 0 0).re : ℂ) = rep.C j 0 0 := Complex.ext rfl (by simp [hC_im j])
    have hpj : simpleLaminatePerpConductivity ((rep.lam j / (1 + rep.lam j) : ℝ) : ℂ) z 1 =
        (1 + (rep.lam j : ℂ)) * z / (z + (rep.lam j : ℂ)) := by
      rw [hperp_def, div_one]; have hsc : ((rep.lam j / (1 + rep.lam j) : ℝ) : ℂ) / z +
          (1 - ((rep.lam j / (1 + rep.lam j) : ℝ) : ℂ)) =
          (z + (rep.lam j : ℂ)) / ((1 + (rep.lam j : ℂ)) * z) := by
        push_cast; field_simp [hz0, h1l_ne]; ring
      rw [hsc, inv_div]
    rw [hpj]; push_cast; rw [hC_eq]; field_simp [hz0, hl_ne, h1l_ne, hzl]
  have ha_sum : ∑ α, a α = 1 := by
    have hlam1 := heval_eq 1 one_ne_zero (rep.not_mem_poleSet_of_nonneg zero_le_one)
    rw [h1] at hlam1
    have hsumC : laminateParallelConductivity Finset.univ a q 1 1 = ∑ α, (a α : ℂ) := by
      rw [hlam_def]; exact Finset.sum_congr rfl fun α _ => by
        rw [hperp_def, show (q α : ℂ) / 1 + (1 - (q α : ℂ)) / 1 = 1 by ring, inv_one, mul_one]
    rw [hsumC, ← Complex.ofReal_sum] at hlam1; simpa using (congrArg Complex.re hlam1).symm
  exact ⟨a, q, ha_nonneg, ha_sum, hq_mem, heval_eq⟩

end Section2LaminateRealization

end Papers.arxiv_2206_02926
