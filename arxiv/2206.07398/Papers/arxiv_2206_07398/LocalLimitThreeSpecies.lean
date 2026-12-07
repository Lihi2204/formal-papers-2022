module

/- Source paper attribution (adapted work):
   Adapted from: Valeria Giunta, Thomas Hillen, Mark A. Lewis, and Jonathan R. Potts,
   "Detecting minimum energy states and multi-stability in nonlocal advection-diffusion
   models for interacting species", arXiv:2206.07398 (v2),
   https://arxiv.org/abs/2206.07398. Copyright (c) 2022 Valeria Giunta, Thomas Hillen,
   Mark A. Lewis, and Jonathan R. Potts; licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (CC BY 4.0 Section 5). Modifications: AI-generated Lean 4 formalization adapted from
   the source preprint; no endorsement by the original authors is implied.
   See README.md.
-/

public import PaperLib.RingTheory.Groebner.ZeroDimensional
public import Papers.arxiv_2206_07398.LocalLimitSteadyStates

import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FinCases

/-!
# Steady States in the Local Limit: Three-Species Gröbner Analysis

Formalization of Section 5.3 (`N = 3`, `ems_giuntaetal.tex` lines 1114–1304), covering
Section 5.3.1 Example 1 (lines 1118–1190) and Section 5.3.2 Example 2 (lines 1192–1302) of
Giunta, Hillen, Lewis, and Potts (`arXiv:2206.07398v2`) under standard Lean axioms.

## Main declarations

- **Section 5.3.1 Example 1**: `example1Diff`, `example1Gamma`, `example1MatrixA1`, `example1Poly1`,
  `example1Poly1_eq`, `example1MatrixA2`, `example1Poly2`, `example1Poly2_eq`, `example1MatrixA3`,
  `example1Poly3`, `example1Polys`, `hasPurePowerLeading_example1Polys`,
  `finite_example1Polys_zeros`, `const_of_localSteadyStateMatrix_mulVec_deriv_eq_zero_example1`.
- **Section 5.3.2 Example 2**: `example2Diff`, `example2Gamma`, `example2MatrixA1`, `example2Poly1`,
  `example2Poly1_eq`, `example2MatrixA2`, `example2Poly2`, `example2Poly2_eq`, `example2MatrixA3`,
  `example2Poly3`, `example2MatrixA22`, `example2Poly22`, `example2Poly22_eq`, `example2MatrixA32`,
  `example2Poly32`, `example2Polys3`, `example2Polys5`, `aeval_half_half_example2Polys3`,
  `infinite_example2Polys3_zeros`, `not_hasPurePowerLeading_example2Polys3`,
  `hasPurePowerLeading_example2Polys5`, `finite_example2Polys5_zeros`,
  `const_of_localSteadyStateMatrix_mulVec_deriv_eq_zero_example2`.

## Source correspondence

- `ems_giuntaetal.tex` (`arXiv:2206.07398v2`):
  Section 5.3 (lines 1114–1304: Example 1 matrices and determinant system on lines 1123–1183, and
  Example 2 matrices and determinant systems on lines 1199–1300).

## Formalization Notes

Minor intermediate display-formula typographical slips in `arXiv:2206.07398v2` (the Gröbner basis
leading monomials on lines 1189 and 1301 match the exact matrix determinants formalized here): in
Section 5.3.1 (`ems_giuntaetal.tex` line 1167), $B_3 = \partial_{u_3}(\det A_2^{(3)})$ omits
$+8 u_2$ and prints $16 u_1^2$ for $16 u_1^2 u_2$; in Section 5.3.2 (`ems_giuntaetal.tex` lines
1276 and 1287), $+16 u_1^2 u_3^2$ is printed with a minus sign in $\det \tilde{A}_2^{(3)}$ and
$B_{22}$ prints $-2 u_2$ for $-2 u_1$.
-/

public section

noncomputable section

namespace Papers.arxiv_2206_07398

open MvPolynomial MonomialOrder
open scoped BigOperators Matrix

/-! ### 1. Bivariate Resultant and Rational Specialization Elimination Infrastructure -/

section EliminationHelpers

private abbrev BivarPoly := Polynomial (Polynomial ℚ)
private abbrev Xq : Polynomial ℚ := Polynomial.X
private def A : BivarPoly := Polynomial.C Polynomial.X
private def B : BivarPoly := Polynomial.X
private def bivarToMv (i j : Fin 3) : BivarPoly →+* MvPolynomial (Fin 3) ℚ :=
  Polynomial.eval₂RingHom (Polynomial.aeval (MvPolynomial.X i)).toRingHom (MvPolynomial.X j)

@[simp] private lemma bivarToMv_A (i j : Fin 3) : bivarToMv i j A = MvPolynomial.X i := by
  simp [bivarToMv, A]
@[simp] private lemma bivarToMv_B (i j : Fin 3) : bivarToMv i j B = MvPolynomial.X j := by
  simp [bivarToMv, B]
@[simp] private lemma bivarToMv_ofNat (i j : Fin 3) (n : ℕ) [n.AtLeastTwo] :
    bivarToMv i j (no_index (OfNat.ofNat n)) = OfNat.ofNat n := map_ofNat (bivarToMv i j) n
private lemma bivarToMv_C (i j : Fin 3) (P : Polynomial ℚ) :
    bivarToMv i j (Polynomial.C P) = Polynomial.aeval (MvPolynomial.X i) P := by simp [bivarToMv]

private def swapBivar : BivarPoly →+* BivarPoly :=
  Polynomial.eval₂RingHom
    (Polynomial.eval₂RingHom (Polynomial.C.comp Polynomial.C) Polynomial.X)
    (Polynomial.C Polynomial.X)
@[simp] private lemma swapBivar_A : swapBivar A = B := by simp [swapBivar, A, B]
@[simp] private lemma swapBivar_B : swapBivar B = A := by simp [swapBivar, A, B]

private lemma bivarToMv_swapBivar (i j : Fin 3) (F : BivarPoly) :
    bivarToMv j i (swapBivar F) = bivarToMv i j F := by
  suffices (bivarToMv j i).comp swapBivar = bivarToMv i j from RingHom.congr_fun this F
  apply Polynomial.ringHom_ext'
  · apply Polynomial.ringHom_ext'
    · ext c; simp [bivarToMv, swapBivar, MvPolynomial.algebraMap_eq]
    · simp [bivarToMv, swapBivar]
  · simp [bivarToMv, swapBivar]

private def evalNegOneHom : BivarPoly →+* Polynomial ℚ :=
  Polynomial.mapRingHom (Polynomial.evalRingHom (-1 : ℚ))
private lemma evalNegOneHom_apply (F : BivarPoly) :
    evalNegOneHom F = F.map (Polynomial.evalRingHom (-1 : ℚ)) := by rfl
@[simp] private lemma evalNegOneHom_A : evalNegOneHom A = -1 := by simp [evalNegOneHom, A]
@[simp] private lemma evalNegOneHom_B : evalNegOneHom B = Polynomial.X := by simp [evalNegOneHom, B]
private lemma fin3_ne : (1 : Fin 3) ≠ 0 ∧ (2 : Fin 3) ≠ 0 ∧ (2 : Fin 3) ≠ 1 := by decide
@[simp] private lemma pderiv_ofNat (j : Fin 3) (n : ℕ) [n.AtLeastTwo] :
    MvPolynomial.pderiv j (no_index (OfNat.ofNat n) : MvPolynomial (Fin 3) ℚ) = 0 := by
  rw [← map_ofNat (MvPolynomial.C : ℚ →+* MvPolynomial (Fin 3) ℚ) n, MvPolynomial.pderiv_C]

private abbrev elimDeg1 (a0 a1 q0 q1 : BivarPoly) : BivarPoly := q0 * a1 - q1 * a0
private abbrev elimDeg2 (a0 a1 q0 q1 q2 : BivarPoly) : BivarPoly :=
  q0 * a1 ^ 2 - q1 * a0 * a1 + q2 * a0 ^ 2
private abbrev elimDeg3 (a0 a1 q0 q1 q2 q3 : BivarPoly) : BivarPoly :=
  q0 * a1 ^ 3 - q1 * a0 * a1 ^ 2 + q2 * a0 ^ 2 * a1 - q3 * a0 ^ 3

private lemma elimDeg1_mem {I : Ideal (MvPolynomial (Fin 3) ℚ)} (i j k : Fin 3)
    (P1 Q : MvPolynomial (Fin 3) ℚ) (hP1I : P1 ∈ I) (hQI : Q ∈ I) {a0 a1 q0 q1 : BivarPoly}
    (hP1 : bivarToMv i j a0 + bivarToMv i j a1 * MvPolynomial.X k = P1)
    (hQ : bivarToMv i j q0 + bivarToMv i j q1 * MvPolynomial.X k = Q) :
    bivarToMv i j (elimDeg1 a0 a1 q0 q1) ∈ I := by
  have hid : bivarToMv i j (elimDeg1 a0 a1 q0 q1) =
      bivarToMv i j a1 * Q - bivarToMv i j q1 * P1 := by
    rw [← hP1, ← hQ]; simp only [map_sub, map_mul]; ring
  exact hid ▸ I.sub_mem (I.mul_mem_left _ hQI) (I.mul_mem_left _ hP1I)

private lemma elimDeg2_mem {I : Ideal (MvPolynomial (Fin 3) ℚ)} (i j k : Fin 3)
    (P1 Q : MvPolynomial (Fin 3) ℚ) (hP1I : P1 ∈ I) (hQI : Q ∈ I) {a0 a1 q0 q1 q2 : BivarPoly}
    (hP1 : bivarToMv i j a0 + bivarToMv i j a1 * MvPolynomial.X k = P1)
    (hQ : bivarToMv i j q0 + bivarToMv i j q1 * MvPolynomial.X k +
      bivarToMv i j q2 * MvPolynomial.X k ^ 2 = Q) :
    bivarToMv i j (elimDeg2 a0 a1 q0 q1 q2) ∈ I := by
  have hid : bivarToMv i j (elimDeg2 a0 a1 q0 q1 q2) = bivarToMv i j a1 ^ 2 * Q -
      (bivarToMv i j q1 * bivarToMv i j a1 +
        bivarToMv i j q2 * (bivarToMv i j a1 * MvPolynomial.X k - bivarToMv i j a0)) * P1 := by
    rw [← hP1, ← hQ]; simp only [map_add, map_sub, map_mul, map_pow]; ring
  exact hid ▸ I.sub_mem (I.mul_mem_left _ hQI) (I.mul_mem_left _ hP1I)

private lemma elimDeg3_mem {I : Ideal (MvPolynomial (Fin 3) ℚ)} (i j k : Fin 3)
    (P1 Q : MvPolynomial (Fin 3) ℚ) (hP1I : P1 ∈ I) (hQI : Q ∈ I)
    {a0 a1 q0 q1 q2 q3 : BivarPoly}
    (hP1 : bivarToMv i j a0 + bivarToMv i j a1 * MvPolynomial.X k = P1)
    (hQ : bivarToMv i j q0 + bivarToMv i j q1 * MvPolynomial.X k +
      bivarToMv i j q2 * MvPolynomial.X k ^ 2 + bivarToMv i j q3 * MvPolynomial.X k ^ 3 = Q) :
    bivarToMv i j (elimDeg3 a0 a1 q0 q1 q2 q3) ∈ I := by
  have hid : bivarToMv i j (elimDeg3 a0 a1 q0 q1 q2 q3) = bivarToMv i j a1 ^ 3 * Q -
      (bivarToMv i j q1 * bivarToMv i j a1 ^ 2 +
        bivarToMv i j q2 * bivarToMv i j a1 *
          (bivarToMv i j a1 * MvPolynomial.X k - bivarToMv i j a0) +
        bivarToMv i j q3 * ((bivarToMv i j a1 * MvPolynomial.X k) ^ 2 -
          bivarToMv i j a0 * (bivarToMv i j a1 * MvPolynomial.X k) +
          bivarToMv i j a0 ^ 2)) * P1 := by
    rw [← hP1, ← hQ]; simp only [map_add, map_sub, map_mul, map_pow]; ring
  exact hid ▸ I.sub_mem (I.mul_mem_left _ hQI) (I.mul_mem_left _ hP1I)

private lemma exists_aeval_X_mem_of_bivar_bezout {I : Ideal (MvPolynomial (Fin 3) ℚ)}
    (i j : Fin 3) {F G : BivarPoly} {m n d : ℕ}
    (hFm : F.natDegree ≤ m) (hGn : G.natDegree ≤ n)
    (hFI : bivarToMv i j F ∈ I) (hGI : bivarToMv i j G ∈ I) (f₀ g₀ u v : Polynomial ℚ)
    (hf₀ : evalNegOneHom F = f₀ := by
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_ofNat, evalNegOneHom_A,
        evalNegOneHom_B]; ring)
    (hg₀ : evalNegOneHom G = g₀ := by
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_ofNat, evalNegOneHom_A,
        evalNegOneHom_B]; ring)
    (hmn : m ≠ 0 ∨ n ≠ 0 := by decide) (hd : d ≠ 0 := by decide)
    (hfm : f₀.natDegree = m := by compute_degree!) (hgn : g₀.natDegree = n := by compute_degree!)
    (hbez : u * f₀ + v * g₀ = (d : Polynomial ℚ) := by ring) :
    ∃ P : Polynomial ℚ, P ≠ 0 ∧ Polynomial.aeval (MvPolynomial.X i) P ∈ I := by
  obtain ⟨p, q, -, -, hpq⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant F G hFm hGn hmn
  let R : Polynomial ℚ := F.resultant G m n
  have hRI : Polynomial.aeval (MvPolynomial.X i) R ∈ I := by
    have hmap := congr_arg (bivarToMv i j) hpq
    rw [map_add, map_mul, map_mul, bivarToMv_C] at hmap
    exact hmap ▸ I.add_mem (I.mul_mem_right _ hFI) (I.mul_mem_right _ hGI)
  have hdQ : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  have hcop : IsCoprime f₀ g₀ := ⟨Polynomial.C (d : ℚ)⁻¹ * u, Polynomial.C (d : ℚ)⁻¹ * v, by
    calc (Polynomial.C (d : ℚ)⁻¹ * u) * f₀ + (Polynomial.C (d : ℚ)⁻¹ * v) * g₀
        = Polynomial.C (d : ℚ)⁻¹ * (u * f₀ + v * g₀) := by ring
      _ = Polynomial.C (d : ℚ)⁻¹ * Polynomial.C (d : ℚ) := by rw [hbez, Polynomial.C_eq_natCast]
      _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hdQ, map_one]⟩
  have hres_nz : Polynomial.resultant f₀ g₀ m n ≠ 0 := by
    rw [← hfm, ← hgn]; exact Polynomial.resultant_ne_zero f₀ g₀ hcop
  have heval : Polynomial.evalRingHom (-1 : ℚ) R = Polynomial.resultant f₀ g₀ m n := by
    have hm := (Polynomial.resultant_map_map F G m n (Polynomial.evalRingHom (-1 : ℚ))).symm
    rwa [← evalNegOneHom_apply, ← evalNegOneHom_apply, hf₀, hg₀] at hm
  exact ⟨R, fun h0 ↦ hres_nz (by rw [← heval, h0, map_zero]), hRI⟩

private lemma exists_aeval_X_mem_of_bivar_bezout_swap {I : Ideal (MvPolynomial (Fin 3) ℚ)}
    (i j : Fin 3) {F G : BivarPoly} {m n d : ℕ}
    (hFI : bivarToMv j i F ∈ I) (hGI : bivarToMv j i G ∈ I) (f₀ g₀ u v : Polynomial ℚ)
    (hFm : (swapBivar F).natDegree ≤ m := by
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_ofNat, swapBivar_A,
        swapBivar_B]; dsimp [A, B]; compute_degree!)
    (hGn : (swapBivar G).natDegree ≤ n := by
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_ofNat, swapBivar_A,
        swapBivar_B]; dsimp [A, B]; compute_degree!)
    (hf₀ : evalNegOneHom (swapBivar F) = f₀ := by
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_ofNat, swapBivar_A,
        swapBivar_B, evalNegOneHom_A, evalNegOneHom_B]; ring)
    (hg₀ : evalNegOneHom (swapBivar G) = g₀ := by
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_ofNat, swapBivar_A,
        swapBivar_B, evalNegOneHom_A, evalNegOneHom_B]; ring)
    (hmn : m ≠ 0 ∨ n ≠ 0 := by decide) (hd : d ≠ 0 := by decide)
    (hfm : f₀.natDegree = m := by compute_degree!) (hgn : g₀.natDegree = n := by compute_degree!)
    (hbez : u * f₀ + v * g₀ = (d : Polynomial ℚ) := by ring) :
    ∃ P : Polynomial ℚ, P ≠ 0 ∧ Polynomial.aeval (MvPolynomial.X i) P ∈ I :=
  exists_aeval_X_mem_of_bivar_bezout i j (F := swapBivar F) (G := swapBivar G)
    (m := m) (n := n) (d := d) hFm hGn (by rwa [bivarToMv_swapBivar]) (by rwa [bivarToMv_swapBivar])
    f₀ g₀ u v hf₀ hg₀ hmn hd hfm hgn hbez

private lemma aeval_det_eq_zero_of_mulVec_eq_zero
    {M : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) ℚ)} {u v : Fin 3 → ℝ} (hv : v ≠ 0)
    (hmul : ((MvPolynomial.aeval (R := ℚ) u).toRingHom.mapMatrix M) *ᵥ v = 0) :
    MvPolynomial.aeval u M.det = 0 := by
  have hdet := (eq_zero_or_det_eq_zero_of_mulVec_eq_zero hmul).resolve_left hv
  rwa [← RingHom.map_det] at hdet

private lemma aeval_derived_det_eq_zero {a b : ℝ} {u : ℝ → Fin 3 → ℝ}
    (hu : ∀ i, DifferentiableOn ℝ (fun y ↦ u y i) (Set.Ioo a b)) (c : ℚ)
    {P : MvPolynomial (Fin 3) ℚ} (M N : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) ℚ))
    (Q : MvPolynomial (Fin 3) ℚ) (r₁ r₂ : Fin 3)
    (hN : ∀ j, N 0 j = MvPolynomial.C c * MvPolynomial.pderiv j P ∧
      N 1 j = M r₁ j ∧ N 2 j = M r₂ j)
    (hP : ∀ x ∈ Set.Ioo a b, (fun i ↦ deriv (fun y ↦ u y i) x) ≠ 0 →
      MvPolynomial.aeval (u x) P = 0)
    (hM : ∀ x ∈ Set.Ioo a b, (fun i ↦ deriv (fun y ↦ u y i) x) ≠ 0 →
      ((MvPolynomial.aeval (R := ℚ) (u x)).toRingHom.mapMatrix M) *ᵥ
        (fun i ↦ deriv (fun y ↦ u y i) x) = 0)
    (hQ : N.det = Q := by rfl) :
    (∀ x ∈ Set.Ioo a b, (fun i ↦ deriv (fun y ↦ u y i) x) ≠ 0 →
      ((MvPolynomial.aeval (R := ℚ) (u x)).toRingHom.mapMatrix N) *ᵥ
        (fun i ↦ deriv (fun y ↦ u y i) x) = 0) ∧
    (∀ x ∈ Set.Ioo a b, (fun i ↦ deriv (fun y ↦ u y i) x) ≠ 0 →
      MvPolynomial.aeval (u x) Q = 0) := by
  have hNmul : ∀ x ∈ Set.Ioo a b, (fun i ↦ deriv (fun y ↦ u y i) x) ≠ 0 →
      ((MvPolynomial.aeval (R := ℚ) (u x)).toRingHom.mapMatrix N) *ᵥ
        (fun i ↦ deriv (fun y ↦ u y i) x) = 0 := fun x hx hne ↦ by
    have hsum := sum_aeval_pderiv_mul_deriv_eq_zero_of_support P hu hP hx hne
    have hMx := hM x hx hne
    have hrow0 : ∑ j : Fin 3, MvPolynomial.aeval (u x) (N 0 j) * deriv (fun y ↦ u y j) x = 0 := by
      have hfac : (∑ j : Fin 3, MvPolynomial.aeval (u x) (N 0 j) * deriv (fun y ↦ u y j) x) =
          (c : ℝ) * ∑ j : Fin 3, MvPolynomial.aeval (u x) (MvPolynomial.pderiv j P) *
            deriv (fun y ↦ u y j) x := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [(hN j).1]; simp [map_mul]; ring
      rw [hfac, hsum, mul_zero]
    ext i; fin_cases i
    · simpa [Matrix.mulVec, dotProduct] using hrow0
    · simpa [Matrix.mulVec, dotProduct, fun j ↦ (hN j).2.1] using congr_fun hMx r₁
    · simpa [Matrix.mulVec, dotProduct, fun j ↦ (hN j).2.2] using congr_fun hMx r₂
  exact ⟨hNmul, fun x hx hne ↦ hQ ▸ aeval_det_eq_zero_of_mulVec_eq_zero hne (hNmul x hx hne)⟩

end EliminationHelpers

/-! ### 2. Three-Species Example 1: Asymmetric Cross-Avoidance -/

section Example1

/-- Diffusion vector $D = (1, 1, 1)$ for the first three-species example. -/
def example1Diff : Fin 3 → ℝ := ![1, 1, 1]
/-- Definitional formula for `example1Diff`. -/
theorem example1Diff_def : example1Diff = ![1, 1, 1] := by rfl

/-- Interaction matrix $\gamma$ for the first three-species example, with $\gamma_{ii} = 0$,
$\gamma_{12} = \gamma_{21} = \gamma_{23} = \gamma_{32} = 2$, and $\gamma_{13} = \gamma_{31} = 1$. -/
def example1Gamma : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 1 else 2
/-- Definitional formula for `example1Gamma`. -/
theorem example1Gamma_def : example1Gamma = Matrix.of fun i j ↦
    if i = j then 0 else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 1 else 2 := by rfl
@[simp, grind =]
theorem example1Gamma_apply (i j : Fin 3) : example1Gamma i j =
    if i = j then 0 else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 1 else 2 := by rfl

/-- Symbolic polynomial matrix $A_1^{(3)}(u)$ over $\mathbb{Q}$ for the first example. -/
def example1MatrixA1 : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) ℚ) :=
  Matrix.of fun i j ↦
    if i = j then 1
    else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then MvPolynomial.X i else 2 * MvPolynomial.X i
/-- First determinant polynomial $\det(A_1^{(3)})$ for the first three-species example. -/
def example1Poly1 : MvPolynomial (Fin 3) ℚ := example1MatrixA1.det

/-- Explicit expanded formula for `example1Poly1`. -/
theorem example1Poly1_eq : example1Poly1 =
    1 + 8 * X 0 * X 1 * X 2 - 4 * X 0 * X 1 - 4 * X 1 * X 2 - X 0 * X 2 := by
  rw [example1Poly1, Matrix.det_fin_three]; simp [example1MatrixA1]; ring

/-- Symbolic polynomial matrix $A_2^{(3)}(u)$ pairing the gradient of `example1Poly1` with the
first two rows of `example1MatrixA1`. -/
def example1MatrixA2 : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) ℚ) :=
  Matrix.of fun i j ↦
    if i = 0 then MvPolynomial.pderiv j example1Poly1
    else if i = 1 then example1MatrixA1 0 j else example1MatrixA1 1 j
/-- Second determinant polynomial $\det(A_2^{(3)})$ for the first three-species example. -/
def example1Poly2 : MvPolynomial (Fin 3) ℚ := example1MatrixA2.det

private lemma pderiv_example1Poly1 :
    MvPolynomial.pderiv 0 example1Poly1 = 8 * X 1 * X 2 - 4 * X 1 - X 2 ∧
    MvPolynomial.pderiv 1 example1Poly1 = 8 * X 0 * X 2 - 4 * X 0 - 4 * X 2 ∧
    MvPolynomial.pderiv 2 example1Poly1 = 8 * X 0 * X 1 - X 0 - 4 * X 1 := by
  obtain ⟨h10, h20, h21⟩ := fin3_ne; rw [example1Poly1_eq]
  exact ⟨by simp [MvPolynomial.pderiv_X_of_ne h10, MvPolynomial.pderiv_X_of_ne h20]; ring,
    by simp [MvPolynomial.pderiv_X_of_ne h10.symm, MvPolynomial.pderiv_X_of_ne h21]; ring,
    by simp [MvPolynomial.pderiv_X_of_ne h20.symm, MvPolynomial.pderiv_X_of_ne h21.symm]; ring⟩

/-- Explicit expanded formula for `example1Poly2`. -/
theorem example1Poly2_eq : example1Poly2 =
    -X 0 - 4 * X 1 + 20 * X 0 * X 1 - 4 * X 0 ^ 2 * X 1 - 32 * X 0 ^ 2 * X 1 ^ 2 +
      X 0 * X 2 + 8 * X 1 * X 2 - 36 * X 0 * X 1 * X 2 +
      16 * X 0 ^ 2 * X 1 * X 2 + 32 * X 0 * X 1 ^ 2 * X 2 := by
  obtain ⟨hd0, hd1, hd2⟩ := pderiv_example1Poly1
  rw [example1Poly2, Matrix.det_fin_three]
  simp [example1MatrixA2, example1MatrixA1, hd0, hd1, hd2]; ring

/-- Symbolic polynomial matrix $A_3^{(3)}(u)$ pairing the gradient of `example1Poly2` with the
first two rows of `example1MatrixA2`. -/
def example1MatrixA3 : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) ℚ) :=
  Matrix.of fun i j ↦
    if i = 0 then MvPolynomial.pderiv j example1Poly2
    else if i = 1 then example1MatrixA2 0 j else example1MatrixA2 1 j
/-- Third determinant polynomial $\det(A_3^{(3)})$ for the first three-species example. -/
def example1Poly3 : MvPolynomial (Fin 3) ℚ := example1MatrixA3.det
/-- Generating set $S = \{\det(A_1^{(3)}), \det(A_2^{(3)}), \det(A_3^{(3)})\}$ for Example 1. -/
def example1Polys : Set (MvPolynomial (Fin 3) ℚ) := {example1Poly1, example1Poly2, example1Poly3}
/-- Definitional formula for `example1Polys`. -/
theorem example1Polys_def : example1Polys = {example1Poly1, example1Poly2, example1Poly3} := by rfl

private lemma pderiv_example1Poly2 :
    MvPolynomial.pderiv 0 example1Poly2 =
      -1 + 20 * X 1 - 8 * X 0 * X 1 - 64 * X 0 * X 1 ^ 2 + X 2 - 36 * X 1 * X 2 +
        32 * X 0 * X 1 * X 2 + 32 * X 1 ^ 2 * X 2 ∧
    MvPolynomial.pderiv 1 example1Poly2 =
      -4 + 20 * X 0 - 4 * X 0 ^ 2 - 64 * X 0 ^ 2 * X 1 + 8 * X 2 - 36 * X 0 * X 2 +
        16 * X 0 ^ 2 * X 2 + 64 * X 0 * X 1 * X 2 ∧
    MvPolynomial.pderiv 2 example1Poly2 =
      X 0 + 8 * X 1 - 36 * X 0 * X 1 + 16 * X 0 ^ 2 * X 1 + 32 * X 0 * X 1 ^ 2 := by
  obtain ⟨h10, h20, h21⟩ := fin3_ne; rw [example1Poly2_eq]
  exact ⟨by simp [MvPolynomial.pderiv_X_of_ne h10, MvPolynomial.pderiv_X_of_ne h20]; ring,
    by simp [MvPolynomial.pderiv_X_of_ne h10.symm, MvPolynomial.pderiv_X_of_ne h21]; ring,
    by simp [MvPolynomial.pderiv_X_of_ne h20.symm, MvPolynomial.pderiv_X_of_ne h21.symm]⟩

private abbrev ex1R12 : BivarPoly :=
  elimDeg1 (1 - 4 * A * B) (-4 * B - A + 8 * A * B)
    (-4 * B - A + 20 * A * B - 4 * A ^ 2 * B - 32 * A ^ 2 * B ^ 2)
    (8 * B + A - 36 * A * B + 32 * A * B ^ 2 + 16 * A ^ 2 * B)
private abbrev ex1R13 : BivarPoly :=
  elimDeg2 (1 - 4 * A * B) (-4 * B - A + 8 * A * B)
    (16 * B + 4 * A - 104 * A * B + 96 * A * B ^ 2 - 14 * A ^ 2 + 80 * A ^ 2 * B +
      288 * A ^ 2 * B ^ 2 - 768 * A ^ 2 * B ^ 3 + 4 * A ^ 3 + 96 * A ^ 3 * B -
      640 * A ^ 3 * B ^ 2 + 1024 * A ^ 3 * B ^ 3)
    (-4 * A - 24 * A * B - 288 * A * B ^ 2 + 256 * A * B ^ 3 + 36 * A ^ 2 - 32 * A ^ 2 * B +
      896 * A ^ 2 * B ^ 2 - 20 * A ^ 3 - 128 * A ^ 3 * B - 256 * A ^ 3 * B ^ 2)
    (4 * A + 80 * A * B - 128 * A * B ^ 2 - 28 * A ^ 2 - 64 * A ^ 2 * B - 256 * A ^ 2 * B ^ 2 +
      16 * A ^ 3 + 128 * A ^ 3 * B)
private abbrev ex1S12 : BivarPoly :=
  elimDeg2 (1 - 4 * A * B) (-A - 4 * B + 8 * A * B) (-4 * B + 8 * A * B)
    (-1 + A + 20 * B - 36 * A * B + 32 * A * B ^ 2) (-4 * B + 16 * A * B - 32 * B ^ 2)
private abbrev ex1S13 : BivarPoly :=
  elimDeg3 (1 - 4 * A * B) (-A - 4 * B + 8 * A * B) (16 * B)
    (4 - 4 * A + 4 * A ^ 2 - 104 * B - 24 * A * B + 80 * A ^ 2 * B + 96 * B ^ 2 -
      288 * A * B ^ 2 - 128 * A ^ 2 * B ^ 2 + 256 * A * B ^ 3)
    (-14 + 36 * A - 28 * A ^ 2 + 80 * B - 32 * A * B - 64 * A ^ 2 * B + 288 * B ^ 2 +
      896 * A * B ^ 2 - 256 * A ^ 2 * B ^ 2 - 768 * B ^ 3)
    (4 - 20 * A + 16 * A ^ 2 + 96 * B - 128 * A * B + 128 * A ^ 2 * B - 640 * B ^ 2 -
      256 * A * B ^ 2 + 1024 * B ^ 3)

private lemma ex1_mem {P} (h : P ∈ example1Polys) : P ∈ Ideal.span example1Polys :=
  Ideal.subset_span h
private lemma ex1R12_mem : bivarToMv 0 1 ex1R12 ∈ Ideal.span example1Polys :=
  elimDeg1_mem 0 1 2 example1Poly1 example1Poly2 (ex1_mem (by simp [example1Polys]))
    (ex1_mem (by simp [example1Polys])) (by rw [example1Poly1_eq]; simp; ring)
    (by rw [example1Poly2_eq]; simp; ring)
private lemma ex1R13_mem : bivarToMv 0 1 ex1R13 ∈ Ideal.span example1Polys := by
  obtain ⟨hd0, hd1, hd2⟩ := pderiv_example1Poly1; obtain ⟨hb0, hb1, hb2⟩ := pderiv_example1Poly2
  refine elimDeg2_mem 0 1 2 example1Poly1 example1Poly3 (ex1_mem (by simp [example1Polys]))
    (ex1_mem (by simp [example1Polys])) (by rw [example1Poly1_eq]; simp; ring) ?_
  rw [example1Poly3, Matrix.det_fin_three]
  simp [example1MatrixA3, example1MatrixA2, example1MatrixA1, hd0, hd1, hd2, hb0, hb1, hb2]; ring
private lemma ex1S12_mem : bivarToMv 2 1 ex1S12 ∈ Ideal.span example1Polys :=
  elimDeg2_mem 2 1 0 example1Poly1 example1Poly2 (ex1_mem (by simp [example1Polys]))
    (ex1_mem (by simp [example1Polys])) (by rw [example1Poly1_eq]; simp; ring)
    (by rw [example1Poly2_eq]; simp; ring)
private lemma ex1S13_mem : bivarToMv 2 1 ex1S13 ∈ Ideal.span example1Polys := by
  obtain ⟨hd0, hd1, hd2⟩ := pderiv_example1Poly1; obtain ⟨hb0, hb1, hb2⟩ := pderiv_example1Poly2
  refine elimDeg3_mem 2 1 0 example1Poly1 example1Poly3 (ex1_mem (by simp [example1Polys]))
    (ex1_mem (by simp [example1Polys])) (by rw [example1Poly1_eq]; simp; ring) ?_
  rw [example1Poly3, Matrix.det_fin_three]
  simp [example1MatrixA3, example1MatrixA2, example1MatrixA1, hd0, hd1, hd2, hb0, hb1, hb2]; ring

private lemma forall_exists_aeval_X_mem_example1Polys (i : Fin 3) :
    ∃ P : Polynomial ℚ, P ≠ 0 ∧ Polynomial.aeval (MvPolynomial.X i) P ∈
      Ideal.span example1Polys := by
  fin_cases i
  · exact exists_aeval_X_mem_of_bivar_bezout 0 1 (m := 3) (n := 5) (d := 4964909632)
      (by dsimp [ex1R12, elimDeg1, A, B]; compute_degree!)
      (by dsimp [ex1R13, elimDeg2, A, B]; compute_degree!)
      ex1R12_mem ex1R13_mem (2 - 96 * Xq + 96 * Xq ^ 2 + 512 * Xq ^ 3)
      (-130 + 336 * Xq - 5504 * Xq ^ 2 + 5376 * Xq ^ 3 + 227840 * Xq ^ 4 - 270336 * Xq ^ 5)
      (-175626389 + 1918394604 * Xq - 5640702960 * Xq ^ 2 - 100426579648 * Xq ^ 3 +
        124896685056 * Xq ^ 4) (-40893557 + 53512980 * Xq + 236546752 * Xq ^ 2)
  · exact exists_aeval_X_mem_of_bivar_bezout_swap 1 0 (m := 3) (n := 5) (d := 185566755500000)
      ex1R12_mem ex1R13_mem (24 - 157 * Xq - 183 * Xq ^ 2 + 316 * Xq ^ 3)
      (-256 + 6308 * Xq - 2632 * Xq ^ 2 - 110992 * Xq ^ 3 + 235678 * Xq ^ 4 - 149356 * Xq ^ 5)
      (13031407468724 - 41206967312968 * Xq - 226947205740320 * Xq ^ 2 +
        604281696307398 * Xq ^ 3 - 421858559409084 * Xq ^ 4)
      (496824311521 + 386990503803 * Xq - 892547368524 * Xq ^ 2)
  · exact exists_aeval_X_mem_of_bivar_bezout 2 1 (m := 4) (n := 6) (d := 642113024)
      (by dsimp [ex1S12, elimDeg2, A, B]; compute_degree!)
      (by dsimp [ex1S13, elimDeg3, A, B]; compute_degree!)
      ex1S12_mem ex1S13_mem (2 - 104 * Xq + 480 * Xq ^ 2 + 128 * Xq ^ 3 - 2048 * Xq ^ 4)
      (-130 - 216 * Xq - 1984 * Xq ^ 2 + 3328 * Xq ^ 3 + 1536 * Xq ^ 4 + 67584 * Xq ^ 5 +
        229376 * Xq ^ 6)
      (71616217 + 432741680 * Xq + 2403947552 * Xq ^ 2 + 6896092160 * Xq ^ 3 +
        21116140800 * Xq ^ 4 + 31740162048 * Xq ^ 5)
      (-3837543 - 44259184 * Xq + 87324720 * Xq ^ 2 + 283394304 * Xq ^ 3)

/-- Every Gröbner basis of `Ideal.span example1Polys` under any monomial order contains a pure-power
leading monomial for each of the three species variables. -/
theorem hasPurePowerLeading_example1Polys {m : MonomialOrder (Fin 3)}
    {G : Set (MvPolynomial (Fin 3) ℚ)} (hG : m.IsGroebnerBasis G (Ideal.span example1Polys)) :
    m.HasPurePowerLeading G :=
  hG.hasPurePowerLeading_of_forall_aeval_X_mem forall_exists_aeval_X_mem_example1Polys

/-- The real common zero locus of `example1Polys` in `Fin 3 → ℝ` is finite. -/
theorem finite_example1Polys_zeros :
    {u : Fin 3 → ℝ | ∀ P ∈ example1Polys, MvPolynomial.aeval u P = 0}.Finite :=
  (hasPurePowerLeading_example1Polys
    (MonomialOrder.degLex.isGroebnerBasis_self (Ideal.span example1Polys)))
    |>.finite_setOf_forall_aeval_eq_zero_of_subset_span ℝ subset_rfl

/-- **Three-species Example 1 constancy theorem**: every differentiable solution of
`localSteadyStateMatrix example1Diff example1Gamma (u x) *ᵥ u'(x) = 0` on `(a, b)` is constant
on `(a, b)`. -/
theorem const_of_localSteadyStateMatrix_mulVec_deriv_eq_zero_example1 {a b : ℝ}
    {u : ℝ → Fin 3 → ℝ} (hu : ∀ i, DifferentiableOn ℝ (fun y ↦ u y i) (Set.Ioo a b))
    (hode : ∀ x ∈ Set.Ioo a b, localSteadyStateMatrix example1Diff example1Gamma (u x) *ᵥ
      (fun i ↦ deriv (fun y ↦ u y i) x) = 0) :
    ∀ x ∈ Set.Ioo a b, ∀ y ∈ Set.Ioo a b, u x = u y := by
  have hmapA1 : ∀ w : Fin 3 → ℝ,
      (MvPolynomial.aeval (R := ℚ) w).toRingHom.mapMatrix example1MatrixA1 =
        localSteadyStateMatrix example1Diff example1Gamma w := fun w ↦ by
    ext i j; fin_cases i <;> fin_cases j <;> simp [example1MatrixA1, example1Diff, example1Gamma]
  have hA1 : ∀ x ∈ Set.Ioo a b, (fun i ↦ deriv (fun y ↦ u y i) x) ≠ 0 →
      ((MvPolynomial.aeval (R := ℚ) (u x)).toRingHom.mapMatrix example1MatrixA1) *ᵥ
        (fun i ↦ deriv (fun y ↦ u y i) x) = 0 := fun x hx _ ↦ by rw [hmapA1]; exact hode x hx
  have hvan1 : ∀ x ∈ Set.Ioo a b, (fun i ↦ deriv (fun y ↦ u y i) x) ≠ 0 →
      MvPolynomial.aeval (u x) example1Poly1 = 0 := fun x hx hne ↦
    aeval_det_eq_zero_of_mulVec_eq_zero hne (hA1 x hx hne)
  obtain ⟨hA2, hvan2⟩ := aeval_derived_det_eq_zero hu 1 example1MatrixA1 example1MatrixA2
    example1Poly2 0 1 (fun j ↦ ⟨by simp [example1MatrixA2], rfl, rfl⟩) hvan1 hA1
  obtain ⟨-, hvan3⟩ := aeval_derived_det_eq_zero hu 1 example1MatrixA2 example1MatrixA3
    example1Poly3 0 1 (fun j ↦ ⟨by simp [example1MatrixA3], rfl, rfl⟩) hvan2 hA2
  refine const_of_deriv_support_subset_finite hu finite_example1Polys_zeros fun x hx hne P hP ↦ ?_
  rcases hP with rfl | rfl | rfl
  · exact hvan1 x hx hne
  · exact hvan2 x hx hne
  · exact hvan3 x hx hne

end Example1

/-! ### 3. Three-Species Example 2: Symmetric Cross-Avoidance Requiring Five Generators -/

section Example2

/-- Diffusion vector $D = (1, 1, 1)$ for the second three-species example. -/
def example2Diff : Fin 3 → ℝ := ![1, 1, 1]
/-- Definitional formula for `example2Diff`. -/
theorem example2Diff_def : example2Diff = ![1, 1, 1] := by rfl
/-- Uniform cross-avoidance matrix $\gamma$ for Example 2 ($\gamma_{ii} = 0$, $\gamma_{ij} = 2$). -/
def example2Gamma : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 2
/-- Definitional formula for `example2Gamma`. -/
theorem example2Gamma_def : example2Gamma = Matrix.of fun i j ↦ if i = j then 0 else 2 := by rfl
@[simp, grind =]
theorem example2Gamma_apply (i j : Fin 3) : example2Gamma i j = if i = j then 0 else 2 := by rfl

/-- Symbolic polynomial matrix $A_1^{(3)}(u)$ over $\mathbb{Q}$ for the second example. -/
def example2MatrixA1 : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) ℚ) :=
  Matrix.of fun i j ↦ if i = j then 1 else 2 * MvPolynomial.X i
/-- First determinant polynomial $\det(A_1^{(3)})$ for the second three-species example. -/
def example2Poly1 : MvPolynomial (Fin 3) ℚ := example2MatrixA1.det

/-- Explicit expanded formula for `example2Poly1`. -/
theorem example2Poly1_eq : example2Poly1 =
    1 + 16 * X 0 * X 1 * X 2 - 4 * X 0 * X 1 - 4 * X 0 * X 2 - 4 * X 1 * X 2 := by
  rw [example2Poly1, Matrix.det_fin_three]; simp [example2MatrixA1]; ring

/-- Symbolic polynomial matrix $A_2^{(3)}(u)$ pairing one-quarter of the gradient of `example2Poly1`
with the first two rows of `example2MatrixA1`. -/
def example2MatrixA2 : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) ℚ) :=
  Matrix.of fun i j ↦
    if i = 0 then MvPolynomial.C (1 / 4 : ℚ) * MvPolynomial.pderiv j example2Poly1
    else if i = 1 then example2MatrixA1 0 j else example2MatrixA1 1 j
/-- Second determinant polynomial $\det(A_2^{(3)})$ for the second three-species example. -/
def example2Poly2 : MvPolynomial (Fin 3) ℚ := example2MatrixA2.det

private lemma quarter_pderiv_example2Poly1 :
    MvPolynomial.C (1 / 4 : ℚ) * MvPolynomial.pderiv 0 example2Poly1 =
      4 * X 1 * X 2 - X 1 - X 2 ∧
    MvPolynomial.C (1 / 4 : ℚ) * MvPolynomial.pderiv 1 example2Poly1 =
      4 * X 0 * X 2 - X 0 - X 2 ∧
    MvPolynomial.C (1 / 4 : ℚ) * MvPolynomial.pderiv 2 example2Poly1 =
      4 * X 0 * X 1 - X 0 - X 1 := by
  obtain ⟨h10, h20, h21⟩ := fin3_ne
  have hp0 : MvPolynomial.pderiv 0 example2Poly1 = 16 * X 1 * X 2 - 4 * X 1 - 4 * X 2 := by
    rw [example2Poly1_eq]; simp [MvPolynomial.pderiv_X_of_ne h10, MvPolynomial.pderiv_X_of_ne h20]
    ring
  have hp1 : MvPolynomial.pderiv 1 example2Poly1 = 16 * X 0 * X 2 - 4 * X 0 - 4 * X 2 := by
    rw [example2Poly1_eq]
    simp [MvPolynomial.pderiv_X_of_ne h10.symm, MvPolynomial.pderiv_X_of_ne h21]; ring
  have hp2 : MvPolynomial.pderiv 2 example2Poly1 = 16 * X 0 * X 1 - 4 * X 0 - 4 * X 1 := by
    rw [example2Poly1_eq]
    simp [MvPolynomial.pderiv_X_of_ne h20.symm, MvPolynomial.pderiv_X_of_ne h21.symm]
  have h4 : (MvPolynomial.C (1 / 4 : ℚ) : MvPolynomial (Fin 3) ℚ) * 4 = 1 := by
    rw [← map_ofNat MvPolynomial.C 4, ← map_mul]; norm_num
  exact ⟨by rw [hp0]; linear_combination (4 * X 1 * X 2 - X 1 - X 2) * h4,
    by rw [hp1]; linear_combination (4 * X 0 * X 2 - X 0 - X 2) * h4,
    by rw [hp2]; linear_combination (4 * X 0 * X 1 - X 0 - X 1) * h4⟩

/-- Explicit expanded formula for `example2Poly2`. -/
theorem example2Poly2_eq : example2Poly2 =
    (4 * X 1 * X 2 - X 1 - X 2) * (4 * X 0 * X 1 - 2 * X 0) +
      (4 * X 0 * X 2 - X 0 - X 2) * (4 * X 0 * X 1 - 2 * X 1) +
      (4 * X 0 * X 1 - X 0 - X 1) * (1 - 4 * X 0 * X 1) := by
  obtain ⟨hd0, hd1, hd2⟩ := quarter_pderiv_example2Poly1
  rw [example2Poly2, Matrix.det_fin_three]; dsimp [example2MatrixA2, example2MatrixA1]
  rw [hd0, hd1, hd2]; ring

/-- Symbolic polynomial matrix $A_3^{(3)}(u)$ pairing the gradient of `example2Poly2` with the
first two rows of `example2MatrixA2`. -/
def example2MatrixA3 : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) ℚ) :=
  Matrix.of fun i j ↦
    if i = 0 then MvPolynomial.pderiv j example2Poly2
    else if i = 1 then example2MatrixA2 0 j else example2MatrixA2 1 j
/-- Third determinant polynomial $\det(A_3^{(3)})$ for the second three-species example. -/
def example2Poly3 : MvPolynomial (Fin 3) ℚ := example2MatrixA3.det

/-- Auxiliary polynomial matrix $A_{22}^{(3)}(u)$ pairing one-quarter of the gradient of
`example2Poly1` with the first and third rows of `example2MatrixA1`. -/
def example2MatrixA22 : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) ℚ) :=
  Matrix.of fun i j ↦
    if i = 0 then MvPolynomial.C (1 / 4 : ℚ) * MvPolynomial.pderiv j example2Poly1
    else if i = 1 then example2MatrixA1 0 j else example2MatrixA1 2 j
/-- Fourth determinant polynomial $\det(A_{22}^{(3)})$ for the second three-species example. -/
def example2Poly22 : MvPolynomial (Fin 3) ℚ := example2MatrixA22.det

/-- Explicit expanded formula for `example2Poly22`. -/
theorem example2Poly22_eq : example2Poly22 =
    X 0 - 2 * X 0 * X 1 + X 2 - 8 * X 0 * X 2 - 2 * X 1 * X 2 + 24 * X 0 * X 1 * X 2 -
      16 * X 0 ^ 2 * X 1 * X 2 + 16 * X 0 ^ 2 * X 2 ^ 2 - 16 * X 0 * X 1 * X 2 ^ 2 := by
  obtain ⟨hd0, hd1, hd2⟩ := quarter_pderiv_example2Poly1
  rw [example2Poly22, Matrix.det_fin_three]; dsimp [example2MatrixA22, example2MatrixA1]
  rw [hd0, hd1, hd2]; ring

/-- Fifth symbolic polynomial matrix $A_{32}^{(3)}(u)$ pairing the gradient of `example2Poly22`
with the second and third rows of `example2MatrixA22`. -/
def example2MatrixA32 : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) ℚ) :=
  Matrix.of fun i j ↦
    if i = 0 then MvPolynomial.pderiv j example2Poly22
    else if i = 1 then example2MatrixA22 1 j else example2MatrixA22 2 j
/-- Fifth determinant polynomial $\det(A_{32}^{(3)})$ for the second three-species example. -/
def example2Poly32 : MvPolynomial (Fin 3) ℚ := example2MatrixA32.det
/-- Three-generator polynomial set $\{\det(A_1^{(3)}), \det(A_2^{(3)}), \det(A_3^{(3)})\}$ for
Example 2. -/
def example2Polys3 : Set (MvPolynomial (Fin 3) ℚ) := {example2Poly1, example2Poly2, example2Poly3}
/-- Definitional formula for `example2Polys3`. -/
theorem example2Polys3_def :
    example2Polys3 = {example2Poly1, example2Poly2, example2Poly3} := by rfl
/-- Complete five-generator polynomial set for the second three-species example. -/
def example2Polys5 : Set (MvPolynomial (Fin 3) ℚ) :=
  {example2Poly1, example2Poly2, example2Poly3, example2Poly22, example2Poly32}
/-- Definitional formula for `example2Polys5`. -/
theorem example2Polys5_def : example2Polys5 =
    {example2Poly1, example2Poly2, example2Poly3, example2Poly22, example2Poly32} := by rfl

private lemma pderiv_example2Poly2 :
    MvPolynomial.pderiv 0 example2Poly2 =
      -1 + 2 * X 2 + 8 * X 1 - 24 * X 1 * X 2 + 16 * X 1 ^ 2 * X 2 + 32 * X 0 * X 1 * X 2 -
        32 * X 0 * X 1 ^ 2 ∧
    MvPolynomial.pderiv 1 example2Poly2 =
      -1 + 2 * X 2 + 8 * X 0 - 24 * X 0 * X 2 + 16 * X 0 ^ 2 * X 2 + 32 * X 0 * X 1 * X 2 -
        32 * X 0 ^ 2 * X 1 ∧
    MvPolynomial.pderiv 2 example2Poly2 =
      2 * X 0 + 2 * X 1 - 24 * X 0 * X 1 + 16 * X 0 ^ 2 * X 1 + 16 * X 0 * X 1 ^ 2 := by
  obtain ⟨h10, h20, h21⟩ := fin3_ne; rw [example2Poly2_eq]
  exact ⟨by simp [MvPolynomial.pderiv_X_of_ne h10, MvPolynomial.pderiv_X_of_ne h20]; ring,
    by simp [MvPolynomial.pderiv_X_of_ne h10.symm, MvPolynomial.pderiv_X_of_ne h21]; ring,
    by simp [MvPolynomial.pderiv_X_of_ne h20.symm, MvPolynomial.pderiv_X_of_ne h21.symm]; ring⟩

private lemma pderiv_example2Poly22 :
    MvPolynomial.pderiv 0 example2Poly22 =
      1 - 2 * X 1 - 8 * X 2 + 24 * X 1 * X 2 - 32 * X 0 * X 1 * X 2 + 32 * X 0 * X 2 ^ 2 -
        16 * X 1 * X 2 ^ 2 ∧
    MvPolynomial.pderiv 1 example2Poly22 =
      -2 * X 0 - 2 * X 2 + 24 * X 0 * X 2 - 16 * X 0 ^ 2 * X 2 - 16 * X 0 * X 2 ^ 2 ∧
    MvPolynomial.pderiv 2 example2Poly22 =
      1 - 8 * X 0 - 2 * X 1 + 24 * X 0 * X 1 - 16 * X 0 ^ 2 * X 1 + 32 * X 0 ^ 2 * X 2 -
        32 * X 0 * X 1 * X 2 := by
  obtain ⟨h10, h20, h21⟩ := fin3_ne; rw [example2Poly22_eq]
  exact ⟨by simp [MvPolynomial.pderiv_X_of_ne h10, MvPolynomial.pderiv_X_of_ne h20]; ring,
    by simp [MvPolynomial.pderiv_X_of_ne h10.symm, MvPolynomial.pderiv_X_of_ne h21]; ring,
    by simp [MvPolynomial.pderiv_X_of_ne h20.symm, MvPolynomial.pderiv_X_of_ne h21.symm]; ring⟩

/-- Every point on the affine line $(1/2, 1/2, t)$ is a common zero of `example2Polys3`. -/
theorem aeval_half_half_example2Polys3 (t : ℝ) :
    ∀ P ∈ example2Polys3, MvPolynomial.aeval ![1 / 2, 1 / 2, t] P = 0 := by
  obtain ⟨hd0, hd1, hd2⟩ := quarter_pderiv_example2Poly1
  obtain ⟨hb0, hb1, hb2⟩ := pderiv_example2Poly2
  rintro P (rfl | rfl | rfl)
  · rw [example2Poly1_eq]; simp; ring
  · rw [example2Poly2_eq]; simp; ring
  · rw [example2Poly3, Matrix.det_fin_three]
    dsimp [example2MatrixA3, example2MatrixA2, example2MatrixA1]
    rw [hd0, hd1, hd2, hb0, hb1, hb2]; simp; ring

/-- The common real zero locus of `example2Polys3` is infinite. -/
theorem infinite_example2Polys3_zeros :
    {u : Fin 3 → ℝ | ∀ P ∈ example2Polys3, MvPolynomial.aeval u P = 0}.Infinite :=
  Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ (![1 / 2, 1 / 2, (n : ℝ)] : Fin 3 → ℝ))
    (fun m n hmn ↦ by simpa using congr_fun hmn 2) fun n ↦ aeval_half_half_example2Polys3 (n : ℝ)

/-- Under any monomial order `m`, no subset `G ⊆ Ideal.span example2Polys3` satisfies
`m.HasPurePowerLeading G`. -/
theorem not_hasPurePowerLeading_example2Polys3 (m : MonomialOrder (Fin 3))
    {G : Set (MvPolynomial (Fin 3) ℚ)} (hG : G ⊆ Ideal.span example2Polys3) :
    ¬ m.HasPurePowerLeading G := fun hpure ↦
  infinite_example2Polys3_zeros (hpure.finite_setOf_forall_aeval_eq_zero_of_subset_span ℝ hG)

private abbrev ex2F1 : BivarPoly :=
  elimDeg2 (1 - 4 * A * B) (-4 * B - 4 * A + 16 * A * B) (-A + 2 * A * B)
    (-1 + 2 * B + 8 * A - 24 * A * B + 16 * A ^ 2 * B) (16 * A * B - 16 * A ^ 2) +
  elimDeg1 (1 - 4 * A * B) (-4 * B - 4 * A + 16 * A * B) (B + A - 8 * A * B + 16 * A ^ 2 * B ^ 2)
    (-2 * B - 2 * A + 24 * A * B - 16 * A * B ^ 2 - 16 * A ^ 2 * B)
private abbrev ex2F2 : BivarPoly :=
  elimDeg3 (1 - 4 * A * B) (-4 * B - 4 * A + 16 * A * B)
    (A - 6 * A ^ 2 + 20 * A ^ 2 * B - 32 * A ^ 2 * B ^ 2 - 16 * A ^ 3 * B + 32 * A ^ 3 * B ^ 2)
    (1 - 14 * A - 4 * A * B + 32 * A * B ^ 2 + 28 * A ^ 2 - 32 * A ^ 2 * B + 48 * A ^ 3 -
      64 * A ^ 3 * B + 128 * A ^ 3 * B ^ 2)
    (12 * A - 48 * A * B - 32 * A * B ^ 2 + 32 * A ^ 2 + 224 * A ^ 2 * B - 128 * A ^ 2 * B ^ 2 -
      224 * A ^ 3 - 128 * A ^ 3 * B) (32 * A * B - 96 * A ^ 2 + 256 * A ^ 3) +
  elimDeg1 (1 - 4 * A * B) (-4 * B - 4 * A + 16 * A * B)
    (4 * B + 4 * A - 64 * A * B + 40 * A * B ^ 2 + 40 * A ^ 2 * B + 224 * A ^ 2 * B ^ 2 -
      192 * A ^ 2 * B ^ 3 - 192 * A ^ 3 * B ^ 2)
    (-4 * B - 4 * A + 112 * A * B - 192 * A * B ^ 2 + 64 * A * B ^ 3 - 192 * A ^ 2 * B +
      256 * A ^ 2 * B ^ 2 + 64 * A ^ 3 * B)
private abbrev ex2G1 : BivarPoly :=
  elimDeg1 (1 - 4 * A * B) (-4 * A - 4 * B + 16 * A * B) (-A - B + 8 * A * B - 16 * A ^ 2 * B ^ 2)
    (2 * A + 2 * B - 24 * A * B + 16 * A ^ 2 * B + 16 * A * B ^ 2) +
  elimDeg2 (1 - 4 * A * B) (-4 * A - 4 * B + 16 * A * B) (B - 2 * A * B)
    (1 - 2 * A - 8 * B + 24 * A * B - 16 * A * B ^ 2) (-16 * A * B + 16 * B ^ 2)
private abbrev ex2G2 : BivarPoly :=
  elimDeg2 (1 - 4 * A * B) (-4 * A - 4 * B + 16 * A * B)
    (A + B - 14 * A * B + 12 * A ^ 2 * B - 6 * B ^ 2 + 28 * A * B ^ 2 + 32 * A ^ 2 * B ^ 2 -
      96 * A ^ 3 * B ^ 2 + 48 * A * B ^ 3 - 224 * A ^ 2 * B ^ 3 + 256 * A ^ 3 * B ^ 3)
    (-4 * A * B - 48 * A ^ 2 * B + 32 * A ^ 3 * B + 20 * B ^ 2 - 32 * A * B ^ 2 +
      224 * A ^ 2 * B ^ 2 - 16 * B ^ 3 - 64 * A * B ^ 3 - 128 * A ^ 2 * B ^ 3)
    (32 * A * B - 32 * A ^ 2 * B - 32 * B ^ 2 - 128 * A ^ 2 * B ^ 2 + 32 * B ^ 3 +
      128 * A * B ^ 3) +
  elimDeg3 (1 - 4 * A * B) (-4 * A - 4 * B + 16 * A * B) (4 * B - 4 * A * B)
    (4 - 4 * A - 64 * B + 112 * A * B + 40 * B ^ 2 - 192 * A * B ^ 2 + 64 * A * B ^ 3)
    (40 * B - 192 * A * B + 224 * B ^ 2 + 256 * A * B ^ 2 - 192 * B ^ 3)
    (64 * A * B - 192 * B ^ 2)

private lemma ex2_mem {P} (h : P ∈ example2Polys5) : P ∈ Ideal.span example2Polys5 :=
  Ideal.subset_span h
private lemma ex2F1_mem : bivarToMv 0 2 ex2F1 ∈ Ideal.span example2Polys5 := by
  rw [map_add]
  exact Ideal.add_mem _
    (elimDeg2_mem 0 2 1 example2Poly1 example2Poly2 (ex2_mem (by simp [example2Polys5]))
      (ex2_mem (by simp [example2Polys5])) (by rw [example2Poly1_eq]; simp; ring)
      (by rw [example2Poly2_eq]; simp; ring))
    (elimDeg1_mem 0 2 1 example2Poly1 example2Poly22 (ex2_mem (by simp [example2Polys5]))
      (ex2_mem (by simp [example2Polys5])) (by rw [example2Poly1_eq]; simp; ring)
      (by rw [example2Poly22_eq]; simp; ring))

private lemma ex2F2_mem : bivarToMv 0 2 ex2F2 ∈ Ideal.span example2Polys5 := by
  obtain ⟨hd0, hd1, hd2⟩ := quarter_pderiv_example2Poly1
  obtain ⟨hb0, hb1, hb2⟩ := pderiv_example2Poly2; obtain ⟨hc0, hc1, hc2⟩ := pderiv_example2Poly22
  rw [map_add]
  refine Ideal.add_mem _
    (elimDeg3_mem 0 2 1 example2Poly1 example2Poly3 (ex2_mem (by simp [example2Polys5]))
      (ex2_mem (by simp [example2Polys5])) (by rw [example2Poly1_eq]; simp; ring) ?_)
    (elimDeg1_mem 0 2 1 example2Poly1 example2Poly32 (ex2_mem (by simp [example2Polys5]))
      (ex2_mem (by simp [example2Polys5])) (by rw [example2Poly1_eq]; simp; ring) ?_)
  · rw [example2Poly3, Matrix.det_fin_three]
    dsimp [example2MatrixA3, example2MatrixA2, example2MatrixA1]
    rw [hd0, hd1, hd2, hb0, hb1, hb2]; simp; ring
  · rw [example2Poly32, Matrix.det_fin_three]
    dsimp [example2MatrixA32, example2MatrixA22, example2MatrixA1]
    rw [hc0, hc1, hc2]; simp; ring

private lemma ex2G1_mem : bivarToMv 1 0 ex2G1 ∈ Ideal.span example2Polys5 := by
  rw [map_add]
  exact Ideal.add_mem _
    (elimDeg1_mem 1 0 2 example2Poly1 example2Poly2 (ex2_mem (by simp [example2Polys5]))
      (ex2_mem (by simp [example2Polys5])) (by rw [example2Poly1_eq]; simp; ring)
      (by rw [example2Poly2_eq]; simp; ring))
    (elimDeg2_mem 1 0 2 example2Poly1 example2Poly22 (ex2_mem (by simp [example2Polys5]))
      (ex2_mem (by simp [example2Polys5])) (by rw [example2Poly1_eq]; simp; ring)
      (by rw [example2Poly22_eq]; simp; ring))

private lemma ex2G2_mem : bivarToMv 1 0 ex2G2 ∈ Ideal.span example2Polys5 := by
  obtain ⟨hd0, hd1, hd2⟩ := quarter_pderiv_example2Poly1
  obtain ⟨hb0, hb1, hb2⟩ := pderiv_example2Poly2; obtain ⟨hc0, hc1, hc2⟩ := pderiv_example2Poly22
  rw [map_add]
  refine Ideal.add_mem _
    (elimDeg2_mem 1 0 2 example2Poly1 example2Poly3 (ex2_mem (by simp [example2Polys5]))
      (ex2_mem (by simp [example2Polys5])) (by rw [example2Poly1_eq]; simp; ring) ?_)
    (elimDeg3_mem 1 0 2 example2Poly1 example2Poly32 (ex2_mem (by simp [example2Polys5]))
      (ex2_mem (by simp [example2Polys5])) (by rw [example2Poly1_eq]; simp; ring) ?_)
  · rw [example2Poly3, Matrix.det_fin_three]
    dsimp [example2MatrixA3, example2MatrixA2, example2MatrixA1]
    rw [hd0, hd1, hd2, hb0, hb1, hb2]; simp; ring
  · rw [example2Poly32, Matrix.det_fin_three]
    dsimp [example2MatrixA32, example2MatrixA22, example2MatrixA1]
    rw [hc0, hc1, hc2]; simp; ring

private lemma forall_exists_aeval_X_mem_example2Polys5 (i : Fin 3) :
    ∃ P : Polynomial ℚ, P ≠ 0 ∧ Polynomial.aeval (MvPolynomial.X i) P ∈
      Ideal.span example2Polys5 := by
  fin_cases i
  · exact exists_aeval_X_mem_of_bivar_bezout 0 2 (m := 3) (n := 5) (d := 16169090063040)
      (by dsimp [ex2F1, elimDeg1, elimDeg2, A, B]; compute_degree!)
      (by dsimp [ex2F2, elimDeg1, elimDeg3, A, B]; compute_degree!)
      ex2F1_mem ex2F2_mem (30 - 450 * Xq - 180 * Xq ^ 2 + 1920 * Xq ^ 3)
      (940 + 17620 * Xq - 68784 * Xq ^ 2 + 187936 * Xq ^ 3 - 803840 * Xq ^ 4 + 798720 * Xq ^ 5)
      (257568279098 - 1396266392040 * Xq + 2788860219600 * Xq ^ 2 - 15735996121600 * Xq ^ 3 +
        17459941324800 * Xq ^ 4) (8980895415 - 478361550 * Xq - 41971012800 * Xq ^ 2)
  · exact exists_aeval_X_mem_of_bivar_bezout 1 0 (m := 4) (n := 6) (d := 3611542655808)
      (by dsimp [ex2G1, elimDeg1, elimDeg2, A, B]; compute_degree!)
      (by dsimp [ex2G2, elimDeg2, elimDeg3, A, B]; compute_degree!)
      ex2G1_mem ex2G2_mem (-6 + 114 * Xq - 324 * Xq ^ 2 - 528 * Xq ^ 3 + 1536 * Xq ^ 4)
      (-144 + 5920 * Xq - 28048 * Xq ^ 2 - 31136 * Xq ^ 3 + 347488 * Xq ^ 4 - 564736 * Xq ^ 5 +
        163840 * Xq ^ 6)
      (-2283543744840 + 40088326286056 * Xq - 23258091368864 * Xq ^ 2 -
        404006171360304 * Xq ^ 3 + 885011005503232 * Xq ^ 4 - 272415359713280 * Xq ^ 5)
      (70067498703 - 597599668794 * Xq - 371925866184 * Xq ^ 2 + 2553893997312 * Xq ^ 3)
  · exact exists_aeval_X_mem_of_bivar_bezout_swap 2 0 (m := 4) (n := 6) (d := 10484475900480)
      ex2F1_mem ex2F2_mem (6 - 114 * Xq + 324 * Xq ^ 2 + 528 * Xq ^ 3 - 1536 * Xq ^ 4)
      (-36 + 820 * Xq - 3360 * Xq ^ 2 + 54656 * Xq ^ 3 - 301952 * Xq ^ 4 + 761472 * Xq ^ 5 -
        753664 * Xq ^ 6)
      (7555845938022 - 9466878447152 * Xq + 398951299881152 * Xq ^ 2 -
        2613449462795904 * Xq ^ 3 + 7147436634635968 * Xq ^ 4 - 7367278129856512 * Xq ^ 5)
      (968072214657 - 3454124766630 * Xq - 4557747880632 * Xq ^ 2 + 15014833145088 * Xq ^ 3)

/-- Every Gröbner basis of `Ideal.span example2Polys5` under any monomial order contains a
pure-power leading monomial for each of the three species variables. -/
theorem hasPurePowerLeading_example2Polys5 {m : MonomialOrder (Fin 3)}
    {G : Set (MvPolynomial (Fin 3) ℚ)} (hG : m.IsGroebnerBasis G (Ideal.span example2Polys5)) :
    m.HasPurePowerLeading G :=
  hG.hasPurePowerLeading_of_forall_aeval_X_mem forall_exists_aeval_X_mem_example2Polys5

/-- The real common zero locus of the five-generator set `example2Polys5` is finite. -/
theorem finite_example2Polys5_zeros :
    {u : Fin 3 → ℝ | ∀ P ∈ example2Polys5, MvPolynomial.aeval u P = 0}.Finite :=
  (hasPurePowerLeading_example2Polys5
    (MonomialOrder.degLex.isGroebnerBasis_self (Ideal.span example2Polys5)))
    |>.finite_setOf_forall_aeval_eq_zero_of_subset_span ℝ subset_rfl

/-- **Three-species Example 2 constancy theorem**: every differentiable solution of
`localSteadyStateMatrix example2Diff example2Gamma (u x) *ᵥ u'(x) = 0` on `(a, b)` is constant
on `(a, b)`. -/
theorem const_of_localSteadyStateMatrix_mulVec_deriv_eq_zero_example2 {a b : ℝ}
    {u : ℝ → Fin 3 → ℝ} (hu : ∀ i, DifferentiableOn ℝ (fun y ↦ u y i) (Set.Ioo a b))
    (hode : ∀ x ∈ Set.Ioo a b, localSteadyStateMatrix example2Diff example2Gamma (u x) *ᵥ
      (fun i ↦ deriv (fun y ↦ u y i) x) = 0) :
    ∀ x ∈ Set.Ioo a b, ∀ y ∈ Set.Ioo a b, u x = u y := by
  have hmapA1 : ∀ w : Fin 3 → ℝ,
      (MvPolynomial.aeval (R := ℚ) w).toRingHom.mapMatrix example2MatrixA1 =
        localSteadyStateMatrix example2Diff example2Gamma w := fun w ↦ by
    ext i j; fin_cases i <;> fin_cases j <;> simp [example2MatrixA1, example2Diff, example2Gamma]
  have hA1 : ∀ x ∈ Set.Ioo a b, (fun i ↦ deriv (fun y ↦ u y i) x) ≠ 0 →
      ((MvPolynomial.aeval (R := ℚ) (u x)).toRingHom.mapMatrix example2MatrixA1) *ᵥ
        (fun i ↦ deriv (fun y ↦ u y i) x) = 0 := fun x hx _ ↦ by rw [hmapA1]; exact hode x hx
  have hvan1 : ∀ x ∈ Set.Ioo a b, (fun i ↦ deriv (fun y ↦ u y i) x) ≠ 0 →
      MvPolynomial.aeval (u x) example2Poly1 = 0 := fun x hx hne ↦
    aeval_det_eq_zero_of_mulVec_eq_zero hne (hA1 x hx hne)
  obtain ⟨hA2, hvan2⟩ := aeval_derived_det_eq_zero hu (1 / 4) example2MatrixA1 example2MatrixA2
    example2Poly2 0 1 (fun _ ↦ ⟨rfl, rfl, rfl⟩) hvan1 hA1
  obtain ⟨-, hvan3⟩ := aeval_derived_det_eq_zero hu 1 example2MatrixA2 example2MatrixA3
    example2Poly3 0 1 (fun j ↦ ⟨by simp [example2MatrixA3], rfl, rfl⟩) hvan2 hA2
  obtain ⟨hA22, hvan22⟩ := aeval_derived_det_eq_zero hu (1 / 4) example2MatrixA1 example2MatrixA22
    example2Poly22 0 2 (fun _ ↦ ⟨rfl, rfl, rfl⟩) hvan1 hA1
  obtain ⟨-, hvan32⟩ := aeval_derived_det_eq_zero hu 1 example2MatrixA22 example2MatrixA32
    example2Poly32 1 2 (fun j ↦ ⟨by simp [example2MatrixA32], rfl, rfl⟩) hvan22 hA22
  refine const_of_deriv_support_subset_finite hu finite_example2Polys5_zeros fun x hx hne P hP ↦ ?_
  rcases hP with rfl | rfl | rfl | rfl | rfl
  · exact hvan1 x hx hne
  · exact hvan2 x hx hne
  · exact hvan3 x hx hne
  · exact hvan22 x hx hne
  · exact hvan32 x hx hne

end Example2

end Papers.arxiv_2206_07398

end
