module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Tayyebi, Florian Dörfler, "Hybrid Angle
   Control and Almost Global Stability of Non-synchronous Hybrid AC/DC Power Grids",
   arXiv:2203.12256 (v1), https://arxiv.org/abs/2203.12256. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_12256.Model

/-!
# Closed-Loop Equilibria and Existence/Uniqueness Under Regulation (Assumption 1, Theorem 1)

Formalization of Section III.B (Assumption 1 and Eq. (9)) of
A. Tayyebi and F. Dörfler, *Hybrid Angle Control and Almost Global Stability of Non-synchronous
Hybrid AC/DC Power Grids* (`arXiv:2203.12256v1`):

1. **AC filter-and-line matrix `F` (`HybridGrid.acLinearMatrix`)**: the $6 \times 6$
   matrix for each AC subsystem $j \in \{1, \ldots, n\}$ coupling $(i_j, v_j, i_{\mathrm{g}, j})$
   at frequency $\omega$, proved strictly negative-definite on the symmetric part
   ($v^\top F v < 0$ for $v \neq 0$) and hence invertible (`acLinearMatrix_isUnit_det`).
2. **Unique non-angle equilibrium `y^\star` (`HybridGrid.refNonAngleEq`)**:
   explicit formula $i_{\mathrm{dc,n}}^\star = -R_{\mathrm{dc}}^{-1} B^\top v_{\mathrm{dc,r}}$,
   $i_{\mathrm{dc,g}}^\star = i_{\mathrm{dc,r}}$, $v_{\mathrm{dc}}^\star = v_{\mathrm{dc,r}}$,
   $(i^\star, v^\star, i_{\mathrm{g}}^\star) = F(\omega_{\mathrm{r}})^{-1} h$,
   $\omega_{\mathrm{g}}^\star = \omega_{\mathrm{r}}$, $T_{\mathrm{m}}^\star = T_{\mathrm{r}}$.
3. **Assumption 1 (`HybridGrid.IsRegulated`)**: algebraic balancing condition ensuring
   stationary frequency $\omega_{\mathrm{g}}^\star = \omega_{\mathrm{r}}$ and DC voltage
   $v_{\mathrm{dc}}^\star = v_{\mathrm{dc,r}}$ solve the $v_{\mathrm{dc}}$ and $\omega_{\mathrm{g}}$
   power-balance equations at equilibrium, together with constructive witness
   `HybridGrid.withBalancedReferences` and evaluation on `sampleTwoGrid`.
4. **Theorem 1 (`HybridGrid.mem_equilibriumSet_of_vectorField_eq_zero_of_regulated`)**:
   under `IsRegulated`, every point in $\Omega^\star$ (`equilibriumSet`, consisting of $2^n$
   disjoint points on $\mathbb{M}^n \times \mathbb{R}^{10n + m}$ differing only in their angles
   $\delta_j^\star \in \{\delta_{\mathrm{r},j}, \delta_{\mathrm{r},j} + 2\pi\}$ modulo $4\pi$)
   is an equilibrium, and conversely every equilibrium satisfying Assumption 1
   ($\omega_{\mathrm{g}} = \omega_{\mathrm{r}}$, $v_{\mathrm{dc}} = v_{\mathrm{dc,r}}$) lies in
   $\Omega^\star$ with non-angle coordinate equal to `refNonAngleEq`.

## Main declarations

* `HybridGrid.acLinearMatrix`, `HybridGrid.acLinearMatrix_quad_neg`
* `HybridGrid.refNonAngleEq`, `HybridGrid.IsRegulated`
* `HybridGrid.equilibriumSet`, `HybridGrid.liftedEquilibriumSet`,
  `HybridGrid.desiredEquilibrium`, `HybridGrid.undesiredEquilibriumSet`
* `HybridGrid.isEquilibrium_of_mem_liftedEquilibriumSet`
* `HybridGrid.mem_equilibriumSet_of_vectorField_eq_zero_of_regulated`
* `HybridGrid.exists_regulated_equilibrium_iff_isRegulated`,
  `HybridGrid.regulated_equilibrium_iff_mem_liftedEquilibriumSet`
* `HybridGrid.ncard_equilibriumSet_eq_two_pow`,
  `HybridGrid.dist_ge_two_pi_of_mem_liftedEquilibriumSet_ne`
* `HybridGrid.withBalancedReferences`, `HybridGrid.sampleTwoGridBalanced`,
  `HybridGrid.sampleTwoGridBalanced_refACVec_0`, `HybridGrid.sampleTwoGridBalanced_refACVec_1`

## Source correspondence

* `main.tex` (`arXiv:2203.12256v1`), Section III.B:
  - Assumption 1: `HybridGrid.IsRegulated`,
    `HybridGrid.exists_regulated_equilibrium_iff_isRegulated`,
    `HybridGrid.withBalancedReferences`.
  - Theorem 1 & Eq. (9): `HybridGrid.acLinearMatrix`,
    `HybridGrid.refNonAngleEq`, `HybridGrid.equilibriumSet`,
    `HybridGrid.isEquilibrium_of_mem_liftedEquilibriumSet`,
    `HybridGrid.mem_equilibriumSet_of_vectorField_eq_zero_of_regulated`,
    `HybridGrid.regulated_equilibrium_iff_mem_liftedEquilibriumSet`,
    `HybridGrid.ncard_equilibriumSet_eq_two_pow`.
-/

@[expose] public section

open Real
open scoped Matrix

namespace Papers.arxiv_2203_12256

open scoped Papers.arxiv_2203_12256

namespace HybridGrid

section ACMatrix

variable {n m : ℕ} (p : HybridGrid n m)

/-- The `6 × 6` per-grid AC filter-and-line matrix `F_j(ω)` from the proof of Theorem 1, acting on
`(i_j, v_j, i_{g,j}) ∈ (Fin 3 × Fin 2 → ℝ)`:
block rows for `(R_j, L_j)`, `(G_j, C_j)`, and `(R_{g,j}, L_{g,j})` coupled via `±I_2`. -/
def acLinearMatrix (j : Fin n) (ω : ℝ) :
    Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℝ :=
  Matrix.of fun r c ↦ match r.1, c.1 with
    | 0, 0 => if r.2 = c.2 then -p.R j else p.L j * ω * J2 r.2 c.2
    | 0, 1 => if r.2 = c.2 then -1 else 0
    | 1, 0 => if r.2 = c.2 then 1 else 0
    | 1, 1 => if r.2 = c.2 then -p.G j else p.C j * ω * J2 r.2 c.2
    | 1, 2 => if r.2 = c.2 then -1 else 0
    | 2, 1 => if r.2 = c.2 then 1 else 0
    | 2, 2 => if r.2 = c.2 then -p.Rg j else p.Lg j * ω * J2 r.2 c.2
    | _, _ => 0

@[simp] lemma acLinearMatrix_apply (j : Fin n) (ω : ℝ) (r c : Fin 3 × Fin 2) :
    p.acLinearMatrix j ω r c = match r.1, c.1 with
      | 0, 0 => if r.2 = c.2 then -p.R j else p.L j * ω * J2 r.2 c.2
      | 0, 1 => if r.2 = c.2 then -1 else 0
      | 1, 0 => if r.2 = c.2 then 1 else 0
      | 1, 1 => if r.2 = c.2 then -p.G j else p.C j * ω * J2 r.2 c.2
      | 1, 2 => if r.2 = c.2 then -1 else 0
      | 2, 1 => if r.2 = c.2 then 1 else 0
      | 2, 2 => if r.2 = c.2 then -p.Rg j else p.Lg j * ω * J2 r.2 c.2
      | _, _ => 0 := rfl

/-- Exact quadratic form of `F_j(ω)`: `wᵀ F_j(ω) w = -(R_j ‖w₀‖² + G_j ‖w₁‖² + R_{g,j} ‖w₂‖²)`,
because the cross blocks `±I_2` and the `J_2` rotation terms are skew-symmetric. -/
theorem acLinearMatrix_quad_eq (j : Fin n) (ω : ℝ) (w : Fin 3 × Fin 2 → ℝ) :
    w ⬝ᵥ (p.acLinearMatrix j ω *ᵥ w) =
      -(p.R j * (w (0, 0) ^ 2 + w (0, 1) ^ 2) +
        p.G j * (w (1, 0) ^ 2 + w (1, 1) ^ 2) +
        p.Rg j * (w (2, 0) ^ 2 + w (2, 1) ^ 2)) := by
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_three,
    Fin.sum_univ_two, acLinearMatrix, Matrix.of_apply, J2_zero_zero, J2_zero_one, J2_one_zero,
    J2_one_one]
  norm_num
  ring

/-- Strict negative definiteness `(1/2)(F + Fᵀ) ≺ 0`: `wᵀ F_j(ω) w < 0` for every `w ≠ 0`. -/
theorem acLinearMatrix_quad_neg (j : Fin n) (ω : ℝ) {w : Fin 3 × Fin 2 → ℝ} (hw : w ≠ 0) :
    w ⬝ᵥ (p.acLinearMatrix j ω *ᵥ w) < 0 := by
  rw [p.acLinearMatrix_quad_eq j ω w]
  have hpos : 0 < p.R j * (w (0, 0) ^ 2 + w (0, 1) ^ 2) +
      p.G j * (w (1, 0) ^ 2 + w (1, 1) ^ 2) +
      p.Rg j * (w (2, 0) ^ 2 + w (2, 1) ^ 2) := by
    have hR := p.hR j
    have hG := p.hG j
    have hRg := p.hRg j
    have hne : w (0, 0) ≠ 0 ∨ w (0, 1) ≠ 0 ∨ w (1, 0) ≠ 0 ∨
        w (1, 1) ≠ 0 ∨ w (2, 0) ≠ 0 ∨ w (2, 1) ≠ 0 := by
      by_contra h
      push Not at h
      apply hw
      ext ⟨a, b⟩
      fin_cases a <;> fin_cases b <;> simp [h]
    rcases hne with h | h | h | h | h | h
    · have : 0 < w (0, 0) ^ 2 := sq_pos_of_ne_zero h
      nlinarith [sq_nonneg (w (0, 1)), sq_nonneg (w (1, 0)), sq_nonneg (w (1, 1)),
        sq_nonneg (w (2, 0)), sq_nonneg (w (2, 1))]
    · have : 0 < w (0, 1) ^ 2 := sq_pos_of_ne_zero h
      nlinarith [sq_nonneg (w (0, 0)), sq_nonneg (w (1, 0)), sq_nonneg (w (1, 1)),
        sq_nonneg (w (2, 0)), sq_nonneg (w (2, 1))]
    · have : 0 < w (1, 0) ^ 2 := sq_pos_of_ne_zero h
      nlinarith [sq_nonneg (w (0, 0)), sq_nonneg (w (0, 1)), sq_nonneg (w (1, 1)),
        sq_nonneg (w (2, 0)), sq_nonneg (w (2, 1))]
    · have : 0 < w (1, 1) ^ 2 := sq_pos_of_ne_zero h
      nlinarith [sq_nonneg (w (0, 0)), sq_nonneg (w (0, 1)), sq_nonneg (w (1, 0)),
        sq_nonneg (w (2, 0)), sq_nonneg (w (2, 1))]
    · have : 0 < w (2, 0) ^ 2 := sq_pos_of_ne_zero h
      nlinarith [sq_nonneg (w (0, 0)), sq_nonneg (w (0, 1)), sq_nonneg (w (1, 0)),
        sq_nonneg (w (1, 1)), sq_nonneg (w (2, 1))]
    · have : 0 < w (2, 1) ^ 2 := sq_pos_of_ne_zero h
      nlinarith [sq_nonneg (w (0, 0)), sq_nonneg (w (0, 1)), sq_nonneg (w (1, 0)),
        sq_nonneg (w (1, 1)), sq_nonneg (w (2, 0))]
  linarith

/-- Therefore `F_j(ω)` has trivial kernel and is invertible
(`IsUnit (acLinearMatrix p j ω).det`). -/
theorem acLinearMatrix_isUnit_det (j : Fin n) (ω : ℝ) :
    IsUnit (p.acLinearMatrix j ω).det := by
  rw [isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨w, hw, hFw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hlt := p.acLinearMatrix_quad_neg j ω hw
  rw [hFw, dotProduct_zero] at hlt
  exact lt_irrefl 0 hlt

/-- Explicit `mulVec` formula for `F_j(ω) *ᵥ w`, matching rows 5–7 of `f` in
Eq. (8). -/
theorem acLinearMatrix_mulVec_eq (j : Fin n) (ω : ℝ) (w : Fin 3 × Fin 2 → ℝ) (a : Fin 2) :
    (p.acLinearMatrix j ω *ᵥ w) (0, a) =
        -(p.R j * w (0, a) - p.L j * ω * (J2 *ᵥ (fun b ↦ w (0, b))) a) - w (1, a) ∧
    (p.acLinearMatrix j ω *ᵥ w) (1, a) =
        w (0, a) - (p.G j * w (1, a) - p.C j * ω * (J2 *ᵥ (fun b ↦ w (1, b))) a) -
          w (2, a) ∧
    (p.acLinearMatrix j ω *ᵥ w) (2, a) =
        w (1, a) - (p.Rg j * w (2, a) - p.Lg j * ω * (J2 *ᵥ (fun b ↦ w (2, b))) a) := by
  fin_cases a <;>
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three,
      Fin.sum_univ_two, acLinearMatrix, Matrix.of_apply] <;>
    norm_num <;>
    exact ⟨by ring, by ring, by ring⟩

end ACMatrix

section EquilibriumDefs

variable {n m : ℕ} (p : HybridGrid n m)

/-- Right-hand vector `h_j` for the steady-state AC linear system `F_j(ω_{r,j}) u_j = h_j`
from the proof of Theorem 1: `h_j = (-m_j(δ_{r,j}) v_{dc,r,j}, 0, ψ_j ω_{r,j})`. -/
noncomputable def acRhs (j : Fin n) (δj : ℝ) : Fin 3 × Fin 2 → ℝ :=
  fun ab ↦ match ab.1 with
    | 0 => -(modVec p j δj ab.2 * p.vDcR j)
    | 1 => 0
    | 2 => psiVec p j ab.2 * p.omegaR j

@[simp] lemma acRhs_zero (j : Fin n) (δj : ℝ) (a : Fin 2) :
    p.acRhs j δj (0, a) = -(modVec p j δj a * p.vDcR j) := rfl

@[simp] lemma acRhs_one (j : Fin n) (δj : ℝ) (a : Fin 2) :
    p.acRhs j δj (1, a) = 0 := rfl

@[simp] lemma acRhs_two (j : Fin n) (δj : ℝ) (a : Fin 2) :
    p.acRhs j δj (2, a) = psiVec p j a * p.omegaR j := rfl

@[simp] lemma acRhs_add_two_pi (j : Fin n) (δj : ℝ) :
    p.acRhs j (δj + 2 * Real.pi) = p.acRhs j δj := by
  ext ⟨r, a⟩
  fin_cases r <;> simp

/-- Steady-state AC filter/line solution `(i_j^\star, v_j^\star, i_{g,j}^\star) =
F_j(\omega_{r,j})^{-1} h_j(\delta_{r,j})`. -/
noncomputable def refACVec (j : Fin n) : Fin 3 × Fin 2 → ℝ :=
  (p.acLinearMatrix j (p.omegaR j))⁻¹ *ᵥ p.acRhs j (p.deltaR j)

theorem acLinearMatrix_mulVec_refACVec (j : Fin n) :
    p.acLinearMatrix j (p.omegaR j) *ᵥ p.refACVec j = p.acRhs j (p.deltaR j) := by
  rw [refACVec, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (p.acLinearMatrix_isUnit_det j (p.omegaR j)), Matrix.one_mulVec]

theorem refACVec_eq_of_mulVec (j : Fin n) {v : Fin 3 × Fin 2 → ℝ}
    (hmul : p.acLinearMatrix j (p.omegaR j) *ᵥ v = p.acRhs j (p.deltaR j)) :
    p.refACVec j = v := by
  have hdet := p.acLinearMatrix_isUnit_det j (p.omegaR j)
  rw [refACVec, ← hmul, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

/-- Unique non-angle equilibrium `y^\star ∈ ℝ^{10n + m}` from Theorem 1
(`\eqref{eq:equilibrium set}`): `i_{dc,n}^\star = -R_{dc}^{-1} B^\top v_{dc,r}`,
`i_{dc,g}^\star = i_{dc,r}`, `v_{dc}^\star = v_{dc,r}`,
`(i^\star, v^\star, i_g^\star) = F(\omega_r)^{-1} h`, `\omega_g^\star = \omega_r`,
`T_m^\star = T_r`. -/
noncomputable def refNonAngleEq : NonAngleState n m :=
  mkNonAngle
    (fun k ↦ -((p.Rdc k)⁻¹ * (p.Bᵀ *ᵥ p.vDcR) k))
    p.iDcR
    p.vDcR
    (fun j a ↦ p.refACVec j (0, a))
    (fun j a ↦ p.refACVec j (1, a))
    (fun j a ↦ p.refACVec j (2, a))
    p.omegaR
    p.Tr

@[simp] lemma iDcNOf_refNonAngleEq (k : Fin m) :
    iDcNOf p.refNonAngleEq k = -((p.Rdc k)⁻¹ * (p.Bᵀ *ᵥ p.vDcR) k) := rfl

@[simp] lemma iDcGOf_refNonAngleEq (j : Fin n) : iDcGOf p.refNonAngleEq j = p.iDcR j := rfl
@[simp] lemma vDcOf_refNonAngleEq (j : Fin n) : vDcOf p.refNonAngleEq j = p.vDcR j := rfl
@[simp] lemma iFiltOf_refNonAngleEq (j : Fin n) (a : Fin 2) :
    iFiltOf p.refNonAngleEq j a = p.refACVec j (0, a) := rfl
@[simp] lemma vFiltOf_refNonAngleEq (j : Fin n) (a : Fin 2) :
    vFiltOf p.refNonAngleEq j a = p.refACVec j (1, a) := rfl
@[simp] lemma iGridOf_refNonAngleEq (j : Fin n) (a : Fin 2) :
    iGridOf p.refNonAngleEq j a = p.refACVec j (2, a) := rfl
@[simp] lemma omegaGOf_refNonAngleEq (j : Fin n) : omegaGOf p.refNonAngleEq j = p.omegaR j := rfl
@[simp] lemma TmOf_refNonAngleEq (j : Fin n) : TmOf p.refNonAngleEq j = p.Tr j := rfl

/-- **Assumption 1 (Frequency and DC voltage regulation)**:
the reference injections `i_{dc,r}` and `T_r` balance the steady-state DC-link and AC
frequency power equations at `(ω_r, v_{dc,r})`, so that `(δ_r, y^\star)` is an equilibrium of
Eq. (8). -/
def IsRegulated : Prop :=
  (∀ j : Fin n,
    p.iDcR j + (p.B *ᵥ (fun k ↦ -((p.Rdc k)⁻¹ * (p.Bᵀ *ᵥ p.vDcR) k))) j -
      p.Gdc j * p.vDcR j - (modVec p j (p.deltaR j) ⬝ᵥ (fun a ↦ p.refACVec j (0, a))) = 0) ∧
  (∀ j : Fin n,
    p.Tr j - p.Df j * p.omegaR j + (psiVec p j ⬝ᵥ (fun a ↦ p.refACVec j (2, a))) = 0)

lemma isRegulated_def :
    p.IsRegulated =
      ((∀ j : Fin n,
        p.iDcR j + (p.B *ᵥ (fun k ↦ -((p.Rdc k)⁻¹ * (p.Bᵀ *ᵥ p.vDcR) k))) j -
          p.Gdc j * p.vDcR j -
          (modVec p j (p.deltaR j) ⬝ᵥ (fun a ↦ p.refACVec j (0, a))) = 0) ∧
      (∀ j : Fin n,
        p.Tr j - p.Df j * p.omegaR j +
          (psiVec p j ⬝ᵥ (fun a ↦ p.refACVec j (2, a))) = 0)) := rfl

@[simp, grind =] lemma isRegulated_iff :
    p.IsRegulated ↔
      (∀ j : Fin n,
        p.iDcR j + (p.B *ᵥ (fun k ↦ -((p.Rdc k)⁻¹ * (p.Bᵀ *ᵥ p.vDcR) k))) j -
          p.Gdc j * p.vDcR j -
          (modVec p j (p.deltaR j) ⬝ᵥ (fun a ↦ p.refACVec j (0, a))) = 0) ∧
      (∀ j : Fin n,
        p.Tr j - p.Df j * p.omegaR j +
          (psiVec p j ⬝ᵥ (fun a ↦ p.refACVec j (2, a))) = 0) := Iff.rfl

/-- Lifted equilibrium set in `FullState n m`: angles satisfy `δ_j ≡ δ_{r,j} (mod 2π)` (so modulo
`4π` each coordinate lies in `{δ_{r,j}, δ_{r,j} + 2π}`) and `nonAnglePart x = refNonAngleEq`. -/
def liftedEquilibriumSet : Set (FullState n m) :=
  {x : FullState n m |
    (∀ j : Fin n, ∃ k : ℤ, deltaOf x j = p.deltaR j + (k : ℝ) * (2 * Real.pi)) ∧
    nonAnglePart x = p.refNonAngleEq}

lemma liftedEquilibriumSet_def :
    p.liftedEquilibriumSet =
      {x : FullState n m |
        (∀ j : Fin n, ∃ k : ℤ, deltaOf x j = p.deltaR j + (k : ℝ) * (2 * Real.pi)) ∧
        nonAnglePart x = p.refNonAngleEq} := rfl

@[simp, grind =] lemma mem_liftedEquilibriumSet_iff {x : FullState n m} :
    x ∈ p.liftedEquilibriumSet ↔
      (∀ j : Fin n, ∃ k : ℤ, deltaOf x j = p.deltaR j + (k : ℝ) * (2 * Real.pi)) ∧
      nonAnglePart x = p.refNonAngleEq := Iff.rfl

/-- The closed-loop equilibrium set `Ω^\star ⊂ 𝕄^n × ℝ^{10n + m}` from Eq. (9):
`Ω^\star = {([δ^\star], y^\star) | δ^\star_j ∈ {δ_{r,j}, δ_{r,j} + 2π}}`. -/
def equilibriumSet : Set (StateManifold n m) :=
  {z : StateManifold n m |
    ∃ δ : Fin n → ℝ, (∀ j : Fin n, δ j = p.deltaR j ∨ δ j = p.deltaR j + 2 * Real.pi) ∧
      z = projectState (toFullState δ p.refNonAngleEq)}

lemma equilibriumSet_def :
    p.equilibriumSet =
      {z : StateManifold n m |
        ∃ δ : Fin n → ℝ, (∀ j : Fin n, δ j = p.deltaR j ∨ δ j = p.deltaR j + 2 * Real.pi) ∧
          z = projectState (toFullState δ p.refNonAngleEq)} := rfl

lemma mem_equilibriumSet_iff {z : StateManifold n m} :
    z ∈ p.equilibriumSet ↔
      ∃ δ : Fin n → ℝ, (∀ j : Fin n, δ j = p.deltaR j ∨ δ j = p.deltaR j + 2 * Real.pi) ∧
        z = projectState (toFullState δ p.refNonAngleEq) := Iff.rfl

/-- Desired stable equilibrium `x^\star_s = ([δ_r], y^\star) ∈ Ω^\star`. -/
noncomputable def desiredEquilibrium : StateManifold n m :=
  projectState (toFullState p.deltaR p.refNonAngleEq)

/-- Lifted desired equilibrium `(δ_r, y^\star) ∈ FullState n m`. -/
noncomputable def liftedDesiredEquilibrium : FullState n m :=
  toFullState p.deltaR p.refNonAngleEq

@[simp] lemma deltaOf_liftedDesiredEquilibrium (j : Fin n) :
    deltaOf p.liftedDesiredEquilibrium j = p.deltaR j := rfl

@[simp] lemma nonAnglePart_liftedDesiredEquilibrium :
    nonAnglePart p.liftedDesiredEquilibrium = p.refNonAngleEq :=
  nonAnglePart_toFullState p.deltaR p.refNonAngleEq

@[simp] lemma projectState_liftedDesiredEquilibrium :
    projectState p.liftedDesiredEquilibrium = p.desiredEquilibrium := rfl

/-- The remaining equilibria `Ω^\star_u = Ω^\star \ {x^\star_s}`. -/
noncomputable def undesiredEquilibriumSet : Set (StateManifold n m) :=
  p.equilibriumSet \ {p.desiredEquilibrium}

lemma undesiredEquilibriumSet_def :
    p.undesiredEquilibriumSet = p.equilibriumSet \ {p.desiredEquilibrium} := rfl

@[simp, grind =] lemma mem_undesiredEquilibriumSet_iff {z : StateManifold n m} :
    z ∈ p.undesiredEquilibriumSet ↔ z ∈ p.equilibriumSet ∧ z ≠ p.desiredEquilibrium := Iff.rfl

theorem desiredEquilibrium_mem_equilibriumSet :
    p.desiredEquilibrium ∈ p.equilibriumSet :=
  ⟨p.deltaR, fun _ ↦ Or.inl rfl, rfl⟩

theorem liftedDesiredEquilibrium_mem_liftedEquilibriumSet :
    p.liftedDesiredEquilibrium ∈ p.liftedEquilibriumSet :=
  ⟨fun j ↦ ⟨0, by simp⟩, by simp⟩

theorem shiftAngle_mem_liftedEquilibriumSet_iff (k : Fin n → ℤ) (x : FullState n m) :
    shiftAngle k x ∈ p.liftedEquilibriumSet ↔ x ∈ p.liftedEquilibriumSet := by
  simp only [mem_liftedEquilibriumSet_iff, deltaOf_shiftAngle, nonAnglePart_shiftAngle,
    and_congr_left_iff]
  intro _
  refine forall_congr' fun j ↦ ⟨?_, ?_⟩
  · rintro ⟨m, hm⟩
    exact ⟨m - 2 * k j, by push_cast; linarith⟩
  · rintro ⟨m, hm⟩
    exact ⟨m + 2 * k j, by push_cast; linarith⟩

theorem projectState_mem_equilibriumSet_iff (x : FullState n m) :
    projectState x ∈ p.equilibriumSet ↔ x ∈ p.liftedEquilibriumSet := by
  constructor
  · rintro ⟨δ, hδ, hproj⟩
    rw [projectState_eq_iff] at hproj
    refine ⟨fun j ↦ ?_, hproj.1⟩
    obtain ⟨m_j, hm_j⟩ := hproj.2 j
    rcases hδ j with h0 | h2
    · refine ⟨2 * m_j, ?_⟩
      simp only [deltaOf_toFullState] at hm_j
      push_cast
      linarith
    · refine ⟨2 * m_j + 1, ?_⟩
      simp only [deltaOf_toFullState] at hm_j
      push_cast
      linarith
  · rintro ⟨hδ, hy⟩
    let δ' : Fin n → ℝ := fun j ↦
      if Even (Classical.choose (hδ j)) then p.deltaR j else p.deltaR j + 2 * Real.pi
    refine ⟨δ', fun j ↦ ?_, ?_⟩
    · dsimp [δ']; split_ifs <;> [left; right] <;> rfl
    · rw [projectState_eq_iff]
      refine ⟨hy, fun j ↦ ?_⟩
      have hspec := Classical.choose_spec (hδ j)
      set k := Classical.choose (hδ j)
      rcases Int.even_or_odd k with ⟨q, hq⟩ | ⟨q, hq⟩
      · have hev : Even k := ⟨q, hq⟩
        refine ⟨q, ?_⟩
        rw [deltaOf_toFullState]
        dsimp only [δ']
        split_ifs with h
        · have hkq : (k : ℝ) = 2 * (q : ℝ) := by exact_mod_cast (by omega : k = 2 * q)
          rw [hkq] at hspec
          linarith
        · exact absurd hev h
      · have hodd : ¬ Even k := by
          rw [Int.not_even_iff_odd]; exact ⟨q, hq⟩
        refine ⟨q, ?_⟩
        rw [deltaOf_toFullState]
        dsimp only [δ']
        split_ifs with h
        · exact absurd h hodd
        · have hkq : (k : ℝ) = 2 * (q : ℝ) + 1 := by exact_mod_cast hq
          rw [hkq] at hspec
          linarith

end EquilibriumDefs

section Theorem1

variable {n m : ℕ} (p : HybridGrid n m)

/-- Every point in `liftedEquilibriumSet` (and hence every lift of `Ω^\star`) is an equilibrium
of Eq. (8) whenever `p.IsRegulated` holds. -/
theorem isEquilibrium_of_mem_liftedEquilibriumSet (hreg : p.IsRegulated)
    {x : FullState n m} (hx : x ∈ p.liftedEquilibriumSet) :
    p.vectorField x = 0 := by
  rw [vectorField_eq_zero_iff]
  obtain ⟨hδ, hy⟩ := hx
  have hsin : ∀ j : Fin n, Real.sin ((deltaOf x j - p.deltaR j) / 2) = 0 := fun j ↦ by
    obtain ⟨k, hk⟩ := hδ j
    have : (deltaOf x j - p.deltaR j) / 2 = (k : ℝ) * Real.pi := by linarith
    rw [this, Real.sin_int_mul_pi]
  have hmod : ∀ j : Fin n, modVec p j (deltaOf x j) = modVec p j (p.deltaR j) := fun j ↦ by
    obtain ⟨k, hk⟩ := hδ j
    rw [hk, modVec_add_int_mul_two_pi]
  ext idx
  rcases idx with j | idx
  · change p.omegaR j + p.eta j * (vDcOf (nonAnglePart x) j - p.vDcR j) -
        p.gamma j * Real.sin ((deltaOf x j - p.deltaR j) / 2) - omegaGOf (nonAnglePart x) j = 0
    rw [hy, hsin j]
    simp [refNonAngleEq]
  · cases idx with
    | iDcN k =>
      change -((p.Bᵀ *ᵥ vDcOf (nonAnglePart x)) k) - p.Rdc k * iDcNOf (nonAnglePart x) k = 0
      rw [hy]
      have hvdc_eq : vDcOf p.refNonAngleEq = p.vDcR := rfl
      have hidcn_eq : iDcNOf p.refNonAngleEq k = -((p.Rdc k)⁻¹ * (p.Bᵀ *ᵥ p.vDcR) k) := rfl
      rw [hvdc_eq, hidcn_eq]
      have hR := (p.hRdc k).ne'
      field_simp
      ring
    | iDcG j =>
      change p.iDcR j - p.kappaDc j * (vDcOf (nonAnglePart x) j - p.vDcR j) -
          iDcGOf (nonAnglePart x) j = 0
      rw [hy]
      simp [refNonAngleEq]
    | vDc j =>
      change iDcGOf (nonAnglePart x) j + (p.B *ᵥ iDcNOf (nonAnglePart x)) j -
          p.Gdc j * vDcOf (nonAnglePart x) j -
          (modVec p j (deltaOf x j) ⬝ᵥ iFiltOf (nonAnglePart x) j) = 0
      rw [hy, hmod j]
      have hidcn_eq : iDcNOf p.refNonAngleEq =
          fun k ↦ -((p.Rdc k)⁻¹ * (p.Bᵀ *ᵥ p.vDcR) k) := rfl
      have hvdc_eq : vDcOf p.refNonAngleEq j = p.vDcR j := rfl
      have hidcg_eq : iDcGOf p.refNonAngleEq j = p.iDcR j := rfl
      have hifilt_eq : iFiltOf p.refNonAngleEq j = fun a ↦ p.refACVec j (0, a) := rfl
      rw [hidcg_eq, hidcn_eq, hvdc_eq, hifilt_eq]
      exact hreg.1 j
    | iFilt j a =>
      have hAC := (p.acLinearMatrix_mulVec_eq j (p.omegaR j) (p.refACVec j) a).1
      have hF : (p.acLinearMatrix j (p.omegaR j) *ᵥ p.refACVec j) (0, a) =
          -(modVec p j (p.deltaR j) a * p.vDcR j) := by
        rw [p.acLinearMatrix_mulVec_refACVec j]; rfl
      change modVec p j (deltaOf x j) a * vDcOf (nonAnglePart x) j -
          (p.R j * iFiltOf (nonAnglePart x) j a -
            p.L j * omegaGOf (nonAnglePart x) j * (J2 *ᵥ iFiltOf (nonAnglePart x) j) a) -
          vFiltOf (nonAnglePart x) j a = 0
      rw [hy, hmod j]
      have hvdc_eq : vDcOf p.refNonAngleEq j = p.vDcR j := rfl
      have hifilt_eq : iFiltOf p.refNonAngleEq j = fun b ↦ p.refACVec j (0, b) := rfl
      have hvfilt_eq : vFiltOf p.refNonAngleEq j a = p.refACVec j (1, a) := rfl
      have homega_eq : omegaGOf p.refNonAngleEq j = p.omegaR j := rfl
      rw [hvdc_eq, hifilt_eq, hvfilt_eq, homega_eq]
      linarith
    | vFilt j a =>
      have hAC := (p.acLinearMatrix_mulVec_eq j (p.omegaR j) (p.refACVec j) a).2.1
      have hF : (p.acLinearMatrix j (p.omegaR j) *ᵥ p.refACVec j) (1, a) = 0 := by
        rw [p.acLinearMatrix_mulVec_refACVec j]; rfl
      change iFiltOf (nonAnglePart x) j a -
          (p.G j * vFiltOf (nonAnglePart x) j a -
            p.C j * omegaGOf (nonAnglePart x) j * (J2 *ᵥ vFiltOf (nonAnglePart x) j) a) -
          iGridOf (nonAnglePart x) j a = 0
      rw [hy]
      have hifilt_eq : iFiltOf p.refNonAngleEq j a = p.refACVec j (0, a) := rfl
      have hvfilt_eq : vFiltOf p.refNonAngleEq j = fun b ↦ p.refACVec j (1, b) := rfl
      have higrid_eq : iGridOf p.refNonAngleEq j a = p.refACVec j (2, a) := rfl
      have homega_eq : omegaGOf p.refNonAngleEq j = p.omegaR j := rfl
      rw [hifilt_eq, hvfilt_eq, higrid_eq, homega_eq]
      linarith
    | iGrid j a =>
      have hAC := (p.acLinearMatrix_mulVec_eq j (p.omegaR j) (p.refACVec j) a).2.2
      have hF : (p.acLinearMatrix j (p.omegaR j) *ᵥ p.refACVec j) (2, a) =
          psiVec p j a * p.omegaR j := by
        rw [p.acLinearMatrix_mulVec_refACVec j]; rfl
      change vFiltOf (nonAnglePart x) j a -
          (p.Rg j * iGridOf (nonAnglePart x) j a -
            p.Lg j * omegaGOf (nonAnglePart x) j * (J2 *ᵥ iGridOf (nonAnglePart x) j) a) -
          psiVec p j a * omegaGOf (nonAnglePart x) j = 0
      rw [hy]
      have hvfilt_eq : vFiltOf p.refNonAngleEq j a = p.refACVec j (1, a) := rfl
      have higrid_eq : iGridOf p.refNonAngleEq j = fun b ↦ p.refACVec j (2, b) := rfl
      have homega_eq : omegaGOf p.refNonAngleEq j = p.omegaR j := rfl
      rw [hvfilt_eq, higrid_eq, homega_eq]
      linarith
    | omegaG j =>
      change TmOf (nonAnglePart x) j - p.Df j * omegaGOf (nonAnglePart x) j -
          p.Dd j * (omegaGOf (nonAnglePart x) j - p.omegaR j) +
          (psiVec p j ⬝ᵥ iGridOf (nonAnglePart x) j) = 0
      rw [hy]
      have htm_eq : TmOf p.refNonAngleEq j = p.Tr j := rfl
      have homega_eq : omegaGOf p.refNonAngleEq j = p.omegaR j := rfl
      have higrid_eq : iGridOf p.refNonAngleEq j = fun a ↦ p.refACVec j (2, a) := rfl
      rw [htm_eq, homega_eq, higrid_eq, sub_self, mul_zero, sub_zero]
      exact hreg.2 j
    | Tm j =>
      change p.Tr j - p.kappaG j * (omegaGOf (nonAnglePart x) j - p.omegaR j) -
          TmOf (nonAnglePart x) j = 0
      rw [hy]
      simp [refNonAngleEq]

/-- **Theorem 1 (Existence and uniqueness under Assumption 1)**:
any equilibrium `x` of Eq. (8) satisfying Assumption 1 (`ω_g = ω_r` and
`v_{dc} = v_{dc,r}`) belongs to `liftedEquilibriumSet`, and hence its projection on
`𝕄^n × ℝ^{10n + m}` belongs to `Ω^\star` (`equilibriumSet`) with non-angle state uniquely
determined by `refNonAngleEq`. -/
theorem mem_liftedEquilibriumSet_of_vectorField_eq_zero_of_regulated
    {x : FullState n m} (hxeq : p.vectorField x = 0)
    (homega : omegaGOf (nonAnglePart x) = p.omegaR)
    (hvdc : vDcOf (nonAnglePart x) = p.vDcR) :
    x ∈ p.liftedEquilibriumSet := by
  rw [vectorField_eq_zero_iff] at hxeq
  have hcoord : ∀ idx : FullIdx n m, p.f x idx = 0 := fun idx ↦ by
    rw [hxeq]; rfl
  have hδ : ∀ j : Fin n, ∃ k : ℤ, deltaOf x j = p.deltaR j + (k : ℝ) * (2 * Real.pi) := by
    intro j
    have h0 := hcoord (Sum.inl j)
    have h0' : p.omegaR j + p.eta j * (vDcOf (nonAnglePart x) j - p.vDcR j) -
        p.gamma j * Real.sin ((deltaOf x j - p.deltaR j) / 2) -
        omegaGOf (nonAnglePart x) j = 0 := h0
    rw [hvdc, homega] at h0'
    have hsin0 : Real.sin ((deltaOf x j - p.deltaR j) / 2) = 0 := by
      have : p.gamma j * Real.sin ((deltaOf x j - p.deltaR j) / 2) = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left (p.hgamma j).ne'
    rw [Real.sin_eq_zero_iff] at hsin0
    obtain ⟨k, hk⟩ := hsin0
    exact ⟨k, by linarith⟩
  have hmod : ∀ j : Fin n, modVec p j (deltaOf x j) = modVec p j (p.deltaR j) := fun j ↦ by
    obtain ⟨k, hk⟩ := hδ j
    rw [hk, modVec_add_int_mul_two_pi]
  have hidcn : ∀ k : Fin m, iDcNOf (nonAnglePart x) k =
      -((p.Rdc k)⁻¹ * (p.Bᵀ *ᵥ p.vDcR) k) := fun k ↦ by
    have hk := hcoord (Sum.inr (.iDcN k))
    have hk' : -((p.Bᵀ *ᵥ vDcOf (nonAnglePart x)) k) - p.Rdc k * iDcNOf (nonAnglePart x) k = 0 := hk
    rw [hvdc] at hk'
    have hR := (p.hRdc k).ne'
    have hmul : p.Rdc k * iDcNOf (nonAnglePart x) k = -((p.Bᵀ *ᵥ p.vDcR) k) := by linarith
    calc iDcNOf (nonAnglePart x) k = (p.Rdc k)⁻¹ * (p.Rdc k * iDcNOf (nonAnglePart x) k) := by
          field_simp
      _ = (p.Rdc k)⁻¹ * (-((p.Bᵀ *ᵥ p.vDcR) k)) := by rw [hmul]
      _ = -((p.Rdc k)⁻¹ * (p.Bᵀ *ᵥ p.vDcR) k) := by ring
  have hidcg : ∀ j : Fin n, iDcGOf (nonAnglePart x) j = p.iDcR j := fun j ↦ by
    have hj := hcoord (Sum.inr (.iDcG j))
    have hj' : p.iDcR j - p.kappaDc j * (vDcOf (nonAnglePart x) j - p.vDcR j) -
        iDcGOf (nonAnglePart x) j = 0 := hj
    rw [hvdc] at hj'
    linarith
  have hTm : ∀ j : Fin n, TmOf (nonAnglePart x) j = p.Tr j := fun j ↦ by
    have hj := hcoord (Sum.inr (.Tm j))
    have hj' : p.Tr j - p.kappaG j * (omegaGOf (nonAnglePart x) j - p.omegaR j) -
        TmOf (nonAnglePart x) j = 0 := hj
    rw [homega] at hj'
    linarith
  have hAC : ∀ j : Fin n,
      (fun ab : Fin 3 × Fin 2 ↦ match ab.1 with
        | 0 => iFiltOf (nonAnglePart x) j ab.2
        | 1 => vFiltOf (nonAnglePart x) j ab.2
        | 2 => iGridOf (nonAnglePart x) j ab.2) = p.refACVec j := by
    intro j
    let u : Fin 3 × Fin 2 → ℝ := fun ab ↦ match ab.1 with
      | 0 => iFiltOf (nonAnglePart x) j ab.2
      | 1 => vFiltOf (nonAnglePart x) j ab.2
      | 2 => iGridOf (nonAnglePart x) j ab.2
    have hFu : p.acLinearMatrix j (p.omegaR j) *ᵥ u = p.acRhs j (p.deltaR j) := by
      ext ⟨r, a⟩
      have heq := p.acLinearMatrix_mulVec_eq j (p.omegaR j) u a
      fin_cases r
      · have hrow := hcoord (Sum.inr (.iFilt j a))
        have hrow' : modVec p j (deltaOf x j) a * vDcOf (nonAnglePart x) j -
            (p.R j * iFiltOf (nonAnglePart x) j a -
              p.L j * omegaGOf (nonAnglePart x) j * (J2 *ᵥ iFiltOf (nonAnglePart x) j) a) -
            vFiltOf (nonAnglePart x) j a = 0 := hrow
        rw [hvdc, homega, hmod j] at hrow'
        have heq0 : (p.acLinearMatrix j (p.omegaR j) *ᵥ u) (0, a) =
            -(p.R j * iFiltOf (nonAnglePart x) j a -
              p.L j * p.omegaR j * (J2 *ᵥ iFiltOf (nonAnglePart x) j) a) -
              vFiltOf (nonAnglePart x) j a := heq.1
        change (p.acLinearMatrix j (p.omegaR j) *ᵥ u) (0, a) =
            -(modVec p j (p.deltaR j) a * p.vDcR j)
        linarith
      · have hrow := hcoord (Sum.inr (.vFilt j a))
        have hrow' : iFiltOf (nonAnglePart x) j a -
            (p.G j * vFiltOf (nonAnglePart x) j a -
              p.C j * omegaGOf (nonAnglePart x) j * (J2 *ᵥ vFiltOf (nonAnglePart x) j) a) -
            iGridOf (nonAnglePart x) j a = 0 := hrow
        rw [homega] at hrow'
        have heq1 : (p.acLinearMatrix j (p.omegaR j) *ᵥ u) (1, a) =
            iFiltOf (nonAnglePart x) j a -
              (p.G j * vFiltOf (nonAnglePart x) j a -
                p.C j * p.omegaR j * (J2 *ᵥ vFiltOf (nonAnglePart x) j) a) -
              iGridOf (nonAnglePart x) j a := heq.2.1
        dsimp [acRhs]
        linarith
      · have hrow := hcoord (Sum.inr (.iGrid j a))
        have hrow' : vFiltOf (nonAnglePart x) j a -
            (p.Rg j * iGridOf (nonAnglePart x) j a -
              p.Lg j * omegaGOf (nonAnglePart x) j * (J2 *ᵥ iGridOf (nonAnglePart x) j) a) -
            psiVec p j a * omegaGOf (nonAnglePart x) j = 0 := hrow
        rw [homega] at hrow'
        have heq2 : (p.acLinearMatrix j (p.omegaR j) *ᵥ u) (2, a) =
            vFiltOf (nonAnglePart x) j a -
              (p.Rg j * iGridOf (nonAnglePart x) j a -
                p.Lg j * p.omegaR j * (J2 *ᵥ iGridOf (nonAnglePart x) j) a) := heq.2.2
        dsimp [acRhs]
        linarith
    calc u = (p.acLinearMatrix j (p.omegaR j))⁻¹ *ᵥ
          (p.acLinearMatrix j (p.omegaR j) *ᵥ u) := by
            rw [Matrix.mulVec_mulVec,
              Matrix.nonsing_inv_mul _ (p.acLinearMatrix_isUnit_det j (p.omegaR j)),
              Matrix.one_mulVec]
      _ = p.refACVec j := by rw [hFu]; rfl
  refine ⟨hδ, ?_⟩
  ext idx
  cases idx with
  | iDcN k => exact hidcn k
  | iDcG j => exact hidcg j
  | vDc j => exact congrFun hvdc j
  | iFilt j a => exact congrFun (hAC j) (0, a)
  | vFilt j a => exact congrFun (hAC j) (1, a)
  | iGrid j a => exact congrFun (hAC j) (2, a)
  | omegaG j => exact congrFun homega j
  | Tm j => exact hTm j

/-- Manifold version of Theorem 1: under Assumption 1 (`ω_g = ω_r`, `v_{dc} = v_{dc,r}`), any
equilibrium `x` projects into `Ω^\star` (`equilibriumSet`). -/
theorem mem_equilibriumSet_of_vectorField_eq_zero_of_regulated
    {x : FullState n m} (hxeq : p.vectorField x = 0)
    (homega : omegaGOf (nonAnglePart x) = p.omegaR)
    (hvdc : vDcOf (nonAnglePart x) = p.vDcR) :
    projectState x ∈ p.equilibriumSet :=
  (p.projectState_mem_equilibriumSet_iff x).mpr
    (p.mem_liftedEquilibriumSet_of_vectorField_eq_zero_of_regulated hxeq homega hvdc)

/-- Literal Assumption 1 equivalence: the closed-loop system
Eq. (8) admits an equilibrium with `ω_g = ω_r` and `v_{dc} = v_{dc,r}` if and
only if `p.IsRegulated` holds. -/
theorem exists_regulated_equilibrium_iff_isRegulated :
    (∃ x : FullState n m, p.vectorField x = 0 ∧
      omegaGOf (nonAnglePart x) = p.omegaR ∧ vDcOf (nonAnglePart x) = p.vDcR) ↔
      p.IsRegulated := by
  constructor
  · rintro ⟨x, hxeq, homega, hvdc⟩
    obtain ⟨hδ, hy⟩ :=
      p.mem_liftedEquilibriumSet_of_vectorField_eq_zero_of_regulated hxeq homega hvdc
    have hf : p.f x = 0 := (p.vectorField_eq_zero_iff x).mp hxeq
    refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
    · have hv : p.f x (Sum.inr (.vDc j)) = 0 := by rw [hf]; rfl
      rw [p.f_apply_vDc x j, hy] at hv
      obtain ⟨k, hk⟩ := hδ j
      have hmod : modVec p j (deltaOf x j) = modVec p j (p.deltaR j) := by
        rw [hk, modVec_add_int_mul_two_pi]
      rw [hmod] at hv
      simpa only [iDcGOf_refNonAngleEq, vDcOf_refNonAngleEq,
        show iDcNOf p.refNonAngleEq =
          fun k ↦ -((p.Rdc k)⁻¹ * (p.Bᵀ *ᵥ p.vDcR) k) from funext p.iDcNOf_refNonAngleEq,
        show iFiltOf p.refNonAngleEq j =
          fun a ↦ p.refACVec j (0, a) from funext (p.iFiltOf_refNonAngleEq j)] using hv
    · have hw : p.f x (Sum.inr (.omegaG j)) = 0 := by rw [hf]; rfl
      rw [p.f_apply_omegaG x j, hy] at hw
      simpa only [TmOf_refNonAngleEq, omegaGOf_refNonAngleEq, sub_self, mul_zero, sub_zero,
        show iGridOf p.refNonAngleEq j =
          fun a ↦ p.refACVec j (2, a) from funext (p.iGridOf_refNonAngleEq j)] using hw
  · intro hreg
    refine ⟨p.liftedDesiredEquilibrium,
      p.isEquilibrium_of_mem_liftedEquilibriumSet hreg
        p.liftedDesiredEquilibrium_mem_liftedEquilibriumSet, ?_, ?_⟩
    · ext j; simp
    · ext j; simp

/-- Bidirectional Theorem 1 characterization: under `p.IsRegulated`, an equilibrium satisfies
`ω_g = ω_r` and `v_{dc} = v_{dc,r}` iff it belongs to `p.liftedEquilibriumSet`. -/
theorem regulated_equilibrium_iff_mem_liftedEquilibriumSet (hreg : p.IsRegulated)
    (x : FullState n m) :
    (p.vectorField x = 0 ∧ omegaGOf (nonAnglePart x) = p.omegaR ∧
      vDcOf (nonAnglePart x) = p.vDcR) ↔ x ∈ p.liftedEquilibriumSet := by
  constructor
  · rintro ⟨hxeq, homega, hvdc⟩
    exact p.mem_liftedEquilibriumSet_of_vectorField_eq_zero_of_regulated hxeq homega hvdc
  · intro hx
    refine ⟨p.isEquilibrium_of_mem_liftedEquilibriumSet hreg hx, ?_, ?_⟩
    · rw [hx.2]; ext j; simp
    · rw [hx.2]; ext j; simp

/-- The `2^n` points of `equilibriumSet` are all pairwise distinct on `𝕄^n × ℝ^{10n + m}`:
`equilibriumSet` has exact cardinality `2^n`. -/
theorem ncard_equilibriumSet_eq_two_pow :
    p.equilibriumSet.ncard = 2 ^ n := by
  let encode : (Fin n → Bool) → StateManifold n m := fun b ↦
    projectState (toFullState (fun j ↦ if b j then p.deltaR j else p.deltaR j + 2 * Real.pi)
      p.refNonAngleEq)
  have hencode_inj : Function.Injective encode := by
    intro b₁ b₂ hb
    rw [projectState_eq_iff] at hb
    ext j
    obtain ⟨k, hk⟩ := hb.2 j
    simp only [deltaOf_toFullState] at hk
    by_contra hne
    rcases Bool.eq_false_or_eq_true (b₁ j) with h1 | h1 <;>
      rcases Bool.eq_false_or_eq_true (b₂ j) with h2 | h2
    · exact hne (h1.trans h2.symm)
    · simp only [h1, Bool.false_eq_true, ↓reduceIte, h2] at hk
      have h2k : (2 : ℝ) * (k : ℝ) = -1 := by
        have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
        have : -2 * Real.pi = (k : ℝ) * (4 * Real.pi) := by linarith
        exact mul_right_cancel₀ hpi (by linarith)
      have h2kZ : (2 : ℤ) * k = -1 := by exact_mod_cast h2k
      omega
    · simp only [h1, ↓reduceIte, h2, Bool.false_eq_true] at hk
      have h2k : (2 : ℝ) * (k : ℝ) = 1 := by
        have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
        have : 2 * Real.pi = (k : ℝ) * (4 * Real.pi) := by linarith
        exact mul_right_cancel₀ hpi (by linarith)
      have h2kZ : (2 : ℤ) * k = 1 := by exact_mod_cast h2k
      omega
    · exact hne (h1.trans h2.symm)
  have hrange : Set.range encode = p.equilibriumSet := by
    ext z
    constructor
    · rintro ⟨b, rfl⟩
      refine ⟨fun j ↦ if b j then p.deltaR j else p.deltaR j + 2 * Real.pi, fun j ↦ ?_, rfl⟩
      rcases Bool.eq_false_or_eq_true (b j) with h | h <;> simp [h]
    · rintro ⟨δ, hδ, rfl⟩
      classical
      refine ⟨fun j ↦ decide (δ j = p.deltaR j), ?_⟩
      dsimp [encode]
      refine congrArg (fun d ↦ projectState (toFullState d p.refNonAngleEq)) (funext fun j ↦ ?_)
      simp only [decide_eq_true_eq]
      split_ifs with h
      · exact h.symm
      · exact ((hδ j).resolve_left h).symm
  rw [← hrange, Set.ncard_range_of_injective hencode_inj, Nat.card_eq_fintype_card,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

theorem finite_equilibriumSet : p.equilibriumSet.Finite :=
  Set.finite_of_ncard_pos (by rw [p.ncard_equilibriumSet_eq_two_pow]; positivity)

theorem equilibriumSet_nonempty : p.equilibriumSet.Nonempty :=
  ⟨p.desiredEquilibrium, p.desiredEquilibrium_mem_equilibriumSet⟩

/-- Distinct points of `p.liftedEquilibriumSet` are separated by Euclidean distance at least
`2π`. -/
theorem dist_ge_two_pi_of_mem_liftedEquilibriumSet_ne
    {x₁ x₂ : FullState n m} (hx₁ : x₁ ∈ p.liftedEquilibriumSet)
    (hx₂ : x₂ ∈ p.liftedEquilibriumSet) (hne : x₁ ≠ x₂) :
    2 * Real.pi ≤ dist x₁ x₂ := by
  have hdiff : ∃ j : Fin n, deltaOf x₁ j ≠ deltaOf x₂ j := by
    by_contra hall
    push Not at hall
    apply hne
    ext idx
    rcases idx with j | idx
    · exact hall j
    · have hy : nonAnglePart x₁ = nonAnglePart x₂ := hx₁.2.trans hx₂.2.symm
      exact congrFun (congrArg WithLp.ofLp hy) idx
  obtain ⟨j, hj⟩ := hdiff
  obtain ⟨k₁, hk₁⟩ := hx₁.1 j
  obtain ⟨k₂, hk₂⟩ := hx₂.1 j
  have hk_ne : k₁ ≠ k₂ := fun h ↦ hj (by rw [hk₁, hk₂, h])
  have habs_int : (1 : ℤ) ≤ |k₁ - k₂| := Int.one_le_abs (sub_ne_zero.mpr hk_ne)
  have habs_real : (1 : ℝ) ≤ |((k₁ - k₂ : ℤ) : ℝ)| := by exact_mod_cast habs_int
  have h2pi : 2 * Real.pi ≤ |deltaOf x₁ j - deltaOf x₂ j| := by
    have heq : deltaOf x₁ j - deltaOf x₂ j = ((k₁ - k₂ : ℤ) : ℝ) * (2 * Real.pi) := by
      push_cast; linarith
    rw [heq, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    nlinarith [Real.pi_pos]
  rw [dist_eq_norm]
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [PiLp.norm_sq_eq_of_L2]
  have hterm : |deltaOf x₁ j - deltaOf x₂ j| ^ 2 = ‖(x₁ - x₂) (Sum.inl j)‖ ^ 2 := by
    rw [Real.norm_eq_abs, PiLp.sub_apply, deltaOf_eq, deltaOf_eq]
  calc (2 * Real.pi) ^ 2 ≤ |deltaOf x₁ j - deltaOf x₂ j| ^ 2 :=
        pow_le_pow_left₀ (by positivity) h2pi 2
    _ = ‖(x₁ - x₂) (Sum.inl j)‖ ^ 2 := hterm
    _ ≤ ∑ idx : FullIdx n m, ‖(x₁ - x₂) idx‖ ^ 2 :=
        Finset.single_le_sum (f := fun idx : FullIdx n m ↦ ‖(x₁ - x₂) idx‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (Sum.inl j))

/-- Distinct equilibria in `Ω^\star` are separated by at least `2π` on `𝕄^n × ℝ^{10n + m}`. -/
theorem dist_ge_two_pi_of_mem_equilibriumSet_ne
    {z₁ z₂ : StateManifold n m} (h1 : z₁ ∈ p.equilibriumSet) (h2 : z₂ ∈ p.equilibriumSet)
    (hne : z₁ ≠ z₂) :
    2 * Real.pi ≤ dist z₁ z₂ := by
  obtain ⟨δ₁, hδ₁, rfl⟩ := h1
  obtain ⟨δ₂, hδ₂, rfl⟩ := h2
  have hdiff : ∃ j : Fin n,
      (δ₁ j : AddCircle (4 * Real.pi)) ≠ (δ₂ j : AddCircle (4 * Real.pi)) := by
    by_contra hall
    push Not at hall
    apply hne
    ext j
    · exact hall j
    · rfl
  obtain ⟨j, hj⟩ := hdiff
  have hdist : 2 * Real.pi ≤
      dist (δ₁ j : AddCircle (4 * Real.pi)) (δ₂ j : AddCircle (4 * Real.pi)) := by
    have h4pi : (4 * Real.pi : ℝ) ≠ 0 := by positivity
    rcases hδ₁ j with e1 | e1 <;> rcases hδ₂ j with e2 | e2
    · exact False.elim (hj (by rw [e1, e2]))
    · have hdiff_eq : (δ₁ j : AddCircle (4 * Real.pi)) - (δ₂ j : AddCircle (4 * Real.pi)) =
          ((-(2 * Real.pi) : ℝ) : AddCircle (4 * Real.pi)) := by
        rw [← QuotientAddGroup.mk_sub, e1, e2]
        congr 1; ring
      rw [dist_eq_norm, hdiff_eq, (AddCircle.norm_coe_eq_abs_iff (4 * Real.pi) h4pi).mpr
        (by
          rw [abs_neg, abs_of_pos (by positivity), abs_of_pos (by positivity)]
          linarith [Real.pi_pos]),
        abs_neg, abs_of_pos (by positivity)]
    · have hdiff_eq : (δ₁ j : AddCircle (4 * Real.pi)) - (δ₂ j : AddCircle (4 * Real.pi)) =
          ((2 * Real.pi : ℝ) : AddCircle (4 * Real.pi)) := by
        rw [← QuotientAddGroup.mk_sub, e1, e2]
        congr 1; ring
      rw [dist_eq_norm, hdiff_eq, (AddCircle.norm_coe_eq_abs_iff (4 * Real.pi) h4pi).mpr
        (by
          rw [abs_of_pos (by positivity), abs_of_pos (by positivity)]
          linarith [Real.pi_pos]),
        abs_of_pos (by positivity)]
    · exact False.elim (hj (by rw [e1, e2]))
  rw [Prod.dist_eq]
  refine hdist.trans ((dist_le_pi_dist
    (projectState (toFullState δ₁ p.refNonAngleEq)).1
    (projectState (toFullState δ₂ p.refNonAngleEq)).1 j).trans (le_max_left _ _))

/-- Every `z ∈ Ω^\star` has a lift `x ∈ p.liftedEquilibriumSet` with `projectState x = z`. -/
theorem exists_lift_mem_liftedEquilibriumSet_of_mem_equilibriumSet
    {z : StateManifold n m} (hz : z ∈ p.equilibriumSet) :
    ∃ x : FullState n m, x ∈ p.liftedEquilibriumSet ∧ projectState x = z := by
  obtain ⟨δ, hδ, rfl⟩ := hz
  refine ⟨toFullState δ p.refNonAngleEq, ⟨fun j ↦ ?_, nonAnglePart_toFullState _ _⟩, rfl⟩
  rcases hδ j with h0 | h2
  · exact ⟨0, by simp [h0]⟩
  · exact ⟨1, by simp [h2]⟩

/-- An equilibrium `z` lies in `Ω^\star_u` iff every (equivalently, some) lift `x` of `z`
satisfies `deltaOf x j = δ_{r, j} + k_j * 2π` with at least one odd integer `k_j`. -/
theorem mem_undesiredEquilibriumSet_iff_exists_odd
    {x : FullState n m} (hx : x ∈ p.liftedEquilibriumSet) :
    projectState x ∈ p.undesiredEquilibriumSet ↔
      ∃ j : Fin n, ∃ k : ℤ, deltaOf x j = p.deltaR j + (k : ℝ) * (2 * Real.pi) ∧ Odd k := by
  rw [undesiredEquilibriumSet_def, Set.mem_sdiff, Set.mem_singleton_iff,
    p.projectState_mem_equilibriumSet_iff]
  refine ⟨fun ⟨_, hne⟩ ↦ ?_, fun ⟨j, k, hkj, hk_odd⟩ ↦ ⟨hx, fun heq ↦ ?_⟩⟩
  · by_contra hall
    push Not at hall
    apply hne
    rw [← projectState_liftedDesiredEquilibrium, projectState_eq_iff]
    refine ⟨hx.2, fun j ↦ ?_⟩
    obtain ⟨k, hk⟩ := hx.1 j
    have hk_even : Even k := hall j k hk
    obtain ⟨q, hq⟩ := hk_even
    refine ⟨q, ?_⟩
    have hkq : (k : ℝ) = 2 * (q : ℝ) := by exact_mod_cast (by omega : k = 2 * q)
    rw [deltaOf_liftedDesiredEquilibrium, hk, hkq]
    ring
  · rw [← projectState_liftedDesiredEquilibrium, projectState_eq_iff] at heq
    obtain ⟨q, hq⟩ := heq.2 j
    rw [deltaOf_liftedDesiredEquilibrium] at hq
    have h2 : (k : ℝ) * (2 * Real.pi) = (2 * (q : ℝ)) * (2 * Real.pi) := by linarith
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have hkqR : (k : ℝ) = 2 * (q : ℝ) := mul_right_cancel₀ h2pi h2
    have hkq : k = 2 * q := by exact_mod_cast hkqR
    obtain ⟨r, hr⟩ := hk_odd
    omega

theorem ncard_undesiredEquilibriumSet :
    p.undesiredEquilibriumSet.ncard = 2 ^ n - 1 := by
  rw [undesiredEquilibriumSet_def,
    Set.ncard_sdiff (Set.singleton_subset_iff.mpr p.desiredEquilibrium_mem_equilibriumSet)
      (Set.finite_singleton _),
    Set.ncard_singleton, p.ncard_equilibriumSet_eq_two_pow]

end Theorem1

section BalancedWitness

variable {n m : ℕ}

/-- Given any `HybridGrid n m`, adjust `iDcR` and `Tr` so that Assumption 1 (`IsRegulated`)
holds constructively while keeping all physical network parameters and equilibrium AC currents
intact. -/
noncomputable def withBalancedReferences (p : HybridGrid n m) : HybridGrid n m where
  J := p.J
  hJ := p.hJ
  Df := p.Df
  hDf := p.hDf
  Dd := p.Dd
  hDd := p.hDd
  tauG := p.tauG
  htauG := p.htauG
  kappaG := p.kappaG
  hkappaG := p.hkappaG
  Tr := fun j ↦ p.Df j * p.omegaR j - (psiVec p j ⬝ᵥ (fun a ↦ p.refACVec j (2, a)))
  omegaR := p.omegaR
  homegaR := p.homegaR
  b := p.b
  hb := p.hb
  Lg := p.Lg
  hLg := p.hLg
  Rg := p.Rg
  hRg := p.hRg
  tauDc := p.tauDc
  htauDc := p.htauDc
  kappaDc := p.kappaDc
  hkappaDc := p.hkappaDc
  iDcR := fun j ↦ p.Gdc j * p.vDcR j +
    (modVec p j (p.deltaR j) ⬝ᵥ (fun a ↦ p.refACVec j (0, a))) -
    (p.B *ᵥ (fun k ↦ -((p.Rdc k)⁻¹ * (p.Bᵀ *ᵥ p.vDcR) k))) j
  vDcR := p.vDcR
  Cdc := p.Cdc
  hCdc := p.hCdc
  Gdc := p.Gdc
  hGdc := p.hGdc
  mu := p.mu
  hmu_nonneg := p.hmu_nonneg
  hmu_le := p.hmu_le
  L := p.L
  hL := p.hL
  R := p.R
  hR := p.hR
  C := p.C
  hC := p.hC
  G := p.G
  hG := p.hG
  Ldc := p.Ldc
  hLdc := p.hLdc
  Rdc := p.Rdc
  hRdc := p.hRdc
  B := p.B
  eta := p.eta
  heta := p.heta
  gamma := p.gamma
  hgamma := p.hgamma
  deltaR := p.deltaR

@[simp] lemma withBalancedReferences_J (p : HybridGrid n m) :
    p.withBalancedReferences.J = p.J := rfl
@[simp] lemma withBalancedReferences_Df (p : HybridGrid n m) :
    p.withBalancedReferences.Df = p.Df := rfl
@[simp] lemma withBalancedReferences_Dd (p : HybridGrid n m) :
    p.withBalancedReferences.Dd = p.Dd := rfl
@[simp] lemma withBalancedReferences_tauG (p : HybridGrid n m) :
    p.withBalancedReferences.tauG = p.tauG := rfl
@[simp] lemma withBalancedReferences_kappaG (p : HybridGrid n m) :
    p.withBalancedReferences.kappaG = p.kappaG := rfl
@[simp] lemma withBalancedReferences_Tr (p : HybridGrid n m) :
    p.withBalancedReferences.Tr =
      fun j ↦ p.Df j * p.omegaR j - (psiVec p j ⬝ᵥ (fun a ↦ p.refACVec j (2, a))) := rfl
@[simp] lemma withBalancedReferences_omegaR (p : HybridGrid n m) :
    p.withBalancedReferences.omegaR = p.omegaR := rfl
@[simp] lemma withBalancedReferences_b (p : HybridGrid n m) :
    p.withBalancedReferences.b = p.b := rfl
@[simp] lemma withBalancedReferences_Lg (p : HybridGrid n m) :
    p.withBalancedReferences.Lg = p.Lg := rfl
@[simp] lemma withBalancedReferences_Rg (p : HybridGrid n m) :
    p.withBalancedReferences.Rg = p.Rg := rfl
@[simp] lemma withBalancedReferences_tauDc (p : HybridGrid n m) :
    p.withBalancedReferences.tauDc = p.tauDc := rfl
@[simp] lemma withBalancedReferences_kappaDc (p : HybridGrid n m) :
    p.withBalancedReferences.kappaDc = p.kappaDc := rfl
@[simp] lemma withBalancedReferences_iDcR (p : HybridGrid n m) :
    p.withBalancedReferences.iDcR = fun j ↦ p.Gdc j * p.vDcR j +
      (modVec p j (p.deltaR j) ⬝ᵥ (fun a ↦ p.refACVec j (0, a))) -
      (p.B *ᵥ (fun k ↦ -((p.Rdc k)⁻¹ * (p.Bᵀ *ᵥ p.vDcR) k))) j := rfl
@[simp] lemma withBalancedReferences_vDcR (p : HybridGrid n m) :
    p.withBalancedReferences.vDcR = p.vDcR := rfl
@[simp] lemma withBalancedReferences_Cdc (p : HybridGrid n m) :
    p.withBalancedReferences.Cdc = p.Cdc := rfl
@[simp] lemma withBalancedReferences_Gdc (p : HybridGrid n m) :
    p.withBalancedReferences.Gdc = p.Gdc := rfl
@[simp] lemma withBalancedReferences_mu (p : HybridGrid n m) :
    p.withBalancedReferences.mu = p.mu := rfl
@[simp] lemma withBalancedReferences_L (p : HybridGrid n m) :
    p.withBalancedReferences.L = p.L := rfl
@[simp] lemma withBalancedReferences_R (p : HybridGrid n m) :
    p.withBalancedReferences.R = p.R := rfl
@[simp] lemma withBalancedReferences_C (p : HybridGrid n m) :
    p.withBalancedReferences.C = p.C := rfl
@[simp] lemma withBalancedReferences_G (p : HybridGrid n m) :
    p.withBalancedReferences.G = p.G := rfl
@[simp] lemma withBalancedReferences_Ldc (p : HybridGrid n m) :
    p.withBalancedReferences.Ldc = p.Ldc := rfl
@[simp] lemma withBalancedReferences_Rdc (p : HybridGrid n m) :
    p.withBalancedReferences.Rdc = p.Rdc := rfl
@[simp] lemma withBalancedReferences_B (p : HybridGrid n m) :
    p.withBalancedReferences.B = p.B := rfl
@[simp] lemma withBalancedReferences_eta (p : HybridGrid n m) :
    p.withBalancedReferences.eta = p.eta := rfl
@[simp] lemma withBalancedReferences_gamma (p : HybridGrid n m) :
    p.withBalancedReferences.gamma = p.gamma := rfl
@[simp] lemma withBalancedReferences_deltaR (p : HybridGrid n m) :
    p.withBalancedReferences.deltaR = p.deltaR := rfl
@[simp] lemma withBalancedReferences_D (p : HybridGrid n m) (j : Fin n) :
    p.withBalancedReferences.D j = p.D j := rfl
@[simp] lemma withBalancedReferences_refACVec (p : HybridGrid n m) (j : Fin n) :
    p.withBalancedReferences.refACVec j = p.refACVec j := rfl

theorem withBalancedReferences_isRegulated (p : HybridGrid n m) :
    p.withBalancedReferences.IsRegulated := by
  have hmod : ∀ j, modVec p.withBalancedReferences j (p.withBalancedReferences.deltaR j) =
      modVec p j (p.deltaR j) := fun j ↦ rfl
  have hpsi : ∀ j, psiVec p.withBalancedReferences j = psiVec p j := fun j ↦ rfl
  refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
  · change (p.Gdc j * p.vDcR j +
        (modVec p j (p.deltaR j) ⬝ᵥ (fun a ↦ p.refACVec j (0, a))) -
        (p.B *ᵥ (fun k ↦ -((p.Rdc k)⁻¹ * (p.Bᵀ *ᵥ p.vDcR) k))) j) +
        (p.B *ᵥ (fun k ↦ -((p.Rdc k)⁻¹ * (p.Bᵀ *ᵥ p.vDcR) k))) j -
        p.Gdc j * p.vDcR j -
        (modVec p.withBalancedReferences j (p.withBalancedReferences.deltaR j) ⬝ᵥ
          (fun a ↦ p.withBalancedReferences.refACVec j (0, a))) = 0
    rw [hmod j, withBalancedReferences_refACVec]
    ring
  · change (p.Df j * p.omegaR j - (psiVec p j ⬝ᵥ (fun a ↦ p.refACVec j (2, a)))) -
        p.Df j * p.omegaR j +
        (psiVec p.withBalancedReferences j ⬝ᵥ
          (fun a ↦ p.withBalancedReferences.refACVec j (2, a))) = 0
    rw [hpsi j, withBalancedReferences_refACVec]
    ring

/-- Balanced two-grid non-synchronous intended-domain witness (`ω_r = ![50, 60]`,
`B = ![![1], ![-1]]`) satisfying `IsRegulated` and having `2^2 = 4` distinct equilibria. -/
noncomputable def sampleTwoGridBalanced : HybridGrid 2 1 :=
  sampleTwoGrid.withBalancedReferences

lemma sampleTwoGridBalanced_eq_withBalancedReferences :
    sampleTwoGridBalanced = sampleTwoGrid.withBalancedReferences := rfl

@[simp] lemma sampleTwoGridBalanced_J : sampleTwoGridBalanced.J = ![2, 3] := rfl
@[simp] lemma sampleTwoGridBalanced_Df : sampleTwoGridBalanced.Df = ![20, 20] := rfl
@[simp] lemma sampleTwoGridBalanced_Dd : sampleTwoGridBalanced.Dd = ![10, 10] := rfl
@[simp] lemma sampleTwoGridBalanced_tauG : sampleTwoGridBalanced.tauG = ![1, 1] := rfl
@[simp] lemma sampleTwoGridBalanced_kappaG : sampleTwoGridBalanced.kappaG = ![1, 1] := rfl
@[simp] lemma sampleTwoGridBalanced_omegaR : sampleTwoGridBalanced.omegaR = ![50, 60] := rfl
@[simp] lemma sampleTwoGridBalanced_b : sampleTwoGridBalanced.b = ![1, 1] := rfl
@[simp] lemma sampleTwoGridBalanced_Lg : sampleTwoGridBalanced.Lg = ![1 / 10, 1 / 10] := rfl
@[simp] lemma sampleTwoGridBalanced_Rg : sampleTwoGridBalanced.Rg = ![1, 1] := rfl
@[simp] lemma sampleTwoGridBalanced_tauDc : sampleTwoGridBalanced.tauDc = ![1, 1] := rfl
@[simp] lemma sampleTwoGridBalanced_kappaDc : sampleTwoGridBalanced.kappaDc = ![1, 1] := rfl
@[simp] lemma sampleTwoGridBalanced_vDcR : sampleTwoGridBalanced.vDcR = ![10, 10] := rfl
@[simp] lemma sampleTwoGridBalanced_Cdc : sampleTwoGridBalanced.Cdc = ![1, 1] := rfl
@[simp] lemma sampleTwoGridBalanced_Gdc : sampleTwoGridBalanced.Gdc = ![1, 1] := rfl
@[simp] lemma sampleTwoGridBalanced_mu : sampleTwoGridBalanced.mu = ![1 / 2, 1 / 2] := rfl
@[simp] lemma sampleTwoGridBalanced_L : sampleTwoGridBalanced.L = ![1 / 10, 1 / 10] := rfl
@[simp] lemma sampleTwoGridBalanced_R : sampleTwoGridBalanced.R = ![1, 1] := rfl
@[simp] lemma sampleTwoGridBalanced_C : sampleTwoGridBalanced.C = ![1 / 10, 1 / 10] := rfl
@[simp] lemma sampleTwoGridBalanced_G : sampleTwoGridBalanced.G = ![1, 1] := rfl
@[simp] lemma sampleTwoGridBalanced_Ldc : sampleTwoGridBalanced.Ldc = ![1] := rfl
@[simp] lemma sampleTwoGridBalanced_Rdc : sampleTwoGridBalanced.Rdc = ![1] := rfl
@[simp] lemma sampleTwoGridBalanced_B :
    sampleTwoGridBalanced.B = Matrix.of ![![1], ![-1]] := rfl
@[simp] lemma sampleTwoGridBalanced_eta : sampleTwoGridBalanced.eta = ![1, 1] := rfl
@[simp] lemma sampleTwoGridBalanced_gamma : sampleTwoGridBalanced.gamma = ![50, 50] := rfl
@[simp] lemma sampleTwoGridBalanced_deltaR : sampleTwoGridBalanced.deltaR = ![0, 0] := rfl

@[simp] lemma sampleTwoGridBalanced_D (j : Fin 2) : sampleTwoGridBalanced.D j = 30 := by
  rw [D_def]; fin_cases j <;> simp <;> norm_num

/-- Explicit rational evaluation of the equilibrium AC vector
`(i_0^\star, v_0^\star, i_{g,0}^\star)` for grid `0` (`ω_{r,0} = 50`) of `sampleTwoGridBalanced`. -/
theorem sampleTwoGridBalanced_refACVec_0 :
    sampleTwoGridBalanced.refACVec 0 = fun ab ↦ match ab with
      | (0, 0) => 430 / 949
      | (0, 1) => 5025 / 3796
      | (1, 0) => -605 / 292
      | (1, 1) => 275 / 292
      | (2, 0) => -4145 / 1898
      | (2, 1) => -37875 / 3796 := by
  refine sampleTwoGridBalanced.refACVec_eq_of_mulVec 0 ?_
  ext ⟨r, a⟩
  fin_cases r <;> fin_cases a <;>
    simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three,
      Fin.sum_univ_two] <;>
    norm_num

/-- Explicit rational evaluation of the equilibrium AC vector
`(i_1^\star, v_1^\star, i_{g,1}^\star)` for grid `1` (`ω_{r,1} = 60`) of `sampleTwoGridBalanced`. -/
theorem sampleTwoGridBalanced_refACVec_1 :
    sampleTwoGridBalanced.refACVec 1 = fun ab ↦ match ab with
      | (0, 0) => 4330 / 15207
      | (0, 1) => 16360 / 15207
      | (1, 0) => -715 / 411
      | (1, 1) => 260 / 411
      | (2, 0) => -26935 / 15207
      | (2, 1) => -151990 / 15207 := by
  refine sampleTwoGridBalanced.refACVec_eq_of_mulVec 1 ?_
  ext ⟨r, a⟩
  fin_cases r <;> fin_cases a <;>
    simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three,
      Fin.sum_univ_two] <;>
    norm_num

theorem sampleTwoGridBalanced_isRegulated : sampleTwoGridBalanced.IsRegulated :=
  withBalancedReferences_isRegulated sampleTwoGrid

theorem sampleTwoGridBalanced_ncard_eq : sampleTwoGridBalanced.equilibriumSet.ncard = 4 := by
  simpa using sampleTwoGridBalanced.ncard_equilibriumSet_eq_two_pow

end BalancedWitness

end HybridGrid

end Papers.arxiv_2203_12256
