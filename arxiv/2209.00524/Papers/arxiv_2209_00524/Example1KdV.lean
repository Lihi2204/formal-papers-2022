module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Louis Brady, Pavlos Xenitidis, "Systems of difference equations, symmetries and integrability
conditions", arXiv:2209.00524 (v1), https://arxiv.org/abs/2209.00524. Original paper copyright
(c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2209_00524.QuadSystems
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Example 1: Coupled Discrete Potential KdV System in Class $\mathcal{Q}$

This module formalizes the first running example of Louis Brady and Pavlos Xenitidis,
*"Systems of difference equations, symmetries and integrability conditions"*
(`arXiv:2209.00524v1`): the coupled discrete potential KdV quad system
$$(u_{0,0} - u_{1,1})(v_{1,0} - v_{0,1}) - \alpha + \beta = 0, \qquad
  (v_{0,0} - v_{1,1})(u_{1,0} - u_{0,1}) - \alpha + \beta = 0.$$

## Main declarations

- `kdvQuad`, `kdvRegDomain`, `kdvSampleSol`: coupled discrete potential KdV quad map, its
  regularity domain where all four edge eliminations are uniquely solvable, and an explicit
  non-degenerate lattice solution when $\alpha \neq \beta$.
- `differentiable_kdvQuad`, `kdvQuad_jacobians`, `kdvQuad_jacobian_10_ne_neg_self`: the four
  Jacobian matrices $\mathrm{Q}_{(0,0)}, \mathrm{Q}_{(1,0)}, \mathrm{Q}_{(0,1)}, \mathrm{Q}_{(1,1)}$
  with $\mathrm{Q}_{(1,1)} = -\mathrm{Q}_{(0,0)}$ and $\mathrm{Q}_{(0,1)} = -\mathrm{Q}_{(1,0)}$.
- `appearingVars_kdvQuad`, `vertexVarPair`, `kdvQuad_inClassQ`,
  `vertexVarPair_subset_eliminableFamily`: proof that all eight jet variables appear, each
  vertex pair $(u_{i,j}, v_{i,j})$ is eliminable on its incident edges, and `kdvQuad α β`
  belongs to class $\mathcal{Q}$ for $\alpha \neq \beta$.
- `kdvPolyRho`, `kdvPolySigma`, `kdv_poly_conservationLaw`: polynomial conservation law
  $(\rho, \sigma) = (u_{0,0} v_{1,0} - u_{1,0} v_{0,0},\, u_{0,0} v_{0,1} - u_{0,1} v_{0,0})$.
- `kdvSym1`, `kdv_sym1_isSymmetry`, `kdvMasterSym`, `kdv_masterSym_isExtendedSymmetry`,
  `kdvSym1b`, `kdv_sym1b_isSymmetry`, `kdvLogRho`, `kdvLogSigma`, `kdv_log_conservationLaw`:
  first-order symmetries in the $n$-direction, extended master symmetry ($\xi = -1$), and
  logarithmic conservation law.
- `transposeQuad_kdvQuad`, `kdvSym1M`, `kdv_sym1M_isSymmetry`: lattice-direction transpose
  invariance $(n, m) \leftrightarrow (m, n)$, $(\alpha, \beta) \leftrightarrow (\beta, \alpha)$
  and induced first-order symmetry in the $m$-direction.

## Source correspondence

- `main.tex` (`arXiv:2209.00524v1`):
  - Section 2.4.1 (First example: equations `\eqref{eq:sys1}`–`\eqref{eq:ex1cl1}`)
  - Section 3.1.1 (First example: equations `\eqref{eq:sym1}`–`\eqref{eq:msym1}`)
  - Section 3, Remark 3 (Lattice-direction transpose invariance)
- Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

- Section 2.4.1, eq. `(14)` (, line 235) prints
  $\mathrm{Q}_{(1,0)} = -\mathrm{Q}_{(1,0)}$; `kdvQuad_jacobian_10_ne_neg_self` refutes this on
  `kdvRegDomain`, and `kdvQuad_jacobian_01_eq_neg_10` proves the repaired relation
  $\mathrm{Q}_{(0,1)} = -\mathrm{Q}_{(1,0)}$.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2209_00524

section SystemAndDomain

/-- Coupled discrete potential KdV quad system with parameters $\alpha, \beta \in \mathbb{R}$,
identifying $\boldsymbol{u} = (u^{(0)}, u^{(1)}) = (u, v)$:
$Q^{(0)} = (u_{0,0} - u_{1,1})(v_{1,0} - v_{0,1}) - \alpha + \beta$,
$Q^{(1)} = (v_{0,0} - v_{1,1})(u_{1,0} - u_{0,1}) - \alpha + \beta$. -/
def kdvQuad (α β : ℝ) (U : QuadJet 2) : Fin 2 → ℝ
  | 0 => (U (0, 0) 0 - U (1, 1) 0) * (U (1, 0) 1 - U (0, 1) 1) - α + β
  | 1 => (U (0, 0) 1 - U (1, 1) 1) * (U (1, 0) 0 - U (0, 1) 0) - α + β

@[simp, grind =]
theorem kdvQuad_zero (α β : ℝ) (U : QuadJet 2) :
    kdvQuad α β U 0 = (U (0, 0) 0 - U (1, 1) 0) * (U (1, 0) 1 - U (0, 1) 1) - α + β := rfl

@[simp, grind =]
theorem kdvQuad_one (α β : ℝ) (U : QuadJet 2) :
    kdvQuad α β U 1 = (U (0, 0) 1 - U (1, 1) 1) * (U (1, 0) 0 - U (0, 1) 0) - α + β := rfl

/-- Regularity domain on `QuadJet 2` where all four diagonal and anti-diagonal edge differences
$u_{0,0} - u_{1,1}$, $v_{0,0} - v_{1,1}$, $u_{1,0} - u_{0,1}$, and $v_{1,0} - v_{0,1}$ are
nonzero, ensuring unique solvability for every vertex pair $(u_{i,j}, v_{i,j})$. -/
def kdvRegDomain : Set (QuadJet 2) :=
  {U | U (0, 0) 0 - U (1, 1) 0 ≠ 0 ∧ U (0, 0) 1 - U (1, 1) 1 ≠ 0 ∧
       U (1, 0) 0 - U (0, 1) 0 ≠ 0 ∧ U (1, 0) 1 - U (0, 1) 1 ≠ 0}

theorem isOpen_kdvRegDomain : IsOpen kdvRegDomain := by
  have hcoord : ∀ (p : Fin 2 × Fin 2) (b : Fin 2), Continuous (fun U : QuadJet 2 ↦ U p b) :=
    fun p b ↦ (continuous_apply b).comp (continuous_apply p)
  exact ((isOpen_ne (x := (0 : ℝ))).preimage ((hcoord (0, 0) 0).sub (hcoord (1, 1) 0))).inter <|
    ((isOpen_ne (x := (0 : ℝ))).preimage ((hcoord (0, 0) 1).sub (hcoord (1, 1) 1))).inter <|
    ((isOpen_ne (x := (0 : ℝ))).preimage ((hcoord (1, 0) 0).sub (hcoord (0, 1) 0))).inter <|
    ((isOpen_ne (x := (0 : ℝ))).preimage ((hcoord (1, 0) 1).sub (hcoord (0, 1) 1)))

/-- When $\alpha \neq \beta$, any zero of `kdvQuad α β` automatically lies in `kdvRegDomain`. -/
theorem mem_kdvRegDomain_of_eq_zero {α β : ℝ} (hαβ : α ≠ β) {U : QuadJet 2}
    (hU : kdvQuad α β U = 0) : U ∈ kdvRegDomain := by
  have h0 : (U (0, 0) 0 - U (1, 1) 0) * (U (1, 0) 1 - U (0, 1) 1) = α - β := by
    have := congrFun hU 0
    simp only [kdvQuad_zero, Pi.zero_apply] at this
    linarith
  have h1 : (U (0, 0) 1 - U (1, 1) 1) * (U (1, 0) 0 - U (0, 1) 0) = α - β := by
    have := congrFun hU 1
    simp only [kdvQuad_one, Pi.zero_apply] at this
    linarith
  have hab : α - β ≠ 0 := sub_ne_zero.mpr hαβ
  exact ⟨left_ne_zero_of_mul (h0.symm ▸ hab), left_ne_zero_of_mul (h1.symm ▸ hab),
    right_ne_zero_of_mul (h1.symm ▸ hab), right_ne_zero_of_mul (h0.symm ▸ hab)⟩

/-- Every solution of `kdvQuad α β` with $\alpha \neq \beta$ takes values in `kdvRegDomain`. -/
theorem mem_kdvRegDomain_of_isQuadSolution {α β : ℝ} (hαβ : α ≠ β)
    {u : ℤ × ℤ → Fin 2 → ℝ} (hu : IsQuadSolution (kdvQuad α β) u) (n m : ℤ) :
    quadSlice u n m ∈ kdvRegDomain :=
  mem_kdvRegDomain_of_eq_zero hαβ (hu n m)

/-- Concrete affine lattice solution $u(n, m) = n$, $v(n, m) = (\beta - \alpha) n$ witnessing
non-vacuity of `kdvQuad α β` on `kdvRegDomain` whenever $\alpha \neq \beta$. -/
def kdvSampleSol (α β : ℝ) (nm : ℤ × ℤ) : Fin 2 → ℝ
  | 0 => (nm.1 : ℝ)
  | 1 => (β - α) * (nm.1 : ℝ)

@[simp, grind =]
theorem kdvSampleSol_zero (α β : ℝ) (n m : ℤ) : kdvSampleSol α β (n, m) 0 = (n : ℝ) := rfl

@[simp, grind =]
theorem kdvSampleSol_one (α β : ℝ) (n m : ℤ) :
    kdvSampleSol α β (n, m) 1 = (β - α) * (n : ℝ) := rfl

theorem kdvSampleSol_isQuadSolution (α β : ℝ) :
    IsQuadSolution (kdvQuad α β) (kdvSampleSol α β) := by
  intro n m
  ext i
  fin_cases i <;>
    · simp only [Fin.zero_eta, Fin.mk_one, kdvQuad_zero, kdvQuad_one, quadSlice_apply,
        kdvSampleSol_zero, kdvSampleSol_one, Fin.val_zero, Fin.val_one, Nat.cast_zero,
        Nat.cast_one, add_zero, Int.cast_add, Int.cast_one, Pi.zero_apply]
      ring

theorem kdvSampleSol_mem_kdvRegDomain {α β : ℝ} (hαβ : α ≠ β) (n m : ℤ) :
    quadSlice (kdvSampleSol α β) n m ∈ kdvRegDomain :=
  mem_kdvRegDomain_of_isQuadSolution hαβ (kdvSampleSol_isQuadSolution α β) n m

end SystemAndDomain

section Jacobians

/-- `kdvQuad α β` is everywhere Fréchet differentiable on `QuadJet 2`. -/
theorem differentiable_kdvQuad (α β : ℝ) : Differentiable ℝ (kdvQuad α β) := by
  have hcoord : ∀ (p : Fin 2 × Fin 2) (b : Fin 2),
      Differentiable ℝ (fun U : QuadJet 2 ↦ U p b) := by
    intro p b
    have hb : Differentiable ℝ (fun v : Fin 2 → ℝ ↦ v b) := differentiable_apply b
    have hp : Differentiable ℝ (fun U : QuadJet 2 ↦ U p) := differentiable_apply p
    exact hb.comp hp
  rw [differentiable_pi]
  intro i
  fin_cases i
  · exact (((hcoord (0, 0) 0).sub (hcoord (1, 1) 0)).mul
      ((hcoord (1, 0) 1).sub (hcoord (0, 1) 1))).sub_const α |>.add_const β
  · exact (((hcoord (0, 0) 1).sub (hcoord (1, 1) 1)).mul
      ((hcoord (1, 0) 0).sub (hcoord (0, 1) 0))).sub_const α |>.add_const β

private lemma kdvQuad_jacobian_entry (α β : ℝ) (U : QuadJet 2) (p q : Fin 2) (a b : Fin 2)
    {c₀ c₁ : ℝ}
    (hline : ∀ t : ℝ,
      kdvQuad α β (U + t • Pi.single (M := fun _ : Fin 2 × Fin 2 ↦ Fin 2 → ℝ) (p, q)
        (Pi.single b 1)) a = c₀ + t * c₁) :
    quadJacobian (kdvQuad α β) U p q a b = c₁ := by
  rw [quadJacobian_eq_deriv _ U ((differentiable_kdvQuad α β) U)]
  have hfun : (fun t : ℝ ↦
      kdvQuad α β (U + t • Pi.single (M := fun _ : Fin 2 × Fin 2 ↦ Fin 2 → ℝ) (p, q)
        (Pi.single b 1)) a) = fun t : ℝ ↦ c₀ + t * c₁ := funext hline
  rw [hfun]
  have hd : HasDerivAt (fun t : ℝ ↦ c₀ + t * c₁) c₁ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const c₁).const_add c₀
  exact hd.deriv

/-- Jacobian matrix $\mathrm{Q}_{(0,0)}(U)$. -/
theorem kdvQuad_jacobian_00 (α β : ℝ) (U : QuadJet 2) :
    quadJacobian (kdvQuad α β) U 0 0 = Matrix.of fun a b ↦ if a = b then
      (if a = 0 then U (1, 0) 1 - U (0, 1) 1 else U (1, 0) 0 - U (0, 1) 0) else 0 := by
  ext a b
  fin_cases a <;> fin_cases b
  all_goals
    simp only [Fin.zero_eta, Fin.mk_one]
    first
    | refine kdvQuad_jacobian_entry α β U 0 0 0 _ (c₀ := kdvQuad α β U 0) fun t ↦ ?_
    | refine kdvQuad_jacobian_entry α β U 0 0 1 _ (c₀ := kdvQuad α β U 1) fun t ↦ ?_
    simp [Matrix.of_apply]
  all_goals ring

/-- Jacobian matrix $\mathrm{Q}_{(1,1)}(U)$. -/
theorem kdvQuad_jacobian_11 (α β : ℝ) (U : QuadJet 2) :
    quadJacobian (kdvQuad α β) U 1 1 = Matrix.of fun a b ↦
      if a = b then
        (if a = 0 then -(U (1, 0) 1 - U (0, 1) 1) else -(U (1, 0) 0 - U (0, 1) 0))
      else 0 := by
  ext a b
  fin_cases a <;> fin_cases b
  all_goals
    simp only [Fin.zero_eta, Fin.mk_one]
    first
    | refine kdvQuad_jacobian_entry α β U 1 1 0 _ (c₀ := kdvQuad α β U 0) fun t ↦ ?_
    | refine kdvQuad_jacobian_entry α β U 1 1 1 _ (c₀ := kdvQuad α β U 1) fun t ↦ ?_
    simp [Matrix.of_apply]
  all_goals ring

/-- Jacobian matrix $\mathrm{Q}_{(1,0)}(U)$. -/
theorem kdvQuad_jacobian_10 (α β : ℝ) (U : QuadJet 2) :
    quadJacobian (kdvQuad α β) U 1 0 = Matrix.of fun a b ↦ if a = b then 0 else
      (if a = 0 then U (0, 0) 0 - U (1, 1) 0 else U (0, 0) 1 - U (1, 1) 1) := by
  ext a b
  fin_cases a <;> fin_cases b
  all_goals
    simp only [Fin.zero_eta, Fin.mk_one]
    first
    | refine kdvQuad_jacobian_entry α β U 1 0 0 _ (c₀ := kdvQuad α β U 0) fun t ↦ ?_
    | refine kdvQuad_jacobian_entry α β U 1 0 1 _ (c₀ := kdvQuad α β U 1) fun t ↦ ?_
    simp [Matrix.of_apply]
  all_goals ring

/-- Jacobian matrix $\mathrm{Q}_{(0,1)}(U)$. -/
theorem kdvQuad_jacobian_01 (α β : ℝ) (U : QuadJet 2) :
    quadJacobian (kdvQuad α β) U 0 1 = Matrix.of fun a b ↦
      if a = b then 0 else
        (if a = 0 then -(U (0, 0) 0 - U (1, 1) 0) else -(U (0, 0) 1 - U (1, 1) 1)) := by
  ext a b
  fin_cases a <;> fin_cases b
  all_goals
    simp only [Fin.zero_eta, Fin.mk_one]
    first
    | refine kdvQuad_jacobian_entry α β U 0 1 0 _ (c₀ := kdvQuad α β U 0) fun t ↦ ?_
    | refine kdvQuad_jacobian_entry α β U 0 1 1 _ (c₀ := kdvQuad α β U 1) fun t ↦ ?_
    simp [Matrix.of_apply]
  all_goals ring

theorem kdvQuad_jacobian_11_eq_neg_00 (α β : ℝ) (U : QuadJet 2) :
    quadJacobian (kdvQuad α β) U 1 1 = -quadJacobian (kdvQuad α β) U 0 0 := by
  rw [kdvQuad_jacobian_11, kdvQuad_jacobian_00]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem kdvQuad_jacobian_01_eq_neg_10 (α β : ℝ) (U : QuadJet 2) :
    quadJacobian (kdvQuad α β) U 0 1 = -quadJacobian (kdvQuad α β) U 1 0 := by
  rw [kdvQuad_jacobian_01, kdvQuad_jacobian_10]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Combined Jacobian identities for `kdvQuad α β`. -/
theorem kdvQuad_jacobians (α β : ℝ) (U : QuadJet 2) :
    quadJacobian (kdvQuad α β) U 0 0 = Matrix.of (fun a b ↦
      if a = b then (if a = 0 then U (1, 0) 1 - U (0, 1) 1 else U (1, 0) 0 - U (0, 1) 0) else 0) ∧
    quadJacobian (kdvQuad α β) U 1 1 = -quadJacobian (kdvQuad α β) U 0 0 ∧
    quadJacobian (kdvQuad α β) U 1 0 = Matrix.of (fun a b ↦
      if a = b then 0 else
        (if a = 0 then U (0, 0) 0 - U (1, 1) 0 else U (0, 0) 1 - U (1, 1) 1)) ∧
    quadJacobian (kdvQuad α β) U 0 1 = -quadJacobian (kdvQuad α β) U 1 0 :=
  ⟨kdvQuad_jacobian_00 α β U, kdvQuad_jacobian_11_eq_neg_00 α β U,
   kdvQuad_jacobian_10 α β U, kdvQuad_jacobian_01_eq_neg_10 α β U⟩

/-- None of the four Jacobian matrices vanish on `kdvRegDomain`. -/
theorem kdvQuad_jacobian_ne_zero_of_mem {α β : ℝ} {U : QuadJet 2} (hU : U ∈ kdvRegDomain)
    (p q : Fin 2) : quadJacobian (kdvQuad α β) U p q ≠ 0 := by
  rcases hU with ⟨hu00, _, _, hv10⟩
  fin_cases p <;> fin_cases q
  · intro h
    simp only [Fin.zero_eta] at h
    have h00 := congrFun (congrFun h 0) 0
    rw [kdvQuad_jacobian_00] at h00
    simp [hv10] at h00
  · intro h
    simp only [Fin.zero_eta, Fin.mk_one] at h
    have h01 := congrFun (congrFun h 0) 1
    rw [kdvQuad_jacobian_01] at h01
    simp at h01
    exact hu00 (by linarith)
  · intro h
    simp only [Fin.zero_eta, Fin.mk_one] at h
    have h01 := congrFun (congrFun h 0) 1
    rw [kdvQuad_jacobian_10] at h01
    simp [hu00] at h01
  · intro h
    simp only [Fin.mk_one] at h
    have h00 := congrFun (congrFun h 0) 0
    rw [kdvQuad_jacobian_11] at h00
    simp at h00
    exact hv10 (by linarith)

/-- On `kdvRegDomain`, $\mathrm{Q}_{(1,0)}(U) \neq -\mathrm{Q}_{(1,0)}(U)$ (confirming that
the printed $\mathrm{Q}_{(1,0)} = -\mathrm{Q}_{(1,0)}$ in the source paper is a typographical
slip for $\mathrm{Q}_{(1,0)} = -\mathrm{Q}_{(0,1)}$). -/
theorem kdvQuad_jacobian_10_ne_neg_self {α β : ℝ} {U : QuadJet 2} (hU : U ∈ kdvRegDomain) :
    quadJacobian (kdvQuad α β) U 1 0 ≠ -quadJacobian (kdvQuad α β) U 1 0 := by
  intro h
  have h01 := congrFun (congrFun h 0) 1
  rw [kdvQuad_jacobian_10] at h01
  simp only [Matrix.neg_apply, Matrix.of_apply, ↓reduceIte, zero_ne_one] at h01
  exact hU.1 (by linarith)

end Jacobians

section ClassQMembership

/-- All eight jet variables $(u_{p,q}, v_{p,q})$ appear non-trivially in `kdvQuad α β`. -/
theorem appearingVars_kdvQuad (α β : ℝ) : appearingVars (kdvQuad α β) = Finset.univ := by
  ext ⟨⟨p, q⟩, b⟩
  simp only [mem_appearingVars, Finset.mem_univ, iff_true]
  let U₀ : QuadJet 2 := fun r _ ↦ if r.1 = 0 ∧ r.2 = 0 ∨ r.1 = 1 ∧ r.2 = 0 then 1 else 0
  refine ⟨U₀, 2, ?_⟩
  fin_cases p <;> fin_cases q <;> fin_cases b <;> intro h
  · have := congrFun h 0; simp [U₀] at this
  · have := congrFun h 1; simp [U₀] at this
  · have := congrFun h 1; simp [U₀] at this
  · have := congrFun h 0; simp [U₀] at this
  · have := congrFun h 1; simp [U₀] at this
  · have := congrFun h 0; simp [U₀] at this
  · have := congrFun h 0; simp [U₀] at this
  · have := congrFun h 1; simp [U₀] at this

/-- The two-element variable pair $\{(c, 0), (c, 1)\} = \{u_c, v_c\}$ at lattice corner `c`. -/
def vertexVarPair (c : Fin 2 × Fin 2) : Finset ((Fin 2 × Fin 2) × Fin 2) :=
  {(c, 0), (c, 1)}

theorem vertexVarPair_card (c : Fin 2 × Fin 2) : (vertexVarPair c).card = 2 := by
  refine Finset.card_pair ?_
  intro h
  have := congrArg Prod.snd h
  simp at this

private lemma kdvQuad_eliminable_of_formula {α β : ℝ} (hαβ : α ≠ β)
    (c c' d1 d2 : Fin 2 × Fin 2) (a₀ a₁ : Fin 2) (ha01 : a₀ ≠ a₁)
    (s : ℝ) (hs : s = 1 ∨ s = -1)
    (hdistinct : c ≠ c' ∧ c ≠ d1 ∧ c ≠ d2 ∧ c' ≠ d1 ∧ c' ≠ d2 ∧ d1 ≠ d2)
    (hcover : ∀ x : Fin 2 × Fin 2, x = c ∨ x = c' ∨ x = d1 ∨ x = d2)
    (hc_reg : ∀ U : QuadJet 2, U ∈ kdvRegDomain ↔
      U c 0 - U c' 0 ≠ 0 ∧ U c 1 - U c' 1 ≠ 0 ∧
      U d1 0 - U d2 0 ≠ 0 ∧ U d1 1 - U d2 1 ≠ 0)
    (hc_eq : ∀ U : QuadJet 2,
      kdvQuad α β U a₀ = s * (U c 0 - U c' 0) * (U d1 1 - U d2 1) - α + β ∧
      kdvQuad α β U a₁ = s * (U c 1 - U c' 1) * (U d1 0 - U d2 0) - α + β)
    (e : QuadEdge)
    (hc_edge : c = quadVertexCoord (quadEdgeEndpoints e).1 ∨
      c = quadVertexCoord (quadEdgeEndpoints e).2) :
    IsEliminableOnEdge (kdvQuad α β) kdvRegDomain e (vertexVarPair c) := by
  have hab : α - β ≠ 0 := sub_ne_zero.mpr hαβ
  have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  rcases hdistinct with ⟨hcc', hcd1, hcd2, hc'd1, hc'd2, hd1d2⟩
  let Ω : Set (QuadJet 2) := {X | X d1 1 - X d2 1 ≠ 0 ∧ X d1 0 - X d2 0 ≠ 0}
  let sol : QuadJet 2 → QuadJet 2 := fun X ↦
    Function.update X c
      ![X c' 0 + s * ((α - β) / (X d1 1 - X d2 1)),
        X c' 1 + s * ((α - β) / (X d1 0 - X d2 0))]
  let X₀ : QuadJet 2 := fun r _ ↦ if r = d1 then 1 else 0
  have hX₀ : X₀ ∈ Ω := by simp [Ω, X₀, hd1d2.symm]
  refine ⟨?_, vertexVarPair_card c, ?_, Ω, ?_, ⟨X₀, hX₀⟩, sol, ?_, ?_, ?_⟩
  · intro v hv
    simp only [vertexVarPair, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;> exact hc_edge
  · intro U₁ hU₁ U₂ hU₂ hQ₁ hQ₂ hag
    have hd1 : U₁ d1 = U₂ d1 := funext fun b ↦ hag (d1, b) (by simp [vertexVarPair, hcd1.symm])
    have hd2 : U₁ d2 = U₂ d2 := funext fun b ↦ hag (d2, b) (by simp [vertexVarPair, hcd2.symm])
    have hc' : U₁ c' = U₂ c' := funext fun b ↦ hag (c', b) (by simp [vertexVarPair, hcc'.symm])
    have hreg2 := (hc_reg U₂).mp hU₂
    ext x b
    by_cases hxc : x = c
    · subst hxc
      fin_cases b
      · have e1 := congrFun hQ₁ a₀; have e2 := congrFun hQ₂ a₀
        rw [(hc_eq U₁).1, hd1, hd2, hc'] at e1
        rw [(hc_eq U₂).1] at e2
        simp only [Pi.zero_apply] at e1 e2
        have hmul : s * (U₁ x 0 - U₂ c' 0) * (U₂ d1 1 - U₂ d2 1) =
            s * (U₂ x 0 - U₂ c' 0) * (U₂ d1 1 - U₂ d2 1) := by linarith
        have h1 := mul_right_cancel₀ hreg2.2.2.2 hmul
        have h2 := mul_left_cancel₀ hs0 h1
        simp only [Fin.zero_eta]
        linarith
      · have e1 := congrFun hQ₁ a₁; have e2 := congrFun hQ₂ a₁
        rw [(hc_eq U₁).2, hd1, hd2, hc'] at e1
        rw [(hc_eq U₂).2] at e2
        simp only [Pi.zero_apply] at e1 e2
        have hmul : s * (U₁ x 1 - U₂ c' 1) * (U₂ d1 0 - U₂ d2 0) =
            s * (U₂ x 1 - U₂ c' 1) * (U₂ d1 0 - U₂ d2 0) := by linarith
        have h1 := mul_right_cancel₀ hreg2.2.2.1 hmul
        have h2 := mul_left_cancel₀ hs0 h1
        simp only [Fin.mk_one]
        linarith
    · exact hag (x, b) (by simp [vertexVarPair, hxc])
  · have hcoord : ∀ (p : Fin 2 × Fin 2) (b : Fin 2), Continuous (fun X : QuadJet 2 ↦ X p b) :=
      fun p b ↦ (continuous_apply b).comp (continuous_apply p)
    exact ((isOpen_ne (x := (0 : ℝ))).preimage ((hcoord d1 1).sub (hcoord d2 1))).inter
      ((isOpen_ne (x := (0 : ℝ))).preimage ((hcoord d1 0).sub (hcoord d2 0)))
  · intro X Y hXY
    have hd1 : X d1 = Y d1 := funext fun b ↦ hXY (d1, b) (by simp [vertexVarPair, hcd1.symm])
    have hd2 : X d2 = Y d2 := funext fun b ↦ hXY (d2, b) (by simp [vertexVarPair, hcd2.symm])
    have hc' : X c' = Y c' := funext fun b ↦ hXY (c', b) (by simp [vertexVarPair, hcc'.symm])
    ext ⟨p, q⟩ b
    by_cases hpq : (p, q) = c
    · subst hpq; fin_cases b <;> simp [sol, hd1, hd2, hc']
    · have hne : ((p, q), b) ∉ vertexVarPair c := by simp [vertexVarPair, hpq]
      simp [sol, hpq, hXY _ hne]
  · intro X hX
    refine ⟨?_, ?_, ?_⟩
    · rw [hc_reg]
      simp only [sol, Function.update_self, Function.update_of_ne hcc'.symm,
        Function.update_of_ne hcd1.symm, Function.update_of_ne hcd2.symm,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, add_sub_cancel_left]
      exact ⟨mul_ne_zero hs0 (div_ne_zero hab hX.1), mul_ne_zero hs0 (div_ne_zero hab hX.2),
        hX.2, hX.1⟩
    · ext i
      have ha0 : kdvQuad α β (sol X) a₀ = 0 := by
        rw [(hc_eq _).1]
        simp only [sol, Function.update_self, Function.update_of_ne hcc'.symm,
          Function.update_of_ne hcd1.symm, Function.update_of_ne hcd2.symm,
          Matrix.cons_val_zero, add_sub_cancel_left]
        calc
          s * (s * ((α - β) / (X d1 1 - X d2 1))) * (X d1 1 - X d2 1) - α + β
            = (s * s) * (((α - β) / (X d1 1 - X d2 1)) * (X d1 1 - X d2 1)) - α + β := by ring
          _ = 1 * (α - β) - α + β := by rw [hs2, div_mul_cancel₀ _ hX.1]
          _ = 0 := by ring
      have ha1 : kdvQuad α β (sol X) a₁ = 0 := by
        rw [(hc_eq _).2]
        simp only [sol, Function.update_self, Function.update_of_ne hcc'.symm,
          Function.update_of_ne hcd1.symm, Function.update_of_ne hcd2.symm,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, add_sub_cancel_left]
        calc
          s * (s * ((α - β) / (X d1 0 - X d2 0))) * (X d1 0 - X d2 0) - α + β
            = (s * s) * (((α - β) / (X d1 0 - X d2 0)) * (X d1 0 - X d2 0)) - α + β := by ring
          _ = 1 * (α - β) - α + β := by rw [hs2, div_mul_cancel₀ _ hX.2]
          _ = 0 := by ring
      fin_cases i <;> fin_cases a₀ <;> fin_cases a₁ <;>
        first | exact absurd rfl ha01 | exact ha0 | exact ha1
    · intro ⟨⟨p, q⟩, b⟩ hw
      have hpq : (p, q) ≠ c := by
        intro h; subst h; fin_cases b <;> simp [vertexVarPair] at hw
      simp [sol, hpq]
  · intro ⟨⟨p, q⟩, b⟩ _ hw
    have hpq : (p, q) ≠ c := by
      intro h; subst h; fin_cases b <;> simp [vertexVarPair] at hw
    rcases hcover (p, q) with h | h | h | h
    · exact False.elim (hpq h)
    · rw [h]
      refine ⟨X₀, hX₀, 2, ?_, ?_⟩
      · simp only [Ω, Set.mem_ofPred_eq, Function.update_of_ne hc'd1.symm,
          Function.update_of_ne hc'd2.symm]
        exact hX₀
      · fin_cases b
        · refine ⟨(c, 0), by simp [vertexVarPair], ?_⟩
          simp only [Fin.zero_eta, sol, Function.update_self,
            Function.update_of_ne hc'd1.symm, Function.update_of_ne hc'd2.symm,
            Matrix.cons_val_zero, X₀, hc'd1, ↓reduceIte]
          linarith
        · refine ⟨(c, 1), by simp [vertexVarPair], ?_⟩
          simp only [Fin.mk_one, sol, Function.update_self,
            Function.update_of_ne hc'd1.symm, Function.update_of_ne hc'd2.symm,
            Matrix.cons_val_one, Matrix.cons_val_fin_one, X₀, hc'd1, ↓reduceIte]
          linarith
    · rw [h]
      refine ⟨X₀, hX₀, 2, ?_, ?_⟩
      · fin_cases b
        · simp only [Ω, Set.mem_ofPred_eq, Fin.zero_eta, Function.update_self,
            Function.update_of_ne hd1d2.symm, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
            X₀, ↓reduceIte, hd1d2.symm]
          norm_num
        · simp only [Ω, Set.mem_ofPred_eq, Fin.mk_one, Function.update_self,
            Function.update_of_ne hd1d2.symm, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1),
            X₀, ↓reduceIte, hd1d2.symm]
          norm_num
      · fin_cases b
        · refine ⟨(c, 1), by simp [vertexVarPair], ?_⟩
          simp only [Fin.zero_eta, sol, X₀, Function.update_self, Function.update_of_ne hc'd1,
            Function.update_of_ne hd1d2.symm, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
            Matrix.cons_val_one, Matrix.cons_val_fin_one, ↓reduceIte, hd1d2.symm, sub_zero,
            div_one]
          intro heq
          have h1 := mul_left_cancel₀ hs0 (add_left_cancel heq)
          apply hab
          linarith
        · refine ⟨(c, 0), by simp [vertexVarPair], ?_⟩
          simp only [Fin.mk_one, sol, X₀, Function.update_self, Function.update_of_ne hc'd1,
            Function.update_of_ne hd1d2.symm, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1),
            Matrix.cons_val_zero, ↓reduceIte, hd1d2.symm, sub_zero, div_one]
          intro heq
          have h1 := mul_left_cancel₀ hs0 (add_left_cancel heq)
          apply hab
          linarith
    · rw [h]
      refine ⟨X₀, hX₀, 2, ?_, ?_⟩
      · fin_cases b
        · simp only [Ω, Set.mem_ofPred_eq, Fin.zero_eta, Function.update_self,
            Function.update_of_ne hd1d2, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
            X₀, ↓reduceIte, hd1d2.symm]
          norm_num
        · simp only [Ω, Set.mem_ofPred_eq, Fin.mk_one, Function.update_self,
            Function.update_of_ne hd1d2, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1),
            X₀, ↓reduceIte, hd1d2.symm]
          norm_num
      · fin_cases b
        · refine ⟨(c, 1), by simp [vertexVarPair], ?_⟩
          simp only [Fin.zero_eta, sol, X₀, Function.update_self, Function.update_of_ne hc'd2,
            Function.update_of_ne hd1d2, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
            Matrix.cons_val_one, Matrix.cons_val_fin_one, ↓reduceIte, hd1d2.symm, sub_zero,
            div_one]
          intro heq
          have h1 := mul_left_cancel₀ hs0 (add_left_cancel heq)
          norm_num at h1
          apply hab
          linarith
        · refine ⟨(c, 0), by simp [vertexVarPair], ?_⟩
          simp only [Fin.mk_one, sol, X₀, Function.update_self, Function.update_of_ne hc'd2,
            Function.update_of_ne hd1d2, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1),
            Matrix.cons_val_zero, ↓reduceIte, hd1d2.symm, sub_zero, div_one]
          intro heq
          have h1 := mul_left_cancel₀ hs0 (add_left_cancel heq)
          norm_num at h1
          apply hab
          linarith

/-- Vertex pair $(u_{0,0}, v_{0,0})$ is eliminable on edges $E_{12}$ (`e = 0`) and $E_{41}$
(`e = 3`). -/
theorem kdvQuad_eliminable_00 {α β : ℝ} (hαβ : α ≠ β) {e : QuadEdge} (he : e = 0 ∨ e = 3) :
    IsEliminableOnEdge (kdvQuad α β) kdvRegDomain e (vertexVarPair (0, 0)) := by
  refine kdvQuad_eliminable_of_formula hαβ (0, 0) (1, 1) (1, 0) (0, 1) 0 1 (by decide)
    1 (Or.inl rfl) (by decide) (by rintro ⟨a, b⟩; fin_cases a <;> fin_cases b <;> decide)
    (fun _ ↦ by simp [kdvRegDomain]) (fun _ ↦ ⟨by simp, by simp⟩) e ?_
  rcases he with rfl | rfl
  · simp
  · simp

/-- Vertex pair $(u_{1,1}, v_{1,1})$ is eliminable on edges $E_{23}$ (`e = 1`) and $E_{34}$
(`e = 2`). -/
theorem kdvQuad_eliminable_11 {α β : ℝ} (hαβ : α ≠ β) {e : QuadEdge} (he : e = 1 ∨ e = 2) :
    IsEliminableOnEdge (kdvQuad α β) kdvRegDomain e (vertexVarPair (1, 1)) := by
  refine kdvQuad_eliminable_of_formula hαβ (1, 1) (0, 0) (1, 0) (0, 1) 0 1 (by decide)
    (-1) (Or.inr rfl) (by decide) (by rintro ⟨a, b⟩; fin_cases a <;> fin_cases b <;> decide)
    ?_ (fun _ ↦ ⟨by simp, by simp⟩) e ?_
  · intro U
    simp only [kdvRegDomain, Set.mem_ofPred_eq, ne_eq]
    constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;> refine ⟨?_, ?_, h3, h4⟩ <;> intro h <;>
      apply_fun Neg.neg at h <;> simp_all
  · rcases he with rfl | rfl
    · simp
    · simp

/-- Vertex pair $(u_{1,0}, v_{1,0})$ is eliminable on edges $E_{12}$ (`e = 0`) and $E_{23}$
(`e = 1`). -/
theorem kdvQuad_eliminable_10 {α β : ℝ} (hαβ : α ≠ β) {e : QuadEdge} (he : e = 0 ∨ e = 1) :
    IsEliminableOnEdge (kdvQuad α β) kdvRegDomain e (vertexVarPair (1, 0)) := by
  refine kdvQuad_eliminable_of_formula hαβ (1, 0) (0, 1) (0, 0) (1, 1) 1 0 (by decide)
    1 (Or.inl rfl) (by decide) (by rintro ⟨a, b⟩; fin_cases a <;> fin_cases b <;> decide)
    ?_ (fun _ ↦ ⟨by simp; ring, by simp; ring⟩) e ?_
  · intro U
    simp only [kdvRegDomain, Set.mem_ofPred_eq, ne_eq]
    tauto
  · rcases he with rfl | rfl
    · simp
    · simp

/-- Vertex pair $(u_{0,1}, v_{0,1})$ is eliminable on edges $E_{34}$ (`e = 2`) and $E_{41}$
(`e = 3`). -/
theorem kdvQuad_eliminable_01 {α β : ℝ} (hαβ : α ≠ β) {e : QuadEdge} (he : e = 2 ∨ e = 3) :
    IsEliminableOnEdge (kdvQuad α β) kdvRegDomain e (vertexVarPair (0, 1)) := by
  refine kdvQuad_eliminable_of_formula hαβ (0, 1) (1, 0) (0, 0) (1, 1) 1 0 (by decide)
    (-1) (Or.inr rfl) (by decide) (by rintro ⟨a, b⟩; fin_cases a <;> fin_cases b <;> decide)
    ?_ (fun _ ↦ ⟨by simp; ring, by simp; ring⟩) e ?_
  · intro U
    simp only [kdvRegDomain, Set.mem_ofPred_eq, ne_eq]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨?_, ?_, h1, h2⟩ <;> intro h <;> apply_fun Neg.neg at h <;> simp_all
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨h3, h4, ?_, ?_⟩ <;> intro h <;> apply_fun Neg.neg at h <;> simp_all
  · rcases he with rfl | rfl
    · simp
    · simp

/-- For $\alpha \neq \beta$, the coupled discrete potential KdV system `kdvQuad α β` belongs to
class $\mathcal{Q}$ on `kdvRegDomain`. -/
theorem kdvQuad_inClassQ {α β : ℝ} (hαβ : α ≠ β) : InClassQ (kdvQuad α β) kdvRegDomain := by
  refine ⟨(differentiable_kdvQuad α β).differentiableOn, ?_, ?_⟩
  · intro p q
    exact ⟨quadSlice (kdvSampleSol α β) 0 0, kdvSampleSol_mem_kdvRegDomain hαβ 0 0,
      kdvQuad_jacobian_ne_zero_of_mem (kdvSampleSol_mem_kdvRegDomain hαβ 0 0) p q⟩
  · intro e
    fin_cases e
    · exact ⟨vertexVarPair (0, 0), kdvQuad_eliminable_00 hαβ (Or.inl rfl)⟩
    · exact ⟨vertexVarPair (1, 0), kdvQuad_eliminable_10 hαβ (Or.inr rfl)⟩
    · exact ⟨vertexVarPair (1, 1), kdvQuad_eliminable_11 hαβ (Or.inr rfl)⟩
    · exact ⟨vertexVarPair (0, 1), kdvQuad_eliminable_01 hαβ (Or.inr rfl)⟩

/-- All four vertex pairs $\{(u_{0,0}, v_{0,0}), (u_{1,0}, v_{1,0}), (u_{1,1}, v_{1,1}),
(u_{0,1}, v_{0,1})\}$ belong to the eliminable family $\mathcal{E}$ (equation `\eqref{eq:elim1}`).
-/
theorem vertexVarPair_subset_eliminableFamily {α β : ℝ} (hαβ : α ≠ β) :
    {vertexVarPair (0, 0), vertexVarPair (1, 0), vertexVarPair (1, 1), vertexVarPair (0, 1)} ⊆
      eliminableFamily (kdvQuad α β) kdvRegDomain := by
  intro E hE
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hE
  rcases hE with rfl | rfl | rfl | rfl
  · exact ⟨0, kdvQuad_eliminable_00 hαβ (Or.inl rfl)⟩
  · exact ⟨0, kdvQuad_eliminable_10 hαβ (Or.inl rfl)⟩
  · exact ⟨1, kdvQuad_eliminable_11 hαβ (Or.inl rfl)⟩
  · exact ⟨2, kdvQuad_eliminable_01 hαβ (Or.inl rfl)⟩

end ClassQMembership

section PolynomialConservationLaw

/-- Conserved density $\rho = u_{0,0} v_{1,0} - u_{1,0} v_{0,0}$ (equation `\eqref{eq:ex1cl}`). -/
def kdvPolyRho : JetFn 2 ℝ where
  stencil := {(0, 0), (1, 0)}
  toFun _ J := J (0, 0) 0 * J (1, 0) 1 - J (1, 0) 0 * J (0, 0) 1
  local_eq _ J₁ J₂ h := by
    rw [h (0, 0) (by simp), h (1, 0) (by simp)]

/-- Conserved flux $\sigma = u_{0,0} v_{0,1} - u_{0,1} v_{0,0}$ (equation `\eqref{eq:ex1cl}`). -/
def kdvPolySigma : JetFn 2 ℝ where
  stencil := {(0, 0), (0, 1)}
  toFun _ J := J (0, 0) 0 * J (0, 1) 1 - J (0, 1) 0 * J (0, 0) 1
  local_eq _ J₁ J₂ h := by
    rw [h (0, 0) (by simp), h (0, 1) (by simp)]

/-- Polynomial conservation law $(\mathcal{T} - 1)(\rho) = (\mathcal{S} - 1)(\sigma)$ on
solutions of `kdvQuad α β` (equations `\eqref{eq:ex1cl}`–`\eqref{eq:ex1cl1}`), proved via
elimination of $(u_{1,1}, v_{1,1})$. -/
theorem kdv_poly_conservationLaw (α β : ℝ) :
    IsConservationLaw (kdvQuad α β) kdvRegDomain kdvPolyRho kdvPolySigma := by
  intro u _ hu n m
  have h0 := congrFun (hu n m) 0
  have h1 := congrFun (hu n m) 1
  simp only [kdvQuad_zero, kdvQuad_one, quadSlice_apply, Fin.val_zero, Fin.val_one, Nat.cast_zero,
    Nat.cast_one, add_zero, Pi.zero_apply] at h0 h1
  rw [JetFn.eval_shift, JetFn.eval_shift]
  simp only [add_zero, JetFn.eval_def, kdvPolyRho, kdvPolySigma, JetFn.jetOf_apply]
  linear_combination -h0 + h1

end PolynomialConservationLaw

section SymmetriesAndLogConservationLaw

/-- Regularity along horizontal $n$-lines requiring $u_{n+1,m} - u_{n-1,m} \neq 0$ and
$v_{n+1,m} - v_{n-1,m} \neq 0$ for all $(n, m) \in \mathbb{Z}^2$. -/
def IsRegularNLine (u : ℤ × ℤ → Fin 2 → ℝ) : Prop :=
  ∀ n m : ℤ, u (n + 1, m) 0 - u (n - 1, m) 0 ≠ 0 ∧ u (n + 1, m) 1 - u (n - 1, m) 1 ≠ 0

theorem kdvSampleSol_isRegularNLine {α β : ℝ} (hαβ : α ≠ β) :
    IsRegularNLine (kdvSampleSol α β) := by
  intro n m
  simp only [kdvSampleSol_zero, kdvSampleSol_one, Int.cast_add, Int.cast_sub, Int.cast_one]
  refine ⟨by norm_num, ?_⟩
  have hba : β - α ≠ 0 := sub_ne_zero.mpr (Ne.symm hαβ)
  have hmul : (β - α) * ((n : ℝ) + 1) - (β - α) * ((n : ℝ) - 1) = 2 * (β - α) := by ring
  rw [hmul]
  exact mul_ne_zero two_ne_zero hba

/-- First-order autonomous symmetry generator in the $n$-direction (equation `\eqref{eq:sym1}`):
$F^{(0)} = (v_{1,0} - v_{-1,0})^{-1}$, $F^{(1)} = (u_{1,0} - u_{-1,0})^{-1}$. -/
noncomputable def kdvSym1 : JetFn 2 (Fin 2 → ℝ) where
  stencil := {(-1, 0), (1, 0)}
  toFun _ J
    | 0 => (J (1, 0) 1 - J (-1, 0) 1)⁻¹
    | 1 => (J (1, 0) 0 - J (-1, 0) 0)⁻¹
  local_eq _ J₁ J₂ h := by
    ext i
    fin_cases i <;> simp [h (1, 0) (by simp), h (-1, 0) (by simp)]

theorem kdvSym1_isFirstOrderInN : IsFirstOrderInN kdvSym1 := by
  intro p hp
  simp only [kdvSym1, Finset.mem_insert, Finset.mem_singleton] at hp ⊢
  rcases hp with rfl | rfl <;> simp

/-- Extended non-autonomous master symmetry generator (equation `\eqref{eq:msym1}`):
$M^{(0)} = n (v_{1,0} - v_{-1,0})^{-1}$, $M^{(1)} = n (u_{1,0} - u_{-1,0})^{-1}$, with
parameter infinitesimal $\xi = -1$. -/
noncomputable def kdvMasterSym : JetFn 2 (Fin 2 → ℝ) where
  stencil := {(-1, 0), (1, 0)}
  toFun nm J
    | 0 => (nm.1 : ℝ) * (J (1, 0) 1 - J (-1, 0) 1)⁻¹
    | 1 => (nm.1 : ℝ) * (J (1, 0) 0 - J (-1, 0) 0)⁻¹
  local_eq nm J₁ J₂ h := by
    ext i
    fin_cases i <;> simp [h (1, 0) (by simp), h (-1, 0) (by simp)]

theorem kdvMasterSym_isFirstOrderInN : IsFirstOrderInN kdvMasterSym := by
  intro p hp
  simp only [kdvMasterSym, Finset.mem_insert, Finset.mem_singleton] at hp ⊢
  rcases hp with rfl | rfl <;> simp

/-- Second first-order symmetry generator in the $n$-direction (equation `\eqref{eq:sym1b}`):
$S^{(0)} = n (v_{1,0} - v_{-1,0})^{-1} + u_{0,0} / (2(\alpha - \beta))$,
$S^{(1)} = n (u_{1,0} - u_{-1,0})^{-1} + v_{0,0} / (2(\alpha - \beta))$. -/
noncomputable def kdvSym1b (α β : ℝ) : JetFn 2 (Fin 2 → ℝ) where
  stencil := {(-1, 0), (0, 0), (1, 0)}
  toFun nm J
    | 0 => (nm.1 : ℝ) * (J (1, 0) 1 - J (-1, 0) 1)⁻¹ + J (0, 0) 0 / (2 * (α - β))
    | 1 => (nm.1 : ℝ) * (J (1, 0) 0 - J (-1, 0) 0)⁻¹ + J (0, 0) 1 / (2 * (α - β))
  local_eq nm J₁ J₂ h := by
    ext i
    fin_cases i <;> simp [h (1, 0) (by simp), h (-1, 0) (by simp), h (0, 0) (by simp)]

theorem kdvSym1b_isFirstOrderInN (α β : ℝ) : IsFirstOrderInN (kdvSym1b α β) := by
  intro p hp
  simp only [kdvSym1b, Finset.mem_insert, Finset.mem_singleton] at hp ⊢
  rcases hp with rfl | rfl | rfl <;> simp

private lemma kdv_component_identities
    {c u00 u11 um11 u20 v10 v01 vm10 v21 : ℝ}
    (hc : c ≠ 0)
    (h00a : (u00 - u11) * (v10 - v01) = c)
    (hm10b : (vm10 - v01) * (u00 - um11) = c)
    (h10b : (v10 - v21) * (u20 - u11) = c)
    (hu00 : u00 - u11 ≠ 0) (hum11 : u00 - um11 ≠ 0) (hu20 : u20 - u11 ≠ 0)
    (hu_np1 : u20 - u00 ≠ 0) (hu_m1 : u11 - um11 ≠ 0) :
    (v10 - v01) * ((v10 - vm10)⁻¹ - (v21 - v01)⁻¹) +
      (u00 - u11) * ((u20 - u00)⁻¹ - (u11 - um11)⁻¹) = 0 ∧
    (v10 - v01) * (0 - (v21 - v01)⁻¹) + (u00 - u11) * ((u20 - u00)⁻¹ - 0) = -1 := by
  have hv10 : v10 - v01 = c / (u00 - u11) := eq_div_of_mul_eq hu00 (by linarith)
  have hvm10 : vm10 - v01 = c / (u00 - um11) := eq_div_of_mul_eq hum11 (by linarith)
  have hv21 : v10 - v21 = c / (u20 - u11) := eq_div_of_mul_eq hu20 (by linarith)
  have hdiff1 : v10 - vm10 = c * (u11 - um11) / ((u00 - u11) * (u00 - um11)) := by
    have hsub : v10 - vm10 = (v10 - v01) - (vm10 - v01) := by ring
    rw [hsub, hv10, hvm10]
    field_simp
    ring
  have hdiff2 : v21 - v01 = c * (u20 - u00) / ((u00 - u11) * (u20 - u11)) := by
    have hsub : v21 - v01 = (v10 - v01) - (v10 - v21) := by ring
    rw [hsub, hv10, hv21]
    field_simp
    ring
  refine ⟨?_, ?_⟩
  · rw [hv10, hdiff1, hdiff2]
    field_simp
    ring
  · rw [hv10, hdiff2]
    field_simp
    ring

private lemma kdv_component_identities_at {α β : ℝ} (hαβ : α ≠ β)
    {u : ℤ × ℤ → Fin 2 → ℝ} (hD : ∀ n m : ℤ, quadSlice u n m ∈ kdvRegDomain)
    (hu : IsQuadSolution (kdvQuad α β) u) (hreg : IsRegularNLine u) (n m : ℤ) :
    ((u (n + 1, m) 1 - u (n, m + 1) 1) *
      ((u (n + 1, m) 1 - u (n - 1, m) 1)⁻¹ - (u (n + 2, m + 1) 1 - u (n, m + 1) 1)⁻¹) +
      (u (n, m) 0 - u (n + 1, m + 1) 0) *
      ((u (n + 2, m) 0 - u (n, m) 0)⁻¹ - (u (n + 1, m + 1) 0 - u (n - 1, m + 1) 0)⁻¹) = 0 ∧
    (u (n + 1, m) 1 - u (n, m + 1) 1) * (0 - (u (n + 2, m + 1) 1 - u (n, m + 1) 1)⁻¹) +
      (u (n, m) 0 - u (n + 1, m + 1) 0) * ((u (n + 2, m) 0 - u (n, m) 0)⁻¹ - 0) = -1) ∧
    ((u (n + 1, m) 0 - u (n, m + 1) 0) *
      ((u (n + 1, m) 0 - u (n - 1, m) 0)⁻¹ - (u (n + 2, m + 1) 0 - u (n, m + 1) 0)⁻¹) +
      (u (n, m) 1 - u (n + 1, m + 1) 1) *
      ((u (n + 2, m) 1 - u (n, m) 1)⁻¹ - (u (n + 1, m + 1) 1 - u (n - 1, m + 1) 1)⁻¹) = 0 ∧
    (u (n + 1, m) 0 - u (n, m + 1) 0) * (0 - (u (n + 2, m + 1) 0 - u (n, m + 1) 0)⁻¹) +
      (u (n, m) 1 - u (n + 1, m + 1) 1) * ((u (n + 2, m) 1 - u (n, m) 1)⁻¹ - 0) = -1) := by
  have hab : α - β ≠ 0 := sub_ne_zero.mpr hαβ
  have hq00_0 := congrFun (hu n m) 0
  have hq00_1 := congrFun (hu n m) 1
  have hqm1_0 := congrFun (hu (n - 1) m) 0
  have hqm1_1 := congrFun (hu (n - 1) m) 1
  have hqp1_0 := congrFun (hu (n + 1) m) 0
  have hqp1_1 := congrFun (hu (n + 1) m) 1
  simp only [kdvQuad_zero, kdvQuad_one, quadSlice_apply, Fin.val_zero, Fin.val_one, Nat.cast_zero,
    Nat.cast_one, add_zero, sub_add_cancel, Pi.zero_apply] at hq00_0 hq00_1 hqm1_0 hqm1_1
  simp only [kdvQuad_zero, kdvQuad_one, quadSlice_apply, Fin.val_zero, Fin.val_one, Nat.cast_zero,
    Nat.cast_one, add_zero, Pi.zero_apply] at hqp1_0 hqp1_1
  have d00 := hD n m
  have dm1 := hD (n - 1) m
  have dp1 := hD (n + 1) m
  simp only [kdvRegDomain, Set.mem_ofPred_eq, quadSlice_apply, Fin.val_zero, Fin.val_one,
    Nat.cast_zero, Nat.cast_one, add_zero, sub_add_cancel] at d00 dm1 dp1
  have ha : n + 1 + 1 = n + 2 := by ring
  rw [ha] at hqp1_0 hqp1_1 dp1
  have rp1 := hreg (n + 1) m
  have rm1 := hreg n (m + 1)
  refine ⟨?_, ?_⟩
  · exact kdv_component_identities hab
      (by linarith : (u (n, m) 0 - u (n + 1, m + 1) 0) * (u (n + 1, m) 1 - u (n, m + 1) 1) = α - β)
      (by linarith : (u (n - 1, m) 1 - u (n, m + 1) 1) * (u (n, m) 0 - u (n - 1, m + 1) 0) = α - β)
      (by linarith : (u (n + 1, m) 1 - u (n + 2, m + 1) 1) *
        (u (n + 2, m) 0 - u (n + 1, m + 1) 0) = α - β)
      d00.1 dm1.2.2.1 dp1.2.2.1
      (by simpa [add_assoc] using rp1.1) rm1.1
  · exact kdv_component_identities hab
      (by linarith : (u (n, m) 1 - u (n + 1, m + 1) 1) * (u (n + 1, m) 0 - u (n, m + 1) 0) = α - β)
      (by linarith : (u (n - 1, m) 0 - u (n, m + 1) 0) * (u (n, m) 1 - u (n - 1, m + 1) 1) = α - β)
      (by linarith : (u (n + 1, m) 0 - u (n + 2, m + 1) 0) *
        (u (n + 2, m) 1 - u (n + 1, m + 1) 1) = α - β)
      d00.2.1 dm1.2.2.2 dp1.2.2.2
      (by simpa [add_assoc] using rp1.2) rm1.2

private lemma kdv_master_four_terms_eq_neg_one {α β : ℝ} (hαβ : α ≠ β)
    {u : ℤ × ℤ → Fin 2 → ℝ} (hD : ∀ n m : ℤ, quadSlice u n m ∈ kdvRegDomain)
    (hu : IsQuadSolution (kdvQuad α β) u) (hreg : IsRegularNLine u) (n m : ℤ) :
    (∑ p : Fin 2, ∑ q : Fin 2,
      (quadJacobian (kdvQuad α β) (quadSlice u n m) p q).mulVec
        ((kdvMasterSym.shift p.1 q.1).eval u (n, m))) = fun _ ↦ (-1 : ℝ) := by
  rcases kdv_component_identities_at hαβ hD hu hreg n m with ⟨h_id0, h_id1⟩
  ext i
  simp only [Finset.sum_apply, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Nat.cast_zero,
    Nat.cast_one]
  rw [JetFn.eval_shift, JetFn.eval_shift, JetFn.eval_shift, JetFn.eval_shift]
  simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, add_zero, JetFn.eval_def,
    kdvMasterSym, JetFn.jetOf_apply, Int.cast_add, Int.cast_one, ← sub_eq_add_neg,
    kdvQuad_jacobian_00, kdvQuad_jacobian_10, kdvQuad_jacobian_01, kdvQuad_jacobian_11,
    quadSlice_apply, Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have ha1 : n + 1 + 1 = n + 2 := by ring
  have ha2 : n + 1 - 1 = n := by ring
  rw [ha1, ha2]
  fin_cases i
  · simp only [Fin.zero_eta, Matrix.of_apply, ↓reduceIte, zero_ne_one, zero_mul, zero_add,
      add_zero]
    linear_combination (n : ℝ) * h_id0.1 + h_id0.2
  · simp only [Fin.mk_one, Matrix.of_apply, ↓reduceIte, one_ne_zero, zero_mul, zero_add,
      add_zero]
    linear_combination (n : ℝ) * h_id1.1 + h_id1.2

/-- First-order generator `kdvSym1` satisfies the linearized determining equation on every
regular solution of `kdvQuad α β` when $\alpha \neq \beta$ (equation `\eqref{eq:sym1}`). -/
theorem kdv_sym1_isSymmetry {α β : ℝ} (hαβ : α ≠ β)
    {u : ℤ × ℤ → Fin 2 → ℝ} (hD : ∀ n m : ℤ, quadSlice u n m ∈ kdvRegDomain)
    (hu : IsQuadSolution (kdvQuad α β) u) (hreg : IsRegularNLine u) (n m : ℤ) :
    (∑ p : Fin 2, ∑ q : Fin 2,
      (quadJacobian (kdvQuad α β) (quadSlice u n m) p q).mulVec
        ((kdvSym1.shift p.1 q.1).eval u (n, m))) = 0 := by
  rcases kdv_component_identities_at hαβ hD hu hreg n m with ⟨h_id0, h_id1⟩
  ext i
  simp only [Finset.sum_apply, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Nat.cast_zero,
    Nat.cast_one, Pi.zero_apply]
  rw [JetFn.eval_shift, JetFn.eval_shift, JetFn.eval_shift, JetFn.eval_shift]
  simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, add_zero, JetFn.eval_def,
    kdvSym1, JetFn.jetOf_apply, ← sub_eq_add_neg, kdvQuad_jacobian_00, kdvQuad_jacobian_10,
    kdvQuad_jacobian_01, kdvQuad_jacobian_11, quadSlice_apply, Pi.add_apply, Matrix.mulVec,
    dotProduct, Fin.sum_univ_two]
  have ha1 : n + 1 + 1 = n + 2 := by ring
  have ha2 : n + 1 - 1 = n := by ring
  rw [ha1, ha2]
  fin_cases i
  · simp only [Fin.zero_eta, Matrix.of_apply, ↓reduceIte, zero_ne_one, zero_mul, zero_add,
      add_zero]
    linear_combination h_id0.1
  · simp only [Fin.mk_one, Matrix.of_apply, ↓reduceIte, one_ne_zero, zero_mul, zero_add,
      add_zero]
    linear_combination h_id1.1

/-- Extended master symmetry generator `(kdvMasterSym, -1)` satisfies the extended determining
equation $\sum_{p,q} \mathrm{Q}_{(p,q)} \mathcal{S}^p \mathcal{T}^q(\boldsymbol{M}) -
\partial_\alpha \boldsymbol{Q} = \boldsymbol{0}$ on regular solutions (equation
`\eqref{eq:msym1}`). -/
theorem kdv_masterSym_isExtendedSymmetry {α β : ℝ} (hαβ : α ≠ β)
    {u : ℤ × ℤ → Fin 2 → ℝ} (hD : ∀ n m : ℤ, quadSlice u n m ∈ kdvRegDomain)
    (hu : IsQuadSolution (kdvQuad α β) u) (hreg : IsRegularNLine u) (n m : ℤ) :
    (∑ p : Fin 2, ∑ q : Fin 2,
      (quadJacobian (kdvQuad α β) (quadSlice u n m) p q).mulVec
        ((kdvMasterSym.shift p.1 q.1).eval u (n, m))) +
      (-1 : ℝ) • (fun i ↦ deriv (fun a ↦ kdvQuad a β (quadSlice u n m) i) α) = 0 := by
  have hmain := kdv_master_four_terms_eq_neg_one hαβ hD hu hreg n m
  ext i
  have hderiv : deriv (fun a ↦ kdvQuad a β (quadSlice u n m) i) α = -1 := by
    fin_cases i
    · have hd : HasDerivAt
          (fun a ↦ ((quadSlice u n m) (0, 0) 0 - (quadSlice u n m) (1, 1) 0) *
            ((quadSlice u n m) (1, 0) 1 - (quadSlice u n m) (0, 1) 1) - a + β) (-1) α := by
        simpa using (((hasDerivAt_id α).const_sub _).add_const β)
      exact hd.deriv
    · have hd : HasDerivAt
          (fun a ↦ ((quadSlice u n m) (0, 0) 1 - (quadSlice u n m) (1, 1) 1) *
            ((quadSlice u n m) (1, 0) 0 - (quadSlice u n m) (0, 1) 0) - a + β) (-1) α := by
        simpa using (((hasDerivAt_id α).const_sub _).add_const β)
      exact hd.deriv
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hderiv, Pi.zero_apply]
  rw [congrFun hmain i]
  ring

/-- Second first-order generator `kdvSym1b α β` satisfies the linearized determining equation on
regular solutions when $\alpha \neq \beta$ (equation `\eqref{eq:sym1b}`). -/
theorem kdv_sym1b_isSymmetry {α β : ℝ} (hαβ : α ≠ β)
    {u : ℤ × ℤ → Fin 2 → ℝ} (hD : ∀ n m : ℤ, quadSlice u n m ∈ kdvRegDomain)
    (hu : IsQuadSolution (kdvQuad α β) u) (hreg : IsRegularNLine u) (n m : ℤ) :
    (∑ p : Fin 2, ∑ q : Fin 2,
      (quadJacobian (kdvQuad α β) (quadSlice u n m) p q).mulVec
        ((kdvSym1b α β |>.shift p.1 q.1).eval u (n, m))) = 0 := by
  have hab : α - β ≠ 0 := sub_ne_zero.mpr hαβ
  have hmaster := kdv_master_four_terms_eq_neg_one hαβ hD hu hreg n m
  have hq0 := congrFun (hu n m) 0
  have hq1 := congrFun (hu n m) 1
  simp only [kdvQuad_zero, kdvQuad_one, quadSlice_apply, Fin.val_zero, Fin.val_one, Nat.cast_zero,
    Nat.cast_one, add_zero, Pi.zero_apply] at hq0 hq1
  ext i
  have hm := congrFun hmaster i
  simp only [Finset.sum_apply, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Nat.cast_zero,
    Nat.cast_one, kdvQuad_jacobian_00, kdvQuad_jacobian_10, kdvQuad_jacobian_01,
    kdvQuad_jacobian_11, quadSlice_apply, Pi.zero_apply] at hm ⊢
  rw [JetFn.eval_shift, JetFn.eval_shift, JetFn.eval_shift, JetFn.eval_shift] at hm
  rw [JetFn.eval_shift, JetFn.eval_shift, JetFn.eval_shift, JetFn.eval_shift]
  simp only [add_zero, JetFn.eval_def, kdvMasterSym, kdvSym1b, JetFn.jetOf_apply, Int.cast_add,
    Int.cast_one, ← sub_eq_add_neg, Pi.add_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two] at hm ⊢
  fin_cases i
  · simp only [Fin.zero_eta, Matrix.of_apply, ↓reduceIte, zero_ne_one, zero_mul, zero_add,
      add_zero] at hm ⊢
    have hscale :
        (u (n + 1, m) 1 - u (n, m + 1) 1) * (u (n, m) 0 / (2 * (α - β))) +
        -(u (n + 1, m) 1 - u (n, m + 1) 1) * (u (n + 1, m + 1) 0 / (2 * (α - β))) +
        ((u (n, m) 0 - u (n + 1, m + 1) 0) * (u (n + 1, m) 1 / (2 * (α - β))) +
        -(u (n, m) 0 - u (n + 1, m + 1) 0) * (u (n, m + 1) 1 / (2 * (α - β)))) = 1 := by
      have hnum : (u (n, m) 0 - u (n + 1, m + 1) 0) * (u (n + 1, m) 1 - u (n, m + 1) 1) = α - β :=
        by linarith
      calc
        _ = 2 * ((u (n, m) 0 - u (n + 1, m + 1) 0) * (u (n + 1, m) 1 - u (n, m + 1) 1)) /
              (2 * (α - β)) := by ring
        _ = (2 * (α - β)) / (2 * (α - β)) := by rw [hnum]
        _ = 1 := div_self (mul_ne_zero two_ne_zero hab)
    linear_combination hm + hscale
  · simp only [Fin.mk_one, Matrix.of_apply, ↓reduceIte, one_ne_zero, zero_mul, zero_add,
      add_zero] at hm ⊢
    have hscale :
        (u (n, m) 1 - u (n + 1, m + 1) 1) * (u (n + 1, m) 0 / (2 * (α - β))) +
        -(u (n, m) 1 - u (n + 1, m + 1) 1) * (u (n, m + 1) 0 / (2 * (α - β))) +
        ((u (n + 1, m) 0 - u (n, m + 1) 0) * (u (n, m) 1 / (2 * (α - β))) +
        -(u (n + 1, m) 0 - u (n, m + 1) 0) * (u (n + 1, m + 1) 1 / (2 * (α - β)))) = 1 := by
      have hnum : (u (n, m) 1 - u (n + 1, m + 1) 1) * (u (n + 1, m) 0 - u (n, m + 1) 0) = α - β :=
        by linarith
      calc
        _ = 2 * ((u (n, m) 1 - u (n + 1, m + 1) 1) * (u (n + 1, m) 0 - u (n, m + 1) 0)) /
              (2 * (α - β)) := by ring
        _ = (2 * (α - β)) / (2 * (α - β)) := by rw [hnum]
        _ = 1 := div_self (mul_ne_zero two_ne_zero hab)
    linear_combination hm + hscale

/-- Polynomial argument $P = (u_{1,0} - u_{-1,0})(v_{1,0} - v_{-1,0})$ of the logarithmic
conserved density. -/
def kdvLogArgP : JetFn 2 ℝ where
  stencil := {(-1, 0), (1, 0)}
  toFun _ J := (J (1, 0) 0 - J (-1, 0) 0) * (J (1, 0) 1 - J (-1, 0) 1)
  local_eq _ J₁ J₂ h := by
    rw [h (1, 0) (by simp), h (-1, 0) (by simp)]

/-- Polynomial argument $G = (u_{0,1} - u_{-1,0})(v_{0,1} - v_{-1,0})$ of the logarithmic
conserved flux. -/
def kdvLogArgG : JetFn 2 ℝ where
  stencil := {(-1, 0), (0, 1)}
  toFun _ J := (J (0, 1) 0 - J (-1, 0) 0) * (J (0, 1) 1 - J (-1, 0) 1)
  local_eq _ J₁ J₂ h := by
    rw [h (0, 1) (by simp), h (-1, 0) (by simp)]

/-- Logarithmic conserved density $\rho = \ln((u_{1,0} - u_{-1,0})(v_{1,0} - v_{-1,0}))$
(Section 3.1.1). -/
noncomputable def kdvLogRho : JetFn 2 ℝ where
  stencil := {(-1, 0), (1, 0)}
  toFun nm J := Real.log (kdvLogArgP.toFun nm J)
  local_eq nm J₁ J₂ h := congrArg Real.log (kdvLogArgP.local_eq nm J₁ J₂ h)

/-- Logarithmic conserved flux $\sigma = \ln((u_{0,1} - u_{-1,0})(v_{0,1} - v_{-1,0}))$
(Section 3.1.1). -/
noncomputable def kdvLogSigma : JetFn 2 ℝ where
  stencil := {(-1, 0), (0, 1)}
  toFun nm J := Real.log (kdvLogArgG.toFun nm J)
  local_eq nm J₁ J₂ h := congrArg Real.log (kdvLogArgG.local_eq nm J₁ J₂ h)

/-- Multiplicative conservation identity $\mathcal{T}(P) \cdot G = \mathcal{S}(G) \cdot P$ on
regular solutions of `kdvQuad α β` when $\alpha \neq \beta$. -/
theorem kdvLogArg_mul_identity {α β : ℝ} (hαβ : α ≠ β)
    {u : ℤ × ℤ → Fin 2 → ℝ} (hD : ∀ n m : ℤ, quadSlice u n m ∈ kdvRegDomain)
    (hu : IsQuadSolution (kdvQuad α β) u) (n m : ℤ) :
    (kdvLogArgP.shift 0 1).eval u (n, m) * kdvLogArgG.eval u (n, m) =
      (kdvLogArgG.shift 1 0).eval u (n, m) * kdvLogArgP.eval u (n, m) := by
  have hab : α - β ≠ 0 := sub_ne_zero.mpr hαβ
  have hq00_0 := congrFun (hu n m) 0
  have hq00_1 := congrFun (hu n m) 1
  have hqm1_0 := congrFun (hu (n - 1) m) 0
  have hqm1_1 := congrFun (hu (n - 1) m) 1
  simp only [kdvQuad_zero, kdvQuad_one, quadSlice_apply, Fin.val_zero, Fin.val_one, Nat.cast_zero,
    Nat.cast_one, add_zero, sub_add_cancel, Pi.zero_apply] at hq00_0 hq00_1 hqm1_0 hqm1_1
  have d00 := hD n m
  have dm1 := hD (n - 1) m
  simp only [kdvRegDomain, Set.mem_ofPred_eq, quadSlice_apply, Fin.val_zero, Fin.val_one,
    Nat.cast_zero, Nat.cast_one, add_zero, sub_add_cancel] at d00 dm1
  have hv10 : u (n + 1, m) 1 - u (n, m + 1) 1 = (α - β) / (u (n, m) 0 - u (n + 1, m + 1) 0) :=
    eq_div_of_mul_eq d00.1 (by linarith)
  have hu10 : u (n + 1, m) 0 - u (n, m + 1) 0 = (α - β) / (u (n, m) 1 - u (n + 1, m + 1) 1) :=
    eq_div_of_mul_eq d00.2.1 (by linarith)
  have hvm10 : u (n - 1, m) 1 - u (n, m + 1) 1 =
      (α - β) / (u (n, m) 0 - u (n - 1, m + 1) 0) :=
    eq_div_of_mul_eq dm1.2.2.1 (by linarith)
  have hum10 : u (n - 1, m) 0 - u (n, m + 1) 0 =
      (α - β) / (u (n, m) 1 - u (n - 1, m + 1) 1) :=
    eq_div_of_mul_eq dm1.2.2.2 (by linarith)
  have hdu : u (n + 1, m) 0 - u (n - 1, m) 0 =
      (α - β) * (u (n + 1, m + 1) 1 - u (n - 1, m + 1) 1) /
        ((u (n, m) 1 - u (n + 1, m + 1) 1) * (u (n, m) 1 - u (n - 1, m + 1) 1)) := by
    have hsub : u (n + 1, m) 0 - u (n - 1, m) 0 =
        (u (n + 1, m) 0 - u (n, m + 1) 0) - (u (n - 1, m) 0 - u (n, m + 1) 0) := by ring
    rw [hsub, hu10, hum10]
    field_simp [d00.2.1, dm1.2.2.2]
    ring
  have hdv : u (n + 1, m) 1 - u (n - 1, m) 1 =
      (α - β) * (u (n + 1, m + 1) 0 - u (n - 1, m + 1) 0) /
        ((u (n, m) 0 - u (n + 1, m + 1) 0) * (u (n, m) 0 - u (n - 1, m + 1) 0)) := by
    have hsub : u (n + 1, m) 1 - u (n - 1, m) 1 =
        (u (n + 1, m) 1 - u (n, m + 1) 1) - (u (n - 1, m) 1 - u (n, m + 1) 1) := by ring
    rw [hsub, hv10, hvm10]
    field_simp [d00.1, dm1.2.2.1]
    ring
  have hgu : u (n, m + 1) 0 - u (n - 1, m) 0 =
      -(α - β) / (u (n, m) 1 - u (n - 1, m + 1) 1) := by
    rw [show u (n, m + 1) 0 - u (n - 1, m) 0 = -(u (n - 1, m) 0 - u (n, m + 1) 0) by ring, hum10]
    ring
  have hgv : u (n, m + 1) 1 - u (n - 1, m) 1 =
      -(α - β) / (u (n, m) 0 - u (n - 1, m + 1) 0) := by
    rw [show u (n, m + 1) 1 - u (n - 1, m) 1 = -(u (n - 1, m) 1 - u (n, m + 1) 1) by ring, hvm10]
    ring
  rw [JetFn.eval_shift, JetFn.eval_shift]
  simp only [add_zero, JetFn.eval_def, kdvLogArgP, kdvLogArgG, JetFn.jetOf_apply]
  have ha1 : (n + -1 : ℤ) = n - 1 := by ring
  have ha2 : (n + 1 + -1 : ℤ) = n := by ring
  rw [ha1, ha2, hdu, hdv, hgu, hgv]
  field_simp [d00.1, d00.2.1, dm1.2.2.1, dm1.2.2.2, hab]
  ring

/-- Logarithmic conservation law $(\mathcal{T} - 1)(\rho) = (\mathcal{S} - 1)(\sigma)$ for
$\rho = \ln((u_{1,0} - u_{-1,0})(v_{1,0} - v_{-1,0}))$ and
$\sigma = \ln((u_{0,1} - u_{-1,0})(v_{0,1} - v_{-1,0}))$ on positive regular solutions of
`kdvQuad α β` (Section 3.1.1). -/
theorem kdv_log_conservationLaw {α β : ℝ} (hαβ : α ≠ β)
    {u : ℤ × ℤ → Fin 2 → ℝ} (hD : ∀ n m : ℤ, quadSlice u n m ∈ kdvRegDomain)
    (hu : IsQuadSolution (kdvQuad α β) u)
    (hP : ∀ n m : ℤ, 0 < kdvLogArgP.eval u (n, m))
    (hG : ∀ n m : ℤ, 0 < kdvLogArgG.eval u (n, m)) (n m : ℤ) :
    (kdvLogRho.shift 0 1).eval u (n, m) - kdvLogRho.eval u (n, m) =
      (kdvLogSigma.shift 1 0).eval u (n, m) - kdvLogSigma.eval u (n, m) := by
  have hmul := kdvLogArg_mul_identity hαβ hD hu n m
  have hP0 := hP n m
  have hP1 := hP n (m + 1)
  have hG0 := hG n m
  have hG1 := hG (n + 1) m
  simp only [JetFn.eval_shift, add_zero] at hmul
  have hlog : Real.log (kdvLogArgP.eval u (n, m + 1) * kdvLogArgG.eval u (n, m)) =
      Real.log (kdvLogArgG.eval u (n + 1, m) * kdvLogArgP.eval u (n, m)) :=
    congrArg Real.log hmul
  rw [Real.log_mul hP1.ne' hG0.ne', Real.log_mul hG1.ne' hP0.ne'] at hlog
  rw [JetFn.eval_shift, JetFn.eval_shift]
  simp only [add_zero, JetFn.eval_def, kdvLogRho, kdvLogSigma] at hlog ⊢
  linarith

/-- Non-vacuity witness for the positivity hypotheses of `kdv_log_conservationLaw` on
`kdvSampleSol α β` whenever $\alpha < \beta$. -/
theorem kdvSampleSol_logArgs_pos {α β : ℝ} (hαβ : α < β) (n m : ℤ) :
    0 < kdvLogArgP.eval (kdvSampleSol α β) (n, m) ∧
      0 < kdvLogArgG.eval (kdvSampleSol α β) (n, m) := by
  have hba : 0 < β - α := sub_pos.mpr hαβ
  simp only [JetFn.eval_def, kdvLogArgP, kdvLogArgG, JetFn.jetOf_apply, kdvSampleSol_zero,
    kdvSampleSol_one, Int.cast_add, Int.cast_sub, Int.cast_one, add_zero, ← sub_eq_add_neg]
  refine ⟨?_, ?_⟩
  · have hval : (((n : ℝ) + 1) - ((n : ℝ) - 1)) *
        ((β - α) * ((n : ℝ) + 1) - (β - α) * ((n : ℝ) - 1)) = 4 * (β - α) := by ring
    rw [hval]
    linarith
  · have hval : ((n : ℝ) - ((n : ℝ) - 1)) *
        ((β - α) * (n : ℝ) - (β - α) * ((n : ℝ) - 1)) = β - α := by ring
    rw [hval]
    exact hba

end SymmetriesAndLogConservationLaw

section LatticeTranspose

/-- Under lattice transposition $(n, m) \leftrightarrow (m, n)$, `kdvQuad α β` transforms into
`-kdvQuad β α` (Remark 3: invariance of the zero locus under $(u_{i,j}, v_{i,j}) \leftrightarrow
(u_{j,i}, v_{j,i})$ and $(\alpha, \beta) \leftrightarrow (\beta, \alpha)$). -/
theorem transposeQuad_kdvQuad (α β : ℝ) :
    transposeQuad (kdvQuad α β) = fun U i ↦ -kdvQuad β α U i := by
  ext U i
  fin_cases i
  · simp only [Fin.zero_eta, transposeQuad_apply, kdvQuad_zero]
    ring
  · simp only [Fin.mk_one, transposeQuad_apply, kdvQuad_one]
    ring

theorem transpose_kdvRegDomain :
    {U : QuadJet 2 | (fun p ↦ U (p.2, p.1)) ∈ kdvRegDomain} = kdvRegDomain := by
  ext U
  simp only [Set.mem_ofPred_eq, kdvRegDomain, ne_eq]
  constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;> refine ⟨h1, h2, ?_, ?_⟩
  · intro h; exact h3 (by linarith)
  · intro h; exact h4 (by linarith)
  · intro h; exact h3 (by linarith)
  · intro h; exact h4 (by linarith)

/-- Regularity along vertical $m$-lines requiring $u_{n,m+1} - u_{n,m-1} \neq 0$ and
$v_{n,m+1} - v_{n,m-1} \neq 0$ for all $(n, m) \in \mathbb{Z}^2$. -/
def IsRegularMLine (u : ℤ × ℤ → Fin 2 → ℝ) : Prop :=
  ∀ n m : ℤ, u (n, m + 1) 0 - u (n, m - 1) 0 ≠ 0 ∧ u (n, m + 1) 1 - u (n, m - 1) 1 ≠ 0

/-- First-order symmetry generator in the $m$-direction obtained by lattice transposition
$F_m^{(0)} = (v_{0,1} - v_{0,-1})^{-1}$, $F_m^{(1)} = (u_{0,1} - u_{0,-1})^{-1}$ (Remark 3). -/
noncomputable def kdvSym1M : JetFn 2 (Fin 2 → ℝ) := transposeJet kdvSym1

/-- Deduction of the $m$-direction symmetry `kdvSym1M` of `kdvQuad α β` from the $n$-direction
symmetry `kdvSym1` of `kdvQuad β α` via `isSymmetry_transposeQuad` and `transposeQuad_kdvQuad`
(Remark 3). -/
theorem kdv_sym1M_isSymmetry {α β : ℝ} (hαβ : α ≠ β)
    {u : ℤ × ℤ → Fin 2 → ℝ} (hD : ∀ n m : ℤ, quadSlice u n m ∈ kdvRegDomain)
    (hu : IsQuadSolution (kdvQuad α β) u) (hreg_m : IsRegularMLine u) (n m : ℤ) :
    (∑ p : Fin 2, ∑ q : Fin 2,
      (quadJacobian (kdvQuad α β) (quadSlice u n m) p q).mulVec
        ((kdvSym1M.shift p.1 q.1).eval u (n, m))) = 0 := by
  have hu_tr : IsQuadSolution (kdvQuad β α) (transposeGrid u) := by
    have htr := (isQuadSolution_transposeQuad_iff (kdvQuad β α) (transposeGrid u)).mp
    simp only [transposeGrid_transposeGrid, transposeQuad_kdvQuad] at htr
    refine htr fun x y ↦ ?_
    ext i
    simp [hu x y]
  have hD_tr : ∀ a b : ℤ, quadSlice (transposeGrid u) a b ∈ kdvRegDomain := by
    intro a b
    have hmem : quadSlice u b a ∈ {U : QuadJet 2 | (fun p ↦ U (p.2, p.1)) ∈ kdvRegDomain} := by
      rw [transpose_kdvRegDomain]
      exact hD b a
    exact hmem
  have hreg_tr : IsRegularNLine (transposeGrid u) := fun a b ↦ hreg_m b a
  have hsym := kdv_sym1_isSymmetry hαβ.symm hD_tr hu_tr hreg_tr m n
  have hjac_neg : ∀ p q : Fin 2,
      quadJacobian (transposeQuad (kdvQuad β α)) (quadSlice u n m) p q =
        -quadJacobian (kdvQuad α β) (quadSlice u n m) p q := by
    intro p q
    rw [transposeQuad_kdvQuad β α]
    have hdiff_neg : Differentiable ℝ (fun U : QuadJet 2 ↦ fun i ↦ -kdvQuad α β U i) :=
      (differentiable_kdvQuad α β).neg
    ext a b
    rw [quadJacobian_eq_deriv _ _ (hdiff_neg (quadSlice u n m))]
    change deriv (fun t : ℝ ↦
        -kdvQuad α β (quadSlice u n m + t •
          Pi.single (M := fun _ : Fin 2 × Fin 2 ↦ Fin 2 → ℝ) (p, q) (Pi.single b 1)) a) 0 =
      -(quadJacobian (kdvQuad α β) (quadSlice u n m) p q a b)
    rw [quadJacobian_eq_deriv _ _ ((differentiable_kdvQuad α β) (quadSlice u n m))]
    exact deriv.neg
  have hJ : ∀ p q : Fin 2,
      quadJacobian (kdvQuad α β) (quadSlice u n m) p q =
        -quadJacobian (kdvQuad β α) (quadSlice (transposeGrid u) m n) q p := by
    intro p q
    have h1 := quadJacobian_transposeQuad (kdvQuad β α) (quadSlice u n m) p q
    rw [hjac_neg p q] at h1
    exact neg_eq_iff_eq_neg.mp h1
  have hS : ∀ p q : Fin 2,
      (kdvSym1M.shift p.1 q.1).eval u (n, m) =
        (kdvSym1.shift q.1 p.1).eval (transposeGrid u) (m, n) := by
    intro p q
    simp only [kdvSym1M, JetFn.eval_shift]
    have htr := eval_transposeJet kdvSym1 (transposeGrid u) (n + p.1) (m + q.1)
    simp only [transposeGrid_transposeGrid] at htr
    rw [htr, add_comm (m : ℤ) q.1, add_comm (n : ℤ) p.1]
  simp only [hJ, hS, Matrix.neg_mulVec, Finset.sum_neg_distrib, neg_eq_zero]
  rw [Finset.sum_comm]
  exact hsym

/-- Non-degenerate joint witness for `kdv_sym1M_isSymmetry` ($\alpha \neq \beta$). -/
theorem kdv_sym1M_nonvacuous {α β : ℝ} (hαβ : α ≠ β) :
    ∃ u, (∀ n m, quadSlice u n m ∈ kdvRegDomain) ∧ IsQuadSolution (kdvQuad α β) u ∧
      IsRegularMLine u ∧ u (0, 1) 0 = 1 := by
  refine ⟨transposeGrid (kdvSampleSol β α), fun n m ↦ ?_, ?_, fun n m ↦ ?_, by
    simp [transposeGrid_apply, kdvSampleSol_zero]⟩
  · change quadSlice (kdvSampleSol β α) m n ∈
      {U : QuadJet 2 | (fun p ↦ U (p.2, p.1)) ∈ kdvRegDomain}
    rw [transpose_kdvRegDomain]; exact kdvSampleSol_mem_kdvRegDomain hαβ.symm m n
  · have htr : IsQuadSolution (transposeQuad (kdvQuad α β)) (kdvSampleSol β α) := fun x y ↦ by
      rw [transposeQuad_kdvQuad]; ext i; simp [kdvSampleSol_isQuadSolution β α x y]
    exact (isQuadSolution_transposeQuad_iff (kdvQuad α β) (transposeGrid (kdvSampleSol β α))).mp
      (by simpa only [transposeGrid_transposeGrid] using htr)
  · simp only [transposeGrid_apply, kdvSampleSol_zero, kdvSampleSol_one, Int.cast_add, Int.cast_sub,
      Int.cast_one]
    exact ⟨by norm_num, fun h ↦ sub_ne_zero.mpr hαβ (by linarith)⟩

end LatticeTranspose

end Papers.arxiv_2209_00524
