module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Louis Brady, Pavlos Xenitidis, "Systems of difference equations, symmetries and integrability
conditions", arXiv:2209.00524 (v1), https://arxiv.org/abs/2209.00524. Original paper copyright
(c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2209_00524.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Equiv
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Systems of Difference Equations on Elementary Quadrilaterals, Symmetries, and Conservation Laws

This module proves the general theorems and structural properties of lattice shift operators,
class $\mathcal{Q}$ quad systems, prolongation vector fields, symmetries, extended symmetries,
conservation laws, and lattice-direction transposition from Section 2 (Sections 2.1–2.3) and
Section 3 (Remark 3) of Louis Brady and Pavlos Xenitidis, *"Systems of difference equations,
symmetries and integrability conditions"* (`arXiv:2209.00524v1`).

## Main declarations

- `gridShiftS_zpow_apply`, `gridShiftT_zpow_apply`, `gridShiftS_comm_gridShiftT`,
  `gridShiftS_zpow_comp_gridShiftT_zpow`, `matShiftS_comm_matShiftT`, `quadSlice_vecShift`
- `fderiv_quad_eq_sum`, `quadJacobian_eq_deriv`, `quadVertexCoord_injective`,
  `isOnEdge_card_split`
- `JetFn.shift_shift`, `JetFn.partialDeriv_toFun_of_notMem`, `JetFn.prolongVecField_eval_eq_sum`,
  `JetFn.symmBracket_eval_apply`, `JetFn.symmBracket_skew_eval`, `JetFn.symmBracket_self_eval`
- `isSymmetry_iff_four_terms`, `isExtendedSymmetry_iff_five_terms`,
  `determining_eq_of_solution_flow`
- `IsTrivialConservationLaw.isConservationLaw`, `isConservationLaw_log_of_mul`
- `transposeGrid_transposeGrid`, `transposeQuad_transposeQuad`, `quadSlice_transposeGrid`,
  `isQuadSolution_transposeQuad_iff`, `quadJacobian_transposeQuad`, `eval_transposeJet`,
  `isSymmetry_transposeQuad`

## Source correspondence

- `main.tex` (`arXiv:2209.00524v1`):
  - Section 2.1 (Notation)
  - Section 2.2 (Class $\mathcal{Q}$ of quad systems: Definition `def:class`, Figure `fig:quad`,
    eliminable and dynamical variables)
  - Section 2.3 (Symmetries, extended symmetries, prolongation vector fields, commutator,
    conservation laws, trivial conservation laws)
  - Section 3, Remark 3 (Lattice-direction transpose $(n, m) \leftrightarrow (m, n)$)

## Formalization Notes

None in this module.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2209_00524

section LatticeShifts

private lemma shift_zpow_coord_apply {A : Type*} [Ring A] (Δn Δm : ℤ)
    (e : (ℤ × ℤ → A) ≃+* (ℤ × ℤ → A))
    (hfwd : ∀ g n m, e g (n, m) = g (n + Δn, m + Δm))
    (hbwd : ∀ g n m, e.symm g (n, m) = g (n - Δn, m - Δm))
    (p : ℤ) (f : ℤ × ℤ → A) (n m : ℤ) :
    (e ^ p) f (n, m) = f (n + p * Δn, m + p * Δm) := by
  have hpow : ∀ k : ℕ, ∀ g : ℤ × ℤ → A, ∀ x y : ℤ,
      (e ^ k) g (x, y) = g (x + k * Δn, y + k * Δm) := by
    intro k
    induction k with
    | zero => intro g x y; simp
    | succ k ih =>
        intro g x y
        rw [pow_succ']
        change (e ((e ^ k) g)) (x, y) = _
        rw [hfwd, ih]
        push_cast; ring_nf
  have hsymm : ∀ k : ℕ, ∀ g : ℤ × ℤ → A, ∀ x y : ℤ,
      (e.symm ^ k) g (x, y) = g (x - k * Δn, y - k * Δm) := by
    intro k
    induction k with
    | zero => intro g x y; simp
    | succ k ih =>
        intro g x y
        rw [pow_succ']
        change (e.symm ((e.symm ^ k) g)) (x, y) = _
        rw [hbwd, ih]
        push_cast; ring_nf
  cases p with
  | ofNat k => simpa using hpow k f n m
  | negSucc k =>
      rw [zpow_negSucc, ← inv_pow]
      change (e.symm ^ (k + 1)) f (n, m) = _
      rw [hsymm]
      have hneg : (Int.negSucc k : ℤ) = -((k + 1 : ℕ) : ℤ) := rfl
      have hsub1 : n - ((k + 1 : ℕ) : ℤ) * Δn = n + -((k + 1 : ℕ) : ℤ) * Δn := by ring
      have hsub2 : m - ((k + 1 : ℕ) : ℤ) * Δm = m + -((k + 1 : ℕ) : ℤ) * Δm := by ring
      rw [hneg, hsub1, hsub2]

@[simp, grind =]
theorem gridShiftS_zpow_apply {A : Type*} [Ring A] (p : ℤ) (f : ℤ × ℤ → A) (n m : ℤ) :
    (gridShiftS ^ p) f (n, m) = f (n + p, m) := by
  simpa using shift_zpow_coord_apply 1 0 gridShiftS (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
    p f n m

@[simp, grind =]
theorem gridShiftT_zpow_apply {A : Type*} [Ring A] (q : ℤ) (f : ℤ × ℤ → A) (n m : ℤ) :
    (gridShiftT ^ q) f (n, m) = f (n, m + q) := by
  simpa using shift_zpow_coord_apply 0 1 gridShiftT (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
    q f n m

/-- Commutativity of the lattice shift operators $\mathcal{S}$ and $\mathcal{T}$:
`gridShiftT (gridShiftS f) = gridShiftS (gridShiftT f)`. -/
theorem gridShiftS_comm_gridShiftT {A : Type*} [Ring A] (f : ℤ × ℤ → A) :
    gridShiftT (gridShiftS f) = gridShiftS (gridShiftT f) := rfl

/-- Combined integer shift identity $(\mathcal{S}^p \mathcal{T}^q f)(n, m) = f(n + p, m + q)$. -/
theorem gridShiftS_zpow_comp_gridShiftT_zpow {A : Type*} [Ring A]
    (p q : ℤ) (f : ℤ × ℤ → A) (n m : ℤ) :
    (gridShiftS ^ p) ((gridShiftT ^ q) f) (n, m) = f (n + p, m + q) := by
  simp

/-- Commutativity of $\mathcal{S}$ and $\mathcal{T}$ on matrix-valued lattice functions. -/
theorem matShiftS_comm_matShiftT (k : ℕ) (M : Matrix (Fin k) (Fin k) (ℤ × ℤ → ℝ)) :
    matShiftT k (matShiftS k M) = matShiftS k (matShiftT k M) := rfl

@[simp, grind =]
theorem quadSlice_vecShift {k : ℕ} (p q : ℤ) (u : ℤ × ℤ → Fin k → ℝ) (n m : ℤ) :
    quadSlice (vecShift p q u) n m = quadSlice u (n + p) (m + q) := by
  ext ⟨a, b⟩ i
  simp [add_assoc, add_comm]

end LatticeShifts

section QuadClass

private lemma quadJet_eq_sum {k : ℕ} (V : QuadJet k) :
    V = ∑ p : Fin 2, ∑ q : Fin 2, ∑ b : Fin k,
      V (p, q) b • Pi.single (M := fun _ : Fin 2 × Fin 2 ↦ Fin k → ℝ) (p, q) (Pi.single b 1) := by
  ext ⟨p0, q0⟩ b0
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single p0 _ (by simp)]
  · rw [Finset.sum_eq_single q0 _ (by simp)]
    · rw [Finset.sum_eq_single b0 _ (by simp)]
      · simp
      · intro b _ hb
        simp [hb]
    · intro q _ hq
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      have hpq : (p0, q) ≠ (p0, q0) := by simp [hq]
      simp [hpq]
  · intro p _ hp
    refine Finset.sum_eq_zero fun q _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
    have hpq : (p, q) ≠ (p0, q0) := by simp [hp]
    simp [hpq]

/-- Fréchet derivative expansion of a quad map `Q` in terms of its four Jacobian matrices
$\mathrm{Q}_{(p,q)}(U)$:
`fderiv ℝ Q U V a = ∑ p, ∑ q, ∑ b, quadJacobian Q U p q a b * V (p, q) b`. -/
theorem fderiv_quad_eq_sum {k : ℕ} (Q : QuadJet k → Fin k → ℝ)
    (U V : QuadJet k) (a : Fin k) :
    fderiv ℝ Q U V a =
      ∑ p : Fin 2, ∑ q : Fin 2, ∑ b : Fin k, quadJacobian Q U p q a b * V (p, q) b := by
  conv_lhs => rw [quadJet_eq_sum V]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    quadJacobian_apply, mul_comm]

/-- Scalar directional derivative formula for entries of `quadJacobian Q U p q` when `Q` is
differentiable at `U`. -/
theorem quadJacobian_eq_deriv {k : ℕ} (Q : QuadJet k → Fin k → ℝ)
    (U : QuadJet k) (hQ : DifferentiableAt ℝ Q U) (p q : Fin 2) (a b : Fin k) :
    quadJacobian Q U p q a b =
      deriv (fun t : ℝ ↦
        Q (U + t • Pi.single (M := fun _ : Fin 2 × Fin 2 ↦ Fin k → ℝ) (p, q) (Pi.single b 1)) a)
        0 := by
  let v : QuadJet k :=
    Pi.single (M := fun _ : Fin 2 × Fin 2 ↦ Fin k → ℝ) (p, q) (Pi.single b 1)
  let L : ℝ →L[ℝ] QuadJet k :=
    ContinuousLinearMap.pi fun ⟨p0, q0⟩ ↦ ContinuousLinearMap.pi fun c ↦
      (ContinuousLinearMap.id ℝ ℝ).smulRight (v (p0, q0) c)
  have hg : HasFDerivAt (fun t : ℝ ↦ U + t • v) L 0 := by
    refine hasFDerivAt_pi.2 fun ⟨p0, q0⟩ ↦ hasFDerivAt_pi.2 fun c ↦ ?_
    have hd : HasDerivAt (fun t : ℝ ↦ U (p0, q0) c + t * v (p0, q0) c) (v (p0, q0) c) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v (p0, q0) c)).const_add (U (p0, q0) c)
    exact hd.hasFDerivAt
  have hQ0 : HasFDerivAt Q (fderiv ℝ Q U) (U + (0 : ℝ) • v) := by
    simpa using hQ.hasFDerivAt
  have hcoord : HasFDerivAt (fun t : ℝ ↦ Q (U + t • v) a)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k ↦ ℝ) a).comp
        ((fderiv ℝ Q U).comp L)) 0 :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k ↦ ℝ) a).hasFDerivAt.comp 0
      (hQ0.comp 0 hg)
  have hL1 : L 1 = v := by
    ext ⟨p0, q0⟩ c
    simp [L]
  simpa [hL1] using hcoord.hasDerivAt.deriv.symm

/-- Injectivity of the vertex-to-lattice-corner embedding $V_1, V_2, V_3, V_4 \hookrightarrow
\{0, 1\}^2$. -/
theorem quadVertexCoord_injective : Function.Injective quadVertexCoord := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all

/-- When `E` lies on edge `e` and has cardinality `k`, `E` splits into `ℓ` variables at vertex
`V_i` and `k - ℓ` variables at vertex `V_j` with `0 ≤ ℓ ≤ k`. -/
theorem isOnEdge_card_split {k : ℕ} (e : QuadEdge)
    (E : Finset ((Fin 2 × Fin 2) × Fin k)) (hOn : IsOnEdge k e E) (hCard : E.card = k) :
    let v1 := quadVertexCoord (quadEdgeEndpoints e).1
    let v2 := quadVertexCoord (quadEdgeEndpoints e).2
    let E1 := E.filter (fun v ↦ v.1 = v1)
    let E2 := E.filter (fun v ↦ v.1 = v2)
    E1.card ≤ k ∧ E1.card + E2.card = k := by
  classical
  intro v1 v2 E1 E2
  have hdisj : Disjoint E1 E2 := by
    rw [Finset.disjoint_filter]
    intro x _ hx1 hx2
    have h12 : v1 ≠ v2 := by
      intro heq
      have hinj := quadVertexCoord_injective heq
      fin_cases e <;> simp_all [v1, v2]
    exact h12 (hx1.symm.trans hx2)
  have hunion : E1 ∪ E2 = E := by
    ext x
    simp only [E1, E2, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    · intro hx
      rcases hOn x hx with h1 | h2
      · exact Or.inl ⟨hx, h1⟩
      · exact Or.inr ⟨hx, h2⟩
  have hsum : E1.card + E2.card = k := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, hCard]
  exact ⟨by omega, hsum⟩

end QuadClass

section JetCalculusAndSymmetries

namespace JetFn

@[simp, grind =]
theorem shift_shift {k : ℕ} {β : Type*} (p₁ q₁ p₂ q₂ : ℤ) (F : JetFn k β) :
    (F.shift p₁ q₁).shift p₂ q₂ = F.shift (p₁ + p₂) (q₁ + q₂) := by
  ext nm J
  · simp only [shift_stencil, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨r, hr, rfl⟩, rfl⟩
      exact ⟨r, hr, by ring_nf⟩
    · rintro ⟨r, hr, rfl⟩
      exact ⟨(r.1 + p₁, r.2 + q₁), ⟨r, hr, rfl⟩, by ring_nf⟩
  · simp only [shift_toFun]
    congr 1
    · ext <;> ring
    · ext ⟨i, j⟩ a
      ring_nf

/-- If offset `p` lies outside `φ.stencil`, then $\partial \varphi / \partial u^{(j)}_p = 0$. -/
theorem partialDeriv_toFun_of_notMem {k : ℕ} (φ : JetFn k ℝ) {p : ℤ × ℤ} (hp : p ∉ φ.stencil)
    (j : Fin k) (nm : ℤ × ℤ) (J : ℤ × ℤ → Fin k → ℝ) :
    (φ.partialDeriv p j).toFun nm J = 0 := by
  have hconst : (fun t : ℝ ↦ φ.toFun nm (fun r a ↦ J r a + if r = p ∧ a = j then t else 0)) =
      fun _ : ℝ ↦ φ.toFun nm J := by
    ext t
    apply φ.local_eq
    intro r hr
    ext a
    have hrp : r ≠ p := fun h ↦ hp (h ▸ hr)
    simp [hrp]
  rw [partialDeriv_toFun, hconst, deriv_const]

/-- Evaluation of the prolongation vector field $X_{\boldsymbol{F}}(\varphi)$ on any finite
superset `S ⊇ φ.stencil` agrees with the sum over `φ.stencil`. -/
theorem prolongVecField_eval_eq_sum {k : ℕ} (F : JetFn k (Fin k → ℝ)) (φ : JetFn k ℝ)
    {S : Finset (ℤ × ℤ)} (hS : φ.stencil ⊆ S) (u : ℤ × ℤ → Fin k → ℝ) (nm : ℤ × ℤ) :
    (prolongVecField F φ).eval u nm =
      ∑ p ∈ S, ∑ j : Fin k,
        (F.shift p.1 p.2).eval u nm j * (φ.partialDeriv p j).eval u nm :=
  Finset.sum_subset hS fun p _ hp ↦ Finset.sum_eq_zero fun j _ ↦ by
    change (F.shift p.1 p.2).toFun nm (jetOf u nm) j *
      (φ.partialDeriv p j).toFun nm (jetOf u nm) = 0
    rw [partialDeriv_toFun_of_notMem φ hp, mul_zero]

/-- Component formula for $[\boldsymbol{F}, \boldsymbol{G}]^{(i)} = X_{\boldsymbol{F}}(G^{(i)}) -
X_{\boldsymbol{G}}(F^{(i)})$ (eq. (8b)). -/
theorem symmBracket_eval_apply {k : ℕ} (F G : JetFn k (Fin k → ℝ))
    (u : ℤ × ℤ → Fin k → ℝ) (nm : ℤ × ℤ) (i : Fin k) :
    (symmBracket F G).eval u nm i =
      (prolongVecField F (G.comp i)).eval u nm - (prolongVecField G (F.comp i)).eval u nm := rfl

/-- Skew-symmetry of the symmetry commutator:
`[\boldsymbol{F}, \boldsymbol{G}] = -[\boldsymbol{G}, \boldsymbol{F}]` at `(nm, J)`. -/
theorem symmBracket_skew_eval {k : ℕ} (F G : JetFn k (Fin k → ℝ))
    (u : ℤ × ℤ → Fin k → ℝ) (nm : ℤ × ℤ) :
    (symmBracket F G).eval u nm = -(symmBracket G F).eval u nm := by
  ext i
  simp [symmBracket_eval_apply]

/-- Self-commutator vanishes identically: `[\boldsymbol{F}, \boldsymbol{F}] = \boldsymbol{0}`. -/
theorem symmBracket_self_eval {k : ℕ} (F : JetFn k (Fin k → ℝ))
    (u : ℤ × ℤ → Fin k → ℝ) (nm : ℤ × ℤ) :
    (symmBracket F F).eval u nm = 0 := by
  ext i
  simp [symmBracket_eval_apply]

end JetFn

private lemma sum_quad_terms {α : Type*} [AddCommMonoid α] (f : Fin 2 → Fin 2 → α) :
    (∑ p : Fin 2, ∑ q : Fin 2, f p q) = f 0 0 + f 1 0 + f 0 1 + f 1 1 := by
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  abel

/-- Explicit four-term determining equation (eq. (11)):
$\mathrm{Q}_{(0,0)} \boldsymbol{F} + \mathrm{Q}_{(1,0)} \mathcal{S}(\boldsymbol{F}) +
\mathrm{Q}_{(0,1)} \mathcal{T}(\boldsymbol{F}) +
\mathrm{Q}_{(1,1)} \mathcal{S}\mathcal{T}(\boldsymbol{F}) = \boldsymbol{0}$. -/
theorem isSymmetry_iff_four_terms {k : ℕ} (Q : QuadJet k → Fin k → ℝ) (D : Set (QuadJet k))
    (F : JetFn k (Fin k → ℝ)) :
    IsSymmetry Q D F ↔
      ∀ u : ℤ × ℤ → Fin k → ℝ, (∀ n m : ℤ, quadSlice u n m ∈ D) → IsQuadSolution Q u →
        ∀ n m : ℤ,
          (quadJacobian Q (quadSlice u n m) 0 0).mulVec (F.eval u (n, m)) +
            (quadJacobian Q (quadSlice u n m) 1 0).mulVec ((F.shift 1 0).eval u (n, m)) +
            (quadJacobian Q (quadSlice u n m) 0 1).mulVec ((F.shift 0 1).eval u (n, m)) +
            (quadJacobian Q (quadSlice u n m) 1 1).mulVec ((F.shift 1 1).eval u (n, m)) = 0 := by
  simp only [isSymmetry_iff, sum_quad_terms, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one,
    JetFn.shift_zero]

/-- Explicit five-term extended determining equation (eq. (12)):
$\mathrm{Q}_{(0,0)} \boldsymbol{M} + \mathrm{Q}_{(1,0)} \mathcal{S}(\boldsymbol{M}) +
\mathrm{Q}_{(0,1)} \mathcal{T}(\boldsymbol{M}) +
\mathrm{Q}_{(1,1)} \mathcal{S}\mathcal{T}(\boldsymbol{M}) + \xi \partial_\alpha \boldsymbol{Q} =
\boldsymbol{0}$. -/
theorem isExtendedSymmetry_iff_five_terms {k : ℕ} (Q : ℝ → QuadJet k → Fin k → ℝ)
    (D : ℝ → Set (QuadJet k)) (M : ℝ → JetFn k (Fin k → ℝ)) (ξ : ℝ) :
    IsExtendedSymmetry Q D M ξ ↔
      ∀ α : ℝ, ∀ u : ℤ × ℤ → Fin k → ℝ,
        (∀ n m : ℤ, quadSlice u n m ∈ D α) → IsQuadSolution (Q α) u →
        ∀ n m : ℤ,
          (quadJacobian (Q α) (quadSlice u n m) 0 0).mulVec ((M α).eval u (n, m)) +
            (quadJacobian (Q α) (quadSlice u n m) 1 0).mulVec (((M α).shift 1 0).eval u (n, m)) +
            (quadJacobian (Q α) (quadSlice u n m) 0 1).mulVec (((M α).shift 0 1).eval u (n, m)) +
            (quadJacobian (Q α) (quadSlice u n m) 1 1).mulVec
              (((M α).shift 1 1).eval u (n, m)) +
            ξ • (fun i ↦ deriv (fun a ↦ Q a (quadSlice u n m) i) α) = 0 := by
  simp only [isExtendedSymmetry_iff, sum_quad_terms, Fin.val_zero, Fin.val_one, Nat.cast_zero,
    Nat.cast_one, JetFn.shift_zero]

/-- Remark 1 (Continuous flow interpretation of symmetries, eq. (9)): along any smooth one-parameter
solution family $t \mapsto \boldsymbol{u}(t; n, m)$ of $\boldsymbol{Q} = \boldsymbol{0}$ satisfying
$\partial_t \boldsymbol{u}(0; n, m) = \boldsymbol{F}(\boldsymbol{u}(0))(n, m)$, differentiating
$\boldsymbol{Q}(\text{quadSlice}(\boldsymbol{u}(t), n, m)) = \boldsymbol{0}$ at $t = 0$ via
the chain rule yields the linearized determining equation
$\sum_{p,q} \mathrm{Q}_{(p,q)} \mathcal{S}^p \mathcal{T}^q(\boldsymbol{F}) = \boldsymbol{0}$. -/
theorem determining_eq_of_solution_flow {k : ℕ} (Q : QuadJet k → Fin k → ℝ)
    (F : JetFn k (Fin k → ℝ)) (uFlow : ℝ → ℤ × ℤ → Fin k → ℝ) (n m : ℤ)
    (hQ : DifferentiableAt ℝ Q (quadSlice (uFlow 0) n m))
    (hsol : ∀ t : ℝ, Q (quadSlice (uFlow t) n m) = 0)
    (hderiv : ∀ p q : Fin 2, ∀ b : Fin k,
      HasDerivAt (fun t : ℝ ↦ uFlow t (n + p.1, m + q.1) b)
        ((F.shift p.1 q.1).eval (uFlow 0) (n, m) b) 0) :
    (∑ p : Fin 2, ∑ q : Fin 2,
      (quadJacobian Q (quadSlice (uFlow 0) n m) p q).mulVec
        ((F.shift p.1 q.1).eval (uFlow 0) (n, m))) = 0 := by
  let g : ℝ → QuadJet k := fun t ↦ quadSlice (uFlow t) n m
  let L : ℝ →L[ℝ] QuadJet k :=
    ContinuousLinearMap.pi fun ⟨p, q⟩ ↦ ContinuousLinearMap.pi fun b ↦
      (ContinuousLinearMap.id ℝ ℝ).smulRight ((F.shift p.1 q.1).eval (uFlow 0) (n, m) b)
  have hg : HasFDerivAt g L 0 :=
    hasFDerivAt_pi.2 fun ⟨p, q⟩ ↦ hasFDerivAt_pi.2 fun b ↦ (hderiv p q b).hasFDerivAt
  have hcomp : HasFDerivAt (fun t ↦ Q (g t)) ((fderiv ℝ Q (g 0)).comp L) 0 :=
    hQ.hasFDerivAt.comp 0 hg
  have hzero : (fun t : ℝ ↦ Q (g t)) = 0 := funext hsol
  have hdf : (fderiv ℝ Q (g 0)).comp L = 0 := by
    rw [← hcomp.fderiv, hzero]
    simp
  ext a
  have ha := congrArg (fun M : ℝ →L[ℝ] Fin k → ℝ ↦ M 1 a) hdf
  have hL1 : L 1 = fun ⟨p, q⟩ ↦ (F.shift p.1 q.1).eval (uFlow 0) (n, m) := by
    ext ⟨p, q⟩ b
    simp [L]
  simp only [ContinuousLinearMap.comp_apply, hL1, zero_apply, Pi.zero_apply] at ha
  rw [fderiv_quad_eq_sum] at ha
  simpa [Matrix.mulVec, dotProduct, g] using ha

/-- Every trivial conservation law satisfies $(\mathcal{T} - 1)(\rho) = (\mathcal{S} - 1)(\sigma)$
identically because the lattice shifts $\mathcal{S}$ and $\mathcal{T}$ commute. -/
theorem IsTrivialConservationLaw.isConservationLaw {k : ℕ}
    (Q : QuadJet k → Fin k → ℝ) (D : Set (QuadJet k))
    {ρ σ : JetFn k ℝ} (htriv : IsTrivialConservationLaw ρ σ) :
    IsConservationLaw Q D ρ σ := by
  rcases htriv with ⟨H, hρ, hσ⟩
  intro u _ _ n m
  rw [JetFn.eval_shift, JetFn.eval_shift]
  simp only [add_zero]
  rw [hρ u n (m + 1), hρ u n m, hσ u (n + 1) m, hσ u n m]
  simp only [JetFn.eval_shift]
  ring_nf

/-- Logarithmic conservation law bridge: if two positive jet quantities `P, G : JetFn k ℝ` satisfy
$\mathcal{T}(P) \cdot G = \mathcal{S}(G) \cdot P$ on solutions of `Q`, then
$(\ln P, \ln G)$ is an exact conservation law $(\mathcal{T} - 1)\ln P = (\mathcal{S} - 1)\ln G$. -/
theorem isConservationLaw_log_of_mul {k : ℕ} (Q : QuadJet k → Fin k → ℝ) (D : Set (QuadJet k))
    (P G : JetFn k ℝ)
    (hP : ∀ u, (∀ n m : ℤ, quadSlice u n m ∈ D) → IsQuadSolution Q u →
      ∀ n m : ℤ, 0 < P.eval u (n, m))
    (hG : ∀ u, (∀ n m : ℤ, quadSlice u n m ∈ D) → IsQuadSolution Q u →
      ∀ n m : ℤ, 0 < G.eval u (n, m))
    (hmul : ∀ u, (∀ n m : ℤ, quadSlice u n m ∈ D) → IsQuadSolution Q u →
      ∀ n m : ℤ, (P.shift 0 1).eval u (n, m) * G.eval u (n, m) =
        (G.shift 1 0).eval u (n, m) * P.eval u (n, m)) :
    IsConservationLaw Q D
      ⟨P.stencil, fun nm J ↦ Real.log (P.toFun nm J), fun nm J₁ J₂ h ↦
        congrArg Real.log (P.local_eq nm J₁ J₂ h)⟩
      ⟨G.stencil, fun nm J ↦ Real.log (G.toFun nm J), fun nm J₁ J₂ h ↦
        congrArg Real.log (G.local_eq nm J₁ J₂ h)⟩ := by
  intro u hD hu n m
  have hP0 : 0 < P.eval u (n, m) := hP u hD hu n m
  have hP1 : 0 < P.eval u (n, m + 1) := hP u hD hu n (m + 1)
  have hG0 : 0 < G.eval u (n, m) := hG u hD hu n m
  have hG1 : 0 < G.eval u (n + 1, m) := hG u hD hu (n + 1) m
  have heq := hmul u hD hu n m
  simp only [JetFn.eval_shift, add_zero] at heq
  have hlog : Real.log (P.eval u (n, m + 1) * G.eval u (n, m)) =
      Real.log (G.eval u (n + 1, m) * P.eval u (n, m)) := congrArg Real.log heq
  rw [Real.log_mul hP1.ne' hG0.ne', Real.log_mul hG1.ne' hP0.ne'] at hlog
  simp only [JetFn.eval_def, JetFn.shift_toFun, add_zero]
  have hshP : (fun r : ℤ × ℤ ↦ JetFn.jetOf u (n, m) (r.1, r.2 + 1)) =
      JetFn.jetOf u (n, m + 1) := by
    ext ⟨i, j⟩ a
    rw [JetFn.jetOf_apply, JetFn.jetOf_apply]
    ring_nf
  have hshG : (fun r : ℤ × ℤ ↦ JetFn.jetOf u (n, m) (r.1 + 1, r.2)) =
      JetFn.jetOf u (n + 1, m) := by
    ext ⟨i, j⟩ a
    rw [JetFn.jetOf_apply, JetFn.jetOf_apply]
    ring_nf
  rw [hshP, hshG]
  change Real.log (P.eval u (n, m + 1)) - Real.log (P.eval u (n, m)) =
    Real.log (G.eval u (n + 1, m)) - Real.log (G.eval u (n, m))
  exact sub_eq_sub_iff_add_eq_add.mpr (by linarith)

end JetCalculusAndSymmetries

section LatticeTranspose

@[simp, grind =]
theorem transposeGrid_transposeGrid {k : ℕ} (u : ℤ × ℤ → Fin k → ℝ) :
    transposeGrid (transposeGrid u) = u := by
  ext ⟨n, m⟩ i
  rfl

@[simp, grind =]
theorem transposeQuad_transposeQuad {k : ℕ} (Q : QuadJet k → Fin k → ℝ) :
    transposeQuad (transposeQuad Q) = Q := by
  ext U i
  rfl

@[simp, grind =]
theorem quadSlice_transposeGrid {k : ℕ} (u : ℤ × ℤ → Fin k → ℝ) (n m : ℤ) :
    quadSlice (transposeGrid u) n m = fun p ↦ quadSlice u m n (p.2, p.1) := by
  ext ⟨p, q⟩ i
  rfl

/-- A lattice field `u` solves `Q` if and only if `transposeGrid u` solves `transposeQuad Q`. -/
theorem isQuadSolution_transposeQuad_iff {k : ℕ} (Q : QuadJet k → Fin k → ℝ)
    (u : ℤ × ℤ → Fin k → ℝ) :
    IsQuadSolution (transposeQuad Q) (transposeGrid u) ↔ IsQuadSolution Q u := by
  constructor
  · intro h n m
    exact h m n
  · intro h n m
    exact h m n

private def swapQuadJet {k : ℕ} : QuadJet k ≃L[ℝ] QuadJet k where
  toFun U p := U (p.2, p.1)
  invFun U p := U (p.2, p.1)
  left_inv U := by ext ⟨p, q⟩ i; rfl
  right_inv U := by ext ⟨p, q⟩ i; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun := continuous_pi fun ⟨p, q⟩ ↦ continuous_apply (q, p)
  continuous_invFun := continuous_pi fun ⟨p, q⟩ ↦ continuous_apply (q, p)

/-- Under lattice transposition `(n, m) ↔ (m, n)`, the Jacobian matrices satisfy
$\mathrm{Q}^T_{(p,q)}(U) = \mathrm{Q}_{(q,p)}(U^T)$ (Remark 3). -/
theorem quadJacobian_transposeQuad {k : ℕ} (Q : QuadJet k → Fin k → ℝ)
    (U : QuadJet k) (p q : Fin 2) :
    quadJacobian (transposeQuad Q) U p q =
      quadJacobian Q (fun r ↦ U (r.2, r.1)) q p := by
  ext a b
  let e : QuadJet k ≃L[ℝ] QuadJet k := swapQuadJet
  have hcomp : transposeQuad Q = Q ∘ e := rfl
  have hfderiv : fderiv ℝ (Q ∘ e) U = (fderiv ℝ Q (e U)).comp (e : QuadJet k →L[ℝ] QuadJet k) := by
    by_cases hdiff : DifferentiableAt ℝ Q (e U)
    · exact (hdiff.hasFDerivAt.comp U e.hasFDerivAt).fderiv
    · have hndiff : ¬ DifferentiableAt ℝ (Q ∘ e) U := by
        intro hc
        have hcomp2 : (Q ∘ e) ∘ e.symm = Q := by ext X i; rfl
        have hd : DifferentiableAt ℝ Q (e U) := by
          rw [← hcomp2]
          exact hc.comp (e U) (by simpa using e.symm.differentiableAt)
        exact hdiff hd
      rw [fderiv_zero_of_not_differentiableAt hndiff, fderiv_zero_of_not_differentiableAt hdiff,
        ContinuousLinearMap.zero_comp]
  rw [quadJacobian_apply, hcomp, hfderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
  have hsingle :
      e (Pi.single (M := fun _ : Fin 2 × Fin 2 ↦ Fin k → ℝ) (p, q) (Pi.single b (1 : ℝ))) =
        Pi.single (M := fun _ : Fin 2 × Fin 2 ↦ Fin k → ℝ) (q, p) (Pi.single b (1 : ℝ)) := by
    ext ⟨r, s⟩ i
    have hswap : ((r, s) = (q, p)) ↔ ((s, r) = (p, q)) := by
      simp only [Prod.mk.injEq]; tauto
    change (Pi.single (M := fun _ : Fin 2 × Fin 2 ↦ Fin k → ℝ) (p, q) (Pi.single b (1 : ℝ)))
      (s, r) i = _
    by_cases h : (r, s) = (q, p)
    · have h' : (s, r) = (p, q) := hswap.mp h
      simp [h, h']
    · have h' : (s, r) ≠ (p, q) := mt hswap.mpr h
      simp [h, h']
  rw [hsingle]
  rfl

@[simp, grind =]
theorem eval_transposeJet {k : ℕ} {β : Type*} (F : JetFn k β)
    (u : ℤ × ℤ → Fin k → ℝ) (n m : ℤ) :
    (transposeJet F).eval (transposeGrid u) (n, m) = F.eval u (m, n) := by
  simp only [JetFn.eval_def, transposeJet_toFun]
  congr 1

/-- Remark 3 (Symmetries in the $m$-direction from symmetries in the $n$-direction): if `F` is a
symmetry of `Q` on `D`, then `transposeJet F` is a symmetry of `transposeQuad Q` on the
transposed domain `D^T`. -/
theorem isSymmetry_transposeQuad {k : ℕ} (Q : QuadJet k → Fin k → ℝ) (D : Set (QuadJet k))
    (F : JetFn k (Fin k → ℝ)) (hF : IsSymmetry Q D F) :
    IsSymmetry (transposeQuad Q) {U | (fun p ↦ U (p.2, p.1)) ∈ D} (transposeJet F) := by
  intro u hD hu n m
  have hu' : IsQuadSolution Q (transposeGrid u) := fun a b ↦ hu b a
  have hD' : ∀ a b : ℤ, quadSlice (transposeGrid u) a b ∈ D := fun a b ↦ hD b a
  have hsym := hF (transposeGrid u) hD' hu' m n
  have hJ : ∀ p q : Fin 2,
      quadJacobian (transposeQuad Q) (quadSlice u n m) p q =
        quadJacobian Q (quadSlice (transposeGrid u) m n) q p := fun p q ↦ by
    rw [quadJacobian_transposeQuad]
    rfl
  have hS : ∀ p q : Fin 2,
      ((transposeJet F).shift p.1 q.1).eval u (n, m) =
        (F.shift q.1 p.1).eval (transposeGrid u) (m, n) := fun p q ↦ by
    rw [JetFn.eval_shift, JetFn.eval_shift]
    have htr := eval_transposeJet F (transposeGrid u) (n + p.1) (m + q.1)
    simp only [transposeGrid_transposeGrid] at htr
    rw [htr, add_comm (m : ℤ) q.1, add_comm (n : ℤ) p.1]
  simp only [hJ, hS]
  rw [Finset.sum_comm]
  exact hsym

end LatticeTranspose

end Papers.arxiv_2209_00524
