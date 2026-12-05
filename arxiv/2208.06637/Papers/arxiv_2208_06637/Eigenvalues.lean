module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yuanyang Hu and Chengxia Lei, "Monotone methods for semilinear parabolic and elliptic equations on
graphs", arXiv:2208.06637 (2022-08-13), https://arxiv.org/abs/2208.06637. Original paper copyright
(c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2208_06637.Defs

/-!
# Eigenvalues and Eigenfunctions of Graph Laplacians (`arxiv-2208.06637`)

Spectral decompositions, orthogonality, completeness, Rayleigh quotients, and positivity
properties for three self-adjoint Laplacian operators on finite connected weighted graphs:

1. The global graph Laplacian $-\Delta_V$ on $V$;
2. The Dirichlet subgraph Laplacian $-\Delta_\Omega$ on $\Omega$ with $u = 0$ on $\partial \Omega$;
3. The Neumann subgraph Laplacian $-\Delta_\Omega$ on $\Omega$ with
   $\frac{\partial u}{\partial_\Omega n} = 0$ on $\partial \Omega$ (via Kron reduction).

## Main declarations

- **Global eigenpairs**: `wholeLapMatrix`, `wholeEigenvalue`, `wholeEigenvec`,
  `wholeEigenvalue_mono`, `wholeEigenvalue_zero_eq`, `wholeEigenvalue_one_pos`,
  `wholeEigenvec_orthonormal`, `laplacianV_wholeEigenvec`, `whole_spectral_expansion`,
  `whole_eigenvec_completeness`, `wholeEigenvec_zero_const`, `prop_whole_eigenpairs`.
- **Dirichlet eigenpairs**: `dirichletLapMatrix`, `dirichletEigenvalue`, `dirichletEigenvec`,
  `dirichletEigenvalue_mono`, `dirichletEigenvalue_pos`, `dirichletEigenvec_zero_outside`,
  `dirichletEigenvec_orthonormal`, `laplacianOmega_dirichletEigenvec`,
  `dirichletEigenvec_zero_pos`, `dirichlet_spectral_expansion`, `dirichlet_eigenvec_completeness`,
  `dirichlet_rayleigh_quotient_ge`, `prop_dirichlet_eigenpairs`.
- **Neumann eigenpairs**: `neumannEigenvalue`, `neumannEigenvec`, `neumannEigenvalue_mono`,
  `neumannEigenvalue_zero_eq`, `neumannEigenvalue_one_pos`, `neumannEigenvec_orthonormal`,
  `normalDeriv_neumannEigenvec`, `laplacianOmega_neumannEigenvec`, `neumann_spectral_expansion`,
  `neumann_eigenvec_completeness`, `prop_neumann_eigenpairs`.

## Source correspondence

Section 2.2 of
`sx1f.tex`.

## Formalization Notes

In `sx1f.tex`, equation `(D)` writes `u = 0 on \Omega` as a typographical slip for
`u = 0 on \partial \Omega`, and Proposition `\label{20220803}` / `\label{Pro1}` state
`0 = \mu_0 < \mu_1` / `0 = K_1 < K_2` implicitly assuming at least two vertices (`1 < |V|`,
`1 < |\Omega|`); here the strict second-eigenvalue positivity is guarded by `1 < Fintype.card V`
and `1 < Ω.card`.
-/

@[expose] public section

namespace Papers.arxiv_2208_06637

open SimpleGraph
open scoped InnerProductSpace Matrix

/-! ### Generic Weighted Spectral Decomposition Helpers -/

section SpectralCore

private lemma fin_rev_inj {m : ℕ} : Function.Injective (Fin.rev : Fin m → Fin m) :=
  fun _ _ h ↦ by simpa using congrArg Fin.rev h

private noncomputable def scaledEigenvec {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) (μ : n → ℝ) (sgn : Fin (Fintype.card n) → ℝ)
    (i : Fin (Fintype.card n)) (x : n) : ℝ :=
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  sgn i * (hA.eigenvectorBasis (e i.rev)).ofLp x / Real.sqrt (μ x)

private lemma eigenvalues_equiv_rev {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) (i : Fin (Fintype.card n)) :
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
    hA.eigenvalues (e i.rev) = hA.eigenvalues₀ i.rev := by
  intro e; rw [Matrix.IsHermitian.eigenvalues]; simp [e]

private lemma scaledEigenvec_orthonormal {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) {μ : n → ℝ} (hμ : ∀ x, 0 < μ x)
    {sgn : Fin (Fintype.card n) → ℝ} (hsgn : ∀ i, sgn i = 1 ∨ sgn i = -1)
    (i j : Fin (Fintype.card n)) :
    ∑ x : n, μ x * (scaledEigenvec hA μ sgn i x * scaledEigenvec hA μ sgn j x) =
      if i = j then 1 else 0 := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  have hterm : ∀ x : n,
      μ x * (scaledEigenvec hA μ sgn i x * scaledEigenvec hA μ sgn j x) =
        sgn i * sgn j *
          ((hA.eigenvectorBasis (e i.rev)).ofLp x * (hA.eigenvectorBasis (e j.rev)).ofLp x) := by
    intro x
    have hμne : Real.sqrt (μ x) ≠ 0 := (Real.sqrt_pos.mpr (hμ x)).ne'
    have hsq : Real.sqrt (μ x) ^ 2 = μ x := Real.sq_sqrt (hμ x).le
    simp only [scaledEigenvec]; field_simp; rw [hsq]; ring
  simp_rw [hterm, ← Finset.mul_sum]
  have hinner :
      ∑ x : n, (hA.eigenvectorBasis (e i.rev)).ofLp x * (hA.eigenvectorBasis (e j.rev)).ofLp x =
        if e i.rev = e j.rev then 1 else 0 := by
    have horth := orthonormal_iff_ite.mp hA.eigenvectorBasis.orthonormal (e i.rev) (e j.rev)
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at horth
    exact horth
  rw [hinner]
  by_cases hij : i = j
  · subst hij
    have hs : sgn i * sgn i = 1 := by rcases hsgn i with h | h <;> rw [h] <;> norm_num
    simp [hs]
  · have hne : e i.rev ≠ e j.rev := fun h ↦ hij (fin_rev_inj (e.injective h))
    simp [hij, hne]

private lemma scaledEigenvec_expansion {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) {μ : n → ℝ} (hμ : ∀ x, 0 < μ x)
    {sgn : Fin (Fintype.card n) → ℝ} (hsgn : ∀ i, sgn i = 1 ∨ sgn i = -1)
    (u : n → ℝ) (x : n) :
    u x = ∑ i : Fin (Fintype.card n),
      (∑ y : n, μ y * (u y * scaledEigenvec hA μ sgn i y)) * scaledEigenvec hA μ sgn i x := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  let w : EuclideanSpace ℝ n := WithLp.toLp 2 (fun y ↦ u y * Real.sqrt (μ y))
  have hwx : (∑ k : n, (hA.eigenvectorBasis.repr w).ofLp k •
      (hA.eigenvectorBasis k).ofLp x) = u x * Real.sqrt (μ x) := by
    have hx := congrArg (fun v : EuclideanSpace ℝ n ↦ v.ofLp x) (hA.eigenvectorBasis.sum_repr w)
    simpa [w, Finset.sum_apply] using hx
  let σ : Fin (Fintype.card n) ≃ n := Equiv.trans Fin.revPerm e
  have hsum_eq : ∑ i : Fin (Fintype.card n),
        (∑ y : n, μ y * (u y * scaledEigenvec hA μ sgn i y)) * scaledEigenvec hA μ sgn i x *
          Real.sqrt (μ x) =
      ∑ k : n, (hA.eigenvectorBasis.repr w).ofLp k • (hA.eigenvectorBasis k).ofLp x := by
    rw [← Equiv.sum_comp σ]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hs : sgn i * sgn i = 1 := by rcases hsgn i with h | h <;> rw [h] <;> norm_num
    have hcoeff : ∑ y : n, μ y * (u y * scaledEigenvec hA μ sgn i y) =
        sgn i * (hA.eigenvectorBasis.repr w).ofLp (e i.rev) := by
      rw [hA.eigenvectorBasis.repr_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
        star_trivial, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      have hμne : Real.sqrt (μ y) ≠ 0 := (Real.sqrt_pos.mpr (hμ y)).ne'
      have hsq : Real.sqrt (μ y) ^ 2 = μ y := Real.sq_sqrt (hμ y).le
      simp only [scaledEigenvec, w]; field_simp; rw [hsq]; ring
    have hμx : Real.sqrt (μ x) ≠ 0 := (Real.sqrt_pos.mpr (hμ x)).ne'
    rw [hcoeff]; simp only [scaledEigenvec, σ, Equiv.trans_apply, Fin.revPerm_apply, smul_eq_mul]
    calc (sgn i * (hA.eigenvectorBasis.repr w).ofLp (e i.rev)) *
          (sgn i * (hA.eigenvectorBasis (e i.rev)).ofLp x / Real.sqrt (μ x)) * Real.sqrt (μ x)
        = (sgn i * sgn i) * ((hA.eigenvectorBasis.repr w).ofLp (e i.rev) *
            (hA.eigenvectorBasis (e i.rev)).ofLp x) * (Real.sqrt (μ x) / Real.sqrt (μ x)) := by
          ring
      _ = (hA.eigenvectorBasis.repr w).ofLp (e i.rev) * (hA.eigenvectorBasis (e i.rev)).ofLp x := by
          rw [hs, div_self hμx, one_mul, mul_one]
  rw [← Finset.sum_mul, hwx] at hsum_eq
  exact (mul_right_cancel₀ (Real.sqrt_pos.mpr (hμ x)).ne' hsum_eq).symm

private lemma scaledEigenvec_parseval {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) {μ : n → ℝ} (hμ : ∀ x, 0 < μ x)
    {sgn : Fin (Fintype.card n) → ℝ} (hsgn : ∀ i, sgn i = 1 ∨ sgn i = -1) (u v : n → ℝ) :
    ∑ x : n, μ x * (u x * v x) = ∑ i : Fin (Fintype.card n),
      (∑ x : n, μ x * (u x * scaledEigenvec hA μ sgn i x)) *
        (∑ x : n, μ x * (v x * scaledEigenvec hA μ sgn i x)) := by
  calc ∑ x : n, μ x * (u x * v x)
      = ∑ x : n, μ x * ((∑ i, (∑ y, μ y * (u y * scaledEigenvec hA μ sgn i y)) *
          scaledEigenvec hA μ sgn i x) * v x) :=
        Finset.sum_congr rfl fun x _ ↦ by rw [← scaledEigenvec_expansion hA hμ hsgn u x]
    _ = _ := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring

private lemma graphIntegral_parseval_of_expansion {V : Type*} {m : ℕ} (Ω : Finset V)
    (μ : V → ℝ) (ef : Fin m → V → ℝ) (u v : V → ℝ)
    (hexp : ∀ x ∈ Ω, u x = ∑ i : Fin m, graphIntegral μ Ω (fun y ↦ u y * ef i y) * ef i x) :
    graphIntegral μ Ω (fun x ↦ u x * v x) = ∑ i : Fin m,
      graphIntegral μ Ω (fun x ↦ u x * ef i x) * graphIntegral μ Ω (fun x ↦ v x * ef i x) := by
  calc graphIntegral μ Ω (fun x ↦ u x * v x)
      = ∑ x ∈ Ω, μ x * ((∑ i : Fin m,
          graphIntegral μ Ω (fun y ↦ u y * ef i y) * ef i x) * v x) := by
        rw [graphIntegral_def]
        exact Finset.sum_congr rfl fun x hx ↦ by rw [← hexp x hx]
    _ = _ := by
        simp only [graphIntegral_def]; simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring

private lemma scaledEigenvec_completeness {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) {μ : n → ℝ} (hμ : ∀ x, 0 < μ x)
    {sgn : Fin (Fintype.card n) → ℝ} (hsgn : ∀ i, sgn i = 1 ∨ sgn i = -1) (x y : n) :
    ∑ i : Fin (Fintype.card n), scaledEigenvec hA μ sgn i x * scaledEigenvec hA μ sgn i y * μ y =
      if x = y then 1 else 0 := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  let σ : Fin (Fintype.card n) ≃ n := Equiv.trans Fin.revPerm e
  have hunit : ∑ k : n, (hA.eigenvectorBasis k).ofLp x * (hA.eigenvectorBasis k).ofLp y =
      if x = y then 1 else 0 := by
    have hxy := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.prop) x) y
    rw [Matrix.mul_apply, Matrix.one_apply] at hxy
    simpa [Matrix.star_apply, hA.eigenvectorUnitary_apply, star_trivial] using hxy
  have hsum : ∑ i : Fin (Fintype.card n),
        scaledEigenvec hA μ sgn i x * scaledEigenvec hA μ sgn i y * μ y =
      (μ y / (Real.sqrt (μ x) * Real.sqrt (μ y))) *
        ∑ k : n, (hA.eigenvectorBasis k).ofLp x * (hA.eigenvectorBasis k).ofLp y := by
    rw [Finset.mul_sum, ← Equiv.sum_comp σ]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hs : sgn i * sgn i = 1 := by rcases hsgn i with h | h <;> rw [h] <;> norm_num
    simp only [scaledEigenvec, σ, Equiv.trans_apply, Fin.revPerm_apply]
    calc (sgn i * (hA.eigenvectorBasis (e i.rev)).ofLp x / Real.sqrt (μ x)) *
          (sgn i * (hA.eigenvectorBasis (e i.rev)).ofLp y / Real.sqrt (μ y)) * μ y
        = (sgn i * sgn i) * (μ y / (Real.sqrt (μ x) * Real.sqrt (μ y)) *
            ((hA.eigenvectorBasis (e i.rev)).ofLp x *
              (hA.eigenvectorBasis (e i.rev)).ofLp y)) := by ring
      _ = _ := by rw [hs, one_mul]
  rw [hsum, hunit]
  by_cases hxy : x = y
  · subst hxy
    have hsq : Real.sqrt (μ x) * Real.sqrt (μ x) = μ x := Real.mul_self_sqrt (hμ x).le
    simp [hsq, (hμ x).ne']
  · simp [hxy]

private lemma scaledEigenvec_mulVec_eigenvalue {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) {μ : n → ℝ} (hμ : ∀ x, 0 < μ x)
    {sgn : Fin (Fintype.card n) → ℝ} (i : Fin (Fintype.card n)) :
    A *ᵥ (fun z ↦ scaledEigenvec hA μ sgn i z * Real.sqrt (μ z)) =
      hA.eigenvalues₀ i.rev • (fun z ↦ scaledEigenvec hA μ sgn i z * Real.sqrt (μ z)) := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  have hvec : (fun z ↦ scaledEigenvec hA μ sgn i z * Real.sqrt (μ z)) =
      sgn i • (hA.eigenvectorBasis (e i.rev)).ofLp := by
    ext z; have hμz : Real.sqrt (μ z) ≠ 0 := (Real.sqrt_pos.mpr (hμ z)).ne'
    change sgn i * (hA.eigenvectorBasis (e i.rev)).ofLp z / Real.sqrt (μ z) * Real.sqrt (μ z) =
      sgn i * (hA.eigenvectorBasis (e i.rev)).ofLp z
    rw [div_mul_cancel₀ _ hμz]
  rw [hvec, Matrix.mulVec_smul, hA.mulVec_eigenvectorBasis, eigenvalues_equiv_rev, smul_comm]

private lemma scaledEigenvec_quadForm {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) {μ : n → ℝ} (hμ : ∀ x, 0 < μ x)
    {sgn : Fin (Fintype.card n) → ℝ} (hsgn : ∀ i, sgn i = 1 ∨ sgn i = -1) (u : n → ℝ) :
    (fun x ↦ u x * Real.sqrt (μ x)) ⬝ᵥ (A *ᵥ (fun x ↦ u x * Real.sqrt (μ x))) =
      ∑ i : Fin (Fintype.card n),
        hA.eigenvalues₀ i.rev * (∑ x : n, μ x * (u x * scaledEigenvec hA μ sgn i x)) ^ 2 := by
  let w : n → ℝ := fun x ↦ u x * Real.sqrt (μ x)
  change w ⬝ᵥ (A *ᵥ w) = _
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  let σ : Fin (Fintype.card n) ≃ n := Equiv.trans Fin.revPerm e
  let wL : EuclideanSpace ℝ n := WithLp.toLp 2 w
  have hrepr : ∀ k : n, (hA.eigenvectorBasis.repr (WithLp.toLp 2 (A *ᵥ w))).ofLp k =
      hA.eigenvalues k * (hA.eigenvectorBasis.repr wL).ofLp k := fun k ↦ by
    rw [hA.eigenvectorBasis.repr_apply_apply, hA.eigenvectorBasis.repr_apply_apply,
      EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial]
    calc (A *ᵥ w) ⬝ᵥ (hA.eigenvectorBasis k).ofLp
        = ((hA.eigenvectorBasis k).ofLp ᵥ* A) ⬝ᵥ w := by
          rw [dotProduct_comm, Matrix.dotProduct_mulVec]
      _ = w ⬝ᵥ (A *ᵥ (hA.eigenvectorBasis k).ofLp) := by
          rw [← Matrix.mulVec_transpose, hA.isSymm, dotProduct_comm]
      _ = hA.eigenvalues k * (w ⬝ᵥ (hA.eigenvectorBasis k).ofLp) := by
          rw [hA.mulVec_eigenvectorBasis, dotProduct_smul, smul_eq_mul]
  have hinner : w ⬝ᵥ (A *ᵥ w) =
      ∑ k : n, hA.eigenvalues k * (hA.eigenvectorBasis.repr wL).ofLp k ^ 2 := by
    calc w ⬝ᵥ (A *ᵥ w) = ⟪wL, WithLp.toLp 2 (A *ᵥ w)⟫_ℝ := by
          rw [EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm]
      _ = ⟪hA.eigenvectorBasis.repr wL, hA.eigenvectorBasis.repr (WithLp.toLp 2 (A *ᵥ w))⟫_ℝ :=
          (hA.eigenvectorBasis.repr.inner_map_map _ _).symm
      _ = ∑ k : n, hA.eigenvalues k * (hA.eigenvectorBasis.repr wL).ofLp k ^ 2 := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
          exact Finset.sum_congr rfl fun k _ ↦ by rw [hrepr k]; ring
  rw [hinner, ← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hs : sgn i * sgn i = 1 := by rcases hsgn i with h | h <;> rw [h] <;> norm_num
  have hcoeff : ∑ x : n, μ x * (u x * scaledEigenvec hA μ sgn i x) =
      sgn i * (hA.eigenvectorBasis.repr wL).ofLp (e i.rev) := by
    rw [hA.eigenvectorBasis.repr_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hμne : Real.sqrt (μ x) ≠ 0 := (Real.sqrt_pos.mpr (hμ x)).ne'
    have hsq : Real.sqrt (μ x) ^ 2 = μ x := Real.sq_sqrt (hμ x).le
    simp only [scaledEigenvec, wL, w]; field_simp; rw [hsq]; ring
  have hσ : σ i = e i.rev := rfl
  rw [hcoeff, hσ, eigenvalues_equiv_rev]
  have hsq_sgn : (sgn i * (hA.eigenvectorBasis.repr wL).ofLp (e i.rev)) ^ 2 =
      (hA.eigenvectorBasis.repr wL).ofLp (e i.rev) ^ 2 := by
    calc (sgn i * (hA.eigenvectorBasis.repr wL).ofLp (e i.rev)) ^ 2
        = (sgn i * sgn i) * (hA.eigenvectorBasis.repr wL).ofLp (e i.rev) ^ 2 := by ring
      _ = (hA.eigenvectorBasis.repr wL).ofLp (e i.rev) ^ 2 := by rw [hs, one_mul]
  rw [hsq_sgn]

private lemma spectral_zero_eigenvalue_le {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) {w : n → ℝ} (hw : w ≠ 0) (hAw : A *ᵥ w = 0)
    (hpos : 0 < Fintype.card n) :
    hA.eigenvalues₀ (⟨0, hpos⟩ : Fin (Fintype.card n)).rev ≤ 0 := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  let wL : EuclideanSpace ℝ n := WithLp.toLp 2 w
  have hwL : wL ≠ 0 := fun h0 ↦ hw (by ext x; simpa [wL] using congrArg (fun v ↦ v.ofLp x) h0)
  have hnorm_pos : 0 < ∑ k : n, (hA.eigenvectorBasis.repr wL).ofLp k ^ 2 := by
    have hsq : ∑ k : n, (hA.eigenvectorBasis.repr wL).ofLp k ^ 2 = ‖wL‖ ^ 2 := by
      rw [← hA.eigenvectorBasis.repr.norm_map wL, EuclideanSpace.norm_sq_eq]
      simp [Real.norm_eq_abs, sq_abs]
    rw [hsq]; exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hwL)
  obtain ⟨k, _, hk⟩ : ∃ k ∈ (Finset.univ : Finset n),
      0 < (hA.eigenvectorBasis.repr wL).ofLp k ^ 2 := by
    by_contra hle; push Not at hle; linarith [Finset.sum_nonpos hle]
  have hkne : (hA.eigenvectorBasis.repr wL).ofLp k ≠ 0 := fun h0 ↦ by simp [h0] at hk
  have heig0 : hA.eigenvalues k * (hA.eigenvectorBasis.repr wL).ofLp k = 0 := by
    rw [hA.eigenvectorBasis.repr_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial]
    calc hA.eigenvalues k * (w ⬝ᵥ (hA.eigenvectorBasis k).ofLp)
        = w ⬝ᵥ (hA.eigenvalues k • (hA.eigenvectorBasis k).ofLp) := by
          rw [dotProduct_smul, smul_eq_mul]
      _ = w ⬝ᵥ (A *ᵥ (hA.eigenvectorBasis k).ofLp) := by rw [hA.mulVec_eigenvectorBasis]
      _ = ((hA.eigenvectorBasis k).ofLp ᵥ* A) ⬝ᵥ w := by
          rw [← Matrix.mulVec_transpose, hA.isSymm]; exact dotProduct_comm _ _
      _ = (hA.eigenvectorBasis k).ofLp ⬝ᵥ (A *ᵥ w) := (Matrix.dotProduct_mulVec _ _ _).symm
      _ = 0 := by rw [hAw, dotProduct_zero]
  have hval0 : hA.eigenvalues k = 0 := (mul_eq_zero.mp heig0).resolve_right hkne
  have hle : hA.eigenvalues₀ (⟨0, hpos⟩ : Fin (Fintype.card n)).rev ≤
      hA.eigenvalues₀ (e.symm k) := by
    refine hA.eigenvalues₀_antitone ?_; simp only [Fin.le_def, Fin.val_rev]; omega
  rw [Matrix.IsHermitian.eigenvalues] at hval0; linarith

end SpectralCore

/-! ### 1. Whole-Graph Eigenpairs of $-\Delta_V$ -/

section WholeGraphEigenpairs

variable {V : Type*} [Fintype V]

/-- The $\mu$-symmetrized real symmetric Laplacian matrix $M_V$ on `V` satisfying
$(M_V w)(x) = \sqrt{\mu(x)}\,(-\Delta_V(w/\sqrt{\mu}))(x)$ for weighted graphs. -/
noncomputable def wholeLapMatrix [DecidableEq V] (ω : V → V → ℝ) (μ : V → ℝ) : Matrix V V ℝ :=
  Matrix.of fun x y ↦
    (if x = y then ∑ z : V, ω x z / μ x else 0) - ((ω x y + ω y x) / 2) / Real.sqrt (μ x * μ y)

/-- Definitional unfolding of `wholeLapMatrix`. -/
lemma wholeLapMatrix_def [DecidableEq V] (ω : V → V → ℝ) (μ : V → ℝ) :
    wholeLapMatrix ω μ = Matrix.of fun x y ↦
      (if x = y then ∑ z : V, ω x z / μ x else 0) -
        ((ω x y + ω y x) / 2) / Real.sqrt (μ x * μ y) := rfl

/-- Entrywise evaluation of `wholeLapMatrix`. -/
@[simp, grind =]
lemma wholeLapMatrix_apply [DecidableEq V] (ω : V → V → ℝ) (μ : V → ℝ) (x y : V) :
    wholeLapMatrix ω μ x y =
      (if x = y then ∑ z : V, ω x z / μ x else 0) -
        ((ω x y + ω y x) / 2) / Real.sqrt (μ x * μ y) := rfl

/-- The symmetrized global graph Laplacian matrix `wholeLapMatrix ω μ` is Hermitian. -/
theorem isHermitian_wholeLapMatrix [DecidableEq V] (ω : V → V → ℝ) (μ : V → ℝ) :
    (wholeLapMatrix ω μ).IsHermitian := by
  ext x y; simp only [Matrix.conjTranspose_apply, star_trivial, wholeLapMatrix_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  · simp [hxy, Ne.symm hxy, add_comm, mul_comm]

/-- Action of `wholeLapMatrix ω μ` on $w$ equals $\sqrt{\mu} (-\Delta_V (w/\sqrt{\mu}))$. -/
theorem wholeLapMatrix_mulVec_apply [DecidableEq V] {G : SimpleGraph V} {ω : V → V → ℝ}
    {μ : V → ℝ} (hG : IsWeightedGraph G ω μ) (w : V → ℝ) (x : V) :
    (wholeLapMatrix ω μ *ᵥ w) x =
      Real.sqrt (μ x) * (-laplacianV ω μ (fun z ↦ w z / Real.sqrt (μ z)) x) := by
  have hμx : 0 < μ x := hG.mu_pos x
  have hsx_ne : Real.sqrt (μ x) ≠ 0 := (Real.sqrt_pos.mpr hμx).ne'
  have hsqx : Real.sqrt (μ x) ^ 2 = μ x := Real.sq_sqrt hμx.le
  rw [Matrix.mulVec_apply, dotProduct, laplacianV_def, ← Finset.sum_neg_distrib, Finset.mul_sum]
  have h1 : (∑ z : V, ω x z / μ x) * w x =
      ∑ y : V, Real.sqrt (μ x) * ((w x / Real.sqrt (μ x)) * (ω y x / μ x)) := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [hG.symm y x]; field_simp
  have h2 : ∑ y : V, (ω x y / Real.sqrt (μ x * μ y)) * w y =
      ∑ y : V, Real.sqrt (μ x) * ((w y / Real.sqrt (μ y)) * (ω y x / μ x)) := by
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hsy_ne : Real.sqrt (μ y) ≠ 0 := (Real.sqrt_pos.mpr (hG.mu_pos y)).ne'
    rw [Real.sqrt_mul hμx.le, hG.symm y x]; field_simp; rw [hsqx]; ring
  calc ∑ y : V, wholeLapMatrix ω μ x y * w y
      = ∑ y : V, ((if x = y then ∑ z : V, ω x z / μ x else 0) * w y -
          (ω x y / Real.sqrt (μ x * μ y)) * w y) :=
        Finset.sum_congr rfl fun y _ ↦ by rw [wholeLapMatrix_apply, hG.symm y x]; ring
    _ = (∑ z : V, ω x z / μ x) * w x - ∑ y : V, (ω x y / Real.sqrt (μ x * μ y)) * w y := by
        rw [Finset.sum_sub_distrib]; simp [Finset.sum_mul]
    _ = ∑ y : V, Real.sqrt (μ x) * -((w y / Real.sqrt (μ y) - w x / Real.sqrt (μ x)) *
          (ω y x / μ x)) := by
        rw [h1, h2, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- The $i$-th ascending eigenvalue $\mu_i$ of the global graph Laplacian $-\Delta_V$. -/
noncomputable def wholeEigenvalue (ω : V → V → ℝ) (μ : V → ℝ)
    (i : Fin (Fintype.card V)) : ℝ :=
  let _ := Classical.decEq V
  (isHermitian_wholeLapMatrix ω μ).eigenvalues₀ i.rev

/-- Definitional unfolding of `wholeEigenvalue`. -/
lemma wholeEigenvalue_def [DecidableEq V] (ω : V → V → ℝ) (μ : V → ℝ)
    (i : Fin (Fintype.card V)) :
    wholeEigenvalue ω μ i = (isHermitian_wholeLapMatrix ω μ).eigenvalues₀ i.rev := by
  unfold wholeEigenvalue; congr!

/-- The $i$-th $\mu$-orthonormal eigenfunction $\Psi_i : V \to \mathbb{R}$ of $-\Delta_V$. -/
noncomputable def wholeEigenvec (ω : V → V → ℝ) (μ : V → ℝ)
    (i : Fin (Fintype.card V)) (x : V) : ℝ :=
  let _ := Classical.decEq V
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  ((isHermitian_wholeLapMatrix ω μ).eigenvectorBasis (e i.rev)).ofLp x / Real.sqrt (μ x)

/-- Definitional unfolding of `wholeEigenvec`. -/
lemma wholeEigenvec_def [DecidableEq V] (ω : V → V → ℝ) (μ : V → ℝ)
    (i : Fin (Fintype.card V)) (x : V) :
    wholeEigenvec ω μ i x =
      ((isHermitian_wholeLapMatrix ω μ).eigenvectorBasis
        (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V)) i.rev)).ofLp x /
          Real.sqrt (μ x) := by
  unfold wholeEigenvec; congr!

private lemma wholeEigenvec_eq_scaled [DecidableEq V] (ω : V → V → ℝ) (μ : V → ℝ)
    (i : Fin (Fintype.card V)) (x : V) :
    wholeEigenvec ω μ i x =
      scaledEigenvec (isHermitian_wholeLapMatrix ω μ) μ (fun _ ↦ 1) i x := by
  rw [wholeEigenvec_def, scaledEigenvec, one_mul]

/-- The global Laplacian eigenvalues $\mu_0 \le \mu_1 \le \dots \le \mu_{N-1}$ are monotone. -/
theorem wholeEigenvalue_mono (ω : V → V → ℝ) (μ : V → ℝ) : Monotone (wholeEigenvalue ω μ) := by
  let _ := Classical.decEq V
  intro i j hij; rw [wholeEigenvalue_def, wholeEigenvalue_def]
  exact (isHermitian_wholeLapMatrix ω μ).eigenvalues₀_antitone (Fin.rev_le_rev.mpr hij)

/-- Every global eigenfunction $\Psi_i$ solves $-\Delta_V \Psi_i = \mu_i \Psi_i$. -/
theorem laplacianV_wholeEigenvec {G : SimpleGraph V} {ω : V → V → ℝ} {μ : V → ℝ}
    (hG : IsWeightedGraph G ω μ) (i : Fin (Fintype.card V)) (x : V) :
    -laplacianV ω μ (wholeEigenvec ω μ i) x = wholeEigenvalue ω μ i * wholeEigenvec ω μ i x := by
  let _ := Classical.decEq V
  let hM := isHermitian_wholeLapMatrix ω μ
  have heig := congrFun (scaledEigenvec_mulVec_eigenvalue hM hG.mu_pos (sgn := fun _ ↦ 1) i) x
  have hmul := wholeLapMatrix_mulVec_apply hG
    (fun z ↦ scaledEigenvec hM μ (fun _ ↦ 1) i z * Real.sqrt (μ z)) x
  have hfun : (fun z ↦ scaledEigenvec hM μ (fun _ ↦ 1) i z * Real.sqrt (μ z) / Real.sqrt (μ z)) =
      wholeEigenvec ω μ i := by
    ext z; rw [wholeEigenvec_eq_scaled]
    exact mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr (hG.mu_pos z)).ne'
  rw [hmul, hfun] at heig
  simp only [Pi.smul_apply, smul_eq_mul] at heig
  rw [← wholeEigenvec_eq_scaled, ← wholeEigenvalue_def] at heig
  exact mul_left_cancel₀ (Real.sqrt_pos.mpr (hG.mu_pos x)).ne' (by linarith)

/-- Orthonormality of global eigenfunctions:
$\int_V \Psi_i \Psi_j \, d\mu = \delta_{ij}$. -/
theorem wholeEigenvec_orthonormal {G : SimpleGraph V} {ω : V → V → ℝ} {μ : V → ℝ}
    (hG : IsWeightedGraph G ω μ) (i j : Fin (Fintype.card V)) :
    graphIntegral μ Finset.univ (fun x ↦ wholeEigenvec ω μ i x * wholeEigenvec ω μ j x) =
      if i = j then 1 else 0 := by
  let _ := Classical.decEq V
  rw [graphIntegral_def]; simp_rw [wholeEigenvec_eq_scaled]
  exact scaledEigenvec_orthonormal (isHermitian_wholeLapMatrix ω μ) hG.mu_pos
    (fun _ ↦ Or.inl rfl) i j

/-- Every global Laplacian eigenvalue $\mu_i$ is nonnegative. -/
theorem wholeEigenvalue_nonneg {G : SimpleGraph V} {ω : V → V → ℝ} {μ : V → ℝ}
    (hG : IsWeightedGraph G ω μ) (i : Fin (Fintype.card V)) :
    0 ≤ wholeEigenvalue ω μ i := by
  have h1 := wholeEigenvec_orthonormal hG i i; simp only [↓reduceIte] at h1
  have h2 : graphIntegral μ Finset.univ (fun x ↦ wholeEigenvec ω μ i x *
        (-laplacianV ω μ (wholeEigenvec ω μ i) x)) = wholeEigenvalue ω μ i := by
    calc graphIntegral μ Finset.univ
          (fun x ↦ wholeEigenvec ω μ i x * (-laplacianV ω μ (wholeEigenvec ω μ i) x))
        = graphIntegral μ Finset.univ
            (fun x ↦ wholeEigenvalue ω μ i * (wholeEigenvec ω μ i x * wholeEigenvec ω μ i x)) :=
          graphIntegral_congr fun x _ ↦ by rw [laplacianV_wholeEigenvec hG i x]; ring
      _ = wholeEigenvalue ω μ i := by
          have hsmul : (fun x ↦ wholeEigenvalue ω μ i *
                (wholeEigenvec ω μ i x * wholeEigenvec ω μ i x)) =
              wholeEigenvalue ω μ i • (fun x ↦ wholeEigenvec ω μ i x * wholeEigenvec ω μ i x) :=
            rfl
          rw [hsmul, graphIntegral_smul, h1, mul_one]
  have h3 : graphIntegral μ Finset.univ (fun x ↦ wholeEigenvec ω μ i x *
        (-laplacianV ω μ (wholeEigenvec ω μ i) x)) =
      graphIntegral μ Finset.univ (gradForm ω μ (wholeEigenvec ω μ i) (wholeEigenvec ω μ i)) := by
    rw [← neg_neg (graphIntegral μ Finset.univ (gradForm ω μ _ _)),
      ← graphIntegral_mul_laplacianV_eq_neg_gradForm hG, ← graphIntegral_neg]
    exact graphIntegral_congr fun x _ ↦ by simp only [Pi.neg_apply]; ring
  rw [← h2, h3]
  exact graphIntegral_nonneg (fun x _ ↦ (hG.mu_pos x).le)
    fun x _ ↦ gradForm_nonneg hG (wholeEigenvec ω μ i) x

/-- On a nonempty connected weighted graph, the smallest global eigenvalue $\mu_0$ is `0`. -/
theorem wholeEigenvalue_zero_eq [Nonempty V] {G : SimpleGraph V} {ω : V → V → ℝ} {μ : V → ℝ}
    (hG : IsWeightedGraph G ω μ) (hpos : 0 < Fintype.card V) :
    wholeEigenvalue ω μ ⟨0, hpos⟩ = 0 := by
  let _ := Classical.decEq V
  have hge := wholeEigenvalue_nonneg hG ⟨0, hpos⟩
  let w : V → ℝ := fun z ↦ Real.sqrt (μ z)
  obtain ⟨x₀⟩ := (inferInstance : Nonempty V)
  have hw_ne : w ≠ 0 := fun h0 ↦ (Real.sqrt_pos.mpr (hG.mu_pos x₀)).ne' (congrFun h0 x₀)
  have hMw : wholeLapMatrix ω μ *ᵥ w = 0 := by
    ext x; rw [wholeLapMatrix_mulVec_apply hG w x]
    have hfun : (fun z ↦ w z / Real.sqrt (μ z)) = fun _ ↦ (1 : ℝ) := by
      ext z; exact div_self (Real.sqrt_pos.mpr (hG.mu_pos z)).ne'
    rw [hfun, laplacianV_const, neg_zero, mul_zero, Pi.zero_apply]
  have hle := spectral_zero_eigenvalue_le (isHermitian_wholeLapMatrix ω μ) hw_ne hMw hpos
  rw [← wholeEigenvalue_def] at hle
  exact le_antisymm hle hge

/-- Spectral expansion of any vertex function $u : V \to \mathbb{R}$ in the global eigenbasis. -/
theorem whole_spectral_expansion {G : SimpleGraph V} {ω : V → V → ℝ} {μ : V → ℝ}
    (hG : IsWeightedGraph G ω μ) (u : V → ℝ) (x : V) :
    u x = ∑ i : Fin (Fintype.card V),
      graphIntegral μ Finset.univ (fun y ↦ u y * wholeEigenvec ω μ i y) *
        wholeEigenvec ω μ i x := by
  let _ := Classical.decEq V
  simp only [graphIntegral_def, wholeEigenvec_eq_scaled]
  exact scaledEigenvec_expansion (isHermitian_wholeLapMatrix ω μ) hG.mu_pos
    (fun _ ↦ Or.inl rfl) u x

/-- Parseval identity for the global eigenbasis:
$\int_V u v \, d\mu = \sum_i \langle u, \Psi_i \rangle_\mu \langle v, \Psi_i \rangle_\mu$. -/
theorem whole_parseval {G : SimpleGraph V} {ω : V → V → ℝ} {μ : V → ℝ}
    (hG : IsWeightedGraph G ω μ) (u v : V → ℝ) :
    graphIntegral μ Finset.univ (fun x ↦ u x * v x) =
      ∑ i : Fin (Fintype.card V),
        graphIntegral μ Finset.univ (fun x ↦ u x * wholeEigenvec ω μ i x) *
          graphIntegral μ Finset.univ (fun x ↦ v x * wholeEigenvec ω μ i x) := by
  let _ := Classical.decEq V
  simp only [graphIntegral_def, wholeEigenvec_eq_scaled]
  exact scaledEigenvec_parseval (isHermitian_wholeLapMatrix ω μ) hG.mu_pos
    (fun _ ↦ Or.inl rfl) u v

/-- Completeness (resolution of the identity) for the global eigenbasis:
$\sum_i \Psi_i(x) \Psi_i(y) \mu(y) = \delta_{xy}$. -/
theorem whole_eigenvec_completeness {G : SimpleGraph V} {ω : V → V → ℝ} {μ : V → ℝ}
    (hG : IsWeightedGraph G ω μ) (x y : V) :
    ∑ i : Fin (Fintype.card V), wholeEigenvec ω μ i x * wholeEigenvec ω μ i y * μ y =
      by classical exact if x = y then 1 else 0 := by
  let _ := Classical.decEq V
  simp only [wholeEigenvec_eq_scaled]
  simpa using scaledEigenvec_completeness (isHermitian_wholeLapMatrix ω μ) hG.mu_pos
    (fun _ ↦ Or.inl rfl) x y

private lemma wholeEigenvec_const_of_eigenvalue_zero {G : SimpleGraph V} {ω : V → V → ℝ}
    {μ : V → ℝ} (hG : IsWeightedGraph G ω μ) {i : Fin (Fintype.card V)}
    (hi : wholeEigenvalue ω μ i = 0) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ x : V, wholeEigenvec ω μ i x = c := by
  let u := wholeEigenvec ω μ i
  have h1 := wholeEigenvec_orthonormal hG i i; simp only [↓reduceIte] at h1
  have henergy : graphIntegral μ Finset.univ (gradForm ω μ u u) = 0 := by
    calc graphIntegral μ Finset.univ (gradForm ω μ u u)
        = -graphIntegral μ Finset.univ (fun x ↦ u x * laplacianV ω μ u x) := by
          rw [graphIntegral_mul_laplacianV_eq_neg_gradForm hG u u, neg_neg]
      _ = graphIntegral μ Finset.univ (fun x ↦ wholeEigenvalue ω μ i * (u x * u x)) := by
          rw [← graphIntegral_neg]; exact graphIntegral_congr fun x _ ↦ by
            simp only [Pi.neg_apply]; rw [← mul_neg, laplacianV_wholeEigenvec hG i x]; ring
      _ = 0 := by
          rw [show (fun x ↦ wholeEigenvalue ω μ i * (u x * u x)) =
              wholeEigenvalue ω μ i • (fun x ↦ u x * u x) from rfl,
            graphIntegral_smul, hi, h1, mul_one]
  have hzero := (graphIntegral_eq_zero_iff (fun x _ ↦ hG.mu_pos x)
    fun x _ ↦ gradForm_nonneg hG u x).mp henergy
  have hadj_eq : ∀ {x y : V}, G.Adj x y → u y = u x := fun {x y} hadj ↦ by
    have hgx := hzero x (Finset.mem_univ x); rw [gradForm_def, mul_eq_zero] at hgx
    have hsum := hgx.resolve_left (by positivity [hG.mu_pos x])
    rw [Finset.sum_eq_zero_iff_of_nonneg fun z _ ↦ by
      rw [show ω x z * (u z - u x) * (u z - u x) = ω x z * (u z - u x) ^ 2 by ring]
      exact mul_nonneg (hG.nonneg x z) (sq_nonneg _)] at hsum
    have hy0 := hsum y (Finset.mem_univ y); rw [mul_assoc] at hy0
    exact sub_eq_zero.mp (mul_self_eq_zero.mp
      ((mul_eq_zero.mp hy0).resolve_left (hG.pos_of_adj hadj).ne'))
  have hwalk_eq : ∀ {x y : V}, G.Walk x y → u x = u y := fun {x y} w ↦ by
    induction w with | nil => rfl | @cons x z y h _ ih => exact (hadj_eq h).symm.trans ih
  obtain ⟨x₀⟩ := hG.connected.nonempty
  have hconst : ∀ x : V, u x = u x₀ := fun x ↦
    let ⟨w⟩ := hG.connected.preconnected x x₀; hwalk_eq w
  have hc_ne : u x₀ ≠ 0 := fun h0 ↦ by
    have hsum0 : graphIntegral μ Finset.univ (fun x ↦ u x * u x) = 0 := by
      simp [graphIntegral_def, hconst, h0]
    linarith [h1]
  exact ⟨u x₀, hc_ne, hconst⟩

/-- The ground-state global eigenfunction $\Psi_0$ is a nonzero constant on $V$. -/
theorem wholeEigenvec_zero_const {G : SimpleGraph V} {ω : V → V → ℝ} {μ : V → ℝ}
    (hG : IsWeightedGraph G ω μ) (hpos : 0 < Fintype.card V) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ x : V, wholeEigenvec ω μ ⟨0, hpos⟩ x = c :=
  have _ : Nonempty V := Fintype.card_pos_iff.mp hpos
  wholeEigenvec_const_of_eigenvalue_zero hG (wholeEigenvalue_zero_eq hG hpos)

/-- On a connected weighted graph with at least two vertices, the second eigenvalue $\mu_1$ is
strictly positive. -/
theorem wholeEigenvalue_one_pos {G : SimpleGraph V} {ω : V → V → ℝ} {μ : V → ℝ}
    (h1 : 1 < Fintype.card V) (hG : IsWeightedGraph G ω μ) :
    0 < wholeEigenvalue ω μ ⟨1, h1⟩ := by
  have hnn := wholeEigenvalue_nonneg hG ⟨1, h1⟩
  rcases lt_or_eq_of_le hnn with hpos | hzero
  · exact hpos
  · have hposV : 0 < Fintype.card V := lt_trans Nat.zero_lt_one h1
    obtain ⟨c₀, hc₀, hψ₀⟩ := wholeEigenvec_zero_const hG hposV
    obtain ⟨c₁, hc₁, hψ₁⟩ := wholeEigenvec_const_of_eigenvalue_zero hG hzero.symm
    have horth := wholeEigenvec_orthonormal hG ⟨0, hposV⟩ ⟨1, h1⟩
    have hne : (⟨0, hposV⟩ : Fin (Fintype.card V)) ≠ ⟨1, h1⟩ := by simp [Fin.ext_iff]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne)] at horth
    have hvol : 0 < ∑ x : V, μ x := by
      obtain ⟨x₀⟩ := hG.connected.nonempty
      exact Finset.sum_pos' (fun x _ ↦ (hG.mu_pos x).le) ⟨x₀, Finset.mem_univ x₀, hG.mu_pos x₀⟩
    have hprod : graphIntegral μ Finset.univ
          (fun x ↦ wholeEigenvec ω μ ⟨0, hposV⟩ x * wholeEigenvec ω μ ⟨1, h1⟩ x) =
        (c₀ * c₁) * ∑ x : V, μ x := by
      rw [graphIntegral_def, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ ↦ by rw [hψ₀ x, hψ₁ x]; ring
    rw [hprod] at horth
    rcases mul_eq_zero.mp horth with hcc | hsum
    · exact absurd hcc (mul_ne_zero hc₀ hc₁)
    · linarith

/-- Whole-graph spectral theorem: existence of ascending $\mu$-orthonormal eigenpairs
$(\mu_i, \Psi_i)_{i=0}^{N-1}$ of $-\Delta_V$ on a finite connected weighted graph. -/
theorem prop_whole_eigenpairs [Nonempty V] {G : SimpleGraph V} {ω : V → V → ℝ} {μ : V → ℝ}
    (hG : IsWeightedGraph G ω μ) :
    ∃ (ev : Fin (Fintype.card V) → ℝ) (ef : Fin (Fintype.card V) → V → ℝ),
      (∀ i x, -laplacianV ω μ (ef i) x = ev i * ef i x) ∧
      ev ⟨0, Fintype.card_pos⟩ = 0 ∧
      (∀ h1 : 1 < Fintype.card V, 0 < ev ⟨1, h1⟩) ∧
      Monotone ev ∧
      (∀ i j, i ≠ j → ∑ x : V, ef i x * ef j x * μ x = 0) ∧
      (∀ i, ∑ x : V, |ef i x| ^ 2 * μ x = 1) := by
  refine ⟨wholeEigenvalue ω μ, wholeEigenvec ω μ,
    fun i x ↦ laplacianV_wholeEigenvec hG i x,
    wholeEigenvalue_zero_eq hG Fintype.card_pos,
    fun h1 ↦ wholeEigenvalue_one_pos h1 hG,
    wholeEigenvalue_mono ω μ,
    fun i j hij ↦ ?_,
    fun i ↦ ?_⟩
  · have horth := wholeEigenvec_orthonormal hG i j
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hij), graphIntegral_def] at horth
    simpa [mul_comm, mul_left_comm, mul_assoc] using horth
  · have hnorm := wholeEigenvec_orthonormal hG i i
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), graphIntegral_def] at hnorm
    simpa [sq_abs, pow_two, mul_comm, mul_left_comm, mul_assoc] using hnorm

end WholeGraphEigenpairs

/-! ### 2. Dirichlet Eigenpairs of $-\Delta_\Omega$ -/

section DirichletEigenpairs

variable {V : Type*} [Fintype V]

/-- The $\mu$-symmetrized real symmetric Dirichlet Laplacian matrix $M_D$ on `{a : V // a ∈ Ω}`
satisfying $(M_D w)(a) = \sqrt{\mu(a)}\,(-\Delta_\Omega u)(a)$ where $u$ extends $w/\sqrt{\mu}$
by `0` outside $\Omega$. -/
noncomputable def dirichletLapMatrix [DecidableEq V] (G : SimpleGraph V) (Ω : Finset V)
    (ω : V → V → ℝ) (μ : V → ℝ) : Matrix {a : V // a ∈ Ω} {a : V // a ∈ Ω} ℝ :=
  Matrix.of fun a b ↦
    (if a = b then ∑ y ∈ subgraphClosure G Ω, ω a.1 y / μ a.1 else 0) -
      ((ω a.1 b.1 + ω b.1 a.1) / 2) / Real.sqrt (μ a.1 * μ b.1)

/-- Definitional unfolding of `dirichletLapMatrix`. -/
lemma dirichletLapMatrix_def [DecidableEq V] (G : SimpleGraph V) (Ω : Finset V) (ω : V → V → ℝ)
    (μ : V → ℝ) :
    dirichletLapMatrix G Ω ω μ = Matrix.of fun a b ↦
      (if a = b then ∑ y ∈ subgraphClosure G Ω, ω a.1 y / μ a.1 else 0) -
        ((ω a.1 b.1 + ω b.1 a.1) / 2) / Real.sqrt (μ a.1 * μ b.1) := rfl

/-- Entrywise evaluation of `dirichletLapMatrix`. -/
@[simp, grind =]
lemma dirichletLapMatrix_apply [DecidableEq V] (G : SimpleGraph V) (Ω : Finset V) (ω : V → V → ℝ)
    (μ : V → ℝ) (a b : {a : V // a ∈ Ω}) :
    dirichletLapMatrix G Ω ω μ a b =
      (if a = b then ∑ y ∈ subgraphClosure G Ω, ω a.1 y / μ a.1 else 0) -
        ((ω a.1 b.1 + ω b.1 a.1) / 2) / Real.sqrt (μ a.1 * μ b.1) := rfl

/-- The symmetrized Dirichlet Laplacian matrix `dirichletLapMatrix G Ω ω μ` is Hermitian. -/
theorem isHermitian_dirichletLapMatrix [DecidableEq V] (G : SimpleGraph V) (Ω : Finset V)
    (ω : V → V → ℝ) (μ : V → ℝ) :
    (dirichletLapMatrix G Ω ω μ).IsHermitian := by
  ext a b; simp only [Matrix.conjTranspose_apply, star_trivial, dirichletLapMatrix_apply]
  by_cases hab : a = b
  · subst hab; simp
  · simp [hab, Ne.symm hab, add_comm, mul_comm]

private lemma dirichlet_energy_eq {G : SimpleGraph V} {Ω : Finset V} {ω : V → V → ℝ}
    {μ : V → ℝ} (hG : IsWeightedGraph G ω μ) {f : V → ℝ} (hf : ∀ z, z ∉ Ω → f z = 0) :
    graphIntegral μ (subgraphClosure G Ω) (gradFormOmega G Ω ω μ f f) =
      graphIntegral μ Ω (fun z ↦ f z * (-laplacianOmega G Ω ω μ f z)) := by
  have hgreen := green_first_omega hG Ω f f
  have hBdry : graphIntegral μ (vertexBoundary G Ω) (fun z ↦ f z * normalDeriv Ω ω μ f z) = 0 := by
    rw [graphIntegral_def]
    exact Finset.sum_eq_zero fun z hz ↦ by
      rw [hf z ((mem_vertexBoundary_iff G Ω z).mp hz).1, zero_mul, mul_zero]
  rw [hBdry, add_zero] at hgreen
  rw [hgreen, ← graphIntegral_neg]
  exact graphIntegral_congr fun z _ ↦ by simp only [Pi.neg_apply]; ring

/-- Action of `dirichletLapMatrix G Ω ω μ` on $w : \Omega \to \mathbb{R}$ equals
$\sqrt{\mu}\,(-\Delta_\Omega u)$ where $u$ is the zero-extension of $w/\sqrt{\mu}$. -/
theorem dirichletLapMatrix_mulVec_apply [DecidableEq V] {G : SimpleGraph V} {Ω : Finset V}
    {ω : V → V → ℝ} {μ : V → ℝ} (hG : IsWeightedGraph G ω μ)
    (w : {a : V // a ∈ Ω} → ℝ) (a : {a : V // a ∈ Ω}) :
    let u : V → ℝ := fun z ↦ if hz : z ∈ Ω then w ⟨z, hz⟩ / Real.sqrt (μ z) else 0
    (dirichletLapMatrix G Ω ω μ *ᵥ w) a =
      Real.sqrt (μ a.1) * (-laplacianOmega G Ω ω μ u a.1) := by
  intro u
  have hμa : 0 < μ a.1 := hG.mu_pos a.1
  have hsa_ne : Real.sqrt (μ a.1) ≠ 0 := (Real.sqrt_pos.mpr hμa).ne'
  have hsqa : Real.sqrt (μ a.1) ^ 2 = μ a.1 := Real.sq_sqrt hμa.le
  rw [Matrix.mulVec_apply, dotProduct, laplacianOmega_def, ← Finset.sum_neg_distrib, Finset.mul_sum]
  have hsum_bdry :
      ∑ y ∈ subgraphClosure G Ω, Real.sqrt (μ a.1) * (u y * (ω y a.1 / μ a.1)) =
        ∑ b : {b : V // b ∈ Ω}, (ω a.1 b.1 / Real.sqrt (μ a.1 * μ b.1)) * w b := by
    let _ := Classical.decEq V
    rw [subgraphClosure_def, Finset.sum_union (disjoint_vertexBoundary G Ω)]
    have h0 : ∑ z ∈ vertexBoundary G Ω, Real.sqrt (μ a.1) * (u z * (ω z a.1 / μ a.1)) = 0 :=
      Finset.sum_eq_zero fun z hz ↦ by
        simp [u, ((mem_vertexBoundary_iff G Ω z).mp hz).1]
    rw [h0, add_zero, ← Finset.sum_coe_sort Ω]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hsb_ne : Real.sqrt (μ b.1) ≠ 0 := (Real.sqrt_pos.mpr (hG.mu_pos b.1)).ne'
    simp only [u, b.2, ↓reduceDIte]
    rw [Real.sqrt_mul hμa.le, hG.symm b.1 a.1]; field_simp; rw [hsqa]; ring
  have hdiag : (∑ y ∈ subgraphClosure G Ω, ω a.1 y / μ a.1) * w a =
      ∑ y ∈ subgraphClosure G Ω, Real.sqrt (μ a.1) * (u a.1 * (ω y a.1 / μ a.1)) := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp only [u, a.2, ↓reduceDIte]; rw [hG.symm y a.1]; field_simp
  calc ∑ b : {b : V // b ∈ Ω}, dirichletLapMatrix G Ω ω μ a b * w b
      = ∑ b : {b : V // b ∈ Ω},
          ((if a = b then ∑ y ∈ subgraphClosure G Ω, ω a.1 y / μ a.1 else 0) * w b -
            (ω a.1 b.1 / Real.sqrt (μ a.1 * μ b.1)) * w b) :=
        Finset.sum_congr rfl fun b _ ↦ by rw [dirichletLapMatrix_apply, hG.symm b.1 a.1]; ring
    _ = (∑ y ∈ subgraphClosure G Ω, ω a.1 y / μ a.1) * w a -
          ∑ b : {b : V // b ∈ Ω}, (ω a.1 b.1 / Real.sqrt (μ a.1 * μ b.1)) * w b := by
        rw [Finset.sum_sub_distrib]; simp [Finset.sum_mul]
    _ = ∑ y ∈ subgraphClosure G Ω, Real.sqrt (μ a.1) * -((u y - u a.1) * (ω y a.1 / μ a.1)) := by
        rw [hdiag, ← hsum_bdry, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Quadratic form of `dirichletLapMatrix G Ω ω μ` equals the Dirichlet energy
$\int_{\bar{\Omega}} \Gamma_{\bar{\Omega}}(u, u)\,d\mu$. -/
theorem dirichletLapMatrix_dotProduct_mulVec [DecidableEq V] {G : SimpleGraph V} {Ω : Finset V}
    {ω : V → V → ℝ} {μ : V → ℝ} (hG : IsWeightedGraph G ω μ) (w : {a : V // a ∈ Ω} → ℝ) :
    let u : V → ℝ := fun z ↦ if hz : z ∈ Ω then w ⟨z, hz⟩ / Real.sqrt (μ z) else 0
    w ⬝ᵥ (dirichletLapMatrix G Ω ω μ *ᵥ w) =
      graphIntegral μ (subgraphClosure G Ω) (gradFormOmega G Ω ω μ u u) := by
  intro u
  rw [dirichlet_energy_eq hG (fun z hz ↦ by simp [u, hz]), graphIntegral_def,
    ← Finset.sum_coe_sort Ω, dotProduct]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [dirichletLapMatrix_mulVec_apply hG w a]
  have hμa : 0 < μ a.1 := hG.mu_pos a.1
  have hsa_ne : Real.sqrt (μ a.1) ≠ 0 := (Real.sqrt_pos.mpr hμa).ne'
  have hsqa : Real.sqrt (μ a.1) ^ 2 = μ a.1 := Real.sq_sqrt hμa.le
  simp only [u, a.2, ↓reduceDIte]
  calc w a * (Real.sqrt (μ a.1) * -laplacianOmega G Ω ω μ u a.1)
      = Real.sqrt (μ a.1) ^ 2 *
          ((w a / Real.sqrt (μ a.1)) * -laplacianOmega G Ω ω μ u a.1) := by field_simp
    _ = μ a.1 * (w a / Real.sqrt (μ a.1) * -laplacianOmega G Ω ω μ u a.1) := by rw [hsqa]

/-- The $i$-th ascending Dirichlet eigenvalue $\lambda_{i+1}$ of $-\Delta_\Omega$. -/
noncomputable def dirichletEigenvalue (G : SimpleGraph V) (Ω : Finset V)
    (ω : V → V → ℝ) (μ : V → ℝ) (i : Fin Ω.card) : ℝ :=
  let _ := Classical.decEq V
  (isHermitian_dirichletLapMatrix G Ω ω μ).eigenvalues₀
    (i.cast (Fintype.card_coe Ω).symm).rev

/-- Definitional unfolding of `dirichletEigenvalue`. -/
lemma dirichletEigenvalue_def [DecidableEq V] (G : SimpleGraph V) (Ω : Finset V)
    (ω : V → V → ℝ) (μ : V → ℝ) (i : Fin Ω.card) :
    dirichletEigenvalue G Ω ω μ i =
      (isHermitian_dirichletLapMatrix G Ω ω μ).eigenvalues₀
        (i.cast (Fintype.card_coe Ω).symm).rev := by
  unfold dirichletEigenvalue; congr!

private noncomputable def dirichletRaw (G : SimpleGraph V) (Ω : Finset V)
    (ω : V → V → ℝ) (μ : V → ℝ) (i : Fin Ω.card) (x : V) : ℝ :=
  let _ := Classical.decEq V
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card {a : V // a ∈ Ω}))
  if hx : x ∈ Ω then
    ((isHermitian_dirichletLapMatrix G Ω ω μ).eigenvectorBasis
      (e (i.cast (Fintype.card_coe Ω).symm).rev)).ofLp ⟨x, hx⟩ / Real.sqrt (μ x)
  else 0

private noncomputable def dirichletSign (G : SimpleGraph V) (Ω : Finset V)
    (ω : V → V → ℝ) (μ : V → ℝ) (i : Fin Ω.card) : ℝ :=
  if i.val = 0 ∧ ∑ x ∈ Ω, μ x * dirichletRaw G Ω ω μ i x < 0 then -1 else 1

private lemma dirichletSign_eq_one_or_neg_one (G : SimpleGraph V) (Ω : Finset V) (ω : V → V → ℝ)
    (μ : V → ℝ) (i : Fin Ω.card) :
    dirichletSign G Ω ω μ i = 1 ∨ dirichletSign G Ω ω μ i = -1 := by
  unfold dirichletSign; split_ifs <;> simp

/-- The $i$-th $\mu$-orthonormal Dirichlet eigenfunction $\phi_{i+1} : V \to \mathbb{R}$ of
$-\Delta_\Omega$, extended by `0` outside $\Omega$ and sign-normalized so $\phi_1 > 0$ on
$\Omega$. -/
noncomputable def dirichletEigenvec (G : SimpleGraph V) (Ω : Finset V)
    (ω : V → V → ℝ) (μ : V → ℝ) (i : Fin Ω.card) (x : V) : ℝ :=
  let _ := Classical.decEq V
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card {a : V // a ∈ Ω}))
  let raw : V → ℝ := fun y ↦ if hy : y ∈ Ω then
    ((isHermitian_dirichletLapMatrix G Ω ω μ).eigenvectorBasis
      (e (i.cast (Fintype.card_coe Ω).symm).rev)).ofLp ⟨y, hy⟩ / Real.sqrt (μ y) else 0
  (if i.val = 0 ∧ ∑ y ∈ Ω, μ y * raw y < 0 then (-1 : ℝ) else 1) * raw x

private lemma dirichletEigenvec_eq_sign_mul_raw (G : SimpleGraph V) (Ω : Finset V)
    (ω : V → V → ℝ) (μ : V → ℝ) (i : Fin Ω.card) (x : V) :
    dirichletEigenvec G Ω ω μ i x = dirichletSign G Ω ω μ i * dirichletRaw G Ω ω μ i x := rfl

/-- Definitional unfolding of `dirichletEigenvec`. -/
lemma dirichletEigenvec_def [DecidableEq V] (G : SimpleGraph V) (Ω : Finset V)
    (ω : V → V → ℝ) (μ : V → ℝ) (i : Fin Ω.card) (x : V) :
    dirichletEigenvec G Ω ω μ i x =
      (let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card {a : V // a ∈ Ω}))
       let raw : V → ℝ := fun y ↦ if hy : y ∈ Ω then
         ((isHermitian_dirichletLapMatrix G Ω ω μ).eigenvectorBasis
           (e (i.cast (Fintype.card_coe Ω).symm).rev)).ofLp ⟨y, hy⟩ / Real.sqrt (μ y) else 0
       (if i.val = 0 ∧ ∑ y ∈ Ω, μ y * raw y < 0 then (-1 : ℝ) else 1) * raw x) := by
  unfold dirichletEigenvec
  dsimp only
  congr!

private lemma dirichletEigenvec_eq_scaled [DecidableEq V] (G : SimpleGraph V) (Ω : Finset V)
    (ω : V → V → ℝ) (μ : V → ℝ) (i : Fin Ω.card) {x : V} (hx : x ∈ Ω) :
    dirichletEigenvec G Ω ω μ i x =
      scaledEigenvec (isHermitian_dirichletLapMatrix G Ω ω μ) (fun a ↦ μ a.1)
        (fun j ↦ dirichletSign G Ω ω μ (j.cast (Fintype.card_coe Ω)))
        (i.cast (Fintype.card_coe Ω).symm) ⟨x, hx⟩ := by
  have hraw : dirichletSign G Ω ω μ i =
      dirichletSign G Ω ω μ ((i.cast (Fintype.card_coe Ω).symm).cast (Fintype.card_coe Ω)) :=
    congrArg _ (Fin.ext rfl)
  simp only [dirichletEigenvec_eq_sign_mul_raw, dirichletRaw, scaledEigenvec, hx, ↓reduceDIte]
  rw [← hraw, mul_div_assoc]; congr!

/-- Every Dirichlet eigenfunction vanishes outside `Ω`. -/
theorem dirichletEigenvec_zero_outside (G : SimpleGraph V) (Ω : Finset V) (ω : V → V → ℝ)
    (μ : V → ℝ) (i : Fin Ω.card) {x : V} (hx : x ∉ Ω) :
    dirichletEigenvec G Ω ω μ i x = 0 := by
  let _ := Classical.decEq V
  rw [dirichletEigenvec_eq_sign_mul_raw, dirichletRaw, dite_eq_right_iff.mpr (fun h ↦ absurd h hx),
    mul_zero]

/-- Every Dirichlet eigenfunction vanishes on `vertexBoundary G Ω`. -/
theorem dirichletEigenvec_boundary_zero (G : SimpleGraph V) (Ω : Finset V) (ω : V → V → ℝ)
    (μ : V → ℝ) (i : Fin Ω.card) {z : V} (hz : z ∈ vertexBoundary G Ω) :
    dirichletEigenvec G Ω ω μ i z = 0 :=
  dirichletEigenvec_zero_outside G Ω ω μ i ((mem_vertexBoundary_iff G Ω z).mp hz).1

/-- The Dirichlet eigenvalues $\lambda_1 \le \lambda_2 \le \dots \le \lambda_n$ are monotone. -/
theorem dirichletEigenvalue_mono (G : SimpleGraph V) (Ω : Finset V) (ω : V → V → ℝ) (μ : V → ℝ) :
    Monotone (dirichletEigenvalue G Ω ω μ) := by
  let _ := Classical.decEq V
  intro i j hij; rw [dirichletEigenvalue_def, dirichletEigenvalue_def]
  exact (isHermitian_dirichletLapMatrix G Ω ω μ).eigenvalues₀_antitone
    (Fin.rev_le_rev.mpr ((Fin.cast_le_cast _).mpr hij))

/-- Every Dirichlet eigenfunction $\phi_i$ solves $-\Delta_\Omega \phi_i = \lambda_i \phi_i$
on $\Omega$. -/
theorem laplacianOmega_dirichletEigenvec {G : SimpleGraph V} {Ω : Finset V} {ω : V → V → ℝ}
    {μ : V → ℝ} (hG : IsWeightedGraph G ω μ) (i : Fin Ω.card) {x : V} (hx : x ∈ Ω) :
    -laplacianOmega G Ω ω μ (dirichletEigenvec G Ω ω μ i) x =
      dirichletEigenvalue G Ω ω μ i * dirichletEigenvec G Ω ω μ i x := by
  let _ := Classical.decEq V
  let hM := isHermitian_dirichletLapMatrix G Ω ω μ
  let sgn : Fin (Fintype.card {a : V // a ∈ Ω}) → ℝ :=
    fun j ↦ dirichletSign G Ω ω μ (j.cast (Fintype.card_coe Ω))
  let i' := i.cast (Fintype.card_coe Ω).symm
  have heig := congrFun
    (scaledEigenvec_mulVec_eigenvalue hM (fun a ↦ hG.mu_pos a.1) (sgn := sgn) i') ⟨x, hx⟩
  have hmul := dirichletLapMatrix_mulVec_apply hG
    (fun a ↦ scaledEigenvec hM (fun a ↦ μ a.1) sgn i' a * Real.sqrt (μ a.1)) ⟨x, hx⟩
  have hfun : (fun z ↦ if hz : z ∈ Ω then
        scaledEigenvec hM (fun a ↦ μ a.1) sgn i' ⟨z, hz⟩ * Real.sqrt (μ z) / Real.sqrt (μ z)
      else 0) = dirichletEigenvec G Ω ω μ i := by
    ext z; by_cases hz : z ∈ Ω
    · have hμz : Real.sqrt (μ z) ≠ 0 := (Real.sqrt_pos.mpr (hG.mu_pos z)).ne'
      simp only [hz, ↓reduceDIte]
      rw [mul_div_cancel_right₀ _ hμz, dirichletEigenvec_eq_scaled G Ω ω μ i hz]
    · simp only [hz, ↓reduceDIte]; exact (dirichletEigenvec_zero_outside G Ω ω μ i hz).symm
  rw [hmul, hfun] at heig; simp only [Pi.smul_apply, smul_eq_mul] at heig
  rw [← dirichletEigenvec_eq_scaled G Ω ω μ i hx, ← dirichletEigenvalue_def] at heig
  exact mul_left_cancel₀ (Real.sqrt_pos.mpr (hG.mu_pos x)).ne' (by linarith)

/-- Orthonormality of Dirichlet eigenfunctions on $\Omega$:
$\int_\Omega \phi_i \phi_j \, d\mu = \delta_{ij}$. -/
theorem dirichletEigenvec_orthonormal {G : SimpleGraph V} {Ω : Finset V} {ω : V → V → ℝ}
    {μ : V → ℝ} (hG : IsWeightedGraph G ω μ) (i j : Fin Ω.card) :
    graphIntegral μ Ω (fun x ↦ dirichletEigenvec G Ω ω μ i x * dirichletEigenvec G Ω ω μ j x) =
      if i = j then 1 else 0 := by
  let _ := Classical.decEq V
  rw [graphIntegral_def, ← Finset.sum_coe_sort Ω]
  have hcongr : ∑ a : {a : V // a ∈ Ω},
        μ a.1 * (dirichletEigenvec G Ω ω μ i a.1 * dirichletEigenvec G Ω ω μ j a.1) =
      ∑ a : {a : V // a ∈ Ω}, μ a.1 *
        (scaledEigenvec (isHermitian_dirichletLapMatrix G Ω ω μ) (fun a ↦ μ a.1)
          (fun k ↦ dirichletSign G Ω ω μ (k.cast (Fintype.card_coe Ω)))
          (i.cast (Fintype.card_coe Ω).symm) a *
        scaledEigenvec (isHermitian_dirichletLapMatrix G Ω ω μ) (fun a ↦ μ a.1)
          (fun k ↦ dirichletSign G Ω ω μ (k.cast (Fintype.card_coe Ω)))
          (j.cast (Fintype.card_coe Ω).symm) a) :=
    Finset.sum_congr rfl fun a _ ↦ by
      rw [dirichletEigenvec_eq_scaled G Ω ω μ i a.2, dirichletEigenvec_eq_scaled G Ω ω μ j a.2]
  rw [hcongr, scaledEigenvec_orthonormal (isHermitian_dirichletLapMatrix G Ω ω μ)
    (fun a ↦ hG.mu_pos a.1) (fun k ↦ dirichletSign_eq_one_or_neg_one G Ω ω μ _)]
  simp [Fin.ext_iff]

/-- Spectral expansion of any function $u : V \to \mathbb{R}$ on $\Omega$ in the Dirichlet
eigenbasis. -/
theorem dirichlet_spectral_expansion {G : SimpleGraph V} {Ω : Finset V} {ω : V → V → ℝ}
    {μ : V → ℝ} (hG : IsWeightedGraph G ω μ) (u : V → ℝ) {x : V} (hx : x ∈ Ω) :
    u x = ∑ i : Fin Ω.card,
      graphIntegral μ Ω (fun y ↦ u y * dirichletEigenvec G Ω ω μ i y) *
        dirichletEigenvec G Ω ω μ i x := by
  let _ := Classical.decEq V
  have hexp := scaledEigenvec_expansion (isHermitian_dirichletLapMatrix G Ω ω μ)
    (fun a ↦ hG.mu_pos a.1) (sgn := fun k ↦ dirichletSign G Ω ω μ (k.cast (Fintype.card_coe Ω)))
    (fun k ↦ dirichletSign_eq_one_or_neg_one G Ω ω μ (k.cast (Fintype.card_coe Ω)))
    (fun a : {a : V // a ∈ Ω} ↦ u a.1) ⟨x, hx⟩
  rw [hexp, ← Equiv.sum_comp (Fin.castOrderIso (Fintype.card_coe Ω).symm).toEquiv]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [dirichletEigenvec_eq_scaled G Ω ω μ i hx, graphIntegral_def, ← Finset.sum_coe_sort Ω]
  congr 1; exact Finset.sum_congr rfl fun a _ ↦ by
    rw [dirichletEigenvec_eq_scaled G Ω ω μ i a.2]; rfl

/-- Parseval identity on $\Omega$ for the Dirichlet eigenbasis. -/
theorem dirichlet_parseval {G : SimpleGraph V} {Ω : Finset V} {ω : V → V → ℝ} {μ : V → ℝ}
    (hG : IsWeightedGraph G ω μ) (u v : V → ℝ) :
    graphIntegral μ Ω (fun x ↦ u x * v x) =
      ∑ i : Fin Ω.card,
        graphIntegral μ Ω (fun x ↦ u x * dirichletEigenvec G Ω ω μ i x) *
          graphIntegral μ Ω (fun x ↦ v x * dirichletEigenvec G Ω ω μ i x) :=
  graphIntegral_parseval_of_expansion Ω μ (dirichletEigenvec G Ω ω μ) u v
    fun _ hx ↦ dirichlet_spectral_expansion hG u hx

/-- Completeness (resolution of the identity) on $\Omega$ for the Dirichlet eigenbasis. -/
theorem dirichlet_eigenvec_completeness {G : SimpleGraph V} {Ω : Finset V} {ω : V → V → ℝ}
    {μ : V → ℝ} (hG : IsWeightedGraph G ω μ) {x y : V} (hx : x ∈ Ω) (hy : y ∈ Ω) :
    ∑ i : Fin Ω.card,
        dirichletEigenvec G Ω ω μ i x * dirichletEigenvec G Ω ω μ i y * μ y =
      by classical exact if x = y then 1 else 0 := by
  let _ := Classical.decEq V
  have hcomp := scaledEigenvec_completeness (isHermitian_dirichletLapMatrix G Ω ω μ)
    (fun a ↦ hG.mu_pos a.1) (sgn := fun k ↦ dirichletSign G Ω ω μ (k.cast (Fintype.card_coe Ω)))
    (fun k ↦ dirichletSign_eq_one_or_neg_one G Ω ω μ (k.cast (Fintype.card_coe Ω))) ⟨x, hx⟩ ⟨y, hy⟩
  rw [← Equiv.sum_comp (Fin.castOrderIso (Fintype.card_coe Ω).symm).toEquiv] at hcomp
  convert hcomp using 1
  · exact Finset.sum_congr rfl fun i _ ↦ by
      rw [dirichletEigenvec_eq_scaled G Ω ω μ i hx, dirichletEigenvec_eq_scaled G Ω ω μ i hy]; rfl
  · by_cases hxy : x = y <;> simp [hxy, Subtype.ext_iff]

private lemma dirichlet_quadForm_spectral {G : SimpleGraph V} {Ω : Finset V} {ω : V → V → ℝ}
    {μ : V → ℝ} (hG : IsWeightedGraph G ω μ) {u : V → ℝ} (hu : ∀ x, x ∉ Ω → u x = 0) :
    graphIntegral μ Ω (fun x ↦ u x * (-laplacianOmega G Ω ω μ u x)) =
      ∑ i : Fin Ω.card, dirichletEigenvalue G Ω ω μ i *
        graphIntegral μ Ω (fun x ↦ u x * dirichletEigenvec G Ω ω μ i x) ^ 2 := by
  let _ := Classical.decEq V
  let hM := isHermitian_dirichletLapMatrix G Ω ω μ
  let sgn : Fin (Fintype.card {a : V // a ∈ Ω}) → ℝ :=
    fun k ↦ dirichletSign G Ω ω μ (k.cast (Fintype.card_coe Ω))
  let w : {a : V // a ∈ Ω} → ℝ := fun a ↦ u a.1 * Real.sqrt (μ a.1)
  have hspec := scaledEigenvec_quadForm hM (fun a ↦ hG.mu_pos a.1) (sgn := sgn)
    (fun k ↦ dirichletSign_eq_one_or_neg_one G Ω ω μ (k.cast (Fintype.card_coe Ω)))
    (fun a : {a : V // a ∈ Ω} ↦ u a.1)
  have hdot := dirichletLapMatrix_dotProduct_mulVec hG w
  have hu_eq : (fun z ↦ if hz : z ∈ Ω then w ⟨z, hz⟩ / Real.sqrt (μ z) else 0) = u := by
    ext z; by_cases hz : z ∈ Ω
    · simp [w, hz, mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr (hG.mu_pos z)).ne']
    · simp [hz, hu z hz]
  rw [hu_eq] at hdot
  rw [← dirichlet_energy_eq hG hu, ← hdot, hspec]
  let eCast : Fin Ω.card ≃ Fin (Fintype.card {a : V // a ∈ Ω}) :=
    (Fin.castOrderIso (Fintype.card_coe Ω).symm).toEquiv
  rw [← Equiv.sum_comp eCast]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [dirichletEigenvalue_def, graphIntegral_def, ← Finset.sum_coe_sort Ω]
  congr 1; congr 1
  exact Finset.sum_congr rfl fun a _ ↦ by rw [dirichletEigenvec_eq_scaled G Ω ω μ i a.2]; rfl

/-- Every Dirichlet eigenvalue $\lambda_i$ of $-\Delta_\Omega$ is strictly positive on a
subgraph domain $(\Omega, \partial \Omega \ne \emptyset)$. -/
theorem dirichletEigenvalue_pos {G : SimpleGraph V} {Ω : Finset V} {ω : V → V → ℝ} {μ : V → ℝ}
    (hG : IsWeightedGraph G ω μ) (hΩ : IsSubgraphDomain G Ω) (i : Fin Ω.card) :
    0 < dirichletEigenvalue G Ω ω μ i := by
  let u := dirichletEigenvec G Ω ω μ i
  have h1 := dirichletEigenvec_orthonormal hG i i; simp only [↓reduceIte] at h1
  have hu_out : ∀ x, x ∉ Ω → u x = 0 := fun x hx ↦ dirichletEigenvec_zero_outside G Ω ω μ i hx
  have henergy : graphIntegral μ (subgraphClosure G Ω) (gradFormOmega G Ω ω μ u u) =
      dirichletEigenvalue G Ω ω μ i := by
    rw [dirichlet_energy_eq hG hu_out]
    calc graphIntegral μ Ω (fun x ↦ u x * (-laplacianOmega G Ω ω μ u x))
        = graphIntegral μ Ω (fun x ↦ dirichletEigenvalue G Ω ω μ i * (u x * u x)) :=
          graphIntegral_congr fun x hx ↦ by
            rw [show -laplacianOmega G Ω ω μ u x = dirichletEigenvalue G Ω ω μ i * u x from
              laplacianOmega_dirichletEigenvec hG i hx]; ring
      _ = dirichletEigenvalue G Ω ω μ i := by
          rw [show (fun x ↦ dirichletEigenvalue G Ω ω μ i * (u x * u x)) =
              dirichletEigenvalue G Ω ω μ i • (fun x ↦ u x * u x) from rfl,
            graphIntegral_smul, h1, mul_one]
  have hnn : 0 ≤ dirichletEigenvalue G Ω ω μ i := by
    rw [← henergy]; exact graphIntegral_nonneg (fun x _ ↦ (hG.mu_pos x).le)
      fun x _ ↦ gradFormOmega_nonneg hG u x
  rcases lt_or_eq_of_le hnn with hpos | hzero
  · exact hpos
  · rw [← hzero] at henergy
    let uH : H01SubgraphSpace G Ω ω μ hG hΩ := ⟨u, hu_out⟩
    have huH0 := h01SubgraphSpace_eq_zero_of_gradFormOmega_eq_zero (u := uH) henergy
    have hsum0 : graphIntegral μ Ω (fun x ↦ u x * u x) = 0 := by
      simp only [graphIntegral_def]
      exact Finset.sum_eq_zero fun x _ ↦ by
        have hx0 : u x = 0 := DFunLike.congr_fun huH0 x
        simp [hx0]
    linarith [h1]

/-- Rayleigh quotient lower bound for Dirichlet boundary conditions: if $u = 0$ on
$\partial \Omega$, then
$\lambda_1 \int_\Omega u^2\,d\mu \le \int_\Omega u (-\Delta_\Omega u)\,d\mu$. -/
theorem dirichlet_rayleigh_quotient_ge {G : SimpleGraph V} {Ω : Finset V} {ω : V → V → ℝ}
    {μ : V → ℝ} (hG : IsWeightedGraph G ω μ) (hpos : 0 < Ω.card) {u : V → ℝ}
    (hbdry : ∀ z ∈ vertexBoundary G Ω, u z = 0) :
    dirichletEigenvalue G Ω ω μ ⟨0, hpos⟩ * graphIntegral μ Ω (fun x ↦ u x ^ 2) ≤
      graphIntegral μ Ω (fun x ↦ u x * (-laplacianOmega G Ω ω μ u x)) := by
  let _ := Classical.decEq V
  let u₀ : V → ℝ := fun x ↦ if x ∈ Ω then u x else 0
  have hu₀_out : ∀ x, x ∉ Ω → u₀ x = 0 := fun x hx ↦ by simp [u₀, hx]
  have hu_agree : ∀ y ∈ subgraphClosure G Ω, u y = u₀ y := fun y hy ↦ by
    rcases (mem_subgraphClosure_iff G Ω y).mp hy with hyΩ | hyB
    · simp [u₀, hyΩ]
    · simp [u₀, ((mem_vertexBoundary_iff G Ω y).mp hyB).1, hbdry y hyB]
  have hlap_eq : graphIntegral μ Ω (fun x ↦ u x * (-laplacianOmega G Ω ω μ u x)) =
      graphIntegral μ Ω (fun x ↦ u₀ x * (-laplacianOmega G Ω ω μ u₀ x)) :=
    graphIntegral_congr fun x hx ↦ by
      rw [laplacianOmega_congr (subset_subgraphClosure G Ω hx) hu_agree]; simp [u₀, hx]
  have hnorm_eq : graphIntegral μ Ω (fun x ↦ u x ^ 2) =
      graphIntegral μ Ω (fun x ↦ u₀ x * u₀ x) :=
    graphIntegral_congr fun x hx ↦ by simp [u₀, hx, sq]
  rw [hlap_eq, hnorm_eq, dirichlet_quadForm_spectral hG hu₀_out, dirichlet_parseval hG u₀ u₀,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hle : dirichletEigenvalue G Ω ω μ ⟨0, hpos⟩ ≤ dirichletEigenvalue G Ω ω μ i :=
    dirichletEigenvalue_mono G Ω ω μ (Nat.zero_le _)
  rw [← sq]
  exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)

private lemma laplacianOmega_sum {ι : Type*} (s : Finset ι) (G : SimpleGraph V) (Ω : Finset V)
    (ω : V → V → ℝ) (μ : V → ℝ) (f : ι → V → ℝ) (x : V) :
    laplacianOmega G Ω ω μ (fun y ↦ ∑ i ∈ s, f i y) x =
      ∑ i ∈ s, laplacianOmega G Ω ω μ (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfn : (fun y ↦ ∑ i ∈ insert a s, f i y) = f a + fun y ↦ ∑ i ∈ s, f i y := by
      ext y; exact Finset.sum_insert ha
    rw [hfn, laplacianOmega_add, ih, Finset.sum_insert ha]

private lemma dirichletEigenvec_zero_abs_eig {G : SimpleGraph V} {Ω : Finset V} {ω : V → V → ℝ}
    {μ : V → ℝ} (hG : IsWeightedGraph G ω μ) (hpos : 0 < Ω.card) :
    let i₀ : Fin Ω.card := ⟨0, hpos⟩
    let ψ := dirichletEigenvec G Ω ω μ i₀
    let φ : V → ℝ := fun z ↦ |ψ z|
    (∀ z ∈ Ω, -laplacianOmega G Ω ω μ φ z = dirichletEigenvalue G Ω ω μ i₀ * φ z) ∧
      ∀ z ∈ subgraphClosure G Ω,
        gradFormOmega G Ω ω μ φ φ z = gradFormOmega G Ω ω μ ψ ψ z := by
  let _ := Classical.decEq V
  intro i₀ ψ φ
  let lam₁ := dirichletEigenvalue G Ω ω μ i₀
  have hψ_out : ∀ z, z ∉ Ω → ψ z = 0 := fun z hz ↦ dirichletEigenvec_zero_outside G Ω ω μ i₀ hz
  have hφ_out : ∀ z, z ∉ Ω → φ z = 0 := fun z hz ↦ by simp [φ, hψ_out z hz]
  have hψ_norm : graphIntegral μ Ω (fun z ↦ ψ z * ψ z) = 1 := by
    have h := dirichletEigenvec_orthonormal hG i₀ i₀; simpa using h
  have hφ_norm : graphIntegral μ Ω (fun z ↦ φ z * φ z) = 1 := by
    rw [← hψ_norm]; exact graphIntegral_congr fun z _ ↦ by simp [φ, abs_mul_abs_self]
  have hgrad_le : ∀ z : V, gradFormOmega G Ω ω μ φ φ z ≤ gradFormOmega G Ω ω μ ψ ψ z := fun z ↦ by
    rw [gradFormOmega_def, gradFormOmega_def]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ ↦ ?_) (by positivity [hG.mu_pos z])
    rw [show (if z ∈ Ω ∨ y ∈ Ω then ω z y else 0) * (φ y - φ z) * (φ y - φ z) =
        (if z ∈ Ω ∨ y ∈ Ω then ω z y else 0) * (φ y - φ z) ^ 2 by ring,
      show (if z ∈ Ω ∨ y ∈ Ω then ω z y else 0) * (ψ y - ψ z) * (ψ y - ψ z) =
        (if z ∈ Ω ∨ y ∈ Ω then ω z y else 0) * (ψ y - ψ z) ^ 2 by ring]
    exact mul_le_mul_of_nonneg_left (sq_le_sq.mpr (abs_abs_sub_abs_le_abs_sub (ψ y) (ψ z)))
      (by split_ifs <;> [exact hG.nonneg z y; exact le_rfl])
  have henergy_ψ : graphIntegral μ (subgraphClosure G Ω) (gradFormOmega G Ω ω μ ψ ψ) = lam₁ := by
    rw [dirichlet_energy_eq hG hψ_out]
    calc graphIntegral μ Ω (fun z ↦ ψ z * (-laplacianOmega G Ω ω μ ψ z))
        = graphIntegral μ Ω (fun z ↦ lam₁ * (ψ z * ψ z)) :=
          graphIntegral_congr fun z hz ↦ by rw [laplacianOmega_dirichletEigenvec hG i₀ hz]; ring
      _ = lam₁ := by
          have hs : (fun z ↦ lam₁ * (ψ z * ψ z)) = lam₁ • (fun z ↦ ψ z * ψ z) := rfl
          rw [hs, graphIntegral_smul, hψ_norm, mul_one]
  let c : Fin Ω.card → ℝ := fun i ↦ graphIntegral μ Ω (fun z ↦ φ z * dirichletEigenvec G Ω ω μ i z)
  have hc_sq : ∑ i : Fin Ω.card, c i ^ 2 = 1 := by
    have hp := dirichlet_parseval (Ω := Ω) hG φ φ; rw [hφ_norm] at hp; simpa [c, sq] using hp.symm
  have hspec_φ : graphIntegral μ (subgraphClosure G Ω) (gradFormOmega G Ω ω μ φ φ) =
      ∑ i : Fin Ω.card, dirichletEigenvalue G Ω ω μ i * c i ^ 2 := by
    rw [dirichlet_energy_eq hG hφ_out, dirichlet_quadForm_spectral hG hφ_out]
  have henergy_φ_eq : graphIntegral μ (subgraphClosure G Ω) (gradFormOmega G Ω ω μ φ φ) =
      graphIntegral μ (subgraphClosure G Ω) (gradFormOmega G Ω ω μ ψ ψ) := by
    have hle : graphIntegral μ (subgraphClosure G Ω) (gradFormOmega G Ω ω μ φ φ) ≤
        graphIntegral μ (subgraphClosure G Ω) (gradFormOmega G Ω ω μ ψ ψ) :=
      Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left (hgrad_le z) (hG.mu_pos z).le
    have hge : lam₁ ≤ graphIntegral μ (subgraphClosure G Ω) (gradFormOmega G Ω ω μ φ φ) := by
      rw [hspec_φ]
      calc lam₁ = ∑ i : Fin Ω.card, lam₁ * c i ^ 2 := by rw [← Finset.mul_sum, hc_sq, mul_one]
        _ ≤ ∑ i : Fin Ω.card, dirichletEigenvalue G Ω ω μ i * c i ^ 2 :=
            Finset.sum_le_sum fun i _ ↦
              mul_le_mul_of_nonneg_right (dirichletEigenvalue_mono G Ω ω μ (Nat.zero_le _))
                (sq_nonneg _)
    linarith [henergy_ψ]
  have hcoeff_eq : ∀ i : Fin Ω.card, c i * dirichletEigenvalue G Ω ω μ i = c i * lam₁ := by
    have hdiff : ∑ i : Fin Ω.card, (dirichletEigenvalue G Ω ω μ i - lam₁) * c i ^ 2 = 0 := by
      have hsub : ∑ i : Fin Ω.card, (dirichletEigenvalue G Ω ω μ i - lam₁) * c i ^ 2 =
          (∑ i : Fin Ω.card, dirichletEigenvalue G Ω ω μ i * c i ^ 2) -
            lam₁ * ∑ i : Fin Ω.card, c i ^ 2 := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hsub, ← hspec_φ, hc_sq, mul_one, henergy_φ_eq, henergy_ψ, sub_self]
    rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      mul_nonneg (sub_nonneg.mpr (dirichletEigenvalue_mono G Ω ω μ (Nat.zero_le _)))
        (sq_nonneg _)] at hdiff
    intro i; rcases mul_eq_zero.mp (hdiff i (Finset.mem_univ i)) with hlam | hci
    · rw [sub_eq_zero.mp hlam]
    · rw [sq_eq_zero_iff.mp hci, zero_mul, zero_mul]
  refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · let g : V → ℝ := fun y ↦ ∑ i : Fin Ω.card, c i * dirichletEigenvec G Ω ω μ i y
    have hagree : ∀ y ∈ subgraphClosure G Ω, φ y = g y := fun y hy ↦ by
      rcases (mem_subgraphClosure_iff G Ω y).mp hy with hyΩ | hyB
      · exact dirichlet_spectral_expansion hG φ hyΩ
      · have hyΩ : y ∉ Ω := ((mem_vertexBoundary_iff G Ω y).mp hyB).1
        rw [hφ_out y hyΩ]
        exact (Finset.sum_eq_zero fun i _ ↦ by
          rw [dirichletEigenvec_zero_outside G Ω ω μ i hyΩ, mul_zero]).symm
    rw [laplacianOmega_congr (subset_subgraphClosure G Ω hz) hagree]
    have hsum_fn : g = fun y ↦ ∑ i : Fin Ω.card, (c i • dirichletEigenvec G Ω ω μ i) y := by
      ext y; simp [g, smul_eq_mul]
    rw [hsum_fn, laplacianOmega_sum, ← Finset.sum_neg_distrib]
    calc ∑ i : Fin Ω.card, -laplacianOmega G Ω ω μ (c i • dirichletEigenvec G Ω ω μ i) z
        = ∑ i : Fin Ω.card, c i * -laplacianOmega G Ω ω μ (dirichletEigenvec G Ω ω μ i) z :=
          Finset.sum_congr rfl fun i _ ↦ by rw [laplacianOmega_smul]; ring
      _ = ∑ i : Fin Ω.card, (c i * dirichletEigenvalue G Ω ω μ i) *
            dirichletEigenvec G Ω ω μ i z :=
          Finset.sum_congr rfl fun i _ ↦ by rw [laplacianOmega_dirichletEigenvec hG i hz]; ring
      _ = ∑ i : Fin Ω.card, (c i * lam₁) * dirichletEigenvec G Ω ω μ i z :=
          Finset.sum_congr rfl fun i _ ↦ by rw [hcoeff_eq i]
      _ = lam₁ * g z := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = lam₁ * φ z := by rw [← hagree z (subset_subgraphClosure G Ω hz)]
  · have hdiff0 : graphIntegral μ (subgraphClosure G Ω)
        (fun w ↦ gradFormOmega G Ω ω μ ψ ψ w - gradFormOmega G Ω ω μ φ φ w) = 0 := by
      rw [show (fun w ↦ gradFormOmega G Ω ω μ ψ ψ w - gradFormOmega G Ω ω μ φ φ w) =
        gradFormOmega G Ω ω μ ψ ψ - gradFormOmega G Ω ω μ φ φ from rfl,
        graphIntegral_sub, henergy_φ_eq, sub_self]
    have h0 := (graphIntegral_eq_zero_iff (fun w _ ↦ hG.mu_pos w)
      fun w _ ↦ sub_nonneg.mpr (hgrad_le w)).mp hdiff0
    exact (sub_eq_zero.mp (h0 z hz)).symm

/-- Positivity of the principal Dirichlet eigenfunction $\phi_1$: for all $x \in \Omega$,
$\phi_1(x) > 0$. -/
theorem dirichletEigenvec_zero_pos {G : SimpleGraph V} {Ω : Finset V} {ω : V → V → ℝ}
    {μ : V → ℝ} (hG : IsWeightedGraph G ω μ) (hΩ : IsSubgraphDomain G Ω)
    (hpos : 0 < Ω.card) {x : V} (hx : x ∈ Ω) :
    0 < dirichletEigenvec G Ω ω μ ⟨0, hpos⟩ x := by
  let _ := Classical.decEq V
  let i₀ : Fin Ω.card := ⟨0, hpos⟩
  let ψ := dirichletEigenvec G Ω ω μ i₀
  let φ : V → ℝ := fun z ↦ |ψ z|
  obtain ⟨hφ_eig, hgrad_eq⟩ := dirichletEigenvec_zero_abs_eig hG hpos
  have hφ_norm : graphIntegral μ Ω (fun z ↦ φ z * φ z) = 1 := by
    have h : graphIntegral μ Ω (fun z ↦ ψ z * ψ z) = 1 := by
      simpa [ψ] using dirichletEigenvec_orthonormal hG i₀ i₀
    rw [← h]; exact graphIntegral_congr fun z _ ↦ by simp [φ, abs_mul_abs_self]
  have hφ_pos : ∀ z ∈ Ω, 0 < φ z := fun z hz ↦ by
    by_contra hz0
    have hφz0 : φ z = 0 := le_antisymm (not_lt.mp hz0) (abs_nonneg _)
    have hwalk_zero : ∀ {a b : {p : V // p ∈ Ω}},
        (G.induce (Ω : Set V)).Walk a b → φ a.1 = 0 → φ b.1 = 0 := by
      intro a b w; induction w with
      | nil => exact id
      | @cons a c b hstep _ ih =>
        intro ha0
        have hmin : ∀ y ∈ subgraphClosure G Ω, φ a.1 ≤ φ y := fun y _ ↦ by
          rw [ha0]; exact abs_nonneg _
        have hlap : laplacianOmega G Ω ω μ φ a.1 ≤ 0 := by
          have h1 : -laplacianOmega G Ω ω μ φ a.1 = dirichletEigenvalue G Ω ω μ i₀ * φ a.1 :=
            hφ_eig a.1 a.2
          rw [ha0, mul_zero] at h1; linarith
        exact ih ((eq_of_adj_of_laplacianOmega_le_zero_of_isMin hG hmin hlap
          (subset_subgraphClosure G Ω c.2) hstep).trans ha0)
    have hzero_all : ∀ y ∈ Ω, φ y = 0 := fun y hy ↦ by
      obtain ⟨w⟩ := hΩ.connected.preconnected ⟨z, hz⟩ ⟨y, hy⟩; exact hwalk_zero w hφz0
    have hnorm0 : graphIntegral μ Ω (fun y ↦ φ y * φ y) = 0 := by
      rw [graphIntegral_def]
      exact Finset.sum_eq_zero fun y hy ↦ by rw [hzero_all y hy, mul_zero, mul_zero]
    linarith [hφ_norm]
  have hsame_sign : ∀ {a b : {p : V // p ∈ Ω}},
      (G.induce (Ω : Set V)).Adj a b → (0 < ψ a.1 ↔ 0 < ψ b.1) := by
    intro a b hadj
    have hga := hgrad_eq a.1 (subset_subgraphClosure G Ω a.2)
    have hsum0 : ∑ y ∈ subgraphClosure G Ω,
        ((if a.1 ∈ Ω ∨ y ∈ Ω then ω a.1 y else 0) * (ψ y - ψ a.1) ^ 2 -
         (if a.1 ∈ Ω ∨ y ∈ Ω then ω a.1 y else 0) * (φ y - φ a.1) ^ 2) = 0 := by
      rw [gradFormOmega_def, gradFormOmega_def] at hga
      have hmul := mul_left_cancel₀ (by positivity [hG.mu_pos a.1] : (1 / (2 * μ a.1)) ≠ 0) hga
      rw [Finset.sum_sub_distrib]
      have hrew : ∀ f : V → ℝ,
          ∑ y ∈ subgraphClosure G Ω, (if a.1 ∈ Ω ∨ y ∈ Ω then ω a.1 y else 0) *
            (f y - f a.1) ^ 2 =
          ∑ y ∈ subgraphClosure G Ω, (if a.1 ∈ Ω ∨ y ∈ Ω then ω a.1 y else 0) *
            (f y - f a.1) * (f y - f a.1) := fun f ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hrew ψ, hrew φ, ← hmul, sub_self]
    rw [Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ sub_nonneg.mpr (by
      refine mul_le_mul_of_nonneg_left (sq_le_sq.mpr (abs_abs_sub_abs_le_abs_sub (ψ y) (ψ a.1))) ?_
      split_ifs <;> [exact hG.nonneg a.1 y; exact le_rfl])] at hsum0
    have hb0 := hsum0 b.1 (subset_subgraphClosure G Ω b.2)
    simp only [a.2, true_or, ↓reduceIte] at hb0
    have hmul_eq : ω a.1 b.1 * ((ψ b.1 - ψ a.1) ^ 2 - (φ b.1 - φ a.1) ^ 2) = 0 := by linarith
    have hsq_eq : (ψ b.1 - ψ a.1) ^ 2 = (φ b.1 - φ a.1) ^ 2 :=
      sub_eq_zero.mp ((mul_eq_zero.mp hmul_eq).resolve_left (hG.pos_of_adj hadj).ne')
    have habs_eq : |ψ b.1| * |ψ a.1| = ψ b.1 * ψ a.1 := by
      have h1 : ψ b.1 ^ 2 - 2 * (ψ b.1 * ψ a.1) + ψ a.1 ^ 2 =
          |ψ b.1| ^ 2 - 2 * (|ψ b.1| * |ψ a.1|) + |ψ a.1| ^ 2 := by
        dsimp [φ] at hsq_eq; linarith
      rw [sq_abs, sq_abs] at h1; linarith
    have hmul_pos : 0 < ψ b.1 * ψ a.1 := by
      rw [← habs_eq]; exact mul_pos (hφ_pos b.1 b.2) (hφ_pos a.1 a.2)
    rcases mul_pos_iff.mp hmul_pos with ⟨hb, ha⟩ | ⟨hb, ha⟩
    · exact ⟨fun _ ↦ hb, fun _ ↦ ha⟩
    · exact ⟨fun h ↦ absurd h ha.not_gt, fun h ↦ absurd h hb.not_gt⟩
  have hwalk_sign : ∀ {a b : {p : V // p ∈ Ω}},
      (G.induce (Ω : Set V)).Walk a b → (0 < ψ a.1 ↔ 0 < ψ b.1) := by
    intro a b w; induction w with
    | nil => rfl | @cons a c b hstep _ ih => exact (hsame_sign hstep).trans ih
  have hconst_pos : ∀ y ∈ Ω, 0 < ψ x ↔ 0 < ψ y := fun y hy ↦ by
    obtain ⟨w⟩ := hΩ.connected.preconnected ⟨x, hx⟩ ⟨y, hy⟩; exact hwalk_sign w
  have hsum_sign : 0 ≤ ∑ y ∈ Ω, μ y * ψ y := by
    let raw := dirichletRaw G Ω ω μ i₀
    have hψ_raw : ψ = fun z ↦ dirichletSign G Ω ω μ i₀ * raw z := by
      ext z; exact dirichletEigenvec_eq_sign_mul_raw G Ω ω μ i₀ z
    rw [hψ_raw]; simp only [dirichletSign, i₀, true_and]
    split_ifs with hlt
    · simp_rw [← mul_assoc, mul_comm (μ _ : ℝ) (-1), mul_assoc, ← Finset.mul_sum]; linarith
    · simp_rw [one_mul]; exact not_lt.mp hlt
  by_contra hneg
  have hψx_neg : ψ x < 0 := lt_of_le_of_ne (not_lt.mp hneg) fun h0 ↦
    (hφ_pos x hx).ne' (by simp [φ, h0])
  have hsum_neg : ∑ y ∈ Ω, μ y * ψ y < 0 :=
    Finset.sum_neg' (fun y hy ↦ (mul_neg_of_pos_of_neg (hG.mu_pos y)
      (lt_of_le_of_ne (not_lt.mp fun hp ↦ hψx_neg.not_gt ((hconst_pos y hy).mpr hp))
        fun h0 ↦ (hφ_pos y hy).ne' (by simp [φ, h0]))).le)
      ⟨x, hx, mul_neg_of_pos_of_neg (hG.mu_pos x) hψx_neg⟩
  linarith

/-- Dirichlet spectral theorem: existence of ascending $\mu$-orthonormal eigenpairs
$(\lambda_i, \phi_i)_{i=1}^n$ of $-\Delta_\Omega$ on a subgraph domain with $\lambda_1 > 0$
and $\phi_1 > 0$ on $\Omega$. -/
theorem prop_dirichlet_eigenpairs {G : SimpleGraph V} {Ω : Finset V} {ω : V → V → ℝ}
    {μ : V → ℝ} (hG : IsWeightedGraph G ω μ) (hΩ : IsSubgraphDomain G Ω) :
    ∃ (ev : Fin Ω.card → ℝ) (ef : Fin Ω.card → V → ℝ),
      (∀ i x, x ∈ Ω → -laplacianOmega G Ω ω μ (ef i) x = ev i * ef i x) ∧
      (∀ i z, z ∈ vertexBoundary G Ω → ef i z = 0) ∧
      (∀ i, 0 < ev i) ∧
      Monotone ev ∧
      (∀ i j, i ≠ j → ∑ x ∈ Ω, ef i x * ef j x * μ x = 0) ∧
      (∀ i, ∑ x ∈ Ω, |ef i x| ^ 2 * μ x = 1) ∧
      (∀ (hpos : 0 < Ω.card) (x : V), x ∈ Ω → 0 < ef ⟨0, hpos⟩ x) := by
  refine ⟨dirichletEigenvalue G Ω ω μ, dirichletEigenvec G Ω ω μ,
    fun i _ hx ↦ laplacianOmega_dirichletEigenvec hG i hx,
    fun i _ hz ↦ dirichletEigenvec_boundary_zero G Ω ω μ i hz,
    dirichletEigenvalue_pos hG hΩ,
    dirichletEigenvalue_mono G Ω ω μ,
    fun i j hij ↦ ?_,
    fun i ↦ ?_,
    fun hpos _ hx ↦ dirichletEigenvec_zero_pos hG hΩ hpos hx⟩
  · have horth := dirichletEigenvec_orthonormal hG i j
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hij), graphIntegral_def] at horth
    simpa [mul_comm, mul_left_comm, mul_assoc] using horth
  · have hnorm := dirichletEigenvec_orthonormal hG i i
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), graphIntegral_def] at hnorm
    simpa [sq_abs, pow_two, mul_comm, mul_left_comm, mul_assoc] using hnorm

end DirichletEigenpairs

/-! ### 3. Neumann Eigenpairs of $-\Delta_\Omega$ -/

section NeumannEigenpairs

variable {V : Type*} [Fintype V]

/-- The $i$-th ascending Neumann eigenvalue $K_{i+1}$ of $-\Delta_\Omega$, defined via the
Kron-reduced graph `(neumannSupportGraph G Ω, neumannWeight G Ω ω, μ)`. -/
noncomputable def neumannEigenvalue (G : SimpleGraph V) (Ω : Finset V)
    (ω : V → V → ℝ) (μ : V → ℝ) (i : Fin Ω.card) : ℝ :=
  wholeEigenvalue (fun a b : {p : V // p ∈ Ω} ↦ neumannWeight G Ω ω a.1 b.1)
    (fun a : {p : V // p ∈ Ω} ↦ μ a.1) (i.cast (Fintype.card_coe Ω).symm)

/-- Definitional unfolding of `neumannEigenvalue`. -/
lemma neumannEigenvalue_def (G : SimpleGraph V) (Ω : Finset V) (ω : V → V → ℝ) (μ : V → ℝ)
    (i : Fin Ω.card) :
    neumannEigenvalue G Ω ω μ i =
      wholeEigenvalue (fun a b : {p : V // p ∈ Ω} ↦ neumannWeight G Ω ω a.1 b.1)
        (fun a : {p : V // p ∈ Ω} ↦ μ a.1) (i.cast (Fintype.card_coe Ω).symm) := rfl

/-- The $i$-th $\mu$-orthonormal Neumann eigenfunction $\Phi_{i+1} : V \to \mathbb{R}$ of
$-\Delta_\Omega$, extended to $\partial \Omega$ via `neumannLift` with zero normal derivative. -/
noncomputable def neumannEigenvec (G : SimpleGraph V) (Ω : Finset V)
    (ω : V → V → ℝ) (μ : V → ℝ) (i : Fin Ω.card) (x : V) : ℝ := by
  classical
  let v : V → ℝ := fun y ↦
    if hy : y ∈ Ω then
      wholeEigenvec (fun a b : {p : V // p ∈ Ω} ↦ neumannWeight G Ω ω a.1 b.1)
        (fun a : {p : V // p ∈ Ω} ↦ μ a.1) (i.cast (Fintype.card_coe Ω).symm) ⟨y, hy⟩
    else 0
  exact neumannLift G Ω ω μ v 0 x

/-- Definitional unfolding of `neumannEigenvec`. -/
lemma neumannEigenvec_def (G : SimpleGraph V) (Ω : Finset V) (ω : V → V → ℝ) (μ : V → ℝ)
    (i : Fin Ω.card) (x : V) :
    neumannEigenvec G Ω ω μ i x = (by
      classical
      exact neumannLift G Ω ω μ (fun y ↦
        if hy : y ∈ Ω then
          wholeEigenvec (fun a b : {p : V // p ∈ Ω} ↦ neumannWeight G Ω ω a.1 b.1)
            (fun a : {p : V // p ∈ Ω} ↦ μ a.1) (i.cast (Fintype.card_coe Ω).symm) ⟨y, hy⟩
        else 0) 0 x) := rfl

lemma neumannEigenvec_of_mem (G : SimpleGraph V) (Ω : Finset V) (ω : V → V → ℝ) (μ : V → ℝ)
    (i : Fin Ω.card) {x : V} (hx : x ∈ Ω) :
    neumannEigenvec G Ω ω μ i x =
      wholeEigenvec (fun a b : {p : V // p ∈ Ω} ↦ neumannWeight G Ω ω a.1 b.1)
        (fun a : {p : V // p ∈ Ω} ↦ μ a.1) (i.cast (Fintype.card_coe Ω).symm) ⟨x, hx⟩ := by
  classical
  rw [neumannEigenvec_def, neumannLift_of_mem _ _ hx]; simp [hx]

/-- The Neumann eigenvalues $K_1 \le K_2 \le \dots \le K_n$ are monotone. -/
theorem neumannEigenvalue_mono (G : SimpleGraph V) (Ω : Finset V) (ω : V → V → ℝ) (μ : V → ℝ) :
    Monotone (neumannEigenvalue G Ω ω μ) := fun _ _ hij ↦
  wholeEigenvalue_mono _ _ ((Fin.cast_le_cast _).mpr hij)

/-- Every Neumann eigenvalue $K_i$ is nonnegative. -/
theorem neumannEigenvalue_nonneg {G : SimpleGraph V} {Ω : Finset V} {ω : V → V → ℝ} {μ : V → ℝ}
    (hG : IsWeightedGraph G ω μ) (hΩ : IsSubgraphDomain G Ω) (i : Fin Ω.card) :
    0 ≤ neumannEigenvalue G Ω ω μ i :=
  wholeEigenvalue_nonneg (isWeightedGraph_neumannSupportGraph hG hΩ) _

/-- On a subgraph domain, the smallest Neumann eigenvalue $K_1$ equals `0`. -/
theorem neumannEigenvalue_zero_eq {G : SimpleGraph V} {Ω : Finset V} {ω : V → V → ℝ} {μ : V → ℝ}
    (hG : IsWeightedGraph G ω μ) (hΩ : IsSubgraphDomain G Ω) (hpos : 0 < Ω.card) :
    neumannEigenvalue G Ω ω μ ⟨0, hpos⟩ = 0 := by
  have _ : Nonempty {p : V // p ∈ Ω} := hΩ.connected.nonempty
  have hpos' : 0 < Fintype.card {p : V // p ∈ Ω} := (Fintype.card_coe Ω).symm ▸ hpos
  simpa [neumannEigenvalue_def] using
    wholeEigenvalue_zero_eq (isWeightedGraph_neumannSupportGraph hG hΩ) hpos'

/-- When $|\Omega| > 1$, the second Neumann eigenvalue $K_2$ is strictly positive. -/
theorem neumannEigenvalue_one_pos {G : SimpleGraph V} {Ω : Finset V} {ω : V → V → ℝ} {μ : V → ℝ}
    (h1 : 1 < Ω.card) (hG : IsWeightedGraph G ω μ) (hΩ : IsSubgraphDomain G Ω) :
    0 < neumannEigenvalue G Ω ω μ ⟨1, h1⟩ := by
  have h1' : 1 < Fintype.card {p : V // p ∈ Ω} := (Fintype.card_coe Ω).symm ▸ h1
  simpa [neumannEigenvalue_def] using
    wholeEigenvalue_one_pos h1' (isWeightedGraph_neumannSupportGraph hG hΩ)

/-- Every Neumann eigenfunction has zero outward normal derivative on $\partial \Omega$. -/
theorem normalDeriv_neumannEigenvec {G : SimpleGraph V} {Ω : Finset V} {ω : V → V → ℝ} {μ : V → ℝ}
    (hG : IsWeightedGraph G ω μ) (i : Fin Ω.card) {z : V} (hz : z ∈ vertexBoundary G Ω) :
    normalDeriv Ω ω μ (neumannEigenvec G Ω ω μ i) z = 0 := by
  classical
  have hfn : neumannEigenvec G Ω ω μ i = neumannLift G Ω ω μ (fun y ↦
      if hy : y ∈ Ω then
        wholeEigenvec (fun a b : {p : V // p ∈ Ω} ↦ neumannWeight G Ω ω a.1 b.1)
          (fun a : {p : V // p ∈ Ω} ↦ μ a.1) (i.cast (Fintype.card_coe Ω).symm) ⟨y, hy⟩
      else 0) 0 := by ext x; exact neumannEigenvec_def G Ω ω μ i x
  rw [hfn]
  exact normalDeriv_neumannLift hG Ω _ 0 hz

/-- Every Neumann eigenfunction $\Phi_i$ solves $-\Delta_\Omega \Phi_i = K_i \Phi_i$ on $\Omega$. -/
theorem laplacianOmega_neumannEigenvec {G : SimpleGraph V} {Ω : Finset V} {ω : V → V → ℝ}
    {μ : V → ℝ} (hG : IsWeightedGraph G ω μ) (hΩ : IsSubgraphDomain G Ω) (i : Fin Ω.card)
    {x : V} (hx : x ∈ Ω) :
    -laplacianOmega G Ω ω μ (neumannEigenvec G Ω ω μ i) x =
      neumannEigenvalue G Ω ω μ i * neumannEigenvec G Ω ω μ i x := by
  classical
  have hfn_lift : neumannEigenvec G Ω ω μ i = neumannLift G Ω ω μ (fun y ↦
      if hy : y ∈ Ω then
        wholeEigenvec (fun a b : {p : V // p ∈ Ω} ↦ neumannWeight G Ω ω a.1 b.1)
          (fun a : {p : V // p ∈ Ω} ↦ μ a.1) (i.cast (Fintype.card_coe Ω).symm) ⟨y, hy⟩
      else 0) 0 := by ext y; exact neumannEigenvec_def G Ω ω μ i y
  rw [hfn_lift, laplacianOmega_neumannLift hG Ω _ 0 hx]
  have hsrc : (1 / μ x) * ∑ z ∈ vertexBoundary G Ω,
      ω z x * μ z * (0 : V → ℝ) z / boundaryDeg Ω ω z = 0 := by simp
  have hfun : (fun a : {p : V // p ∈ Ω} ↦
      if ha : a.1 ∈ Ω then
        wholeEigenvec (fun a b : {p : V // p ∈ Ω} ↦ neumannWeight G Ω ω a.1 b.1)
          (fun a : {p : V // p ∈ Ω} ↦ μ a.1) (i.cast (Fintype.card_coe Ω).symm) ⟨a.1, ha⟩
      else 0) =
      wholeEigenvec (fun a b : {p : V // p ∈ Ω} ↦ neumannWeight G Ω ω a.1 b.1)
        (fun a : {p : V // p ∈ Ω} ↦ μ a.1) (i.cast (Fintype.card_coe Ω).symm) := by
    ext a; simp only [a.2, ↓reduceDIte]
  rw [hsrc, add_zero, hfun, laplacianV_wholeEigenvec (isWeightedGraph_neumannSupportGraph hG hΩ)]
  rw [← hfn_lift, neumannEigenvec_of_mem G Ω ω μ i hx, neumannEigenvalue_def]

/-- Orthonormality of Neumann eigenfunctions on $\Omega$:
$\int_\Omega \Phi_i \Phi_j \, d\mu = \delta_{ij}$. -/
theorem neumannEigenvec_orthonormal {G : SimpleGraph V} {Ω : Finset V} {ω : V → V → ℝ} {μ : V → ℝ}
    (hG : IsWeightedGraph G ω μ) (hΩ : IsSubgraphDomain G Ω) (i j : Fin Ω.card) :
    graphIntegral μ Ω (fun x ↦ neumannEigenvec G Ω ω μ i x * neumannEigenvec G Ω ω μ j x) =
      if i = j then 1 else 0 := by
  rw [graphIntegral_def, ← Finset.sum_coe_sort Ω]
  have hcongr : ∑ a : {p : V // p ∈ Ω},
        μ a.1 * (neumannEigenvec G Ω ω μ i a.1 * neumannEigenvec G Ω ω μ j a.1) =
      graphIntegral (fun a : {p : V // p ∈ Ω} ↦ μ a.1) Finset.univ (fun a ↦
        wholeEigenvec (fun p q : {p : V // p ∈ Ω} ↦ neumannWeight G Ω ω p.1 q.1)
          (fun p : {p : V // p ∈ Ω} ↦ μ p.1) (i.cast (Fintype.card_coe Ω).symm) a *
        wholeEigenvec (fun p q : {p : V // p ∈ Ω} ↦ neumannWeight G Ω ω p.1 q.1)
          (fun p : {p : V // p ∈ Ω} ↦ μ p.1) (j.cast (Fintype.card_coe Ω).symm) a) := by
    rw [graphIntegral_def]
    exact Finset.sum_congr rfl fun a _ ↦ by
      rw [neumannEigenvec_of_mem G Ω ω μ i a.2, neumannEigenvec_of_mem G Ω ω μ j a.2]
  rw [hcongr, wholeEigenvec_orthonormal (isWeightedGraph_neumannSupportGraph hG hΩ)]
  simp [Fin.ext_iff]

/-- Spectral expansion of any function $u : V \to \mathbb{R}$ on $\Omega$ in the Neumann
eigenbasis. -/
theorem neumann_spectral_expansion {G : SimpleGraph V} {Ω : Finset V} {ω : V → V → ℝ} {μ : V → ℝ}
    (hG : IsWeightedGraph G ω μ) (hΩ : IsSubgraphDomain G Ω) (u : V → ℝ) {x : V} (hx : x ∈ Ω) :
    u x = ∑ i : Fin Ω.card,
      graphIntegral μ Ω (fun y ↦ u y * neumannEigenvec G Ω ω μ i y) *
        neumannEigenvec G Ω ω μ i x := by
  have hexp := whole_spectral_expansion (isWeightedGraph_neumannSupportGraph hG hΩ)
    (fun a : {p : V // p ∈ Ω} ↦ u a.1) ⟨x, hx⟩
  let eCast : Fin Ω.card ≃ Fin (Fintype.card {p : V // p ∈ Ω}) :=
    (Fin.castOrderIso (Fintype.card_coe Ω).symm).toEquiv
  rw [hexp, ← Equiv.sum_comp eCast]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [neumannEigenvec_of_mem G Ω ω μ i hx, graphIntegral_def, graphIntegral_def,
    ← Finset.sum_coe_sort Ω]
  congr 1
  exact Finset.sum_congr rfl fun a _ ↦ by rw [neumannEigenvec_of_mem G Ω ω μ i a.2]; rfl

/-- Parseval identity on $\Omega$ for the Neumann eigenbasis. -/
theorem neumann_parseval {G : SimpleGraph V} {Ω : Finset V} {ω : V → V → ℝ} {μ : V → ℝ}
    (hG : IsWeightedGraph G ω μ) (hΩ : IsSubgraphDomain G Ω) (u v : V → ℝ) :
    graphIntegral μ Ω (fun x ↦ u x * v x) =
      ∑ i : Fin Ω.card,
        graphIntegral μ Ω (fun x ↦ u x * neumannEigenvec G Ω ω μ i x) *
          graphIntegral μ Ω (fun x ↦ v x * neumannEigenvec G Ω ω μ i x) :=
  graphIntegral_parseval_of_expansion Ω μ (neumannEigenvec G Ω ω μ) u v
    fun _ hx ↦ neumann_spectral_expansion hG hΩ u hx

/-- Completeness (resolution of the identity) on $\Omega$ for the Neumann eigenbasis. -/
theorem neumann_eigenvec_completeness {G : SimpleGraph V} {Ω : Finset V} {ω : V → V → ℝ}
    {μ : V → ℝ} (hG : IsWeightedGraph G ω μ) (hΩ : IsSubgraphDomain G Ω)
    {x y : V} (hx : x ∈ Ω) (hy : y ∈ Ω) :
    ∑ i : Fin Ω.card,
        neumannEigenvec G Ω ω μ i x * neumannEigenvec G Ω ω μ i y * μ y =
      by classical exact if x = y then 1 else 0 := by
  let _ := Classical.decEq V
  have hcomp := whole_eigenvec_completeness (isWeightedGraph_neumannSupportGraph hG hΩ)
    ⟨x, hx⟩ ⟨y, hy⟩
  let eCast : Fin Ω.card ≃ Fin (Fintype.card {p : V // p ∈ Ω}) :=
    (Fin.castOrderIso (Fintype.card_coe Ω).symm).toEquiv
  rw [← Equiv.sum_comp eCast] at hcomp
  convert hcomp using 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [neumannEigenvec_of_mem G Ω ω μ i hx, neumannEigenvec_of_mem G Ω ω μ i hy]; rfl
  · by_cases hxy : x = y <;> simp [hxy, Subtype.ext_iff]

/-- Neumann spectral theorem: existence of ascending $\mu$-orthonormal eigenpairs
$(K_i, \Phi_i)_{i=1}^n$ of $-\Delta_\Omega$ with $K_1 = 0$, $K_2 > 0$ (when $|\Omega| > 1$),
and $\frac{\partial \Phi_i}{\partial_\Omega n} = 0$ on $\partial \Omega$. -/
theorem prop_neumann_eigenpairs {G : SimpleGraph V} {Ω : Finset V} {ω : V → V → ℝ} {μ : V → ℝ}
    (hG : IsWeightedGraph G ω μ) (hΩ : IsSubgraphDomain G Ω) :
    ∃ (ev : Fin Ω.card → ℝ) (ef : Fin Ω.card → V → ℝ),
      (∀ i x, x ∈ Ω → -laplacianOmega G Ω ω μ (ef i) x = ev i * ef i x) ∧
      (∀ i z, z ∈ vertexBoundary G Ω → normalDeriv Ω ω μ (ef i) z = 0) ∧
      (∀ (hpos : 0 < Ω.card), ev ⟨0, hpos⟩ = 0) ∧
      (∀ (h1 : 1 < Ω.card), 0 < ev ⟨1, h1⟩) ∧
      Monotone ev ∧
      (∀ i j, i ≠ j → ∑ x ∈ Ω, ef i x * ef j x * μ x = 0) ∧
      (∀ i, ∑ x ∈ Ω, |ef i x| ^ 2 * μ x = 1) := by
  refine ⟨neumannEigenvalue G Ω ω μ, neumannEigenvec G Ω ω μ,
    fun i _ hx ↦ laplacianOmega_neumannEigenvec hG hΩ i hx,
    fun i _ hz ↦ normalDeriv_neumannEigenvec hG i hz,
    fun hpos ↦ neumannEigenvalue_zero_eq hG hΩ hpos,
    fun h1 ↦ neumannEigenvalue_one_pos h1 hG hΩ,
    neumannEigenvalue_mono G Ω ω μ,
    fun i j hij ↦ ?_,
    fun i ↦ ?_⟩
  · have horth := neumannEigenvec_orthonormal hG hΩ i j
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hij), graphIntegral_def] at horth
    simpa [mul_comm, mul_left_comm, mul_assoc] using horth
  · have hnorm := neumannEigenvec_orthonormal hG hΩ i i
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), graphIntegral_def] at hnorm
    simpa [sq_abs, pow_two, mul_comm, mul_left_comm, mul_assoc] using hnorm

end NeumannEigenpairs

end Papers.arxiv_2208_06637
