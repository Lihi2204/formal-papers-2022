/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Connor Albright, Kimberly P. Hadaway, Ari
   Holcombe Pomerance, Joel Jeffries, Kate J. Lorenzen, Abigail K. Nix, "On the Edge Derivative
   of the Normalized Laplacian with Applications to Kemeny's Constant", arXiv:2211.01495v1,
   https://arxiv.org/abs/2211.01495. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.PencilVariation
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import TauCeti.Analysis.Calculus.ImplicitFunctionTheorem

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Smooth Simple Eigenpair Branches and Lancaster's Derivative Formula

Formalization of the matrix perturbation foundations from Section 2 of *On the Edge Derivative
of the Normalized Laplacian with Applications to Kemeny's Constant* (`arXiv:2211.01495v1`),
under standard Lean axioms:

1. Existence of an open neighborhood around a real symmetric matrix `M₀` with a simple unit-norm
   eigenpair `(λ₀, v₀)` carrying both real-analytic (`ContDiffOn ℝ (⊤ : ℕ∞ω)`) and infinitely
   differentiable (`ContDiffOn ℝ (⊤ : ℕ∞)`) unit-norm eigenpair branches `(λ(M), v(M))`, proved
   via the implicit function theorem on `(M, (λ, v)) ↦ (M v - λ v, ⟪v, v⟫_ℝ - 1)`.
2. The first-variation derivative identity `λ'(t₀) = ⟪v(t₀), (dM/dt)(t₀) v(t₀)⟫_ℝ` for an
   entrywise differentiable curve `M(t)` of real matrices with `M(t₀)` symmetric and a
   differentiable unit-norm eigenpair `(λ(t), v(t))`.
3. Equivalence between `finrank ℝ (eigenspace M.toEuclideanLin μ) = 1` and uniqueness of the
   sorted eigenvalue index of `hM.eigenvalues₀`, together with a concrete `2 × 2` instantiation
   on `Matrix.diagonal ![1, 2]`.

## Main declarations

- `Papers.arxiv_2211_01495.exists_contDiffOn_eigenpair_of_simple`:
  local real-analytic (`ContDiffOn ℝ (⊤ : ℕ∞ω)`) simple eigenpair branch around a real symmetric
  matrix.
- `Papers.arxiv_2211_01495.exists_contDiffOn_infty_eigenpair_of_simple`:
  local `C^∞` (`ContDiffOn ℝ (⊤ : ℕ∞)`) simple eigenpair branch around a real symmetric matrix.
- `Papers.arxiv_2211_01495.hasDerivAt_simple_eigenvalue`:
  first-variation derivative formula `lam' = ⟪v t₀, M'.toEuclideanLin (v t₀)⟫_ℝ`.
- `Papers.arxiv_2211_01495.finrank_eigenspace_eq_one_iff_simple_eigenvalues₀`:
  equivalence between `finrank ℝ (eigenspace M.toEuclideanLin μ) = 1` and uniqueness of the
  sorted eigenvalue index for a real Hermitian matrix `M`.
- `Papers.arxiv_2211_01495.exists_contDiffOn_infty_eigenpair_diagonal_finTwo`:
  concrete `2 × 2` smooth eigenpair branch around `Matrix.diagonal ![1, 2]`.

## Source correspondence

- `main.tex` (Section 2, lines 248–252): unnumbered theorem of
  Lancaster on smooth simple eigenpair branches (`exists_contDiffOn_infty_eigenpair_of_simple`,
  `exists_contDiffOn_eigenpair_of_simple`, `exists_contDiffOn_infty_eigenpair_diagonal_finTwo`).
- `main.tex` (`\eqref{general_dlambda}`, lines 292–296):
  first-variation derivative formula (`hasDerivAt_simple_eigenvalue`).
- `main.tex` (Section 2, lines 248–299): simple eigenvalue
  multiplicity characterization (`finrank_eigenspace_eq_one_iff_simple_eigenvalues₀`).
-/

public section

noncomputable section

open Filter Topology
open scoped ContDiff InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2211_01495

section Lancaster

variable {V : Type*}

private lemma isHermitian_of_isSymm_aux {M : Matrix V V ℝ} (hM : M.IsSymm) : M.IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact hM

variable [Fintype V] [DecidableEq V]

private def matEntryCLM (i j : V) : Matrix V V ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ M i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

private def vecEntryCLM (j : V) : EuclideanSpace ℝ V →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ x j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

private def eigenpairEqFun (p : Matrix V V ℝ × (ℝ × EuclideanSpace ℝ V)) :
    EuclideanSpace ℝ V × ℝ :=
  (p.1.toEuclideanLin p.2.2 - p.2.1 • p.2.2, ⟪p.2.2, p.2.2⟫_ℝ - 1)

private lemma contDiff_eigenpairEqFun :
    ContDiff ℝ (⊤ : ℕ∞ω) (eigenpairEqFun (V := V)) := by
  let e : (V → ℝ) →L[ℝ] EuclideanSpace ℝ V :=
    (WithLp.linearEquiv 2 ℝ (V → ℝ)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have h1_coord : ∀ i : V, ContDiff ℝ (⊤ : ℕ∞ω)
      (fun p : Matrix V V ℝ × (ℝ × EuclideanSpace ℝ V) ↦
        ∑ j : V, matEntryCLM i j p.1 * vecEntryCLM j p.2.2) := fun i ↦
    ContDiff.sum fun j _ ↦
      ((matEntryCLM i j).contDiff.comp contDiff_fst).mul
        ((vecEntryCLM j).contDiff.comp contDiff_snd.snd)
  have h1 : ContDiff ℝ (⊤ : ℕ∞ω)
      (fun p : Matrix V V ℝ × (ℝ × EuclideanSpace ℝ V) ↦ p.1.toEuclideanLin p.2.2) := by
    have heq : (fun p : Matrix V V ℝ × (ℝ × EuclideanSpace ℝ V) ↦ p.1.toEuclideanLin p.2.2) =
        fun p ↦ e (fun i ↦ ∑ j : V, matEntryCLM i j p.1 * vecEntryCLM j p.2.2) := by
      ext p i
      rfl
    rw [heq]
    exact e.contDiff.comp (contDiff_pi.mpr h1_coord)
  have h2 : ContDiff ℝ (⊤ : ℕ∞ω)
      (fun p : Matrix V V ℝ × (ℝ × EuclideanSpace ℝ V) ↦ p.2.1 • p.2.2) :=
    contDiff_snd.fst.smul contDiff_snd.snd
  have h3 : ContDiff ℝ (⊤ : ℕ∞ω)
      (fun p : Matrix V V ℝ × (ℝ × EuclideanSpace ℝ V) ↦ ⟪p.2.2, p.2.2⟫_ℝ - 1) :=
    (contDiff_snd.snd.inner ℝ contDiff_snd.snd).sub contDiff_const
  exact (h1.sub h2).prodMk h3

private lemma hasFDerivAt_eigenpairEqFun_slice (M₀ : Matrix V V ℝ)
    (lam₀ : ℝ) (v₀ : EuclideanSpace ℝ V) :
    HasFDerivAt (fun q : ℝ × EuclideanSpace ℝ V ↦ eigenpairEqFun (M₀, q))
      ((M₀.toEuclideanLin.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ ℝ _) -
        ((ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ V)).smulRight v₀ +
          lam₀ • ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ V))).prod
        ((2 : ℝ) • ((innerSL ℝ v₀).comp (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ V)))))
      (lam₀, v₀) := by
  have h1 : HasFDerivAt (fun q : ℝ × EuclideanSpace ℝ V ↦ M₀.toEuclideanLin q.2)
      (M₀.toEuclideanLin.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ ℝ _)) (lam₀, v₀) :=
    M₀.toEuclideanLin.toContinuousLinearMap.hasFDerivAt.comp (lam₀, v₀)
      (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ V)).hasFDerivAt
  have h2 : HasFDerivAt (fun q : ℝ × EuclideanSpace ℝ V ↦ q.1 • q.2)
      ((ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ V)).smulRight v₀ +
        lam₀ • ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ V)) (lam₀, v₀) := by
    have hfst := (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ V)).hasFDerivAt (x := (lam₀, v₀))
    have hsnd := (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ V)).hasFDerivAt (x := (lam₀, v₀))
    exact (hfst.smul hsnd).congr_fderiv (by ext <;> simp [add_comm])
  have h3 : HasFDerivAt (fun q : ℝ × EuclideanSpace ℝ V ↦ ⟪q.2, q.2⟫_ℝ - 1)
      ((2 : ℝ) • ((innerSL ℝ v₀).comp (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ V))))
      (lam₀, v₀) := by
    have hsnd := (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ V)).hasFDerivAt (x := (lam₀, v₀))
    have hsub := (hsnd.inner ℝ hsnd).sub_const (1 : ℝ)
    exact hsub.congr_fderiv (by
      apply ContinuousLinearMap.ext
      rintro ⟨dl, dv⟩
      simp [two_smul, real_inner_comm])
  exact (h1.sub h2).prodMk h3

private lemma isInvertible_slice_fderiv {M₀ : Matrix V V ℝ} (hM₀ : M₀.IsSymm)
    {lam₀ : ℝ} {v₀ : EuclideanSpace ℝ V}
    (heig₀ : M₀.toEuclideanLin v₀ = lam₀ • v₀) (hnorm₀ : ‖v₀‖ = 1)
    (hsimple : Module.finrank ℝ (Module.End.eigenspace M₀.toEuclideanLin lam₀) = 1) :
    (fderiv ℝ (eigenpairEqFun (V := V)) (M₀, (lam₀, v₀)) ∘L
      ContinuousLinearMap.inr ℝ (Matrix V V ℝ) (ℝ × EuclideanSpace ℝ V)).IsInvertible := by
  have hf_at : DifferentiableAt ℝ (eigenpairEqFun (V := V)) (M₀, (lam₀, v₀)) :=
    (contDiff_eigenpairEqFun.differentiable (by simp)).differentiableAt
  have hslice_deriv : HasFDerivAt (fun q : ℝ × EuclideanSpace ℝ V ↦ eigenpairEqFun (M₀, q))
      (fderiv ℝ (eigenpairEqFun (V := V)) (M₀, (lam₀, v₀)) ∘L
        ContinuousLinearMap.inr ℝ (Matrix V V ℝ) (ℝ × EuclideanSpace ℝ V)) (lam₀, v₀) :=
    hf_at.hasFDerivAt.comp (lam₀, v₀)
      (hasFDerivAt_const M₀ (lam₀, v₀) |>.prodMk (hasFDerivAt_id (lam₀, v₀)))
  let L : (ℝ × EuclideanSpace ℝ V) →L[ℝ] (EuclideanSpace ℝ V × ℝ) :=
    (M₀.toEuclideanLin.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ ℝ _) -
      ((ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ V)).smulRight v₀ +
        lam₀ • ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ V))).prod
      ((2 : ℝ) • ((innerSL ℝ v₀).comp (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ V))))
  have hL_eq : fderiv ℝ (eigenpairEqFun (V := V)) (M₀, (lam₀, v₀)) ∘L
      ContinuousLinearMap.inr ℝ (Matrix V V ℝ) (ℝ × EuclideanSpace ℝ V) = L :=
    hslice_deriv.unique (hasFDerivAt_eigenpairEqFun_slice M₀ lam₀ v₀)
  rw [hL_eq]
  have hker : LinearMap.ker L.toLinearMap = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    rintro ⟨dl, dv⟩ hzero
    have h1 : M₀.toEuclideanLin dv - (dl • v₀ + lam₀ • dv) = 0 := by
      have := congrArg Prod.fst hzero
      simpa [L] using this
    have h2 : 2 * ⟪v₀, dv⟫_ℝ = 0 := by
      have := congrArg Prod.snd hzero
      simpa [L, two_smul] using this
    have hdv_orth : ⟪v₀, dv⟫_ℝ = 0 := by linarith
    have hsymm : M₀.IsHermitian := isHermitian_of_isSymm_aux hM₀
    have hM_symm : ⟪v₀, M₀.toEuclideanLin dv⟫_ℝ = ⟪M₀.toEuclideanLin v₀, dv⟫_ℝ :=
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr hsymm) v₀ dv |>.symm
    have hinner := congrArg (fun w ↦ ⟪v₀, w⟫_ℝ) h1
    simp only [inner_sub_right, inner_add_right, inner_smul_right, inner_zero_right] at hinner
    rw [hM_symm, heig₀, inner_smul_left, starRingEnd_apply, star_trivial, hdv_orth,
      real_inner_self_eq_norm_sq, hnorm₀, one_pow, mul_one, mul_zero, add_zero, zero_sub,
      neg_eq_zero] at hinner
    have hdl : dl = 0 := hinner
    rw [hdl, zero_smul, zero_add, sub_eq_zero] at h1
    have hdv_mem : dv ∈ Module.End.eigenspace M₀.toEuclideanLin lam₀ :=
      Module.End.mem_eigenspace_iff.mpr h1
    have hv₀_mem : v₀ ∈ Module.End.eigenspace M₀.toEuclideanLin lam₀ :=
      Module.End.mem_eigenspace_iff.mpr heig₀
    have hv₀_ne : v₀ ≠ 0 := fun h ↦ by simp [h] at hnorm₀
    have hspan : Module.End.eigenspace M₀.toEuclideanLin lam₀ = Submodule.span ℝ {v₀} := by
      symm
      apply Submodule.eq_of_le_of_finrank_eq
      · rw [Submodule.span_singleton_le_iff_mem]; exact hv₀_mem
      · rw [hsimple, finrank_span_singleton hv₀_ne]
    rw [hspan, Submodule.mem_span_singleton] at hdv_mem
    obtain ⟨c, rfl⟩ := hdv_mem
    rw [inner_smul_right, real_inner_self_eq_norm_sq, hnorm₀, one_pow, mul_one] at hdv_orth
    simp [hdl, hdv_orth]
  have hinj : Function.Injective L := LinearMap.ker_eq_bot.mp hker
  have hfinrank : Module.finrank ℝ (ℝ × EuclideanSpace ℝ V) =
      Module.finrank ℝ (EuclideanSpace ℝ V × ℝ) := by
    rw [Module.finrank_prod, Module.finrank_prod, add_comm]
  have hbij : Function.Bijective L :=
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfinrank).mp hinj⟩
  let e : (ℝ × EuclideanSpace ℝ V) ≃L[ℝ] (EuclideanSpace ℝ V × ℝ) :=
    (LinearEquiv.ofBijective L.toLinearMap hbij).toContinuousLinearEquiv
  exact ⟨e, by ext x <;> rfl⟩

/-- **Lancaster's Smooth Eigenpair Theorem** (real-analytic form): let `M₀` be a real symmetric
matrix with unit eigenvector `v₀` for a simple eigenvalue `lam₀`. Then there exist an open
neighborhood `U` of `M₀` in `Matrix V V ℝ` and real-analytic (`ContDiffOn ℝ (⊤ : ℕ∞ω)`) functions
`lam : Matrix V V ℝ → ℝ` and `v : Matrix V V ℝ → EuclideanSpace ℝ V` on `U` with `lam M₀ = lam₀`,
`v M₀ = v₀`, and `M.toEuclideanLin (v M) = lam M • v M` and `‖v M‖ = 1` for all `M ∈ U`. -/
theorem exists_contDiffOn_eigenpair_of_simple {M₀ : Matrix V V ℝ} (hM₀ : M₀.IsSymm)
    {lam₀ : ℝ} {v₀ : EuclideanSpace ℝ V}
    (heig₀ : M₀.toEuclideanLin v₀ = lam₀ • v₀) (hnorm₀ : ‖v₀‖ = 1)
    (hsimple : Module.finrank ℝ (Module.End.eigenspace M₀.toEuclideanLin lam₀) = 1) :
    ∃ (U : Set (Matrix V V ℝ)) (lam : Matrix V V ℝ → ℝ) (v : Matrix V V ℝ → EuclideanSpace ℝ V),
      IsOpen U ∧ M₀ ∈ U ∧ lam M₀ = lam₀ ∧ v M₀ = v₀ ∧
      ContDiffOn ℝ (⊤ : ℕ∞ω) lam U ∧ ContDiffOn ℝ (⊤ : ℕ∞ω) v U ∧
      ∀ M ∈ U, M.toEuclideanLin (v M) = lam M • v M ∧ ‖v M‖ = 1 := by
  have hf_on : ContDiffOn ℝ (⊤ : ℕ∞ω) (eigenpairEqFun (V := V)) Set.univ :=
    contDiff_eigenpairEqFun.contDiffOn
  have hi := isInvertible_slice_fderiv hM₀ heig₀ hnorm₀ hsimple
  obtain ⟨U₀, hU₀_open, hM₀_U₀, hcont_imp⟩ :=
    hf_on.exists_isOpen_contDiffOn_implicitFunction isOpen_univ (Set.mem_univ (M₀, (lam₀, v₀)))
      (by simp) hi
  let hfAt : ContDiffAt ℝ (⊤ : ℕ∞ω) (eigenpairEqFun (V := V)) (M₀, (lam₀, v₀)) :=
    hf_on.contDiffAt (isOpen_univ.mem_nhds (Set.mem_univ _))
  let g := hfAt.implicitFunction (by simp) hi
  have hg₀ : g M₀ = (lam₀, v₀) := hfAt.implicitFunction_apply_self (by simp) hi
  have hzero : eigenpairEqFun (M₀, (lam₀, v₀)) = 0 := by
    ext
    · simp [eigenpairEqFun, heig₀]
    · simp [eigenpairEqFun, hnorm₀]
  have hev : ∀ᶠ M in 𝓝 M₀, eigenpairEqFun (M, g M) = 0 := by
    have h := hfAt.eventually_apply_implicitFunction (by simp) hi
    exact h.mono fun M hM ↦ hM.trans hzero
  obtain ⟨W, hW_nhds, hW_eq⟩ := eventually_iff_exists_mem.mp hev
  obtain ⟨V₀, hV₀_sub, hV₀_open, hM₀_V₀⟩ := mem_nhds_iff.mp hW_nhds
  let U : Set (Matrix V V ℝ) := U₀ ∩ V₀
  refine ⟨U, fun M ↦ (g M).1, fun M ↦ (g M).2, hU₀_open.inter hV₀_open, ⟨hM₀_U₀, hM₀_V₀⟩,
    congrArg Prod.fst hg₀, congrArg Prod.snd hg₀,
    (hcont_imp.mono Set.inter_subset_left).fst,
    (hcont_imp.mono Set.inter_subset_left).snd, fun M hM ↦ ?_⟩
  have hMz := hW_eq M (hV₀_sub hM.2)
  have hfst : M.toEuclideanLin (g M).2 - (g M).1 • (g M).2 = 0 := congrArg Prod.fst hMz
  have hsnd : ⟪(g M).2, (g M).2⟫_ℝ - 1 = 0 := congrArg Prod.snd hMz
  refine ⟨sub_eq_zero.mp hfst, ?_⟩
  have hsq : ‖(g M).2‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    exact sub_eq_zero.mp hsnd
  nlinarith [norm_nonneg (g M).2]

/-- **Lancaster's Smooth Eigenpair Theorem** (`C^∞` form): let `M₀` be a real symmetric matrix
with unit eigenvector `v₀` for a simple eigenvalue `lam₀`. Then there exist an open neighborhood
`U` of `M₀` in `Matrix V V ℝ` and infinitely differentiable (`ContDiffOn ℝ (⊤ : ℕ∞)`) functions
`lam : Matrix V V ℝ → ℝ` and `v : Matrix V V ℝ → EuclideanSpace ℝ V` on `U` with `lam M₀ = lam₀`,
`v M₀ = v₀`, and `M.toEuclideanLin (v M) = lam M • v M` and `‖v M‖ = 1` for all `M ∈ U`. -/
theorem exists_contDiffOn_infty_eigenpair_of_simple {M₀ : Matrix V V ℝ} (hM₀ : M₀.IsSymm)
    {lam₀ : ℝ} {v₀ : EuclideanSpace ℝ V}
    (heig₀ : M₀.toEuclideanLin v₀ = lam₀ • v₀) (hnorm₀ : ‖v₀‖ = 1)
    (hsimple : Module.finrank ℝ (Module.End.eigenspace M₀.toEuclideanLin lam₀) = 1) :
    ∃ (U : Set (Matrix V V ℝ)) (lam : Matrix V V ℝ → ℝ) (v : Matrix V V ℝ → EuclideanSpace ℝ V),
      IsOpen U ∧ M₀ ∈ U ∧ lam M₀ = lam₀ ∧ v M₀ = v₀ ∧
      ContDiffOn ℝ (⊤ : ℕ∞) lam U ∧ ContDiffOn ℝ (⊤ : ℕ∞) v U ∧
      ∀ M ∈ U, M.toEuclideanLin (v M) = lam M • v M ∧ ‖v M‖ = 1 := by
  obtain ⟨U, lam, v, hU, hM₀U, hlam₀, hv₀, hlam, hv, heig⟩ :=
    exists_contDiffOn_eigenpair_of_simple hM₀ heig₀ hnorm₀ hsimple
  exact ⟨U, lam, v, hU, hM₀U, hlam₀, hv₀, hlam.of_le le_top, hv.of_le le_top, heig⟩

/-- **First-variation eigenvalue derivative formula**: for an entrywise differentiable curve
`M : ℝ → Matrix V V ℝ` with `(M t₀).IsSymm` and an eventually valid unit-norm eigenpair `(lam, v)`
differentiable at `t₀`, the derivative `lam'` of `lam` at `t₀` equals
`⟪v t₀, M'.toEuclideanLin (v t₀)⟫_ℝ`. -/
theorem hasDerivAt_simple_eigenvalue {M : ℝ → Matrix V V ℝ} {M' : Matrix V V ℝ}
    {lam : ℝ → ℝ} {v : ℝ → EuclideanSpace ℝ V} {t₀ lam' : ℝ} {v' : EuclideanSpace ℝ V}
    (hSymm : (M t₀).IsSymm)
    (heig : ∀ᶠ t in 𝓝 t₀, (M t).toEuclideanLin (v t) = lam t • v t)
    (hM : ∀ i j, HasDerivAt (fun t ↦ M t i j) (M' i j) t₀)
    (hlam : HasDerivAt lam lam' t₀) (hv : HasDerivAt v v' t₀) (hnorm : ‖v t₀‖ = 1) :
    lam' = ⟪v t₀, M'.toEuclideanLin (v t₀)⟫_ℝ := by
  have hHerm : (M t₀).IsHermitian := isHermitian_of_isSymm_aux hSymm
  simpa using Matrix.hadamard_first_variation_rclike (𝕜 := ℝ) hHerm heig hM hlam hv hnorm

/-- A real Hermitian matrix `M` has a one-dimensional eigenspace at `μ` if and only if `μ` occurs
at a unique index of the sorted spectrum `hM.eigenvalues₀`. -/
theorem finrank_eigenspace_eq_one_iff_simple_eigenvalues₀ {M : Matrix V V ℝ}
    (hM : M.IsHermitian) {μ : ℝ} :
    Module.finrank ℝ (Module.End.eigenspace M.toEuclideanLin μ) = 1 ↔
      ∃! i : Fin (Fintype.card V), hM.eigenvalues₀ i = μ := by
  classical
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let b : OrthonormalBasis (Fin (Fintype.card V)) ℝ (EuclideanSpace ℝ V) :=
    hM.eigenvectorBasis.reindex e.symm
  have hb : ∀ j : Fin (Fintype.card V), M.toEuclideanLin (b j) = hM.eigenvalues₀ j • b j := by
    intro j
    apply WithLp.ofLp_injective 2
    have hmv := hM.mulVec_eigenvectorBasis (e j)
    rw [hM.eigenvalues_apply_equivOfCardEq] at hmv
    change M *ᵥ ⇑(b j) = hM.eigenvalues₀ j • ⇑(b j)
    simpa [b, OrthonormalBasis.reindex_apply, e] using hmv
  have hM_symm : (Matrix.toEuclideanLin M).IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr hM
  have hdim : Module.finrank ℝ (Module.End.eigenspace M.toEuclideanLin μ) =
      (Finset.univ.filter fun j : Fin (Fintype.card V) ↦ hM.eigenvalues₀ j = μ).card := by
    let S : Submodule ℝ (EuclideanSpace ℝ V) :=
      Submodule.span ℝ (Set.image b {j | hM.eigenvalues₀ j = μ})
    have hsub : Module.End.eigenspace M.toEuclideanLin μ = S := by
      apply le_antisymm
      · intro x hx
        rw [Module.End.mem_eigenspace_iff] at hx
        rw [← b.sum_repr x]
        refine Submodule.sum_mem _ fun j _ ↦ ?_
        by_cases hj : hM.eigenvalues₀ j = μ
        · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hj, rfl⟩)
        · have hzero : b.repr x j = 0 := by
            have h1 : μ * ⟪b j, x⟫_ℝ = hM.eigenvalues₀ j * ⟪b j, x⟫_ℝ := by
              calc μ * ⟪b j, x⟫_ℝ
                  = ⟪b j, μ • x⟫_ℝ := by rw [inner_smul_right]
                _ = ⟪b j, M.toEuclideanLin x⟫_ℝ := by rw [hx]
                _ = ⟪M.toEuclideanLin (b j), x⟫_ℝ := (hM_symm (b j) x).symm
                _ = ⟪hM.eigenvalues₀ j • b j, x⟫_ℝ := by rw [hb j]
                _ = hM.eigenvalues₀ j * ⟪b j, x⟫_ℝ := by
                    rw [inner_smul_left, starRingEnd_apply, star_trivial]
            have hmul : (μ - hM.eigenvalues₀ j) * ⟪b j, x⟫_ℝ = 0 := by linarith
            rw [b.repr_apply_apply]
            exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr (Ne.symm hj))
          simp [hzero]
      · rw [Submodule.span_le]
        rintro _ ⟨j, hj, rfl⟩
        rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff, hb j, hj]
    rw [hsub]
    have hind : LinearIndependent ℝ
        (fun j : (Finset.univ.filter fun j : Fin (Fintype.card V) ↦ hM.eigenvalues₀ j = μ) ↦
          b j.1) :=
      b.orthonormal.linearIndependent.comp Subtype.val Subtype.val_injective
    have himg : Set.image b {j | hM.eigenvalues₀ j = μ} =
        Set.range (fun j : (Finset.univ.filter fun j : Fin (Fintype.card V) ↦
          hM.eigenvalues₀ j = μ) ↦ b j.1) := by
      ext y; simp
    have himg_span : S = Submodule.span ℝ
        (Set.range (fun j : (Finset.univ.filter fun j : Fin (Fintype.card V) ↦
          hM.eigenvalues₀ j = μ) ↦ b j.1)) :=
      congrArg (Submodule.span ℝ) himg
    rw [himg_span, finrank_span_eq_card hind, Fintype.card_coe]
  rw [hdim, Finset.card_eq_one]
  constructor
  · rintro ⟨i, hi⟩
    have hi' : i ∈ Finset.univ.filter fun k ↦ hM.eigenvalues₀ k = μ := by
      rw [hi]; exact Finset.mem_singleton_self i
    refine ⟨i, (Finset.mem_filter.mp hi').2, fun j hj ↦ ?_⟩
    have hjmem : j ∈ Finset.univ.filter fun k ↦ hM.eigenvalues₀ k = μ :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
    rw [hi, Finset.mem_singleton] at hjmem
    exact hjmem
  · rintro ⟨i, hi, huniq⟩
    refine ⟨i, Finset.ext fun j ↦ ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hj ↦ huniq j hj, fun hj ↦ hj ▸ hi⟩

end Lancaster

section DiagonalFinTwo

/-- Concrete `2 × 2` instantiation of `exists_contDiffOn_infty_eigenpair_of_simple` on the real
symmetric matrix `Matrix.diagonal ![1, 2]` with distinct eigenvalues `1` and `2` and unit
eigenvector `EuclideanSpace.single 0 1` for the simple eigenvalue `1`. -/
theorem exists_contDiffOn_infty_eigenpair_diagonal_finTwo :
    ∃ (U : Set (Matrix (Fin 2) (Fin 2) ℝ)) (lam : Matrix (Fin 2) (Fin 2) ℝ → ℝ)
      (v : Matrix (Fin 2) (Fin 2) ℝ → EuclideanSpace ℝ (Fin 2)),
      IsOpen U ∧ Matrix.diagonal ![1, 2] ∈ U ∧
      lam (Matrix.diagonal ![1, 2]) = 1 ∧
      v (Matrix.diagonal ![1, 2]) = EuclideanSpace.single 0 1 ∧
      ContDiffOn ℝ (⊤ : ℕ∞) lam U ∧ ContDiffOn ℝ (⊤ : ℕ∞) v U ∧
      ∀ M ∈ U, M.toEuclideanLin (v M) = lam M • v M ∧ ‖v M‖ = 1 := by
  let M₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
  let v₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hM₀ : M₀.IsSymm := Matrix.isSymm_diagonal _
  have heig₀ : M₀.toEuclideanLin v₀ = (1 : ℝ) • v₀ := by
    ext i
    fin_cases i <;> simp [M₀, v₀, Matrix.toLin'_apply, Matrix.mulVec_diagonal]
  have hnorm₀ : ‖v₀‖ = 1 := by simp [v₀]
  have hv₀_ne : v₀ ≠ 0 := fun h ↦ by simp [h] at hnorm₀
  have hspan : Module.End.eigenspace M₀.toEuclideanLin 1 = Submodule.span ℝ {v₀} := by
    apply le_antisymm
    · intro x hx
      rw [Module.End.mem_eigenspace_iff] at hx
      have hx1 : (2 : ℝ) * x.ofLp 1 = 1 * x.ofLp 1 := by
        have h := congrArg (fun y : EuclideanSpace ℝ (Fin 2) ↦ y.ofLp 1) hx
        simpa [M₀, Matrix.toLin'_apply, Matrix.mulVec_diagonal] using h
      have hx1_zero : x.ofLp 1 = 0 := by linarith
      rw [Submodule.mem_span_singleton]
      refine ⟨x.ofLp 0, ?_⟩
      ext i
      fin_cases i <;> simp [v₀, hx1_zero]
    · rw [Submodule.span_singleton_le_iff_mem, Module.End.mem_eigenspace_iff]
      exact heig₀
  have hsimple : Module.finrank ℝ (Module.End.eigenspace M₀.toEuclideanLin 1) = 1 := by
    rw [hspan, finrank_span_singleton hv₀_ne]
  exact exists_contDiffOn_infty_eigenpair_of_simple hM₀ heig₀ hnorm₀ hsimple

end DiagonalFinTwo

end Papers.arxiv_2211_01495
