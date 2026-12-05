module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wojciech Kryński, "Deformations of
   dispersionless Lax systems", arXiv:2212.11013 (v1), https://arxiv.org/abs/2212.11013.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Papers.arxiv_2212_11013.CoordCalculus
public import TauCeti.Analysis.Normed.Module.Alternating.Wedge.Specializations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Higher-Dimensional Veronese Webs, Parameter 1-Forms, and Lax Systems

Formalization of the higher-dimensional Veronese web hierarchy of Wojciech Kryński,
*Deformations of dispersionless Lax systems* (`arXiv:2212.11013v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2212_11013.exists_gt_sum_abs`: spectral parameter avoiding a finite family.
* `Papers.arxiv_2212_11013.veroneseOneForm`, `Papers.arxiv_2212_11013.veroneseWebResidual`,
  `Papers.arxiv_2212_11013.veroneseOneForm_wedge_extDeriv_apply`,
  `Papers.arxiv_2212_11013.veroneseOneForm_integrable_iff`: parameter 1-form $\omega_\mu$,
  repaired cyclic PDE residual, $d\omega_\mu \wedge \omega_\mu$ identity, and integrability.
* `Papers.arxiv_2212_11013.veroneseLaxOperator`,
  `Papers.arxiv_2212_11013.veroneseBundleLaxOperator`,
  `Papers.arxiv_2212_11013.isLocalLaxOperator_veroneseBundleLaxOperator`,
  `Papers.arxiv_2212_11013.lieBracket_veroneseLaxOperator`,
  `Papers.arxiv_2212_11013.e0_mem_veroneseLaxOperator_span_eq_zero`,
  `Papers.arxiv_2212_11013.veroneseLaxOperator_bracket_mem_span_iff`,
  `Papers.arxiv_2212_11013.isLaxSolutionOn_veroneseBundleLaxOperator_iff`:
  Veronese Lax vector fields, locality, Lie brackets, and Lax integrability equivalences.
* `Papers.arxiv_2212_11013.mem_span_veroneseLaxOperator_iff_veroneseOneForm`,
  `Papers.arxiv_2212_11013.span_veroneseLaxOperator_eq_ker_veroneseOneForm`,
  `Papers.arxiv_2212_11013.ker_veroneseOneForm_at_spectral`,
  `Papers.arxiv_2212_11013.veroneseLaxOperator_span_at_spectral`:
  kernel-span equivalence and spectral tangency at $\mu = \Lambda_k(x^k)$.
* `Papers.arxiv_2212_11013.veroneseWebResidual_comp_diag`,
  `Papers.arxiv_2212_11013.printedVeroneseResidual`,
  `Papers.arxiv_2212_11013.printedVeroneseResidual_counterexample`: Nijenhuis reduction
  and printed repeated-index PDE counterexample.

## Source correspondence

* `deformations.tex`, lines 245–276 (§3.2, Higher dimensional
  Veronese webs).

## Formalization notes

One transcription discrepancy in `arXiv:2212.11013v1` (§3.2, lines 250 and 273: repeated index in
the printed Veronese web PDE) is paired with `printedVeroneseResidual_counterexample` and
`veroneseWebResidual`; see `Papers/arxiv_2212_11013/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2212_11013

open Bundle Filter Function Module Set Topology
open scoped ContDiff Manifold Topology

/-! ### Higher-dimensional Veronese webs, parameter 1-forms, and Lax systems -/

section VeroneseWebs

/-- Existence of a real spectral parameter `μ` avoiding all values `f r` of a finite family. -/
theorem exists_gt_sum_abs {n : ℕ} (f : Fin n → ℝ) : ∃ μ : ℝ, ∀ r : Fin n, μ - f r ≠ 0 := by
  refine ⟨(∑ r : Fin n, |f r|) + 1, fun r ↦ ?_⟩
  have hle : f r ≤ ∑ m : Fin n, |f m| := (le_abs_self _).trans
    (Finset.single_le_sum (f := fun m ↦ |f m|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ r))
  linarith

private theorem wedge_apply_two_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : E [⋀^Fin 2]→L[ℝ] ℝ) (ψ : E [⋀^Fin 1]→L[ℝ] ℝ) (v₀ v₁ v₂ : E) :
    ContinuousAlternatingMap.wedge φ ψ ![v₀, v₁, v₂] =
      φ ![v₀, v₁] * ψ ![v₂] - φ ![v₀, v₂] * ψ ![v₁] + φ ![v₁, v₂] * ψ ![v₀] := by
  have hcons : (![v₀, v₁, v₂] : Fin 3 → E) = Matrix.vecCons v₀ ![v₁, v₂] := by
    ext i; fin_cases i <;> rfl
  have h0 : Matrix.vecCons v₀ (0 : Fin 0 → E) = ![v₀] := by ext i; fin_cases i; rfl
  have hc1 : Matrix.vecCons v₀ ![v₁] = ![v₀, v₁] := by ext i; fin_cases i <;> rfl
  have hc2 : Matrix.vecCons v₀ ![v₂] = ![v₀, v₂] := by ext i; fin_cases i <;> rfl
  rw [ContinuousAlternatingMap.wedge_def, hcons]
  change ((ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
    (ContinuousLinearMap.mul ℝ ℝ).continuous₂ φ ψ).curryLeft v₀) ![v₁, v₂] = _
  rw [ContinuousAlternatingMap.curryLeft_pairedWedge,
    show (![v₁, v₂] ∘ Fin.cast (rfl : 1 + 1 = 2)) = ![v₁, v₂] from rfl,
    ContinuousAlternatingMap.pairedWedge_apply_one_one,
    ContinuousAlternatingMap.pairedWedge_apply_zero_right]
  simp only [ContinuousAlternatingMap.curryLeft_apply_apply, ContinuousLinearMap.mul_apply',
    h0, hc1, hc2, smul_eq_mul]
  ring

private theorem threeForm_eq_zero_iff {n : ℕ} (A : (Fin n → ℝ) [⋀^Fin 3]→L[ℝ] ℝ) :
    A = 0 ↔ ∀ i j k : Fin n, A ![stdBasisVec i, stdBasisVec j, stdBasisVec k] = 0 := by
  refine ⟨fun h i j k ↦ by simp [h], fun h ↦ ?_⟩
  ext v
  rw [show v = fun a : Fin 3 ↦ ∑ m : Fin n, v a m • stdBasisVec m from
    funext fun a ↦ eq_sum_stdBasisVec (v a), ContinuousAlternatingMap.map_sum]
  refine Finset.sum_eq_zero fun (r : Fin 3 → Fin n) _ ↦ ?_
  have hsmul : (A fun a ↦ v a (r a) • stdBasisVec (r a)) =
      (∏ a : Fin 3, v a (r a)) • A ![stdBasisVec (r 0), stdBasisVec (r 1), stdBasisVec (r 2)] := by
    rw [show (![stdBasisVec (r 0), stdBasisVec (r 1), stdBasisVec (r 2)] : Fin 3 → Fin n → ℝ) =
      fun a ↦ stdBasisVec (r a) by ext a m; fin_cases a <;> rfl]
    exact A.toAlternatingMap.map_smul_univ (fun a ↦ v a (r a)) (fun a ↦ stdBasisVec (r a))
  rw [hsmul, h (r 0) (r 1) (r 2), smul_zero]

private theorem extDeriv_oneForm_stdBasisVec {n : ℕ}
    {η : (Fin n → ℝ) → (Fin n → ℝ) [⋀^Fin 1]→L[ℝ] ℝ} {x : Fin n → ℝ}
    (hη : DifferentiableAt ℝ η x) (i j : Fin n) :
    extDeriv η x ![stdBasisVec i, stdBasisVec j] =
      coordDeriv i (fun y ↦ η y ![stdBasisVec j]) x -
        coordDeriv j (fun y ↦ η y ![stdBasisVec i]) x := by
  rw [extDeriv_apply hη, Fin.sum_univ_two]
  have hr0 : Fin.removeNth (0 : Fin 2) ![stdBasisVec i, stdBasisVec j] = ![stdBasisVec j] := by
    ext m; fin_cases m; rfl
  have hr1 : Fin.removeNth (1 : Fin 2) ![stdBasisVec i, stdBasisVec j] = ![stdBasisVec i] := by
    ext m; fin_cases m; rfl
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_one_smul,
    Matrix.cons_val_zero, Matrix.cons_val_one, hr0, hr1, coordDeriv_def]
  ring

private theorem coordDeriv_prod_notMem {n : ℕ} (i : Fin n) (s : Finset (Fin n)) (hi : i ∉ s)
    {Λ : Fin n → ℝ → ℝ} {x : Fin n → ℝ} (hΛ : ∀ r, DifferentiableAt ℝ (Λ r) (x r)) (μ : ℝ) :
    coordDeriv i (fun y : Fin n → ℝ ↦ ∏ r ∈ s, (μ - Λ r (y r))) x = 0 := by
  have hfac : ∀ r : Fin n, DifferentiableAt ℝ (fun y : Fin n → ℝ ↦ μ - Λ r (y r)) x :=
    fun r ↦ (differentiableAt_const μ).sub (differentiableAt_comp_coord r (hΛ r))
  induction s using Finset.induction_on with
  | empty => simpa using coordDeriv_const i 1 x
  | insert a s has ih =>
    have hai : a ≠ i := fun h ↦ hi (h ▸ Finset.mem_insert_self a s)
    rw [show (fun y : Fin n → ℝ ↦ ∏ r ∈ insert a s, (μ - Λ r (y r))) = fun y ↦
        (μ - Λ a (y a)) * ∏ r ∈ s, (μ - Λ r (y r)) from funext fun y ↦ Finset.prod_insert has,
      coordDeriv_mul i (hfac a) (differentiableAt_finset_prod s fun r _ ↦ hfac r),
      ih (fun h ↦ hi (Finset.mem_insert_of_mem h)), coordDeriv_sub i (differentiableAt_const μ)
        (differentiableAt_comp_coord a (hΛ a)), coordDeriv_const, coordDeriv_comp_coord i a (hΛ a),
      ite_eq_right_iff.mpr fun h ↦ (hai h).elim]
    ring

private theorem coordDeriv_prod_mem {n : ℕ} (i : Fin n) (s : Finset (Fin n)) (hi : i ∈ s)
    {Λ : Fin n → ℝ → ℝ} {x : Fin n → ℝ} (hΛ : ∀ r, DifferentiableAt ℝ (Λ r) (x r)) (μ : ℝ) :
    coordDeriv i (fun y : Fin n → ℝ ↦ ∏ r ∈ s, (μ - Λ r (y r))) x =
      -deriv (Λ i) (x i) * ∏ r ∈ s.erase i, (μ - Λ r (x r)) := by
  have hfac : ∀ r : Fin n, DifferentiableAt ℝ (fun y : Fin n → ℝ ↦ μ - Λ r (y r)) x :=
    fun r ↦ (differentiableAt_const μ).sub (differentiableAt_comp_coord r (hΛ r))
  rw [show (fun y : Fin n → ℝ ↦ ∏ r ∈ s, (μ - Λ r (y r))) = fun y ↦ (μ - Λ i (y i)) *
        ∏ r ∈ s.erase i, (μ - Λ r (y r)) from
        funext fun y ↦ (Finset.mul_prod_erase s (fun r ↦ μ - Λ r (y r)) hi).symm,
    coordDeriv_mul i (hfac i) (differentiableAt_finset_prod (s.erase i) fun r _ ↦ hfac r),
    coordDeriv_prod_notMem i (s.erase i) (Finset.notMem_erase i s) hΛ μ,
    coordDeriv_sub i (differentiableAt_const μ) (differentiableAt_comp_coord i (hΛ i)),
    coordDeriv_const, coordDeriv_comp_coord i i (hΛ i)]
  simp

/-- Parameter-dependent Veronese 1-form
`ω_μ(x) = ∑_{i=1}^n (∏_{j ≠ i} (μ - Λ_j(x^j))) u_i(x) dx^i` on `ℝ^n`. -/
noncomputable def veroneseOneForm {n : ℕ} (Λ : Fin n → ℝ → ℝ) (u : (Fin n → ℝ) → ℝ)
    (μ : ℝ) (x : Fin n → ℝ) : (Fin n → ℝ) [⋀^Fin 1]→L[ℝ] ℝ :=
  ∑ i : Fin n, ((∏ j ∈ Finset.univ.erase i, (μ - Λ j (x j))) * coordDeriv i u x) •
    ContinuousAlternatingMap.ofSubsingleton ℝ (Fin n → ℝ) ℝ (0 : Fin 1) (coordProj i)

/-- Unapplied definitional equation for `veroneseOneForm`. -/
theorem veroneseOneForm_def {n : ℕ} (Λ : Fin n → ℝ → ℝ) (u : (Fin n → ℝ) → ℝ) (μ : ℝ) :
    veroneseOneForm Λ u μ = fun x ↦
      ∑ i : Fin n, ((∏ j ∈ Finset.univ.erase i, (μ - Λ j (x j))) * coordDeriv i u x) •
        ContinuousAlternatingMap.ofSubsingleton ℝ (Fin n → ℝ) ℝ (0 : Fin 1) (coordProj i) := by
  rfl

/-- Pointwise evaluation formula for `veroneseOneForm`. -/
@[simp]
theorem veroneseOneForm_apply {n : ℕ} (Λ : Fin n → ℝ → ℝ) (u : (Fin n → ℝ) → ℝ)
    (μ : ℝ) (x : Fin n → ℝ) (v : Fin n → ℝ) :
    veroneseOneForm Λ u μ x ![v] =
      ∑ i : Fin n, (∏ j ∈ Finset.univ.erase i, (μ - Λ j (x j))) * coordDeriv i u x * v i := by
  simp [veroneseOneForm, mul_assoc]

private theorem differentiableAt_veroneseOneForm {n : ℕ} {Λ : Fin n → ℝ → ℝ}
    {u : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} (hu : ContDiffAt ℝ 2 u x)
    (hΛ : ∀ i, DifferentiableAt ℝ (Λ i) (x i)) (μ : ℝ) :
    DifferentiableAt ℝ (veroneseOneForm Λ u μ) x := by
  rw [veroneseOneForm_def]
  exact DifferentiableAt.fun_sum fun i _ ↦
    ((differentiableAt_finset_prod _ fun j _ ↦
      (differentiableAt_const μ).sub (differentiableAt_comp_coord j (hΛ j))).mul
      (differentiableAt_coordDeriv i hu)).smul_const _

/-- Repaired cyclic Veronese web PDE residual
`(Λ_i(x^i) - Λ_j(x^j)) u_k u_{ij} + (Λ_j(x^j) - Λ_k(x^k)) u_i u_{jk} +
 (Λ_k(x^k) - Λ_i(x^i)) u_j u_{ik}` on `ℝ^n`. -/
noncomputable def veroneseWebResidual {n : ℕ} (Λ : Fin n → ℝ → ℝ) (u : (Fin n → ℝ) → ℝ)
    (i j k : Fin n) (x : Fin n → ℝ) : ℝ :=
  (Λ i (x i) - Λ j (x j)) * coordDeriv k u x * coordDeriv2 i j u x +
    (Λ j (x j) - Λ k (x k)) * coordDeriv i u x * coordDeriv2 j k u x +
    (Λ k (x k) - Λ i (x i)) * coordDeriv j u x * coordDeriv2 i k u x

/-- Unapplied definitional equation for `veroneseWebResidual`. -/
theorem veroneseWebResidual_def {n : ℕ} (Λ : Fin n → ℝ → ℝ) (u : (Fin n → ℝ) → ℝ)
    (i j k : Fin n) :
    veroneseWebResidual Λ u i j k = fun x ↦
      (Λ i (x i) - Λ j (x j)) * coordDeriv k u x * coordDeriv2 i j u x +
        (Λ j (x j) - Λ k (x k)) * coordDeriv i u x * coordDeriv2 j k u x +
        (Λ k (x k) - Λ i (x i)) * coordDeriv j u x * coordDeriv2 i k u x := by rfl

/-- Pointwise evaluation formula for `veroneseWebResidual`. -/
@[simp]
theorem veroneseWebResidual_apply {n : ℕ} (Λ : Fin n → ℝ → ℝ) (u : (Fin n → ℝ) → ℝ)
    (i j k : Fin n) (x : Fin n → ℝ) :
    veroneseWebResidual Λ u i j k x =
      (Λ i (x i) - Λ j (x j)) * coordDeriv k u x * coordDeriv2 i j u x +
        (Λ j (x j) - Λ k (x k)) * coordDeriv i u x * coordDeriv2 j k u x +
        (Λ k (x k) - Λ i (x i)) * coordDeriv j u x * coordDeriv2 i k u x := by rfl

/-- Exact basis formula for `(dω_μ ∧ ω_μ)(x)(e_i, e_j, e_k)`: all `Λ_m'(x^m)` derivative terms
cancel cyclically, leaving a polynomial multiple of `veroneseWebResidual Λ u i j k x`. -/
theorem veroneseOneForm_wedge_extDeriv_apply {n : ℕ} {Λ : Fin n → ℝ → ℝ}
    {u : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} (hu : ContDiffAt ℝ 2 u x)
    (hΛ : ∀ r, DifferentiableAt ℝ (Λ r) (x r)) (μ : ℝ) (i j k : Fin n) :
    (ContinuousAlternatingMap.wedge (extDeriv (veroneseOneForm Λ u μ) x)
      (veroneseOneForm Λ u μ x)) ![stdBasisVec i, stdBasisVec j, stdBasisVec k] =
      -(μ - Λ i (x i)) * (μ - Λ j (x j)) * (μ - Λ k (x k)) *
        (∏ r ∈ ((Finset.univ.erase i).erase j).erase k, (μ - Λ r (x r))) ^ 2 *
        veroneseWebResidual Λ u i j k x := by
  by_cases hij : i = j
  · subst hij; rw [(ContinuousAlternatingMap.wedge _ _).map_eq_zero_of_eq (i := 0) (j := 1) _
      rfl (by decide), veroneseWebResidual_apply]; ring
  by_cases hik : i = k
  · subst hik; rw [(ContinuousAlternatingMap.wedge _ _).map_eq_zero_of_eq (i := 0) (j := 2) _
      rfl (by decide), veroneseWebResidual_apply, coordDeriv2_comm j i hu (le_refl 2)]; ring
  by_cases hjk : j = k
  · subst hjk; rw [(ContinuousAlternatingMap.wedge _ _).map_eq_zero_of_eq (i := 1) (j := 2) _
      rfl (by decide), veroneseWebResidual_apply]; ring
  have hω_basis : ∀ (m : Fin n) (y : Fin n → ℝ), veroneseOneForm Λ u μ y ![stdBasisVec m] =
      (∏ r ∈ Finset.univ.erase m, (μ - Λ r (y r))) * coordDeriv m u y := fun m y ↦ by
    rw [veroneseOneForm_apply, stdBasisVec_def]; simp [Pi.single_apply]
  have hdω : ∀ a b : Fin n, a ≠ b →
      extDeriv (veroneseOneForm Λ u μ) x ![stdBasisVec a, stdBasisVec b] =
        (∏ r ∈ (Finset.univ.erase a).erase b, (μ - Λ r (x r))) *
          (-deriv (Λ a) (x a) * coordDeriv b u x + deriv (Λ b) (x b) * coordDeriv a u x) +
        (∏ r ∈ Finset.univ.erase b, (μ - Λ r (x r))) * coordDeriv2 b a u x -
        (∏ r ∈ Finset.univ.erase a, (μ - Λ r (x r))) * coordDeriv2 a b u x := fun a b hab ↦ by
    have hfac : ∀ r : Fin n, DifferentiableAt ℝ (fun y : Fin n → ℝ ↦ μ - Λ r (y r)) x :=
      fun r ↦ (differentiableAt_const μ).sub (differentiableAt_comp_coord r (hΛ r))
    rw [extDeriv_oneForm_stdBasisVec (differentiableAt_veroneseOneForm hu hΛ μ) a b]
    simp only [hω_basis]
    rw [coordDeriv_mul a (differentiableAt_finset_prod _ fun r _ ↦ hfac r)
        (differentiableAt_coordDeriv b hu),
      coordDeriv_mul b (differentiableAt_finset_prod _ fun r _ ↦ hfac r)
        (differentiableAt_coordDeriv a hu),
      coordDeriv_prod_mem a (Finset.univ.erase b)
        (Finset.mem_erase.mpr ⟨hab, Finset.mem_univ a⟩) hΛ μ,
      coordDeriv_prod_mem b (Finset.univ.erase a)
        (Finset.mem_erase.mpr ⟨Ne.symm hab, Finset.mem_univ b⟩) hΛ μ,
      Finset.erase_right_comm (s := Finset.univ) (a := b) (b := a),
      ← coordDeriv2_def, ← coordDeriv2_def]; ring
  set S : Finset (Fin n) := ((Finset.univ.erase i).erase j).erase k
  set Q : ℝ := ∏ r ∈ S, (μ - Λ r (x r))
  have hS_ikj : ((Finset.univ.erase i).erase k).erase j = S := by ext r; simp [S]; tauto
  have hS_jki : ((Finset.univ.erase j).erase k).erase i = S := by ext r; simp [S]; tauto
  have hp_ij : (∏ r ∈ (Finset.univ.erase i).erase j, (μ - Λ r (x r))) = (μ - Λ k (x k)) * Q := by
    rw [← Finset.mul_prod_erase ((Finset.univ.erase i).erase j) (fun r ↦ μ - Λ r (x r))
      (Finset.mem_erase.mpr ⟨Ne.symm hjk, Finset.mem_erase.mpr ⟨Ne.symm hik, Finset.mem_univ k⟩⟩)]
  have hp_ik : (∏ r ∈ (Finset.univ.erase i).erase k, (μ - Λ r (x r))) = (μ - Λ j (x j)) * Q := by
    rw [← Finset.mul_prod_erase ((Finset.univ.erase i).erase k) (fun r ↦ μ - Λ r (x r))
      (Finset.mem_erase.mpr ⟨hjk, Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩⟩), hS_ikj]
  have hp_jk : (∏ r ∈ (Finset.univ.erase j).erase k, (μ - Λ r (x r))) = (μ - Λ i (x i)) * Q := by
    rw [← Finset.mul_prod_erase ((Finset.univ.erase j).erase k) (fun r ↦ μ - Λ r (x r))
      (Finset.mem_erase.mpr ⟨hik, Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩⟩), hS_jki]
  have hp_i : (∏ r ∈ Finset.univ.erase i, (μ - Λ r (x r))) =
      (μ - Λ j (x j)) * ((μ - Λ k (x k)) * Q) := by
    rw [← Finset.mul_prod_erase (Finset.univ.erase i) (fun r ↦ μ - Λ r (x r))
      (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩), hp_ij]
  have hp_j : (∏ r ∈ Finset.univ.erase j, (μ - Λ r (x r))) =
      (μ - Λ i (x i)) * ((μ - Λ k (x k)) * Q) := by
    rw [← Finset.mul_prod_erase (Finset.univ.erase j) (fun r ↦ μ - Λ r (x r))
      (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩),
      Finset.erase_right_comm (s := Finset.univ) (a := j) (b := i), hp_ij]
  have hp_k : (∏ r ∈ Finset.univ.erase k, (μ - Λ r (x r))) =
      (μ - Λ i (x i)) * ((μ - Λ j (x j)) * Q) := by
    rw [← Finset.mul_prod_erase (Finset.univ.erase k) (fun r ↦ μ - Λ r (x r))
      (Finset.mem_erase.mpr ⟨hik, Finset.mem_univ i⟩),
      Finset.erase_right_comm (s := Finset.univ) (a := k) (b := i), hp_ik]
  rw [wedge_apply_two_one, hdω i j hij, hdω i k hik, hdω j k hjk,
    hω_basis k x, hω_basis j x, hω_basis i x, hp_ij, hp_ik, hp_jk, hp_i, hp_j, hp_k,
    coordDeriv2_comm j i hu (le_refl 2), coordDeriv2_comm k i hu (le_refl 2),
    coordDeriv2_comm k j hu (le_refl 2), veroneseWebResidual_apply]
  ring

/-- Integrability equivalence `dω_μ ∧ ω_μ = 0` for `veroneseOneForm`: `ω_μ` is Frobenius
integrable at `x` for all `μ : ℝ` iff `veroneseWebResidual Λ u i j k x = 0` for all `i, j, k`. -/
theorem veroneseOneForm_integrable_iff {n : ℕ} {Λ : Fin n → ℝ → ℝ}
    {u : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} (hu : ContDiffAt ℝ 2 u x)
    (hΛ : ∀ r, DifferentiableAt ℝ (Λ r) (x r)) :
    (∀ μ : ℝ, ContinuousAlternatingMap.wedge (extDeriv (veroneseOneForm Λ u μ) x)
        (veroneseOneForm Λ u μ x) = 0) ↔
      ∀ i j k : Fin n, veroneseWebResidual Λ u i j k x = 0 := by
  constructor
  · intro hint i j k
    rcases exists_gt_sum_abs (fun r ↦ Λ r (x r)) with ⟨μ, hμ_ne⟩
    have hzero : (ContinuousAlternatingMap.wedge (extDeriv (veroneseOneForm Λ u μ) x)
        (veroneseOneForm Λ u μ x)) ![stdBasisVec i, stdBasisVec j, stdBasisVec k] = 0 := by
      rw [hint μ]; rfl
    rw [veroneseOneForm_wedge_extDeriv_apply hu hΛ μ i j k] at hzero
    exact (mul_eq_zero.mp hzero).resolve_left
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (hμ_ne i)) (hμ_ne j)) (hμ_ne k))
        (pow_ne_zero 2 (Finset.prod_ne_zero_iff.mpr fun r _ ↦ hμ_ne r)))
  · intro hres μ; rw [threeForm_eq_zero_iff]; intro i j k
    rw [veroneseOneForm_wedge_extDeriv_apply hu hΛ μ i j k, hres i j k, mul_zero]

/-- Veronese web Lax vector fields
`L_i(u)(x, μ) = (μ - Λ_0(x^0))(u_i / u_0) ∂_0 - (μ - Λ_i(x^i)) ∂_i` on `(Fin (n + 1) → ℝ) × ℝ`. -/
noncomputable def veroneseLaxOperator {n : ℕ} (Λ : Fin (n + 1) → ℝ → ℝ)
    (u : (Fin (n + 1) → ℝ) → ℝ) (i : Fin (n + 1)) (p : (Fin (n + 1) → ℝ) × ℝ) :
    (Fin (n + 1) → ℝ) × ℝ :=
  (((p.2 - Λ 0 (p.1 0)) * (coordDeriv i u p.1 / coordDeriv 0 u p.1)) • stdBasisVec 0 -
    (p.2 - Λ i (p.1 i)) • stdBasisVec i, 0)

/-- Unapplied definitional equation for `veroneseLaxOperator`. -/
theorem veroneseLaxOperator_def {n : ℕ} (Λ : Fin (n + 1) → ℝ → ℝ)
    (u : (Fin (n + 1) → ℝ) → ℝ) (i : Fin (n + 1)) :
    veroneseLaxOperator Λ u i = fun p ↦
      (((p.2 - Λ 0 (p.1 0)) * (coordDeriv i u p.1 / coordDeriv 0 u p.1)) • stdBasisVec 0 -
        (p.2 - Λ i (p.1 i)) • stdBasisVec i, 0) := by rfl

/-- Pointwise evaluation formula for `veroneseLaxOperator`. -/
@[simp]
theorem veroneseLaxOperator_apply {n : ℕ} (Λ : Fin (n + 1) → ℝ → ℝ)
    (u : (Fin (n + 1) → ℝ) → ℝ) (i : Fin (n + 1)) (p : (Fin (n + 1) → ℝ) × ℝ) :
    veroneseLaxOperator Λ u i p =
      (((p.2 - Λ 0 (p.1 0)) * (coordDeriv i u p.1 / coordDeriv 0 u p.1)) • stdBasisVec 0 -
        (p.2 - Λ i (p.1 i)) • stdBasisVec i, 0) := by rfl

/-- The spectral-parameter component of `veroneseLaxOperator` vanishes identically. -/
theorem veroneseLaxOperator_snd {n : ℕ} (Λ : Fin (n + 1) → ℝ → ℝ)
    (u : (Fin (n + 1) → ℝ) → ℝ) (i : Fin (n + 1)) (p : (Fin (n + 1) → ℝ) × ℝ) :
    (veroneseLaxOperator Λ u i p).2 = 0 := by rfl

/-- Bundle-section Lax operator lifting `veroneseLaxOperator` to sections on
`B = (Fin (n + 1) → ℝ) × ℝ`. -/
noncomputable def veroneseBundleLaxOperator {n : ℕ} (Λ : Fin (n + 1) → ℝ → ℝ)
    (i : Fin (n + 1)) (s : ((Fin (n + 1) → ℝ) × ℝ) → ℝ) :
    ∀ p : (Fin (n + 1) → ℝ) × ℝ, TangentSpace 𝓘(ℝ, (Fin (n + 1) → ℝ) × ℝ) p :=
  fun p ↦ veroneseLaxOperator Λ (fun y ↦ s (y, p.2)) i p

/-- Unapplied definitional equation for `veroneseBundleLaxOperator`. -/
theorem veroneseBundleLaxOperator_def {n : ℕ} (Λ : Fin (n + 1) → ℝ → ℝ)
    (i : Fin (n + 1)) (s : ((Fin (n + 1) → ℝ) × ℝ) → ℝ) :
    veroneseBundleLaxOperator Λ i s = fun p : (Fin (n + 1) → ℝ) × ℝ ↦
      (veroneseLaxOperator Λ (fun y ↦ s (y, p.2)) i p :
        TangentSpace 𝓘(ℝ, (Fin (n + 1) → ℝ) × ℝ) p) := by rfl

/-- Pointwise evaluation formula for `veroneseBundleLaxOperator`. -/
@[simp]
theorem veroneseBundleLaxOperator_apply {n : ℕ} (Λ : Fin (n + 1) → ℝ → ℝ)
    (i : Fin (n + 1)) (s : ((Fin (n + 1) → ℝ) × ℝ) → ℝ) (p : (Fin (n + 1) → ℝ) × ℝ) :
    veroneseBundleLaxOperator Λ i s p =
      (veroneseLaxOperator Λ (fun y ↦ s (y, p.2)) i p :
        TangentSpace 𝓘(ℝ, (Fin (n + 1) → ℝ) × ℝ) p) := by rfl

/-- Evaluating `veroneseBundleLaxOperator` on a pullback section recovers `veroneseLaxOperator`. -/
@[simp]
theorem veroneseBundleLaxOperator_pullback {n : ℕ} (Λ : Fin (n + 1) → ℝ → ℝ)
    (i : Fin (n + 1)) (u : (Fin (n + 1) → ℝ) → ℝ) :
    veroneseBundleLaxOperator Λ i (pullbackBundleSection Prod.fst u) =
      veroneseLaxOperator Λ u i := by
  ext p : 1; simp only [veroneseBundleLaxOperator, pullbackBundleSection_apply]; rfl

/-- Each generator of `veroneseBundleLaxOperator` is a local differential operator on sections. -/
theorem isLocalLaxOperator_veroneseBundleLaxOperator {n : ℕ} (Λ : Fin (n + 1) → ℝ → ℝ)
    (i : Fin (n + 1)) :
    IsLocalLaxOperator (IB := 𝓘(ℝ, (Fin (n + 1) → ℝ) × ℝ)) (veroneseBundleLaxOperator Λ i) := by
  rw [isLocalLaxOperator_def]
  intro s₁ s₂ p hs
  have hslice : (fun y ↦ s₁ (y, p.2)) =ᶠ[𝓝 p.1] (fun y ↦ s₂ (y, p.2)) :=
    (Continuous.continuousAt
      (by fun_prop : Continuous fun y : Fin (n + 1) → ℝ ↦ (y, p.2))).eventually hs
  change veroneseLaxOperator Λ (fun y ↦ s₁ (y, p.2)) i p =
    veroneseLaxOperator Λ (fun y ↦ s₂ (y, p.2)) i p
  simp only [veroneseLaxOperator_apply,
    coordDeriv_congr_nhds 0 hslice, coordDeriv_congr_nhds i hslice]

/-- Exact Lie bracket formula for `veroneseLaxOperator`: for arbitrary `C^1` functions `Λ_k`
(including Nijenhuis singular points `Λ_k'(x^k) = 0`), all `Λ_k'` terms cancel identically and
`[L_i(u), L_j(u)](x, μ) = (((μ - Λ_0(x^0)) / u_0(x)^2) * veroneseWebResidual Λ u 0 i j x) ∂_0`. -/
theorem lieBracket_veroneseLaxOperator {n : ℕ} {Λ : Fin (n + 1) → ℝ → ℝ}
    {u : (Fin (n + 1) → ℝ) → ℝ} {x : Fin (n + 1) → ℝ} (hu : ContDiffAt ℝ 2 u x)
    (hu0 : coordDeriv 0 u x ≠ 0) (hΛ : ∀ k, DifferentiableAt ℝ (Λ k) (x k))
    (i j : Fin (n + 1)) (μ : ℝ) :
    VectorField.lieBracket ℝ (veroneseLaxOperator Λ u i) (veroneseLaxOperator Λ u j) (x, μ) =
      ((((μ - Λ 0 (x 0)) / (coordDeriv 0 u x) ^ 2) *
        veroneseWebResidual Λ u 0 i j x) • stdBasisVec 0, 0) := by
  have hd_u : ∀ k, DifferentiableAt ℝ (coordDeriv k u) x := fun k ↦ differentiableAt_coordDeriv k hu
  have hp_coord : ∀ (k : Fin (n + 1)) (p : (Fin (n + 1) → ℝ) × ℝ),
      DifferentiableAt ℝ (fun q : (Fin (n + 1) → ℝ) × ℝ ↦ q.1 k) p :=
    fun k p ↦ (coordProj k).differentiableAt.comp p differentiableAt_fst
  have hL_diff : ∀ k, DifferentiableAt ℝ (fun p : (Fin (n + 1) → ℝ) × ℝ ↦
      ((p.2 - Λ 0 (p.1 0)) * (coordDeriv k u p.1 / coordDeriv 0 u p.1)) • stdBasisVec 0 -
        (p.2 - Λ k (p.1 k)) • stdBasisVec k) (x, μ) := fun k ↦
    (((differentiableAt_snd.sub ((hΛ 0).comp (x, μ) (hp_coord 0 (x, μ)))).mul
      (differentiableAt_div_real ((hd_u k).comp (x, μ) differentiableAt_fst)
        ((hd_u 0).comp (x, μ) differentiableAt_fst) hu0)).smul_const _).sub
      ((differentiableAt_snd.sub ((hΛ k).comp (x, μ) (hp_coord k (x, μ)))).smul_const _)
  rw [veroneseLaxOperator_def Λ u i, veroneseLaxOperator_def Λ u j,
    lieBracket_spatial_prod (hL_diff i) (hL_diff j)]
  congr 1
  let V : Fin (n + 1) → (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) := fun k y ↦
    ((μ - Λ 0 (y 0)) * (coordDeriv k u y / coordDeriv 0 u y)) • stdBasisVec 0 -
      (μ - Λ k (y k)) • stdBasisVec k
  change VectorField.lieBracket ℝ (V i) (V j) x = _
  have hV0_ev : V 0 =ᶠ[𝓝 x] 0 := by
    filter_upwards [(hd_u 0).continuousAt.eventually_ne hu0] with y hy using by
      simp [V, div_self hy]
  by_cases hi0 : i = 0
  · subst hi0; rw [Filter.EventuallyEq.lieBracket_vectorField_eq hV0_ev .rfl,
      VectorField.lieBracket_zero_left, Pi.zero_apply, veroneseWebResidual_apply]
    simp [show (Λ 0 (x 0) - Λ j (x j)) * coordDeriv 0 u x * coordDeriv2 0 j u x +
      (Λ j (x j) - Λ 0 (x 0)) * coordDeriv 0 u x * coordDeriv2 0 j u x = 0 by ring]
  by_cases hj0 : j = 0
  · subst hj0; rw [Filter.EventuallyEq.lieBracket_vectorField_eq .rfl hV0_ev,
      VectorField.lieBracket_zero_right, Pi.zero_apply, veroneseWebResidual_apply,
      coordDeriv2_comm i 0 hu (le_refl 2)]
    simp [show (Λ 0 (x 0) - Λ i (x i)) * coordDeriv 0 u x * coordDeriv2 0 i u x +
      (Λ i (x i) - Λ 0 (x 0)) * coordDeriv 0 u x * coordDeriv2 0 i u x = 0 by ring]
  by_cases hij : i = j
  · subst hij; rw [VectorField.lieBracket_self, Pi.zero_apply, veroneseWebResidual_apply]
    simp [show (Λ 0 (x 0) - Λ i (x i)) * coordDeriv i u x * coordDeriv2 0 i u x +
      (Λ i (x i) - Λ 0 (x 0)) * coordDeriv i u x * coordDeriv2 0 i u x = 0 by ring]
  let F : Fin (n + 1) → (Fin (n + 1) → ℝ) → ℝ :=
    fun k y ↦ (μ - Λ 0 (y 0)) * (coordDeriv k u y / coordDeriv 0 u y)
  let A : Fin (n + 1) → (Fin (n + 1) → ℝ) → ℝ := fun k y ↦ μ - Λ k (y k)
  have hA_fd : ∀ k, HasFDerivAt (A k) ((-deriv (Λ k) (x k)) • coordProj k) x := fun k ↦ by
    have h1 : HasFDerivAt (fun y : Fin (n + 1) → ℝ ↦ Λ k (y k))
        (deriv (Λ k) (x k) • coordProj k) x :=
      (hΛ k).hasDerivAt.comp_hasFDerivAt x (coordProj k).hasFDerivAt
    have h2 : HasFDerivAt (fun y : Fin (n + 1) → ℝ ↦ μ - Λ k (y k))
        (0 - deriv (Λ k) (x k) • coordProj k) x := (hasFDerivAt_const μ x).sub h1
    simpa [A, neg_smul] using h2
  have hF_diff : ∀ k, DifferentiableAt ℝ (F k) x := fun k ↦
    (hA_fd 0).differentiableAt.mul (differentiableAt_div_real (hd_u k) (hd_u 0) hu0)
  have hV_fd : ∀ k, HasFDerivAt (V k) ((fderiv ℝ (F k) x).smulRight (stdBasisVec 0) -
      ((-deriv (Λ k) (x k)) • coordProj k).smulRight (stdBasisVec k)) x :=
    fun k ↦ ((hF_diff k).hasFDerivAt.smul_const _).sub ((hA_fd k).smul_const _)
  simp only [VectorField.lieBracket, (hV_fd i).fderiv, (hV_fd j).fderiv, sub_apply,
    ContinuousLinearMap.smulRight_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  have hVi_j : V i x j = 0 := by
    simp [V, stdBasisVec_apply_ne hj0, stdBasisVec_apply_ne (Ne.symm hij)]
  have hVj_i : V j x i = 0 := by simp [V, stdBasisVec_apply_ne hi0, stdBasisVec_apply_ne hij]
  rw [hVi_j, hVj_i, mul_zero, mul_zero, zero_smul, zero_smul, sub_zero, sub_zero, ← sub_smul]
  congr 1
  rw [show V i x = F i x • stdBasisVec 0 - A i x • stdBasisVec i from rfl,
    show V j x = F j x • stdBasisVec 0 - A j x • stdBasisVec j from rfl,
    map_sub, map_sub, map_smul, map_smul, map_smul, map_smul]
  simp only [smul_eq_mul, ← coordDeriv_def]
  have hq_diff : ∀ k, DifferentiableAt ℝ (fun y ↦ coordDeriv k u y / coordDeriv 0 u y) x :=
    fun k ↦ differentiableAt_div_real (hd_u k) (hd_u 0) hu0
  have hA0_0 : coordDeriv 0 (A 0) x = -deriv (Λ 0) (x 0) := by
    rw [coordDeriv_of_hasFDerivAt 0 (hA_fd 0)]; simp
  have hA0_ne : ∀ k, k ≠ 0 → coordDeriv k (A 0) x = 0 := fun k hk ↦ by
    rw [coordDeriv_of_hasFDerivAt k (hA_fd 0)]; simp [stdBasisVec_apply_ne (Ne.symm hk)]
  have hF_0 : ∀ k, coordDeriv 0 (F k) x = -deriv (Λ 0) (x 0) * (coordDeriv k u x /
      coordDeriv 0 u x) + A 0 x * coordDeriv 0 (fun y ↦ coordDeriv k u y / coordDeriv 0 u y) x :=
    fun k ↦ by rw [show F k = fun y ↦ A 0 y * (coordDeriv k u y / coordDeriv 0 u y) from rfl,
      coordDeriv_mul 0 (hA_fd 0).differentiableAt (hq_diff k), hA0_0]
  have hF_ne : ∀ m k, m ≠ 0 → coordDeriv m (F k) x =
      A 0 x * coordDeriv m (fun y ↦ coordDeriv k u y / coordDeriv 0 u y) x := fun m k hm ↦ by
    rw [show F k = fun y ↦ A 0 y * (coordDeriv k u y / coordDeriv 0 u y) from rfl,
      coordDeriv_mul m (hA_fd 0).differentiableAt (hq_diff k), hA0_ne m hm, zero_mul, zero_add]
  rw [hF_0 j, hF_ne i j hi0, hF_0 i, hF_ne j i hj0,
    coordDeriv_div 0 (hd_u j) (hd_u 0) hu0, coordDeriv_div i (hd_u j) (hd_u 0) hu0,
    coordDeriv_div 0 (hd_u i) (hd_u 0) hu0, coordDeriv_div j (hd_u i) (hd_u 0) hu0]
  simp only [F, A, ← coordDeriv2_def]
  rw [coordDeriv2_comm j 0 hu (le_refl 2), coordDeriv2_comm i 0 hu (le_refl 2),
    coordDeriv2_comm j i hu (le_refl 2), veroneseWebResidual_apply]
  field_simp [hu0]; ring

private theorem veroneseWebResidual_syzygy {n : ℕ} (Λ : Fin (n + 1) → ℝ → ℝ)
    {u : (Fin (n + 1) → ℝ) → ℝ} {x : Fin (n + 1) → ℝ} (hu : ContDiffAt ℝ 2 u x)
    (i j k : Fin (n + 1)) :
    coordDeriv 0 u x * veroneseWebResidual Λ u i j k x =
      coordDeriv k u x * veroneseWebResidual Λ u 0 i j x +
        coordDeriv i u x * veroneseWebResidual Λ u 0 j k x +
        coordDeriv j u x * veroneseWebResidual Λ u 0 k i x := by
  simp only [veroneseWebResidual_apply]; rw [coordDeriv2_comm k i hu (le_refl 2)]; ring

private theorem veroneseLax_succ_coord {n : ℕ} (Λ : Fin (n + 1) → ℝ → ℝ)
    (u : (Fin (n + 1) → ℝ) → ℝ) (p : (Fin (n + 1) → ℝ) × ℝ) (α : Fin n → ℝ) (m : Fin n) :
    (∑ k : Fin n, α k • veroneseLaxOperator Λ u k.succ p).1 m.succ =
      -(α m * (p.2 - Λ m.succ (p.1 m.succ))) := by
  simp only [Prod.fst_sum, Finset.sum_apply, veroneseLaxOperator_apply, Prod.smul_mk,
    Pi.smul_apply, Pi.sub_apply, smul_eq_mul, stdBasisVec_apply_ne (Fin.succ_ne_zero m),
    mul_zero, zero_sub, mul_neg]
  rw [Finset.sum_eq_single m (fun k _ hkm ↦ by
      rw [stdBasisVec_apply_ne ((Fin.succ_injective _).ne (Ne.symm hkm)), mul_zero, mul_zero,
        neg_zero]) (fun hm ↦ (hm (Finset.mem_univ m)).elim)]
  simp

/-- If a multiple `(r • e_0, 0)` of the `0`-th basis vector belongs to the span of the Veronese
Lax operators away from the spectral poles `μ = Λ_{m+1}(x^{m+1})`, then `r = 0`. -/
theorem e0_mem_veroneseLaxOperator_span_eq_zero {n : ℕ} {Λ : Fin (n + 1) → ℝ → ℝ}
    {u : (Fin (n + 1) → ℝ) → ℝ} {x : Fin (n + 1) → ℝ} {μ r : ℝ}
    (hu0 : coordDeriv 0 u x ≠ 0) (hμ : ∀ m : Fin n, μ - Λ m.succ (x m.succ) ≠ 0)
    (hmem : (r • stdBasisVec (n := n + 1) 0, (0 : ℝ)) ∈
      Submodule.span ℝ (Set.range fun k ↦ veroneseLaxOperator Λ u k (x, μ))) : r = 0 := by
  rw [Submodule.mem_span_range_iff_exists_fun] at hmem; rcases hmem with ⟨α, hα⟩
  have hL0 : veroneseLaxOperator Λ u 0 (x, μ) = 0 := by
    ext k : 2 <;> simp [veroneseLaxOperator_apply, div_self hu0]
  rw [Fin.sum_univ_succ, hL0, smul_zero, zero_add] at hα
  have hα_succ : ∀ m : Fin n, α m.succ = 0 := fun m ↦ by
    have hm := congr_arg (fun q : (Fin (n + 1) → ℝ) × ℝ ↦ q.1 m.succ) hα
    rw [veroneseLax_succ_coord Λ u (x, μ) (fun k ↦ α k.succ) m] at hm
    simp only [Pi.smul_apply, smul_eq_mul, stdBasisVec_apply_ne (Fin.succ_ne_zero m),
      mul_zero] at hm
    exact (mul_eq_zero.mp (neg_eq_zero.mp hm)).resolve_right (hμ m)
  rw [Finset.sum_eq_zero fun m _ ↦ by rw [hα_succ m, zero_smul]] at hα
  simpa using (congr_arg (fun q : (Fin (n + 1) → ℝ) × ℝ ↦ q.1 0) hα).symm

/-- Bracket-in-span equivalence for `veroneseLaxOperator`: `[L_i, L_j] ∈ span_k L_k` on `U × ℝ`
iff `veroneseWebResidual Λ u i j k = 0` on `U` for all `i, j, k`. -/
theorem veroneseLaxOperator_bracket_mem_span_iff {n : ℕ} {Λ : Fin (n + 1) → ℝ → ℝ}
    {U : Set (Fin (n + 1) → ℝ)} {u : (Fin (n + 1) → ℝ) → ℝ}
    (hu : ∀ x ∈ U, ContDiffAt ℝ 2 u x) (hu0 : ∀ x ∈ U, coordDeriv 0 u x ≠ 0)
    (hΛ : ∀ x ∈ U, ∀ k, DifferentiableAt ℝ (Λ k) (x k)) :
    (∀ x ∈ U, ∀ μ : ℝ, ∀ i j : Fin (n + 1),
        VectorField.lieBracket ℝ (veroneseLaxOperator Λ u i) (veroneseLaxOperator Λ u j) (x, μ) ∈
          Submodule.span ℝ (Set.range fun k ↦ veroneseLaxOperator Λ u k (x, μ))) ↔
      ∀ x ∈ U, ∀ i j k : Fin (n + 1), veroneseWebResidual Λ u i j k x = 0 := by
  constructor
  · intro hbr x hx i j k
    rcases exists_gt_sum_abs (fun m ↦ Λ m (x m)) with ⟨μ, hμ_ne⟩
    have h0_res : ∀ a b : Fin (n + 1), veroneseWebResidual Λ u 0 a b x = 0 := fun a b ↦ by
      have hmem := hbr x hx μ a b
      rw [lieBracket_veroneseLaxOperator (hu x hx) (hu0 x hx) (hΛ x hx) a b μ] at hmem
      exact (mul_eq_zero.mp
        (e0_mem_veroneseLaxOperator_span_eq_zero (hu0 x hx) (fun m ↦ hμ_ne m.succ)
          hmem)).resolve_left (div_ne_zero (hμ_ne 0) (pow_ne_zero 2 (hu0 x hx)))
    have hsyz := veroneseWebResidual_syzygy Λ (hu x hx) i j k
    rw [h0_res i j, h0_res j k, h0_res k i] at hsyz
    simp only [mul_zero, add_zero] at hsyz
    exact (mul_eq_zero.mp hsyz).resolve_left (hu0 x hx)
  · intro hres x hx μ i j
    rw [lieBracket_veroneseLaxOperator (hu x hx) (hu0 x hx) (hΛ x hx) i j μ,
      hres x hx 0 i j, mul_zero, zero_smul]
    exact Submodule.zero_mem _

/-- Equivalence between `IsLaxSolutionOn` for `veroneseBundleLaxOperator` away from the spectral
loci `μ = Λ_{m+1}(x^{m+1})` and the cyclic Veronese web PDE system on an open set `U`. -/
theorem isLaxSolutionOn_veroneseBundleLaxOperator_iff {n : ℕ} {Λ : Fin (n + 1) → ℝ → ℝ}
    {U : Set (Fin (n + 1) → ℝ)} (hU : IsOpen U) {u : (Fin (n + 1) → ℝ) → ℝ}
    (hu : ContDiffOn ℝ 2 u U) (hu0 : ∀ x ∈ U, coordDeriv 0 u x ≠ 0)
    (hΛ : ∀ k, Differentiable ℝ (Λ k)) :
    IsLaxSolutionOn 𝓘(ℝ, (Fin (n + 1) → ℝ) × ℝ) Prod.fst (U := fun _ ↦ ℝ)
        (fun i s ↦ veroneseBundleLaxOperator Λ i s) u
        {p : (Fin (n + 1) → ℝ) × ℝ |
          p.1 ∈ U ∧ ∀ m : Fin n, p.2 - Λ m.succ (p.1 m.succ) ≠ 0} ↔
      ∀ x ∈ U, ∀ i j k : Fin (n + 1), veroneseWebResidual Λ u i j k x = 0 := by
  let S : Set ((Fin (n + 1) → ℝ) × ℝ) :=
    {p | p.1 ∈ U ∧ ∀ m : Fin n, p.2 - Λ m.succ (p.1 m.succ) ≠ 0}
  have hS_open : IsOpen S := by
    rw [show S = Prod.fst ⁻¹' U ∩ ⋂ m : Fin n,
        {p : (Fin (n + 1) → ℝ) × ℝ | p.2 - Λ m.succ (p.1 m.succ) ≠ 0} from by ext p; simp [S]]
    exact (hU.preimage continuous_fst).inter <| isOpen_iInter_of_finite fun m ↦ isOpen_ne_fun
      (continuous_snd.sub ((hΛ m.succ).continuous.comp
        ((continuous_apply m.succ).comp continuous_fst))) continuous_const
  let X : Fin n → ((Fin (n + 1) → ℝ) × ℝ) → ((Fin (n + 1) → ℝ) × ℝ) :=
    fun m ↦ veroneseLaxOperator Λ u m.succ
  let coord : Fin n → (((Fin (n + 1) → ℝ) × ℝ) →L[ℝ] ℝ) :=
    fun m ↦ (coordProj m.succ).comp (ContinuousLinearMap.fst ℝ (Fin (n + 1) → ℝ) ℝ)
  let denom : Fin n → ((Fin (n + 1) → ℝ) × ℝ) → ℝ := fun m p ↦ -(p.2 - Λ m.succ (p.1 m.succ))
  have hspan_eq : ∀ p ∈ S,
      Submodule.span ℝ (Set.range fun k : Fin (n + 1) ↦ veroneseLaxOperator Λ u k p) =
        Submodule.span ℝ (Set.range fun m : Fin n ↦ X m p) := fun p hp ↦ by
    refine le_antisymm ?_
      (Submodule.span_le.mpr <| by rintro _ ⟨m, rfl⟩; exact Submodule.subset_span ⟨m.succ, rfl⟩)
    rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩
    refine Fin.cases ?_ (fun m ↦ Submodule.subset_span ⟨m, rfl⟩) k
    have h0 : veroneseLaxOperator Λ u 0 p = 0 := by
      ext r : 2 <;> simp [veroneseLaxOperator_apply, div_self (hu0 p.1 hp.1)]
    dsimp only; rw [h0]; exact Submodule.zero_mem _
  have hp_coord : ∀ (k : Fin (n + 1)) (p : (Fin (n + 1) → ℝ) × ℝ),
      DifferentiableAt ℝ (fun q : (Fin (n + 1) → ℝ) × ℝ ↦ q.1 k) p :=
    fun k p ↦ (coordProj k).differentiableAt.comp p differentiableAt_fst
  have hiff := isInvolutiveDistributionOn_of_decomp
    (D := laxDistribution 𝓘(ℝ, (Fin (n + 1) → ℝ) × ℝ) Prod.fst (U := fun _ ↦ ℝ)
      (fun i s ↦ veroneseBundleLaxOperator Λ i s) u)
    (X := X) (coord := coord) (denom := denom) hS_open
    (fun m p hp ↦ by
      have hu_at := hu.contDiffAt (hU.mem_nhds hp.1)
      exact ((((differentiableAt_snd.sub ((hΛ 0).differentiableAt.comp p (hp_coord 0 p))).mul
        (differentiableAt_div_real
          ((differentiableAt_coordDeriv m.succ hu_at).comp p differentiableAt_fst)
          ((differentiableAt_coordDeriv 0 hu_at).comp p differentiableAt_fst)
          (hu0 p.1 hp.1))).smul_const _).sub ((differentiableAt_snd.sub
        ((hΛ m.succ).differentiableAt.comp p (hp_coord m.succ p))).smul_const _)).prodMk
        (differentiableAt_const 0))
    (fun p hp ↦ by
      rw [TauCeti.distributionModelFiber_eq, laxDistribution_def, ← hspan_eq p hp]
      congr 1; ext v; simp only [veroneseBundleLaxOperator, pullbackBundleSection_apply]; rfl)
    (fun m p _ ↦ (differentiableAt_snd.sub
      ((hΛ m.succ).differentiableAt.comp p (hp_coord m.succ p))).neg)
    (fun m p hp ↦ neg_ne_zero.mpr (hp.2 m))
    (fun p hp v hv ↦ by
      rw [Submodule.mem_span_range_iff_exists_fun] at hv; rcases hv with ⟨α, hα⟩
      have hα_eq : ∀ m : Fin n, α m = coord m v / denom m p := fun m ↦ by
        have hm := congr_arg (fun q : (Fin (n + 1) → ℝ) × ℝ ↦ q.1 m.succ) hα
        rw [veroneseLax_succ_coord Λ u p α m] at hm
        change α m = v.1 m.succ / -(p.2 - Λ m.succ (p.1 m.succ))
        rw [← hm, show -(α m * (p.2 - Λ m.succ (p.1 m.succ))) =
          α m * -(p.2 - Λ m.succ (p.1 m.succ)) by ring,
          mul_div_cancel_right₀ _ (neg_ne_zero.mpr (hp.2 m))]
      conv_lhs => rw [← hα]
      exact Finset.sum_congr rfl fun m _ ↦ by rw [hα_eq m])
  rw [isLaxSolutionOn_def, hiff]
  constructor
  · intro hbr x hx i j k
    rcases exists_gt_sum_abs (fun r ↦ Λ r (x r)) with ⟨μ, hμ_ne⟩
    have hpS : (x, μ) ∈ S := ⟨hx, fun m ↦ hμ_ne m.succ⟩
    have h0_res : ∀ a b : Fin (n + 1), veroneseWebResidual Λ u 0 a b x = 0 := fun a b ↦ by
      refine Fin.cases ?_ (fun ma ↦ Fin.cases ?_ (fun mb ↦ ?_) b) a
      · simp [veroneseWebResidual_apply]; ring
      · simp [veroneseWebResidual_apply, coordDeriv2_comm ma.succ 0
          (hu.contDiffAt (hU.mem_nhds hx)) (le_refl 2)]; ring
      · have hmem := hbr ma mb (x, μ) hpS; rw [← hspan_eq (x, μ) hpS] at hmem
        change VectorField.lieBracket ℝ (veroneseLaxOperator Λ u ma.succ)
          (veroneseLaxOperator Λ u mb.succ) (x, μ) ∈ _ at hmem
        rw [lieBracket_veroneseLaxOperator (hu.contDiffAt (hU.mem_nhds hx)) (hu0 x hx)
          (fun r ↦ (hΛ r).differentiableAt) ma.succ mb.succ μ] at hmem
        exact (mul_eq_zero.mp (e0_mem_veroneseLaxOperator_span_eq_zero (hu0 x hx)
          (fun m ↦ hμ_ne m.succ) hmem)).resolve_left
          (div_ne_zero (hμ_ne 0) (pow_ne_zero 2 (hu0 x hx)))
    have hsyz := veroneseWebResidual_syzygy Λ (hu.contDiffAt (hU.mem_nhds hx)) i j k
    rw [h0_res i j, h0_res j k, h0_res k i] at hsyz
    simp only [mul_zero, add_zero] at hsyz
    exact (mul_eq_zero.mp hsyz).resolve_left (hu0 x hx)
  · intro hres ma mb p hp; rw [← hspan_eq p hp]
    change VectorField.lieBracket ℝ (veroneseLaxOperator Λ u ma.succ)
      (veroneseLaxOperator Λ u mb.succ) p ∈ _
    rw [← Prod.eta p, lieBracket_veroneseLaxOperator (hu.contDiffAt (hU.mem_nhds hp.1))
      (hu0 p.1 hp.1) (fun r ↦ (hΛ r).differentiableAt) ma.succ mb.succ p.2,
      hres p.1 hp.1 0 ma.succ mb.succ, mul_zero, zero_smul]
    exact Submodule.zero_mem _

private theorem veroneseOneForm_laxOperator_eq_zero {n : ℕ} {Λ : Fin (n + 1) → ℝ → ℝ}
    {u : (Fin (n + 1) → ℝ) → ℝ} {x : Fin (n + 1) → ℝ}
    (hu0 : coordDeriv 0 u x ≠ 0) (k : Fin (n + 1)) (μ : ℝ) :
    veroneseOneForm Λ u μ x ![(veroneseLaxOperator Λ u k (x, μ)).1] = 0 := by
  rw [veroneseOneForm_apply]
  let p : Fin (n + 1) → ℝ := fun i ↦
    (∏ j ∈ Finset.univ.erase i, (μ - Λ j (x j))) * coordDeriv i u x
  have hterm : ∀ i : Fin (n + 1), p i * (veroneseLaxOperator Λ u k (x, μ)).1 i =
      (if i = 0 then p 0 * ((μ - Λ 0 (x 0)) * (coordDeriv k u x / coordDeriv 0 u x)) else 0) -
        (if i = k then p k * (μ - Λ k (x k)) else 0) := fun i ↦ by
    simp only [veroneseLaxOperator_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, stdBasisVec_def,
      Pi.single_apply]
    by_cases h0 : i = 0
    · subst h0
      by_cases hk : (0 : Fin (n + 1)) = k
      · subst hk; simp only [ite_true]; ring
      · simp only [hk, ite_true, ite_false]; ring
    · by_cases hk : i = k
      · subst hk; simp only [h0, ite_true, ite_false]; ring
      · simp only [h0, hk, ite_false]; ring
  have hprod : (μ - Λ 0 (x 0)) * ∏ j ∈ Finset.univ.erase 0, (μ - Λ j (x j)) =
      (μ - Λ k (x k)) * ∏ j ∈ Finset.univ.erase k, (μ - Λ j (x j)) := by
    rw [Finset.mul_prod_erase Finset.univ (fun j ↦ μ - Λ j (x j)) (Finset.mem_univ 0),
      Finset.mul_prod_erase Finset.univ (fun j ↦ μ - Λ j (x j)) (Finset.mem_univ k)]
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_sub_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, p]
  field_simp [hu0]; linear_combination coordDeriv k u x * hprod

private theorem mem_ker_veroneseOneForm_curryLeft {n : ℕ} (Λ : Fin n → ℝ → ℝ)
    (u : (Fin n → ℝ) → ℝ) (μ : ℝ) (x v : Fin n → ℝ) :
    v ∈ LinearMap.ker (ContinuousAlternatingMap.curryLeft (veroneseOneForm Λ u μ x)).toLinearMap ↔
      veroneseOneForm Λ u μ x ![v] = 0 := by
  rw [LinearMap.mem_ker]
  have hcons : ∀ w : Fin 0 → Fin n → ℝ, Matrix.vecCons v w = ![v] := fun _ ↦ by
    ext a; fin_cases a; rfl
  constructor
  · intro h
    have h0 := congr_arg (fun A : (Fin n → ℝ) [⋀^Fin 0]→L[ℝ] ℝ ↦ A 0) h
    simpa [ContinuousAlternatingMap.curryLeft_apply_apply, hcons] using h0
  · intro h
    ext w
    simpa [ContinuousAlternatingMap.curryLeft_apply_apply, hcons] using h

/-- At a spectral value `μ = Λ k (x k)`, when `u_i(x) ≠ 0` for all `i` and `m ↦ Λ m (x m)` is
injective, `veroneseOneForm Λ u (Λ k (x k)) x` annihilates `v` iff `v k = 0`. -/
theorem ker_veroneseOneForm_at_spectral {n : ℕ} {Λ : Fin n → ℝ → ℝ}
    {u : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hu : ∀ i : Fin n, coordDeriv i u x ≠ 0)
    (hΛ : Function.Injective (fun m : Fin n ↦ Λ m (x m))) (k : Fin n) (v : Fin n → ℝ) :
    veroneseOneForm Λ u (Λ k (x k)) x ![v] = 0 ↔ v k = 0 := by
  rw [veroneseOneForm_apply, Finset.sum_eq_single k (fun i _ hik ↦ by
      rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hik.symm, Finset.mem_univ k⟩) (sub_self _),
        zero_mul, zero_mul]) (fun hk ↦ (hk (Finset.mem_univ k)).elim)]
  have hprod : ∏ j ∈ Finset.univ.erase k, (Λ k (x k) - Λ j (x j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j hj ↦
      sub_ne_zero.mpr fun h ↦ (Finset.mem_erase.mp hj).1 (hΛ h).symm
  rw [mul_eq_zero, or_iff_right (mul_ne_zero hprod (hu k))]

/-- Membership in the spatial span of the Veronese Lax operators at `(x, μ)` is equivalent to
annihilation by the Veronese 1-form `ω_μ(x)`, for every `μ : ℝ` (both generic and spectral). -/
theorem mem_span_veroneseLaxOperator_iff_veroneseOneForm {n : ℕ} {Λ : Fin (n + 1) → ℝ → ℝ}
    {u : (Fin (n + 1) → ℝ) → ℝ} {x : Fin (n + 1) → ℝ}
    (hu : ∀ i : Fin (n + 1), coordDeriv i u x ≠ 0)
    (hΛ : Function.Injective (fun k : Fin (n + 1) ↦ Λ k (x k))) (μ : ℝ)
    (v : Fin (n + 1) → ℝ) :
    v ∈ Submodule.span ℝ
        (Set.range fun i : Fin (n + 1) ↦ (veroneseLaxOperator Λ u i (x, μ)).1) ↔
      veroneseOneForm Λ u μ x ![v] = 0 := by
  let Lspan : Submodule ℝ (Fin (n + 1) → ℝ) :=
    Submodule.span ℝ (Set.range fun i : Fin (n + 1) ↦ (veroneseLaxOperator Λ u i (x, μ)).1)
  let kerω : Submodule ℝ (Fin (n + 1) → ℝ) :=
    LinearMap.ker (ContinuousAlternatingMap.curryLeft (veroneseOneForm Λ u μ x)).toLinearMap
  have hsub : Lspan ≤ kerω := Submodule.span_le.mpr <| by
    rintro _ ⟨k, rfl⟩
    rw [SetLike.mem_coe, mem_ker_veroneseOneForm_curryLeft]
    exact veroneseOneForm_laxOperator_eq_zero (hu 0) k μ
  refine ⟨fun hv ↦ (mem_ker_veroneseOneForm_curryLeft Λ u μ x v).mp (hsub hv), fun hv ↦ ?_⟩
  have hsum_mem : ∀ c : Fin n → ℝ,
      (∑ m : Fin n, c m • (veroneseLaxOperator Λ u m.succ (x, μ)).1) ∈ Lspan := fun c ↦
    Submodule.sum_mem _ fun m _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨m.succ, rfl⟩)
  have hsum_succ : ∀ (c : Fin n → ℝ) (m : Fin n),
      (∑ k : Fin n, c k • (veroneseLaxOperator Λ u k.succ (x, μ)).1) m.succ =
        -(c m * (μ - Λ m.succ (x m.succ))) := fun c m ↦ by
    rw [show (∑ k : Fin n, c k • (veroneseLaxOperator Λ u k.succ (x, μ)).1) =
      (∑ k : Fin n, c k • veroneseLaxOperator Λ u k.succ (x, μ)).1 by simp [Prod.fst_sum]]
    exact veroneseLax_succ_coord Λ u (x, μ) c m
  by_cases hspec : ∃ r' : Fin n, μ = Λ r'.succ (x r'.succ)
  · rcases hspec with ⟨r', hrr⟩
    have hvr : v r'.succ = 0 := (ker_veroneseOneForm_at_spectral hu hΛ r'.succ v).mp (hrr ▸ hv)
    have hμ0 : μ - Λ 0 (x 0) ≠ 0 :=
      sub_ne_zero.mpr fun h ↦ Fin.succ_ne_zero r' (hΛ (hrr.symm.trans h))
    have hμ_ne : ∀ m : Fin n, m ≠ r' → μ - Λ m.succ (x m.succ) ≠ 0 := fun m hmr ↦
      sub_ne_zero.mpr fun h ↦ hmr (Fin.succ_injective _ (hΛ (hrr.symm.trans h)).symm)
    let denom : ℝ := (μ - Λ 0 (x 0)) * (coordDeriv r'.succ u x / coordDeriv 0 u x)
    have hdenom : denom ≠ 0 := mul_ne_zero hμ0 (div_ne_zero (hu r'.succ) (hu 0))
    let S₀ : ℝ := ∑ m ∈ Finset.univ.erase r', -(v m.succ / (μ - Λ m.succ (x m.succ))) *
      ((μ - Λ 0 (x 0)) * (coordDeriv m.succ u x / coordDeriv 0 u x))
    let c : Fin n → ℝ := fun m ↦
      if m = r' then (v 0 - S₀) / denom else -(v m.succ / (μ - Λ m.succ (x m.succ)))
    let w : Fin (n + 1) → ℝ := ∑ m : Fin n, c m • (veroneseLaxOperator Λ u m.succ (x, μ)).1
    have hw_eq : w = v := by
      ext i; refine Fin.cases ?_ (fun m ↦ ?_) i
      · have h0_term : ∀ m : Fin n, (c m • (veroneseLaxOperator Λ u m.succ (x, μ)).1) 0 =
            c m * ((μ - Λ 0 (x 0)) * (coordDeriv m.succ u x / coordDeriv 0 u x)) := fun m ↦ by
          simp [veroneseLaxOperator_apply, stdBasisVec_apply_ne (Fin.succ_ne_zero m).symm]
        simp only [w, Finset.sum_apply, h0_term]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r')]
        have hS₀ : (∑ m ∈ Finset.univ.erase r', c m *
            ((μ - Λ 0 (x 0)) * (coordDeriv m.succ u x / coordDeriv 0 u x))) = S₀ := by
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          dsimp only [c]
          rw [ite_eq_right_iff.mpr fun h ↦ ((Finset.mem_erase.mp hm).1 h).elim]
        have hc0 : c r' = (v 0 - S₀) / denom := ite_eq_left_iff.mpr fun h ↦ (h rfl).elim
        rw [hS₀, hc0]
        change ((v 0 - S₀) / denom) * denom + S₀ = v 0
        field_simp [hdenom]; ring
      · dsimp only [w]; rw [hsum_succ c m]
        by_cases hmr : m = r'
        · subst hmr; simp [hrr, hvr]
        · dsimp only [c]; rw [ite_eq_right_iff.mpr fun h ↦ (hmr h).elim]
          have hm := hμ_ne m hmr; field_simp [hm]
    exact hw_eq ▸ hsum_mem c
  · push Not at hspec
    have hμ_succ : ∀ m : Fin n, μ - Λ m.succ (x m.succ) ≠ 0 := fun m ↦ sub_ne_zero.mpr (hspec m)
    let c : Fin n → ℝ := fun m ↦ -(v m.succ / (μ - Λ m.succ (x m.succ)))
    let w : Fin (n + 1) → ℝ := ∑ m : Fin n, c m • (veroneseLaxOperator Λ u m.succ (x, μ)).1
    have hw_succ : ∀ m : Fin n, w m.succ = v m.succ := fun m ↦ by
      dsimp only [w]; rw [hsum_succ c m]
      have hm := hμ_succ m; dsimp only [c]; field_simp [hm]
    have hvw_zero := (mem_ker_veroneseOneForm_curryLeft Λ u μ x (v - w)).mp
      (kerω.sub_mem ((mem_ker_veroneseOneForm_curryLeft Λ u μ x v).mpr hv) (hsub (hsum_mem c)))
    rw [veroneseOneForm_apply, Fin.sum_univ_succ,
      Finset.sum_eq_zero fun m _ ↦ by simp [Pi.sub_apply, hw_succ m], add_zero] at hvw_zero
    have hprod0 : ∏ j ∈ Finset.univ.erase (0 : Fin (n + 1)), (μ - Λ j (x j)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j hj ↦ Fin.cases
        (fun h ↦ ((Finset.mem_erase.mp h).1 rfl).elim) (fun m _ ↦ hμ_succ m) j hj
    have hv0 : v 0 - w 0 = 0 := (mul_eq_zero.mp hvw_zero).resolve_left (mul_ne_zero hprod0 (hu 0))
    have hw_eq : w = v := by ext i; refine Fin.cases (by linarith) (fun m ↦ hw_succ m) i
    exact hw_eq ▸ hsum_mem c

/-- The spatial span of the Veronese Lax operators at `(x, μ)` equals the kernel of
`veroneseOneForm Λ u μ x` for every `μ : ℝ`, whenever `u_i(x) ≠ 0` and `k ↦ Λ_k(x^k)` is
injective. -/
theorem span_veroneseLaxOperator_eq_ker_veroneseOneForm {n : ℕ} {Λ : Fin (n + 1) → ℝ → ℝ}
    {u : (Fin (n + 1) → ℝ) → ℝ} {x : Fin (n + 1) → ℝ}
    (hu : ∀ i : Fin (n + 1), coordDeriv i u x ≠ 0)
    (hΛ : Function.Injective (fun k : Fin (n + 1) ↦ Λ k (x k))) (μ : ℝ) :
    Submodule.span ℝ (Set.range fun i : Fin (n + 1) ↦ (veroneseLaxOperator Λ u i (x, μ)).1) =
      LinearMap.ker (ContinuousAlternatingMap.curryLeft (veroneseOneForm Λ u μ x)).toLinearMap := by
  ext v
  rw [mem_span_veroneseLaxOperator_iff_veroneseOneForm hu hΛ μ v, mem_ker_veroneseOneForm_curryLeft]

/-- Spectral foliation tangency for `veroneseLaxOperator`: at `μ = Λ k (x k)`, the spatial span
of the Veronese Lax operators equals the coordinate hyperplane `ker(dx^k)`. -/
theorem veroneseLaxOperator_span_at_spectral {n : ℕ} {Λ : Fin (n + 1) → ℝ → ℝ}
    {u : (Fin (n + 1) → ℝ) → ℝ} {x : Fin (n + 1) → ℝ}
    (hu : ∀ i : Fin (n + 1), coordDeriv i u x ≠ 0)
    (hΛ : Function.Injective (fun m : Fin (n + 1) ↦ Λ m (x m))) (k : Fin (n + 1)) :
    Submodule.span ℝ
        (Set.range fun i : Fin (n + 1) ↦ (veroneseLaxOperator Λ u i (x, Λ k (x k))).1) =
      LinearMap.ker (LinearMap.proj (R := ℝ) (ι := Fin (n + 1)) (φ := fun _ ↦ ℝ) k) := by
  ext v
  rw [mem_span_veroneseLaxOperator_iff_veroneseOneForm hu hΛ (Λ k (x k)) v,
    ker_veroneseOneForm_at_spectral hu hΛ k v, LinearMap.mem_ker, LinearMap.proj_apply]

/-- Nijenhuis point-transformation identity for Veronese webs: pulling `v` back along
`x ↦ (Λ_1(x^1), ..., Λ_n(x^n))` multiplies `veroneseWebResidual` by `Λ_i' Λ_j' Λ_k'`, reducing `Λ`
to `Λ_m(t) = t` wherever `Λ_m' ≠ 0`. -/
theorem veroneseWebResidual_comp_diag {n : ℕ} {Λ : Fin n → ℝ → ℝ} {v : (Fin n → ℝ) → ℝ}
    {x : Fin n → ℝ} (hv : ContDiffAt ℝ 2 v (fun m ↦ Λ m (x m)))
    (hΛ : ∀ m, ContDiffAt ℝ 2 (Λ m) (x m)) (i j k : Fin n) :
    veroneseWebResidual Λ (fun y ↦ v (fun m ↦ Λ m (y m))) i j k x =
      deriv (Λ i) (x i) * deriv (Λ j) (x j) * deriv (Λ k) (x k) *
        veroneseWebResidual (fun _ t ↦ t) v i j k (fun m ↦ Λ m (x m)) := by
  let Φ : (Fin n → ℝ) → (Fin n → ℝ) := fun y m ↦ Λ m (y m)
  have hΦ_cd : ContDiffAt ℝ 2 Φ x :=
    contDiffAt_pi.mpr fun m ↦ (hΛ m).comp x (coordProj m).contDiff.contDiffAt
  have hu_cd : ContDiffAt ℝ 2 (v ∘ Φ) x := hv.comp x hΦ_cd
  change veroneseWebResidual Λ (v ∘ Φ) i j k x = _
  by_cases hij : i = j
  · subst hij; rw [veroneseWebResidual_apply, veroneseWebResidual_apply]; ring
  by_cases hik : i = k
  · subst hik; rw [veroneseWebResidual_apply, veroneseWebResidual_apply,
      coordDeriv2_comm j i hu_cd (le_refl 2), coordDeriv2_comm j i hv (le_refl 2)]; ring
  by_cases hjk : j = k
  · subst hjk; rw [veroneseWebResidual_apply, veroneseWebResidual_apply]; ring
  have hΦ_fd : ∀ y : Fin n → ℝ, (∀ m, DifferentiableAt ℝ (Λ m) (y m)) →
      HasFDerivAt Φ (ContinuousLinearMap.pi fun m ↦ deriv (Λ m) (y m) • coordProj m) y :=
    fun y hy ↦ hasFDerivAt_pi.mpr fun m ↦
      (hy m).hasDerivAt.comp_hasFDerivAt y (coordProj m).hasFDerivAt
  have hcd1 : ∀ (g : (Fin n → ℝ) → ℝ) (a : Fin n) (y : Fin n → ℝ), DifferentiableAt ℝ g (Φ y) →
      (∀ m, DifferentiableAt ℝ (Λ m) (y m)) →
      coordDeriv a (g ∘ Φ) y = deriv (Λ a) (y a) * coordDeriv a g (Φ y) := fun g a y hgy hΛy ↦ by
    rw [coordDeriv_of_hasFDerivAt a (hgy.hasFDerivAt.comp y (hΦ_fd y hΛy))]
    have hvec : (ContinuousLinearMap.pi fun m ↦ deriv (Λ m) (y m) • coordProj m) (stdBasisVec a) =
        deriv (Λ a) (y a) • stdBasisVec a := by
      ext m; simp only [ContinuousLinearMap.pi_apply, smul_apply, ContinuousLinearMap.proj_apply,
        Pi.smul_apply, smul_eq_mul]
      by_cases hma : m = a
      · subst hma; simp
      · simp [stdBasisVec_apply_ne hma]
    rw [ContinuousLinearMap.comp_apply, hvec, map_smul, smul_eq_mul, coordDeriv_def]
  have hΛ_diff : ∀ m, DifferentiableAt ℝ (Λ m) (x m) := fun m ↦ (hΛ m).differentiableAt two_ne_zero
  have hcd2 : ∀ a b : Fin n, a ≠ b → coordDeriv2 a b (v ∘ Φ) x =
      deriv (Λ a) (x a) * deriv (Λ b) (x b) * coordDeriv2 a b v (Φ x) := fun a b hab ↦ by
    have hev : coordDeriv a (v ∘ Φ) =ᶠ[𝓝 x]
        fun y ↦ deriv (Λ a) (y a) * (coordDeriv a v ∘ Φ) y := by
      filter_upwards [hΦ_cd.continuousAt.eventually (hv.eventually (by simp)),
        Filter.eventually_all.mpr fun m ↦ (coordProj m).continuous.continuousAt.eventually
          ((hΛ m).eventually (by simp))] with y hvy hΛy using
        hcd1 v a y (hvy.differentiableAt two_ne_zero) (fun m ↦ (hΛy m).differentiableAt two_ne_zero)
    have hdΛa : DifferentiableAt ℝ (deriv (Λ a)) (x a) := by
      have h1 : ContDiffAt ℝ 1 (fun t : ℝ ↦ fderiv ℝ (Λ a) t (1 : ℝ)) (x a) :=
        (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt.comp (x a)
          ((hΛ a).fderiv_right (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2))
      simpa only [fderiv_apply_one_eq_deriv] using h1.differentiableAt one_ne_zero
    have hdva : DifferentiableAt ℝ (coordDeriv a v) (Φ x) := differentiableAt_coordDeriv a hv
    rw [coordDeriv2_def, coordDeriv_congr_nhds b hev, coordDeriv_mul b
        (differentiableAt_comp_coord a hdΛa) (hdva.comp x (hΦ_fd x hΛ_diff).differentiableAt),
      coordDeriv_comp_coord b a hdΛa, ite_eq_right_iff.mpr fun h ↦ (hab h).elim,
      zero_mul, zero_add]
    change deriv (Λ a) (x a) * coordDeriv b ((coordDeriv a v) ∘ Φ) x = _
    rw [hcd1 (coordDeriv a v) b x hdva hΛ_diff, ← coordDeriv2_def]; ring
  rw [veroneseWebResidual_apply, veroneseWebResidual_apply,
    hcd1 v i x (hv.differentiableAt two_ne_zero) hΛ_diff,
    hcd1 v j x (hv.differentiableAt two_ne_zero) hΛ_diff,
    hcd1 v k x (hv.differentiableAt two_ne_zero) hΛ_diff,
    hcd2 i j hij, hcd2 j k hjk, hcd2 i k hik]
  dsimp only [Φ]; ring

/-- Printed Veronese web expression `(Λ_i - Λ_j) u_k u_{ij} + (Λ_k - Λ_i) u_j u_{jk} +
(Λ_j - Λ_k) u_k u_{ij}` recording the repeated-index typo. -/
noncomputable def printedVeroneseResidual {n : ℕ} (Λ : Fin n → ℝ → ℝ) (u : (Fin n → ℝ) → ℝ)
    (i j k : Fin n) (x : Fin n → ℝ) : ℝ :=
  (Λ i (x i) - Λ j (x j)) * coordDeriv k u x * coordDeriv2 i j u x +
    (Λ k (x k) - Λ i (x i)) * coordDeriv j u x * coordDeriv2 j k u x +
    (Λ j (x j) - Λ k (x k)) * coordDeriv k u x * coordDeriv2 i j u x

/-- Unapplied definitional equation for `printedVeroneseResidual`. -/
theorem printedVeroneseResidual_def {n : ℕ} (Λ : Fin n → ℝ → ℝ) (u : (Fin n → ℝ) → ℝ)
    (i j k : Fin n) :
    printedVeroneseResidual Λ u i j k = fun x ↦
      (Λ i (x i) - Λ j (x j)) * coordDeriv k u x * coordDeriv2 i j u x +
        (Λ k (x k) - Λ i (x i)) * coordDeriv j u x * coordDeriv2 j k u x +
        (Λ j (x j) - Λ k (x k)) * coordDeriv k u x * coordDeriv2 i j u x := by rfl

/-- Pointwise evaluation formula for `printedVeroneseResidual`. -/
@[simp]
theorem printedVeroneseResidual_apply {n : ℕ} (Λ : Fin n → ℝ → ℝ) (u : (Fin n → ℝ) → ℝ)
    (i j k : Fin n) (x : Fin n → ℝ) :
    printedVeroneseResidual Λ u i j k x =
      (Λ i (x i) - Λ j (x j)) * coordDeriv k u x * coordDeriv2 i j u x +
        (Λ k (x k) - Λ i (x i)) * coordDeriv j u x * coordDeriv2 j k u x +
        (Λ j (x j) - Λ k (x k)) * coordDeriv k u x * coordDeriv2 i j u x := by rfl

/-- Counterexample to the printed Veronese web PDE: for `n = 3`, `Λ = (1, 2, 3)`, and
`u(x) = exp(x^1 + 2 x^2 + x^3)`, `u` is smooth with strictly positive partials and satisfies
`dω_μ ∧ ω_μ = 0`, `veroneseWebResidual = 0`, and `IsLaxSolutionOn` away from the spectral poles,
whereas `printedVeroneseResidual Λ u 0 1 2 0 = 4 ≠ 0`. -/
theorem printedVeroneseResidual_counterexample :
    let Λ : Fin 3 → ℝ → ℝ := ![fun _ ↦ 1, fun _ ↦ 2, fun _ ↦ 3]
    let u : (Fin 3 → ℝ) → ℝ := fun x ↦ Real.exp (x 0 + 2 * x 1 + x 2)
    ContDiff ℝ ∞ u ∧
      (∀ x : Fin 3 → ℝ, ∀ i : Fin 3, 0 < coordDeriv i u x) ∧
      (∀ x : Fin 3 → ℝ, ∀ μ : ℝ,
        ContinuousAlternatingMap.wedge (extDeriv (veroneseOneForm Λ u μ) x)
          (veroneseOneForm Λ u μ x) = 0) ∧
      (∀ x : Fin 3 → ℝ, ∀ i j k : Fin 3, veroneseWebResidual Λ u i j k x = 0) ∧
      IsLaxSolutionOn 𝓘(ℝ, (Fin 3 → ℝ) × ℝ) Prod.fst (U := fun _ ↦ ℝ)
        (fun i s ↦ veroneseBundleLaxOperator Λ i s) u
        {p : (Fin 3 → ℝ) × ℝ | p.1 ∈ Set.univ ∧ ∀ m : Fin 2, p.2 - Λ m.succ (p.1 m.succ) ≠ 0} ∧
      printedVeroneseResidual Λ u 0 1 2 0 = 4 := by
  intro Λ u
  let L : (Fin 3 → ℝ) →L[ℝ] ℝ := coordProj 0 + (2 : ℝ) • coordProj 1 + coordProj 2
  have hc : ∀ i : Fin 3, L (stdBasisVec i) = (![1, 2, 1] : Fin 3 → ℝ) i := fun i ↦ by
    fin_cases i <;> simp [L, stdBasisVec_def]
  have hu_eq : u = Real.exp ∘ L := by ext y; simp [u, L]
  have hd1 : ∀ (i : Fin 3) (x : Fin 3 → ℝ),
      coordDeriv i u x = (![1, 2, 1] : Fin 3 → ℝ) i * Real.exp (L x) := fun i x ↦ by
    rw [hu_eq, coordDeriv_of_hasFDerivAt i
      ((Real.hasDerivAt_exp (L x)).comp_hasFDerivAt x L.hasFDerivAt),
      smul_apply, smul_eq_mul, hc i, mul_comm]
  have hd2 : ∀ (i j : Fin 3) (x : Fin 3 → ℝ), coordDeriv2 i j u x =
      (![1, 2, 1] : Fin 3 → ℝ) i * (![1, 2, 1] : Fin 3 → ℝ) j * Real.exp (L x) := fun i j x ↦ by
    rw [coordDeriv2_def, show coordDeriv i u = fun y ↦ (![1, 2, 1] : Fin 3 → ℝ) i * Real.exp (L y)
      from funext (hd1 i)]
    have hfd : HasFDerivAt (fun y ↦ (![1, 2, 1] : Fin 3 → ℝ) i * Real.exp (L y))
        (((![1, 2, 1] : Fin 3 → ℝ) i * Real.exp (L x)) • L) x := by
      simpa [smul_smul, mul_assoc] using ((Real.hasDerivAt_exp (L x)).comp_hasFDerivAt x
        L.hasFDerivAt).const_mul ((![1, 2, 1] : Fin 3 → ℝ) i)
    rw [coordDeriv_of_hasFDerivAt j hfd, smul_apply, smul_eq_mul, hc j]; ring
  have hu_smooth : ContDiff ℝ ∞ u := by fun_prop
  have hpos : ∀ x : Fin 3 → ℝ, ∀ i : Fin 3, 0 < coordDeriv i u x := fun x i ↦ by
    rw [hd1 i x]; exact mul_pos (by fin_cases i <;> norm_num) (Real.exp_pos _)
  have hres : ∀ x : Fin 3 → ℝ, ∀ i j k : Fin 3, veroneseWebResidual Λ u i j k x = 0 :=
    fun x i j k ↦ by rw [veroneseWebResidual_apply, hd1, hd1, hd1, hd2, hd2, hd2]; ring
  refine ⟨hu_smooth, hpos, fun x μ ↦ (veroneseOneForm_integrable_iff
      (hu_smooth.contDiffAt.of_le (by norm_num : (2 : ℕ∞ω) ≤ ∞))
      (fun r ↦ by fin_cases r <;> simp [Λ])).mpr (hres x) μ, hres,
    (isLaxSolutionOn_veroneseBundleLaxOperator_iff isOpen_univ
      (hu_smooth.of_le (by norm_num : (2 : ℕ∞ω) ≤ ∞)).contDiffOn
      (fun x _ ↦ (hpos x 0).ne') (fun r ↦ by fin_cases r <;> simp [Λ])).mpr (fun x _ ↦ hres x),
    ?_⟩
  rw [printedVeroneseResidual_apply, hd1, hd1, hd2, hd2, map_zero L, Real.exp_zero]; norm_num [Λ]

end VeroneseWebs

end Papers.arxiv_2212_11013
