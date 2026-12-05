module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhehui Liang, Sergei Treil, "A Dynamical
   System Approach to the Inverse Spectral Problem for Hankel Operators: A Model Case",
   arXiv:2203.10650 (v1), https://arxiv.org/abs/2203.10650. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.WeakOperatorTopology
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Asymptotic Stability, Eigenvalue Predicates, Triples, and Intertwining Sequences

Shared spectral and operator-theoretic predicates for the inverse spectral problem for compact
self-adjoint Hankel operators, following Sections 1, 2.1, 3, and 4 of Zhehui Liang and Sergei
Treil, *A dynamical system approach to the inverse spectral problem for Hankel operators: a model
case* (`arXiv:2203.10650v1`), proved under standard Lean axioms.

## Main declarations

* **Stability, strict contractions, and cyclic vectors**: `IsAsymptoticallyStable`,
  `IsWeaklyAsymptoticallyStable`, `IsStrictContraction`, `IsCyclicVector`,
  `isWeaklyAsymptoticallyStable_iff_wot`, `isCyclicVector_iff_forall_inner_eq_zero`.
* **Eigenvalues and unitary equivalence of triples $(R, R_1, p)$**: `HasNonzeroEigenvalues`,
  `HasSimpleNonzeroEigenvalues`, `AreTriplesUnitarilyEquivalent`.
* **Intertwining eigenvalue sequences**: `IsIntertwiningPair` and its monotonicity, disjointness,
  injectivity, shift, and gap-summability lemmas.

## Source correspondence

* Section 1, Equation : `IsIntertwiningPair` and its monotonicity,
  disjointness, injectivity, shift, and summability lemmas.
* Sections 1 & 4 (eigenvalues and unitary equivalence of triples $(R, R_1, p)$):
  `HasNonzeroEigenvalues`, `HasSimpleNonzeroEigenvalues`, `AreTriplesUnitarilyEquivalent`.
* Section 2.1 & Section 3 (asymptotic stability, strict contractions, cyclic vectors):
  `IsAsymptoticallyStable`, `IsWeaklyAsymptoticallyStable`, `IsStrictContraction`,
  `IsCyclicVector`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2203_10650

open ContinuousLinearMap Filter
open scoped InnerProduct InnerProductSpace Topology

/-! ### Asymptotic stability, strict contractions, and cyclic vectors -/

section StabilityContractionCyclic
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A bounded operator `T` on a complex Hilbert space `H` is *asymptotically stable* if `T ^ n → 0`
in the strong operator topology as `n → ∞`, i.e. `‖(T ^ n) x‖ → 0` for every `x : H`. -/
def IsAsymptoticallyStable (T : H →L[ℂ] H) : Prop :=
  ∀ x : H, Tendsto (fun n : ℕ ↦ ‖(T ^ n) x‖) atTop (𝓝 0)

theorem isAsymptoticallyStable_def (T : H →L[ℂ] H) :
    IsAsymptoticallyStable T = ∀ x : H, Tendsto (fun n : ℕ ↦ ‖(T ^ n) x‖) atTop (𝓝 0) := by rfl

@[simp, grind =]
theorem isAsymptoticallyStable_iff {T : H →L[ℂ] H} :
    IsAsymptoticallyStable T ↔ ∀ x : H, Tendsto (fun n : ℕ ↦ ‖(T ^ n) x‖) atTop (𝓝 0) := by rfl

/-- Strong-operator vector-limit characterization of `IsAsymptoticallyStable`. -/
theorem isAsymptoticallyStable_iff_tendsto {T : H →L[ℂ] H} :
    IsAsymptoticallyStable T ↔ ∀ x : H, Tendsto (fun n : ℕ ↦ (T ^ n) x) atTop (𝓝 0) :=
  forall_congr' fun _ ↦ tendsto_zero_iff_norm_tendsto_zero.symm

/-- A bounded operator `T` on a complex Hilbert space `H` is *weakly asymptotically stable* if
`⟪y, (T ^ n) x⟫_ℂ → 0` as `n → ∞` for all `x, y : H`. -/
def IsWeaklyAsymptoticallyStable (T : H →L[ℂ] H) : Prop :=
  ∀ x y : H, Tendsto (fun n : ℕ ↦ ⟪y, (T ^ n) x⟫_ℂ) atTop (𝓝 0)

theorem isWeaklyAsymptoticallyStable_def (T : H →L[ℂ] H) :
    IsWeaklyAsymptoticallyStable T =
      ∀ x y : H, Tendsto (fun n : ℕ ↦ ⟪y, (T ^ n) x⟫_ℂ) atTop (𝓝 0) := by rfl

@[simp, grind =]
theorem isWeaklyAsymptoticallyStable_iff {T : H →L[ℂ] H} :
    IsWeaklyAsymptoticallyStable T ↔
      ∀ x y : H, Tendsto (fun n : ℕ ↦ ⟪y, (T ^ n) x⟫_ℂ) atTop (𝓝 0) := by rfl

/-- Every strongly asymptotically stable operator is weakly asymptotically stable. -/
theorem IsAsymptoticallyStable.isWeaklyAsymptoticallyStable
    {T : H →L[ℂ] H} (hT : IsAsymptoticallyStable T) : IsWeaklyAsymptoticallyStable T := fun x y ↦ by
  have hcont : Tendsto (fun w : H ↦ ⟪y, w⟫_ℂ) (𝓝 0) (𝓝 0) := by
    simpa only [coe_innerSL_apply, inner_zero_right] using (innerSL ℂ y).continuous.tendsto 0
  exact hcont.comp ((isAsymptoticallyStable_iff_tendsto.mp hT) x)

/-- A bounded operator `T` on a complex Hilbert space `H` is a *strict contraction* (or *pure
contraction*) if `‖T x‖ < ‖x‖` for every nonzero `x : H`. -/
def IsStrictContraction (T : H →L[ℂ] H) : Prop := ∀ x : H, x ≠ 0 → ‖T x‖ < ‖x‖

theorem isStrictContraction_def (T : H →L[ℂ] H) :
    IsStrictContraction T = ∀ x : H, x ≠ 0 → ‖T x‖ < ‖x‖ := by rfl

@[simp, grind =]
theorem isStrictContraction_iff {T : H →L[ℂ] H} :
    IsStrictContraction T ↔ ∀ x : H, x ≠ 0 → ‖T x‖ < ‖x‖ := by rfl

theorem IsStrictContraction.norm_lt {T : H →L[ℂ] H} (hT : IsStrictContraction T)
    {x : H} (hx : x ≠ 0) : ‖T x‖ < ‖x‖ := hT x hx

/-- A strict contraction is non-expansive on all vectors: `‖T x‖ ≤ ‖x‖`. -/
theorem IsStrictContraction.norm_le {T : H →L[ℂ] H} (hT : IsStrictContraction T) (x : H) :
    ‖T x‖ ≤ ‖x‖ := by
  by_cases hx : x = 0 <;> [simp [hx]; exact (hT x hx).le]

/-- Every strict contraction has operator norm at most `1`. -/
theorem IsStrictContraction.opNorm_le_one {T : H →L[ℂ] H} (hT : IsStrictContraction T) :
    ‖T‖ ≤ 1 :=
  opNorm_le_bound _ zero_le_one fun x ↦ by rw [one_mul]; exact hT.norm_le x

/-- A vector `p : H` is a *cyclic vector* for `T : H →L[ℂ] H` if the linear span of the orbit
`{(T ^ n) p | n : ℕ}` is dense in `H`. -/
def IsCyclicVector (T : H →L[ℂ] H) (p : H) : Prop :=
  (Submodule.span ℂ (Set.range fun n : ℕ ↦ (T ^ n) p)).topologicalClosure = ⊤

theorem isCyclicVector_def (T : H →L[ℂ] H) (p : H) :
    IsCyclicVector T p =
      ((Submodule.span ℂ (Set.range fun n : ℕ ↦ (T ^ n) p)).topologicalClosure = ⊤) := by rfl

@[simp, grind =]
theorem isCyclicVector_iff {T : H →L[ℂ] H} {p : H} :
    IsCyclicVector T p ↔
      (Submodule.span ℂ (Set.range fun n : ℕ ↦ (T ^ n) p)).topologicalClosure = ⊤ := by rfl
end StabilityContractionCyclic

section CompleteWOTAndCyclic
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- On a complete complex Hilbert space, `T` is weakly asymptotically stable if and only if
`T ^ n → 0` in the weak operator topology `H →WOT[ℂ] H`. -/
theorem isWeaklyAsymptoticallyStable_iff_wot {T : H →L[ℂ] H} :
    IsWeaklyAsymptoticallyStable T ↔
      Tendsto (fun n : ℕ ↦ ContinuousLinearMapWOT.ofCLM (T ^ n)) atTop (𝓝 0) := by
  rw [ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto,
    isWeaklyAsymptoticallyStable_iff]
  refine forall_congr' fun x ↦ forall_congr' fun y ↦ ?_
  have hzero : ⟪y, (0 : H →WOT[ℂ] H) x⟫_ℂ = 0 := inner_zero_right y
  rw [hzero]; rfl

/-- Orthogonal-complement characterization of a cyclic vector on a complete complex Hilbert
space. -/
theorem isCyclicVector_iff_forall_inner_eq_zero {T : H →L[ℂ] H} {p : H} :
    IsCyclicVector T p ↔ ∀ x : H, (∀ n : ℕ, ⟪(T ^ n) p, x⟫_ℂ = 0) → x = 0 := by
  rw [isCyclicVector_iff, Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  refine forall_congr' fun x ↦ imp_congr ?_ Iff.rfl
  rw [Submodule.mem_orthogonal]
  refine ⟨fun hx n ↦ hx ((T ^ n) p) (Submodule.subset_span ⟨n, rfl⟩), fun h u hu ↦ ?_⟩
  refine Submodule.span_induction ?_ (inner_zero_left x)
    (fun _ _ _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
    (fun _ _ _ ha ↦ by rw [inner_smul_left, ha, mul_zero]) hu
  rintro _ ⟨n, rfl⟩; exact h n
end CompleteWOTAndCyclic

/-! ### Eigenvalue predicates and unitary equivalence of operator triples -/

section EigenvaluesAndTriples
variable {H H' H'' : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
  [NormedAddCommGroup H''] [InnerProductSpace ℂ H'']

private lemma hasEigenvalue_iff_of_eigenspaceEquiv {S : Module.End ℂ H} {S' : Module.End ℂ H'}
    {z : ℂ} (e : S.eigenspace z ≃ₗ[ℂ] S'.eigenspace z) :
    S'.HasEigenvalue z ↔ S.HasEigenvalue z := by
  rw [Module.End.hasEigenvalue_iff, Module.End.hasEigenvalue_iff, Submodule.ne_bot_iff,
    Submodule.ne_bot_iff]
  refine ⟨fun ⟨y, hy, hy0⟩ ↦ ⟨(e.symm ⟨y, hy⟩).1, (e.symm ⟨y, hy⟩).2, fun h0 ↦ hy0 <|
      congrArg Subtype.val (e.symm.injective ((Subtype.ext h0).trans (map_zero e.symm).symm))⟩,
    fun ⟨x, hx, hx0⟩ ↦ ⟨(e ⟨x, hx⟩).1, (e ⟨x, hx⟩).2, fun h0 ↦ hx0 <|
      congrArg Subtype.val (e.injective ((Subtype.ext h0).trans (map_zero e).symm))⟩⟩

private def eigenspaceConjLinearEquiv (U : H ≃ₗᵢ[ℂ] H') (T : H →L[ℂ] H) (z : ℂ) :
    Module.End.eigenspace (T : Module.End ℂ H) z ≃ₗ[ℂ]
      Module.End.eigenspace (((U : H →L[ℂ] H') ∘L T ∘L (U.symm : H' →L[ℂ] H)) : Module.End ℂ H')
        z :=
  LinearEquiv.ofLinearMap
    { toFun := fun x ↦ ⟨U x.1, by
        rw [Module.End.mem_eigenspace_iff]
        have hx := Module.End.mem_eigenspace_iff.mp x.2
        change U (T (U.symm (U x.1))) = z • U x.1
        rw [U.symm_apply_apply, ← map_smul U z x.1]; exact congrArg U hx⟩
      map_add' := fun x y ↦ Subtype.ext (map_add U x.1 y.1)
      map_smul' := fun c x ↦ Subtype.ext (map_smul U c x.1) }
    { toFun := fun y ↦ ⟨U.symm y.1, by
        rw [Module.End.mem_eigenspace_iff]
        have hy : U (T (U.symm y.1)) = z • y.1 := Module.End.mem_eigenspace_iff.mp y.2
        have hy' := congrArg U.symm hy
        rw [U.symm_apply_apply, map_smul] at hy'; exact hy'⟩
      map_add' := fun x y ↦ Subtype.ext (map_add U.symm x.1 y.1)
      map_smul' := fun c x ↦ Subtype.ext (map_smul U.symm c x.1) }
    (by ext y; exact U.apply_symm_apply y.1)
    (by ext x; exact U.symm_apply_apply x.1)

/-- The nonzero eigenvalues of `T : H →L[ℂ] H` coincide with `(lam n)_{n : ℕ}` if for every
nonzero `z : ℂ`, `z` is an eigenvalue of `T` if and only if `z = lam n` for some `n : ℕ`. -/
def HasNonzeroEigenvalues (T : H →L[ℂ] H) (lam : ℕ → ℝ) : Prop :=
  ∀ z : ℂ, z ≠ 0 → (Module.End.HasEigenvalue (T : Module.End ℂ H) z ↔ ∃ n : ℕ, z = (lam n : ℂ))

theorem hasNonzeroEigenvalues_def (T : H →L[ℂ] H) (lam : ℕ → ℝ) :
    HasNonzeroEigenvalues T lam =
      ∀ z : ℂ, z ≠ 0 →
        (Module.End.HasEigenvalue (T : Module.End ℂ H) z ↔ ∃ n : ℕ, z = (lam n : ℂ)) := by rfl

@[simp, grind =]
theorem hasNonzeroEigenvalues_iff {T : H →L[ℂ] H} {lam : ℕ → ℝ} :
    HasNonzeroEigenvalues T lam ↔
      ∀ z : ℂ, z ≠ 0 →
        (Module.End.HasEigenvalue (T : Module.End ℂ H) z ↔ ∃ n : ℕ, z = (lam n : ℂ)) := by rfl

/-- Having nonzero eigenvalues `(lam n)_{n : ℕ}` is invariant under unitary conjugation. -/
theorem hasNonzeroEigenvalues_conj_iff {T : H →L[ℂ] H} {lam : ℕ → ℝ} (U : H ≃ₗᵢ[ℂ] H') :
    HasNonzeroEigenvalues ((U : H →L[ℂ] H') ∘L T ∘L (U.symm : H' →L[ℂ] H)) lam ↔
      HasNonzeroEigenvalues T lam :=
  forall_congr' fun z ↦ imp_congr_right fun _ ↦
    iff_congr (hasEigenvalue_iff_of_eigenspaceEquiv (eigenspaceConjLinearEquiv U T z)) Iff.rfl

/-- The nonzero eigenvalues of `T : H →L[ℂ] H` are *simple* and coincide with `(lam n)_{n : ℕ}` if
`HasNonzeroEigenvalues T lam` and every nonzero eigenvalue of `T` has geometric multiplicity `1`. -/
def HasSimpleNonzeroEigenvalues (T : H →L[ℂ] H) (lam : ℕ → ℝ) : Prop :=
  HasNonzeroEigenvalues T lam ∧
    ∀ z : ℂ, z ≠ 0 → Module.End.HasEigenvalue (T : Module.End ℂ H) z →
      Module.finrank ℂ (Module.End.eigenspace (T : Module.End ℂ H) z) = 1

theorem hasSimpleNonzeroEigenvalues_def (T : H →L[ℂ] H) (lam : ℕ → ℝ) :
    HasSimpleNonzeroEigenvalues T lam =
      (HasNonzeroEigenvalues T lam ∧
        ∀ z : ℂ, z ≠ 0 → Module.End.HasEigenvalue (T : Module.End ℂ H) z →
          Module.finrank ℂ (Module.End.eigenspace (T : Module.End ℂ H) z) = 1) := by rfl

@[simp, grind =]
theorem hasSimpleNonzeroEigenvalues_iff {T : H →L[ℂ] H} {lam : ℕ → ℝ} :
    HasSimpleNonzeroEigenvalues T lam ↔
      HasNonzeroEigenvalues T lam ∧
        ∀ z : ℂ, z ≠ 0 → Module.End.HasEigenvalue (T : Module.End ℂ H) z →
          Module.finrank ℂ (Module.End.eigenspace (T : Module.End ℂ H) z) = 1 := by rfl

theorem HasSimpleNonzeroEigenvalues.hasNonzeroEigenvalues
    {T : H →L[ℂ] H} {lam : ℕ → ℝ} (h : HasSimpleNonzeroEigenvalues T lam) :
    HasNonzeroEigenvalues T lam := h.1

theorem HasSimpleNonzeroEigenvalues.finrank_eigenspace_eq_one
    {T : H →L[ℂ] H} {lam : ℕ → ℝ} (h : HasSimpleNonzeroEigenvalues T lam)
    {z : ℂ} (hz : z ≠ 0) (heig : Module.End.HasEigenvalue (T : Module.End ℂ H) z) :
    Module.finrank ℂ (Module.End.eigenspace (T : Module.End ℂ H) z) = 1 := h.2 z hz heig

/-- Having simple nonzero eigenvalues `(lam n)_{n : ℕ}` is invariant under unitary conjugation. -/
theorem hasSimpleNonzeroEigenvalues_conj_iff {T : H →L[ℂ] H} {lam : ℕ → ℝ} (U : H ≃ₗᵢ[ℂ] H') :
    HasSimpleNonzeroEigenvalues ((U : H →L[ℂ] H') ∘L T ∘L (U.symm : H' →L[ℂ] H)) lam ↔
      HasSimpleNonzeroEigenvalues T lam := by
  rw [hasSimpleNonzeroEigenvalues_iff, hasSimpleNonzeroEigenvalues_iff]
  refine and_congr (hasNonzeroEigenvalues_conj_iff U) (forall_congr' fun z ↦
    imp_congr_right fun _ ↦ ?_)
  let e := eigenspaceConjLinearEquiv U T z
  refine imp_congr (hasEigenvalue_iff_of_eigenspaceEquiv e) ?_
  rw [e.finrank_eq]

/-- Two operator-vector triples `(R, R₁, p)` on `H` and `(R', R₁', p')` on `H'` are *unitarily
equivalent* if there exists a unitary operator `U : H ≃ₗᵢ[ℂ] H'` such that `R' = U R U⁻¹`,
`R₁' = U R₁ U⁻¹`, and `p' = U p`. -/
def AreTriplesUnitarilyEquivalent
    (R R₁ : H →L[ℂ] H) (p : H) (R' R₁' : H' →L[ℂ] H') (p' : H') : Prop :=
  ∃ U : H ≃ₗᵢ[ℂ] H',
    R' = (U : H →L[ℂ] H') ∘L R ∘L (U.symm : H' →L[ℂ] H) ∧
    R₁' = (U : H →L[ℂ] H') ∘L R₁ ∘L (U.symm : H' →L[ℂ] H) ∧
    p' = U p

theorem areTriplesUnitarilyEquivalent_def
    (R R₁ : H →L[ℂ] H) (p : H) (R' R₁' : H' →L[ℂ] H') (p' : H') :
    AreTriplesUnitarilyEquivalent R R₁ p R' R₁' p' =
      ∃ U : H ≃ₗᵢ[ℂ] H',
        R' = (U : H →L[ℂ] H') ∘L R ∘L (U.symm : H' →L[ℂ] H) ∧
        R₁' = (U : H →L[ℂ] H') ∘L R₁ ∘L (U.symm : H' →L[ℂ] H) ∧
        p' = U p := by rfl

@[simp, grind =]
theorem areTriplesUnitarilyEquivalent_iff
    {R R₁ : H →L[ℂ] H} {p : H} {R' R₁' : H' →L[ℂ] H'} {p' : H'} :
    AreTriplesUnitarilyEquivalent R R₁ p R' R₁' p' ↔
      ∃ U : H ≃ₗᵢ[ℂ] H',
        R' = (U : H →L[ℂ] H') ∘L R ∘L (U.symm : H' →L[ℂ] H) ∧
        R₁' = (U : H →L[ℂ] H') ∘L R₁ ∘L (U.symm : H' →L[ℂ] H) ∧
        p' = U p := by rfl

/-- Unitary equivalence of operator-vector triples is reflexive. -/
theorem AreTriplesUnitarilyEquivalent.refl (R R₁ : H →L[ℂ] H) (p : H) :
    AreTriplesUnitarilyEquivalent R R₁ p R R₁ p :=
  ⟨LinearIsometryEquiv.refl ℂ H, by ext; simp, by ext; simp, rfl⟩

/-- Unitary equivalence of operator-vector triples is symmetric. -/
theorem AreTriplesUnitarilyEquivalent.symm
    {R R₁ : H →L[ℂ] H} {p : H} {R' R₁' : H' →L[ℂ] H'} {p' : H'}
    (h : AreTriplesUnitarilyEquivalent R R₁ p R' R₁' p') :
    AreTriplesUnitarilyEquivalent R' R₁' p' R R₁ p := by
  rcases h with ⟨U, rfl, rfl, rfl⟩
  exact ⟨U.symm, by ext; simp, by ext; simp, (U.symm_apply_apply p).symm⟩

/-- Unitary equivalence of operator-vector triples is transitive. -/
theorem AreTriplesUnitarilyEquivalent.trans
    {R R₁ : H →L[ℂ] H} {p : H} {R' R₁' : H' →L[ℂ] H'} {p' : H'}
    {R'' R₁'' : H'' →L[ℂ] H''} {p'' : H''}
    (h₁ : AreTriplesUnitarilyEquivalent R R₁ p R' R₁' p')
    (h₂ : AreTriplesUnitarilyEquivalent R' R₁' p' R'' R₁'' p'') :
    AreTriplesUnitarilyEquivalent R R₁ p R'' R₁'' p'' := by
  rcases h₁ with ⟨U₁, rfl, rfl, rfl⟩; rcases h₂ with ⟨U₂, rfl, rfl, rfl⟩
  exact ⟨U₁.trans U₂, by ext; simp, by ext; simp, rfl⟩
end EigenvaluesAndTriples

/-! ### Intertwining real eigenvalue sequences -/

/-- Two real sequences `(lam n)_{n : ℕ}` and `(μ n)_{n : ℕ}` form an *intertwining pair* if
`|lam 0| > |μ 0| > |lam 1| > |μ 1| > ⋯ > 0`, i.e., for every `n : ℕ`,
`0 < |μ n|`, `|μ n| < |lam n|`, and `|lam (n + 1)| < |μ n|`. -/
def IsIntertwiningPair (lam μ : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, 0 < |μ n| ∧ |μ n| < |lam n| ∧ |lam (n + 1)| < |μ n|

theorem isIntertwiningPair_def (lam μ : ℕ → ℝ) :
    IsIntertwiningPair lam μ =
      ∀ n : ℕ, 0 < |μ n| ∧ |μ n| < |lam n| ∧ |lam (n + 1)| < |μ n| := by rfl

@[simp, grind =]
theorem isIntertwiningPair_iff {lam μ : ℕ → ℝ} :
    IsIntertwiningPair lam μ ↔
      ∀ n : ℕ, 0 < |μ n| ∧ |μ n| < |lam n| ∧ |lam (n + 1)| < |μ n| := by rfl

namespace IsIntertwiningPair
variable {lam μ : ℕ → ℝ}

theorem abs_mu_pos (h : IsIntertwiningPair lam μ) (n : ℕ) : 0 < |μ n| := (h n).1
theorem abs_mu_lt_abs_lam (h : IsIntertwiningPair lam μ) (n : ℕ) : |μ n| < |lam n| := (h n).2.1
theorem abs_lam_succ_lt_abs_mu (h : IsIntertwiningPair lam μ) (n : ℕ) :
    |lam (n + 1)| < |μ n| := (h n).2.2
theorem abs_lam_pos (h : IsIntertwiningPair lam μ) (n : ℕ) : 0 < |lam n| :=
  (h.abs_mu_pos n).trans (h.abs_mu_lt_abs_lam n)
theorem lam_ne_zero (h : IsIntertwiningPair lam μ) (n : ℕ) : lam n ≠ 0 :=
  abs_pos.mp (h.abs_lam_pos n)
theorem mu_ne_zero (h : IsIntertwiningPair lam μ) (n : ℕ) : μ n ≠ 0 :=
  abs_pos.mp (h.abs_mu_pos n)
theorem sq_lam_pos (h : IsIntertwiningPair lam μ) (n : ℕ) : 0 < lam n ^ 2 :=
  sq_pos_of_ne_zero (h.lam_ne_zero n)
theorem sq_mu_pos (h : IsIntertwiningPair lam μ) (n : ℕ) : 0 < μ n ^ 2 :=
  sq_pos_of_ne_zero (h.mu_ne_zero n)
theorem sq_mu_lt_sq_lam (h : IsIntertwiningPair lam μ) (n : ℕ) : μ n ^ 2 < lam n ^ 2 :=
  sq_lt_sq.mpr (h.abs_mu_lt_abs_lam n)
theorem sq_lam_succ_lt_sq_mu (h : IsIntertwiningPair lam μ) (n : ℕ) :
    lam (n + 1) ^ 2 < μ n ^ 2 := sq_lt_sq.mpr (h.abs_lam_succ_lt_abs_mu n)

/-- The moduli `|lam n|` are strictly decreasing. -/
theorem strictAnti_abs_lam (h : IsIntertwiningPair lam μ) : StrictAnti (fun n : ℕ ↦ |lam n|) :=
  strictAnti_nat_of_succ_lt fun n ↦ (h.abs_lam_succ_lt_abs_mu n).trans (h.abs_mu_lt_abs_lam n)

/-- The moduli `|μ n|` are strictly decreasing. -/
theorem strictAnti_abs_mu (h : IsIntertwiningPair lam μ) : StrictAnti (fun n : ℕ ↦ |μ n|) :=
  strictAnti_nat_of_succ_lt fun n ↦ (h.abs_mu_lt_abs_lam (n + 1)).trans (h.abs_lam_succ_lt_abs_mu n)

/-- The squares `lam n ^ 2` are strictly decreasing. -/
theorem strictAnti_sq_lam (h : IsIntertwiningPair lam μ) : StrictAnti (fun n : ℕ ↦ lam n ^ 2) :=
  strictAnti_nat_of_succ_lt fun n ↦ sq_lt_sq.mpr (h.strictAnti_abs_lam (Nat.lt_succ_self n))

/-- The squares `μ n ^ 2` are strictly decreasing. -/
theorem strictAnti_sq_mu (h : IsIntertwiningPair lam μ) : StrictAnti (fun n : ℕ ↦ μ n ^ 2) :=
  strictAnti_nat_of_succ_lt fun n ↦ sq_lt_sq.mpr (h.strictAnti_abs_mu (Nat.lt_succ_self n))

/-- Every `|lam j|` is distinct from every `|μ k|`. -/
theorem abs_lam_ne_abs_mu (h : IsIntertwiningPair lam μ) (j k : ℕ) : |lam j| ≠ |μ k| := by
  by_cases hjk : j ≤ k
  · exact ((h.abs_mu_lt_abs_lam k).trans_le (h.strictAnti_abs_lam.antitone hjk)).ne'
  · have hkj : k + 1 ≤ j := Nat.succ_le_of_lt (Nat.lt_of_not_ge hjk)
    exact ((h.strictAnti_abs_lam.antitone hkj).trans_lt (h.abs_lam_succ_lt_abs_mu k)).ne

/-- Every `lam j ^ 2` is distinct from every `μ k ^ 2`. -/
theorem sq_lam_ne_sq_mu (h : IsIntertwiningPair lam μ) (j k : ℕ) : lam j ^ 2 ≠ μ k ^ 2 := by
  rcases lt_or_gt_of_ne (h.abs_lam_ne_abs_mu j k) with hlt | hgt
  · exact (sq_lt_sq.mpr hlt).ne
  · exact (sq_lt_sq.mpr hgt).ne'

/-- The sequence `lam` is injective. -/
theorem injective_lam (h : IsIntertwiningPair lam μ) : Function.Injective lam :=
  fun _ _ hij ↦ h.strictAnti_abs_lam.injective (congrArg abs hij)

/-- The sequence `μ` is injective. -/
theorem injective_mu (h : IsIntertwiningPair lam μ) : Function.Injective μ :=
  fun _ _ hij ↦ h.strictAnti_abs_mu.injective (congrArg abs hij)

/-- The sequence of squares `n ↦ lam n ^ 2` is injective. -/
theorem injective_sq_lam (h : IsIntertwiningPair lam μ) :
    Function.Injective (fun n : ℕ ↦ lam n ^ 2) := h.strictAnti_sq_lam.injective

/-- The sequence of squares `n ↦ μ n ^ 2` is injective. -/
theorem injective_sq_mu (h : IsIntertwiningPair lam μ) :
    Function.Injective (fun n : ℕ ↦ μ n ^ 2) := h.strictAnti_sq_mu.injective

/-- If `lam n → 0` as `n → ∞`, then `μ n → 0` as `n → ∞`. -/
theorem tendsto_mu_zero_of_tendsto_lam_zero
    (h : IsIntertwiningPair lam μ) (hlam : Tendsto lam atTop (𝓝 0)) : Tendsto μ atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero] at hlam ⊢
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hlam
  simpa only [Real.norm_eq_abs] using (h.abs_mu_lt_abs_lam n).le

/-- Shifting an intertwining pair by `N : ℕ` yields an intertwining pair. -/
theorem shift (h : IsIntertwiningPair lam μ) (N : ℕ) :
    IsIntertwiningPair (fun k : ℕ ↦ lam (N + k)) (fun k : ℕ ↦ μ (N + k)) :=
  fun k ↦ by simpa only [Nat.add_assoc] using h (N + k)

/-- Partial sums of `lam k ^ 2 - μ k ^ 2` are bounded above by `lam 0 ^ 2`. -/
theorem sum_range_sq_lam_sub_sq_mu_le (h : IsIntertwiningPair lam μ) (N : ℕ) :
    ∑ k ∈ Finset.range N, (lam k ^ 2 - μ k ^ 2) ≤ lam 0 ^ 2 := by
  calc ∑ k ∈ Finset.range N, (lam k ^ 2 - μ k ^ 2)
      ≤ ∑ k ∈ Finset.range N, (lam k ^ 2 - lam (k + 1) ^ 2) :=
        Finset.sum_le_sum fun k _ ↦ by linarith [h.sq_lam_succ_lt_sq_mu k]
    _ = lam 0 ^ 2 - lam N ^ 2 := Finset.sum_range_sub' (fun k ↦ lam k ^ 2) N
    _ ≤ lam 0 ^ 2 := by linarith [sq_nonneg (lam N)]

/-- For any intertwining pair `(lam, μ)`, the nonnegative gap series `lam n ^ 2 - μ n ^ 2` is
summable. -/
theorem summable_sq_lam_sub_sq_mu (h : IsIntertwiningPair lam μ) :
    Summable (fun n : ℕ ↦ lam n ^ 2 - μ n ^ 2) :=
  summable_of_sum_range_le
    (fun n ↦ sub_nonneg.mpr (h.sq_mu_lt_sq_lam n).le) h.sum_range_sq_lam_sub_sq_mu_le

/-- The infinite gap sum `∑' n, (lam n ^ 2 - μ n ^ 2)` is bounded above by `lam 0 ^ 2`. -/
theorem tsum_sq_lam_sub_sq_mu_le (h : IsIntertwiningPair lam μ) :
    ∑' n : ℕ, (lam n ^ 2 - μ n ^ 2) ≤ lam 0 ^ 2 :=
  h.summable_sq_lam_sub_sq_mu.tsum_le_of_sum_range_le h.sum_range_sq_lam_sub_sq_mu_le
end IsIntertwiningPair

end Papers.arxiv_2203_10650

end
