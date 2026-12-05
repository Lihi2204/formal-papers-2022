module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laurens T. Ligthart, David Gross, "The
   inflation hierarchy and the polarization hierarchy are complete for the quantum bilocal
   scenario", arXiv:2212.11299 (v2), https://arxiv.org/abs/2212.11299, DOI:
   https://doi.org/10.1063/5.0143792. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.CStarAlgebra.MaximalTensor.DeFinetti
public import Papers.arxiv_2212_11299.UniversalAlgebra

import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.Defs.Filter
import TauCeti.MeasureTheory.Integral.ContinuousMap

/-!
# Polarization Hierarchies for the Quantum Bilocal Scenario

This module specializes the maximal-tensor quantum de Finetti theorem to the universal bilocal
$C^*$-algebra $\mathcal{D}$, constructs multi-copy local subalgebras and word bases on
$\mathcal{D}^{\otimes_{\max} n}$, lifts the two-qubit raw-word counterexample to $\mathcal{D}^
{\otimes_{\max} \infty}$, and proves asymptotic completeness $f^\infty = f^*$ for both the
Hermitian word-basis and self-adjoint word-basis polarization hierarchies under standard Lean
axioms.

## Source correspondence
- `bilocal_arxiv_v2.tex`, Sec. IV.B (Theorem 14, Eq. (7),
  Theorem 15, lines 947–1093):
  - Theorem 14 (`thm:finetti maximale`, lines 1013–1024): `bilocal_maxTensor_quantum_deFinetti`.
  - Multi-copy local subalgebras and word bases (lines 1031–1035): `aliceSubalgebraPow`,
    `bobSubalgebraPow`, `charlieSubalgebraPow`, `aliceWordPow`, `bobWordPow`, `charlieWordPow`,
    `dense_span_wordPow_triples`, `forall_permAut_eq_iff_wordPow`.
  - Infinite-level raw-word counterexample and polarization hierarchy completeness
    (`thm:convergence`, lines 1035–1093):
    `exists_symmetricState_factorizationElem_eq_zero_not_ae`, `IsPolarizationFeasibleState`,
    `polarizationOptVal`, `polarizationOptVal_tendsto_bilocalOptVal`,
    `IsSAPolarizationFeasibleState`, `saPolarizationOptVal`,
    `saPolarizationOptVal_tendsto_bilocalOptVal`.
-/

public section
noncomputable section

namespace Papers.arxiv_2212_11299

open Set Filter WeakDual TopologicalSpace MeasureTheory CStarAlgebra
open scoped ComplexOrder CStarAlgebra ENNReal InnerProductSpace Topology

universe u

/-! ### 1. Maximal-Tensor Quantum de Finetti Theorem on `UniversalBilocalCStar` -/

/-- Specialization of the maximal-tensor quantum de Finetti theorem to the universal bilocal
$C^*$-algebra $\mathcal{D}$: every permutation-symmetric state on $\mathcal{D}^{\otimes_{\max}
\infty}$ admits a unique Borel probability measure $\mu$ on $K(\mathcal{D})$ representing it as a
barycentric integral of infinite symmetric product states $\Pi_\sigma^\infty$. -/
theorem bilocal_maxTensor_quantum_deFinetti {X Y Z A B C : Type u} [Countable X] [Countable Y]
    [Countable Z] [Fintype A] [Fintype B] [Fintype C]
    [MeasurableSpace (TauCeti.stateSpace (UniversalBilocalCStar X Y Z A B C))]
    [BorelSpace (TauCeti.stateSpace (UniversalBilocalCStar X Y Z A B C))]
    {ρ : WeakDual ℂ (MaxTensorInf (UniversalBilocalCStar X Y Z A B C))}
    (hρ : ρ ∈ symmetricStateSpace (UniversalBilocalCStar X Y Z A B C)) :
    ∃! μ : Measure (TauCeti.stateSpace (UniversalBilocalCStar X Y Z A B C)),
      IsProbabilityMeasure μ ∧
        ∀ x : MaxTensorInf (UniversalBilocalCStar X Y Z A B C),
          ρ x = ∫ σ : TauCeti.stateSpace (UniversalBilocalCStar X Y Z A B C),
            productState ℕ σ.1 σ.2 x ∂μ :=
  exists_unique_deFinetti_measure hρ

/-! ### 2. Multi-Copy Local Subalgebras and Word Bases -/

section MultiCopySubalgebras
variable {X Y Z A B C : Type u} [Fintype A] [Fintype B] [Fintype C]

/-- Alice's multi-copy $C^*$-subalgebra
$\mathcal{A}^n \subseteq \mathcal{D}^{\otimes_{\max} n}$. -/
def aliceSubalgebraPow (n : ℕ) :
    StarSubalgebra ℂ (MaxTensorPow (UniversalBilocalCStar X Y Z A B C) n) :=
  (StarAlgebra.adjoin ℂ
    {u : MaxTensorPow (UniversalBilocalCStar X Y Z A B C) n |
      ∃ (i : Fin n) (x : X) (a : A), u = includeCopy i (genA x a)}).topologicalClosure

/-- Definitional formula for `aliceSubalgebraPow`. -/
theorem aliceSubalgebraPow_def (n : ℕ) :
    aliceSubalgebraPow (X := X) (Y := Y) (Z := Z) (A := A) (B := B) (C := C) n =
      (StarAlgebra.adjoin ℂ
        {u : MaxTensorPow (UniversalBilocalCStar X Y Z A B C) n |
          ∃ (i : Fin n) (x : X) (a : A), u = includeCopy i (genA x a)}).topologicalClosure :=
  by rfl

/-- Bob's multi-copy $C^*$-subalgebra $\mathcal{B}^n \subseteq \mathcal{D}^{\otimes_{\max} n}$. -/
def bobSubalgebraPow (n : ℕ) :
    StarSubalgebra ℂ (MaxTensorPow (UniversalBilocalCStar X Y Z A B C) n) :=
  (StarAlgebra.adjoin ℂ
    {u : MaxTensorPow (UniversalBilocalCStar X Y Z A B C) n |
      ∃ (i : Fin n) (y : Y) (b : B), u = includeCopy i (genB y b)}).topologicalClosure

/-- Definitional formula for `bobSubalgebraPow`. -/
theorem bobSubalgebraPow_def (n : ℕ) :
    bobSubalgebraPow (X := X) (Y := Y) (Z := Z) (A := A) (B := B) (C := C) n =
      (StarAlgebra.adjoin ℂ
        {u : MaxTensorPow (UniversalBilocalCStar X Y Z A B C) n |
          ∃ (i : Fin n) (y : Y) (b : B), u = includeCopy i (genB y b)}).topologicalClosure :=
  by rfl

/-- Charlie's multi-copy $C^*$-subalgebra $\mathcal{C}^n \subseteq
\mathcal{D}^{\otimes_{\max} n}$. -/
def charlieSubalgebraPow (n : ℕ) :
    StarSubalgebra ℂ (MaxTensorPow (UniversalBilocalCStar X Y Z A B C) n) :=
  (StarAlgebra.adjoin ℂ
    {u : MaxTensorPow (UniversalBilocalCStar X Y Z A B C) n |
      ∃ (i : Fin n) (z : Z) (c : C), u = includeCopy i (genC z c)}).topologicalClosure

/-- Definitional formula for `charlieSubalgebraPow`. -/
theorem charlieSubalgebraPow_def (n : ℕ) :
    charlieSubalgebraPow (X := X) (Y := Y) (Z := Z) (A := A) (B := B) (C := C) n =
      (StarAlgebra.adjoin ℂ
        {u : MaxTensorPow (UniversalBilocalCStar X Y Z A B C) n |
          ∃ (i : Fin n) (z : Z) (c : C), u = includeCopy i (genC z c)}).topologicalClosure :=
  by rfl

private def commStarSubalgebra {E : Type*} [CStarAlgebra E] (u : E) : StarSubalgebra ℂ E where
  carrier := {v : E | Commute u v ∧ Commute (star u) v}
  mul_mem' hv₁ hv₂ := ⟨hv₁.1.mul_right hv₂.1, hv₁.2.mul_right hv₂.2⟩
  one_mem' := ⟨Commute.one_right u, Commute.one_right (star u)⟩
  add_mem' hv₁ hv₂ := ⟨hv₁.1.add_right hv₂.1, hv₁.2.add_right hv₂.2⟩
  algebraMap_mem' r := ⟨Algebra.commute_algebraMap_right r u,
    Algebra.commute_algebraMap_right r (star u)⟩
  star_mem' hv := ⟨by simpa using hv.2.star_star, hv.1.star_star⟩

private lemma isClosed_commStarSubalgebra {E : Type*} [CStarAlgebra E] (w : E) :
    IsClosed (commStarSubalgebra w : Set E) := by
  change IsClosed {v : E | w * v = v * w ∧ star w * v = v * star w}
  exact (isClosed_eq (continuous_const.mul continuous_id)
    (continuous_id.mul continuous_const)).inter
    (isClosed_eq (continuous_const.mul continuous_id) (continuous_id.mul continuous_const))

private lemma commute_closure_adjoin {E : Type*} [CStarAlgebra E] {S₁ S₂ : Set E}
    (hsa : ∀ u ∈ S₁, star u = u) (hcomm : ∀ u ∈ S₁, ∀ v ∈ S₂, Commute u v) :
    ∀ ⦃u⦄, u ∈ (StarAlgebra.adjoin ℂ S₁).topologicalClosure →
      ∀ ⦃v⦄, v ∈ (StarAlgebra.adjoin ℂ S₂).topologicalClosure → Commute u v := by
  have h₁ (u : E) (hu : u ∈ S₁) ⦃v : E⦄ (hv : v ∈ (StarAlgebra.adjoin ℂ S₂).topologicalClosure) :
      Commute u v :=
    (StarSubalgebra.topologicalClosure_minimal
      (StarAlgebra.adjoin_le fun w hw ↦
        (⟨hcomm u hu w hw, (hsa u hu).symm ▸ hcomm u hu w hw⟩ : w ∈ commStarSubalgebra u))
      (isClosed_commStarSubalgebra u) hv).1
  intro u hu v hv
  exact (StarSubalgebra.topologicalClosure_minimal
    (StarAlgebra.adjoin_le fun w hw ↦
      (⟨(h₁ w hw hv).symm, (h₁ w hw (star_mem hv)).symm⟩ : w ∈ commStarSubalgebra v))
    (isClosed_commStarSubalgebra v) hu).1.symm

private lemma map_mem_closure_adjoin {E₁ E₂ : Type*} [CStarAlgebra E₁] [CStarAlgebra E₂]
    (φ : E₁ →⋆ₐ[ℂ] E₂) {S₁ : Set E₁} {T : StarSubalgebra ℂ E₂} (hT : IsClosed (T : Set E₂))
    (hS : ∀ u ∈ S₁, φ u ∈ T) {x : E₁} (hx : x ∈ (StarAlgebra.adjoin ℂ S₁).topologicalClosure) :
    φ x ∈ T :=
  StarSubalgebra.topologicalClosure_minimal (s := StarAlgebra.adjoin ℂ S₁) (t := T.comap φ)
    (StarAlgebra.adjoin_le hS) (hT.preimage (StarAlgebra.continuous_starHom φ)) hx

private lemma mem_topologicalClosure_adjoin {E : Type*} [CStarAlgebra E] {S : Set E} {u : E}
    (hu : u ∈ S) : u ∈ (StarAlgebra.adjoin ℂ S).topologicalClosure :=
  StarSubalgebra.le_topologicalClosure _ (StarAlgebra.subset_adjoin ℂ S hu)

/-- Elements of `aliceSubalgebraPow n` and `bobSubalgebraPow n` commute pairwise. -/
theorem commute_of_mem_aliceSubalgebraPow_bobSubalgebraPow {n : ℕ}
    {u v : MaxTensorPow (UniversalBilocalCStar X Y Z A B C) n}
    (hu : u ∈ aliceSubalgebraPow n) (hv : v ∈ bobSubalgebraPow n) : Commute u v :=
  commute_closure_adjoin
    (by rintro _ ⟨i, x, a, rfl⟩; rw [← map_star, (isSelfAdjoint_genA x a).star_eq])
    (by
      rintro _ ⟨i, x, a, rfl⟩ _ ⟨j, y, b, rfl⟩
      by_cases hij : i = j
      · subst hij; exact (commute_genA_genB x a y b).map (includeCopy i)
      · exact commute_includeCopy hij _ _) hu hv

/-- Elements of `bobSubalgebraPow n` and `charlieSubalgebraPow n` commute pairwise. -/
theorem commute_of_mem_bobSubalgebraPow_charlieSubalgebraPow {n : ℕ}
    {v w : MaxTensorPow (UniversalBilocalCStar X Y Z A B C) n}
    (hv : v ∈ bobSubalgebraPow n) (hw : w ∈ charlieSubalgebraPow n) : Commute v w :=
  commute_closure_adjoin
    (by rintro _ ⟨i, y, b, rfl⟩; rw [← map_star, (isSelfAdjoint_genB y b).star_eq])
    (by
      rintro _ ⟨i, y, b, rfl⟩ _ ⟨j, z, c, rfl⟩
      by_cases hij : i = j
      · subst hij; exact (commute_genB_genC y b z c).map (includeCopy i)
      · exact commute_includeCopy hij _ _) hv hw

/-- Elements of `charlieSubalgebraPow n` and `aliceSubalgebraPow n` commute pairwise. -/
theorem commute_of_mem_charlieSubalgebraPow_aliceSubalgebraPow {n : ℕ}
    {w u : MaxTensorPow (UniversalBilocalCStar X Y Z A B C) n}
    (hw : w ∈ charlieSubalgebraPow n) (hu : u ∈ aliceSubalgebraPow n) : Commute w u :=
  commute_closure_adjoin
    (by rintro _ ⟨i, z, c, rfl⟩; rw [← map_star, (isSelfAdjoint_genC z c).star_eq])
    (by
      rintro _ ⟨i, z, c, rfl⟩ _ ⟨j, x, a, rfl⟩
      by_cases hij : i = j
      · subst hij; exact (commute_genC_genA z c x a).map (includeCopy i)
      · exact commute_includeCopy hij _ _) hw hu

/-- Copy inclusions map `aliceSubalgebra` into `aliceSubalgebraPow n`. -/
theorem includeCopy_mem_aliceSubalgebraPow {n : ℕ} (i : Fin n)
    {u : UniversalBilocalCStar X Y Z A B C} (hu : u ∈ aliceSubalgebra) :
    includeCopy i u ∈ aliceSubalgebraPow n := by
  let D := UniversalBilocalCStar X Y Z A B C
  let T := (aliceSubalgebraPow (X := X) (Y := Y) (Z := Z) (A := A) (B := B) (C := C) n).comap
    (includeCopy (D := D) i)
  have hcl : IsClosed (T : Set D) :=
    (StarSubalgebra.isClosed_topologicalClosure _).preimage
      (StarAlgebra.continuous_starHom (includeCopy (D := D) i))
  have hword (l : List (X × A)) : includeCopy i (aliceWord l : D) ∈ aliceSubalgebraPow n := by
    induction l with
    | nil => simp [map_one, one_mem]
    | cons p l ih =>
      rw [aliceWord_apply] at ih
      simp only [aliceWord_apply, List.map_cons, List.prod_cons, map_mul]
      exact mul_mem (mem_topologicalClosure_adjoin ⟨i, p.1, p.2, rfl⟩) ih
  have hu' : u ∈ closure (Submodule.span ℂ (Set.range (aliceWord : List (X × A) → D)) : Set D) :=
    (closure_span_range_aliceWord (X := X) (Y := Y) (Z := Z) (A := A) (B := B) (C := C)).symm ▸ hu
  exact closure_minimal
    (Submodule.span_le (p := T.toSubmodule).mpr (by rintro _ ⟨l, rfl⟩; exact hword l)) hcl hu'

/-- Copy inclusions map `bobSubalgebra` into `bobSubalgebraPow n`. -/
theorem includeCopy_mem_bobSubalgebraPow {n : ℕ} (i : Fin n)
    {v : UniversalBilocalCStar X Y Z A B C} (hv : v ∈ bobSubalgebra) :
    includeCopy i v ∈ bobSubalgebraPow n := by
  let D := UniversalBilocalCStar X Y Z A B C
  let T := (bobSubalgebraPow (X := X) (Y := Y) (Z := Z) (A := A) (B := B) (C := C) n).comap
    (includeCopy (D := D) i)
  have hcl : IsClosed (T : Set D) :=
    (StarSubalgebra.isClosed_topologicalClosure _).preimage
      (StarAlgebra.continuous_starHom (includeCopy (D := D) i))
  have hword (l : List (Y × B)) : includeCopy i (bobWord l : D) ∈ bobSubalgebraPow n := by
    induction l with
    | nil => simp [map_one, one_mem]
    | cons p l ih =>
      rw [bobWord_apply] at ih
      simp only [bobWord_apply, List.map_cons, List.prod_cons, map_mul]
      exact mul_mem (mem_topologicalClosure_adjoin ⟨i, p.1, p.2, rfl⟩) ih
  have hv' : v ∈ closure (Submodule.span ℂ (Set.range (bobWord : List (Y × B) → D)) : Set D) :=
    (closure_span_range_bobWord (X := X) (Y := Y) (Z := Z) (A := A) (B := B) (C := C)).symm ▸ hv
  exact closure_minimal
    (Submodule.span_le (p := T.toSubmodule).mpr (by rintro _ ⟨l, rfl⟩; exact hword l)) hcl hv'

/-- Copy inclusions map `charlieSubalgebra` into `charlieSubalgebraPow n`. -/
theorem includeCopy_mem_charlieSubalgebraPow {n : ℕ} (i : Fin n)
    {w : UniversalBilocalCStar X Y Z A B C} (hw : w ∈ charlieSubalgebra) :
    includeCopy i w ∈ charlieSubalgebraPow n := by
  let D := UniversalBilocalCStar X Y Z A B C
  let T := (charlieSubalgebraPow (X := X) (Y := Y) (Z := Z) (A := A) (B := B) (C := C) n).comap
    (includeCopy (D := D) i)
  have hcl : IsClosed (T : Set D) :=
    (StarSubalgebra.isClosed_topologicalClosure _).preimage
      (StarAlgebra.continuous_starHom (includeCopy (D := D) i))
  have hword (l : List (Z × C)) : includeCopy i (charlieWord l : D) ∈ charlieSubalgebraPow n := by
    induction l with
    | nil => simp [map_one, one_mem]
    | cons p l ih =>
      rw [charlieWord_apply] at ih
      simp only [charlieWord_apply, List.map_cons, List.prod_cons, map_mul]
      exact mul_mem (mem_topologicalClosure_adjoin ⟨i, p.1, p.2, rfl⟩) ih
  have hw' : w ∈ closure (Submodule.span ℂ
      (Set.range (charlieWord : List (Z × C) → D)) : Set D) :=
    (closure_span_range_charlieWord (X := X) (Y := Y) (Z := Z) (A := A) (B := B) (C := C)).symm ▸
      hw
  exact closure_minimal
    (Submodule.span_le (p := T.toSubmodule).mpr (by rintro _ ⟨l, rfl⟩; exact hword l)) hcl hw'

/-- Permutation automorphisms preserve `aliceSubalgebraPow n`. -/
theorem permAut_mem_aliceSubalgebraPow {n : ℕ} (π : Equiv.Perm (Fin n))
    {u : MaxTensorPow (UniversalBilocalCStar X Y Z A B C) n} (hu : u ∈ aliceSubalgebraPow n) :
    permAut π u ∈ aliceSubalgebraPow n :=
  map_mem_closure_adjoin (permAut π).toStarAlgHom
    (StarSubalgebra.isClosed_topologicalClosure _)
    (by rintro _ ⟨i, x, a, rfl⟩; exact mem_topologicalClosure_adjoin ⟨π i, x, a, by simp⟩) hu

/-- Permutation automorphisms preserve `bobSubalgebraPow n`. -/
theorem permAut_mem_bobSubalgebraPow {n : ℕ} (π : Equiv.Perm (Fin n))
    {v : MaxTensorPow (UniversalBilocalCStar X Y Z A B C) n} (hv : v ∈ bobSubalgebraPow n) :
    permAut π v ∈ bobSubalgebraPow n :=
  map_mem_closure_adjoin (permAut π).toStarAlgHom
    (StarSubalgebra.isClosed_topologicalClosure _)
    (by rintro _ ⟨i, y, b, rfl⟩; exact mem_topologicalClosure_adjoin ⟨π i, y, b, by simp⟩) hv

/-- Permutation automorphisms preserve `charlieSubalgebraPow n`. -/
theorem permAut_mem_charlieSubalgebraPow {n : ℕ} (π : Equiv.Perm (Fin n))
    {w : MaxTensorPow (UniversalBilocalCStar X Y Z A B C) n} (hw : w ∈ charlieSubalgebraPow n) :
    permAut π w ∈ charlieSubalgebraPow n :=
  map_mem_closure_adjoin (permAut π).toStarAlgHom
    (StarSubalgebra.isClosed_topologicalClosure _)
    (by rintro _ ⟨i, z, c, rfl⟩; exact mem_topologicalClosure_adjoin ⟨π i, z, c, by simp⟩) hw

/-- Prefix inclusions `castLeHom` map `aliceSubalgebraPow m` into `aliceSubalgebraPow n`. -/
theorem castLeHom_mem_aliceSubalgebraPow {m n : ℕ} (h : m ≤ n)
    {u : MaxTensorPow (UniversalBilocalCStar X Y Z A B C) m} (hu : u ∈ aliceSubalgebraPow m) :
    castLeHom h u ∈ aliceSubalgebraPow n :=
  map_mem_closure_adjoin (castLeHom h) (StarSubalgebra.isClosed_topologicalClosure _)
    (by rintro _ ⟨i, x, a, rfl⟩
        exact mem_topologicalClosure_adjoin ⟨Fin.castLE h i, x, a, by simp⟩) hu

/-- Prefix inclusions `castLeHom` map `bobSubalgebraPow m` into `bobSubalgebraPow n`. -/
theorem castLeHom_mem_bobSubalgebraPow {m n : ℕ} (h : m ≤ n)
    {v : MaxTensorPow (UniversalBilocalCStar X Y Z A B C) m} (hv : v ∈ bobSubalgebraPow m) :
    castLeHom h v ∈ bobSubalgebraPow n :=
  map_mem_closure_adjoin (castLeHom h) (StarSubalgebra.isClosed_topologicalClosure _)
    (by rintro _ ⟨i, y, b, rfl⟩
        exact mem_topologicalClosure_adjoin ⟨Fin.castLE h i, y, b, by simp⟩) hv

/-- Prefix inclusions `castLeHom` map `charlieSubalgebraPow m` into `charlieSubalgebraPow n`. -/
theorem castLeHom_mem_charlieSubalgebraPow {m n : ℕ} (h : m ≤ n)
    {w : MaxTensorPow (UniversalBilocalCStar X Y Z A B C) m} (hw : w ∈ charlieSubalgebraPow m) :
    castLeHom h w ∈ charlieSubalgebraPow n :=
  map_mem_closure_adjoin (castLeHom h) (StarSubalgebra.isClosed_topologicalClosure _)
    (by rintro _ ⟨i, z, c, rfl⟩
        exact mem_topologicalClosure_adjoin ⟨Fin.castLE h i, z, c, by simp⟩) hw

/-- Multi-copy word in Alice's generators on `MaxTensorPow D n`. -/
def aliceWordPow (n : ℕ) (l : List (Fin n × X × A)) :
    MaxTensorPow (UniversalBilocalCStar X Y Z A B C) n :=
  (l.map fun t ↦ includeCopy t.1 (genA t.2.1 t.2.2)).prod

/-- Multi-copy word in Bob's generators on `MaxTensorPow D n`. -/
def bobWordPow (n : ℕ) (l : List (Fin n × Y × B)) :
    MaxTensorPow (UniversalBilocalCStar X Y Z A B C) n :=
  (l.map fun t ↦ includeCopy t.1 (genB t.2.1 t.2.2)).prod

/-- Multi-copy word in Charlie's generators on `MaxTensorPow D n`. -/
def charlieWordPow (n : ℕ) (l : List (Fin n × Z × C)) :
    MaxTensorPow (UniversalBilocalCStar X Y Z A B C) n :=
  (l.map fun t ↦ includeCopy t.1 (genC t.2.1 t.2.2)).prod

/-- Explicit list-product formula for `aliceWordPow`. -/
@[simp] theorem aliceWordPow_apply (n : ℕ) (l : List (Fin n × X × A)) :
    (aliceWordPow n l : MaxTensorPow (UniversalBilocalCStar X Y Z A B C) n) =
      (l.map fun t ↦ includeCopy t.1 (genA t.2.1 t.2.2)).prod := by rfl

/-- Explicit list-product formula for `bobWordPow`. -/
@[simp] theorem bobWordPow_apply (n : ℕ) (l : List (Fin n × Y × B)) :
    (bobWordPow n l : MaxTensorPow (UniversalBilocalCStar X Y Z A B C) n) =
      (l.map fun t ↦ includeCopy t.1 (genB t.2.1 t.2.2)).prod := by rfl

/-- Explicit list-product formula for `charlieWordPow`. -/
@[simp] theorem charlieWordPow_apply (n : ℕ) (l : List (Fin n × Z × C)) :
    (charlieWordPow n l : MaxTensorPow (UniversalBilocalCStar X Y Z A B C) n) =
      (l.map fun t ↦ includeCopy t.1 (genC t.2.1 t.2.2)).prod := by rfl

private lemma star_list_prod {α E : Type*} [Monoid E] [StarMul E] (f : α → E)
    (hf : ∀ x, star (f x) = f x) (l : List α) : star (l.map f).prod = (l.reverse.map f).prod := by
  induction l with | nil => simp | cons x l ih => simp [star_mul, ih, hf x]

private def spanStarSubalgebra {E : Type*} [Ring E] [StarRing E] [Algebra ℂ E] [StarModule ℂ E]
    {W : Set E} (h1 : (1 : E) ∈ W) (hm : ∀ u ∈ W, ∀ v ∈ W, u * v ∈ W)
    (hs : ∀ u ∈ W, star u ∈ W) : StarSubalgebra ℂ E where
  carrier := Submodule.span ℂ W
  one_mem' := Submodule.subset_span h1
  add_mem' ha hb := Submodule.add_mem _ ha hb
  algebraMap_mem' r := by
    rw [Algebra.algebraMap_eq_smul_one]; exact Submodule.smul_mem _ r (Submodule.subset_span h1)
  mul_mem' ha hb := by
    induction ha using Submodule.span_induction with
    | mem u hu =>
      induction hb using Submodule.span_induction with
      | mem v hv => exact Submodule.subset_span (hm u hu v hv)
      | zero => simp
      | add _ _ _ _ i₁ i₂ => rw [mul_add]; exact Submodule.add_mem _ i₁ i₂
      | smul c _ _ ih => rw [mul_smul_comm]; exact Submodule.smul_mem _ c ih
    | zero => simp
    | add _ _ _ _ i₁ i₂ => rw [add_mul]; exact Submodule.add_mem _ i₁ i₂
    | smul c _ _ ih => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ih
  star_mem' ha := by
    induction ha using Submodule.span_induction with
    | mem u hu => exact Submodule.subset_span (hs u hu)
    | zero => simp
    | add _ _ _ _ i₁ i₂ => rw [star_add]; exact Submodule.add_mem _ i₁ i₂
    | smul c _ _ ih => rw [star_smul]; exact Submodule.smul_mem _ (star c) ih

private lemma closure_span_range_word {α E : Type*} [CStarAlgebra E] (f : α → E)
    (hf : ∀ x, star (f x) = f x) :
    closure (Submodule.span ℂ (Set.range fun l : List α ↦ (l.map f).prod) : Set E) =
      ((StarAlgebra.adjoin ℂ (Set.range f)).topologicalClosure : Set E) := by
  rw [StarSubalgebra.topologicalClosure_coe]; congr 1
  let W : Set E := Set.range fun l : List α ↦ (l.map f).prod
  have h1 : (1 : E) ∈ W := ⟨[], rfl⟩
  have hm : ∀ u ∈ W, ∀ v ∈ W, u * v ∈ W := by
    rintro _ ⟨l₁, rfl⟩ _ ⟨l₂, rfl⟩; exact ⟨l₁ ++ l₂, by simp⟩
  have hs : ∀ u ∈ W, star u ∈ W := by
    rintro _ ⟨l, rfl⟩; exact ⟨l.reverse, (star_list_prod f hf l).symm⟩
  have hle : StarAlgebra.adjoin ℂ (Set.range f) ≤ spanStarSubalgebra h1 hm hs :=
    StarAlgebra.adjoin_le <| by
      rintro _ ⟨x, rfl⟩; exact Submodule.subset_span ⟨[x], by simp⟩
  refine Set.Subset.antisymm
    (Submodule.span_le (p := (StarAlgebra.adjoin ℂ (Set.range f)).toSubmodule).mpr ?_)
    fun z hz ↦ hle hz
  rintro _ ⟨l, rfl⟩; change (l.map f).prod ∈ StarAlgebra.adjoin ℂ (Set.range f)
  induction l with
  | nil => exact (StarAlgebra.adjoin ℂ (Set.range f)).one_mem
  | cons x l ih =>
    exact (StarAlgebra.adjoin ℂ (Set.range f)).mul_mem
      (StarAlgebra.subset_adjoin ℂ (Set.range f) ⟨x, rfl⟩) ih

/-- The norm closure of the `ℂ`-span of `aliceWordPow n` equals `aliceSubalgebraPow n`. -/
theorem closure_span_range_aliceWordPow (n : ℕ) :
    closure (Submodule.span ℂ
      (Set.range (aliceWordPow n :
        List (Fin n × X × A) → MaxTensorPow (UniversalBilocalCStar X Y Z A B C) n)) :
        Set (MaxTensorPow (UniversalBilocalCStar X Y Z A B C) n)) =
      (aliceSubalgebraPow (X := X) (Y := Y) (Z := Z) (A := A) (B := B) (C := C) n :
        Set (MaxTensorPow (UniversalBilocalCStar X Y Z A B C) n)) := by
  rw [aliceSubalgebraPow_def, show {u : MaxTensorPow (UniversalBilocalCStar X Y Z A B C) n |
      ∃ i x a, u = includeCopy i (genA x a)} =
    Set.range fun t : Fin n × X × A ↦ includeCopy t.1 (genA t.2.1 t.2.2) by
    ext; simp [Prod.exists, eq_comm]]
  exact closure_span_range_word _ fun t ↦ by rw [← map_star, (isSelfAdjoint_genA _ _).star_eq]

/-- The norm closure of the `ℂ`-span of `bobWordPow n` equals `bobSubalgebraPow n`. -/
theorem closure_span_range_bobWordPow (n : ℕ) :
    closure (Submodule.span ℂ
      (Set.range (bobWordPow n :
        List (Fin n × Y × B) → MaxTensorPow (UniversalBilocalCStar X Y Z A B C) n)) :
        Set (MaxTensorPow (UniversalBilocalCStar X Y Z A B C) n)) =
      (bobSubalgebraPow (X := X) (Y := Y) (Z := Z) (A := A) (B := B) (C := C) n :
        Set (MaxTensorPow (UniversalBilocalCStar X Y Z A B C) n)) := by
  rw [bobSubalgebraPow_def, show {u : MaxTensorPow (UniversalBilocalCStar X Y Z A B C) n |
      ∃ i y b, u = includeCopy i (genB y b)} =
    Set.range fun t : Fin n × Y × B ↦ includeCopy t.1 (genB t.2.1 t.2.2) by
    ext; simp [Prod.exists, eq_comm]]
  exact closure_span_range_word _ fun t ↦ by rw [← map_star, (isSelfAdjoint_genB _ _).star_eq]

/-- The norm closure of the `ℂ`-span of `charlieWordPow n` equals `charlieSubalgebraPow n`. -/
theorem closure_span_range_charlieWordPow (n : ℕ) :
    closure (Submodule.span ℂ
      (Set.range (charlieWordPow n :
        List (Fin n × Z × C) → MaxTensorPow (UniversalBilocalCStar X Y Z A B C) n)) :
        Set (MaxTensorPow (UniversalBilocalCStar X Y Z A B C) n)) =
      (charlieSubalgebraPow (X := X) (Y := Y) (Z := Z) (A := A) (B := B) (C := C) n :
        Set (MaxTensorPow (UniversalBilocalCStar X Y Z A B C) n)) := by
  rw [charlieSubalgebraPow_def, show {u : MaxTensorPow (UniversalBilocalCStar X Y Z A B C) n |
      ∃ i z c, u = includeCopy i (genC z c)} =
    Set.range fun t : Fin n × Z × C ↦ includeCopy t.1 (genC t.2.1 t.2.2) by
    ext; simp [Prod.exists, eq_comm]]
  exact closure_span_range_word _ fun t ↦ by rw [← map_star, (isSelfAdjoint_genC _ _).star_eq]

/-- Every `aliceWordPow n l` belongs to `aliceSubalgebraPow n`. -/
theorem aliceWordPow_mem_aliceSubalgebraPow (n : ℕ) (l : List (Fin n × X × A)) :
    (aliceWordPow n l : MaxTensorPow (UniversalBilocalCStar X Y Z A B C) n) ∈
      aliceSubalgebraPow n := by
  change _ ∈ (aliceSubalgebraPow (X := X) (Y := Y) (Z := Z) (A := A) (B := B) (C := C) n :
    Set (MaxTensorPow (UniversalBilocalCStar X Y Z A B C) n))
  rw [← closure_span_range_aliceWordPow n]
  exact subset_closure (Submodule.subset_span ⟨l, rfl⟩)

/-- Every `bobWordPow n l` belongs to `bobSubalgebraPow n`. -/
theorem bobWordPow_mem_bobSubalgebraPow (n : ℕ) (l : List (Fin n × Y × B)) :
    (bobWordPow n l : MaxTensorPow (UniversalBilocalCStar X Y Z A B C) n) ∈
      bobSubalgebraPow n := by
  change _ ∈ (bobSubalgebraPow (X := X) (Y := Y) (Z := Z) (A := A) (B := B) (C := C) n :
    Set (MaxTensorPow (UniversalBilocalCStar X Y Z A B C) n))
  rw [← closure_span_range_bobWordPow n]
  exact subset_closure (Submodule.subset_span ⟨l, rfl⟩)

/-- Every `charlieWordPow n l` belongs to `charlieSubalgebraPow n`. -/
theorem charlieWordPow_mem_charlieSubalgebraPow (n : ℕ) (l : List (Fin n × Z × C)) :
    (charlieWordPow n l : MaxTensorPow (UniversalBilocalCStar X Y Z A B C) n) ∈
      charlieSubalgebraPow n := by
  change _ ∈ (charlieSubalgebraPow (X := X) (Y := Y) (Z := Z) (A := A) (B := B) (C := C) n :
    Set (MaxTensorPow (UniversalBilocalCStar X Y Z A B C) n))
  rw [← closure_span_range_charlieWordPow n]
  exact subset_closure (Submodule.subset_span ⟨l, rfl⟩)

/-- Linear combinations of multi-copy word products `aliceWordPow n lA * bobWordPow n lB *
charlieWordPow n lC` are norm-dense in `MaxTensorPow D n`. -/
theorem dense_span_wordPow_triples (n : ℕ) :
    Dense (Submodule.span ℂ
      {u : MaxTensorPow (UniversalBilocalCStar X Y Z A B C) n |
        ∃ (lA : List (Fin n × X × A)) (lB : List (Fin n × Y × B)) (lC : List (Fin n × Z × C)),
          u = aliceWordPow n lA * bobWordPow n lB * charlieWordPow n lC} :
      Set (MaxTensorPow (UniversalBilocalCStar X Y Z A B C) n)) := by
  let D := UniversalBilocalCStar X Y Z A B C
  let W : Set (MaxTensorPow D n) :=
    {u | ∃ lA lB lC, u = aliceWordPow n lA * bobWordPow n lB * charlieWordPow n lC}
  have hAB (lA : List (Fin n × X × A)) (lB : List (Fin n × Y × B)) :=
    commute_of_mem_aliceSubalgebraPow_bobSubalgebraPow (Z := Z) (C := C)
      (aliceWordPow_mem_aliceSubalgebraPow n lA) (bobWordPow_mem_bobSubalgebraPow n lB)
  have hBC (lB : List (Fin n × Y × B)) (lC : List (Fin n × Z × C)) :=
    commute_of_mem_bobSubalgebraPow_charlieSubalgebraPow (X := X) (A := A)
      (bobWordPow_mem_bobSubalgebraPow n lB) (charlieWordPow_mem_charlieSubalgebraPow n lC)
  have hCA (lC : List (Fin n × Z × C)) (lA : List (Fin n × X × A)) :=
    commute_of_mem_charlieSubalgebraPow_aliceSubalgebraPow (Y := Y) (B := B)
      (charlieWordPow_mem_charlieSubalgebraPow n lC) (aliceWordPow_mem_aliceSubalgebraPow n lA)
  have h1 : (1 : MaxTensorPow D n) ∈ W := ⟨[], [], [], by simp⟩
  have hmul : ∀ u ∈ W, ∀ v ∈ W, u * v ∈ W := by
    rintro _ ⟨lA₁, lB₁, lC₁, rfl⟩ _ ⟨lA₂, lB₂, lC₂, rfl⟩
    refine ⟨lA₁ ++ lA₂, lB₁ ++ lB₂, lC₁ ++ lC₂, ?_⟩
    rw [show (aliceWordPow n (lA₁ ++ lA₂) : MaxTensorPow D n) =
        aliceWordPow n lA₁ * aliceWordPow n lA₂ by simp,
      show (bobWordPow n (lB₁ ++ lB₂) : MaxTensorPow D n) =
        bobWordPow n lB₁ * bobWordPow n lB₂ by simp,
      show (charlieWordPow n (lC₁ ++ lC₂) : MaxTensorPow D n) =
        charlieWordPow n lC₁ * charlieWordPow n lC₂ by simp]
    have h₁ : (bobWordPow n lB₁ * charlieWordPow n lC₁ * aliceWordPow n lA₂ : MaxTensorPow D n) =
        aliceWordPow n lA₂ * (bobWordPow n lB₁ * charlieWordPow n lC₁) :=
      (((hAB lA₂ lB₁).mul_right (hCA lC₁ lA₂).symm).symm).eq
    have h₂ : (charlieWordPow n lC₁ * bobWordPow n lB₂ : MaxTensorPow D n) =
        bobWordPow n lB₂ * charlieWordPow n lC₁ := (hBC lB₂ lC₁).symm.eq
    calc (aliceWordPow n lA₁ * bobWordPow n lB₁ * charlieWordPow n lC₁ *
          (aliceWordPow n lA₂ * bobWordPow n lB₂ * charlieWordPow n lC₂) : MaxTensorPow D n)
      _ = aliceWordPow n lA₁ * (bobWordPow n lB₁ * charlieWordPow n lC₁ * aliceWordPow n lA₂) *
            (bobWordPow n lB₂ * charlieWordPow n lC₂) := by simp only [mul_assoc]
      _ = aliceWordPow n lA₁ * aliceWordPow n lA₂ *
            (bobWordPow n lB₁ * (charlieWordPow n lC₁ * bobWordPow n lB₂)) *
            charlieWordPow n lC₂ := by rw [h₁]; simp only [mul_assoc]
      _ = _ := by rw [h₂]; simp only [mul_assoc]
  have hst : ∀ u ∈ W, star u ∈ W := by
    rintro _ ⟨lA, lB, lC, rfl⟩; refine ⟨lA.reverse, lB.reverse, lC.reverse, ?_⟩
    rw [star_mul, star_mul,
      show star (aliceWordPow n lA : MaxTensorPow D n) = aliceWordPow n lA.reverse by
        simpa using star_list_prod (fun t : Fin n × X × A ↦
          (includeCopy t.1 (genA t.2.1 t.2.2) : MaxTensorPow D n))
          (fun t ↦ by rw [← map_star, (isSelfAdjoint_genA _ _).star_eq]) lA,
      show star (bobWordPow n lB : MaxTensorPow D n) = bobWordPow n lB.reverse by
        simpa using star_list_prod (fun t : Fin n × Y × B ↦
          (includeCopy t.1 (genB t.2.1 t.2.2) : MaxTensorPow D n))
          (fun t ↦ by rw [← map_star, (isSelfAdjoint_genB _ _).star_eq]) lB,
      show star (charlieWordPow n lC : MaxTensorPow D n) = charlieWordPow n lC.reverse by
        simpa using star_list_prod (fun t : Fin n × Z × C ↦
          (includeCopy t.1 (genC t.2.1 t.2.2) : MaxTensorPow D n))
          (fun t ↦ by rw [← map_star, (isSelfAdjoint_genC _ _).star_eq]) lC,
      (hAB lA.reverse lB.reverse).symm.eq, ← mul_assoc, (hCA lC.reverse lA.reverse).eq, mul_assoc,
      (hBC lB.reverse lC.reverse).symm.eq, mul_assoc]
  let S := (spanStarSubalgebra h1 hmul hst).topologicalClosure
  have hcopy (i : Fin n) (d : D) : includeCopy i d ∈ S := by
    let T := S.comap (includeCopy (D := D) i)
    have hcl : IsClosed (T : Set D) :=
      (StarSubalgebra.isClosed_topologicalClosure _).preimage
        (StarAlgebra.continuous_starHom (includeCopy (D := D) i))
    have hsub : {u : D | ∃ (lA : List (X × A)) (lB : List (Y × B)) (lC : List (Z × C)),
        u = aliceWord lA * bobWord lB * charlieWord lC} ⊆ (T : Set D) := by
      rintro _ ⟨lA, lB, lC, rfl⟩
      change includeCopy i (aliceWord lA * bobWord lB * charlieWord lC) ∈ S
      refine StarSubalgebra.le_topologicalClosure _ ?_
      change _ ∈ Submodule.span ℂ W
      refine Submodule.subset_span ⟨lA.map fun p ↦ (i, p), lB.map fun p ↦ (i, p),
        lC.map fun p ↦ (i, p), ?_⟩
      have hmapA : includeCopy i (aliceWord lA : D) =
          aliceWordPow n (lA.map fun p ↦ (i, p)) := by
        rw [aliceWord_apply, aliceWordPow_apply, map_list_prod, List.map_map, List.map_map]; rfl
      have hmapB : includeCopy i (bobWord lB : D) =
          bobWordPow n (lB.map fun p ↦ (i, p)) := by
        rw [bobWord_apply, bobWordPow_apply, map_list_prod, List.map_map, List.map_map]; rfl
      have hmapC : includeCopy i (charlieWord lC : D) =
          charlieWordPow n (lC.map fun p ↦ (i, p)) := by
        rw [charlieWord_apply, charlieWordPow_apply, map_list_prod, List.map_map, List.map_map]
        rfl
      rw [map_mul, map_mul, hmapA, hmapB, hmapC]
    exact closure_minimal
      (Submodule.span_le (p := T.toSubmodule).mpr hsub) hcl (dense_span_word_triples d)
  have hadj : StarAlgebra.adjoin ℂ (⋃ i : Fin n, Set.range (includeCopy (D := D) i)) ≤ S :=
    StarAlgebra.adjoin_le <| by
      rintro _ ⟨_, ⟨i, rfl⟩, d, rfl⟩; exact hcopy i d
  rw [dense_iff_closure_eq]
  change (S : Set (MaxTensorPow D n)) = Set.univ
  exact Set.eq_univ_of_forall fun x ↦ closure_minimal hadj
    (StarSubalgebra.isClosed_topologicalClosure _) (dense_adjoin_includeCopy x)

/-- Equality of two continuous linear functionals on the norm closure of a complex linear span
follows from agreement on the spanning set. -/
theorem eq_on_closure_span {E : Type*} [CStarAlgebra E] {f g : E →L[ℂ] ℂ} {W : Set E}
    (hW : ∀ w ∈ W, f w = g w) {x : E} (hx : x ∈ closure (Submodule.span ℂ W : Set E)) :
    f x = g x :=
  closure_minimal (Submodule.span_le (p := LinearMap.eqLocus f.toLinearMap g.toLinearMap).mpr hW)
    (isClosed_eq f.continuous g.continuous) hx

/-- Permutation invariance of a weak-$*$ continuous functional `ρ` on `MaxTensorPow D n` over all
word-triple products is equivalent to full $S_n$-invariance on `MaxTensorPow D n`. -/
theorem forall_permAut_eq_iff_wordPow {n : ℕ}
    {ρ : WeakDual ℂ (MaxTensorPow (UniversalBilocalCStar X Y Z A B C) n)} :
    (∀ (π : Equiv.Perm (Fin n)) (lA : List (Fin n × X × A)) (lB : List (Fin n × Y × B))
        (lC : List (Fin n × Z × C)),
      ρ (permAut π (aliceWordPow n lA * bobWordPow n lB * charlieWordPow n lC)) =
        ρ (aliceWordPow n lA * bobWordPow n lB * charlieWordPow n lC)) ↔
      ∀ (π : Equiv.Perm (Fin n)) (x : MaxTensorPow (UniversalBilocalCStar X Y Z A B C) n),
        ρ (permAut π x) = ρ x := by
  refine ⟨fun h π x ↦ ?_, fun h π lA lB lC ↦ h π _⟩
  let D := UniversalBilocalCStar X Y Z A B C
  let permCLM : MaxTensorPow D n →L[ℂ] MaxTensorPow D n :=
    { (permAut (D := D) π).toStarAlgHom.toLinearMap with
      cont := StarAlgebra.continuous_starHom (permAut π).toStarAlgHom }
  exact eq_on_closure_span
    (f := (toStrongDual ρ).comp permCLM) (g := toStrongDual ρ)
    (by rintro _ ⟨lA, lB, lC, rfl⟩; exact h π lA lB lC)
    (dense_span_wordPow_triples n x)

end MultiCopySubalgebras

/-! ### 3. Polarization Hierarchies and Completeness -/

section PolarizationHierarchies

/-- Infinite-level counterexample for raw non-self-adjoint POVM words: on
`UniversalBilocalCStar (Fin 2) Unit Unit (Fin 2) (Fin 2) (Fin 2)` with
`a = aliceWord [(0, 0), (1, 0)]` and `c = charlieWord [((), 0)]`, there exists a symmetric state
`ω ∈ symmetricStateSpace D` satisfying `ω (includeFinitePow 4 (factorizationElem a c)) = 0` whose
unique de Finetti probability measure `μ` satisfies
`productState ℕ τ.1 τ.2 (includeFinitePow 4 (factorizationElem a c)) ≠ 0` and
`¬ IsFactorizedUniversalState τ.1` for `μ`-almost every `τ`. -/
theorem exists_symmetricState_factorizationElem_eq_zero_not_ae
    {ms : MeasurableSpace
      (TauCeti.stateSpace (UniversalBilocalCStar (Fin 2) Unit Unit (Fin 2) (Fin 2) (Fin 2)))}
    [BorelSpace
      (TauCeti.stateSpace (UniversalBilocalCStar (Fin 2) Unit Unit (Fin 2) (Fin 2) (Fin 2)))] :
    let D := UniversalBilocalCStar (Fin 2) Unit Unit (Fin 2) (Fin 2) (Fin 2)
    let a : D := aliceWord [(0, 0), (1, 0)]
    let c : D := charlieWord [((), 0)]
    ∃ (ω : WeakDual ℂ (MaxTensorInf D)) (hω : ω ∈ symmetricStateSpace D),
      ω (includeFinitePow 4 (factorizationElem a c)) = 0 ∧
        (∀ᵐ τ ∂deFinettiMeasure ω hω,
          productState ℕ τ.1 τ.2 (includeFinitePow 4 (factorizationElem a c)) ≠ 0 ∧
            ¬ IsFactorizedUniversalState τ.1) := by
  intro D a c
  obtain ⟨σ, σ', hσ, hσ', hσ_d, _, hσ'_d, _, _, _, _, _, hσ_ne, hσ'_ne, _⟩ :=
    exists_factorizationElem_productState_re_neg
  let ω : WeakDual ℂ (MaxTensorInf D) :=
    (1 / 2 : ℝ) • productState ℕ σ hσ + (1 / 2 : ℝ) • productState ℕ σ' hσ'
  have hω : ω ∈ symmetricStateSpace D :=
    convex_symmetricStateSpace (productState_mem_symmetricStateSpace σ hσ)
      (productState_mem_symmetricStateSpace σ' hσ') (by norm_num) (by norm_num) (by norm_num)
  have hval_σ : productState ℕ σ hσ (includeFinitePow 4 (factorizationElem a c)) = -1 / 64 := by
    rw [productState_includeFinitePow, productStatePow_factorizationElem, hσ_d, mul_pow,
      Complex.I_sq]; norm_num
  have hval_σ' : productState ℕ σ' hσ' (includeFinitePow 4 (factorizationElem a c)) = 1 / 64 := by
    rw [productState_includeFinitePow, productStatePow_factorizationElem, hσ'_d]; norm_num
  have hω_zero : ω (includeFinitePow 4 (factorizationElem a c)) = 0 := by
    change ((1 / 2 : ℝ) : ℂ) * productState ℕ σ hσ (includeFinitePow 4 (factorizationElem a c)) +
      ((1 / 2 : ℝ) : ℂ) * productState ℕ σ' hσ' (includeFinitePow 4 (factorizationElem a c)) = 0
    rw [hval_σ, hval_σ']; push_cast; ring
  let s₁ : TauCeti.stateSpace D := ⟨σ, hσ⟩
  let s₂ : TauCeti.stateSpace D := ⟨σ', hσ'⟩
  let μ₀ : Measure (TauCeti.stateSpace D) :=
    ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac s₁ + ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac s₂
  have _ : IsProbabilityMeasure μ₀ := ⟨by
    simp only [μ₀, add_apply, smul_apply, Measure.dirac_apply_of_mem (mem_univ _),
      smul_eq_mul, mul_one, ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num⟩
  have hμ₀_rep (x : MaxTensorInf D) :
      ω x = ∫ τ : TauCeti.stateSpace D, productState ℕ τ.1 τ.2 x ∂μ₀ := by
    have hc := continuous_productState_eval (ι := ℕ) x
    have hint₁ : Integrable (fun τ : TauCeti.stateSpace D ↦ productState ℕ τ.1 τ.2 x)
        (ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac s₁) :=
      (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).smul_measure
        ENNReal.ofReal_ne_top
    have hint₂ : Integrable (fun τ : TauCeti.stateSpace D ↦ productState ℕ τ.1 τ.2 x)
        (ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac s₂) :=
      (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).smul_measure
        ENNReal.ofReal_ne_top
    dsimp only [μ₀]
    rw [integral_add_measure hint₁ hint₂, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac, ENNReal.toReal_ofReal (by positivity)]
    rfl
  have hμ_eq : deFinettiMeasure ω hω = μ₀ := (eq_deFinettiMeasure hω hμ₀_rep).symm
  refine ⟨ω, hω, hω_zero, ?_⟩
  rw [hμ_eq]
  have ha_mem : a ∈ aliceSubalgebra := aliceWord_mem_aliceSubalgebra _
  have hc_mem : c ∈ charlieSubalgebra := charlieWord_mem_charlieSubalgebra _
  have hs₁ : productState ℕ s₁.1 s₁.2 (includeFinitePow 4 (factorizationElem a c)) ≠ 0 ∧
      ¬ IsFactorizedUniversalState s₁.1 :=
    ⟨by rw [hval_σ]; norm_num,
      fun hf ↦ hσ_ne ((isFactorizedUniversalState_iff.mp hf).2 a ha_mem c hc_mem)⟩
  have hs₂ : productState ℕ s₂.1 s₂.2 (includeFinitePow 4 (factorizationElem a c)) ≠ 0 ∧
      ¬ IsFactorizedUniversalState s₂.1 :=
    ⟨by rw [hval_σ']; norm_num,
      fun hf ↦ hσ'_ne ((isFactorizedUniversalState_iff.mp hf).2 a ha_mem c hc_mem)⟩
  rw [ae_iff]
  have hsub : {τ : TauCeti.stateSpace D |
      ¬ (productState ℕ τ.1 τ.2 (includeFinitePow 4 (factorizationElem a c)) ≠ 0 ∧
        ¬ IsFactorizedUniversalState τ.1)} ⊆ ({s₁, s₂} : Set (TauCeti.stateSpace D))ᶜ := by
    intro τ hτ hmem
    rcases hmem with rfl | rfl
    · exact hτ hs₁
    · exact hτ hs₂
  refine measure_mono_null hsub ?_
  have hmeas : MeasurableSet (({s₁, s₂} : Set (TauCeti.stateSpace D))ᶜ) :=
    ((measurableSet_singleton s₁).union (measurableSet_singleton s₂)).compl
  simp [μ₀, Measure.dirac_apply' _ hmeas]

section SelfAdjointWordBasis
variable {X Y Z A B C : Type u} [Fintype A] [Fintype B] [Fintype C]

/-- Self-adjoint real part $\frac{1}{2}(a + a^*)$ of an Alice word `aliceWord l`. -/
def symAliceWord (l : List (X × A)) : UniversalBilocalCStar X Y Z A B C :=
  (1 / 2 : ℂ) • (aliceWord l + star (aliceWord l))

/-- Self-adjoint imaginary part $\frac{-i}{2}(a - a^*)$ of an Alice word `aliceWord l`. -/
def skewAliceWord (l : List (X × A)) : UniversalBilocalCStar X Y Z A B C :=
  (-Complex.I / 2 : ℂ) • (aliceWord l - star (aliceWord l))

/-- Combined Boolean-indexed self-adjoint Alice word basis element. -/
def saAliceWord (b : Bool) (l : List (X × A)) : UniversalBilocalCStar X Y Z A B C :=
  if b then skewAliceWord l else symAliceWord l

/-- Self-adjoint real part $\frac{1}{2}(c + c^*)$ of a Charlie word `charlieWord l`. -/
def symCharlieWord (l : List (Z × C)) : UniversalBilocalCStar X Y Z A B C :=
  (1 / 2 : ℂ) • (charlieWord l + star (charlieWord l))

/-- Self-adjoint imaginary part $\frac{-i}{2}(c - c^*)$ of a Charlie word `charlieWord l`. -/
def skewCharlieWord (l : List (Z × C)) : UniversalBilocalCStar X Y Z A B C :=
  (-Complex.I / 2 : ℂ) • (charlieWord l - star (charlieWord l))

/-- Combined Boolean-indexed self-adjoint Charlie word basis element. -/
def saCharlieWord (b : Bool) (l : List (Z × C)) : UniversalBilocalCStar X Y Z A B C :=
  if b then skewCharlieWord l else symCharlieWord l

/-- Explicit formula for `symAliceWord`. -/
@[simp] theorem symAliceWord_apply (l : List (X × A)) :
    (symAliceWord l : UniversalBilocalCStar X Y Z A B C) =
      (1 / 2 : ℂ) • (aliceWord l + star (aliceWord l)) := by rfl

/-- Explicit formula for `skewAliceWord`. -/
@[simp] theorem skewAliceWord_apply (l : List (X × A)) :
    (skewAliceWord l : UniversalBilocalCStar X Y Z A B C) =
      (-Complex.I / 2 : ℂ) • (aliceWord l - star (aliceWord l)) := by rfl

/-- Explicit formula for `saAliceWord`. -/
@[simp] theorem saAliceWord_apply (b : Bool) (l : List (X × A)) :
    (saAliceWord b l : UniversalBilocalCStar X Y Z A B C) =
      if b then skewAliceWord l else symAliceWord l := by rfl

/-- Explicit formula for `symCharlieWord`. -/
@[simp] theorem symCharlieWord_apply (l : List (Z × C)) :
    (symCharlieWord l : UniversalBilocalCStar X Y Z A B C) =
      (1 / 2 : ℂ) • (charlieWord l + star (charlieWord l)) := by rfl

/-- Explicit formula for `skewCharlieWord`. -/
@[simp] theorem skewCharlieWord_apply (l : List (Z × C)) :
    (skewCharlieWord l : UniversalBilocalCStar X Y Z A B C) =
      (-Complex.I / 2 : ℂ) • (charlieWord l - star (charlieWord l)) := by rfl

/-- Explicit formula for `saCharlieWord`. -/
@[simp] theorem saCharlieWord_apply (b : Bool) (l : List (Z × C)) :
    (saCharlieWord b l : UniversalBilocalCStar X Y Z A B C) =
      if b then skewCharlieWord l else symCharlieWord l := by rfl

private lemma isSelfAdjoint_saPart {E : Type*} [Ring E] [StarRing E] [Module ℂ E]
    [StarModule ℂ E] (b : Bool) (w : E) :
    IsSelfAdjoint (if b then (-Complex.I / 2 : ℂ) • (w - star w) else
      (1 / 2 : ℂ) • (w + star w)) := by
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> rw [IsSelfAdjoint]
  · rw [star_smul, star_add, star_star, show star (1 / 2 : ℂ) = 1 / 2 by simp, add_comm]
  · rw [star_smul, star_sub, star_star, show star (-Complex.I / 2 : ℂ) = Complex.I / 2 by simp,
      show (Complex.I / 2 : ℂ) = -(-Complex.I / 2) by ring, neg_smul, ← smul_neg, neg_sub]

private lemma sym_add_I_smul_skew {E : Type*} [Ring E] [StarRing E] [Module ℂ E] (w : E) :
    (1 / 2 : ℂ) • (w + star w) + Complex.I • ((-Complex.I / 2 : ℂ) • (w - star w)) = w := by
  rw [smul_smul, show Complex.I * (-Complex.I / 2) = (1 / 2 : ℂ) by
    calc Complex.I * (-Complex.I / 2) = -(Complex.I ^ 2) / 2 := by ring
      _ = 1 / 2 := by rw [Complex.I_sq]; norm_num,
    smul_add, smul_sub, add_add_sub_cancel, ← add_smul]
  norm_num

/-- Every `saAliceWord b l` is self-adjoint. -/
theorem isSelfAdjoint_saAliceWord (b : Bool) (l : List (X × A)) :
    IsSelfAdjoint (saAliceWord b l : UniversalBilocalCStar X Y Z A B C) := by
  simpa [saAliceWord_apply] using isSelfAdjoint_saPart b (aliceWord l)

/-- Every `saCharlieWord b l` is self-adjoint. -/
theorem isSelfAdjoint_saCharlieWord (b : Bool) (l : List (Z × C)) :
    IsSelfAdjoint (saCharlieWord b l : UniversalBilocalCStar X Y Z A B C) := by
  simpa [saCharlieWord_apply] using isSelfAdjoint_saPart b (charlieWord l)

/-- Every `saAliceWord b l` belongs to `aliceSubalgebra`. -/
theorem saAliceWord_mem_aliceSubalgebra (b : Bool) (l : List (X × A)) :
    (saAliceWord b l : UniversalBilocalCStar X Y Z A B C) ∈ aliceSubalgebra := by
  have h := aliceWord_mem_aliceSubalgebra (X := X) (Y := Y) (Z := Z) (A := A) (B := B) (C := C) l
  have hs : star (aliceWord l : UniversalBilocalCStar X Y Z A B C) ∈ aliceSubalgebra := star_mem h
  cases b <;> simp only [saAliceWord_apply, symAliceWord_apply, skewAliceWord_apply,
    Bool.false_eq_true, ↓reduceIte]
  · exact Subalgebra.smul_mem aliceSubalgebra.toSubalgebra (add_mem h hs) _
  · exact Subalgebra.smul_mem aliceSubalgebra.toSubalgebra (sub_mem h hs) _

/-- Every `saCharlieWord b l` belongs to `charlieSubalgebra`. -/
theorem saCharlieWord_mem_charlieSubalgebra (b : Bool) (l : List (Z × C)) :
    (saCharlieWord b l : UniversalBilocalCStar X Y Z A B C) ∈ charlieSubalgebra := by
  have h := charlieWord_mem_charlieSubalgebra (X := X) (Y := Y) (Z := Z) (A := A) (B := B)
    (C := C) l
  have hs : star (charlieWord l : UniversalBilocalCStar X Y Z A B C) ∈ charlieSubalgebra :=
    star_mem h
  cases b <;> simp only [saCharlieWord_apply, symCharlieWord_apply, skewCharlieWord_apply,
    Bool.false_eq_true, ↓reduceIte]
  · exact Subalgebra.smul_mem charlieSubalgebra.toSubalgebra (add_mem h hs) _
  · exact Subalgebra.smul_mem charlieSubalgebra.toSubalgebra (sub_mem h hs) _

/-- Cartesian decomposition `aliceWord l = symAliceWord l + I • skewAliceWord l`. -/
theorem symAliceWord_add_I_smul_skewAliceWord (l : List (X × A)) :
    (symAliceWord l + Complex.I • skewAliceWord l : UniversalBilocalCStar X Y Z A B C) =
      aliceWord l :=
  sym_add_I_smul_skew _

/-- Cartesian decomposition `charlieWord l = symCharlieWord l + I • skewCharlieWord l`. -/
theorem symCharlieWord_add_I_smul_skewCharlieWord (l : List (Z × C)) :
    (symCharlieWord l + Complex.I • skewCharlieWord l : UniversalBilocalCStar X Y Z A B C) =
      charlieWord l :=
  sym_add_I_smul_skew _

/-- Equivalence between `IsFactorizedUniversalState` and factorization on all self-adjoint word
basis pairs `(saAliceWord bA lA, saCharlieWord bC lC)`. -/
theorem isFactorizedUniversalState_iff_saWords
    {ρ : WeakDual ℂ (UniversalBilocalCStar X Y Z A B C)} :
    IsFactorizedUniversalState ρ ↔
      ρ ∈ TauCeti.stateSpace (UniversalBilocalCStar X Y Z A B C) ∧
        ∀ (bA bC : Bool) (lA : List (X × A)) (lC : List (Z × C)),
          ρ (saAliceWord bA lA * saCharlieWord bC lC) =
            ρ (saAliceWord bA lA) * ρ (saCharlieWord bC lC) := by
  refine ⟨fun h ↦ ⟨(isFactorizedUniversalState_iff.mp h).1, fun bA bC lA lC ↦
    (isFactorizedUniversalState_iff.mp h).2 _ (saAliceWord_mem_aliceSubalgebra bA lA) _
      (saCharlieWord_mem_charlieSubalgebra bC lC)⟩,
    fun ⟨hρ, hsa⟩ ↦ isFactorizedUniversalState_iff_words.mpr ⟨hρ, fun lA lC ↦ ?_⟩⟩
  have hlinA {u₁ u₂ w : UniversalBilocalCStar X Y Z A B C}
      (h₁ : ρ (u₁ * w) = ρ u₁ * ρ w) (h₂ : ρ (u₂ * w) = ρ u₂ * ρ w) (z : ℂ) :
      ρ ((u₁ + z • u₂) * w) = ρ (u₁ + z • u₂) * ρ w := by
    rw [add_mul, smul_mul_assoc, map_add, map_smul, map_add, map_smul, h₁, h₂, smul_eq_mul]; ring
  have hlinC {u w₁ w₂ : UniversalBilocalCStar X Y Z A B C}
      (h₁ : ρ (u * w₁) = ρ u * ρ w₁) (h₂ : ρ (u * w₂) = ρ u * ρ w₂) (z : ℂ) :
      ρ (u * (w₁ + z • w₂)) = ρ u * ρ (w₁ + z • w₂) := by
    rw [mul_add, mul_smul_comm, map_add, map_smul, map_add, map_smul, h₁, h₂, smul_eq_mul]; ring
  have h₀₀ := hsa false false lA lC
  have h₀₁ := hsa false true lA lC
  have h₁₀ := hsa true false lA lC
  have h₁₁ := hsa true true lA lC
  simp only [saAliceWord_apply, saCharlieWord_apply, Bool.false_eq_true, ↓reduceIte]
    at h₀₀ h₀₁ h₁₀ h₁₁
  rw [← symAliceWord_add_I_smul_skewAliceWord lA, ← symCharlieWord_add_I_smul_skewCharlieWord lC]
  exact hlinA (hlinC h₀₀ h₀₁ Complex.I) (hlinC h₁₀ h₁₁ Complex.I) Complex.I

/-- Level-`n` feasible state (`4 ≤ n`) for the Hermitian word-basis polarization hierarchy. -/
def IsPolarizationFeasibleState (n : ℕ) (hn : 4 ≤ n)
    (ρ : WeakDual ℂ (MaxTensorPow (UniversalBilocalCStar X Y Z A B C) n)) : Prop :=
  ρ ∈ TauCeti.stateSpace (MaxTensorPow (UniversalBilocalCStar X Y Z A B C) n) ∧
    (∀ (π : Equiv.Perm (Fin n)) (lA : List (Fin n × X × A)) (lB : List (Fin n × Y × B))
        (lC : List (Fin n × Z × C)),
      ρ (permAut π (aliceWordPow n lA * bobWordPow n lB * charlieWordPow n lC)) =
        ρ (aliceWordPow n lA * bobWordPow n lB * charlieWordPow n lC)) ∧
    ∀ (lA : List (X × A)) (lC : List (Z × C)),
      ρ (castLeHom hn (hermitianFactorizationElem (aliceWord lA) (charlieWord lC))) = 0

/-- Unfolding characterization of `IsPolarizationFeasibleState`. -/
@[simp] theorem isPolarizationFeasibleState_iff {n : ℕ} {hn : 4 ≤ n}
    {ρ : WeakDual ℂ (MaxTensorPow (UniversalBilocalCStar X Y Z A B C) n)} :
    IsPolarizationFeasibleState n hn ρ ↔
      ρ ∈ TauCeti.stateSpace (MaxTensorPow (UniversalBilocalCStar X Y Z A B C) n) ∧
        (∀ (π : Equiv.Perm (Fin n)) (lA : List (Fin n × X × A)) (lB : List (Fin n × Y × B))
            (lC : List (Fin n × Z × C)),
          ρ (permAut π (aliceWordPow n lA * bobWordPow n lB * charlieWordPow n lC)) =
            ρ (aliceWordPow n lA * bobWordPow n lB * charlieWordPow n lC)) ∧
        ∀ (lA : List (X × A)) (lC : List (Z × C)),
          ρ (castLeHom hn (hermitianFactorizationElem (aliceWord lA) (charlieWord lC))) = 0 :=
  Iff.rfl

/-- Level-`n` feasible state (`4 ≤ n`) for the literal-`factorizationElem` polarization hierarchy
over the self-adjoint word bases `saAliceWord` and `saCharlieWord`. -/
def IsSAPolarizationFeasibleState (n : ℕ) (hn : 4 ≤ n)
    (ρ : WeakDual ℂ (MaxTensorPow (UniversalBilocalCStar X Y Z A B C) n)) : Prop :=
  ρ ∈ TauCeti.stateSpace (MaxTensorPow (UniversalBilocalCStar X Y Z A B C) n) ∧
    (∀ (π : Equiv.Perm (Fin n)) (lA : List (Fin n × X × A)) (lB : List (Fin n × Y × B))
        (lC : List (Fin n × Z × C)),
      ρ (permAut π (aliceWordPow n lA * bobWordPow n lB * charlieWordPow n lC)) =
        ρ (aliceWordPow n lA * bobWordPow n lB * charlieWordPow n lC)) ∧
    ∀ (bA bC : Bool) (lA : List (X × A)) (lC : List (Z × C)),
      ρ (castLeHom hn (factorizationElem (saAliceWord bA lA) (saCharlieWord bC lC))) = 0

/-- Unfolding characterization of `IsSAPolarizationFeasibleState`. -/
@[simp] theorem isSAPolarizationFeasibleState_iff {n : ℕ} {hn : 4 ≤ n}
    {ρ : WeakDual ℂ (MaxTensorPow (UniversalBilocalCStar X Y Z A B C) n)} :
    IsSAPolarizationFeasibleState n hn ρ ↔
      ρ ∈ TauCeti.stateSpace (MaxTensorPow (UniversalBilocalCStar X Y Z A B C) n) ∧
        (∀ (π : Equiv.Perm (Fin n)) (lA : List (Fin n × X × A)) (lB : List (Fin n × Y × B))
            (lC : List (Fin n × Z × C)),
          ρ (permAut π (aliceWordPow n lA * bobWordPow n lB * charlieWordPow n lC)) =
            ρ (aliceWordPow n lA * bobWordPow n lB * charlieWordPow n lC)) ∧
        ∀ (bA bC : Bool) (lA : List (X × A)) (lC : List (Z × C)),
          ρ (castLeHom hn (factorizationElem (saAliceWord bA lA) (saCharlieWord bC lC))) = 0 :=
  Iff.rfl

/-- A symmetric product state `productStatePow n σ hσ` (`4 ≤ n`) satisfies
`IsPolarizationFeasibleState` iff `IsFactorizedUniversalState σ`. -/
theorem isPolarizationFeasibleState_productStatePow_iff {n : ℕ} (hn : 4 ≤ n)
    (σ : WeakDual ℂ (UniversalBilocalCStar X Y Z A B C))
    (hσ : σ ∈ TauCeti.stateSpace (UniversalBilocalCStar X Y Z A B C)) :
    IsPolarizationFeasibleState n hn (productStatePow n σ hσ) ↔
      IsFactorizedUniversalState σ := by
  rw [isPolarizationFeasibleState_iff, isFactorizedUniversalState_iff_words]
  refine ⟨fun ⟨_, _, h0⟩ ↦ ⟨hσ, fun lA lC ↦ ?_⟩, fun ⟨_, hwords⟩ ↦
    ⟨productState_mem_stateSpace σ hσ, fun π _ _ _ ↦ productState_permAut σ hσ π _,
      fun lA lC ↦ ?_⟩⟩
  · have h := h0 lA lC
    rw [castLeHom_def, productState_reindexHom] at h
    exact (productStatePow_hermitianFactorizationElem_re σ hσ
      (aliceWord lA) (charlieWord lC)).2.2.mp (by simpa using congrArg Complex.re h)
  · rw [castLeHom_def, productState_reindexHom,
      productStatePow_hermitianFactorizationElem σ hσ, hwords lA lC, sub_self, norm_zero]
    simp

/-- A symmetric product state `productStatePow n σ hσ` (`4 ≤ n`) satisfies
`IsSAPolarizationFeasibleState` iff `IsFactorizedUniversalState σ`. -/
theorem isSAPolarizationFeasibleState_productStatePow_iff {n : ℕ} (hn : 4 ≤ n)
    (σ : WeakDual ℂ (UniversalBilocalCStar X Y Z A B C))
    (hσ : σ ∈ TauCeti.stateSpace (UniversalBilocalCStar X Y Z A B C)) :
    IsSAPolarizationFeasibleState n hn (productStatePow n σ hσ) ↔
      IsFactorizedUniversalState σ := by
  rw [isSAPolarizationFeasibleState_iff, isFactorizedUniversalState_iff_saWords]
  refine ⟨fun ⟨_, _, h0⟩ ↦ ⟨hσ, fun bA bC lA lC ↦ ?_⟩, fun ⟨_, hwords⟩ ↦
    ⟨productState_mem_stateSpace σ hσ, fun π _ _ _ ↦ productState_permAut σ hσ π _,
      fun bA bC lA lC ↦ ?_⟩⟩
  · have h := h0 bA bC lA lC
    rw [castLeHom_def, productState_reindexHom, productStatePow_factorizationElem] at h
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp h)
  · rw [castLeHom_def, productState_reindexHom, productStatePow_factorizationElem,
      hwords bA bC lA lC, sub_self, zero_pow (by decide)]

/-- On symmetric product states (`4 ≤ n`), `IsPolarizationFeasibleState` and
`IsSAPolarizationFeasibleState` are equivalent. -/
theorem isPolarizationFeasibleState_productStatePow_iff_sa {n : ℕ} (hn : 4 ≤ n)
    (σ : WeakDual ℂ (UniversalBilocalCStar X Y Z A B C))
    (hσ : σ ∈ TauCeti.stateSpace (UniversalBilocalCStar X Y Z A B C)) :
    IsPolarizationFeasibleState n hn (productStatePow n σ hσ) ↔
      IsSAPolarizationFeasibleState n hn (productStatePow n σ hσ) :=
  (isPolarizationFeasibleState_productStatePow_iff hn σ hσ).trans
    (isSAPolarizationFeasibleState_productStatePow_iff hn σ hσ).symm

end SelfAdjointWordBasis

section PolarizationOptimization
variable {X Y Z A B C : Type u} [Fintype A] [Fintype B] [Fintype C]

/-- Equivalence between `Fin m` and the initial segment `{k : Fin n // (k : ℕ) < m}` for
`m ≤ n`. -/
def finSubLtEquiv {m n : ℕ} (h : m ≤ n) : Fin m ≃ {k : Fin n // (k : ℕ) < m} where
  toFun i := ⟨Fin.castLE h i, i.isLt⟩
  invFun k := ⟨(k.1 : ℕ), k.2⟩
  left_inv _ := Fin.ext rfl
  right_inv _ := Subtype.ext (Fin.ext rfl)

/-- Extension of a permutation on `Fin m` to `Fin n` (fixing indices `≥ m`) for `m ≤ n`. -/
def finPermCastLE {m n : ℕ} (h : m ≤ n) (π : Equiv.Perm (Fin m)) : Equiv.Perm (Fin n) :=
  π.extendDomain (finSubLtEquiv h)

/-- Action of `finPermCastLE h π` on `Fin.castLE h i`. -/
@[simp] theorem finPermCastLE_castLE {m n : ℕ} (h : m ≤ n) (π : Equiv.Perm (Fin m)) (i : Fin m) :
    finPermCastLE h π (Fin.castLE h i) = Fin.castLE h (π i) := by
  simpa [finPermCastLE, finSubLtEquiv] using π.extendDomain_apply_image (finSubLtEquiv h) i

/-- Prefix inclusions `castLeHom h` intertwine `permAut π` with `permAut (finPermCastLE h π)`. -/
theorem castLeHom_permAut {E : Type u} [CStarAlgebra E] {m n : ℕ} (h : m ≤ n)
    (π : Equiv.Perm (Fin m)) (x : MaxTensorPow E m) :
    castLeHom h (permAut π x) = permAut (finPermCastLE h π) (castLeHom h x) := by
  refine DFunLike.congr_fun (maxTensor_hom_ext
    (φ := (castLeHom h).comp (permAut π).toStarAlgHom)
    (ψ := (permAut (finPermCastLE h π)).toStarAlgHom.comp (castLeHom h)) fun i d ↦ ?_) x
  change castLeHom h (permAut π (includeCopy i d)) =
    permAut (finPermCastLE h π) (castLeHom h (includeCopy i d))
  rw [permAut_includeCopy, castLeHom_includeCopy, castLeHom_includeCopy, permAut_includeCopy,
    finPermCastLE_castLE]

/-- Real parts of evaluations of `z : E` on any subset `S ⊆ TauCeti.stateSpace E` are bounded
below by `-‖z‖`. -/
theorem bddBelow_re_image_stateSpace {E : Type u} [CStarAlgebra E] [PartialOrder E] (z : E)
    {S : Set (WeakDual ℂ E)} (hS : S ⊆ TauCeti.stateSpace E) :
    BddBelow ((fun ρ : WeakDual ℂ E ↦ (ρ z).re) '' S) := by
  refine ⟨-‖z‖, ?_⟩
  rintro _ ⟨ρ, hρ, rfl⟩
  have hle : |(ρ z).re| ≤ ‖z‖ :=
    (Complex.abs_re_le_norm (ρ z)).trans (TauCeti.norm_apply_le_of_mem_stateSpace (hS hρ) z)
  exact neg_le_of_abs_le hle

/-- Sequential weak-$*$ compactness of `TauCeti.stateSpace (MaxTensorInf E)` for separable `E`. -/
theorem exists_subseq_tendsto_stateSpace_maxTensorInf {E : Type u} [CStarAlgebra E]
    [SeparableSpace E]
    (ω : ℕ → WeakDual ℂ (MaxTensorInf E)) (hω : ∀ k, ω k ∈ TauCeti.stateSpace (MaxTensorInf E)) :
    ∃ (ω₀ : WeakDual ℂ (MaxTensorInf E)) (_ : ω₀ ∈ TauCeti.stateSpace (MaxTensorInf E))
      (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (ω ∘ φ) atTop (𝓝 ω₀) := by
  let _ : MetrizableSpace (TauCeti.stateSpace (MaxTensorInf E)) :=
    metrizableSpace_stateSpace (MaxTensorInf E)
  obtain ⟨⟨ω₀, hω₀⟩, -, φ, hφ_mono, hφ_lim⟩ :=
    isCompact_univ.tendsto_subseq (x := fun k : ℕ ↦ (⟨ω k, hω k⟩ :
      TauCeti.stateSpace (MaxTensorInf E))) (fun _ ↦ mem_univ _)
  exact ⟨ω₀, hω₀, φ, hφ_mono, continuous_subtype_val.continuousAt.tendsto.comp hφ_lim⟩

private def IsGenPolFeasible {κ : Type u}
    (y : κ → MaxTensorPow (UniversalBilocalCStar X Y Z A B C) 4) (n : ℕ) (hn : 4 ≤ n)
    (ρ : WeakDual ℂ (MaxTensorPow (UniversalBilocalCStar X Y Z A B C) n)) : Prop :=
  ρ ∈ TauCeti.stateSpace (MaxTensorPow (UniversalBilocalCStar X Y Z A B C) n) ∧
    (∀ (π : Equiv.Perm (Fin n)) (lA : List (Fin n × X × A)) (lB : List (Fin n × Y × B))
        (lC : List (Fin n × Z × C)),
      ρ (permAut π (aliceWordPow n lA * bobWordPow n lB * charlieWordPow n lC)) =
        ρ (aliceWordPow n lA * bobWordPow n lB * charlieWordPow n lC)) ∧
    ∀ k : κ, ρ (castLeHom hn (y k)) = 0

private lemma isCompact_genPolFeasible {κ : Type u}
    (y : κ → MaxTensorPow (UniversalBilocalCStar X Y Z A B C) 4) (n : ℕ) (hn : 4 ≤ n) :
    IsCompact {ρ : WeakDual ℂ (MaxTensorPow (UniversalBilocalCStar X Y Z A B C) n) |
      IsGenPolFeasible y n hn ρ} := by
  refine TauCeti.isCompact_stateSpace.of_isClosed_subset ?_ fun _ h ↦ h.1
  have heq : {ρ : WeakDual ℂ (MaxTensorPow (UniversalBilocalCStar X Y Z A B C) n) |
        IsGenPolFeasible y n hn ρ} =
      TauCeti.stateSpace (MaxTensorPow (UniversalBilocalCStar X Y Z A B C) n) ∩
        ((⋂ (π : Equiv.Perm (Fin n)) (lA : List (Fin n × X × A)) (lB : List (Fin n × Y × B))
            (lC : List (Fin n × Z × C)),
          {ρ | ρ (permAut π (aliceWordPow n lA * bobWordPow n lB * charlieWordPow n lC)) =
            ρ (aliceWordPow n lA * bobWordPow n lB * charlieWordPow n lC)}) ∩
          ⋂ k : κ, {ρ | ρ (castLeHom hn (y k)) = 0}) := by
    ext ρ
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter]
    rfl
  rw [heq]
  exact TauCeti.isClosed_stateSpace.inter <|
    (isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
      isClosed_iInter fun _ ↦ isClosed_eq (eval_continuous _) (eval_continuous _)).inter
      (isClosed_iInter fun _ ↦ isClosed_eq (eval_continuous _) continuous_const)

private lemma genPolFeasible_of_factorized {κ : Type u}
    (y : κ → MaxTensorPow (UniversalBilocalCStar X Y Z A B C) 4) {n : ℕ} (hn : 4 ≤ n)
    (hy_zero : ∀ (σ : WeakDual ℂ (UniversalBilocalCStar X Y Z A B C))
      (hσ : σ ∈ TauCeti.stateSpace (UniversalBilocalCStar X Y Z A B C)),
      IsFactorizedUniversalState σ → ∀ k : κ, productStatePow 4 σ hσ (y k) = 0)
    {σ : WeakDual ℂ (UniversalBilocalCStar X Y Z A B C)} (hσ : IsFactorizedUniversalState σ) :
    IsGenPolFeasible y n hn (productStatePow n σ (isFactorizedUniversalState_iff.mp hσ).1) := by
  have hσ_mem := (isFactorizedUniversalState_iff.mp hσ).1
  refine ⟨productState_mem_stateSpace σ hσ_mem,
    fun π _ _ _ ↦ productState_permAut σ hσ_mem π _, fun k ↦ ?_⟩
  rw [castLeHom_def, productState_reindexHom]
  exact hy_zero σ hσ_mem hσ k

private lemma genPolFeasible_pullback_castLeHom {κ : Type u}
    (y : κ → MaxTensorPow (UniversalBilocalCStar X Y Z A B C) 4) {m n : ℕ} (hm : 4 ≤ m)
    (hmn : m ≤ n) {ρ : WeakDual ℂ (MaxTensorPow (UniversalBilocalCStar X Y Z A B C) n)}
    (hρ : IsGenPolFeasible y n (hm.trans hmn) ρ) :
    IsGenPolFeasible y m hm (TauCeti.pullbackFunctional _ (castLeHom hmn) ρ) := by
  refine ⟨TauCeti.mapsTo_pullbackFunctional_stateSpace (castLeHom hmn) hρ.1, ?_, ?_⟩
  · refine forall_permAut_eq_iff_wordPow.mpr fun π x ↦ ?_
    simp only [TauCeti.pullbackFunctional_apply, castLeHom_permAut]
    exact (forall_permAut_eq_iff_wordPow.mp hρ.2.1) (finPermCastLE hmn π) (castLeHom hmn x)
  · intro k
    simp only [TauCeti.pullbackFunctional_apply, ← StarAlgHom.comp_apply, castLeHom_trans]
    exact hρ.2.2 k

private lemma yHerm_zero (σ : WeakDual ℂ (UniversalBilocalCStar X Y Z A B C))
    (hσ : σ ∈ TauCeti.stateSpace (UniversalBilocalCStar X Y Z A B C))
    (h : IsFactorizedUniversalState σ) (k : List (X × A) × List (Z × C)) :
    productStatePow 4 σ hσ
      (hermitianFactorizationElem (aliceWord k.1) (charlieWord k.2)) = 0 := by
  rw [productStatePow_hermitianFactorizationElem σ hσ,
    (isFactorizedUniversalState_iff_words.mp h).2 k.1 k.2, sub_self, norm_zero]; simp

private lemma ySA_zero (σ : WeakDual ℂ (UniversalBilocalCStar X Y Z A B C))
    (hσ : σ ∈ TauCeti.stateSpace (UniversalBilocalCStar X Y Z A B C))
    (h : IsFactorizedUniversalState σ) (k : (Bool × List (X × A)) × (Bool × List (Z × C))) :
    productStatePow 4 σ hσ
      (factorizationElem (saAliceWord k.1.1 k.1.2) (saCharlieWord k.2.1 k.2.2)) = 0 := by
  rw [productStatePow_factorizationElem σ hσ,
    (isFactorizedUniversalState_iff_saWords.mp h).2 k.1.1 k.2.1 k.1.2 k.2.2, sub_self,
    zero_pow (by decide)]

private lemma setOf_isPolarizationFeasibleState_eq (n : ℕ) (hn : 4 ≤ n) :
    {τ : WeakDual ℂ (MaxTensorPow (UniversalBilocalCStar X Y Z A B C) n) |
        IsPolarizationFeasibleState n hn τ} =
      {τ | IsGenPolFeasible (fun k : List (X × A) × List (Z × C) ↦
        hermitianFactorizationElem (aliceWord k.1) (charlieWord k.2)) n hn τ} := by
  ext τ
  exact ⟨fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, fun k ↦ h₃ k.1 k.2⟩,
    fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, fun lA lC ↦ h₃ (lA, lC)⟩⟩

private lemma setOf_isSAPolarizationFeasibleState_eq (n : ℕ) (hn : 4 ≤ n) :
    {τ : WeakDual ℂ (MaxTensorPow (UniversalBilocalCStar X Y Z A B C) n) |
        IsSAPolarizationFeasibleState n hn τ} =
      {τ | IsGenPolFeasible (fun k : (Bool × List (X × A)) × (Bool × List (Z × C)) ↦
        factorizationElem (saAliceWord k.1.1 k.1.2) (saCharlieWord k.2.1 k.2.2)) n hn τ} := by
  ext τ
  exact ⟨fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, fun k ↦ h₃ k.1.1 k.2.1 k.1.2 k.2.2⟩,
    fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, fun bA bC lA lC ↦ h₃ ((bA, lA), (bC, lC))⟩⟩

section FiniteSettings
variable [Fintype X] [Fintype Y] [Fintype Z]

/-- Optimal value $f^n$ of the Hermitian word-basis polarization hierarchy at level `n` (`0` for
`n < 4`). -/
def polarizationOptVal (p : X → Y → Z → A → B → C → ℝ) (n : ℕ) : ℝ :=
  if hn : 4 ≤ n then
    sInf ((fun ρ : WeakDual ℂ (MaxTensorPow (UniversalBilocalCStar X Y Z A B C) n) ↦
      (ρ (castLeHom (by omega : 2 ≤ n) (objectiveElem p))).re) ''
        {ρ | IsPolarizationFeasibleState n hn ρ})
  else 0

/-- Definitional formula for `polarizationOptVal`. -/
theorem polarizationOptVal_def (p : X → Y → Z → A → B → C → ℝ) (n : ℕ) :
    polarizationOptVal (A := A) (B := B) (C := C) p n =
      if hn : 4 ≤ n then
        sInf ((fun ρ : WeakDual ℂ (MaxTensorPow (UniversalBilocalCStar X Y Z A B C) n) ↦
          (ρ (castLeHom (by omega : 2 ≤ n) (objectiveElem p))).re) ''
            {ρ | IsPolarizationFeasibleState n hn ρ})
      else 0 := by rfl

/-- Formula for `polarizationOptVal p n` when `4 ≤ n`. -/
@[simp] theorem polarizationOptVal_of_ge_four (p : X → Y → Z → A → B → C → ℝ) {n : ℕ}
    (hn : 4 ≤ n) :
    polarizationOptVal (A := A) (B := B) (C := C) p n =
      sInf ((fun ρ : WeakDual ℂ (MaxTensorPow (UniversalBilocalCStar X Y Z A B C) n) ↦
        (ρ (castLeHom (by omega : 2 ≤ n) (objectiveElem p))).re) ''
          {ρ | IsPolarizationFeasibleState n hn ρ}) := by
  rw [polarizationOptVal_def, dite_eq_left hn]

/-- Optimal value of the self-adjoint word-basis polarization hierarchy at level `n` (`0` for
`n < 4`). -/
def saPolarizationOptVal (p : X → Y → Z → A → B → C → ℝ) (n : ℕ) : ℝ :=
  if hn : 4 ≤ n then
    sInf ((fun ρ : WeakDual ℂ (MaxTensorPow (UniversalBilocalCStar X Y Z A B C) n) ↦
      (ρ (castLeHom (by omega : 2 ≤ n) (objectiveElem p))).re) ''
        {ρ | IsSAPolarizationFeasibleState n hn ρ})
  else 0

/-- Definitional formula for `saPolarizationOptVal`. -/
theorem saPolarizationOptVal_def (p : X → Y → Z → A → B → C → ℝ) (n : ℕ) :
    saPolarizationOptVal (A := A) (B := B) (C := C) p n =
      if hn : 4 ≤ n then
        sInf ((fun ρ : WeakDual ℂ (MaxTensorPow (UniversalBilocalCStar X Y Z A B C) n) ↦
          (ρ (castLeHom (by omega : 2 ≤ n) (objectiveElem p))).re) ''
            {ρ | IsSAPolarizationFeasibleState n hn ρ})
      else 0 := by rfl

/-- Formula for `saPolarizationOptVal p n` when `4 ≤ n`. -/
@[simp] theorem saPolarizationOptVal_of_ge_four (p : X → Y → Z → A → B → C → ℝ) {n : ℕ}
    (hn : 4 ≤ n) :
    saPolarizationOptVal (A := A) (B := B) (C := C) p n =
      sInf ((fun ρ : WeakDual ℂ (MaxTensorPow (UniversalBilocalCStar X Y Z A B C) n) ↦
        (ρ (castLeHom (by omega : 2 ≤ n) (objectiveElem p))).re) ''
          {ρ | IsSAPolarizationFeasibleState n hn ρ}) := by
  rw [saPolarizationOptVal_def, dite_eq_left hn]

private lemma genPol_exists_isLeast {κ : Type u}
    (y : κ → MaxTensorPow (UniversalBilocalCStar X Y Z A B C) 4)
    [Nonempty A] [Nonempty B] [Nonempty C]
    (hy_zero : ∀ (σ : WeakDual ℂ (UniversalBilocalCStar X Y Z A B C))
      (hσ : σ ∈ TauCeti.stateSpace (UniversalBilocalCStar X Y Z A B C)),
      IsFactorizedUniversalState σ → ∀ k : κ, productStatePow 4 σ hσ (y k) = 0)
    (p : X → Y → Z → A → B → C → ℝ) {n : ℕ} (hn : 4 ≤ n) :
    ∃ ρ : WeakDual ℂ (MaxTensorPow (UniversalBilocalCStar X Y Z A B C) n),
      IsGenPolFeasible y n hn ρ ∧
        (ρ (castLeHom (by omega : 2 ≤ n) (objectiveElem p))).re =
          sInf ((fun τ : WeakDual ℂ (MaxTensorPow (UniversalBilocalCStar X Y Z A B C) n) ↦
            (τ (castLeHom (by omega : 2 ≤ n) (objectiveElem p))).re) ''
              {τ | IsGenPolFeasible y n hn τ}) := by
  obtain ⟨σ₀, hσ₀⟩ := factorizedUniversalStates_nonempty (X := X) (Y := Y) (Z := Z)
    (A := A) (B := B) (C := C)
  have hne : {τ | IsGenPolFeasible y n hn τ}.Nonempty :=
    ⟨productStatePow n σ₀ (isFactorizedUniversalState_iff.mp hσ₀).1,
      genPolFeasible_of_factorized y hn hy_zero hσ₀⟩
  have hcont : Continuous (fun τ :
      WeakDual ℂ (MaxTensorPow (UniversalBilocalCStar X Y Z A B C) n) ↦
        (τ (castLeHom (by omega : 2 ≤ n) (objectiveElem p))).re) :=
    Complex.continuous_re.comp (eval_continuous _)
  obtain ⟨ρ, hρ, hmin⟩ := (isCompact_genPolFeasible y n hn).exists_isMinOn hne hcont.continuousOn
  refine ⟨ρ, hρ, le_antisymm ?_ ?_⟩
  · exact le_csInf (hne.image _) (by rintro _ ⟨τ, hτ, rfl⟩; exact hmin hτ)
  · exact csInf_le (bddBelow_re_image_stateSpace _ fun _ h ↦ h.1) ⟨ρ, hρ, rfl⟩

private lemma genPol_le_bilocalOptVal {κ : Type u}
    (y : κ → MaxTensorPow (UniversalBilocalCStar X Y Z A B C) 4)
    [Nonempty A] [Nonempty B] [Nonempty C]
    (hy_zero : ∀ (σ : WeakDual ℂ (UniversalBilocalCStar X Y Z A B C))
      (hσ : σ ∈ TauCeti.stateSpace (UniversalBilocalCStar X Y Z A B C)),
      IsFactorizedUniversalState σ → ∀ k : κ, productStatePow 4 σ hσ (y k) = 0)
    (p : X → Y → Z → A → B → C → ℝ) {n : ℕ} (hn : 4 ≤ n) :
    sInf ((fun τ : WeakDual ℂ (MaxTensorPow (UniversalBilocalCStar X Y Z A B C) n) ↦
      (τ (castLeHom (by omega : 2 ≤ n) (objectiveElem p))).re) ''
        {τ | IsGenPolFeasible y n hn τ}) ≤ bilocalOptVal p := by
  obtain ⟨σ, hσ, hσ_opt⟩ := exists_isLeast_bilocalOptVal p
  have hσ_mem := (isFactorizedUniversalState_iff.mp hσ).1
  rw [← hσ_opt]
  have hval : (productStatePow n σ hσ_mem (castLeHom (by omega : 2 ≤ n) (objectiveElem p))).re =
      bilocalObjective p σ := by
    rw [castLeHom_def, productState_reindexHom, productStatePow_objectiveElem, Complex.ofReal_re]
  rw [← hval]
  exact csInf_le (bddBelow_re_image_stateSpace _ fun _ h ↦ h.1)
    ⟨productStatePow n σ hσ_mem, genPolFeasible_of_factorized y hn hy_zero hσ, rfl⟩

private lemma genPol_mono {κ : Type u}
    (y : κ → MaxTensorPow (UniversalBilocalCStar X Y Z A B C) 4)
    [Nonempty A] [Nonempty B] [Nonempty C]
    (hy_zero : ∀ (σ : WeakDual ℂ (UniversalBilocalCStar X Y Z A B C))
      (hσ : σ ∈ TauCeti.stateSpace (UniversalBilocalCStar X Y Z A B C)),
      IsFactorizedUniversalState σ → ∀ k : κ, productStatePow 4 σ hσ (y k) = 0)
    (p : X → Y → Z → A → B → C → ℝ) {m n : ℕ} (hm : 4 ≤ m) (hmn : m ≤ n) :
    sInf ((fun τ : WeakDual ℂ (MaxTensorPow (UniversalBilocalCStar X Y Z A B C) m) ↦
      (τ (castLeHom (by omega : 2 ≤ m) (objectiveElem p))).re) ''
        {τ | IsGenPolFeasible y m hm τ}) ≤
      sInf ((fun τ : WeakDual ℂ (MaxTensorPow (UniversalBilocalCStar X Y Z A B C) n) ↦
        (τ (castLeHom (by omega : 2 ≤ n) (objectiveElem p))).re) ''
          {τ | IsGenPolFeasible y n (hm.trans hmn) τ}) := by
  obtain ⟨ρ, hρ, hρ_val⟩ := genPol_exists_isLeast y hy_zero p (hm.trans hmn)
  rw [← hρ_val]
  let ρ' := TauCeti.pullbackFunctional _ (castLeHom hmn) ρ
  have hval : (ρ' (castLeHom (by omega : 2 ≤ m) (objectiveElem p))).re =
      (ρ (castLeHom (by omega : 2 ≤ n) (objectiveElem p))).re := by
    simp only [ρ', TauCeti.pullbackFunctional_apply, ← StarAlgHom.comp_apply, castLeHom_trans]
  rw [← hval]
  exact csInf_le (bddBelow_re_image_stateSpace _ fun _ h ↦ h.1)
    ⟨ρ', genPolFeasible_pullback_castLeHom y hm hmn hρ, rfl⟩

private lemma genPol_tendsto {κ : Type u} [Countable κ]
    (y : κ → MaxTensorPow (UniversalBilocalCStar X Y Z A B C) 4)
    [Nonempty A] [Nonempty B] [Nonempty C]
    (hy_zero : ∀ (σ : WeakDual ℂ (UniversalBilocalCStar X Y Z A B C))
      (hσ : σ ∈ TauCeti.stateSpace (UniversalBilocalCStar X Y Z A B C)),
      IsFactorizedUniversalState σ → ∀ k : κ, productStatePow 4 σ hσ (y k) = 0)
    (hy_nonneg : ∀ (σ : WeakDual ℂ (UniversalBilocalCStar X Y Z A B C))
      (hσ : σ ∈ TauCeti.stateSpace (UniversalBilocalCStar X Y Z A B C)) (k : κ),
      0 ≤ (productStatePow 4 σ hσ (y k)).re ∧ (productStatePow 4 σ hσ (y k)).im = 0)
    (hy_fact : ∀ (σ : WeakDual ℂ (UniversalBilocalCStar X Y Z A B C))
      (hσ : σ ∈ TauCeti.stateSpace (UniversalBilocalCStar X Y Z A B C)),
      (∀ k : κ, productStatePow 4 σ hσ (y k) = 0) → IsFactorizedUniversalState σ)
    (p : X → Y → Z → A → B → C → ℝ)
    (f : ℕ → ℝ)
    (hf : ∀ (n : ℕ) (hn : 4 ≤ n), f n =
      sInf ((fun τ : WeakDual ℂ (MaxTensorPow (UniversalBilocalCStar X Y Z A B C) n) ↦
        (τ (castLeHom (by omega : 2 ≤ n) (objectiveElem p))).re) ''
          {τ | IsGenPolFeasible y n hn τ})) :
    Tendsto f atTop (𝓝 (bilocalOptVal p)) := by
  let D := UniversalBilocalCStar X Y Z A B C
  let g : ℕ → ℝ := fun m ↦ f (m + 4)
  have hg_mono : Monotone g := fun m₁ m₂ hm ↦ by
    dsimp only [g]
    rw [hf (m₁ + 4) (by omega), hf (m₂ + 4) (by omega)]
    exact genPol_mono y hy_zero p (by omega) (by omega)
  have hg_bdd : BddAbove (Set.range g) := ⟨bilocalOptVal p, by
    rintro _ ⟨m, rfl⟩; dsimp only [g]; rw [hf (m + 4) (by omega)]
    exact genPol_le_bilocalOptVal y hy_zero p (by omega)⟩
  have hg_tendsto : Tendsto g atTop (𝓝 (⨆ m : ℕ, g m)) := tendsto_atTop_ciSup hg_mono hg_bdd
  let fInf : ℝ := ⨆ m : ℕ, g m
  have hfInf_le : fInf ≤ bilocalOptVal p := ciSup_le fun m ↦ by
    dsimp only [g]; rw [hf (m + 4) (by omega)]
    exact genPol_le_bilocalOptVal y hy_zero p (by omega)
  have hchoose (m : ℕ) : ∃ ω : WeakDual ℂ (MaxTensorInf D),
      ω ∈ TauCeti.stateSpace (MaxTensorInf D) ∧
        (∀ (π : Equiv.Perm (Fin (m + 4))) (x : MaxTensorPow D (m + 4)),
          ω (includeFinitePow (m + 4) (permAut π x)) = ω (includeFinitePow (m + 4) x)) ∧
        (∀ k : κ, ω (includeFinitePow 4 (y k)) = 0) ∧
        (ω (includeFinitePow 2 (objectiveElem p))).re = g m := by
    obtain ⟨ρ, hρ, hρ_val⟩ := genPol_exists_isLeast y hy_zero p (n := m + 4) (by omega)
    obtain ⟨ω, hω_mem, hω_ext⟩ :=
      exists_stateSpace_extension_includeFinitePow (D := D) (n := m + 4) (by omega) hρ.1
    refine ⟨ω, hω_mem, ?_, ?_, ?_⟩
    · intro π x; rw [hω_ext, hω_ext]; exact (forall_permAut_eq_iff_wordPow.mp hρ.2.1) π x
    · intro k
      rw [← includeFinitePow_castLeHom (by omega : 4 ≤ m + 4), hω_ext]
      exact hρ.2.2 k
    · rw [← includeFinitePow_castLeHom (by omega : 2 ≤ m + 4), hω_ext, hρ_val]
      exact (hf (m + 4) (by omega)).symm
  choose ω_seq hω_mem hω_symm hω_yk hω_obj using hchoose
  obtain ⟨ω, hω_state, φ, hφ_mono, hφ_lim⟩ :=
    exists_subseq_tendsto_stateSpace_maxTensorInf ω_seq hω_mem
  have hω_eval (z : MaxTensorInf D) : Tendsto (fun j ↦ ω_seq (φ j) z) atTop (𝓝 (ω z)) :=
    (eval_continuous z).continuousAt.tendsto.comp hφ_lim
  have hω_isSymm : IsSymmetricState ω := by
    rw [isSymmetricState_iff_forall_permAut]
    intro r π x
    have hev : (fun j ↦ ω_seq (φ j) (includeFinitePow r x)) =ᶠ[atTop]
        (fun j ↦ ω_seq (φ j) (includeFinitePow r (permAut π x))) := by
      filter_upwards [hφ_mono.tendsto_atTop (eventually_ge_atTop r)] with j hj
      have hr : r ≤ φ j + 4 := Nat.le_add_right_of_le hj
      rw [← includeFinitePow_castLeHom hr (permAut π x), ← includeFinitePow_castLeHom hr x,
        castLeHom_permAut hr π x]
      exact (hω_symm (φ j) (finPermCastLE hr π) (castLeHom hr x)).symm
    exact tendsto_nhds_unique (hω_eval _) ((hω_eval _).congr' hev)
  have hω_symSpace : ω ∈ symmetricStateSpace D :=
    mem_symmetricStateSpace_iff.mpr ⟨hω_state, hω_isSymm⟩
  have hω_yk_lim (k : κ) : ω (includeFinitePow 4 (y k)) = 0 :=
    tendsto_nhds_unique (hω_eval _)
      (tendsto_const_nhds.congr' (Eventually.of_forall fun j ↦ (hω_yk (φ j) k).symm))
  have hω_obj_lim : (ω (includeFinitePow 2 (objectiveElem p))).re = fInf := by
    have hre : Tendsto (fun j ↦ (ω_seq (φ j) (includeFinitePow 2 (objectiveElem p))).re)
        atTop (𝓝 (ω (includeFinitePow 2 (objectiveElem p))).re) :=
      Complex.continuous_re.continuousAt.tendsto.comp (hω_eval _)
    exact tendsto_nhds_unique hre
      ((hg_tendsto.comp hφ_mono.tendsto_atTop).congr'
        (Eventually.of_forall fun j ↦ (hω_obj (φ j)).symm))
  let _ : MeasurableSpace (TauCeti.stateSpace D) := borel (TauCeti.stateSpace D)
  have _ : BorelSpace (TauCeti.stateSpace D) := ⟨rfl⟩
  let μ := deFinettiMeasure ω hω_symSpace
  have hμ_rep (z : MaxTensorInf D) :
      ω z = ∫ σ : TauCeti.stateSpace D, productState ℕ σ.1 σ.2 z ∂μ :=
    (integral_deFinettiMeasure ω hω_symSpace z).symm
  have hae_k (k : κ) : ∀ᵐ σ ∂μ, productStatePow 4 σ.1 σ.2 (y k) = 0 := by
    filter_upwards [ae_productState_eq_zero_of_deFinetti hμ_rep (hω_yk_lim k) fun σ ↦ by
      rw [productState_includeFinitePow]; exact hy_nonneg σ.1 σ.2 k] with σ hσ0
    rwa [productState_includeFinitePow] at hσ0
  have hae_fact : ∀ᵐ σ ∂μ, IsFactorizedUniversalState σ.1 := by
    filter_upwards [ae_all_iff.mpr hae_k] with σ hσ_all
    exact hy_fact σ.1 σ.2 hσ_all
  have hobj_cont : Continuous (fun σ : TauCeti.stateSpace D ↦ bilocalObjective p σ.1) :=
    (continuous_bilocalObjective p).comp continuous_subtype_val
  have hfInf_eq_int : fInf = ∫ σ : TauCeti.stateSpace D, bilocalObjective p σ.1 ∂μ := by
    rw [← hω_obj_lim, deFinetti_includeFinitePow hμ_rep 2 (objectiveElem p)]
    have hfn : (fun σ : TauCeti.stateSpace D ↦ productStatePow 2 σ.1 σ.2 (objectiveElem p)) =
        fun σ ↦ ((bilocalObjective p σ.1 : ℝ) : ℂ) :=
      funext fun σ ↦ productStatePow_objectiveElem p σ.1 σ.2
    rw [hfn, integral_complex_ofReal, Complex.ofReal_re]
  have hge : bilocalOptVal p ≤ fInf := by
    rw [hfInf_eq_int]
    have hconst : bilocalOptVal p = ∫ _ : TauCeti.stateSpace D, bilocalOptVal p ∂μ := by
      simp [integral_const]
    rw [hconst]
    exact integral_mono_ae (integrable_const _)
      (hobj_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (hae_fact.mono fun σ hσ ↦ bilocalOptVal_le p hσ)
  have hlim_g : Tendsto g atTop (𝓝 (bilocalOptVal p)) := by
    have heq_fInf : (⨆ m : ℕ, g m) = bilocalOptVal p := le_antisymm hfInf_le hge
    rwa [heq_fInf] at hg_tendsto
  rw [← tendsto_add_atTop_iff_nat 4]
  exact hlim_g

/-- Attainment of the minimum in `polarizationOptVal p n` at every level `4 ≤ n`. -/
theorem exists_isLeast_polarizationOptVal [Nonempty A] [Nonempty B] [Nonempty C]
    (p : X → Y → Z → A → B → C → ℝ) {n : ℕ} (hn : 4 ≤ n) :
    ∃ ρ : WeakDual ℂ (MaxTensorPow (UniversalBilocalCStar X Y Z A B C) n),
      IsPolarizationFeasibleState n hn ρ ∧
        (ρ (castLeHom (by omega : 2 ≤ n) (objectiveElem p))).re = polarizationOptVal p n := by
  rw [polarizationOptVal_of_ge_four p hn,
    setOf_isPolarizationFeasibleState_eq (X := X) (Y := Y) (Z := Z) (A := A) (B := B)
      (C := C) n hn]
  obtain ⟨ρ, hρ, hval⟩ := genPol_exists_isLeast
    (fun k : List (X × A) × List (Z × C) ↦
      hermitianFactorizationElem (aliceWord k.1) (charlieWord k.2)) yHerm_zero p hn
  have hρ' : IsPolarizationFeasibleState n hn ρ :=
    ⟨hρ.1, hρ.2.1, fun lA lC ↦ hρ.2.2 (lA, lC)⟩
  exact ⟨ρ, hρ', hval⟩

/-- Monotonicity of `polarizationOptVal p` across levels `4 ≤ m ≤ n`. -/
theorem polarizationOptVal_mono [Nonempty A] [Nonempty B] [Nonempty C]
    (p : X → Y → Z → A → B → C → ℝ) {m n : ℕ} (hm : 4 ≤ m) (hmn : m ≤ n) :
    polarizationOptVal p m ≤ polarizationOptVal p n := by
  rw [polarizationOptVal_of_ge_four p hm, polarizationOptVal_of_ge_four p (hm.trans hmn),
    setOf_isPolarizationFeasibleState_eq (X := X) (Y := Y) (Z := Z) (A := A) (B := B)
      (C := C) m hm,
    setOf_isPolarizationFeasibleState_eq (X := X) (Y := Y) (Z := Z) (A := A) (B := B) (C := C) n
      (hm.trans hmn)]
  exact genPol_mono _ yHerm_zero p hm hmn

/-- Relaxation bound `polarizationOptVal p n ≤ bilocalOptVal p` for all `4 ≤ n`. -/
theorem polarizationOptVal_le_bilocalOptVal [Nonempty A] [Nonempty B] [Nonempty C]
    (p : X → Y → Z → A → B → C → ℝ) {n : ℕ} (hn : 4 ≤ n) :
    polarizationOptVal p n ≤ bilocalOptVal p := by
  rw [polarizationOptVal_of_ge_four p hn,
    setOf_isPolarizationFeasibleState_eq (X := X) (Y := Y) (Z := Z) (A := A) (B := B)
      (C := C) n hn]
  exact genPol_le_bilocalOptVal _ yHerm_zero p hn

/-- Relaxation bound `polarizationOptVal p n ≤ bilocalOptVal p` for all `n : ℕ` (Eq. (1056)). -/
theorem polarizationOptVal_le_bilocalOptVal_all [Nonempty A] [Nonempty B] [Nonempty C]
    (p : X → Y → Z → A → B → C → ℝ) (n : ℕ) :
    polarizationOptVal p n ≤ bilocalOptVal p := by
  by_cases hn : 4 ≤ n
  · exact polarizationOptVal_le_bilocalOptVal p hn
  · rw [polarizationOptVal_def, dite_eq_right hn]
    exact bilocalOptVal_nonneg p

/-- Asymptotic completeness of the Hermitian word-basis polarization hierarchy:
$\lim_{n \to \infty} f^n = f^*$. -/
theorem polarizationOptVal_tendsto_bilocalOptVal [Nonempty A] [Nonempty B] [Nonempty C]
    (p : X → Y → Z → A → B → C → ℝ) :
    Tendsto (polarizationOptVal p) atTop (𝓝 (bilocalOptVal p)) := by
  refine genPol_tendsto
    (fun k : List (X × A) × List (Z × C) ↦
      hermitianFactorizationElem (aliceWord k.1) (charlieWord k.2))
    yHerm_zero
    (fun σ hσ k ↦ ⟨(productStatePow_hermitianFactorizationElem_re σ hσ _ _).2.1,
      state_hermitianFactorizationElem_im (productState_mem_stateSpace σ hσ) _ _⟩)
    (fun σ hσ hall ↦ isFactorizedUniversalState_iff_words.mpr ⟨hσ, fun lA lC ↦
      (productStatePow_hermitianFactorizationElem_re σ hσ (aliceWord lA) (charlieWord lC)).2.2.mp
        (by simpa using congrArg Complex.re (hall (lA, lC)))⟩)
    p (polarizationOptVal p) fun n hn ↦ ?_
  rw [polarizationOptVal_of_ge_four p hn,
    setOf_isPolarizationFeasibleState_eq (X := X) (Y := Y) (Z := Z) (A := A) (B := B)
      (C := C) n hn]

/-- Attainment of the minimum in `saPolarizationOptVal p n` at every level `4 ≤ n`. -/
theorem exists_isLeast_saPolarizationOptVal [Nonempty A] [Nonempty B] [Nonempty C]
    (p : X → Y → Z → A → B → C → ℝ) {n : ℕ} (hn : 4 ≤ n) :
    ∃ ρ : WeakDual ℂ (MaxTensorPow (UniversalBilocalCStar X Y Z A B C) n),
      IsSAPolarizationFeasibleState n hn ρ ∧
        (ρ (castLeHom (by omega : 2 ≤ n) (objectiveElem p))).re = saPolarizationOptVal p n := by
  rw [saPolarizationOptVal_of_ge_four p hn,
    setOf_isSAPolarizationFeasibleState_eq (X := X) (Y := Y) (Z := Z) (A := A) (B := B) (C := C) n
      hn]
  obtain ⟨ρ, hρ, hval⟩ := genPol_exists_isLeast _ ySA_zero p hn
  have hρ' : IsSAPolarizationFeasibleState n hn ρ :=
    ⟨hρ.1, hρ.2.1, fun bA bC lA lC ↦ hρ.2.2 ((bA, lA), (bC, lC))⟩
  exact ⟨ρ, hρ', hval⟩

/-- Monotonicity of `saPolarizationOptVal p` across levels `4 ≤ m ≤ n`. -/
theorem saPolarizationOptVal_mono [Nonempty A] [Nonempty B] [Nonempty C]
    (p : X → Y → Z → A → B → C → ℝ) {m n : ℕ} (hm : 4 ≤ m) (hmn : m ≤ n) :
    saPolarizationOptVal p m ≤ saPolarizationOptVal p n := by
  rw [saPolarizationOptVal_of_ge_four p hm, saPolarizationOptVal_of_ge_four p (hm.trans hmn),
    setOf_isSAPolarizationFeasibleState_eq (X := X) (Y := Y) (Z := Z) (A := A) (B := B) (C := C) m
      hm,
    setOf_isSAPolarizationFeasibleState_eq (X := X) (Y := Y) (Z := Z) (A := A) (B := B) (C := C) n
      (hm.trans hmn)]
  exact genPol_mono _ ySA_zero p hm hmn

/-- Relaxation bound `saPolarizationOptVal p n ≤ bilocalOptVal p` for all `4 ≤ n`. -/
theorem saPolarizationOptVal_le_bilocalOptVal [Nonempty A] [Nonempty B] [Nonempty C]
    (p : X → Y → Z → A → B → C → ℝ) {n : ℕ} (hn : 4 ≤ n) :
    saPolarizationOptVal p n ≤ bilocalOptVal p := by
  rw [saPolarizationOptVal_of_ge_four p hn,
    setOf_isSAPolarizationFeasibleState_eq (X := X) (Y := Y) (Z := Z) (A := A) (B := B) (C := C) n
      hn]
  exact genPol_le_bilocalOptVal _ ySA_zero p hn

/-- Relaxation bound `saPolarizationOptVal p n ≤ bilocalOptVal p` for all `n : ℕ`. -/
theorem saPolarizationOptVal_le_bilocalOptVal_all [Nonempty A] [Nonempty B] [Nonempty C]
    (p : X → Y → Z → A → B → C → ℝ) (n : ℕ) :
    saPolarizationOptVal p n ≤ bilocalOptVal p := by
  by_cases hn : 4 ≤ n
  · exact saPolarizationOptVal_le_bilocalOptVal p hn
  · rw [saPolarizationOptVal_def, dite_eq_right hn]
    exact bilocalOptVal_nonneg p

/-- Asymptotic completeness of the literal-`factorizationElem` polarization hierarchy on the
self-adjoint word bases `saAliceWord` and `saCharlieWord`. -/
theorem saPolarizationOptVal_tendsto_bilocalOptVal [Nonempty A] [Nonempty B] [Nonempty C]
    (p : X → Y → Z → A → B → C → ℝ) :
    Tendsto (saPolarizationOptVal p) atTop (𝓝 (bilocalOptVal p)) := by
  refine genPol_tendsto
    (fun k : (Bool × List (X × A)) × (Bool × List (Z × C)) ↦
      factorizationElem (saAliceWord k.1.1 k.1.2) (saCharlieWord k.2.1 k.2.2))
    ySA_zero
    (fun σ hσ k ↦ by
      have h := productStatePow_factorizationElem_of_isSelfAdjoint σ hσ
        (isSelfAdjoint_saAliceWord k.1.1 k.1.2) (isSelfAdjoint_saCharlieWord k.2.1 k.2.2)
        (commute_of_mem_charlieSubalgebra_aliceSubalgebra
          (saCharlieWord_mem_charlieSubalgebra k.2.1 k.2.2)
          (saAliceWord_mem_aliceSubalgebra k.1.1 k.1.2)).symm
      exact ⟨h.2.1, h.1⟩)
    (fun σ hσ hall ↦ isFactorizedUniversalState_iff_saWords.mpr ⟨hσ, fun bA bC lA lC ↦ by
      have h := hall ((bA, lA), (bC, lC))
      rw [productStatePow_factorizationElem σ hσ] at h
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp h)⟩)
    p (saPolarizationOptVal p) fun n hn ↦ ?_
  rw [saPolarizationOptVal_of_ge_four p hn,
    setOf_isSAPolarizationFeasibleState_eq (X := X) (Y := Y) (Z := Z) (A := A) (B := B) (C := C) n
      hn]

end FiniteSettings
end PolarizationOptimization
end PolarizationHierarchies

end Papers.arxiv_2212_11299
