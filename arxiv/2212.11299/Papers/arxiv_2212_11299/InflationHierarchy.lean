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

public import Papers.arxiv_2212_11299.PolarizationHierarchy

import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.Defs.Filter
import TauCeti.MeasureTheory.Integral.ContinuousMap

/-!
# Single-Index Quantum Inflation Hierarchy and Completeness

This module formalizes the single-index quantum inflation hierarchy (`IsInflationFeasibleState`,
`inflationOptVal`) and proves its asymptotic completeness `inflationOptVal p → bilocalOptVal p`
via the maximal-tensor quantum de Finetti theorem and block-swap permutations under standard Lean
axioms.

## Source correspondence
- `bilocal_arxiv_v2.tex`, Sec. IV.C (Eq. (8), Theorem 16,
  Eqs. (9)–(12), lines 1097–1155):
  - Single-index quantum inflation hierarchy (Eq. (8), lines 1115–1123):
    `IsInflationFeasibleState`, `forall_permAut_charlie_eq_iff_words`, `inflationOptVal`,
    `exists_isLeast_inflationOptVal`, `inflationOptVal_mono`, `inflationOptVal_le_bilocalOptVal`.
  - Block-swap completeness (`thm:convergence_inflation`, Eqs. (9)–(12), lines 1125–1155):
    `blockSwapPerm`, `omega_mul_eq_integral_productState_mul`,
    `inflationOptVal_tendsto_bilocalOptVal`.
-/

public section
noncomputable section

namespace Papers.arxiv_2212_11299

open Set Filter WeakDual TopologicalSpace MeasureTheory CStarAlgebra
open scoped ComplexOrder CStarAlgebra ENNReal InnerProductSpace Topology

universe u

/-! ### 1. Single-Index Quantum Inflation Hierarchy and Completeness -/

section QuantumInflation
variable {X Y Z A B C : Type u} [Fintype A] [Fintype B] [Fintype C]

/-- Level-`n` feasible state (`2 ≤ n`) for the single-index quantum inflation hierarchy (Eq. (8)):
permutation invariance across all `n` copies plus independent permutation of Charlie's operators
relative to Alice's (`ρ(a * π(c)) = ρ(a * c)`). -/
def IsInflationFeasibleState (n : ℕ) (_hn : 2 ≤ n)
    (ρ : WeakDual ℂ (MaxTensorPow (UniversalBilocalCStar X Y Z A B C) n)) : Prop :=
  ρ ∈ TauCeti.stateSpace (MaxTensorPow (UniversalBilocalCStar X Y Z A B C) n) ∧
    (∀ (π : Equiv.Perm (Fin n)) (lA : List (Fin n × X × A)) (lB : List (Fin n × Y × B))
        (lC : List (Fin n × Z × C)),
      ρ (permAut π (aliceWordPow n lA * bobWordPow n lB * charlieWordPow n lC)) =
        ρ (aliceWordPow n lA * bobWordPow n lB * charlieWordPow n lC)) ∧
    ∀ (π : Equiv.Perm (Fin n)) {a c : MaxTensorPow (UniversalBilocalCStar X Y Z A B C) n},
      a ∈ aliceSubalgebraPow n → c ∈ charlieSubalgebraPow n →
        ρ (a * permAut π c) = ρ (a * c)

/-- Unfolding characterization of `IsInflationFeasibleState`. -/
@[simp] theorem isInflationFeasibleState_iff {n : ℕ} {hn : 2 ≤ n}
    {ρ : WeakDual ℂ (MaxTensorPow (UniversalBilocalCStar X Y Z A B C) n)} :
    IsInflationFeasibleState n hn ρ ↔
      ρ ∈ TauCeti.stateSpace (MaxTensorPow (UniversalBilocalCStar X Y Z A B C) n) ∧
        (∀ (π : Equiv.Perm (Fin n)) (lA : List (Fin n × X × A)) (lB : List (Fin n × Y × B))
            (lC : List (Fin n × Z × C)),
          ρ (permAut π (aliceWordPow n lA * bobWordPow n lB * charlieWordPow n lC)) =
            ρ (aliceWordPow n lA * bobWordPow n lB * charlieWordPow n lC)) ∧
        ∀ (π : Equiv.Perm (Fin n)) {a c : MaxTensorPow (UniversalBilocalCStar X Y Z A B C) n},
          a ∈ aliceSubalgebraPow n → c ∈ charlieSubalgebraPow n →
            ρ (a * permAut π c) = ρ (a * c) :=
  Iff.rfl

/-- Equivalence between the subalgebra formulation `ρ (a * permAut π c) = ρ (a * c)` and the
word-basis formulation on `aliceWordPow n lA` and `charlieWordPow n lC`. -/
theorem forall_permAut_charlie_eq_iff_words {n : ℕ}
    {ρ : WeakDual ℂ (MaxTensorPow (UniversalBilocalCStar X Y Z A B C) n)} :
    (∀ (π : Equiv.Perm (Fin n)) {a c : MaxTensorPow (UniversalBilocalCStar X Y Z A B C) n},
      a ∈ aliceSubalgebraPow n → c ∈ charlieSubalgebraPow n → ρ (a * permAut π c) = ρ (a * c)) ↔
      ∀ (π : Equiv.Perm (Fin n)) (lA : List (Fin n × X × A)) (lC : List (Fin n × Z × C)),
        ρ (aliceWordPow n lA * permAut π (charlieWordPow n lC)) =
          ρ (aliceWordPow n lA * charlieWordPow n lC) := by
  refine ⟨fun h π lA lC ↦ h π (aliceWordPow_mem_aliceSubalgebraPow n lA)
    (charlieWordPow_mem_charlieSubalgebraPow n lC), fun hwords π a c ha hc ↦ ?_⟩
  let D := UniversalBilocalCStar X Y Z A B C
  let permCLM : MaxTensorPow D n →L[ℂ] MaxTensorPow D n :=
    { (permAut (D := D) π).toStarAlgHom.toLinearMap with
      cont := StarAlgebra.continuous_starHom (permAut π).toStarAlgHom }
  have hstep (lC : List (Fin n × Z × C)) {u : MaxTensorPow D n} (hu : u ∈ aliceSubalgebraPow n) :
      ρ (u * permAut π (charlieWordPow n lC)) = ρ (u * charlieWordPow n lC) := by
    have hu' : u ∈ closure (Submodule.span ℂ
        (Set.range (aliceWordPow n : List (Fin n × X × A) → MaxTensorPow D n)) :
          Set (MaxTensorPow D n)) :=
      (closure_span_range_aliceWordPow (X := X) (Y := Y) (Z := Z) (A := A) (B := B) (C := C)
        n).symm ▸ hu
    exact eq_on_closure_span
      (f := (toStrongDual ρ).comp ((ContinuousLinearMap.mul ℂ (MaxTensorPow D n)).flip
        (permAut π (charlieWordPow n lC))))
      (g := (toStrongDual ρ).comp ((ContinuousLinearMap.mul ℂ (MaxTensorPow D n)).flip
        (charlieWordPow n lC)))
      (by rintro _ ⟨lA, rfl⟩; exact hwords π lA lC) hu'
  have hc' : c ∈ closure (Submodule.span ℂ
      (Set.range (charlieWordPow n : List (Fin n × Z × C) → MaxTensorPow D n)) :
        Set (MaxTensorPow D n)) :=
    (closure_span_range_charlieWordPow (X := X) (Y := Y) (Z := Z) (A := A) (B := B) (C := C)
      n).symm ▸ hc
  exact eq_on_closure_span
    (f := ((toStrongDual ρ).comp (ContinuousLinearMap.mul ℂ (MaxTensorPow D n) a)).comp permCLM)
    (g := (toStrongDual ρ).comp (ContinuousLinearMap.mul ℂ (MaxTensorPow D n) a))
    (by rintro _ ⟨lC, rfl⟩; exact hstep lC ha) hc'

private lemma productStatePow_mul_of_subalgebraPow {n : ℕ}
    (σ : WeakDual ℂ (UniversalBilocalCStar X Y Z A B C)) (hσ : IsFactorizedUniversalState σ)
    {a c : MaxTensorPow (UniversalBilocalCStar X Y Z A B C) n}
    (ha : a ∈ aliceSubalgebraPow n) (hc : c ∈ charlieSubalgebraPow n) :
    productStatePow n σ (isFactorizedUniversalState_iff.mp hσ).1 (a * c) =
      productStatePow n σ (isFactorizedUniversalState_iff.mp hσ).1 a *
        productStatePow n σ (isFactorizedUniversalState_iff.mp hσ).1 c := by
  let D := UniversalBilocalCStar X Y Z A B C
  let hσ_mem := (isFactorizedUniversalState_iff.mp hσ).1
  let ρ := productStatePow n σ hσ_mem
  have hword_ac (lA : List (Fin n × X × A)) (lC : List (Fin n × Z × C)) :
      ρ (aliceWordPow n lA * charlieWordPow n lC) =
        ρ (aliceWordPow n lA) * ρ (charlieWordPow n lC) := by
    let fA (i : Fin n) : D := aliceWord ((lA.filter (·.1 = i)).map Prod.snd)
    let fC (i : Fin n) : D := charlieWord ((lC.filter (·.1 = i)).map Prod.snd)
    have hmemA (i : Fin n) : fA i ∈ aliceSubalgebra := aliceWord_mem_aliceSubalgebra _
    have hmemC (i : Fin n) : fC i ∈ charlieSubalgebra := charlieWord_mem_charlieSubalgebra _
    have hsplit {ι : Type u} (f : ι → D) (word : List ι → D) (hword_nil : word [] = 1)
        (hword_cons : ∀ p l, word (p :: l) = f p * word l) (l : List (Fin n × ι)) :
        (l.map fun t ↦ includeCopy t.1 (f t.2)).prod = prodIncludeCopy Finset.univ fun i ↦
          word ((l.filter (·.1 = i)).map Prod.snd) := by
      classical
      induction l with
      | nil => simp [hword_nil, prodIncludeCopy_one]
      | cons t l ih =>
        have hmul_prod : prodIncludeCopy Finset.univ (fun i ↦
              word ((List.filter (·.1 = i) (t :: l)).map Prod.snd)) =
            prodIncludeCopy Finset.univ (fun i ↦ if i = t.1 then f t.2 else 1) *
            prodIncludeCopy Finset.univ (fun i ↦
              word ((List.filter (·.1 = i) l).map Prod.snd)) := by
          rw [← prodIncludeCopy_mul_distrib]
          refine prodIncludeCopy_congr rfl fun i _ ↦ ?_
          by_cases hi : t.1 = i
          · simp [hi, hword_cons]
          · simp [hi, Ne.symm hi]
        have hsing : prodIncludeCopy Finset.univ (fun i ↦ if i = t.1 then f t.2 else 1) =
            includeCopy t.1 (f t.2) := by
          rw [(Finset.insert_erase (Finset.mem_univ t.1)).symm,
            prodIncludeCopy_insert (Finset.notMem_erase _ _)]
          simp only [↓reduceIte]
          rw [show prodIncludeCopy (Finset.univ.erase t.1)
              (fun i ↦ if i = t.1 then f t.2 else 1) =
              prodIncludeCopy (Finset.univ.erase t.1) (fun _ ↦ 1) from
              prodIncludeCopy_congr rfl fun i hi ↦ by
                rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hi)],
            prodIncludeCopy_one, mul_one]
        rw [List.map_cons, List.prod_cons, ih, hmul_prod, hsing]
    have hsplitA (l : List (Fin n × X × A)) : (aliceWordPow n l : MaxTensorPow D n) =
        prodIncludeCopy Finset.univ fun i ↦ aliceWord ((l.filter (·.1 = i)).map Prod.snd) := by
      rw [aliceWordPow_apply]
      exact hsplit (fun p : X × A ↦ genA p.1 p.2) aliceWord
        (by rw [aliceWord_apply]; rfl) (fun p l ↦ by rw [aliceWord_apply, List.map_cons,
          List.prod_cons, ← aliceWord_apply]) l
    have hsplitC (l : List (Fin n × Z × C)) : (charlieWordPow n l : MaxTensorPow D n) =
        prodIncludeCopy Finset.univ fun i ↦ charlieWord ((l.filter (·.1 = i)).map Prod.snd) := by
      rw [charlieWordPow_apply]
      exact hsplit (fun p : Z × C ↦ genC p.1 p.2) charlieWord
        (by rw [charlieWord_apply]; rfl) (fun p l ↦ by rw [charlieWord_apply, List.map_cons,
          List.prod_cons, ← charlieWord_apply]) l
    have hprod_ac : (aliceWordPow n lA * charlieWordPow n lC : MaxTensorPow D n) =
        prodIncludeCopy Finset.univ fun i ↦ fA i * fC i := by
      rw [hsplitA, hsplitC, prodIncludeCopy_mul_distrib]
    change productStatePow n σ hσ_mem (aliceWordPow n lA * charlieWordPow n lC) =
      productStatePow n σ hσ_mem (aliceWordPow n lA) *
        productStatePow n σ hσ_mem (charlieWordPow n lC)
    rw [hprod_ac, hsplitA, hsplitC, productState_prod_includeCopy, productState_prod_includeCopy,
      productState_prod_includeCopy, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦
      (isFactorizedUniversalState_iff.mp hσ).2 _ (hmemA i) _ (hmemC i)
  have hstep (lC : List (Fin n × Z × C)) {u : MaxTensorPow D n} (hu : u ∈ aliceSubalgebraPow n) :
      ρ (u * charlieWordPow n lC) = ρ u * ρ (charlieWordPow n lC) := by
    have hu' : u ∈ closure (Submodule.span ℂ
        (Set.range (aliceWordPow n : List (Fin n × X × A) → MaxTensorPow D n)) :
          Set (MaxTensorPow D n)) :=
      (closure_span_range_aliceWordPow (X := X) (Y := Y) (Z := Z) (A := A) (B := B) (C := C)
        n).symm ▸ hu
    simpa [mul_comm] using eq_on_closure_span
      (f := (toStrongDual ρ).comp ((ContinuousLinearMap.mul ℂ (MaxTensorPow D n)).flip
        (charlieWordPow n lC)))
      (g := ρ (charlieWordPow n lC) • toStrongDual ρ)
      (by
        rintro _ ⟨lA, rfl⟩
        change ρ (aliceWordPow n lA * charlieWordPow n lC) =
          ρ (charlieWordPow n lC) * ρ (aliceWordPow n lA)
        rw [hword_ac lA lC, mul_comm]) hu'
  have hc' : c ∈ closure (Submodule.span ℂ
      (Set.range (charlieWordPow n : List (Fin n × Z × C) → MaxTensorPow D n)) :
        Set (MaxTensorPow D n)) :=
    (closure_span_range_charlieWordPow (X := X) (Y := Y) (Z := Z) (A := A) (B := B) (C := C)
      n).symm ▸ hc
  exact eq_on_closure_span
    (f := (toStrongDual ρ).comp (ContinuousLinearMap.mul ℂ (MaxTensorPow D n) a))
    (g := ρ a • toStrongDual ρ)
    (by rintro _ ⟨lC, rfl⟩; exact hstep lC ha) hc'

/-- For any factorized universal state `σ`, `productStatePow n σ hσ` is feasible for the level-`n`
quantum inflation hierarchy (`2 ≤ n`). -/
theorem isInflationFeasibleState_productStatePow {n : ℕ} (hn : 2 ≤ n)
    {σ : WeakDual ℂ (UniversalBilocalCStar X Y Z A B C)} (hσ : IsFactorizedUniversalState σ) :
    IsInflationFeasibleState n hn
      (productStatePow n σ (isFactorizedUniversalState_iff.mp hσ).1) := by
  have hσ_mem := (isFactorizedUniversalState_iff.mp hσ).1
  refine ⟨productState_mem_stateSpace σ hσ_mem,
    fun π _ _ _ ↦ productState_permAut σ hσ_mem π _, fun π a c ha hc ↦ ?_⟩
  have hπc := permAut_mem_charlieSubalgebraPow π hc
  rw [productStatePow_mul_of_subalgebraPow σ hσ ha hπc,
    productStatePow_mul_of_subalgebraPow σ hσ ha hc, productState_permAut]

private lemma isCompact_inflationFeasible (n : ℕ) (hn : 2 ≤ n) :
    IsCompact {ρ : WeakDual ℂ (MaxTensorPow (UniversalBilocalCStar X Y Z A B C) n) |
      IsInflationFeasibleState n hn ρ} := by
  refine TauCeti.isCompact_stateSpace.of_isClosed_subset ?_ fun _ h ↦ h.1
  have heq : {ρ : WeakDual ℂ (MaxTensorPow (UniversalBilocalCStar X Y Z A B C) n) |
        IsInflationFeasibleState n hn ρ} =
      TauCeti.stateSpace (MaxTensorPow (UniversalBilocalCStar X Y Z A B C) n) ∩
        ((⋂ (π : Equiv.Perm (Fin n)) (lA : List (Fin n × X × A)) (lB : List (Fin n × Y × B))
            (lC : List (Fin n × Z × C)),
          {ρ | ρ (permAut π (aliceWordPow n lA * bobWordPow n lB * charlieWordPow n lC)) =
            ρ (aliceWordPow n lA * bobWordPow n lB * charlieWordPow n lC)}) ∩
          ⋂ (π : Equiv.Perm (Fin n)) (a : MaxTensorPow (UniversalBilocalCStar X Y Z A B C) n)
            (_ : a ∈ aliceSubalgebraPow n)
            (c : MaxTensorPow (UniversalBilocalCStar X Y Z A B C) n)
            (_ : c ∈ charlieSubalgebraPow n),
            {ρ | ρ (a * permAut π c) = ρ (a * c)}) := by
    ext ρ; simp only [IsInflationFeasibleState, mem_ofPred_eq, mem_inter_iff, mem_iInter]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun π a ha c hc ↦ h3 π ha hc⟩,
      fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun π a c ha hc ↦ h3 π a ha c hc⟩⟩
  rw [heq]
  exact TauCeti.isClosed_stateSpace.inter <|
    (isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
      isClosed_iInter fun _ ↦ isClosed_eq (eval_continuous _) (eval_continuous _)).inter
      (isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
        isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
          isClosed_eq (eval_continuous _) (eval_continuous _))

private lemma inflationFeasible_pullback_castLeHom {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n)
    {ρ : WeakDual ℂ (MaxTensorPow (UniversalBilocalCStar X Y Z A B C) n)}
    (hρ : IsInflationFeasibleState n (hm.trans hmn) ρ) :
    IsInflationFeasibleState m hm (TauCeti.pullbackFunctional _ (castLeHom hmn) ρ) := by
  refine ⟨TauCeti.mapsTo_pullbackFunctional_stateSpace (castLeHom hmn) hρ.1, ?_, ?_⟩
  · refine forall_permAut_eq_iff_wordPow.mpr fun π x ↦ ?_
    simp only [TauCeti.pullbackFunctional_apply, castLeHom_permAut]
    exact (forall_permAut_eq_iff_wordPow.mp hρ.2.1) (finPermCastLE hmn π) (castLeHom hmn x)
  · intro π a c ha hc
    simp only [TauCeti.pullbackFunctional_apply, map_mul, castLeHom_permAut]
    exact hρ.2.2 (finPermCastLE hmn π) (castLeHom_mem_aliceSubalgebraPow hmn ha)
      (castLeHom_mem_charlieSubalgebraPow hmn hc)

/-- Block-swap permutation on `Fin (2 * m)` exchanging `[0, m)` with `[m, 2m)` (matching
`\pi = (1, n+1)(2, n+2)...(n, 2n)` in the proof of Theorem 16). -/
def blockSwapPerm (m : ℕ) : Equiv.Perm (Fin (2 * m)) where
  toFun i := if h : (i : ℕ) < m then ⟨i + m, by omega⟩ else ⟨i - m, by omega⟩
  invFun i := if h : (i : ℕ) < m then ⟨i + m, by omega⟩ else ⟨i - m, by omega⟩
  left_inv i := by ext; dsimp only; split_ifs with h₁ h₂ h₂ <;> simp only at h₂ ⊢ <;> omega
  right_inv i := by ext; dsimp only; split_ifs with h₁ h₂ h₂ <;> simp only at h₂ ⊢ <;> omega

/-- Value of `blockSwapPerm m` on indices `< m`. -/
@[simp] theorem blockSwapPerm_of_lt (m : ℕ) (i : Fin m) :
    (blockSwapPerm m (Fin.castLE (by omega : m ≤ 2 * m) i) : ℕ) = (i : ℕ) + m := by
  dsimp [blockSwapPerm]; rw [dite_eq_left i.isLt]

/-- `blockSwapPerm m` maps `Fin.castLE (by omega : m ≤ 2 * m)` into `[m, 2m)`, disjoint from the
first `m` indices. -/
theorem disjoint_range_blockSwap_castLE (m : ℕ) :
    Disjoint (Set.range (Fin.castLEEmb (by omega : m ≤ 2 * m)))
      (Set.range ((Fin.castLEEmb (by omega : m ≤ 2 * m)).trans
        (blockSwapPerm m).toEmbedding)) := by
  rw [Set.disjoint_left]; rintro k ⟨i, rfl⟩ ⟨j, hj⟩
  have h1 : (Fin.castLE (by omega : m ≤ 2 * m) i : ℕ) < m := i.isLt
  have h2 : (blockSwapPerm m (Fin.castLE (by omega : m ≤ 2 * m) j) : ℕ) = (j : ℕ) + m :=
    blockSwapPerm_of_lt m j
  have hk : ((Fin.castLE (by omega : m ≤ 2 * m) i : Fin (2 * m)) : ℕ) =
      (blockSwapPerm m (Fin.castLE (by omega : m ≤ 2 * m) j) : ℕ) := (congrArg Fin.val hj).symm
  omega

/-- **Equations (9)–(12)** (`thm:convergence_inflation`): for a symmetric state
`ω ∈ symmetricStateSpace D` with de Finetti measure `μ` that satisfies
`ω (includeFinitePow (2 * m) (a * permAut (blockSwapPerm m) c)) = ω (includeFinitePow m (a * c))`,
it holds that `ω (includeFinitePow m (a * c)) = ∫ σ, Π_σ^m(a) Π_σ^m(c) ∂μ`. -/
theorem omega_mul_eq_integral_productState_mul {D : Type u} [CStarAlgebra D] [PartialOrder D]
    [StarOrderedRing D] [MeasurableSpace (TauCeti.stateSpace D)]
    {ω : WeakDual ℂ (MaxTensorInf D)} {μ : Measure (TauCeti.stateSpace D)}
    (hμ : ∀ x : MaxTensorInf D, ω x = ∫ σ : TauCeti.stateSpace D, productState ℕ σ.1 σ.2 x ∂μ)
    (m : ℕ) (a c : MaxTensorPow D m)
    (hsym : ω (includeFinitePow (2 * m)
      (castLeHom (by omega : m ≤ 2 * m) a *
        permAut (blockSwapPerm m) (castLeHom (by omega : m ≤ 2 * m) c))) =
      ω (includeFinitePow m (a * c))) :
    ω (includeFinitePow m (a * c)) =
      ∫ σ : TauCeti.stateSpace D,
        productStatePow m σ.1 σ.2 a * productStatePow m σ.1 σ.2 c ∂μ := by
  rw [← hsym, hμ]
  refine integral_congr_ae (Eventually.of_forall fun σ ↦ ?_)
  dsimp only
  rw [productState_includeFinitePow, castLeHom_def, permAut_def, reindexEquiv_apply]
  change productStatePow (2 * m) σ.1 σ.2
    (reindexHom (Fin.castLEEmb (by omega : m ≤ 2 * m)) a *
      (reindexHom (blockSwapPerm m).toEmbedding)
        (reindexHom (Fin.castLEEmb (by omega : m ≤ 2 * m)) c)) = _
  rw [← StarAlgHom.comp_apply, reindexHom_trans]
  exact productState_reindexHom_mul_of_disjoint σ.1 σ.2 (disjoint_range_blockSwap_castLE m) a c

section FiniteSettings
variable [Fintype X] [Fintype Y] [Fintype Z]

/-- Optimal value $\tilde{f}^n$ of the single-index quantum inflation hierarchy at level `n` (`0`
for `n < 2`). -/
def inflationOptVal (p : X → Y → Z → A → B → C → ℝ) (n : ℕ) : ℝ :=
  if hn : 2 ≤ n then
    sInf ((fun ρ : WeakDual ℂ (MaxTensorPow (UniversalBilocalCStar X Y Z A B C) n) ↦
      (ρ (castLeHom hn (objectiveElem p))).re) ''
        {ρ | IsInflationFeasibleState n hn ρ})
  else 0

/-- Definitional formula for `inflationOptVal`. -/
theorem inflationOptVal_def (p : X → Y → Z → A → B → C → ℝ) (n : ℕ) :
    inflationOptVal (A := A) (B := B) (C := C) p n =
      if hn : 2 ≤ n then
        sInf ((fun ρ : WeakDual ℂ (MaxTensorPow (UniversalBilocalCStar X Y Z A B C) n) ↦
          (ρ (castLeHom hn (objectiveElem p))).re) ''
            {ρ | IsInflationFeasibleState n hn ρ})
      else 0 := by rfl

/-- Formula for `inflationOptVal p n` when `2 ≤ n`. -/
@[simp] theorem inflationOptVal_of_ge_two (p : X → Y → Z → A → B → C → ℝ) {n : ℕ}
    (hn : 2 ≤ n) :
    inflationOptVal (A := A) (B := B) (C := C) p n =
      sInf ((fun ρ : WeakDual ℂ (MaxTensorPow (UniversalBilocalCStar X Y Z A B C) n) ↦
        (ρ (castLeHom hn (objectiveElem p))).re) ''
          {ρ | IsInflationFeasibleState n hn ρ}) := by
  rw [inflationOptVal_def, dite_eq_left hn]

/-- Attainment of the minimum in `inflationOptVal p n` at every level `2 ≤ n`. -/
theorem exists_isLeast_inflationOptVal [Nonempty A] [Nonempty B] [Nonempty C]
    (p : X → Y → Z → A → B → C → ℝ) {n : ℕ} (hn : 2 ≤ n) :
    ∃ ρ : WeakDual ℂ (MaxTensorPow (UniversalBilocalCStar X Y Z A B C) n),
      IsInflationFeasibleState n hn ρ ∧
        (ρ (castLeHom hn (objectiveElem p))).re = inflationOptVal p n := by
  obtain ⟨σ₀, hσ₀⟩ := factorizedUniversalStates_nonempty (X := X) (Y := Y) (Z := Z)
    (A := A) (B := B) (C := C)
  have hne : {τ | IsInflationFeasibleState n hn τ}.Nonempty :=
    ⟨productStatePow n σ₀ (isFactorizedUniversalState_iff.mp hσ₀).1,
      isInflationFeasibleState_productStatePow hn hσ₀⟩
  have hcont : Continuous (fun τ :
      WeakDual ℂ (MaxTensorPow (UniversalBilocalCStar X Y Z A B C) n) ↦
        (τ (castLeHom hn (objectiveElem p))).re) :=
    Complex.continuous_re.comp (eval_continuous _)
  obtain ⟨ρ, hρ, hmin⟩ := (isCompact_inflationFeasible n hn).exists_isMinOn hne hcont.continuousOn
  rw [inflationOptVal_of_ge_two p hn]
  refine ⟨ρ, hρ, le_antisymm ?_ ?_⟩
  · exact le_csInf (hne.image _) (by rintro _ ⟨τ, hτ, rfl⟩; exact hmin hτ)
  · exact csInf_le (bddBelow_re_image_stateSpace _ fun _ h ↦ h.1) ⟨ρ, hρ, rfl⟩

/-- Monotonicity of `inflationOptVal p` across levels `2 ≤ m ≤ n`. -/
theorem inflationOptVal_mono [Nonempty A] [Nonempty B] [Nonempty C]
    (p : X → Y → Z → A → B → C → ℝ) {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) :
    inflationOptVal p m ≤ inflationOptVal p n := by
  obtain ⟨ρ, hρ, hρ_val⟩ := exists_isLeast_inflationOptVal p (hm.trans hmn)
  rw [← hρ_val, inflationOptVal_of_ge_two p hm]
  let ρ' := TauCeti.pullbackFunctional _ (castLeHom hmn) ρ
  have hval : (ρ' (castLeHom hm (objectiveElem p))).re =
      (ρ (castLeHom (hm.trans hmn) (objectiveElem p))).re := by
    simp only [ρ', TauCeti.pullbackFunctional_apply, ← StarAlgHom.comp_apply, castLeHom_trans]
  rw [← hval]
  exact csInf_le (bddBelow_re_image_stateSpace _ fun _ h ↦ h.1)
    ⟨ρ', inflationFeasible_pullback_castLeHom hm hmn hρ, rfl⟩

/-- Relaxation bound `inflationOptVal p n ≤ bilocalOptVal p` for all `n : ℕ`. -/
theorem inflationOptVal_le_bilocalOptVal [Nonempty A] [Nonempty B] [Nonempty C]
    (p : X → Y → Z → A → B → C → ℝ) (n : ℕ) :
    inflationOptVal p n ≤ bilocalOptVal p := by
  by_cases hn : 2 ≤ n
  · obtain ⟨σ, hσ, hσ_opt⟩ := exists_isLeast_bilocalOptVal p
    have hσ_mem := (isFactorizedUniversalState_iff.mp hσ).1
    rw [inflationOptVal_of_ge_two p hn, ← hσ_opt]
    have hval : (productStatePow n σ hσ_mem (castLeHom hn (objectiveElem p))).re =
        bilocalObjective p σ := by
      rw [castLeHom_def, productState_reindexHom, productStatePow_objectiveElem,
        Complex.ofReal_re]
    rw [← hval]
    exact csInf_le (bddBelow_re_image_stateSpace _ fun _ h ↦ h.1)
      ⟨productStatePow n σ hσ_mem, isInflationFeasibleState_productStatePow hn hσ, rfl⟩
  · rw [inflationOptVal_def, dite_eq_right hn]
    exact bilocalOptVal_nonneg p

/-- **Theorem 16 (`thm:convergence_inflation`)**: Asymptotic completeness of the single-index
quantum inflation hierarchy, $\lim_{n \to \infty} \tilde{f}^n = f^*$. -/
theorem inflationOptVal_tendsto_bilocalOptVal [Nonempty A] [Nonempty B] [Nonempty C]
    (p : X → Y → Z → A → B → C → ℝ) :
    Tendsto (inflationOptVal p) atTop (𝓝 (bilocalOptVal p)) := by
  let D := UniversalBilocalCStar X Y Z A B C
  let g : ℕ → ℝ := fun m ↦ inflationOptVal p (m + 2)
  have hg_mono : Monotone g := fun m₁ m₂ hm ↦ inflationOptVal_mono p (by omega) (by omega)
  have hg_bdd : BddAbove (Set.range g) := ⟨bilocalOptVal p, by
    rintro _ ⟨m, rfl⟩; exact inflationOptVal_le_bilocalOptVal p (m + 2)⟩
  have hg_tendsto : Tendsto g atTop (𝓝 (⨆ m : ℕ, g m)) := tendsto_atTop_ciSup hg_mono hg_bdd
  let fInf : ℝ := ⨆ m : ℕ, g m
  have hfInf_le : fInf ≤ bilocalOptVal p :=
    ciSup_le fun m ↦ inflationOptVal_le_bilocalOptVal p (m + 2)
  have hchoose (m : ℕ) : ∃ ω : WeakDual ℂ (MaxTensorInf D),
      ω ∈ TauCeti.stateSpace (MaxTensorInf D) ∧
        (∀ (π : Equiv.Perm (Fin (m + 2))) (x : MaxTensorPow D (m + 2)),
          ω (includeFinitePow (m + 2) (permAut π x)) = ω (includeFinitePow (m + 2) x)) ∧
        (∀ (π : Equiv.Perm (Fin (m + 2))) {a c : MaxTensorPow D (m + 2)},
          a ∈ aliceSubalgebraPow (m + 2) → c ∈ charlieSubalgebraPow (m + 2) →
            ω (includeFinitePow (m + 2) (a * permAut π c)) =
              ω (includeFinitePow (m + 2) (a * c))) ∧
        (ω (includeFinitePow 2 (objectiveElem p))).re = g m := by
    obtain ⟨ρ, hρ, hρ_val⟩ := exists_isLeast_inflationOptVal p (n := m + 2) (by omega)
    obtain ⟨ω, hω_mem, hω_ext⟩ :=
      exists_stateSpace_extension_includeFinitePow (D := D) (n := m + 2) (by omega) hρ.1
    refine ⟨ω, hω_mem, ?_, ?_, ?_⟩
    · intro π x; rw [hω_ext, hω_ext]; exact (forall_permAut_eq_iff_wordPow.mp hρ.2.1) π x
    · intro π a c ha hc; rw [hω_ext, hω_ext]; exact hρ.2.2 π ha hc
    · rw [← includeFinitePow_castLeHom (by omega : 2 ≤ m + 2), hω_ext, hρ_val]
  choose ω_seq hω_mem hω_symm hω_inf hω_obj using hchoose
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
      have hr : r ≤ φ j + 2 := Nat.le_add_right_of_le hj
      rw [← includeFinitePow_castLeHom hr (permAut π x), ← includeFinitePow_castLeHom hr x,
        castLeHom_permAut hr π x]
      exact (hω_symm (φ j) (finPermCastLE hr π) (castLeHom hr x)).symm
    exact tendsto_nhds_unique (hω_eval _) ((hω_eval _).congr' hev)
  have hω_symSpace : ω ∈ symmetricStateSpace D :=
    mem_symmetricStateSpace_iff.mpr ⟨hω_state, hω_isSymm⟩
  have hω_inf_lim (m : ℕ) (a c : MaxTensorPow D m)
      (ha : a ∈ aliceSubalgebraPow m) (hc : c ∈ charlieSubalgebraPow m) :
      ω (includeFinitePow (2 * m)
        (castLeHom (by omega : m ≤ 2 * m) a *
          permAut (blockSwapPerm m) (castLeHom (by omega : m ≤ 2 * m) c))) =
        ω (includeFinitePow m (a * c)) := by
    have hev : (fun j ↦ ω_seq (φ j) (includeFinitePow m (a * c))) =ᶠ[atTop]
        (fun j ↦ ω_seq (φ j) (includeFinitePow (2 * m)
          (castLeHom (by omega : m ≤ 2 * m) a *
            permAut (blockSwapPerm m) (castLeHom (by omega : m ≤ 2 * m) c)))) := by
      filter_upwards [hφ_mono.tendsto_atTop (eventually_ge_atTop (2 * m))] with j hj
      have h2m : 2 * m ≤ φ j + 2 := Nat.le_add_right_of_le hj
      have hm_le : m ≤ φ j + 2 := (by omega : m ≤ 2 * m).trans h2m
      have hcastA : castLeHom h2m (castLeHom (by omega : m ≤ 2 * m) a) = castLeHom hm_le a :=
        DFunLike.congr_fun (castLeHom_trans (by omega : m ≤ 2 * m) h2m) a
      have hcastC :
          castLeHom h2m (permAut (blockSwapPerm m) (castLeHom (by omega : m ≤ 2 * m) c)) =
            permAut (finPermCastLE h2m (blockSwapPerm m)) (castLeHom hm_le c) := by
        rw [castLeHom_permAut h2m]
        exact congrArg (permAut (finPermCastLE h2m (blockSwapPerm m)))
          (DFunLike.congr_fun (castLeHom_trans (by omega : m ≤ 2 * m) h2m) c)
      rw [← includeFinitePow_castLeHom hm_le (a * c), ← includeFinitePow_castLeHom h2m,
        map_mul (castLeHom h2m), hcastA, hcastC, map_mul (castLeHom hm_le)]
      exact (hω_inf (φ j) (finPermCastLE h2m (blockSwapPerm m))
        (castLeHom_mem_aliceSubalgebraPow hm_le ha)
        (castLeHom_mem_charlieSubalgebraPow hm_le hc)).symm
    exact tendsto_nhds_unique (hω_eval _) ((hω_eval _).congr' hev)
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
  have hmul_eq (m : ℕ) (a c : MaxTensorPow D m)
      (ha : a ∈ aliceSubalgebraPow m) (hc : c ∈ charlieSubalgebraPow m) :
      ∫ σ : TauCeti.stateSpace D, productStatePow m σ.1 σ.2 (a * c) ∂μ =
        ∫ σ : TauCeti.stateSpace D,
          productStatePow m σ.1 σ.2 a * productStatePow m σ.1 σ.2 c ∂μ := by
    rw [← deFinetti_includeFinitePow hμ_rep m (a * c)]
    exact omega_mul_eq_integral_productState_mul hμ_rep m a c (hω_inf_lim m a c ha hc)
  have hword_ae (lA : List (X × A)) (lC : List (Z × C)) :
      ∀ᵐ σ ∂μ, σ.1 (aliceWord lA * charlieWord lC) =
        σ.1 (aliceWord lA) * σ.1 (charlieWord lC) := by
    let a₀ : D := aliceWord lA
    let c₀ : D := charlieWord lC
    have ha₀ : a₀ ∈ aliceSubalgebra := aliceWord_mem_aliceSubalgebra lA
    have hc₀ : c₀ ∈ charlieSubalgebra := charlieWord_mem_charlieSubalgebra lC
    let A₂ : MaxTensorPow D 2 := includeCopy (0 : Fin 2) (star a₀) * includeCopy (1 : Fin 2) a₀
    let C₂ : MaxTensorPow D 2 := includeCopy (0 : Fin 2) (star c₀) * includeCopy (1 : Fin 2) c₀
    let A₃ : MaxTensorPow D 3 := includeCopy (0 : Fin 3) (star a₀) * includeCopy (1 : Fin 3) a₀
    let C₃ : MaxTensorPow D 3 := includeCopy (0 : Fin 3) (star c₀) * includeCopy (2 : Fin 3) c₀
    have heq₂ := hmul_eq 2 A₂ C₂
      (mul_mem (includeCopy_mem_aliceSubalgebraPow 0 (star_mem ha₀))
        (includeCopy_mem_aliceSubalgebraPow 1 ha₀))
      (mul_mem (includeCopy_mem_charlieSubalgebraPow 0 (star_mem hc₀))
        (includeCopy_mem_charlieSubalgebraPow 1 hc₀))
    have heq₃ := hmul_eq 3 A₃ C₃
      (mul_mem (includeCopy_mem_aliceSubalgebraPow 0 (star_mem ha₀))
        (includeCopy_mem_aliceSubalgebraPow 1 ha₀))
      (mul_mem (includeCopy_mem_charlieSubalgebraPow 0 (star_mem hc₀))
        (includeCopy_mem_charlieSubalgebraPow 2 hc₀))
    have hmap_star (σ : TauCeti.stateSpace D) (u : D) : σ.1 (star u) = star (σ.1 u) := by
      obtain ⟨φ, _, hφ⟩ := TauCeti.mem_stateSpace_iff_exists_positiveLinearMap.mp σ.2
      rw [← hφ]; exact map_star φ u
    have hpair {k : ℕ} (i₀ i₁ : Fin k) (hne : i₀ ≠ i₁) (σ : TauCeti.stateSpace D) (u v : D) :
        productStatePow k σ.1 σ.2 (includeCopy i₀ u * includeCopy i₁ v) = σ.1 u * σ.1 v := by
      let f : Fin k → D := fun i ↦ if i = i₀ then u else v
      have hpr : prodIncludeCopy (({i₁} : Finset (Fin k)).cons i₀ (by simpa using hne)) f =
          includeCopy i₀ u * includeCopy i₁ v := by
        rw [prodIncludeCopy_cons, prodIncludeCopy_singleton]
        simp [f, hne.symm]
      rw [← hpr, productState_prod_includeCopy, Finset.prod_cons, Finset.prod_singleton]
      simp [f, hne.symm]
    have hcomm_ca : Commute (star c₀) (star a₀) :=
      commute_of_mem_charlieSubalgebra_aliceSubalgebra (star_mem hc₀) (star_mem ha₀)
    have h2_lhs (σ : TauCeti.stateSpace D) :
        productStatePow 2 σ.1 σ.2 (A₂ * C₂) = (‖σ.1 (a₀ * c₀)‖ ^ 2 : ℂ) := by
      have hcomm : Commute (includeCopy (1 : Fin 2) a₀) (includeCopy (0 : Fin 2) (star c₀)) :=
        commute_includeCopy (by decide) _ _
      have hAC : (A₂ * C₂ : MaxTensorPow D 2) =
          includeCopy (0 : Fin 2) (star (a₀ * c₀)) * includeCopy (1 : Fin 2) (a₀ * c₀) := by
        calc (includeCopy (0 : Fin 2) (star a₀) * includeCopy (1 : Fin 2) a₀) *
            (includeCopy (0 : Fin 2) (star c₀) * includeCopy (1 : Fin 2) c₀)
          _ = includeCopy (0 : Fin 2) (star a₀) *
              (includeCopy (1 : Fin 2) a₀ * includeCopy (0 : Fin 2) (star c₀)) *
              includeCopy (1 : Fin 2) c₀ := by simp only [mul_assoc]
          _ = includeCopy (0 : Fin 2) (star a₀) *
              (includeCopy (0 : Fin 2) (star c₀) * includeCopy (1 : Fin 2) a₀) *
              includeCopy (1 : Fin 2) c₀ := by rw [hcomm.eq]
          _ = (includeCopy (0 : Fin 2) (star a₀) * includeCopy (0 : Fin 2) (star c₀)) *
              (includeCopy (1 : Fin 2) a₀ * includeCopy (1 : Fin 2) c₀) := by simp only [mul_assoc]
          _ = includeCopy (0 : Fin 2) (star (a₀ * c₀)) * includeCopy (1 : Fin 2) (a₀ * c₀) := by
            have hsac : star a₀ * star c₀ = star (a₀ * c₀) := by rw [star_mul, hcomm_ca.eq]
            rw [← map_mul, ← map_mul, hsac]
      rw [hAC, hpair (0 : Fin 2) 1 (by decide), hmap_star, Complex.star_def, Complex.conj_mul']
    have hnorm_sq (z : ℂ) : star z * z = (‖z‖ ^ 2 : ℂ) := by
      rw [Complex.star_def, Complex.conj_mul']
    have h2_rhs (σ : TauCeti.stateSpace D) :
        productStatePow 2 σ.1 σ.2 A₂ * productStatePow 2 σ.1 σ.2 C₂ =
          (‖σ.1 a₀ * σ.1 c₀‖ ^ 2 : ℂ) := by
      change productStatePow 2 σ.1 σ.2 (includeCopy (0 : Fin 2) (star a₀) * includeCopy 1 a₀) *
        productStatePow 2 σ.1 σ.2 (includeCopy (0 : Fin 2) (star c₀) * includeCopy 1 c₀) = _
      rw [hpair (0 : Fin 2) 1 (by decide), hpair (0 : Fin 2) 1 (by decide), hmap_star, hmap_star,
        hnorm_sq, hnorm_sq, norm_mul]
      norm_cast; rw [mul_pow]
    have h3_lhs (σ : TauCeti.stateSpace D) :
        productStatePow 3 σ.1 σ.2 (A₃ * C₃) = star (σ.1 (a₀ * c₀)) * σ.1 a₀ * σ.1 c₀ := by
      have hcomm : Commute (includeCopy (1 : Fin 3) a₀) (includeCopy (0 : Fin 3) (star c₀)) :=
        commute_includeCopy (by decide) _ _
      have hAC : (A₃ * C₃ : MaxTensorPow D 3) =
          includeCopy (0 : Fin 3) (star (a₀ * c₀)) * includeCopy 1 a₀ * includeCopy 2 c₀ := by
        calc (includeCopy (0 : Fin 3) (star a₀) * includeCopy (1 : Fin 3) a₀) *
            (includeCopy (0 : Fin 3) (star c₀) * includeCopy (2 : Fin 3) c₀)
          _ = includeCopy (0 : Fin 3) (star a₀) *
              (includeCopy (1 : Fin 3) a₀ * includeCopy (0 : Fin 3) (star c₀)) *
              includeCopy (2 : Fin 3) c₀ := by simp only [mul_assoc]
          _ = (includeCopy (0 : Fin 3) (star a₀) * includeCopy (0 : Fin 3) (star c₀)) *
              includeCopy (1 : Fin 3) a₀ * includeCopy (2 : Fin 3) c₀ := by
            rw [hcomm.eq]; simp only [mul_assoc]
          _ = includeCopy (0 : Fin 3) (star (a₀ * c₀)) * includeCopy 1 a₀ * includeCopy 2 c₀ := by
            have hsac : star a₀ * star c₀ = star (a₀ * c₀) := by rw [star_mul, hcomm_ca.eq]
            rw [← map_mul, hsac]
      let f3 : Fin 3 → D := ![star (a₀ * c₀), a₀, c₀]
      have hpr : prodIncludeCopy
          (({2} : Finset (Fin 3)).cons 1 (by decide) |>.cons 0 (by decide)) f3 =
          includeCopy 0 (star (a₀ * c₀)) * includeCopy 1 a₀ * includeCopy 2 c₀ := by
        rw [prodIncludeCopy_cons, prodIncludeCopy_cons, prodIncludeCopy_singleton]
        simp only [f3, Matrix.cons_val_zero, Matrix.cons_val_one, mul_assoc]; rfl
      rw [hAC, ← hpr, productState_prod_includeCopy, Finset.prod_cons, Finset.prod_cons,
        Finset.prod_singleton]
      simp only [f3, Matrix.cons_val_zero, Matrix.cons_val_one, hmap_star, mul_assoc]; rfl
    have h3_rhs (σ : TauCeti.stateSpace D) :
        productStatePow 3 σ.1 σ.2 A₃ * productStatePow 3 σ.1 σ.2 C₃ =
          (‖σ.1 a₀ * σ.1 c₀‖ ^ 2 : ℂ) := by
      let fA : Fin 3 → D := ![star a₀, a₀, 1]
      let fC : Fin 3 → D := ![star c₀, 1, c₀]
      have hprA : prodIncludeCopy (({1} : Finset (Fin 3)).cons 0 (by decide)) fA = A₃ := by
        rw [prodIncludeCopy_cons, prodIncludeCopy_singleton]; rfl
      have hprC : prodIncludeCopy (({2} : Finset (Fin 3)).cons 0 (by decide)) fC = C₃ := by
        rw [prodIncludeCopy_cons, prodIncludeCopy_singleton]; rfl
      rw [← hprA, ← hprC, productState_prod_includeCopy, productState_prod_includeCopy,
        Finset.prod_cons, Finset.prod_singleton, Finset.prod_cons, Finset.prod_singleton]
      simp only [fA, fC, Matrix.cons_val_zero, Matrix.cons_val_one, hmap_star]
      have hfC2 : (![star c₀, 1, c₀] : Fin 3 → D) 2 = c₀ := rfl
      rw [hfC2, hnorm_sq, hnorm_sq, norm_mul]; norm_cast; rw [mul_pow]
    have hcont_ev (u : D) : Continuous (fun σ : TauCeti.stateSpace D ↦ σ.1 u) :=
      (eval_continuous u).comp continuous_subtype_val
    have hint_of_cont {f : TauCeti.stateSpace D → ℝ} (hf : Continuous f) : Integrable f μ :=
      hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint1 : Integrable (fun σ : TauCeti.stateSpace D ↦ ‖σ.1 (a₀ * c₀)‖ ^ 2) μ :=
      hint_of_cont ((continuous_norm.comp (hcont_ev _)).pow 2)
    have hint2 : Integrable (fun σ : TauCeti.stateSpace D ↦ ‖σ.1 a₀ * σ.1 c₀‖ ^ 2) μ :=
      hint_of_cont ((continuous_norm.comp ((hcont_ev _).mul (hcont_ev _))).pow 2)
    have hint3 : Integrable (fun σ : TauCeti.stateSpace D ↦
        star (σ.1 (a₀ * c₀)) * σ.1 a₀ * σ.1 c₀) μ :=
      (((continuous_star.comp (hcont_ev _)).mul (hcont_ev _)).mul
        (hcont_ev _)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have heq2_re : ∫ σ : TauCeti.stateSpace D, ‖σ.1 (a₀ * c₀)‖ ^ 2 ∂μ =
        ∫ σ : TauCeti.stateSpace D, ‖σ.1 a₀ * σ.1 c₀‖ ^ 2 ∂μ := by
      have heq₂' : ∫ σ : TauCeti.stateSpace D, ((‖σ.1 (a₀ * c₀)‖ ^ 2 : ℝ) : ℂ) ∂μ =
          ∫ σ : TauCeti.stateSpace D, ((‖σ.1 a₀ * σ.1 c₀‖ ^ 2 : ℝ) : ℂ) ∂μ := by
        simpa only [h2_lhs, h2_rhs, Complex.ofReal_pow] using heq₂
      rw [integral_complex_ofReal, integral_complex_ofReal] at heq₂'
      exact Complex.ofReal_injective heq₂'
    have heq3_re : ∫ σ : TauCeti.stateSpace D, (star (σ.1 (a₀ * c₀)) * σ.1 a₀ * σ.1 c₀).re ∂μ =
        ∫ σ : TauCeti.stateSpace D, ‖σ.1 a₀ * σ.1 c₀‖ ^ 2 ∂μ := by
      have heq₃' : ∫ σ : TauCeti.stateSpace D, star (σ.1 (a₀ * c₀)) * σ.1 a₀ * σ.1 c₀ ∂μ =
          ∫ σ : TauCeti.stateSpace D, ((‖σ.1 a₀ * σ.1 c₀‖ ^ 2 : ℝ) : ℂ) ∂μ := by
        simpa only [h3_lhs, h3_rhs, Complex.ofReal_pow] using heq₃
      rw [integral_complex_ofReal] at heq₃'
      have hre := congrArg Complex.re heq₃'
      rw [Complex.ofReal_re, ← Complex.reCLM_apply,
        ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hint3] at hre
      simpa only [Complex.reCLM_apply] using hre
    have hint_diff :
        ∫ σ : TauCeti.stateSpace D, ‖σ.1 (a₀ * c₀) - σ.1 a₀ * σ.1 c₀‖ ^ 2 ∂μ = 0 := by
      have hexp (σ : TauCeti.stateSpace D) : ‖σ.1 (a₀ * c₀) - σ.1 a₀ * σ.1 c₀‖ ^ 2 =
          ‖σ.1 (a₀ * c₀)‖ ^ 2 - 2 * (star (σ.1 (a₀ * c₀)) * σ.1 a₀ * σ.1 c₀).re +
            ‖σ.1 a₀ * σ.1 c₀‖ ^ 2 := by
        have hsq (z : ℂ) : ‖z‖ ^ 2 = (star z * z).re := by
          rw [hnorm_sq, ← Complex.ofReal_pow, Complex.ofReal_re]
        have hc2 : (star (σ.1 a₀ * σ.1 c₀) * σ.1 (a₀ * c₀)).re =
            (star (σ.1 (a₀ * c₀)) * σ.1 a₀ * σ.1 c₀).re := by
          rw [← Complex.conj_re (star (σ.1 a₀ * σ.1 c₀) * σ.1 (a₀ * c₀)),
            ← Complex.star_def, star_mul, star_star, mul_assoc]
        rw [hsq, star_sub, sub_mul, mul_sub, mul_sub, Complex.sub_re, Complex.sub_re,
          Complex.sub_re, ← hsq, ← hsq, ← mul_assoc (star (σ.1 (a₀ * c₀))), hc2]; ring
      have hint3_re : Integrable (fun σ : TauCeti.stateSpace D ↦
          2 * (star (σ.1 (a₀ * c₀)) * σ.1 a₀ * σ.1 c₀).re) μ := (hint3.re).const_mul 2
      have h_all : ∫ σ : TauCeti.stateSpace D, ‖σ.1 (a₀ * c₀) - σ.1 a₀ * σ.1 c₀‖ ^ 2 ∂μ =
          ((∫ σ : TauCeti.stateSpace D, ‖σ.1 (a₀ * c₀)‖ ^ 2 ∂μ) -
            ∫ σ : TauCeti.stateSpace D, 2 * (star (σ.1 (a₀ * c₀)) * σ.1 a₀ * σ.1 c₀).re ∂μ) +
            ∫ σ : TauCeti.stateSpace D, ‖σ.1 a₀ * σ.1 c₀‖ ^ 2 ∂μ := by
        rw [show (fun σ : TauCeti.stateSpace D ↦ ‖σ.1 (a₀ * c₀) - σ.1 a₀ * σ.1 c₀‖ ^ 2) =
            fun σ ↦ (‖σ.1 (a₀ * c₀)‖ ^ 2 - 2 * (star (σ.1 (a₀ * c₀)) * σ.1 a₀ * σ.1 c₀).re) +
              ‖σ.1 a₀ * σ.1 c₀‖ ^ 2 from funext hexp]
        rw [integral_add (f := fun σ : TauCeti.stateSpace D ↦
            ‖σ.1 (a₀ * c₀)‖ ^ 2 - 2 * (star (σ.1 (a₀ * c₀)) * σ.1 a₀ * σ.1 c₀).re)
            (g := fun σ : TauCeti.stateSpace D ↦ ‖σ.1 a₀ * σ.1 c₀‖ ^ 2) (hint1.sub hint3_re) hint2,
          integral_sub hint1 hint3_re]
      rw [h_all, integral_const_mul, heq2_re, heq3_re]; ring
    have hsq_int : Integrable (fun σ : TauCeti.stateSpace D ↦
        ‖σ.1 (a₀ * c₀) - σ.1 a₀ * σ.1 c₀‖ ^ 2) μ :=
      hint_of_cont ((continuous_norm.comp
        ((hcont_ev _).sub ((hcont_ev _).mul (hcont_ev _)))).pow 2)
    have hae0 : (fun σ : TauCeti.stateSpace D ↦ ‖σ.1 (a₀ * c₀) - σ.1 a₀ * σ.1 c₀‖ ^ 2) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae
        (Eventually.of_forall fun _ ↦ sq_nonneg _) hsq_int).mp hint_diff
    filter_upwards [hae0] with σ h0
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
  have hae_fact : ∀ᵐ σ ∂μ, IsFactorizedUniversalState σ.1 := by
    filter_upwards [ae_all_iff.mpr fun k : List (X × A) × List (Z × C) ↦
      hword_ae k.1 k.2] with σ hσ_all
    exact isFactorizedUniversalState_iff_words.mpr ⟨σ.2, fun lA lC ↦ hσ_all (lA, lC)⟩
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
  rw [← tendsto_add_atTop_iff_nat 2]
  exact hlim_g

end FiniteSettings
end QuantumInflation


end Papers.arxiv_2212_11299
