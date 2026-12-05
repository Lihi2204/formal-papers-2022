module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shun Xu, "The classification of
   $n$-dimensional nilpotent non-Tortkara anticommutative algebras with $(n-4)$-dimensional
   annihilator", arXiv:2203.03416, https://arxiv.org/abs/2203.03416. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_03416.OrbitClassification
public import Papers.arxiv_2203_03416.OrbitThreeClassification
public import Papers.arxiv_2203_03416.Classification
public import Mathlib.Basic.Complex.Basic

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# Main Classification Theorem (Theorem 1 of `arXiv:2203.03416`)

Complete synthesis and proof of Theorem 1 of Shun Xu (`arXiv:2203.03416`):

1. **Realization of `U_s(Alg4_3 K)` orbit representatives
   (`centralExt_repUCocycle_equiv_classifiedAlg`)**:
   - Canonical `K`-algebra isomorphisms identifying `CentralExt (repUCocycle K (n - 4) idx)` with
     the explicit classified algebras `classifiedAlg K n i` for `(n = 5, i = 0)`,
     `(n = 6, i = 1..4)`, `(n = 7, i = 5..8)`, and `(n = 8, i = 9)`.
2. **Split-extension cancellation and pairwise non-isomorphism (`classifiedAlg_not_equiv_of_ne`)**:
   - Cancellation `CentralExt (0 : twoCocycle K I K) ≃ₙₐ[K] CentralExt (0 : twoCocycle K J K) →
     Nonempty (I ≃ₙₐ[K] J)` for finite-dimensional `K`-algebras `I, J`.
   - Proof that distinct indices `i ≠ j` in `Fin (classifiedAlgCount n)` yield pairwise
     non-isomorphic algebras `classifiedAlg K n i` and `classifiedAlg K n j`.
3. **Complete classification (`classification_nilpotent_nonTortkara_anticommutative`, `theorem_1`,
   `theorem_1_cases`)**:
   - Exhaustiveness and uniqueness up to isomorphism for every `n`-dimensional nilpotent
     non-Tortkara anticommutative algebra with `(n - 4)`-dimensional annihilator over any field
     `K`, and specialized to `ℂ` in the exact case breakdown of Theorem 1.

## Main declarations

- `Papers.arxiv_2203_03416.centralExt_repUCocycle_equiv_classifiedAlg`
- `Papers.arxiv_2203_03416.nonempty_equiv_of_split_centralExt_equiv`
- `Papers.arxiv_2203_03416.classifiedAlg_not_equiv_of_ne`
- `Papers.arxiv_2203_03416.classification_nilpotent_nonTortkara_anticommutative`
- `Papers.arxiv_2203_03416.theorem_1`
- `Papers.arxiv_2203_03416.theorem_1_cases`
- `Papers.arxiv_2203_03416.theorem_1_nonvacuous`

## Source correspondence

- `document.tex` (Section 1, Theorem 1 , lines 53–117;
  Section 3, lines 203–581):
  - Exhaustiveness and pairwise non-isomorphism across `n = 4`, `n = 5`, `n = 6`, `n = 7`, `n = 8`,
    and `n ≥ 9`: `classifiedAlg_not_equiv_of_ne`,
    `classification_nilpotent_nonTortkara_anticommutative`, `theorem_1`, `theorem_1_cases`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2203_03416

/-! ### 1. Equivalence Between `repUCocycle` Extensions and `classifiedAlg` -/

section RepUToClassifiedAlg

private def centralExtFinRevEquiv (K : Type*) [Field K] :
    CentralExt (repUCocycle K 4 ⟨0, Nat.zero_lt_one⟩) ≃ₙₐ[K]
      CentralExt (classifiedCocycle K 8 ⟨9, by simp⟩) where
  toFun p := ⟨(p.val.1, fun m : Fin 4 ↦ p.val.2 m.rev)⟩
  invFun q := ⟨(q.val.1, fun m : Fin 4 ↦ q.val.2 m.rev)⟩
  left_inv p := by
    apply LinearMap.BilinAlg.ext
    apply Prod.ext
    · rfl
    · ext m; simp
  right_inv q := by
    apply LinearMap.BilinAlg.ext
    apply Prod.ext
    · rfl
    · ext m; simp
  map_mul' p q := by
    apply LinearMap.BilinAlg.ext
    apply Prod.ext
    · rfl
    · ext m
      change ((repUCocycle K 4 ⟨0, Nat.zero_lt_one⟩ :
          Alg4_3 K →ₗ[K] Alg4_3 K →ₗ[K] Fin 4 → K) p.val.1 q.val.1) m.rev =
        ((classifiedCocycle K 8 ⟨9, by simp⟩ :
          Alg4_3 K →ₗ[K] Alg4_3 K →ₗ[K] Fin (8 - 4) → K) p.val.1 q.val.1) m
      rw [classifiedCocycle_apply]
      fin_cases m <;> simp [Fin.rev, repUCocycle_apply]
  map_add' p q := by
    apply LinearMap.BilinAlg.ext
    apply Prod.ext
    · rfl
    · ext m; rfl
  map_smul' r p := by
    apply LinearMap.BilinAlg.ext
    apply Prod.ext
    · rfl
    · ext m; rfl

/-- For every `s : ℕ` and orbit index `idx : UOrbitIndex s`, the central extension
`CentralExt (repUCocycle K s idx)` is `K`-algebra isomorphic to `classifiedAlg K (s + 4) i` for
the corresponding index `i`. -/
noncomputable def centralExt_repUCocycle_equiv_classifiedAlg (K : Type*) [Field K] (s : ℕ)
    (idx : UOrbitIndex s) :
    Σ i : Fin (classifiedAlgCount (s + 4)),
      (CentralExt (repUCocycle K s idx) ≃ₙₐ[K] classifiedAlg K (s + 4) i) :=
  match s, idx with
  | 0, idx => Empty.elim idx
  | 1, ⟨0, _⟩ =>
      let i : Fin (classifiedAlgCount 5) := ⟨0, by simp⟩
      have heq : repUCocycle K 1 ⟨0, Nat.zero_lt_one⟩ = classifiedCocycle K 5 i := by
        ext x y m
        rw [classifiedCocycle_apply]
        fin_cases m
        simp [repUCocycle_apply]
      ⟨i, (centralExtEquivOfSub (isAnticommutativeMul_alg4_3 K)
          (by rw [heq, sub_self]; exact Submodule.zero_mem _)).trans
        (classifiedAlgCentralExtEquiv K 5 i).symm⟩
  | 2, idx =>
      let i : Fin (classifiedAlgCount 6) := ⟨idx.1 + 1, by have := idx.2; simp; omega⟩
      have heq : repUCocycle K 2 idx = classifiedCocycle K 6 i := by
        ext x y m
        rw [classifiedCocycle_apply]
        rcases idx with ⟨_ | _ | _ | _ | k, hk⟩
        · fin_cases m <;> simp [i, repUCocycle_apply]
        · fin_cases m <;> simp [i, repUCocycle_apply]
        · fin_cases m <;> simp [i, repUCocycle_apply]
        · fin_cases m <;>
            simp only [zero_add, Nat.reduceAdd, Fin.reduceFinMk, Fin.isValue, Fin.zero_eta,
              Fin.mk_one, repUCocycle_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val_fin_one, i]
        · omega
      ⟨i, (centralExtEquivOfSub (isAnticommutativeMul_alg4_3 K)
          (by rw [heq, sub_self]; exact Submodule.zero_mem _)).trans
        (classifiedAlgCentralExtEquiv K 6 i).symm⟩
  | 3, idx =>
      let i : Fin (classifiedAlgCount 7) := ⟨idx.1 + 5, by have := idx.2; simp; omega⟩
      have heq : repUCocycle K 3 idx = classifiedCocycle K 7 i := by
        ext x y m
        rw [classifiedCocycle_apply]
        rcases idx with ⟨_ | _ | _ | _ | k, hk⟩
        · fin_cases m <;> simp [i, repUCocycle_apply]
        · fin_cases m <;> simp [i, repUCocycle_apply]
        · fin_cases m <;> simp [i, repUCocycle_apply]
        · fin_cases m <;>
            simp only [zero_add, Nat.reduceAdd, Fin.reduceFinMk, Fin.isValue, Fin.zero_eta,
              Fin.mk_one, repUCocycle_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val, i]
        · omega
      ⟨i, (centralExtEquivOfSub (isAnticommutativeMul_alg4_3 K)
          (by rw [heq, sub_self]; exact Submodule.zero_mem _)).trans
        (classifiedAlgCentralExtEquiv K 7 i).symm⟩
  | 4, ⟨0, _⟩ =>
      let i : Fin (classifiedAlgCount 8) := ⟨9, by simp⟩
      ⟨i, (centralExtFinRevEquiv K).trans (classifiedAlgCentralExtEquiv K 8 i).symm⟩
  | _ + 5, idx => Empty.elim idx

end RepUToClassifiedAlg

/-! ### 2. Split-Extension Cancellation and Pairwise Non-Isomorphism -/

section PairwiseNonIsomorphism

/-- Zero `2`-cocycle defining the split `1`-dimensional central extension `I ⊕ K`. -/
@[expose] def splitCentralExtZero (K I : Type*) [Field K] [NonUnitalNonAssocRing I] [Module K I] :
    twoCocycle K I K := 0

private def splitCentralExtProj {K I : Type*} [Field K] [NonUnitalNonAssocRing I] [Module K I]
    [IsScalarTower K I I] [SMulCommClass K I I] :
    CentralExt (splitCentralExtZero K I) →ₙₐ[K] I where
  toFun p := p.val.1
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem split_cancel_of_snd_ne_zero {K I J : Type*} [Field K]
    [NonUnitalNonAssocRing I] [Module K I] [IsScalarTower K I I] [SMulCommClass K I I]
    [NonUnitalNonAssocRing J] [Module K J] [IsScalarTower K J J] [SMulCommClass K J J]
    [FiniteDimensional K I] [FiniteDimensional K J]
    (e : CentralExt (splitCentralExtZero K I) ≃ₙₐ[K] CentralExt (splitCentralExtZero K J))
    (hc₀ : (e ⟨(0, 1)⟩).val.2 ≠ 0) :
    Nonempty (I ≃ₙₐ[K] J) := by
  have : FiniteDimensional K (CentralExt (splitCentralExtZero K I)) :=
    (LinearMap.ofBilinAlg (centralExtMul K I K (splitCentralExtZero K I))).symm.finiteDimensional
  have : FiniteDimensional K (CentralExt (splitCentralExtZero K J)) :=
    (LinearMap.ofBilinAlg (centralExtMul K J K (splitCentralExtZero K J))).symm.finiteDimensional
  have hdim_eq : Module.finrank K I = Module.finrank K J := by
    have he := (NonAssocAlg.linearEquivOfNonUnitalAlgEquiv (R := K) e).finrank_eq
    have hI := (LinearMap.ofBilinAlg (centralExtMul K I K (splitCentralExtZero K I))).finrank_eq
    have hJ := (LinearMap.ofBilinAlg (centralExtMul K J K (splitCentralExtZero K J))).finrank_eq
    rw [hI, hJ, Module.finrank_prod, Module.finrank_prod] at he
    omega
  let φ : CentralExt (splitCentralExtZero K I) →ₗ[K] K :=
    (LinearMap.snd K J K).comp
      ((LinearMap.ofBilinAlg (centralExtMul K J K (splitCentralExtZero K J))).toLinearMap.comp
        (NonAssocAlg.linearEquivOfNonUnitalAlgEquiv (R := K) e).toLinearMap)
  have hφ_one : φ ⟨(0, 1)⟩ = (e ⟨(0, 1)⟩).val.2 := rfl
  let M : Submodule K (CentralExt (splitCentralExtZero K I)) := LinearMap.ker φ
  have hdimM : Module.finrank K M = Module.finrank K I := by
    have hrk := LinearMap.finrank_range_add_finrank_ker φ
    have htop : LinearMap.range φ = ⊤ := by
      rw [eq_top_iff]; intro c _
      refine ⟨(c * (e ⟨(0, 1)⟩).val.2⁻¹) • ⟨(0, 1)⟩, ?_⟩
      simp [map_smul, hφ_one, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hc₀]
    rw [htop, finrank_top, Module.finrank_self] at hrk
    have hdim_ext : Module.finrank K (CentralExt (splitCentralExtZero K I)) =
        Module.finrank K I + 1 := by
      have hI := (LinearMap.ofBilinAlg (centralExtMul K I K (splitCentralExtZero K I))).finrank_eq
      rw [hI, Module.finrank_prod, Module.finrank_self]
    rw [hdim_ext] at hrk
    change 1 + Module.finrank K M = Module.finrank K I + 1 at hrk
    omega
  let projI : CentralExt (splitCentralExtZero K I) →ₗ[K] I :=
    { toFun := fun p ↦ p.val.1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let fI : M →ₗ[K] I := projI.comp M.subtype
  have hfI_inj : Function.Injective fI := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨p, hpM⟩ hp0
    have hp1 : p.val.1 = 0 := hp0
    have hp_eq : p = p.val.2 • (⟨(0, 1)⟩ : CentralExt (splitCentralExtZero K I)) := by
      ext <;> simp [hp1]
    have hφp : φ p = 0 := hpM
    rw [hp_eq, map_smul, smul_eq_mul, hφ_one, mul_eq_zero] at hφp
    have hp2 : p.val.2 = 0 := hφp.resolve_right hc₀
    ext <;> simp [hp1, hp2]
  let eI : M ≃ₗ[K] I := LinearEquiv.ofInjectiveOfFinrankEq fI hfI_inj hdimM
  let projJ : CentralExt (splitCentralExtZero K J) →ₗ[K] J :=
    { toFun := fun q ↦ q.val.1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let fJ : M →ₗ[K] J :=
    projJ.comp
      ((NonAssocAlg.linearEquivOfNonUnitalAlgEquiv (R := K) e).toLinearMap.comp M.subtype)
  have hfJ_inj : Function.Injective fJ := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨p, hpM⟩ hp0
    have he1 : (e p).val.1 = 0 := hp0
    have he2 : (e p).val.2 = 0 := hpM
    apply Subtype.ext
    apply e.injective
    have hep : e p = 0 := by ext <;> simp [he1, he2]
    exact hep.trans (map_zero e).symm
  let eJ : M ≃ₗ[K] J :=
    LinearEquiv.ofInjectiveOfFinrankEq fJ hfJ_inj (hdimM.trans hdim_eq)
  refine ⟨
    { toFun := fun x ↦ eJ (eI.symm x)
      invFun := fun y ↦ eI (eJ.symm y)
      left_inv := fun x ↦ by simp
      right_inv := fun y ↦ by simp
      map_mul' := fun x y ↦ by
        obtain ⟨p, rfl⟩ := eI.surjective x
        obtain ⟨q, rfl⟩ := eI.surjective y
        have hpqM : p.1 * q.1 ∈ M := by
          change (e (p.1 * q.1)).val.2 = 0
          rw [map_mul]
          rfl
        have hI_mul : eI p * eI q = eI ⟨p.1 * q.1, hpqM⟩ := rfl
        have hJ_mul : eJ ⟨p.1 * q.1, hpqM⟩ = eJ p * eJ q := by
          change (e (p.1 * q.1)).val.1 = (e p).val.1 * (e q).val.1
          rw [map_mul]
          rfl
        rw [hI_mul, eI.symm_apply_apply, eI.symm_apply_apply, eI.symm_apply_apply, hJ_mul]
      map_add' := fun x y ↦ by simp
      map_smul' := fun r x ↦ by simp }⟩

/-- Cancellation of a `1`-dimensional split central annihilator summand: if `I ⊕ K ≃ₙₐ[K] J ⊕ K`
for finite-dimensional `K`-algebras `I, J`, then `I ≃ₙₐ[K] J`. -/
theorem nonempty_equiv_of_split_centralExt_equiv {K I J : Type*} [Field K]
    [NonUnitalNonAssocRing I] [Module K I] [IsScalarTower K I I] [SMulCommClass K I I]
    [NonUnitalNonAssocRing J] [Module K J] [IsScalarTower K J J] [SMulCommClass K J J]
    [FiniteDimensional K I] [FiniteDimensional K J]
    (e : CentralExt (splitCentralExtZero K I) ≃ₙₐ[K] CentralExt (splitCentralExtZero K J)) :
    Nonempty (I ≃ₙₐ[K] J) := by
  by_cases hc₀ : (e ⟨(0, 1)⟩).val.2 ≠ 0
  · exact split_cancel_of_snd_ne_zero e hc₀
  · push Not at hc₀
    by_cases hd₀ : (e.symm ⟨(0, 1)⟩).val.2 ≠ 0
    · rcases split_cancel_of_snd_ne_zero e.symm hd₀ with ⟨f⟩
      exact ⟨f.symm⟩
    · push Not at hd₀
      let x₀ : I := (e.symm ⟨(0, 1)⟩).val.1
      let y₀ : J := (e ⟨(0, 1)⟩).val.1
      have hx₀_eq : e.symm ⟨(0, 1)⟩ = ⟨(x₀, 0)⟩ := by ext <;> simp [x₀, hd₀]
      have hy₀_eq : e ⟨(0, 1)⟩ = ⟨(y₀, 0)⟩ := by ext <;> simp [y₀, hc₀]
      have hy₀_ann : ∀ b : J, y₀ * b = 0 ∧ b * y₀ = 0 := by
        intro b
        have hmem : (⟨(0, 1)⟩ : CentralExt (splitCentralExtZero K I)) ∈
            annihilator K (CentralExt (splitCentralExtZero K I)) := by
          rw [mem_annihilator_centralExt_iff]
          exact Submodule.zero_mem _
        have he_mem : e ⟨(0, 1)⟩ ∈ annihilator K (CentralExt (splitCentralExtZero K J)) := by
          rw [mem_annihilator_iff] at hmem ⊢
          intro q
          obtain ⟨p, rfl⟩ := e.surjective q
          exact ⟨by change e ⟨(0, 1)⟩ * e p = 0; rw [← map_mul, (hmem p).1, map_zero],
            by change e p * e ⟨(0, 1)⟩ = 0; rw [← map_mul, (hmem p).2, map_zero]⟩
        rw [hy₀_eq, mem_annihilator_iff] at he_mem
        exact ⟨congrArg (fun u : CentralExt (splitCentralExtZero K J) ↦ u.val.1)
            (he_mem ⟨(b, 0)⟩).1,
          congrArg (fun u : CentralExt (splitCentralExtZero K J) ↦ u.val.1)
            (he_mem ⟨(b, 0)⟩).2⟩
      let inlI : I →ₗ[K] CentralExt (splitCentralExtZero K I) :=
        { toFun := fun x ↦ ⟨(x, 0)⟩
          map_add' := fun _ _ ↦ by ext <;> simp
          map_smul' := fun _ _ ↦ by ext <;> simp }
      let W : Submodule K (CentralExt (splitCentralExtZero K J)) :=
        (LinearMap.range inlI).map
          (NonAssocAlg.linearEquivOfNonUnitalAlgEquiv (R := K) e).toLinearMap
      have h01W : (⟨(0, 1)⟩ : CentralExt (splitCentralExtZero K J)) ∈ W := by
        refine ⟨⟨(x₀, 0)⟩, ⟨x₀, rfl⟩, ?_⟩
        change e ⟨(x₀, 0)⟩ = ⟨(0, 1)⟩
        rw [← hx₀_eq, e.apply_symm_apply]
      let inlJ : J →ₗ[K] CentralExt (splitCentralExtZero K J) :=
        { toFun := fun y ↦ ⟨(y, 0)⟩
          map_add' := fun _ _ ↦ by ext <;> simp
          map_smul' := fun _ _ ↦ by ext <;> simp }
      let N : Submodule K J := W.comap inlJ
      have hy₀N : y₀ ∉ N := by
        intro hyN
        rcases hyN with ⟨p, hp, hpe⟩
        rcases hp with ⟨x, rfl⟩
        have hpe' : e ⟨(x, 0)⟩ = ⟨(y₀, 0)⟩ := hpe
        rw [← hy₀_eq] at hpe'
        have hxeq := congrArg (fun u : CentralExt (splitCentralExtZero K I) ↦ u.val.2)
          (e.injective hpe')
        simp at hxeq
      have hdimW : Module.finrank K W = Module.finrank K I := by
        have hinj_inl : Function.Injective inlI := fun x₁ x₂ h ↦
          congrArg (fun u : CentralExt (splitCentralExtZero K I) ↦ u.val.1) h
        rw [LinearEquiv.finrank_map_eq (NonAssocAlg.linearEquivOfNonUnitalAlgEquiv (R := K) e),
          LinearMap.finrank_range_of_inj hinj_inl]
      have hdim_eq : Module.finrank K I = Module.finrank K J := by
        have he := (NonAssocAlg.linearEquivOfNonUnitalAlgEquiv (R := K) e).finrank_eq
        have hI := (LinearMap.ofBilinAlg (centralExtMul K I K (splitCentralExtZero K I))).finrank_eq
        have hJ := (LinearMap.ofBilinAlg (centralExtMul K J K (splitCentralExtZero K J))).finrank_eq
        rw [hI, hJ, Module.finrank_prod, Module.finrank_prod] at he
        omega
      let splitN : (N × K) ≃ₗ[K] W :=
        { toFun := fun nc ↦ ⟨⟨(nc.1.1, nc.2)⟩, by
            have heq : (⟨(nc.1.1, nc.2)⟩ : CentralExt (splitCentralExtZero K J)) =
                ⟨(nc.1.1, 0)⟩ + nc.2 • ⟨(0, 1)⟩ := by ext <;> simp
            rw [heq]
            exact W.add_mem nc.1.2 (W.smul_mem nc.2 h01W)⟩
          invFun := fun w ↦
            (⟨w.1.val.1, by
              change (⟨(w.1.val.1, 0)⟩ : CentralExt (splitCentralExtZero K J)) ∈ W
              have heq : (⟨(w.1.val.1, 0)⟩ : CentralExt (splitCentralExtZero K J)) =
                  w.1 - w.1.val.2 • ⟨(0, 1)⟩ := by ext <;> simp
              rw [heq]
              exact W.sub_mem w.2 (W.smul_mem _ h01W)⟩, w.1.val.2)
          left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
          right_inv := fun ⟨⟨⟨_, _⟩⟩, _⟩ ↦ rfl
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      have hdimN : Module.finrank K N + 1 = Module.finrank K J := by
        have h := splitN.finrank_eq
        have : FiniteDimensional K N := inferInstance
        rw [Module.finrank_prod, Module.finrank_self, hdimW, hdim_eq] at h
        exact h
      let splitJ : (N × K) ≃ₗ[K] J :=
        let f : (N × K) →ₗ[K] J :=
          { toFun := fun nc ↦ nc.1.1 + nc.2 • y₀
            map_add' := fun _ _ ↦ by simp [add_smul]; abel
            map_smul' := fun _ _ ↦ by simp [smul_add, smul_smul] }
        have hfinj : Function.Injective f := by
          rw [injective_iff_map_eq_zero]
          rintro ⟨⟨y, hyN⟩, c⟩ h0
          by_cases hc : c = 0
          · subst hc; dsimp [f] at h0; rw [zero_smul, add_zero] at h0
            exact Prod.ext (Subtype.ext h0) rfl
          · exfalso; apply hy₀N
            have hy_eq : y₀ = (-c⁻¹) • y := by
              have h1 : c • y₀ = -y := eq_neg_of_add_eq_zero_right h0
              rw [← inv_smul_smul₀ hc y₀, h1, smul_neg, neg_smul]
            rw [hy_eq]
            exact N.smul_mem _ hyN
        LinearEquiv.ofInjectiveOfFinrankEq f hfinj
          (by rw [Module.finrank_prod, Module.finrank_self, hdimN])
      let eI_W : I ≃ₗ[K] W :=
        (LinearEquiv.ofInjective inlI (fun x₁ x₂ h ↦
          congrArg (fun u : CentralExt (splitCentralExtZero K I) ↦ u.val.1) h)).trans
          (Submodule.equivMapOfInjective _ e.injective _)
      let eIJ : I ≃ₗ[K] J := (eI_W.trans splitN.symm).trans splitJ
      refine ⟨
        { toEquiv := eIJ.toEquiv
          map_mul' := fun x₁ x₂ ↦ by
            have hw1 : (e ⟨(x₁, 0)⟩) = (splitN (splitN.symm (eI_W x₁))).1 := by
              rw [splitN.apply_symm_apply]; rfl
            have hw2 : (e ⟨(x₂, 0)⟩) = (splitN (splitN.symm (eI_W x₂))).1 := by
              rw [splitN.apply_symm_apply]; rfl
            have hw12 : (e ⟨(x₁ * x₂, 0)⟩) = (splitN (splitN.symm (eI_W (x₁ * x₂)))).1 := by
              rw [splitN.apply_symm_apply]; rfl
            have hmul_e : (e ⟨(x₁ * x₂, 0)⟩).val.1 =
                (e ⟨(x₁, 0)⟩).val.1 * (e ⟨(x₂, 0)⟩).val.1 := by
              have hm : (⟨(x₁ * x₂, 0)⟩ : CentralExt (splitCentralExtZero K I)) =
                  ⟨(x₁, 0)⟩ * ⟨(x₂, 0)⟩ := by ext <;> rfl
              rw [hm, map_mul]; rfl
            have hc12 : (splitN.symm (eI_W (x₁ * x₂))).2 = 0 := by
              have h2 := congrArg (fun u : CentralExt (splitCentralExtZero K J) ↦ u.val.2) hw12
              have hm : (⟨(x₁ * x₂, 0)⟩ : CentralExt (splitCentralExtZero K I)) =
                  ⟨(x₁, 0)⟩ * ⟨(x₂, 0)⟩ := by ext <;> rfl
              rw [hm, map_mul] at h2
              exact h2.symm
            change splitJ (splitN.symm (eI_W (x₁ * x₂))) =
              splitJ (splitN.symm (eI_W x₁)) * splitJ (splitN.symm (eI_W x₂))
            have hsplitJ (nc : N × K) : splitJ nc = nc.1.1 + nc.2 • y₀ := rfl
            rw [hsplitJ, hsplitJ, hsplitJ, hc12, zero_smul, add_zero]
            have hfst1 : (splitN.symm (eI_W x₁)).1.1 = (e ⟨(x₁, 0)⟩).val.1 :=
              congrArg (fun u : CentralExt (splitCentralExtZero K J) ↦ u.val.1) hw1.symm
            have hfst2 : (splitN.symm (eI_W x₂)).1.1 = (e ⟨(x₂, 0)⟩).val.1 :=
              congrArg (fun u : CentralExt (splitCentralExtZero K J) ↦ u.val.1) hw2.symm
            have hfst12 : (splitN.symm (eI_W (x₁ * x₂))).1.1 = (e ⟨(x₁ * x₂, 0)⟩).val.1 :=
              congrArg (fun u : CentralExt (splitCentralExtZero K J) ↦ u.val.1) hw12.symm
            rw [hfst1, hfst2, hfst12, hmul_e]
            simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
              (hy₀_ann _).1, (hy₀_ann _).2, smul_zero, add_zero]
          map_add' := eIJ.map_add'
          map_smul' := eIJ.map_smul' }⟩

private lemma lt_ten_of_lt_classifiedAlgCount_succ {m k : ℕ} (hm : 8 ≤ m)
    (hk : k < classifiedAlgCount (m + 1)) : k < 10 := by
  rwa [classifiedAlgCount_of_eight_le (by omega)] at hk

/-- **Uniqueness (Pairwise Non-Isomorphism)**: Distinct indices `i ≠ j` in
`Fin (classifiedAlgCount n)` yield pairwise non-isomorphic algebras `classifiedAlg K n i` and
`classifiedAlg K n j`. -/
theorem classifiedAlg_not_equiv_of_ne (K : Type*) [Field K] (n : ℕ)
    {i j : Fin (classifiedAlgCount n)} (hij : i ≠ j) :
    ¬ Nonempty (classifiedAlg K n i ≃ₙₐ[K] classifiedAlg K n j) := by
  induction n with
  | zero => exact absurd i.2 (by simp)
  | succ m ih =>
      rcases lt_or_ge m 5 with hlt5 | hge5
      · have hcount : classifiedAlgCount (m + 1) ≤ 1 := by
          interval_cases m <;> simp
        omega
      · by_cases hi_lt : i.1 < classifiedAlgCount m
        · by_cases hj_lt : j.1 < classifiedAlgCount m
          · rintro ⟨e⟩
            let i' : Fin (classifiedAlgCount m) := ⟨i.1, hi_lt⟩
            let j' : Fin (classifiedAlgCount m) := ⟨j.1, hj_lt⟩
            have hij' : i' ≠ j' :=
              fun h ↦ hij (Fin.ext (congrArg (Fin.val : Fin (classifiedAlgCount m) → ℕ) h))
            have hi_eq : classifiedAlgLiftIndex i' = i := Fin.ext rfl
            have hj_eq : classifiedAlgLiftIndex j' = j := Fin.ext rfl
            have : FiniteDimensional K (classifiedAlg K m i') :=
              (LinearMap.ofBilinAlg (classifiedAlgMul K m i')).symm.finiteDimensional
            have : FiniteDimensional K (classifiedAlg K m j') :=
              (LinearMap.ofBilinAlg (classifiedAlgMul K m j')).symm.finiteDimensional
            have e' : CentralExt (splitCentralExtZero K (classifiedAlg K m i')) ≃ₙₐ[K]
                CentralExt (splitCentralExtZero K (classifiedAlg K m j')) :=
              ((classifiedAlgSuccEquiv K hge5 i').symm.trans (hi_eq ▸ e)).trans
                (hj_eq ▸ classifiedAlgSuccEquiv K hge5 j')
            exact ih hij' (nonempty_equiv_of_split_centralExt_equiv e')
          · rintro ⟨e⟩
            have hcomp_i : HasAnnihilatorComponent K (classifiedAlg K (m + 1) i) := by
              rw [hasAnnihilatorComponent_classifiedAlg_iff]
              rcases lt_or_ge m 8 with hlt8 | hge8
              · interval_cases m <;> simp at hi_lt <;> omega
              · right; right; right; omega
            have hcomp_j : ¬ HasAnnihilatorComponent K (classifiedAlg K (m + 1) j) := by
              rw [hasAnnihilatorComponent_classifiedAlg_iff]
              rcases lt_or_ge m 8 with hlt8 | hge8
              · interval_cases m <;> simp at hj_lt <;> omega
              · rw [classifiedAlgCount_of_eight_le hge8] at hj_lt
                have hj2 := lt_ten_of_lt_classifiedAlgCount_succ hge8 j.2
                omega
            exact hcomp_j ((hasAnnihilatorComponent_iff_of_equiv e).mp hcomp_i)
        · by_cases hj_lt : j.1 < classifiedAlgCount m
          · rintro ⟨e⟩
            have hcomp_j : HasAnnihilatorComponent K (classifiedAlg K (m + 1) j) := by
              rw [hasAnnihilatorComponent_classifiedAlg_iff]
              rcases lt_or_ge m 8 with hlt8 | hge8
              · interval_cases m <;> simp at hj_lt <;> omega
              · right; right; right; omega
            have hcomp_i : ¬ HasAnnihilatorComponent K (classifiedAlg K (m + 1) i) := by
              rw [hasAnnihilatorComponent_classifiedAlg_iff]
              rcases lt_or_ge m 8 with hlt8 | hge8
              · interval_cases m <;> simp at hi_lt <;> omega
              · rw [classifiedAlgCount_of_eight_le hge8] at hi_lt
                have hi2 := lt_ten_of_lt_classifiedAlgCount_succ hge8 i.2
                omega
            exact hcomp_i ((hasAnnihilatorComponent_iff_of_equiv e).mpr hcomp_j)
          · rcases lt_or_ge m 8 with hlt8 | hge8
            · interval_cases m
              · simp at hi_lt hj_lt
                rintro ⟨e⟩
                let idx_i : UOrbitIndex 2 := ⟨i.1 - 1, by have := i.2; simp at this; omega⟩
                let idx_j : UOrbitIndex 2 := ⟨j.1 - 1, by have := j.2; simp at this; omega⟩
                have hidx_ne : idx_i ≠ idx_j := fun h ↦
                  hij (Fin.ext (by have := congrArg Fin.val h; dsimp [idx_i, idx_j] at this; omega))
                have ei := (centralExt_repUCocycle_equiv_classifiedAlg K 2 idx_i).2
                have ej := (centralExt_repUCocycle_equiv_classifiedAlg K 2 idx_j).2
                have hi_id : (centralExt_repUCocycle_equiv_classifiedAlg K 2 idx_i).1 = i :=
                  Fin.ext (by dsimp [centralExt_repUCocycle_equiv_classifiedAlg, idx_i]; omega)
                have hj_id : (centralExt_repUCocycle_equiv_classifiedAlg K 2 idx_j).1 = j :=
                  Fin.ext (by dsimp [centralExt_repUCocycle_equiv_classifiedAlg, idx_j]; omega)
                have e_rep : CentralExt (repUCocycle K 2 idx_i) ≃ₙₐ[K]
                    CentralExt (repUCocycle K 2 idx_j) :=
                  (ei.trans (hi_id ▸ e)).trans (hj_id ▸ ej).symm
                have hclass_eq :
                    skjelbredSundNonTortkaraEquiv K (Alg4_3 K) 2 (isTortkaraAlg_alg4_3 K)
                      (Quotient.mk _ (repU K 2 idx_i)) =
                    skjelbredSundNonTortkaraEquiv K (Alg4_3 K) 2 (isTortkaraAlg_alg4_3 K)
                      (Quotient.mk _ (repU K 2 idx_j)) := by
                  apply Subtype.ext
                  rw [skjelbredSundNonTortkaraEquiv_coe_mk, skjelbredSundNonTortkaraEquiv_coe_mk,
                    skjelbredSundEquiv_mk_eq _ _ _ _ ⟨repUCocycle K 2 idx_i,
                      repUCocycle_isAdmissibleCocycle K 2 idx_i⟩ (repU_submodule_def K 2 idx_i),
                    skjelbredSundEquiv_mk_eq _ _ _ _ ⟨repUCocycle K 2 idx_j,
                      repUCocycle_isAdmissibleCocycle K 2 idx_j⟩ (repU_submodule_def K 2 idx_j),
                    nonAnnCompExtClass_mk_eq_iff]
                  exact ⟨e_rep⟩
                have horb_eq := (skjelbredSundNonTortkaraEquiv K (Alg4_3 K) 2
                  (isTortkaraAlg_alg4_3 K)).injective hclass_eq
                exact orbit_U2_pairwise_disjoint K hidx_ne (Quotient.exact horb_eq)
              · simp at hi_lt hj_lt
                rintro ⟨e⟩
                let idx_i : UOrbitIndex 3 := ⟨i.1 - 5, by have := i.2; simp at this; omega⟩
                let idx_j : UOrbitIndex 3 := ⟨j.1 - 5, by have := j.2; simp at this; omega⟩
                have hidx_ne : idx_i ≠ idx_j := fun h ↦
                  hij (Fin.ext (by have := congrArg Fin.val h; dsimp [idx_i, idx_j] at this; omega))
                have ei := (centralExt_repUCocycle_equiv_classifiedAlg K 3 idx_i).2
                have ej := (centralExt_repUCocycle_equiv_classifiedAlg K 3 idx_j).2
                have hi_id : (centralExt_repUCocycle_equiv_classifiedAlg K 3 idx_i).1 = i :=
                  Fin.ext (by dsimp [centralExt_repUCocycle_equiv_classifiedAlg, idx_i]; omega)
                have hj_id : (centralExt_repUCocycle_equiv_classifiedAlg K 3 idx_j).1 = j :=
                  Fin.ext (by dsimp [centralExt_repUCocycle_equiv_classifiedAlg, idx_j]; omega)
                have e_rep : CentralExt (repUCocycle K 3 idx_i) ≃ₙₐ[K]
                    CentralExt (repUCocycle K 3 idx_j) :=
                  (ei.trans (hi_id ▸ e)).trans (hj_id ▸ ej).symm
                have hclass_eq :
                    skjelbredSundNonTortkaraEquiv K (Alg4_3 K) 3 (isTortkaraAlg_alg4_3 K)
                      (Quotient.mk _ (repU K 3 idx_i)) =
                    skjelbredSundNonTortkaraEquiv K (Alg4_3 K) 3 (isTortkaraAlg_alg4_3 K)
                      (Quotient.mk _ (repU K 3 idx_j)) := by
                  apply Subtype.ext
                  rw [skjelbredSundNonTortkaraEquiv_coe_mk, skjelbredSundNonTortkaraEquiv_coe_mk,
                    skjelbredSundEquiv_mk_eq _ _ _ _ ⟨repUCocycle K 3 idx_i,
                      repUCocycle_isAdmissibleCocycle K 3 idx_i⟩ (repU_submodule_def K 3 idx_i),
                    skjelbredSundEquiv_mk_eq _ _ _ _ ⟨repUCocycle K 3 idx_j,
                      repUCocycle_isAdmissibleCocycle K 3 idx_j⟩ (repU_submodule_def K 3 idx_j),
                    nonAnnCompExtClass_mk_eq_iff]
                  exact ⟨e_rep⟩
                have horb_eq := (skjelbredSundNonTortkaraEquiv K (Alg4_3 K) 3
                  (isTortkaraAlg_alg4_3 K)).injective hclass_eq
                exact orbit_U3_pairwise_disjoint K hidx_ne (Quotient.exact horb_eq)
              · simp at hi_lt hj_lt
                have hi2 : i.1 < classifiedAlgCount 8 := i.2
                have hj2 : j.1 < classifiedAlgCount 8 := j.2
                simp at hi2 hj2
                exact fun _ ↦ hij (Fin.ext (by omega))
            · rw [classifiedAlgCount_of_eight_le hge8] at hi_lt
              have hi2 := lt_ten_of_lt_classifiedAlgCount_succ hge8 i.2
              omega

end PairwiseNonIsomorphism

/-! ### 3. Exhaustiveness and Theorem 1 -/

section MainClassification

private def pushCocycleEquivDomain {K B A V : Type*} [Field K]
    [NonUnitalNonAssocRing B] [Module K B]
    [NonUnitalNonAssocRing A] [Module K A]
    [AddCommGroup V] [Module K V]
    (φ : B ≃ₙₐ[K] A) (θ : twoCocycle K B V) :
    twoCocycle K A V where
  val :=
    { toFun := fun x ↦
        { toFun := fun y ↦ (θ : B →ₗ[K] B →ₗ[K] V) (φ.symm x) (φ.symm y)
          map_add' := fun _ _ ↦ by simp
          map_smul' := fun _ _ ↦ by simp }
      map_add' := fun _ _ ↦ by ext y; simp
      map_smul' := fun _ _ ↦ by ext y; simp }
  property x := twoCocycle_self θ (φ.symm x)

private def centralExtPushDomainEquiv {K B A V : Type*} [Field K]
    [NonUnitalNonAssocRing B] [Module K B] [IsScalarTower K B B] [SMulCommClass K B B]
    [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    [AddCommGroup V] [Module K V]
    (φ : B ≃ₙₐ[K] A) (θ : twoCocycle K B V) :
    CentralExt θ ≃ₙₐ[K] CentralExt (pushCocycleEquivDomain φ θ) where
  toFun p := ⟨(φ p.val.1, p.val.2)⟩
  invFun q := ⟨(φ.symm q.val.1, q.val.2)⟩
  left_inv p := by ext <;> simp
  right_inv q := by ext <;> simp
  map_mul' p q := by
    ext
    · exact map_mul φ p.val.1 q.val.1
    · change (θ : B →ₗ[K] B →ₗ[K] V) p.val.1 q.val.1 =
        (θ : B →ₗ[K] B →ₗ[K] V) (φ.symm (φ p.val.1)) (φ.symm (φ q.val.1))
      simp
  map_add' p q := by ext <;> simp [map_add]
  map_smul' r p := by ext <;> simp [map_smul]

private def mapCocycleCodomain {K A V W : Type*} [Field K]
    [NonUnitalNonAssocRing A] [Module K A]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (ψ : V ≃ₗ[K] W) (θ : twoCocycle K A V) :
    twoCocycle K A W where
  val :=
    { toFun := fun x ↦
        { toFun := fun y ↦ ψ ((θ : A →ₗ[K] A →ₗ[K] V) x y)
          map_add' := fun _ _ ↦ by simp
          map_smul' := fun _ _ ↦ by simp }
      map_add' := fun _ _ ↦ by ext y; simp
      map_smul' := fun _ _ ↦ by ext y; simp }
  property x := by simp [twoCocycle_self θ x]

private def centralExtMapCodomainEquiv {K A V W : Type*} [Field K]
    [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (ψ : V ≃ₗ[K] W) (θ : twoCocycle K A V) :
    CentralExt θ ≃ₙₐ[K] CentralExt (mapCocycleCodomain ψ θ) where
  toFun p := ⟨(p.val.1, ψ p.val.2)⟩
  invFun q := ⟨(q.val.1, ψ.symm q.val.2)⟩
  left_inv p := by ext <;> simp
  right_inv q := by ext <;> simp
  map_mul' _ _ := rfl
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

private theorem hasAnnihilatorComponent_reduction
    {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A] [FiniteDimensional K A]
    [IsScalarTower K A A] [SMulCommClass K A A]
    (hanti : NonAssocAlg.IsAnticommutativeMul A)
    (hnil : NonAssocAlg.IsNilpotentAlg K A)
    (hnot_tort : ¬ NonAssocAlg.IsTortkaraAlg A)
    {n : ℕ} (hdim : Module.finrank K A = n)
    (hann_dim : Module.finrank K (annihilator K A) = n - 4)
    (hcomp : HasAnnihilatorComponent K A) :
    5 ≤ n ∧ ∃ (I : Submodule K A) (hI_mul : ∀ a ∈ I, ∀ b : A, a * b ∈ I ∧ b * a ∈ I),
      let : Mul I := ⟨fun x y ↦ ⟨x.1 * y.1, (hI_mul x.1 x.2 y.1).1⟩⟩
      let : NonUnitalNonAssocRing I :=
        { left_distrib := fun x y z ↦ Subtype.ext (left_distrib x.1 y.1 z.1)
          right_distrib := fun x y z ↦ Subtype.ext (right_distrib x.1 y.1 z.1)
          zero_mul := fun x ↦ Subtype.ext (zero_mul x.1)
          mul_zero := fun x ↦ Subtype.ext (mul_zero x.1) }
      let : IsScalarTower K I I := ⟨fun r x y ↦ Subtype.ext (smul_mul_assoc r x.1 y.1)⟩
      let : SMulCommClass K I I := ⟨fun r x y ↦ Subtype.ext (smul_comm r x.1 y.1)⟩
      NonAssocAlg.IsAnticommutativeMul I ∧
      NonAssocAlg.IsNilpotentAlg K I ∧
      ¬ NonAssocAlg.IsTortkaraAlg I ∧
      Module.finrank K I = n - 1 ∧
      Module.finrank K (annihilator K I) = (n - 1) - 4 ∧
      Nonempty (A ≃ₙₐ[K] CentralExt (splitCentralExtZero K I)) := by
  rw [hasAnnihilatorComponent_iff] at hcomp
  rcases hcomp with ⟨I, x₀, hx₀, hI, hx₀id, hcompl⟩
  let : Mul I := ⟨fun x y ↦ ⟨x.1 * y.1, (hI x.1 x.2 y.1).1⟩⟩
  let : NonUnitalNonAssocRing I :=
    { left_distrib := fun x y z ↦ Subtype.ext (left_distrib x.1 y.1 z.1)
      right_distrib := fun x y z ↦ Subtype.ext (right_distrib x.1 y.1 z.1)
      zero_mul := fun x ↦ Subtype.ext (zero_mul x.1)
      mul_zero := fun x ↦ Subtype.ext (mul_zero x.1) }
  let : IsScalarTower K I I := ⟨fun r x y ↦ Subtype.ext (smul_mul_assoc r x.1 y.1)⟩
  let : SMulCommClass K I I := ⟨fun r x y ↦ Subtype.ext (smul_comm r x.1 y.1)⟩
  have hantiI : NonAssocAlg.IsAnticommutativeMul I := fun x ↦ Subtype.ext (hanti x.1)
  have hx₀_mul_self : x₀ * x₀ = 0 := by
    have hmem : x₀ * x₀ ∈ Submodule.span K ({x₀} : Set A) :=
      (hx₀id x₀ (Submodule.subset_span (Set.mem_singleton x₀)) x₀).1
    rcases Submodule.mem_span_singleton.mp hmem with ⟨r, hr⟩
    by_cases hr0 : r = 0
    · rw [hr0, zero_smul] at hr; exact hr.symm
    · exfalso
      have hpow : ∀ k : ℕ, x₀ ∈ NonAssocAlg.lowerCentralSubmodule K A k := by
        intro k
        induction k with
        | zero => exact Submodule.mem_top
        | succ k ih =>
            rw [NonAssocAlg.lowerCentralSubmodule_succ]
            have hmul : (r⁻¹ • x₀) * x₀ = x₀ := by
              rw [smul_mul_assoc, ← hr, smul_smul, inv_mul_cancel₀ hr0, one_smul]
            rw [← hmul]
            exact Submodule.mem_sup_left
              (NonAssocAlg.mul_mem_mulSubmodule (Submodule.smul_mem _ r⁻¹ ih) Submodule.mem_top)
      obtain ⟨m, hm⟩ := hnil
      have hx₀_bot := hpow m
      rw [hm, Submodule.mem_bot] at hx₀_bot
      exact hx₀ hx₀_bot
  have hx₀_ann : x₀ ∈ annihilator K A := by
    rw [mem_annihilator_iff_of_anticommutative hanti]
    intro y
    have hy : y ∈ I ⊔ Submodule.span K ({x₀} : Set A) := by
      rw [hcompl.codisjoint.eq_top]; trivial
    rcases Submodule.mem_sup.mp hy with ⟨u, hu, v, hv, rfl⟩
    rcases Submodule.mem_span_singleton.mp hv with ⟨c, rfl⟩
    rw [mul_add, mul_smul_comm, hx₀_mul_self, smul_zero, add_zero]
    rw [← Submodule.mem_bot K, ← hcompl.disjoint.eq_bot, Submodule.mem_inf]
    exact ⟨(hI u hu x₀).2, (hx₀id x₀ (Submodule.subset_span (Set.mem_singleton x₀)) u).1⟩
  let qEquiv := Submodule.quotientEquivOfIsCompl I (Submodule.span K ({x₀} : Set A)) hcompl
  let spanEquiv : K ≃ₗ[K] Submodule.span K ({x₀} : Set A) :=
    LinearEquiv.toSpanNonzeroSingleton K A x₀ hx₀
  let splitEquiv : A ≃ₗ[K] (I × K) :=
    { toFun := fun a ↦
        let p := qEquiv (I.mkQ a)
        (⟨a - p.1, by
          rw [← Submodule.Quotient.mk_eq_zero I, Submodule.Quotient.mk_sub, sub_eq_zero]
          apply qEquiv.injective
          change qEquiv (I.mkQ a) = qEquiv (I.mkQ p.1)
          have hqp : qEquiv (I.mkQ p.1) = p := qEquiv.apply_symm_apply p
          exact hqp.symm⟩, spanEquiv.symm p)
      invFun := fun ic ↦ ic.1.1 + (spanEquiv ic.2).1
      left_inv := fun a ↦ by
        dsimp
        rw [spanEquiv.apply_symm_apply]
        exact sub_add_cancel a _
      right_inv := fun ⟨⟨y, hyI⟩, c⟩ ↦ by
        have hmk : I.mkQ (y + (spanEquiv c).1) = I.mkQ (spanEquiv c).1 := by
          rw [map_add, (Submodule.mkQ_apply I y), (Submodule.Quotient.mk_eq_zero I).mpr hyI,
            zero_add]
        have hq : qEquiv (I.mkQ (y + (spanEquiv c).1)) = spanEquiv c := by
          rw [hmk]; exact qEquiv.apply_symm_apply (spanEquiv c)
        ext
        · change y + (spanEquiv c).1 - (qEquiv (I.mkQ (y + (spanEquiv c).1))).1 = y
          rw [hq, add_sub_cancel_right]
        · change spanEquiv.symm (qEquiv (I.mkQ (y + (spanEquiv c).1))) = c
          rw [hq, spanEquiv.symm_apply_apply]
      map_add' := fun a b ↦ by
        ext
        · change a + b - (qEquiv (I.mkQ (a + b))).1 =
            (a - (qEquiv (I.mkQ a)).1) + (b - (qEquiv (I.mkQ b)).1)
          rw [map_add, map_add, Submodule.coe_add]
          abel
        · change spanEquiv.symm (qEquiv (I.mkQ (a + b))) =
            spanEquiv.symm (qEquiv (I.mkQ a)) + spanEquiv.symm (qEquiv (I.mkQ b))
          rw [map_add, map_add, map_add]
      map_smul' := fun r a ↦ by
        ext
        · change r • a - (qEquiv (I.mkQ (r • a))).1 = r • (a - (qEquiv (I.mkQ a)).1)
          rw [map_smul, map_smul, SetLike.val_smul, smul_sub]
        · change spanEquiv.symm (qEquiv (I.mkQ (r • a))) = r • spanEquiv.symm (qEquiv (I.mkQ a))
          rw [map_smul, map_smul, map_smul] }
  let algEquiv : A ≃ₙₐ[K] CentralExt (splitCentralExtZero K I) :=
    { toEquiv := splitEquiv.toEquiv.trans
        (LinearMap.ofBilinAlg (centralExtMul K I K (splitCentralExtZero K I))).symm.toEquiv
      map_mul' := fun a b ↦ by
        let ya : I := (splitEquiv a).1
        let ca : K := (splitEquiv a).2
        let yb : I := (splitEquiv b).1
        let cb : K := (splitEquiv b).2
        have ha : a = ya.1 + ca • x₀ := (splitEquiv.left_inv a).symm
        have hb : b = yb.1 + cb • x₀ := (splitEquiv.left_inv b).symm
        have hmul : a * b = ya.1 * yb.1 := by
          calc a * b = (ya.1 + ca • x₀) * (yb.1 + cb • x₀) := by conv_lhs => rw [ha, hb]
            _ = ya.1 * yb.1 + cb • (ya.1 * x₀) + ca • (x₀ * yb.1) + (ca * cb) • (x₀ * x₀) := by
                rw [add_mul, mul_add, mul_add, smul_mul_assoc, mul_smul_comm, smul_mul_assoc,
                  mul_smul_comm, smul_smul]; abel
            _ = ya.1 * yb.1 := by
                rw [(mem_annihilator_iff.mp hx₀_ann ya.1).2,
                  (mem_annihilator_iff.mp hx₀_ann yb.1).1, hx₀_mul_self,
                  smul_zero, smul_zero, smul_zero, add_zero, add_zero, add_zero]
        have hmulI : a * b = (ya * yb).1 := hmul
        have hres : splitEquiv (a * b) = (ya * yb, 0) := by
          apply splitEquiv.symm.injective
          rw [splitEquiv.symm_apply_apply]
          change a * b = (ya * yb).1 + (spanEquiv (0 : K)).1
          rw [map_zero, Submodule.coe_zero, add_zero, hmulI]
        apply LinearMap.BilinAlg.ext
        exact hres
      map_add' := fun a b ↦ LinearMap.BilinAlg.ext (splitEquiv.map_add a b)
      map_smul' := fun r a ↦ LinearMap.BilinAlg.ext (splitEquiv.map_smul r a) }
  have hfinI : FiniteDimensional K I := inferInstance
  have hdimI : Module.finrank K I + 1 = n := by
    have h := splitEquiv.finrank_eq
    rw [Module.finrank_prod, Module.finrank_self, hdim] at h
    exact h.symm
  have hann_ext : Module.finrank K (annihilator K (CentralExt (splitCentralExtZero K I))) =
      Module.finrank K (annihilator K I) + 1 := by
    rw [finrank_annihilator_centralExt]
    have hrad : cocycleRadical K I K (splitCentralExtZero K I) = ⊤ := by
      rw [eq_top_iff]; intro _ _ _; rfl
    rw [hrad, top_inf_eq, Module.finrank_self]
  have hann_eq : Module.finrank K (annihilator K A) =
      Module.finrank K (annihilator K (CentralExt (splitCentralExtZero K I))) :=
    finrank_annihilator_eq_of_equiv algEquiv
  have hn5 : 5 ≤ n := by omega
  have hnilI : NonAssocAlg.IsNilpotentAlg K I := by
    rw [← isNilpotentAlg_centralExt (splitCentralExtZero K I)]
    exact (NonAssocAlg.isNilpotentAlg_iff_of_equiv algEquiv).mp hnil
  have hnot_tortI : ¬ NonAssocAlg.IsTortkaraAlg I := by
    intro htortI
    apply hnot_tort
    rw [NonAssocAlg.isTortkaraAlg_iff_of_equiv algEquiv,
      isTortkaraAlg_centralExt_iff htortI (splitCentralExtZero K I)]
    intro _ _ _; rfl
  exact ⟨hn5, I, hI, hantiI, hnilI, hnot_tortI, by omega, by omega, ⟨algEquiv⟩⟩

private def classifiedAlgCastEquiv {K : Type*} [Field K] {n m : ℕ} (h : n = m)
    (i : Fin (classifiedAlgCount n)) (j : Fin (classifiedAlgCount m)) (hij : i.1 = j.1) :
    classifiedAlg K n i ≃ₙₐ[K] classifiedAlg K m j := by
  subst h; obtain rfl := Fin.ext hij; exact NonUnitalAlgEquiv.refl K _

/-- **Main Classification Theorem (Over Any Field `K`)**:
Let `A` be an `n`-dimensional nilpotent non-Tortkara anticommutative algebra with
`dim Ann(A) = n - 4` over a field `K`. Then `5 ≤ n`, and `A` is isomorphic
to `classifiedAlg K n i` for a unique index `i : Fin (classifiedAlgCount n)`. -/
theorem classification_nilpotent_nonTortkara_anticommutative
    (K : Type*) [Field K]
    (n : ℕ) (A : Type*) [NonUnitalNonAssocRing A] [Module K A] [FiniteDimensional K A]
    [IsScalarTower K A A] [SMulCommClass K A A]
    (hanti : NonAssocAlg.IsAnticommutativeMul A)
    (hnil : NonAssocAlg.IsNilpotentAlg K A)
    (hnot_tort : ¬ NonAssocAlg.IsTortkaraAlg A)
    (hdim : Module.finrank K A = n)
    (hann_dim : Module.finrank K (annihilator K A) = n - 4) :
    5 ≤ n ∧ ∃! i : Fin (classifiedAlgCount n), Nonempty (A ≃ₙₐ[K] classifiedAlg K n i) := by
  induction n using Nat.strong_induction_on generalizing A with
  | ind n ih =>
      by_cases hcomp : HasAnnihilatorComponent K A
      · obtain ⟨hn5, I, hI_mul, hantiI, hnilI, hnot_tortI, hdimI, hannI, ⟨e_split⟩⟩ :=
          hasAnnihilatorComponent_reduction hanti hnil hnot_tort hdim hann_dim hcomp
        let : Mul I := ⟨fun x y ↦ ⟨x.1 * y.1, (hI_mul x.1 x.2 y.1).1⟩⟩
        let : NonUnitalNonAssocRing I :=
          { left_distrib := fun x y z ↦ Subtype.ext (left_distrib x.1 y.1 z.1)
            right_distrib := fun x y z ↦ Subtype.ext (right_distrib x.1 y.1 z.1)
            zero_mul := fun x ↦ Subtype.ext (zero_mul x.1)
            mul_zero := fun x ↦ Subtype.ext (mul_zero x.1) }
        let : IsScalarTower K I I := ⟨fun r x y ↦ Subtype.ext (smul_mul_assoc r x.1 y.1)⟩
        let : SMulCommClass K I I := ⟨fun r x y ↦ Subtype.ext (smul_comm r x.1 y.1)⟩
        obtain ⟨_, i', ⟨eI⟩, _⟩ :=
          ih (n - 1) (by omega) I hantiI hnilI hnot_tortI hdimI hannI
        have hn_eq : (n - 1) + 1 = n := by omega
        have hi' : i'.1 < classifiedAlgCount n :=
          lt_of_lt_of_le i'.2 (hn_eq ▸ classifiedAlgCount_le_succ (n - 1))
        let i : Fin (classifiedAlgCount n) := ⟨i'.1, hi'⟩
        have heq_ext : CentralExt (splitCentralExtZero K I) ≃ₙₐ[K]
            CentralExt (splitCentralExtZero K (classifiedAlg K (n - 1) i')) :=
          (centralExtPushDomainEquiv eI (splitCentralExtZero K I)).trans
            (centralExtEquivOfSub (isAnticommutativeMul_classifiedAlg K (n - 1) i')
              (by change pushCocycleEquivDomain eI (0 : twoCocycle K I K) - 0 ∈ _;
                  have h0 : pushCocycleEquivDomain eI (0 : twoCocycle K I K) = 0 := by
                    ext _ _; rfl
                  rw [h0, sub_self]; exact Submodule.zero_mem _))
        have heq_succ : classifiedAlg K n i ≃ₙₐ[K]
            CentralExt (splitCentralExtZero K (classifiedAlg K (n - 1) i')) :=
          (classifiedAlgCastEquiv hn_eq.symm i (classifiedAlgLiftIndex i') rfl).trans
            (classifiedAlgSuccEquiv K (by omega : 5 ≤ n - 1) i')
        have e_final : A ≃ₙₐ[K] classifiedAlg K n i :=
          (e_split.trans heq_ext).trans heq_succ.symm
        refine ⟨hn5, i, ⟨e_final⟩, ?_⟩
        rintro j ⟨ej⟩
        by_contra hne
        exact classifiedAlg_not_equiv_of_ne K n hne ⟨ej.symm.trans e_final⟩
      · have hann_ne : annihilator K A ≠ ⊥ := by
          intro hbot
          have h0 : Module.finrank K (annihilator K A) = 0 := by rw [hbot, finrank_bot]
          have hn4 : n ≤ 4 := by omega
          have hdim4 : Module.finrank K A = 4 := by
            rcases lt_or_eq_of_le hn4 with hlt4 | rfl
            · exfalso; apply hnot_tort
              have hle3 : Module.finrank K A ≤ 3 := by omega
              rcases Nat.lt_or_eq_of_le hle3 with hlt3 | heq3
              · refine ⟨hanti, fun a b c ↦ ?_⟩
                have hL1_le : Module.finrank K (NonAssocAlg.lowerCentralSubmodule K A 1) ≤ 0 := by
                  rcases le_or_gt (Module.finrank K A) 1 with h1 | h2
                  · by_cases heq10 : NonAssocAlg.lowerCentralSubmodule K A 1 =
                        NonAssocAlg.lowerCentralSubmodule K A 0
                    · obtain ⟨m, hm⟩ := hnil
                      have hbot' : (⊤ : Submodule K A) = ⊥ :=
                        (NonAssocAlg.lowerCentralSubmodule_eq_of_eq_succ K A heq10 m
                          (Nat.zero_le m)).symm.trans hm
                      have hL1_bot : NonAssocAlg.lowerCentralSubmodule K A 1 = ⊥ := by
                        rw [heq10, NonAssocAlg.lowerCentralSubmodule_zero, hbot']
                      rw [hL1_bot, finrank_bot]
                    · have hlt10 : NonAssocAlg.lowerCentralSubmodule K A 1 <
                          NonAssocAlg.lowerCentralSubmodule K A 0 :=
                        lt_of_le_of_ne (NonAssocAlg.lowerCentralSubmodule_succ_le K A 0) heq10
                      have hfin_lt := Submodule.finrank_lt_finrank_of_lt hlt10
                      rw [NonAssocAlg.lowerCentralSubmodule_zero, finrank_top] at hfin_lt
                      omega
                  · have h := hanti.finrank_lowerCentralSubmodule_one_le hnil h2
                    omega
                have hL1_bot : NonAssocAlg.lowerCentralSubmodule K A 1 = ⊥ :=
                  Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hL1_le)
                have hzero : ∀ x y : A, x * y = 0 := by
                  rw [hanti.lowerCentralSubmodule_succ_eq_right 0,
                    NonAssocAlg.mulSubmodule_eq_bot_iff] at hL1_bot
                  exact fun x y ↦ hL1_bot x trivial y trivial
                simp [NonAssocAlg.algJacobian_apply, hzero]
              · have hL1_le : Module.finrank K (NonAssocAlg.lowerCentralSubmodule K A 1) ≤ 1 := by
                  have h := hanti.finrank_lowerCentralSubmodule_one_le hnil (by omega)
                  omega
                refine ⟨hanti, fun a b c ↦ ?_⟩
                have hmul_ann : ∀ x y : A, x * y ∈ annihilator K A := by
                  intro x y
                  rcases Nat.eq_zero_or_pos
                      (Module.finrank K (NonAssocAlg.lowerCentralSubmodule K A 1)) with h0' | hpos'
                  · have hL1_bot : NonAssocAlg.lowerCentralSubmodule K A 1 = ⊥ :=
                      Submodule.finrank_eq_zero.mp h0'
                    have hzero : ∀ u v : A, u * v = 0 := by
                      rw [hanti.lowerCentralSubmodule_succ_eq_right 0,
                        NonAssocAlg.mulSubmodule_eq_bot_iff] at hL1_bot
                      exact fun u v ↦ hL1_bot u trivial v trivial
                    rw [hzero x y]; exact Submodule.zero_mem _
                  · have h1' : Module.finrank K (NonAssocAlg.lowerCentralSubmodule K A 1) = 1 :=
                      by omega
                    have hL2_lt : NonAssocAlg.lowerCentralSubmodule K A 2 <
                        NonAssocAlg.lowerCentralSubmodule K A 1 := by
                      refine lt_of_le_of_ne (NonAssocAlg.lowerCentralSubmodule_succ_le K A 1)
                        fun heq ↦ ?_
                      obtain ⟨m, hm⟩ := hnil
                      have hbot' : NonAssocAlg.lowerCentralSubmodule K A 1 = ⊥ :=
                        (NonAssocAlg.lowerCentralSubmodule_eq_of_eq_succ K A heq (max 1 m)
                          (le_max_left 1 m)).symm.trans
                          (NonAssocAlg.lowerCentralSubmodule_eq_bot_of_le K A (le_max_right 1 m) hm)
                      rw [hbot', finrank_bot] at h1'; omega
                    have hL2_bot : NonAssocAlg.lowerCentralSubmodule K A 2 = ⊥ := by
                      apply Submodule.finrank_eq_zero.mp
                      have hlt1 := Submodule.finrank_lt_finrank_of_lt hL2_lt
                      omega
                    rw [mem_annihilator_iff_of_anticommutative hanti]
                    intro z
                    have hmemL1 : x * y ∈ NonAssocAlg.lowerCentralSubmodule K A 1 := by
                      rw [hanti.lowerCentralSubmodule_succ_eq_right 0]
                      exact NonAssocAlg.mul_mem_mulSubmodule Submodule.mem_top Submodule.mem_top
                    have hmemL2 : (x * y) * z ∈ NonAssocAlg.lowerCentralSubmodule K A 2 := by
                      rw [hanti.lowerCentralSubmodule_succ_eq_right 1]
                      exact NonAssocAlg.mul_mem_mulSubmodule hmemL1 Submodule.mem_top
                    rw [hL2_bot, Submodule.mem_bot] at hmemL2
                    exact hmemL2
                have hzero_mul : ∀ u v w : A, (u * v) * w = 0 := fun u v w ↦
                  mul_eq_zero_of_mem_annihilator (hmul_ann u v) w
                rw [NonAssocAlg.algJacobian_apply, hzero_mul a b (c * b), hzero_mul a b c,
                  hzero_mul b c a, hzero_mul c a b, add_zero, add_zero, zero_mul]
            · exact hdim
          rcases dimFour_nilpotent_anticommutative_classification K A hanti hnil hdim4 with
            he1 | he2 | he3
          · rcases he1 with ⟨e1⟩
            have : FiniteDimensional K (Alg4_1 K) :=
              (LinearMap.ofBilinAlg (alg4_1Mul K)).symm.finiteDimensional
            have h0' : Module.finrank K (annihilator K (Alg4_1 K)) = 0 := by
              rw [← finrank_annihilator_eq_of_equiv e1, h0]
            have hbot' : annihilator K (Alg4_1 K) = ⊥ := Submodule.finrank_eq_zero.mp h0'
            have hmem : (⟨Pi.single 0 1⟩ : Alg4_1 K) ∈ annihilator K (Alg4_1 K) := by
              rw [mem_annihilator_iff]; intro y; exact ⟨by ext k; simp, by ext k; simp⟩
            rw [hbot', Submodule.mem_bot] at hmem
            exact absurd (congrArg (fun u : Alg4_1 K ↦ u.val 0) hmem) one_ne_zero
          · rcases he2 with ⟨e2⟩
            have : FiniteDimensional K (Alg4_2 K) :=
              (LinearMap.ofBilinAlg (alg4_2Mul K)).symm.finiteDimensional
            have h0' : Module.finrank K (annihilator K (Alg4_2 K)) = 0 := by
              rw [← finrank_annihilator_eq_of_equiv e2, h0]
            have hbot' : annihilator K (Alg4_2 K) = ⊥ := Submodule.finrank_eq_zero.mp h0'
            have hmem : (⟨Pi.single 2 1⟩ : Alg4_2 K) ∈ annihilator K (Alg4_2 K) := by
              rw [mem_annihilator_iff]
              intro y
              refine ⟨by ext k; fin_cases k <;> simp, by ext k; fin_cases k <;> simp⟩
            rw [hbot', Submodule.mem_bot] at hmem
            exact absurd (congrArg (fun u : Alg4_2 K ↦ u.val 2) hmem) one_ne_zero
          · rcases he3 with ⟨e3⟩
            have : FiniteDimensional K (Alg4_3 K) :=
              (LinearMap.ofBilinAlg (alg4_3Mul K)).symm.finiteDimensional
            have h0' : Module.finrank K (annihilator K (Alg4_3 K)) = 0 := by
              rw [← finrank_annihilator_eq_of_equiv e3, h0]
            have hbot' : annihilator K (Alg4_3 K) = ⊥ := Submodule.finrank_eq_zero.mp h0'
            have hmem : (⟨Pi.single 3 1⟩ : Alg4_3 K) ∈ annihilator K (Alg4_3 K) := by
              rw [mem_annihilator_iff]
              intro y
              refine ⟨by ext k; fin_cases k <;> simp, by ext k; fin_cases k <;> simp⟩
            rw [hbot', Submodule.mem_bot] at hmem
            exact absurd (congrArg (fun u : Alg4_3 K ↦ u.val 3) hmem) one_ne_zero
        have hn5 : 5 ≤ n := by
          by_contra hlt5
          have hpos : 0 < Module.finrank K (annihilator K A) :=
            Nat.pos_of_ne_zero (mt Submodule.finrank_eq_zero.mp hann_ne)
          omega
        obtain ⟨θ, hrad_q, _, ⟨e_q⟩⟩ := exists_centralExt_of_annihilator_ne_bot hanti hann_ne
        let Q := QuotientAnn K A
        have hantiQ : NonAssocAlg.IsAnticommutativeMul Q :=
          isAnticommutativeMul_quotientAnn K A hanti
        have hnilQ : NonAssocAlg.IsNilpotentAlg K Q :=
          (isNilpotentAlg_centralExt θ).mp ((NonAssocAlg.isNilpotentAlg_iff_of_equiv e_q).mp hnil)
        have hdimQ : Module.finrank K Q = 4 := by
          have hq := Submodule.finrank_quotient_add_finrank (annihilator K A)
          have hq_eq : Module.finrank K Q = Module.finrank K (A ⧸ annihilator K A) :=
            (LinearMap.ofBilinAlg (quotientAnnMul K A)).finrank_eq
          rw [← hq_eq] at hq
          omega
        have hQ_alg4_3 : Nonempty (Q ≃ₙₐ[K] Alg4_3 K) := by
          rcases dimFour_nilpotent_anticommutative_classification K Q hantiQ hnilQ hdimQ with
            he1 | he2 | he3
          · rcases he1 with ⟨e1⟩
            exfalso; apply hnot_tort
            rw [NonAssocAlg.isTortkaraAlg_iff_of_equiv
              (e_q.trans (centralExtPushDomainEquiv e1 θ))]
            exact isTortkaraAlg_centralExt_alg4_1 K _ _
          · rcases he2 with ⟨e2⟩
            exfalso; apply hnot_tort
            rw [NonAssocAlg.isTortkaraAlg_iff_of_equiv
              (e_q.trans (centralExtPushDomainEquiv e2 θ))]
            exact isTortkaraAlg_centralExt_alg4_2 K _ _
          · exact he3
        rcases hQ_alg4_3 with ⟨eQ⟩
        let s := n - 4
        have hs_eq : s + 4 = n := by omega
        let ψV : ↥(annihilator K A) ≃ₗ[K] (Fin s → K) :=
          Module.finBasisOfFinrankEq K ↥(annihilator K A) hann_dim |>.equivFun
        let θ₀ : twoCocycle K (Alg4_3 K) (Fin s → K) :=
          mapCocycleCodomain ψV (pushCocycleEquivDomain eQ θ)
        let e₀ : A ≃ₙₐ[K] CentralExt θ₀ :=
          (e_q.trans (centralExtPushDomainEquiv eQ θ)).trans
            (centralExtMapCodomainEquiv ψV (pushCocycleEquivDomain eQ θ))
        have hnot_tort₀ : ¬ NonAssocAlg.IsTortkaraAlg (CentralExt θ₀) := by
          rwa [← NonAssocAlg.isTortkaraAlg_iff_of_equiv e₀]
        have hno_ann₀ : ¬ HasAnnihilatorComponent K (CentralExt θ₀) := by
          rwa [← hasAnnihilatorComponent_iff_of_equiv e₀]
        have hfin4 : FiniteDimensional K (Alg4_3 K) :=
          (LinearMap.ofBilinAlg (alg4_3Mul K)).symm.finiteDimensional
        have hrad₀ : cocycleRadical K (Alg4_3 K) (Fin s → K) θ₀ ⊓
            annihilator K (Alg4_3 K) = ⊥ := by
          apply Submodule.finrank_eq_zero.mp
          have h := finrank_annihilator_centralExt θ₀
          have hann₀ : Module.finrank K (annihilator K (CentralExt θ₀)) = s := by
            rw [← finrank_annihilator_eq_of_equiv e₀, hann_dim]
          rw [hann₀, Module.finrank_pi, Fintype.card_fin] at h
          omega
        let c : NonTortkaraNonAnnCompExtClass K (Alg4_3 K) s :=
          ⟨Quotient.mk _ ⟨θ₀, hrad₀, hno_ann₀⟩, by
            rw [isTortkaraExtClass_mk]
            exact hnot_tort₀⟩
        let idx : UOrbitIndex s :=
          orbit_U_equiv K s
            ((skjelbredSundNonTortkaraEquiv K (Alg4_3 K) s (isTortkaraAlg_alg4_3 K)).symm c)
        have hc_eq :
            skjelbredSundNonTortkaraEquiv K (Alg4_3 K) s (isTortkaraAlg_alg4_3 K)
              (Quotient.mk _ (repU K s idx)) = c := by
          have horb : (Quotient.mk _ (repU K s idx) :
              GrassmannianAutOrbit (isAnticommutativeMul_alg4_3 K) s
                (nonTortkaraAdmissibleGrassmannian K (Alg4_3 K) s
                  (isAnticommutativeMul_alg4_3 K))) =
              (skjelbredSundNonTortkaraEquiv K (Alg4_3 K) s (isTortkaraAlg_alg4_3 K)).symm c := by
            rw [← orbit_U_equiv_symm_apply, Equiv.symm_apply_apply]
          rw [horb, Equiv.apply_symm_apply]
        have hθ_equiv : Nonempty (CentralExt (repUCocycle K s idx) ≃ₙₐ[K] CentralExt θ₀) := by
          have hq_eq : (Quotient.mk _
              ⟨repUCocycle K s idx, repUCocycle_isAdmissibleCocycle K s idx⟩ :
              NonAnnCompExtClass K (Alg4_3 K) s) =
              Quotient.mk _ ⟨θ₀, hrad₀, hno_ann₀⟩ := by
            have hc1 : c.1 = Quotient.mk _ ⟨θ₀, hrad₀, hno_ann₀⟩ := rfl
            rw [← hc1, ← congrArg Subtype.val hc_eq, skjelbredSundNonTortkaraEquiv_coe_mk]
            exact (skjelbredSundEquiv_mk_eq _ _ _ _
              ⟨repUCocycle K s idx, repUCocycle_isAdmissibleCocycle K s idx⟩
              (repU_submodule_def K s idx)).symm
          exact (nonAnnCompExtClass_mk_eq_iff).mp hq_eq
        rcases hθ_equiv with ⟨e_rep⟩
        obtain ⟨i₀, e_cls⟩ := centralExt_repUCocycle_equiv_classifiedAlg K s idx
        let i : Fin (classifiedAlgCount n) := ⟨i₀.1, by rw [← hs_eq]; exact i₀.2⟩
        have e_cls' : CentralExt (repUCocycle K s idx) ≃ₙₐ[K] classifiedAlg K n i :=
          e_cls.trans (classifiedAlgCastEquiv hs_eq i₀ i rfl)
        have e_final : A ≃ₙₐ[K] classifiedAlg K n i :=
          (e₀.trans e_rep.symm).trans e_cls'
        refine ⟨hn5, i, ⟨e_final⟩, ?_⟩
        rintro j ⟨ej⟩
        by_contra hne
        exact classifiedAlg_not_equiv_of_ne K n hne ⟨ej.symm.trans e_final⟩

/-- **Theorem 1 (`arXiv:2203.03416`, Main Result)**:
Let `A` be an `n`-dimensional nilpotent non-Tortkara anticommutative algebra with
`dim Ann(A) = n - 4` over `ℂ`. Then `5 ≤ n`, and `A` is isomorphic to a unique classified
algebra `classifiedAlg ℂ n i` (`0 ≤ i.1 < classifiedAlgCount n`). -/
theorem theorem_1
    (n : ℕ) (A : Type*) [NonUnitalNonAssocRing A] [Module ℂ A] [FiniteDimensional ℂ A]
    [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
    (hanti : NonAssocAlg.IsAnticommutativeMul A)
    (hnil : NonAssocAlg.IsNilpotentAlg ℂ A)
    (hnot_tort : ¬ NonAssocAlg.IsTortkaraAlg A)
    (hdim : Module.finrank ℂ A = n)
    (hann_dim : Module.finrank ℂ (annihilator ℂ A) = n - 4) :
    5 ≤ n ∧ ∃! i : Fin (classifiedAlgCount n), Nonempty (A ≃ₙₐ[ℂ] classifiedAlg ℂ n i) :=
  classification_nilpotent_nonTortkara_anticommutative ℂ n A hanti hnil hnot_tort hdim hann_dim

/-- **Theorem 1 (Explicit Dimension-by-Dimension Breakdown, `arXiv:2203.03416` §1)**:
For any `n`-dimensional nilpotent non-Tortkara anticommutative complex algebra `A` with
`dim Ann(A) = n - 4`:
- if `n = 4`, no such algebra exists (`False`);
- if `n = 5`, `A ≃ₙₐ[ℂ] A_{5,1}`;
- if `n = 6`, `A` is isomorphic to one of the `5` algebras `A_{6,1}, …, A_{6,5}`;
- if `n = 7`, `A` is isomorphic to one of the `9` algebras `A_{7,1}, …, A_{7,9}`;
- if `n = 8`, `A` is isomorphic to one of the `10` algebras `A_{8,1}, …, A_{8,10}`;
- if `n ≥ 9`, `A` is isomorphic to one of the `10` algebras
  `A_{n,i} = A_{8,i} ⊕ ℂ e_9 ⊕ ⋯ ⊕ ℂ e_n` (`i = 1, …, 10`). -/
theorem theorem_1_cases
    (n : ℕ) (A : Type*) [NonUnitalNonAssocRing A] [Module ℂ A] [FiniteDimensional ℂ A]
    [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
    (hanti : NonAssocAlg.IsAnticommutativeMul A)
    (hnil : NonAssocAlg.IsNilpotentAlg ℂ A)
    (hnot_tort : ¬ NonAssocAlg.IsTortkaraAlg A)
    (hdim : Module.finrank ℂ A = n)
    (hann_dim : Module.finrank ℂ (annihilator ℂ A) = n - 4) :
    (n = 4 → False) ∧
    (n = 5 → Nonempty (A ≃ₙₐ[ℂ] classifiedAlg ℂ 5 ⟨0, by simp⟩)) ∧
    (n = 6 → ∃ i : Fin 5, Nonempty (A ≃ₙₐ[ℂ] classifiedAlg ℂ 6 ⟨i.1, by simp⟩)) ∧
    (n = 7 → ∃ i : Fin 9, Nonempty (A ≃ₙₐ[ℂ] classifiedAlg ℂ 7 ⟨i.1, by simp⟩)) ∧
    (n = 8 → ∃ i : Fin 10, Nonempty (A ≃ₙₐ[ℂ] classifiedAlg ℂ 8 ⟨i.1, by simp⟩)) ∧
    ((hn9 : 9 ≤ n) → ∃ i : Fin 10,
      Nonempty (A ≃ₙₐ[ℂ] classifiedAlg ℂ n ⟨i.1, by
        rw [classifiedAlgCount_of_eight_le (by omega)]; exact i.2⟩)) := by
  obtain ⟨hn5, i, ⟨hi⟩, _⟩ := theorem_1 n A hanti hnil hnot_tort hdim hann_dim
  refine ⟨fun hn4 ↦ by omega, fun hn5' ↦ ?_, fun hn6 ↦ ?_, fun hn7 ↦ ?_, fun hn8 ↦ ?_,
    fun hn9 ↦ ?_⟩
  · subst hn5'
    exact ⟨hi.trans (classifiedAlgCastEquiv rfl i ⟨0, by simp⟩
      (by have := i.2; simp at this; omega))⟩
  · subst hn6
    refine ⟨⟨i.1, by have := i.2; simp at this; omega⟩, ?_⟩
    exact ⟨hi.trans (classifiedAlgCastEquiv rfl i _ rfl)⟩
  · subst hn7
    refine ⟨⟨i.1, by have := i.2; simp at this; omega⟩, ?_⟩
    exact ⟨hi.trans (classifiedAlgCastEquiv rfl i _ rfl)⟩
  · subst hn8
    refine ⟨⟨i.1, by have := i.2; simp at this; omega⟩, ?_⟩
    exact ⟨hi.trans (classifiedAlgCastEquiv rfl i _ rfl)⟩
  · have hi10 : i.1 < 10 := lt_of_lt_of_le i.2 (classifiedAlgCount_le_ten n)
    refine ⟨⟨i.1, hi10⟩, ?_⟩
    exact ⟨hi.trans (classifiedAlgCastEquiv rfl i _ rfl)⟩

/-- Non-vacuity witness for `theorem_1`: `classifiedAlg ℂ 5 ⟨0, by simp⟩` (`A_{5,1}`) jointly
satisfies every hypothesis of `theorem_1` and `classification_nilpotent_nonTortkara_anticommutative`
for `n = 5`. -/
theorem theorem_1_nonvacuous :
    FiniteDimensional ℂ (classifiedAlg ℂ 5 ⟨0, by simp⟩) ∧
    NonAssocAlg.IsAnticommutativeMul (classifiedAlg ℂ 5 ⟨0, by simp⟩) ∧
    NonAssocAlg.IsNilpotentAlg ℂ (classifiedAlg ℂ 5 ⟨0, by simp⟩) ∧
    ¬ NonAssocAlg.IsTortkaraAlg (classifiedAlg ℂ 5 ⟨0, by simp⟩) ∧
    Module.finrank ℂ (classifiedAlg ℂ 5 ⟨0, by simp⟩) = 5 ∧
    Module.finrank ℂ (annihilator ℂ (classifiedAlg ℂ 5 ⟨0, by simp⟩)) = 5 - 4 := by
  refine ⟨(LinearMap.ofBilinAlg (classifiedAlgMul ℂ 5 ⟨0, by simp⟩)).symm.finiteDimensional,
    isAnticommutativeMul_classifiedAlg ℂ 5 ⟨0, by simp⟩,
    isNilpotentAlg_classifiedAlg ℂ 5 ⟨0, by simp⟩,
    not_isTortkaraAlg_classifiedAlg ℂ 5 ⟨0, by simp⟩,
    ?_, finrank_annihilator_classifiedAlg ℂ 5 ⟨0, by simp⟩⟩
  rw [(LinearMap.ofBilinAlg (classifiedAlgMul ℂ 5 ⟨0, by simp⟩)).finrank_eq,
    Module.finrank_pi, Fintype.card_fin]

end MainClassification

end Papers.arxiv_2203_03416
