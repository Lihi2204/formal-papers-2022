module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Albert Gevorgyan, "Towards the standard
   Majorana representations of 3-transposition groups", arXiv:2203.10801,
   https://arxiv.org/abs/2203.10801. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.FiniteSimpleGroup.FischerTransposition.Defs
public import Papers.arxiv_2203_10801.OrthogonalCharThree.Basic

/-!
# Projective Orthogonal $\mathbb{F}_3$ Bridges for Fischer Sporadic Groups

This module bridges `Group.ProjOrthGroupZMod3` from `PaperLib` with the local paper carriers
`projOrthGroupF3 (orthFormPlusF3 n) 1` and `projOrthGroupF3 (orthFormMinusF3 n) 1`.

## Main declarations

- `Papers.arxiv_2203_10801.stdOrthPlusZMod3_eq_orthFormPlusF3`
- `Papers.arxiv_2203_10801.stdOrthMinusZMod3_eq_orthFormMinusF3`
- `Papers.arxiv_2203_10801.transpositionMulEquiv_projOrthZMod3`
- `Papers.arxiv_2203_10801.transpositionMulEquiv_projOrthPlusZMod3`
- `Papers.arxiv_2203_10801.transpositionMulEquiv_projOrthMinusZMod3`
-/

public section

namespace Papers.arxiv_2203_10801

/-- Equality of standard `+`-type quadratic forms over `ZMod 3`. -/
theorem stdOrthPlusZMod3_eq_orthFormPlusF3 (n : ℕ) :
    Group.stdOrthPlusZMod3 n = orthFormPlusF3 n := by
  rw [Group.stdOrthPlusZMod3_def, orthFormPlusF3_def]

/-- Equality of standard `-`-type quadratic forms over `ZMod 3`. -/
theorem stdOrthMinusZMod3_eq_orthFormMinusF3 (n : ℕ) :
    Group.stdOrthMinusZMod3 n = orthFormMinusF3 n := by
  rw [Group.stdOrthMinusZMod3_def, orthFormMinusF3_def]

/-- Canonical 3-transposition isomorphism between `Group.ProjOrthGroupZMod3 Q π` and
`projOrthGroupF3 Q π` for any quadratic form `Q` over `ZMod 3`. -/
noncomputable def transpositionMulEquiv_projOrthZMod3 {V : Type*} [AddCommGroup V]
    [Module (ZMod 3) V] (Q : QuadraticForm (ZMod 3) V) (π : (ZMod 3)ˣ) :
    TranspositionMulEquiv (Group.ProjOrthGroupZMod3 Q π) (Group.projOrthReflectionSetZMod3 Q π)
      (projOrthGroupF3 Q π) (projOrthReflectionSetF3 Q π) := by
  have hgen_eq :
      Group.orthReflectionGenSetZMod3 Q π =
        {g : TauCeti.QuadraticMap.orthogonalGroup Q |
          ∃ (v : V) (hv : Q v = (π : ZMod 3)), g = orthReflectionF3 Q v hv} := by
    ext g
    rw [Group.mem_orthReflectionGenSetZMod3_iff]
    change _ ↔ ∃ (v : V) (hv : Q v = (π : ZMod 3)), g = orthReflectionF3 Q v hv
    refine ⟨fun ⟨v, hv, hx⟩ ↦ ⟨v, hv, Subtype.ext (LinearEquiv.ext fun x ↦
        (hx x).trans (orthReflectionF3_apply Q v hv x).symm)⟩,
      fun ⟨v, hv, hge⟩ ↦ ⟨v, hv, fun x ↦ by rw [hge]; exact orthReflectionF3_apply Q v hv x⟩⟩
  have hsub_eq : Group.orthReflectionSubgroupZMod3 Q π = orthReflectionGroupF3 Q π := by
    rw [Group.orthReflectionSubgroupZMod3_def, orthReflectionGroupF3_def, hgen_eq]
  let eSub : Group.orthReflectionSubgroupZMod3 Q π ≃* orthReflectionGroupF3 Q π :=
    MulEquiv.subgroupCongr hsub_eq
  have hcent_map :
      Subgroup.map eSub.toMonoidHom (Subgroup.center (Group.orthReflectionSubgroupZMod3 Q π)) =
        Subgroup.center (orthReflectionGroupF3 Q π) := by
    ext y
    simp only [Subgroup.mem_map, Subgroup.mem_center_iff, MulEquiv.coe_toMonoidHom]
    refine ⟨?_, fun hy ↦ ⟨eSub.symm y, fun z ↦ eSub.injective ?_, eSub.apply_symm_apply y⟩⟩
    · rintro ⟨x, hx, rfl⟩ z
      have hxz := hx (eSub.symm z)
      have := congrArg eSub hxz
      simpa [map_mul] using this
    · simpa [map_mul] using hy (eSub z)
  let eQuot : Group.ProjOrthGroupZMod3 Q π ≃* projOrthGroupF3 Q π :=
    QuotientGroup.congr
      (Subgroup.center (Group.orthReflectionSubgroupZMod3 Q π))
      (Subgroup.center (orthReflectionGroupF3 Q π)) eSub hcent_map
  have hiff : ∀ q, q ∈ Group.projOrthReflectionSetZMod3 Q π ↔
      eQuot q ∈ projOrthReflectionSetF3 Q π := by
    intro q
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    have heQuot_mk : eQuot (QuotientGroup.mk x) = QuotientGroup.mk (eSub x) := rfl
    rw [heQuot_mk, Group.projOrthReflectionSetZMod3_def, projOrthReflectionSetF3_def]
    refine ⟨?_, ?_⟩
    · rintro ⟨x', hx', hmk⟩
      refine ⟨eSub x', ?_, congrArg eQuot hmk⟩
      rw [mem_orthReflectionGenSetF3_iff]
      have hx_gen : (x' : TauCeti.QuadraticMap.orthogonalGroup Q) ∈
          {g | ∃ (v : V) (hv : Q v = (π : ZMod 3)), g = orthReflectionF3 Q v hv} :=
        hgen_eq ▸ hx'
      exact hx_gen
    · rintro ⟨y', hy', hmk⟩
      refine ⟨eSub.symm y', ?_, ?_⟩
      · rw [mem_orthReflectionGenSetF3_iff] at hy'
        change ((eSub.symm y' : Group.orthReflectionSubgroupZMod3 Q π) :
          TauCeti.QuadraticMap.orthogonalGroup Q) ∈ Group.orthReflectionGenSetZMod3 Q π
        rw [hgen_eq]; exact hy'
      · apply eQuot.injective
        change QuotientGroup.mk (eSub (eSub.symm y')) = eQuot (QuotientGroup.mk x)
        rw [eSub.apply_symm_apply, heQuot_mk]; exact hmk
  exact ⟨eQuot, Set.ext fun y ↦
    ⟨fun ⟨q, hq, hqy⟩ ↦ hqy ▸ (hiff q).mp hq,
     fun hy ↦ ⟨eQuot.symm y,
       (hiff (eQuot.symm y)).mpr (by rwa [eQuot.apply_symm_apply]),
       eQuot.apply_symm_apply y⟩⟩⟩

/-- Canonical `TranspositionMulEquiv` bridging `Group.ProjOrthGroupZMod3 (stdOrthPlusZMod3 n) 1`
and `projOrthGroupF3 (orthFormPlusF3 n) 1`. -/
noncomputable def transpositionMulEquiv_projOrthPlusZMod3 (n : ℕ) :
    TranspositionMulEquiv
      (Group.ProjOrthGroupZMod3 (Group.stdOrthPlusZMod3 n) 1)
      (Group.projOrthReflectionSetZMod3 (Group.stdOrthPlusZMod3 n) 1)
      (projOrthGroupF3 (orthFormPlusF3 n) 1)
      (projOrthReflectionSetF3 (orthFormPlusF3 n) 1) :=
  stdOrthPlusZMod3_eq_orthFormPlusF3 n ▸ transpositionMulEquiv_projOrthZMod3 (orthFormPlusF3 n) 1

/-- Canonical `TranspositionMulEquiv` bridging `Group.ProjOrthGroupZMod3 (stdOrthMinusZMod3 n) 1`
and `projOrthGroupF3 (orthFormMinusF3 n) 1`. -/
noncomputable def transpositionMulEquiv_projOrthMinusZMod3 (n : ℕ) :
    TranspositionMulEquiv
      (Group.ProjOrthGroupZMod3 (Group.stdOrthMinusZMod3 n) 1)
      (Group.projOrthReflectionSetZMod3 (Group.stdOrthMinusZMod3 n) 1)
      (projOrthGroupF3 (orthFormMinusF3 n) 1)
      (projOrthReflectionSetF3 (orthFormMinusF3 n) 1) :=
  stdOrthMinusZMod3_eq_orthFormMinusF3 n ▸
    transpositionMulEquiv_projOrthZMod3 (orthFormMinusF3 n) 1

end Papers.arxiv_2203_10801
