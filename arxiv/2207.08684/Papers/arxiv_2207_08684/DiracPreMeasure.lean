module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iosif Petrakis, Max Zeuner, "Pre-measure
   spaces and pre-integration spaces in predicative Bishop-Cheng measure theory",
   arXiv:2207.08684v4, https://arxiv.org/abs/2207.08684, DOI:
   https://doi.org/10.46298/lmcs-20(4:2)2024. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_08684.PreMeasure

import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Separation.Hausdorff

/-!
# Dirac Pre-Measure Spaces

This module formalizes Propositions 6.5 and 6.7 from Section 6 of Petrakis and Zeuner,
*Pre-measure spaces and pre-integration spaces in predicative Bishop-Cheng measure theory*: the
total Dirac pre-measure on complemented detachable subsets, the partial Dirac pre-measure on
strongly extensional Boolean partial function sets, and compiling counterexamples demonstrating
the two missing hypotheses in the source formulation of Proposition 6.7.

## Main declarations

- `Papers.arxiv_2207_08684.BishopMeasure.setoidHomBoolOr`,
  `Papers.arxiv_2207_08684.BishopMeasure.setoidHomBoolAnd`,
  `Papers.arxiv_2207_08684.BishopMeasure.setoidHomBoolDiff`,
  `Papers.arxiv_2207_08684.BishopMeasure.diracTotalPreMeasure`
- `Papers.arxiv_2207_08684.BishopMeasure.deltaComplFamily`,
  `Papers.arxiv_2207_08684.BishopMeasure.deltaComplFamily_isComplementedSet_iff`,
  `Papers.arxiv_2207_08684.BishopMeasure.deltaComplFamily_isComplementedSet`,
  `Papers.arxiv_2207_08684.BishopMeasure.diracPartialPreMeasure`
- `Papers.arxiv_2207_08684.BishopMeasure.dirac2_counterexample_not_isSet`,
  `Papers.arxiv_2207_08684.BishopMeasure.dirac2_counterexample_not_pms3`,
  `Papers.arxiv_2207_08684.BishopMeasure.diracPartialPreMeasure_nontrivial_partial`

## Source correspondence

`PetrakisZeuner.tex` (Section 6, lines 2021–2122):
- Proposition 6.5 (lines 2029–2080) and Remark 6.6 (lines 2083–2087): `setoidHomBoolOr`,
  `setoidHomBoolAnd`, `setoidHomBoolDiff`, `diracTotalPreMeasure`.
- Proposition 6.7 (lines 2108–2122): `deltaComplFamily`, `deltaComplFamily_isComplementedSet`,
  `diracPartialPreMeasure`, `dirac2_counterexample_not_isSet`, `dirac2_counterexample_not_pms3`.

## Formalization Notes

In Proposition 6.7 (`PetrakisZeuner.tex:2108-2122`), two hypotheses are omitted in the source:
1. `Λ` must be a *set* of partial functions (`PartialFunFamily.IsPartialFunSet`) so that
   `deltaComplFamily Λ` satisfies `ComplementedFamily.IsComplementedSet`
   (`dirac2_counterexample_not_isSet`);
2. there must exist an index evaluating to `true` at `x₀` so that `(PMS_3)` holds
   (`dirac2_counterexample_not_pms3`).
-/

public section

namespace Papers.arxiv_2207_08684.BishopMeasure

open scoped Papers.arxiv_2207_08684.BishopMeasure

universe uᵢ u v v₁ v₂

/-! ### 1. Dirac Pre-Measure on Detachable Subsets -/

section SetoidHomBoolOps
variable {X : Type u} [Setoid X]

/-- Pointwise Boolean disjunction on `SetoidHom X Bool`. -/
@[expose] def setoidHomBoolOr (f g : SetoidHom X Bool) : SetoidHom X Bool where
  toFun x := f x || g x
  map_equiv {x y} h := by
    have hf : f x = f y := (equiv_bool_iff _ _).mp (f.map_equiv h)
    have hg : g x = g y := (equiv_bool_iff _ _).mp (g.map_equiv h)
    rw [equiv_bool_iff, hf, hg]

/-- Evaluation of `setoidHomBoolOr`. -/
@[simp, grind =] lemma setoidHomBoolOr_apply (f g : SetoidHom X Bool) (x : X) :
    setoidHomBoolOr f g x = (f x || g x) := rfl

/-- Pointwise Boolean conjunction on `SetoidHom X Bool`. -/
@[expose] def setoidHomBoolAnd (f g : SetoidHom X Bool) : SetoidHom X Bool where
  toFun x := f x && g x
  map_equiv {x y} h := by
    have hf : f x = f y := (equiv_bool_iff _ _).mp (f.map_equiv h)
    have hg : g x = g y := (equiv_bool_iff _ _).mp (g.map_equiv h)
    rw [equiv_bool_iff, hf, hg]

/-- Evaluation of `setoidHomBoolAnd`. -/
@[simp, grind =] lemma setoidHomBoolAnd_apply (f g : SetoidHom X Bool) (x : X) :
    setoidHomBoolAnd f g x = (f x && g x) := rfl

/-- Pointwise Boolean difference on `SetoidHom X Bool`. -/
@[expose] def setoidHomBoolDiff (f g : SetoidHom X Bool) : SetoidHom X Bool where
  toFun x := f x && !(g x)
  map_equiv {x y} h := by
    have hf : f x = f y := (equiv_bool_iff _ _).mp (f.map_equiv h)
    have hg : g x = g y := (equiv_bool_iff _ _).mp (g.map_equiv h)
    rw [equiv_bool_iff, hf, hg]

/-- Evaluation of `setoidHomBoolDiff`. -/
@[simp, grind =] lemma setoidHomBoolDiff_apply (f g : SetoidHom X Bool) (x : X) :
    setoidHomBoolDiff f g x = (f x && !(g x)) := rfl

end SetoidHomBoolOps

section DiracTotal

private lemma exists_delta0Pos_iff {X : Type u} [Setoid X] (f : SetoidHom X Bool) (x : X) :
    (∃ a : (delta0Pos f).Carrier, (delta0Pos f).toFun a ≈ x) ↔ f x = true :=
  ⟨fun ⟨a, ha⟩ ↦ ((equiv_bool_iff _ _).mp (f.map_equiv ha)).symm.trans a.2,
   fun hx ↦ ⟨⟨x, hx⟩, Setoid.refl x⟩⟩

private lemma exists_delta0Neg_iff {X : Type u} [Setoid X] (f : SetoidHom X Bool) (x : X) :
    (∃ b : (delta0Neg f).Carrier, (delta0Neg f).toFun b ≈ x) ↔ f x = false :=
  ⟨fun ⟨b, hb⟩ ↦ ((equiv_bool_iff _ _).mp (f.map_equiv hb)).symm.trans b.2,
   fun hx ↦ ⟨⟨x, hx⟩, Setoid.refl x⟩⟩

private lemma detachableSubset_equiv_of_forall {X : Type u} [Setoid X]
    {A : @ComplementedSubset.{u, u} X _ (detachableInequality X)} {f : SetoidHom X Bool}
    (hpos : ∀ x : X, (∃ a : (@ComplementedSubset.pos X _ (detachableInequality X) A).Carrier,
      (@ComplementedSubset.pos X _ (detachableInequality X) A).toFun a ≈ x) ↔ f x = true)
    (hneg : ∀ x : X, (∃ b : (@ComplementedSubset.neg X _ (detachableInequality X) A).Carrier,
      (@ComplementedSubset.neg X _ (detachableInequality X) A).toFun b ≈ x) ↔ f x = false) :
    @ComplementedSubset.Equiv X _ (detachableInequality X) A (detachableSubset f) := by
  rw [@ComplementedSubset.equiv_iff_subsetEquiv X _ (detachableInequality X)]
  refine ⟨subsetEquiv_of_forall_iff fun x ↦ ?_, subsetEquiv_of_forall_iff fun x ↦ ?_⟩
  · rw [detachableSubset_pos, exists_delta0Pos_iff]; exact hpos x
  · rw [detachableSubset_neg, exists_delta0Neg_iff]; exact hneg x

private lemma iterBinOp_setoidHomBoolAnd_apply {X : Type u} [Setoid X]
    (α : ℕ → SetoidHom X Bool) (x : X) (m : ℕ) :
    iterBinOp setoidHomBoolAnd α m x = true ↔ ∀ k ≤ m, α k x = true := by
  induction m with
  | zero => simp only [iterBinOp_zero, Nat.le_zero, forall_eq]
  | succ m ih =>
    rw [iterBinOp_succ, setoidHomBoolAnd_apply, Bool.and_eq_true, ih]
    exact ⟨fun ⟨hm, hm1⟩ k hk ↦ (Nat.le_succ_iff.mp hk).elim (hm k) (· ▸ hm1),
      fun h ↦ ⟨fun k hk ↦ h k (Nat.le_succ_of_le hk), h (m + 1) (Nat.le_refl _)⟩⟩

/-- The Dirac pre-measure space `(X, SetoidHom X Bool, μ_{x₀})` on complemented detachable
subsets of `(X, =_X, ≠_X)` concentrated at `x₀ : X`. -/
@[expose] def diracTotalPreMeasure (X : Type u) [Setoid X] (x₀ : X) :
    @PreMeasureSpace.{u, u, u} X (SetoidHom X Bool) _
      (detachableInequality X) (eqSetoid (SetoidHom X Bool)) ⟨x₀⟩ :=
  @PreMeasureSpace.mk X (SetoidHom X Bool) _
    (detachableInequality X) (eqSetoid (SetoidHom X Bool)) ⟨x₀⟩
    (detachableComplementedFamily X)
    (detachableComplementedFamily_isComplementedSet X)
    setoidHomBoolOr
    setoidHomBoolAnd
    setoidHomBoolDiff
    (fun f ↦ if f x₀ = true then 1 else 0)
    (fun h ↦ by rw [(eqSetoid_r _ _).mp h])
    (fun f ↦ by split_ifs <;> norm_num)
    (fun f g ↦ by
      refine detachableSubset_equiv_of_forall (fun x ↦ ?_) (fun x ↦ ?_)
      · simp only [detachableComplementedFamily_complSubset,
          @cOr_pos X _ (detachableInequality X), detachableSubset_pos, detachableSubset_neg,
          exists_union_equiv_iff, exists_inter_equiv_iff, exists_delta0Pos_iff,
          exists_delta0Neg_iff, setoidHomBoolOr_apply]
        cases f x <;> cases g x <;> simp
      · simp only [detachableComplementedFamily_complSubset,
          @cOr_neg X _ (detachableInequality X), detachableSubset_neg,
          exists_inter_equiv_iff, exists_delta0Neg_iff, setoidHomBoolOr_apply]
        cases f x <;> cases g x <;> simp)
    (fun f g ↦ by
      refine detachableSubset_equiv_of_forall (fun x ↦ ?_) (fun x ↦ ?_)
      · simp only [detachableComplementedFamily_complSubset,
          @cAnd_pos X _ (detachableInequality X), detachableSubset_pos,
          exists_inter_equiv_iff, exists_delta0Pos_iff, setoidHomBoolAnd_apply]
        cases f x <;> cases g x <;> simp
      · simp only [detachableComplementedFamily_complSubset,
          @cAnd_neg X _ (detachableInequality X), detachableSubset_pos, detachableSubset_neg,
          exists_union_equiv_iff, exists_inter_equiv_iff, exists_delta0Pos_iff,
          exists_delta0Neg_iff, setoidHomBoolAnd_apply]
        cases f x <;> cases g x <;> simp)
    (fun f g ↦ by
      refine detachableSubset_equiv_of_forall (fun x ↦ ?_) (fun x ↦ ?_)
      · simp only [detachableComplementedFamily_complSubset,
          @cDiff_pos X _ (detachableInequality X), detachableSubset_pos, detachableSubset_neg,
          exists_inter_equiv_iff, exists_delta0Pos_iff, exists_delta0Neg_iff,
          setoidHomBoolDiff_apply]
        cases f x <;> cases g x <;> simp
      · simp only [detachableComplementedFamily_complSubset,
          @cDiff_neg X _ (detachableInequality X), detachableSubset_pos, detachableSubset_neg,
          exists_union_equiv_iff, exists_inter_equiv_iff, exists_delta0Pos_iff,
          exists_delta0Neg_iff, setoidHomBoolDiff_apply]
        cases f x <;> cases g x <;> simp)
    (fun f g ↦ by
      simp only [setoidHomBoolOr_apply, setoidHomBoolAnd_apply]
      by_cases hf0 : f x₀ = true <;> by_cases hg0 : g x₀ = true <;> simp [hf0, hg0])
    (fun f A g hk ↦ by
      set B := @ComplementedFamily.complSubset PUnit X (eqSetoid PUnit) _
        (detachableInequality X) A PUnit.unit
      have hgx_true : ∀ x : X, g x = true →
          f x = true ∧
            ∃ a : (@ComplementedSubset.pos X _ (detachableInequality X) B).Carrier,
              (@ComplementedSubset.pos X _ (detachableInequality X) B).toFun a ≈ x := by
        intro x hgx
        have hx : ∃ p : (@ComplementedSubset.pos X _ (detachableInequality X)
              (@cAnd X _ (detachableInequality X) (detachableSubset f) B)).Carrier,
            (@ComplementedSubset.pos X _ (detachableInequality X)
              (@cAnd X _ (detachableInequality X) (detachableSubset f) B)).toFun p ≈ x := by
          obtain ⟨e⟩ := hk.2.1
          obtain ⟨a, ha⟩ := (exists_delta0Pos_iff g x).mpr hgx
          exact ⟨e a, Setoid.trans (e.comm a) ha⟩
        rw [@cAnd_pos X _ (detachableInequality X), exists_inter_equiv_iff,
          detachableSubset_pos, exists_delta0Pos_iff] at hx
        exact hx
      have hgx_false : ∀ x : X, g x = false →
          (f x = true ∧
            ∃ b : (@ComplementedSubset.neg X _ (detachableInequality X) B).Carrier,
              (@ComplementedSubset.neg X _ (detachableInequality X) B).toFun b ≈ x) ∨
          (f x = false ∧
            ((∃ a : (@ComplementedSubset.pos X _ (detachableInequality X) B).Carrier,
                (@ComplementedSubset.pos X _ (detachableInequality X) B).toFun a ≈ x) ∨
             (∃ b : (@ComplementedSubset.neg X _ (detachableInequality X) B).Carrier,
                (@ComplementedSubset.neg X _ (detachableInequality X) B).toFun b ≈ x))) := by
        intro x hgx
        have hx : ∃ q : (@ComplementedSubset.neg X _ (detachableInequality X)
              (@cAnd X _ (detachableInequality X) (detachableSubset f) B)).Carrier,
            (@ComplementedSubset.neg X _ (detachableInequality X)
              (@cAnd X _ (detachableInequality X) (detachableSubset f) B)).toFun q ≈ x := by
          obtain ⟨e⟩ := hk.1.2
          obtain ⟨b, hb⟩ := (exists_delta0Neg_iff g x).mpr hgx
          exact ⟨e b, Setoid.trans (e.comm b) hb⟩
        rw [@cAnd_neg X _ (detachableInequality X), exists_union_equiv_iff,
          exists_union_equiv_iff, exists_inter_equiv_iff, exists_inter_equiv_iff,
          exists_inter_equiv_iff, detachableSubset_pos, detachableSubset_neg,
          exists_delta0Pos_iff, exists_delta0Neg_iff] at hx
        rcases hx with (⟨hf, hb⟩ | ⟨hf, ha⟩) | ⟨hf, hb⟩
        · exact Or.inl ⟨hf, hb⟩
        · exact Or.inr ⟨hf, Or.inl ha⟩
        · exact Or.inr ⟨hf, Or.inr hb⟩
      have hB_not : ∀ x : X,
          ¬ ((∃ a : (@ComplementedSubset.pos X _ (detachableInequality X) B).Carrier,
                (@ComplementedSubset.pos X _ (detachableInequality X) B).toFun a ≈ x) ∧
             (∃ b : (@ComplementedSubset.neg X _ (detachableInequality X) B).Carrier,
                (@ComplementedSubset.neg X _ (detachableInequality X) B).toFun b ≈ x)) := by
        intro x ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
        exact @not_equiv_of_neq X _ (detachableInequality X) _ _
          (@ComplementedSubset.apart X _ (detachableInequality X) B a b)
          (Setoid.trans ha (Setoid.symm hb))
      refine ⟨detachableSubset_equiv_of_forall (fun x ↦ ?_) (fun x ↦ ?_), ?_⟩
      · simp only [detachableComplementedFamily_complSubset,
          @cDiff_pos X _ (detachableInequality X), exists_inter_equiv_iff,
          detachableSubset_pos, exists_delta0Pos_iff, setoidHomBoolDiff_apply]
        constructor
        · rintro ⟨hf, hb⟩
          cases hgx : g x
          · simp [hf]
          · exact False.elim (hB_not x ⟨(hgx_true x hgx).2, hb⟩)
        · intro hfg
          obtain ⟨hf, hg⟩ := Bool.and_eq_true_iff.mp hfg
          have hg' : g x = false := Bool.eq_false_of_not_eq_true (by simpa using hg)
          rcases hgx_false x hg' with ⟨_, hb⟩ | ⟨hf0, _⟩
          · exact ⟨hf, hb⟩
          · exact False.elim (Bool.noConfusion (hf.symm.trans hf0))
      · simp only [detachableComplementedFamily_complSubset,
          @cDiff_neg X _ (detachableInequality X), exists_union_equiv_iff,
          exists_inter_equiv_iff, detachableSubset_pos, detachableSubset_neg,
          exists_delta0Pos_iff, exists_delta0Neg_iff, setoidHomBoolDiff_apply]
        constructor
        · rintro ((⟨hf, ha⟩ | ⟨hf, _⟩) | ⟨hf, _⟩)
          · have hx' : ∃ p : (@ComplementedSubset.pos X _ (detachableInequality X)
                  (@cAnd X _ (detachableInequality X) (detachableSubset f) B)).Carrier,
                (@ComplementedSubset.pos X _ (detachableInequality X)
                  (@cAnd X _ (detachableInequality X) (detachableSubset f) B)).toFun p ≈ x := by
              rw [@cAnd_pos X _ (detachableInequality X), exists_inter_equiv_iff,
                detachableSubset_pos, exists_delta0Pos_iff]
              exact ⟨hf, ha⟩
            obtain ⟨e⟩ := hk.1.1
            rcases hx' with ⟨p, hp⟩
            have hg := (exists_delta0Pos_iff g x).mp ⟨e p, Setoid.trans (e.comm p) hp⟩
            simp [hf, hg]
          · simp [hf]
          · simp [hf]
        · intro hfg
          cases hfx : f x
          · cases hgx : g x
            · rcases hgx_false x hgx with ⟨hf1, _⟩ | ⟨_, ha | hb⟩
              · exact False.elim (Bool.noConfusion (hfx.symm.trans hf1))
              · exact Or.inr ⟨rfl, ha⟩
              · exact Or.inl (Or.inr ⟨rfl, hb⟩)
            · exact False.elim (Bool.noConfusion (hfx.symm.trans (hgx_true x hgx).1))
          · simp only [hfx, Bool.true_and, Bool.not_eq_false'] at hfg
            exact Or.inl (Or.inl ⟨rfl, (hgx_true x hfg).2⟩)
      · cases hgx0 : g x₀
        · cases hfx0 : f x₀ <;> simp [setoidHomBoolDiff_apply, hfx0, hgx0]
        · have hfx0 := (hgx_true x₀ hgx0).1
          simp [setoidHomBoolDiff_apply, hfx0, hgx0])
    ⟨⟨fun _ ↦ true, fun _ ↦ rfl⟩, by norm_num⟩
    (fun α l hl hlpos ↦ by
      have hall : ∀ n : ℕ, α n x₀ = true := by
        intro n; by_contra hfalse
        have hn : α n x₀ = false := Bool.eq_false_iff.mpr hfalse
        have hzero : ∀ m ≥ n,
            (if iterBinOp setoidHomBoolAnd α m x₀ = true then (1 : ℝ) else 0) = 0 := by
          intro m hm
          have hnot : ¬ iterBinOp setoidHomBoolAnd α m x₀ = true := by
            rw [iterBinOp_setoidHomBoolAnd_apply]
            exact fun hall' ↦ Bool.noConfusion (hn.symm.trans (hall' n hm))
          simp [Bool.eq_false_iff.mpr hnot]
        have hz := tendsto_const_nhds.congr'
          (Filter.eventually_atTop.mpr ⟨n, fun m hm ↦ (hzero m hm).symm⟩)
        have hl0 : l = 0 := tendsto_nhds_unique hl hz
        linarith
      exact ⟨x₀, fun n ↦ ⟨⟨x₀, hall n⟩, Setoid.refl x₀⟩⟩)

/-- Underlying complemented family of `diracTotalPreMeasure X x₀`. -/
@[simp] lemma diracTotalPreMeasure_family (X : Type u) [Setoid X] (x₀ : X) :
    @PreMeasureSpace.family X (SetoidHom X Bool) _
      (detachableInequality X) (eqSetoid (SetoidHom X Bool)) ⟨x₀⟩
      (diracTotalPreMeasure X x₀) = detachableComplementedFamily X := rfl

/-- Measure function of `diracTotalPreMeasure X x₀`. -/
@[simp] lemma diracTotalPreMeasure_mu (X : Type u) [Setoid X] (x₀ : X)
    (f : SetoidHom X Bool) :
    @PreMeasureSpace.mu X (SetoidHom X Bool) _
      (detachableInequality X) (eqSetoid (SetoidHom X Bool)) ⟨x₀⟩
      (diracTotalPreMeasure X x₀) f = if f x₀ = true then 1 else 0 := rfl

/-- Disjunction operation of `diracTotalPreMeasure X x₀`. -/
@[simp] lemma diracTotalPreMeasure_orOp (X : Type u) [Setoid X] (x₀ : X) :
    @PreMeasureSpace.orOp X (SetoidHom X Bool) _
      (detachableInequality X) (eqSetoid (SetoidHom X Bool)) ⟨x₀⟩
      (diracTotalPreMeasure X x₀) = setoidHomBoolOr := rfl

/-- Conjunction operation of `diracTotalPreMeasure X x₀`. -/
@[simp] lemma diracTotalPreMeasure_andOp (X : Type u) [Setoid X] (x₀ : X) :
    @PreMeasureSpace.andOp X (SetoidHom X Bool) _
      (detachableInequality X) (eqSetoid (SetoidHom X Bool)) ⟨x₀⟩
      (diracTotalPreMeasure X x₀) = setoidHomBoolAnd := rfl

/-- Difference operation of `diracTotalPreMeasure X x₀`. -/
@[simp] lemma diracTotalPreMeasure_diffOp (X : Type u) [Setoid X] (x₀ : X) :
    @PreMeasureSpace.diffOp X (SetoidHom X Bool) _
      (detachableInequality X) (eqSetoid (SetoidHom X Bool)) ⟨x₀⟩
      (diracTotalPreMeasure X x₀) = setoidHomBoolDiff := rfl

end DiracTotal

/-! ### 2. Dirac Pre-Measure on Partial Function Families and Source Discrepancies -/

section DiracPartial

/-- The `ComplementedFamily` `i ↦ δ(f_i)` induced by a strongly extensional `Bool`-valued
`PartialFunFamily`. -/
@[expose] def deltaComplFamily {I : Type uᵢ} {X : Type u} [Setoid I] [Setoid X] [Inequality X]
    (Λ : PartialFunFamily.{uᵢ, u, v, 0} I X Bool) [Λ.IsStronglyExtensional] :
    ComplementedFamily.{uᵢ, u, v} I X where
  posFamily := {
    subset := fun i ↦ deltaPos (Λ.partialFun i)
    trans := fun hij ↦ {
      toFun := fun a ↦ ⟨Λ.domFamily.trans hij a.1, ((Λ.apply_trans hij a.1).trans a.2)⟩
      comm := fun a ↦ (Λ.domFamily.trans hij).comm a.1
    }
    trans_refl := fun _ a ↦ (Λ.domFamily.trans (Setoid.refl _)).comm a.1
  }
  negFamily := {
    subset := fun i ↦ deltaNeg (Λ.partialFun i)
    trans := fun hij ↦ {
      toFun := fun b ↦ ⟨Λ.domFamily.trans hij b.1, ((Λ.apply_trans hij b.1).trans b.2)⟩
      comm := fun b ↦ (Λ.domFamily.trans hij).comm b.1
    }
    trans_refl := fun _ b ↦ (Λ.domFamily.trans (Setoid.refl _)).comm b.1
  }
  apart' := fun i ↦ delta_apart (Λ.toSEPartialFun i)

/-- Component evaluation of `deltaComplFamily Λ`. -/
@[simp] lemma deltaComplFamily_complSubset {I : Type uᵢ} {X : Type u} [Setoid I] [Setoid X]
    [Inequality X] (Λ : PartialFunFamily.{uᵢ, u, v, 0} I X Bool) [Λ.IsStronglyExtensional]
    (i : I) :
    (deltaComplFamily Λ).complSubset i = delta (Λ.toSEPartialFun i) := rfl

/-- Positive subset evaluation of `deltaComplFamily Λ`. -/
@[simp] lemma deltaComplFamily_posFamily_subset {I : Type uᵢ} {X : Type u} [Setoid I] [Setoid X]
    [Inequality X] (Λ : PartialFunFamily.{uᵢ, u, v, 0} I X Bool) [Λ.IsStronglyExtensional]
    (i : I) :
    (deltaComplFamily Λ).posFamily.subset i = deltaPos (Λ.partialFun i) := rfl

/-- Negative subset evaluation of `deltaComplFamily Λ`. -/
@[simp] lemma deltaComplFamily_negFamily_subset {I : Type uᵢ} {X : Type u} [Setoid I] [Setoid X]
    [Inequality X] (Λ : PartialFunFamily.{uᵢ, u, v, 0} I X Bool) [Λ.IsStronglyExtensional]
    (i : I) :
    (deltaComplFamily Λ).negFamily.subset i = deltaNeg (Λ.partialFun i) := rfl

/-- `deltaComplFamily Λ` is a set of complemented subsets iff `Λ` is a set of partial functions. -/
theorem deltaComplFamily_isComplementedSet_iff {I : Type uᵢ} {X : Type u} [Setoid I] [Setoid X]
    [Inequality X] (Λ : PartialFunFamily.{uᵢ, u, v, 0} I X Bool) [Λ.IsStronglyExtensional] :
    (deltaComplFamily Λ).IsComplementedSet ↔ Λ.IsPartialFunSet := by
  rw [ComplementedFamily.isComplementedSet_iff, PartialFunFamily.isPartialFunSet_iff]
  constructor
  · intro h i j hpf
    exact h (delta_congr (f := Λ.toSEPartialFun i) (g := Λ.toSEPartialFun j) hpf)
  · intro h i j hc
    refine h (PartialFun.equiv_trans (PartialFun.equiv_symm (charFun_delta (Λ.toSEPartialFun i)))
      (PartialFun.equiv_trans (charFun_congr hc) (charFun_delta (Λ.toSEPartialFun j))))

/-- When `Λ` is a set of strongly extensional `Bool`-valued partial functions,
`deltaComplFamily Λ` is a set of complemented subsets. -/
theorem deltaComplFamily_isComplementedSet {I : Type uᵢ} {X : Type u} [Setoid I] [Setoid X]
    [Inequality X] (Λ : PartialFunFamily.{uᵢ, u, v, 0} I X Bool) [Λ.IsStronglyExtensional]
    [Λ.IsPartialFunSet] :
    (deltaComplFamily Λ).IsComplementedSet :=
  (deltaComplFamily_isComplementedSet_iff Λ).mpr inferInstance

private lemma partialFun_eval_unique {I : Type uᵢ} {X : Type u} [Setoid I] [Setoid X]
    (Λ : PartialFunFamily.{uᵢ, u, v, 0} I X Bool) {i : I} {x₀ : X}
    {a b : (Λ.domFamily.subset i).Carrier}
    (ha : (Λ.domFamily.subset i).toFun a ≈ x₀)
    (hb : (Λ.domFamily.subset i).toFun b ≈ x₀) :
    Λ.apply i a = Λ.apply i b :=
  Λ.apply_map_equiv i ((Λ.domFamily.subset i).inj_of_equiv (Setoid.trans ha (Setoid.symm hb)))

private lemma partialFun_eval_inter {I : Type uᵢ} {X : Type u} [Setoid I] [Setoid X]
    (Λ : PartialFunFamily.{uᵢ, u, v, 0} I X Bool)
    {i j k : I} (op : Bool → Bool → Bool)
    (g : PartialFun.{u, v, 0} X Bool)
    (hdom_sub : SubsetEmbedding g.dom ((Λ.partialFun i).dom.inter (Λ.partialFun j).dom))
    (hk : PartialFun.Equiv (Λ.partialFun k) g)
    {x₀ : X} {ai : (Λ.domFamily.subset i).Carrier}
    {aj : (Λ.domFamily.subset j).Carrier} {ak : (Λ.domFamily.subset k).Carrier}
    (hai : (Λ.domFamily.subset i).toFun ai ≈ x₀)
    (haj : (Λ.domFamily.subset j).toFun aj ≈ x₀)
    (hak : (Λ.domFamily.subset k).toFun ak ≈ x₀)
    (hop : ∀ p : g.dom.Carrier,
      g.toFun p =
        op ((Λ.partialFun i).toFun (hdom_sub p).1.1)
           ((Λ.partialFun j).toFun (hdom_sub p).1.2)) :
    Λ.apply k ak = op (Λ.apply i ai) (Λ.apply j aj) := by
  obtain ⟨φ⟩ := hk.1
  have h1 := φ.comm ak
  have hdom := φ.emb.comm ak
  let q : ((Λ.partialFun i).dom.inter (Λ.partialFun j).dom).Carrier := hdom_sub (φ.emb ak)
  have h1' : Λ.apply k ak = g.toFun (φ.emb ak) := ((equiv_bool_iff _ _).mp h1).symm
  have hdom' : (Λ.domFamily.subset i).toFun q.1.1 ≈ (Λ.domFamily.subset k).toFun ak := by
    have h0 : ((Λ.partialFun i).dom.inter (Λ.partialFun j).dom).toFun q ≈
        (Λ.partialFun k).dom.toFun ak :=
      Setoid.trans (hdom_sub.comm (φ.emb ak)) hdom
    rw [BishopSubset.inter_toFun] at h0
    exact h0
  have ha1 : q.1.1 ≈ ai :=
    (Λ.domFamily.subset i).inj_of_equiv (Setoid.trans hdom' (Setoid.trans hak (Setoid.symm hai)))
  have hq2 : (Λ.domFamily.subset j).toFun q.1.2 ≈ (Λ.domFamily.subset i).toFun q.1.1 :=
    Setoid.symm q.2
  have ha2 : q.1.2 ≈ aj :=
    (Λ.domFamily.subset j).inj_of_equiv
      (Setoid.trans hq2 (Setoid.trans hdom' (Setoid.trans hak (Setoid.symm haj))))
  calc
    Λ.apply k ak = g.toFun (φ.emb ak) := h1'
    _ = op ((Λ.partialFun i).toFun q.1.1) ((Λ.partialFun j).toFun q.1.2) := hop (φ.emb ak)
    _ = op (Λ.apply i ai) (Λ.apply j aj) := by
      have hli : (Λ.partialFun i).toFun q.1.1 = Λ.apply i q.1.1 := rfl
      have hlj : (Λ.partialFun j).toFun q.1.2 = Λ.apply j q.1.2 := rfl
      rw [hli, hlj, Λ.apply_map_equiv i ha1, Λ.apply_map_equiv j ha2]

/-- Repaired Proposition 6.7: a strongly extensional set of `Bool`-valued partial functions
closed under `pOr`, `pAnd`, `pDiff`, the `B`-complemented difference condition, with a common
domain point `x₀` where at least one function takes value `true`, induces a `PreMeasureSpace`
via the Dirac measure concentrated at `x₀`. -/
@[expose] noncomputable def diracPartialPreMeasure {X : Type u} {I : Type uᵢ}
    [Setoid X] [Inequality X] [Setoid I]
    (Λ : PartialFunFamily.{uᵢ, u, v, 0} I X Bool)
    [Λ.IsStronglyExtensional] [Λ.IsPartialFunSet]
    (orOp andOp diffOp : I → I → I)
    (hor : ∀ i j : I,
      PartialFun.Equiv (Λ.partialFun (orOp i j)) (pOr (Λ.partialFun i) (Λ.partialFun j)))
    (hand : ∀ i j : I,
      PartialFun.Equiv (Λ.partialFun (andOp i j)) (pAnd (Λ.partialFun i) (Λ.partialFun j)))
    (hdiff : ∀ i j : I,
      PartialFun.Equiv (Λ.partialFun (diffOp i j)) (pDiff (Λ.partialFun i) (Λ.partialFun j)))
    (hB : ∀ (i k : I) (B : ComplementedSubset.{u, v} X),
      (cAnd (delta (Λ.toSEPartialFun i)) B).Equiv (delta (Λ.toSEPartialFun k)) →
      (cDiff (delta (Λ.toSEPartialFun i)) B).Equiv (delta (Λ.toSEPartialFun (diffOp i k))))
    (x₀ : X)
    (hx₀ : ∀ i : I, ∃ a : (Λ.domFamily.subset i).Carrier,
      (Λ.domFamily.subset i).toFun a ≈ x₀)
    (hpos : ∃ i : I, ∃ a : (Λ.domFamily.subset i).Carrier,
      (Λ.domFamily.subset i).toFun a ≈ x₀ ∧ Λ.apply i a = true) :
    @PreMeasureSpace.{uᵢ, u, v} X I _ _ _ ⟨x₀⟩ :=
  @PreMeasureSpace.mk X I _ _ _ ⟨x₀⟩
    (deltaComplFamily Λ)
    (deltaComplFamily_isComplementedSet Λ)
    orOp
    andOp
    diffOp
    (fun i ↦ if Λ.apply i (Classical.choose (hx₀ i)) = true then 1 else 0)
    (fun {i j} hij ↦ by
      let ai := Classical.choose (hx₀ i)
      let aj := Classical.choose (hx₀ j)
      have hai : (Λ.domFamily.subset i).toFun ai ≈ x₀ := Classical.choose_spec (hx₀ i)
      have haj : (Λ.domFamily.subset j).toFun aj ≈ x₀ := Classical.choose_spec (hx₀ j)
      have htr := (Λ.domFamily.trans hij).comm ai
      have hbij : Λ.domFamily.trans hij ai ≈ aj :=
        (Λ.domFamily.subset j).inj_of_equiv
          (Setoid.trans htr (Setoid.trans hai (Setoid.symm haj)))
      have hval : Λ.apply i ai = Λ.apply j aj :=
        ((equiv_bool_iff _ _).mp (Λ.apply_trans hij ai)).symm.trans
          ((equiv_bool_iff _ _).mp (Λ.apply_map_equiv j hbij))
      rw [hval])
    (fun i ↦ by split_ifs <;> norm_num)
    (fun i j ↦ ComplementedSubset.equiv_trans
      (delta_seOr (Λ.toSEPartialFun i) (Λ.toSEPartialFun j))
      (delta_congr (f := seOr (Λ.toSEPartialFun i) (Λ.toSEPartialFun j))
        (g := Λ.toSEPartialFun (orOp i j)) (PartialFun.equiv_symm (hor i j))))
    (fun i j ↦ ComplementedSubset.equiv_trans
      (delta_seAnd (Λ.toSEPartialFun i) (Λ.toSEPartialFun j))
      (delta_congr (f := seAnd (Λ.toSEPartialFun i) (Λ.toSEPartialFun j))
        (g := Λ.toSEPartialFun (andOp i j)) (PartialFun.equiv_symm (hand i j))))
    (fun i j ↦ ComplementedSubset.equiv_trans
      (delta_seDiff (Λ.toSEPartialFun i) (Λ.toSEPartialFun j))
      (delta_congr (f := seDiff (Λ.toSEPartialFun i) (Λ.toSEPartialFun j))
        (g := Λ.toSEPartialFun (diffOp i j)) (PartialFun.equiv_symm (hdiff i j))))
    (fun i j ↦ by
      have h1 := partialFun_eval_inter Λ (· || ·) (pOr (Λ.partialFun i) (Λ.partialFun j))
        (SubsetEmbedding.id _) (hor i j) (Classical.choose_spec (hx₀ i))
        (Classical.choose_spec (hx₀ j)) (Classical.choose_spec (hx₀ (orOp i j))) (fun _ ↦ rfl)
      have h2 := partialFun_eval_inter Λ (· && ·) (pAnd (Λ.partialFun i) (Λ.partialFun j))
        (SubsetEmbedding.id _) (hand i j) (Classical.choose_spec (hx₀ i))
        (Classical.choose_spec (hx₀ j)) (Classical.choose_spec (hx₀ (andOp i j))) (fun _ ↦ rfl)
      by_cases hvi : Λ.apply i (Classical.choose (hx₀ i)) = true <;>
        by_cases hvj : Λ.apply j (Classical.choose (hx₀ j)) = true <;>
        simp [h1, h2, hvi, hvj])
    (fun i A k hk ↦ by
      set B := @ComplementedFamily.complSubset PUnit X (eqSetoid PUnit) _ _ A PUnit.unit
      refine ⟨hB i k B hk, ?_⟩
      have hd := partialFun_eval_inter Λ (fun a b ↦ a && !b)
        (pDiff (Λ.partialFun i) (Λ.partialFun k)) (SubsetEmbedding.id _) (hdiff i k)
        (Classical.choose_spec (hx₀ i)) (Classical.choose_spec (hx₀ k))
        (Classical.choose_spec (hx₀ (diffOp i k))) (fun _ ↦ rfl)
      have himp : Λ.apply k (Classical.choose (hx₀ k)) = true →
          Λ.apply i (Classical.choose (hx₀ i)) = true := by
        intro hk_true
        obtain ⟨e⟩ := hk.2.1
        let ak : (delta (Λ.toSEPartialFun k)).pos.Carrier := ⟨Classical.choose (hx₀ k), hk_true⟩
        have hcomm : (Λ.domFamily.subset i).toFun (e ak).1.1.1 ≈
            (Λ.domFamily.subset k).toFun ak.1 := e.comm ak
        have hax : (Λ.domFamily.subset i).toFun (e ak).1.1.1 ≈
            (Λ.domFamily.subset i).toFun (Classical.choose (hx₀ i)) :=
          Setoid.trans (Setoid.trans hcomm (Classical.choose_spec (hx₀ k)))
            (Setoid.symm (Classical.choose_spec (hx₀ i)))
        have heq := Λ.apply_map_equiv i ((Λ.domFamily.subset i).inj_of_equiv hax)
        exact ((equiv_bool_iff _ _).mp heq).symm.trans (e ak).1.1.2
      by_cases hki : Λ.apply k (Classical.choose (hx₀ k)) = true
      · simp [hd, hki, himp hki]
      · have hki' : Λ.apply k (Classical.choose (hx₀ k)) = false := Bool.eq_false_iff.mpr hki
        by_cases hii : Λ.apply i (Classical.choose (hx₀ i)) = true <;> simp [hd, hki', hii])
    (by
      obtain ⟨i, a, ha, hta⟩ := hpos
      refine ⟨i, ?_⟩
      have hval := partialFun_eval_unique Λ (Classical.choose_spec (hx₀ i)) ha
      rw [hval, hta]; norm_num)
    (fun α l hl hlpos ↦ by
      have hall : ∀ n : ℕ, Λ.apply (α n) (Classical.choose (hx₀ (α n))) = true := by
        intro n; by_contra hfalse
        have hn : Λ.apply (α n) (Classical.choose (hx₀ (α n))) = false :=
          Bool.eq_false_iff.mpr hfalse
        have hzero : ∀ m ≥ n,
            (if Λ.apply (iterBinOp andOp α m)
              (Classical.choose (hx₀ (iterBinOp andOp α m))) = true
            then (1 : ℝ) else 0) = 0 := by
          intro m hm
          have hfalse_m : Λ.apply (iterBinOp andOp α m)
              (Classical.choose (hx₀ (iterBinOp andOp α m))) = false := by
            clear hl
            induction m with
            | zero => have hn0 : n = 0 := Nat.le_zero.mp hm; subst hn0; exact hn
            | succ m ih =>
              rw [iterBinOp_succ]
              have hstep := partialFun_eval_inter Λ (· && ·)
                (pAnd (Λ.partialFun (iterBinOp andOp α m)) (Λ.partialFun (α (m + 1))))
                (SubsetEmbedding.id _) (hand (iterBinOp andOp α m) (α (m + 1)))
                (Classical.choose_spec (hx₀ (iterBinOp andOp α m)))
                (Classical.choose_spec (hx₀ (α (m + 1))))
                (Classical.choose_spec (hx₀ (andOp (iterBinOp andOp α m) (α (m + 1)))))
                (fun _ ↦ rfl)
              rw [hstep]
              rcases Nat.le_succ_iff.mp hm with hm' | rfl
              · rw [ih hm', Bool.false_and]
              · rw [hn, Bool.and_false]
          simp [hfalse_m]
        have hz := tendsto_const_nhds.congr'
          (Filter.eventually_atTop.mpr ⟨n, fun m hm ↦ (hzero m hm).symm⟩)
        have hl0 : l = 0 := tendsto_nhds_unique hl hz
        linarith
      exact ⟨x₀, fun n ↦ ⟨⟨Classical.choose (hx₀ (α n)), hall n⟩,
        Classical.choose_spec (hx₀ (α n))⟩⟩)

/-- Underlying complemented family of `diracPartialPreMeasure`. -/
@[simp] lemma diracPartialPreMeasure_family {X : Type u} {I : Type uᵢ}
    [Setoid X] [Inequality X] [Setoid I]
    (Λ : PartialFunFamily.{uᵢ, u, v, 0} I X Bool) [Λ.IsStronglyExtensional] [Λ.IsPartialFunSet]
    (orOp andOp diffOp : I → I → I)
    (hor : ∀ i j,
      PartialFun.Equiv (Λ.partialFun (orOp i j)) (pOr (Λ.partialFun i) (Λ.partialFun j)))
    (hand : ∀ i j,
      PartialFun.Equiv (Λ.partialFun (andOp i j)) (pAnd (Λ.partialFun i) (Λ.partialFun j)))
    (hdiff : ∀ i j,
      PartialFun.Equiv (Λ.partialFun (diffOp i j)) (pDiff (Λ.partialFun i) (Λ.partialFun j)))
    (hB : ∀ (i k : I) (B : ComplementedSubset.{u, v} X),
      (cAnd (delta (Λ.toSEPartialFun i)) B).Equiv (delta (Λ.toSEPartialFun k)) →
      (cDiff (delta (Λ.toSEPartialFun i)) B).Equiv (delta (Λ.toSEPartialFun (diffOp i k))))
    (x₀ : X) (hx₀ : ∀ i, ∃ a : (Λ.domFamily.subset i).Carrier, (Λ.domFamily.subset i).toFun a ≈ x₀)
    (hpos : ∃ i, ∃ a : (Λ.domFamily.subset i).Carrier,
      (Λ.domFamily.subset i).toFun a ≈ x₀ ∧ Λ.apply i a = true) :
    @PreMeasureSpace.family X I _ _ _ ⟨x₀⟩
      (diracPartialPreMeasure Λ orOp andOp diffOp hor hand hdiff hB x₀ hx₀ hpos) =
      deltaComplFamily Λ := rfl

/-- Measure function of `diracPartialPreMeasure`. -/
@[simp] lemma diracPartialPreMeasure_mu {X : Type u} {I : Type uᵢ}
    [Setoid X] [Inequality X] [Setoid I]
    (Λ : PartialFunFamily.{uᵢ, u, v, 0} I X Bool) [Λ.IsStronglyExtensional] [Λ.IsPartialFunSet]
    (orOp andOp diffOp : I → I → I)
    (hor : ∀ i j,
      PartialFun.Equiv (Λ.partialFun (orOp i j)) (pOr (Λ.partialFun i) (Λ.partialFun j)))
    (hand : ∀ i j,
      PartialFun.Equiv (Λ.partialFun (andOp i j)) (pAnd (Λ.partialFun i) (Λ.partialFun j)))
    (hdiff : ∀ i j,
      PartialFun.Equiv (Λ.partialFun (diffOp i j)) (pDiff (Λ.partialFun i) (Λ.partialFun j)))
    (hB : ∀ (i k : I) (B : ComplementedSubset.{u, v} X),
      (cAnd (delta (Λ.toSEPartialFun i)) B).Equiv (delta (Λ.toSEPartialFun k)) →
      (cDiff (delta (Λ.toSEPartialFun i)) B).Equiv (delta (Λ.toSEPartialFun (diffOp i k))))
    (x₀ : X) (hx₀ : ∀ i, ∃ a : (Λ.domFamily.subset i).Carrier, (Λ.domFamily.subset i).toFun a ≈ x₀)
    (hpos : ∃ i, ∃ a : (Λ.domFamily.subset i).Carrier,
      (Λ.domFamily.subset i).toFun a ≈ x₀ ∧ Λ.apply i a = true)
    (i : I) :
    @PreMeasureSpace.mu X I _ _ _ ⟨x₀⟩
      (diracPartialPreMeasure Λ orOp andOp diffOp hor hand hdiff hB x₀ hx₀ hpos) i =
      if Λ.apply i (Classical.choose (hx₀ i)) = true then 1 else 0 := rfl

/-- Evaluation of `diracPartialPreMeasure.mu i` using any witness `a` mapping to `x₀`. -/
lemma diracPartialPreMeasure_mu_eq_of_equiv {X : Type u} {I : Type uᵢ}
    [Setoid X] [Inequality X] [Setoid I]
    (Λ : PartialFunFamily.{uᵢ, u, v, 0} I X Bool) [Λ.IsStronglyExtensional] [Λ.IsPartialFunSet]
    (orOp andOp diffOp : I → I → I)
    (hor : ∀ i j,
      PartialFun.Equiv (Λ.partialFun (orOp i j)) (pOr (Λ.partialFun i) (Λ.partialFun j)))
    (hand : ∀ i j,
      PartialFun.Equiv (Λ.partialFun (andOp i j)) (pAnd (Λ.partialFun i) (Λ.partialFun j)))
    (hdiff : ∀ i j,
      PartialFun.Equiv (Λ.partialFun (diffOp i j)) (pDiff (Λ.partialFun i) (Λ.partialFun j)))
    (hB : ∀ (i k : I) (B : ComplementedSubset.{u, v} X),
      (cAnd (delta (Λ.toSEPartialFun i)) B).Equiv (delta (Λ.toSEPartialFun k)) →
      (cDiff (delta (Λ.toSEPartialFun i)) B).Equiv (delta (Λ.toSEPartialFun (diffOp i k))))
    (x₀ : X) (hx₀ : ∀ i, ∃ a : (Λ.domFamily.subset i).Carrier, (Λ.domFamily.subset i).toFun a ≈ x₀)
    (hpos : ∃ i, ∃ a : (Λ.domFamily.subset i).Carrier,
      (Λ.domFamily.subset i).toFun a ≈ x₀ ∧ Λ.apply i a = true)
    {i : I} {a : (Λ.domFamily.subset i).Carrier} (ha : (Λ.domFamily.subset i).toFun a ≈ x₀) :
    @PreMeasureSpace.mu X I _ _ _ ⟨x₀⟩
      (diracPartialPreMeasure Λ orOp andOp diffOp hor hand hdiff hB x₀ hx₀ hpos) i =
      if Λ.apply i a = true then 1 else 0 := by
  rw [diracPartialPreMeasure_mu, partialFun_eval_unique Λ (Classical.choose_spec (hx₀ i)) ha]

/-- Disjunction operation of `diracPartialPreMeasure`. -/
@[simp] lemma diracPartialPreMeasure_orOp {X : Type u} {I : Type uᵢ}
    [Setoid X] [Inequality X] [Setoid I]
    (Λ : PartialFunFamily.{uᵢ, u, v, 0} I X Bool) [Λ.IsStronglyExtensional] [Λ.IsPartialFunSet]
    (orOp andOp diffOp : I → I → I)
    (hor : ∀ i j,
      PartialFun.Equiv (Λ.partialFun (orOp i j)) (pOr (Λ.partialFun i) (Λ.partialFun j)))
    (hand : ∀ i j,
      PartialFun.Equiv (Λ.partialFun (andOp i j)) (pAnd (Λ.partialFun i) (Λ.partialFun j)))
    (hdiff : ∀ i j,
      PartialFun.Equiv (Λ.partialFun (diffOp i j)) (pDiff (Λ.partialFun i) (Λ.partialFun j)))
    (hB : ∀ (i k : I) (B : ComplementedSubset.{u, v} X),
      (cAnd (delta (Λ.toSEPartialFun i)) B).Equiv (delta (Λ.toSEPartialFun k)) →
      (cDiff (delta (Λ.toSEPartialFun i)) B).Equiv (delta (Λ.toSEPartialFun (diffOp i k))))
    (x₀ : X) (hx₀ : ∀ i, ∃ a : (Λ.domFamily.subset i).Carrier, (Λ.domFamily.subset i).toFun a ≈ x₀)
    (hpos : ∃ i, ∃ a : (Λ.domFamily.subset i).Carrier,
      (Λ.domFamily.subset i).toFun a ≈ x₀ ∧ Λ.apply i a = true) :
    @PreMeasureSpace.orOp X I _ _ _ ⟨x₀⟩
      (diracPartialPreMeasure Λ orOp andOp diffOp hor hand hdiff hB x₀ hx₀ hpos) = orOp := rfl

/-- Conjunction operation of `diracPartialPreMeasure`. -/
@[simp] lemma diracPartialPreMeasure_andOp {X : Type u} {I : Type uᵢ}
    [Setoid X] [Inequality X] [Setoid I]
    (Λ : PartialFunFamily.{uᵢ, u, v, 0} I X Bool) [Λ.IsStronglyExtensional] [Λ.IsPartialFunSet]
    (orOp andOp diffOp : I → I → I)
    (hor : ∀ i j,
      PartialFun.Equiv (Λ.partialFun (orOp i j)) (pOr (Λ.partialFun i) (Λ.partialFun j)))
    (hand : ∀ i j,
      PartialFun.Equiv (Λ.partialFun (andOp i j)) (pAnd (Λ.partialFun i) (Λ.partialFun j)))
    (hdiff : ∀ i j,
      PartialFun.Equiv (Λ.partialFun (diffOp i j)) (pDiff (Λ.partialFun i) (Λ.partialFun j)))
    (hB : ∀ (i k : I) (B : ComplementedSubset.{u, v} X),
      (cAnd (delta (Λ.toSEPartialFun i)) B).Equiv (delta (Λ.toSEPartialFun k)) →
      (cDiff (delta (Λ.toSEPartialFun i)) B).Equiv (delta (Λ.toSEPartialFun (diffOp i k))))
    (x₀ : X) (hx₀ : ∀ i, ∃ a : (Λ.domFamily.subset i).Carrier, (Λ.domFamily.subset i).toFun a ≈ x₀)
    (hpos : ∃ i, ∃ a : (Λ.domFamily.subset i).Carrier,
      (Λ.domFamily.subset i).toFun a ≈ x₀ ∧ Λ.apply i a = true) :
    @PreMeasureSpace.andOp X I _ _ _ ⟨x₀⟩
      (diracPartialPreMeasure Λ orOp andOp diffOp hor hand hdiff hB x₀ hx₀ hpos) = andOp := rfl

/-- Difference operation of `diracPartialPreMeasure`. -/
@[simp] lemma diracPartialPreMeasure_diffOp {X : Type u} {I : Type uᵢ}
    [Setoid X] [Inequality X] [Setoid I]
    (Λ : PartialFunFamily.{uᵢ, u, v, 0} I X Bool) [Λ.IsStronglyExtensional] [Λ.IsPartialFunSet]
    (orOp andOp diffOp : I → I → I)
    (hor : ∀ i j,
      PartialFun.Equiv (Λ.partialFun (orOp i j)) (pOr (Λ.partialFun i) (Λ.partialFun j)))
    (hand : ∀ i j,
      PartialFun.Equiv (Λ.partialFun (andOp i j)) (pAnd (Λ.partialFun i) (Λ.partialFun j)))
    (hdiff : ∀ i j,
      PartialFun.Equiv (Λ.partialFun (diffOp i j)) (pDiff (Λ.partialFun i) (Λ.partialFun j)))
    (hB : ∀ (i k : I) (B : ComplementedSubset.{u, v} X),
      (cAnd (delta (Λ.toSEPartialFun i)) B).Equiv (delta (Λ.toSEPartialFun k)) →
      (cDiff (delta (Λ.toSEPartialFun i)) B).Equiv (delta (Λ.toSEPartialFun (diffOp i k))))
    (x₀ : X) (hx₀ : ∀ i, ∃ a : (Λ.domFamily.subset i).Carrier, (Λ.domFamily.subset i).toFun a ≈ x₀)
    (hpos : ∃ i, ∃ a : (Λ.domFamily.subset i).Carrier,
      (Λ.domFamily.subset i).toFun a ≈ x₀ ∧ Λ.apply i a = true) :
    @PreMeasureSpace.diffOp X I _ _ _ ⟨x₀⟩
      (diracPartialPreMeasure Λ orOp andOp diffOp hor hand hdiff hB x₀ hx₀ hpos) = diffOp := rfl

end DiracPartial

section Dirac2Counterexample1

private local instance instSetoidPUnitCE1 : Setoid PUnit := eqSetoid PUnit
private local instance instInequalityPUnitCE1 : Inequality PUnit := neInequality PUnit
private local instance instSetoidFin3CE1 : Setoid (Fin 3) := eqSetoid (Fin 3)

private def ce1Val (i : Fin 3) : Bool := decide (i.1 ≠ 0)

private def ce1Family : PartialFunFamily.{0, 0, 0, 0} (Fin 3) PUnit Bool where
  domFamily := SubsetFamily.constFamily (Fin 3) PUnit (BishopSubset.univ PUnit)
  apply i _ := ce1Val i
  apply_map_equiv := fun _ {_ _} _ ↦ Setoid.refl _
  apply_trans {i j} h _ := by
    have hij : i = j := (eqSetoid_r _ _).mp h
    subst hij
    rfl

private instance instIsStronglyExtensionalCE1 : ce1Family.IsStronglyExtensional where
  se' _ _ _ hab := False.elim ((neq_bool_iff _ _).mp hab rfl)

private def ce1Or (i j : Fin 3) : Fin 3 := if ce1Val i || ce1Val j then 1 else 0
private def ce1And (i j : Fin 3) : Fin 3 := if ce1Val i && ce1Val j then 1 else 0
private def ce1Diff (i j : Fin 3) : Fin 3 := if ce1Val i && !(ce1Val j) then 1 else 0

private lemma ce1_pOr (i j : Fin 3) :
    PartialFun.Equiv (ce1Family.partialFun (ce1Or i j))
      (pOr (ce1Family.partialFun i) (ce1Family.partialFun j)) := by
  have hval : ce1Val (ce1Or i j) = (ce1Val i || ce1Val j) := by
    fin_cases i <;> fin_cases j <;> rfl
  refine ⟨⟨⟨⟨fun _ ↦ ⟨(PUnit.unit, PUnit.unit), rfl⟩, fun _ ↦ rfl⟩, fun _ ↦ ?_⟩⟩,
    ⟨⟨⟨fun _ ↦ PUnit.unit, fun _ ↦ rfl⟩, fun _ ↦ ?_⟩⟩⟩
  · change (ce1Val i || ce1Val j) = ce1Val (ce1Or i j)
    exact hval.symm
  · change ce1Val (ce1Or i j) = (ce1Val i || ce1Val j)
    exact hval

private lemma ce1_pAnd (i j : Fin 3) :
    PartialFun.Equiv (ce1Family.partialFun (ce1And i j))
      (pAnd (ce1Family.partialFun i) (ce1Family.partialFun j)) := by
  have hval : ce1Val (ce1And i j) = (ce1Val i && ce1Val j) := by
    fin_cases i <;> fin_cases j <;> rfl
  refine ⟨⟨⟨⟨fun _ ↦ ⟨(PUnit.unit, PUnit.unit), rfl⟩, fun _ ↦ rfl⟩, fun _ ↦ ?_⟩⟩,
    ⟨⟨⟨fun _ ↦ PUnit.unit, fun _ ↦ rfl⟩, fun _ ↦ ?_⟩⟩⟩
  · change (ce1Val i && ce1Val j) = ce1Val (ce1And i j)
    exact hval.symm
  · change ce1Val (ce1And i j) = (ce1Val i && ce1Val j)
    exact hval

private lemma ce1_pDiff (i j : Fin 3) :
    PartialFun.Equiv (ce1Family.partialFun (ce1Diff i j))
      (pDiff (ce1Family.partialFun i) (ce1Family.partialFun j)) := by
  have hval : ce1Val (ce1Diff i j) = (ce1Val i && !(ce1Val j)) := by
    fin_cases i <;> fin_cases j <;> rfl
  refine ⟨⟨⟨⟨fun _ ↦ ⟨(PUnit.unit, PUnit.unit), rfl⟩, fun _ ↦ rfl⟩, fun _ ↦ ?_⟩⟩,
    ⟨⟨⟨fun _ ↦ PUnit.unit, fun _ ↦ rfl⟩, fun _ ↦ ?_⟩⟩⟩
  · change (ce1Val i && !(ce1Val j)) = ce1Val (ce1Diff i j)
    exact hval.symm
  · change ce1Val (ce1Diff i j) = (ce1Val i && !(ce1Val j))
    exact hval

private lemma subsetLE_iff_inSub {X : Type u} [Setoid X]
    {S₁ : BishopSubset.{u, v₁} X} {S₂ : BishopSubset.{u, v₂} X} :
    SubsetLE S₁ S₂ ↔ ∀ x : X, (∃ a : S₁.Carrier, S₁.toFun a ≈ x) →
      ∃ b : S₂.Carrier, S₂.toFun b ≈ x := by
  rw [subsetLE_iff_forall_exists]
  constructor
  · intro h x ⟨a, hax⟩
    obtain ⟨b, hba⟩ := h a
    exact ⟨b, Setoid.trans hba hax⟩
  · intro h a
    exact h (S₁.toFun a) ⟨a, Setoid.refl _⟩

private lemma in_deltaPos_ce1 (i : Fin 3) (x : PUnit) :
    (∃ a : (delta (ce1Family.toSEPartialFun i)).pos.Carrier,
      (delta (ce1Family.toSEPartialFun i)).pos.toFun a ≈ x) ↔ ce1Val i = true :=
  ⟨fun ⟨a, _⟩ ↦ a.2,
   fun h ↦ ⟨⟨(show (ce1Family.partialFun i).dom.Carrier from PUnit.unit), h⟩, rfl⟩⟩

private lemma in_deltaNeg_ce1 (i : Fin 3) (x : PUnit) :
    (∃ b : (delta (ce1Family.toSEPartialFun i)).neg.Carrier,
      (delta (ce1Family.toSEPartialFun i)).neg.toFun b ≈ x) ↔ ce1Val i = false :=
  ⟨fun ⟨b, _⟩ ↦ b.2,
   fun h ↦ ⟨⟨(show (ce1Family.partialFun i).dom.Carrier from PUnit.unit), h⟩, rfl⟩⟩

private lemma ce1_hB (i k : Fin 3) (B : ComplementedSubset.{0, 0} PUnit)
    (hk : (cAnd (delta (ce1Family.toSEPartialFun i)) B).Equiv
      (delta (ce1Family.toSEPartialFun k))) :
    (cDiff (delta (ce1Family.toSEPartialFun i)) B).Equiv
      (delta (ce1Family.toSEPartialFun (ce1Diff i k))) := by
  classical
  have hnot : ¬ (Nonempty B.pos.Carrier ∧ Nonempty B.neg.Carrier) := by
    rintro ⟨⟨a⟩, ⟨b⟩⟩
    exact not_equiv_of_neq (B.apart a b) rfl
  have hex_pos : (∃ a : B.pos.Carrier, B.pos.toFun a ≈ PUnit.unit) ↔ Nonempty B.pos.Carrier :=
    ⟨fun ⟨a, _⟩ ↦ ⟨a⟩, fun ⟨a⟩ ↦ ⟨a, rfl⟩⟩
  have hex_neg : (∃ b : B.neg.Carrier, B.neg.toFun b ≈ PUnit.unit) ↔ Nonempty B.neg.Carrier :=
    ⟨fun ⟨b, _⟩ ↦ ⟨b⟩, fun ⟨b⟩ ↦ ⟨b, rfl⟩⟩
  rw [ComplementedSubset.equiv_iff_subsetEquiv] at hk
  have hpos_iff : (ce1Val i = true ∧ Nonempty B.pos.Carrier) ↔ ce1Val k = true := by
    have h1 := (subsetLE_iff_inSub.mp hk.1.1) PUnit.unit
    have h2 := (subsetLE_iff_inSub.mp hk.1.2) PUnit.unit
    simp only [cAnd_pos, exists_inter_equiv_iff, in_deltaPos_ce1, hex_pos] at h1 h2
    exact ⟨h1, h2⟩
  have hneg_iff : ((ce1Val i = true ∧ Nonempty B.neg.Carrier) ∨
      (ce1Val i = false ∧ Nonempty B.pos.Carrier)) ∨
      (ce1Val i = false ∧ Nonempty B.neg.Carrier) ↔ ce1Val k = false := by
    have h1 := (subsetLE_iff_inSub.mp hk.2.1) PUnit.unit
    have h2 := (subsetLE_iff_inSub.mp hk.2.2) PUnit.unit
    simp only [cAnd_neg, exists_union_equiv_iff, exists_inter_equiv_iff,
      in_deltaPos_ce1, in_deltaNeg_ce1, hex_pos, hex_neg] at h1 h2
    exact ⟨h1, h2⟩
  have hdom : Nonempty B.pos.Carrier ∨ Nonempty B.neg.Carrier := by
    cases hvk : ce1Val k
    · rcases hneg_iff.mpr hvk with (⟨_, hb⟩ | ⟨_, ha⟩) | ⟨_, hb⟩ <;>
        [exact Or.inr hb; exact Or.inl ha; exact Or.inr hb]
    · exact Or.inl (hpos_iff.mpr hvk).2
  have hdv : ce1Val (ce1Diff i k) = (ce1Val i && !(ce1Val k)) := by
    fin_cases i <;> fin_cases k <;> rfl
  rw [ComplementedSubset.equiv_iff_subsetEquiv]
  refine ⟨subsetEquiv_of_forall_iff fun x ↦ ?_, subsetEquiv_of_forall_iff fun x ↦ ?_⟩
  · cases x
    simp only [cDiff_pos, exists_inter_equiv_iff, in_deltaPos_ce1, hex_neg]
    constructor
    · rintro ⟨hi, hb⟩
      have hnp : ¬ Nonempty B.pos.Carrier := fun hp ↦ hnot ⟨hp, hb⟩
      have hk0 : ce1Val k = false := by
        cases hvk : ce1Val k
        · rfl
        · exact False.elim (hnp (hpos_iff.mpr hvk).2)
      rw [hdv, hi, hk0]; rfl
    · intro hd
      rw [hdv, Bool.and_eq_true, Bool.not_eq_true'] at hd
      rcases hdom with hp | hb
      · exact False.elim (Bool.noConfusion (hd.2.symm.trans (hpos_iff.mp ⟨hd.1, hp⟩)))
      · exact ⟨hd.1, hb⟩
  · cases x
    simp only [cDiff_neg, exists_union_equiv_iff, exists_inter_equiv_iff,
      in_deltaPos_ce1, in_deltaNeg_ce1, hex_pos, hex_neg]
    constructor
    · rintro ((⟨hi, ha⟩ | ⟨hi, _⟩) | ⟨hi, _⟩)
      · have hk1 : ce1Val k = true := hpos_iff.mp ⟨hi, ha⟩
        rw [hdv, hi, hk1]; rfl
      · rw [hdv, hi]; rfl
      · rw [hdv, hi]; rfl
    · intro hd
      rw [hdv] at hd
      cases hvi : ce1Val i
      · rcases hdom with ha | hb
        · exact Or.inr ⟨rfl, ha⟩
        · exact Or.inl (Or.inr ⟨rfl, hb⟩)
      · rw [hvi, Bool.true_and, Bool.not_eq_false'] at hd
        exact Or.inl (Or.inl ⟨rfl, (hpos_iff.mpr hd).2⟩)

private lemma ce1_not_isSet :
    ∃ (Λ : PartialFunFamily.{0, 0, 0, 0} (Fin 3) PUnit Bool) (hse : Λ.IsStronglyExtensional)
      (orOp andOp diffOp : Fin 3 → Fin 3 → Fin 3) (mu : Fin 3 → ℝ),
      (∀ i j, PartialFun.Equiv (Λ.partialFun (orOp i j)) (pOr (Λ.partialFun i) (Λ.partialFun j))) ∧
      (∀ i j, PartialFun.Equiv (Λ.partialFun (andOp i j))
        (pAnd (Λ.partialFun i) (Λ.partialFun j))) ∧
      (∀ i j, PartialFun.Equiv (Λ.partialFun (diffOp i j))
        (pDiff (Λ.partialFun i) (Λ.partialFun j))) ∧
      (∀ (i k : Fin 3) (B : ComplementedSubset.{0, 0} PUnit),
        (cAnd (delta (@PartialFunFamily.toSEPartialFun _ _ _ _ _ _ _ _ Λ hse i)) B).Equiv
          (delta (@PartialFunFamily.toSEPartialFun _ _ _ _ _ _ _ _ Λ hse k)) →
        (cDiff (delta (@PartialFunFamily.toSEPartialFun _ _ _ _ _ _ _ _ Λ hse i)) B).Equiv
          (delta (@PartialFunFamily.toSEPartialFun _ _ _ _ _ _ _ _ Λ hse (diffOp i k)))) ∧
      (∀ i : Fin 3,
        ∃ a : (Λ.domFamily.subset i).Carrier, (Λ.domFamily.subset i).toFun a ≈ PUnit.unit) ∧
      (∀ (i : Fin 3) (a : (Λ.domFamily.subset i).Carrier),
        (Λ.domFamily.subset i).toFun a ≈ PUnit.unit →
        mu i = if Λ.apply i a = true then 1 else 0) ∧
      (∃ i : Fin 3, 0 < mu i) ∧
      ¬ (@deltaComplFamily _ _ _ _ _ Λ hse).IsComplementedSet := by
  refine ⟨ce1Family, inferInstance, ce1Or, ce1And, ce1Diff,
    (fun i ↦ if ce1Val i = true then 1 else 0), ce1_pOr, ce1_pAnd, ce1_pDiff, ce1_hB,
    (fun _ ↦ ⟨PUnit.unit, rfl⟩), (fun _ _ _ ↦ rfl), ⟨1, by norm_num [ce1Val]⟩, ?_⟩
  intro hset
  have hpf12 : PartialFun.Equiv (ce1Family.partialFun 1) (ce1Family.partialFun 2) :=
    ⟨⟨⟨⟨fun _ ↦ PUnit.unit, fun _ ↦ rfl⟩, fun _ ↦ rfl⟩⟩,
     ⟨⟨⟨fun _ ↦ PUnit.unit, fun _ ↦ rfl⟩, fun _ ↦ rfl⟩⟩⟩
  have h12 : ((deltaComplFamily ce1Family).complSubset 1).Equiv
      ((deltaComplFamily ce1Family).complSubset 2) := by
    rw [deltaComplFamily_complSubset, deltaComplFamily_complSubset]
    exact delta_congr (f := ce1Family.toSEPartialFun 1) (g := ce1Family.toSEPartialFun 2) hpf12
  have heq : (1 : Fin 3) = 2 := hset.inj_equiv h12
  exact absurd heq (by decide)

end Dirac2Counterexample1

/-- Counterexample to Proposition 6.7 without `IsPartialFunSet`: on `PUnit` with `I = Fin 3`
(`0 ↦ false`, `1 ↦ true`, `2 ↦ true`), all hypotheses of Proposition 6.7 hold (including
`(PMS_3)` and the `B`-difference hypothesis for every `B : ComplementedSubset PUnit`), yet
`deltaComplFamily Λ` is not a set of complemented subsets. -/
theorem dirac2_counterexample_not_isSet :
    ∃ (Λ : @PartialFunFamily.{0, 0, 0, 0} (Fin 3) PUnit Bool
        (eqSetoid (Fin 3)) (eqSetoid PUnit) _)
      (hse : @PartialFunFamily.IsStronglyExtensional (Fin 3) PUnit Bool
        (eqSetoid (Fin 3)) (eqSetoid PUnit) _ (neInequality PUnit) _ Λ)
      (orOp andOp diffOp : Fin 3 → Fin 3 → Fin 3) (mu : Fin 3 → ℝ),
      (∀ i j : Fin 3, @PartialFun.Equiv PUnit Bool (eqSetoid PUnit) _
        (@PartialFunFamily.partialFun (Fin 3) PUnit Bool
          (eqSetoid (Fin 3)) (eqSetoid PUnit) _ Λ (orOp i j))
        (@pOr PUnit (eqSetoid PUnit)
          (@PartialFunFamily.partialFun (Fin 3) PUnit Bool
            (eqSetoid (Fin 3)) (eqSetoid PUnit) _ Λ i)
          (@PartialFunFamily.partialFun (Fin 3) PUnit Bool
            (eqSetoid (Fin 3)) (eqSetoid PUnit) _ Λ j))) ∧
      (∀ i j : Fin 3, @PartialFun.Equiv PUnit Bool (eqSetoid PUnit) _
        (@PartialFunFamily.partialFun (Fin 3) PUnit Bool
          (eqSetoid (Fin 3)) (eqSetoid PUnit) _ Λ (andOp i j))
        (@pAnd PUnit (eqSetoid PUnit)
          (@PartialFunFamily.partialFun (Fin 3) PUnit Bool
            (eqSetoid (Fin 3)) (eqSetoid PUnit) _ Λ i)
          (@PartialFunFamily.partialFun (Fin 3) PUnit Bool
            (eqSetoid (Fin 3)) (eqSetoid PUnit) _ Λ j))) ∧
      (∀ i j : Fin 3, @PartialFun.Equiv PUnit Bool (eqSetoid PUnit) _
        (@PartialFunFamily.partialFun (Fin 3) PUnit Bool
          (eqSetoid (Fin 3)) (eqSetoid PUnit) _ Λ (diffOp i j))
        (@pDiff PUnit (eqSetoid PUnit)
          (@PartialFunFamily.partialFun (Fin 3) PUnit Bool
            (eqSetoid (Fin 3)) (eqSetoid PUnit) _ Λ i)
          (@PartialFunFamily.partialFun (Fin 3) PUnit Bool
            (eqSetoid (Fin 3)) (eqSetoid PUnit) _ Λ j))) ∧
      (∀ (i k : Fin 3) (B : @ComplementedSubset.{0, 0} PUnit (eqSetoid PUnit)
        (neInequality PUnit)),
        @ComplementedSubset.Equiv PUnit (eqSetoid PUnit) (neInequality PUnit)
          (@cAnd PUnit (eqSetoid PUnit) (neInequality PUnit)
            (@delta PUnit (eqSetoid PUnit) (neInequality PUnit)
              (@PartialFunFamily.toSEPartialFun (Fin 3) PUnit Bool
                (eqSetoid (Fin 3)) (eqSetoid PUnit) _ (neInequality PUnit) _ Λ hse i)) B)
          (@delta PUnit (eqSetoid PUnit) (neInequality PUnit)
            (@PartialFunFamily.toSEPartialFun (Fin 3) PUnit Bool
              (eqSetoid (Fin 3)) (eqSetoid PUnit) _ (neInequality PUnit) _ Λ hse k)) →
        @ComplementedSubset.Equiv PUnit (eqSetoid PUnit) (neInequality PUnit)
          (@cDiff PUnit (eqSetoid PUnit) (neInequality PUnit)
            (@delta PUnit (eqSetoid PUnit) (neInequality PUnit)
              (@PartialFunFamily.toSEPartialFun (Fin 3) PUnit Bool
                (eqSetoid (Fin 3)) (eqSetoid PUnit) _ (neInequality PUnit) _ Λ hse i)) B)
          (@delta PUnit (eqSetoid PUnit) (neInequality PUnit)
            (@PartialFunFamily.toSEPartialFun (Fin 3) PUnit Bool
              (eqSetoid (Fin 3)) (eqSetoid PUnit) _ (neInequality PUnit) _ Λ hse
              (diffOp i k)))) ∧
      (∀ i : Fin 3, ∃ a :
          @BishopSubset.Carrier PUnit (eqSetoid PUnit)
            (@SubsetFamily.subset (Fin 3) PUnit (eqSetoid (Fin 3)) (eqSetoid PUnit)
              (@PartialFunFamily.domFamily (Fin 3) PUnit Bool
                (eqSetoid (Fin 3)) (eqSetoid PUnit) _ Λ) i),
        (eqSetoid PUnit).r (@BishopSubset.toFun PUnit (eqSetoid PUnit)
          (@SubsetFamily.subset (Fin 3) PUnit (eqSetoid (Fin 3)) (eqSetoid PUnit)
            (@PartialFunFamily.domFamily (Fin 3) PUnit Bool
              (eqSetoid (Fin 3)) (eqSetoid PUnit) _ Λ) i) a) PUnit.unit) ∧
      (∀ (i : Fin 3) (a :
          @BishopSubset.Carrier PUnit (eqSetoid PUnit)
            (@SubsetFamily.subset (Fin 3) PUnit (eqSetoid (Fin 3)) (eqSetoid PUnit)
              (@PartialFunFamily.domFamily (Fin 3) PUnit Bool
                (eqSetoid (Fin 3)) (eqSetoid PUnit) _ Λ) i)),
        (eqSetoid PUnit).r (@BishopSubset.toFun PUnit (eqSetoid PUnit)
          (@SubsetFamily.subset (Fin 3) PUnit (eqSetoid (Fin 3)) (eqSetoid PUnit)
            (@PartialFunFamily.domFamily (Fin 3) PUnit Bool
              (eqSetoid (Fin 3)) (eqSetoid PUnit) _ Λ) i) a) PUnit.unit →
        mu i = if @PartialFunFamily.apply (Fin 3) PUnit Bool
            (eqSetoid (Fin 3)) (eqSetoid PUnit) _ Λ i a = true then 1 else 0) ∧
      (∃ i : Fin 3, 0 < mu i) ∧
      ¬ @ComplementedFamily.IsComplementedSet (Fin 3) PUnit
          (eqSetoid (Fin 3)) (eqSetoid PUnit) (neInequality PUnit)
          (@deltaComplFamily (Fin 3) PUnit
            (eqSetoid (Fin 3)) (eqSetoid PUnit) (neInequality PUnit) Λ hse) :=
  ce1_not_isSet

section Dirac2Counterexample2

private local instance instSetoidFin2CE2 : Setoid (Fin 2) := eqSetoid (Fin 2)
private local instance instInequalityFin2CE2 : Inequality (Fin 2) := neInequality (Fin 2)

private def ce2Val (i x : Fin 2) : Bool := decide (i = 1 ∧ x = 1)

private def ce2Family : PartialFunFamily.{0, 0, 0, 0} (Fin 2) (Fin 2) Bool where
  domFamily := SubsetFamily.constFamily (Fin 2) (Fin 2) (BishopSubset.univ (Fin 2))
  apply i x := ce2Val i x
  apply_map_equiv _ {a b} h := by
    have h' : (a : Fin 2) = b := (eqSetoid_r _ _).mp h
    rw [h']
  apply_trans {i j} h _ := by
    have h' : i = j := (eqSetoid_r _ _).mp h
    subst h'
    rfl

private instance instIsStronglyExtensionalCE2 : ce2Family.IsStronglyExtensional where
  se' i a b hab := by
    rw [neq_bool_iff] at hab
    rw [neInequality_neq_iff]
    intro h
    exact hab (congrArg (ce2Val i) h)

private instance instIsPartialFunSetCE2 : ce2Family.IsPartialFunSet where
  inj_equiv {i j} h := by
    obtain ⟨φ⟩ := h.1
    let oneDom : (ce2Family.partialFun i).dom.Carrier := (1 : Fin 2)
    have h1 := φ.comm oneDom
    have hdom := φ.emb.comm oneDom
    let oneFin : Fin 2 := 1
    have h1' : ce2Val j (φ.emb oneDom) = ce2Val i 1 := (equiv_bool_iff _ _).mp h1
    have hdom' : (φ.emb oneDom : Fin 2) = oneFin := (eqSetoid_r _ _).mp hdom
    rw [hdom'] at h1'
    fin_cases i <;> fin_cases j <;> simp_all [ce2Val, oneFin]

private def ce2Or (i j : Fin 2) : Fin 2 := if i = 1 || j = 1 then 1 else 0
private def ce2And (i j : Fin 2) : Fin 2 := if i = 1 && j = 1 then 1 else 0
private def ce2Diff (i j : Fin 2) : Fin 2 := if i = 1 && j = 0 then 1 else 0

private lemma ce2_pOr (i j : Fin 2) :
    PartialFun.Equiv (ce2Family.partialFun (ce2Or i j))
      (pOr (ce2Family.partialFun i) (ce2Family.partialFun j)) := by
  have hval : ∀ x : Fin 2, ce2Val (ce2Or i j) x = (ce2Val i x || ce2Val j x) := by
    intro x; fin_cases i <;> fin_cases j <;> fin_cases x <;> rfl
  refine ⟨⟨⟨⟨fun x ↦ ⟨(x, x), rfl⟩, fun _ ↦ rfl⟩, fun x ↦ ?_⟩⟩,
    ⟨⟨⟨fun p ↦ p.1.1, fun _ ↦ rfl⟩, fun p ↦ ?_⟩⟩⟩
  · change (ce2Val i x || ce2Val j x) = ce2Val (ce2Or i j) x
    exact (hval x).symm
  · have hx : (p.1.2 : Fin 2) = p.1.1 := (eqSetoid_r _ _).mp p.2.symm
    change ce2Val (ce2Or i j) p.1.1 = (ce2Val i p.1.1 || ce2Val j p.1.2)
    rw [hx]
    exact hval p.1.1

private lemma ce2_pAnd (i j : Fin 2) :
    PartialFun.Equiv (ce2Family.partialFun (ce2And i j))
      (pAnd (ce2Family.partialFun i) (ce2Family.partialFun j)) := by
  have hval : ∀ x : Fin 2, ce2Val (ce2And i j) x = (ce2Val i x && ce2Val j x) := by
    intro x; fin_cases i <;> fin_cases j <;> fin_cases x <;> rfl
  refine ⟨⟨⟨⟨fun x ↦ ⟨(x, x), rfl⟩, fun _ ↦ rfl⟩, fun x ↦ ?_⟩⟩,
    ⟨⟨⟨fun p ↦ p.1.1, fun _ ↦ rfl⟩, fun p ↦ ?_⟩⟩⟩
  · change (ce2Val i x && ce2Val j x) = ce2Val (ce2And i j) x
    exact (hval x).symm
  · have hx : (p.1.2 : Fin 2) = p.1.1 := (eqSetoid_r _ _).mp p.2.symm
    change ce2Val (ce2And i j) p.1.1 = (ce2Val i p.1.1 && ce2Val j p.1.2)
    rw [hx]
    exact hval p.1.1

private lemma ce2_pDiff (i j : Fin 2) :
    PartialFun.Equiv (ce2Family.partialFun (ce2Diff i j))
      (pDiff (ce2Family.partialFun i) (ce2Family.partialFun j)) := by
  have hval : ∀ x : Fin 2, ce2Val (ce2Diff i j) x = (ce2Val i x && !(ce2Val j x)) := by
    intro x; fin_cases i <;> fin_cases j <;> fin_cases x <;> rfl
  refine ⟨⟨⟨⟨fun x ↦ ⟨(x, x), rfl⟩, fun _ ↦ rfl⟩, fun x ↦ ?_⟩⟩,
    ⟨⟨⟨fun p ↦ p.1.1, fun _ ↦ rfl⟩, fun p ↦ ?_⟩⟩⟩
  · change (ce2Val i x && !(ce2Val j x)) = ce2Val (ce2Diff i j) x
    exact (hval x).symm
  · have hx : (p.1.2 : Fin 2) = p.1.1 := (eqSetoid_r _ _).mp p.2.symm
    change ce2Val (ce2Diff i j) p.1.1 = (ce2Val i p.1.1 && !(ce2Val j p.1.2))
    rw [hx]
    exact hval p.1.1

private lemma in_deltaPos_ce2 (i x : Fin 2) :
    (∃ a : (delta (ce2Family.toSEPartialFun i)).pos.Carrier,
      (delta (ce2Family.toSEPartialFun i)).pos.toFun a ≈ x) ↔ ce2Val i x = true := by
  constructor
  · rintro ⟨a, ha⟩
    have ha' : (a.1 : Fin 2) = x := (eqSetoid_r _ _).mp ha
    exact ha' ▸ a.2
  · intro h
    let xDom : (ce2Family.toSEPartialFun i).1.dom.Carrier := x
    exact ⟨⟨xDom, h⟩, rfl⟩

private lemma in_deltaNeg_ce2 (i x : Fin 2) :
    (∃ b : (delta (ce2Family.toSEPartialFun i)).neg.Carrier,
      (delta (ce2Family.toSEPartialFun i)).neg.toFun b ≈ x) ↔ ce2Val i x = false := by
  constructor
  · rintro ⟨b, hb⟩
    have hb' : (b.1 : Fin 2) = x := (eqSetoid_r _ _).mp hb
    exact hb' ▸ b.2
  · intro h
    let xDom : (ce2Family.toSEPartialFun i).1.dom.Carrier := x
    exact ⟨⟨xDom, h⟩, rfl⟩

private lemma ce2_hB (i k : Fin 2) (B : ComplementedSubset.{0, 0} (Fin 2))
    (hk : (cAnd (delta (ce2Family.toSEPartialFun i)) B).Equiv
      (delta (ce2Family.toSEPartialFun k))) :
    (cDiff (delta (ce2Family.toSEPartialFun i)) B).Equiv
      (delta (ce2Family.toSEPartialFun (ce2Diff i k))) := by
  classical
  have hnot : ∀ x : Fin 2, ¬ ((∃ a : B.pos.Carrier, B.pos.toFun a = x) ∧
      (∃ b : B.neg.Carrier, B.neg.toFun b = x)) := by
    intro x ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    exact not_equiv_of_neq (B.apart a b) (ha.trans hb.symm)
  rw [ComplementedSubset.equiv_iff_subsetEquiv] at hk
  have hpos_iff : ∀ x : Fin 2,
      (ce2Val i x = true ∧ ∃ a : B.pos.Carrier, B.pos.toFun a = x) ↔
        ce2Val k x = true := fun x ↦ by
    have h1 := (subsetLE_iff_inSub.mp hk.1.1) x
    have h2 := (subsetLE_iff_inSub.mp hk.1.2) x
    simp only [cAnd_pos, exists_inter_equiv_iff, in_deltaPos_ce2] at h1 h2
    simp only [eqSetoid_r] at h1 h2
    exact ⟨h1, h2⟩
  have hneg_iff : ∀ x : Fin 2,
      ((ce2Val i x = true ∧ ∃ b : B.neg.Carrier, B.neg.toFun b = x) ∨
       (ce2Val i x = false ∧ ∃ a : B.pos.Carrier, B.pos.toFun a = x)) ∨
       (ce2Val i x = false ∧ ∃ b : B.neg.Carrier, B.neg.toFun b = x) ↔
        ce2Val k x = false := fun x ↦ by
    have h1 := (subsetLE_iff_inSub.mp hk.2.1) x
    have h2 := (subsetLE_iff_inSub.mp hk.2.2) x
    simp only [cAnd_neg, exists_union_equiv_iff, exists_inter_equiv_iff,
      in_deltaPos_ce2, in_deltaNeg_ce2] at h1 h2
    simp only [eqSetoid_r] at h1 h2
    exact ⟨h1, h2⟩
  have hdom0 : (∃ a : B.pos.Carrier, B.pos.toFun a = 0) ∨
      (∃ b : B.neg.Carrier, B.neg.toFun b = 0) := by
    have hi0 : ce2Val i 0 = false := by fin_cases i <;> rfl
    have hk0 : ce2Val k 0 = false := by fin_cases k <;> rfl
    rcases (hneg_iff 0).mpr hk0 with (⟨hi1, _⟩ | ⟨_, ha⟩) | ⟨_, hb⟩
    · exact False.elim (Bool.noConfusion (hi0.symm.trans hi1))
    · exact Or.inl ha
    · exact Or.inr hb
  have hdom1 : (∃ a : B.pos.Carrier, B.pos.toFun a = 1) ∨
      (∃ b : B.neg.Carrier, B.neg.toFun b = 1) := by
    by_cases h1 : ce2Val k 1 = true
    · exact Or.inl ((hpos_iff 1).mpr h1).2
    · rcases (hneg_iff 1).mpr (Bool.eq_false_iff.mpr h1) with (⟨_, hb⟩ | ⟨_, ha⟩) | ⟨_, hb⟩
      · exact Or.inr hb
      · exact Or.inl ha
      · exact Or.inr hb
  have hval1 : k = 1 ↔ (i = 1 ∧ ∃ a : B.pos.Carrier, B.pos.toFun a = 1) := by
    have hp1 := hpos_iff 1
    constructor
    · rintro rfl
      obtain ⟨hi1, ha1⟩ := hp1.mpr rfl
      refine ⟨?_, ha1⟩
      fin_cases i <;> simp_all [ce2Val]
    · rintro ⟨rfl, ha1⟩
      have hk1 : ce2Val k 1 = true := hp1.mp ⟨rfl, ha1⟩
      fin_cases k <;> simp_all [ce2Val]
  rw [ComplementedSubset.equiv_iff_subsetEquiv]
  refine ⟨subsetEquiv_of_forall_iff fun x ↦ ?_, subsetEquiv_of_forall_iff fun x ↦ ?_⟩
  · simp only [cDiff_pos, exists_inter_equiv_iff, in_deltaPos_ce2]
    simp only [eqSetoid_r]
    fin_cases x
    · constructor
      · rintro ⟨hi, _⟩
        have hi0 : ce2Val i 0 = false := by fin_cases i <;> rfl
        exact False.elim (Bool.noConfusion (hi.symm.trans hi0))
      · intro hd
        have hd0 : ce2Val (ce2Diff i k) 0 = false := by fin_cases i <;> fin_cases k <;> rfl
        exact False.elim (Bool.noConfusion (hd.symm.trans hd0))
    · constructor
      · rintro ⟨hi, hb⟩
        have hi1 : i = 1 := by fin_cases i <;> simp_all [ce2Val]
        have hk0 : k = 0 := by
          by_contra hk1
          have hk1' : k = 1 := by fin_cases k <;> simp_all
          exact hnot 1 ⟨(hval1.mp hk1').2, hb⟩
        subst hi1 hk0
        rfl
      · intro hd
        have hik : i = 1 ∧ k = 0 := by
          fin_cases i <;> fin_cases k <;> simp_all [ce2Val, ce2Diff]
        obtain ⟨rfl, rfl⟩ := hik
        rcases hdom1 with haB | hbB
        · exact False.elim (Fin.zero_ne_one (hval1.mpr ⟨rfl, haB⟩))
        · exact ⟨rfl, hbB⟩
  · simp only [cDiff_neg, exists_union_equiv_iff, exists_inter_equiv_iff,
      in_deltaPos_ce2, in_deltaNeg_ce2]
    simp only [eqSetoid_r]
    fin_cases x
    · refine ⟨fun _ ↦ by fin_cases i <;> fin_cases k <;> rfl, fun _ ↦ ?_⟩
      have hi0 : ce2Val i 0 = false := by fin_cases i <;> rfl
      rcases hdom0 with haB | hbB
      · exact Or.inr ⟨hi0, haB⟩
      · exact Or.inl (Or.inr ⟨hi0, hbB⟩)
    · constructor
      · rintro ((⟨hi, haB⟩ | ⟨hi, _⟩) | ⟨hi, _⟩)
        · have hi1 : i = 1 := by fin_cases i <;> simp_all [ce2Val]
          subst hi1
          have hk1 := hval1.mpr ⟨rfl, haB⟩
          subst hk1
          rfl
        · have hi0 : i = 0 := by fin_cases i <;> simp_all [ce2Val]
          subst hi0
          rfl
        · have hi0 : i = 0 := by fin_cases i <;> simp_all [ce2Val]
          subst hi0
          rfl
      · intro hd
        have hik : i = 0 ∨ (i = 1 ∧ k = 1) := by
          fin_cases i <;> fin_cases k <;> simp_all [ce2Val, ce2Diff]
        rcases hik with rfl | ⟨rfl, rfl⟩
        · rcases hdom1 with haB | hbB
          · exact Or.inr ⟨rfl, haB⟩
          · exact Or.inl (Or.inr ⟨rfl, hbB⟩)
        · exact Or.inl (Or.inl ⟨rfl, (hval1.mp rfl).2⟩)

private lemma ce2_not_pms3 :
    ∃ (Λ : PartialFunFamily.{0, 0, 0, 0} (Fin 2) (Fin 2) Bool)
      (hse : Λ.IsStronglyExtensional)
      (orOp andOp diffOp : Fin 2 → Fin 2 → Fin 2) (mu : Fin 2 → ℝ),
      (∀ i j, PartialFun.Equiv (Λ.partialFun (orOp i j)) (pOr (Λ.partialFun i) (Λ.partialFun j))) ∧
      (∀ i j, PartialFun.Equiv (Λ.partialFun (andOp i j))
        (pAnd (Λ.partialFun i) (Λ.partialFun j))) ∧
      (∀ i j, PartialFun.Equiv (Λ.partialFun (diffOp i j))
        (pDiff (Λ.partialFun i) (Λ.partialFun j))) ∧
      (∀ (i k : Fin 2) (B : ComplementedSubset.{0, 0} (Fin 2)),
        (cAnd (delta (@PartialFunFamily.toSEPartialFun _ _ _ _ _ _ _ _ Λ hse i)) B).Equiv
          (delta (@PartialFunFamily.toSEPartialFun _ _ _ _ _ _ _ _ Λ hse k)) →
        (cDiff (delta (@PartialFunFamily.toSEPartialFun _ _ _ _ _ _ _ _ Λ hse i)) B).Equiv
          (delta (@PartialFunFamily.toSEPartialFun _ _ _ _ _ _ _ _ Λ hse (diffOp i k)))) ∧
      (∀ i : Fin 2, ∃ a : (Λ.domFamily.subset i).Carrier, (Λ.domFamily.subset i).toFun a ≈ 0) ∧
      (∀ (i : Fin 2) (a : (Λ.domFamily.subset i).Carrier),
        (Λ.domFamily.subset i).toFun a ≈ 0 → mu i = if Λ.apply i a = true then 1 else 0) ∧
      Λ.IsPartialFunSet ∧ ¬ ∃ i : Fin 2, 0 < mu i := by
  refine ⟨ce2Family, inferInstance, ce2Or, ce2And, ce2Diff,
    (fun i ↦ if ce2Val i 0 = true then 1 else 0), ce2_pOr, ce2_pAnd, ce2_pDiff, ce2_hB,
    (fun i ↦ ⟨(show (ce2Family.domFamily.subset i).Carrier from (0 : Fin 2)), rfl⟩),
    (fun i a ha ↦ by
      let zeroFin : Fin 2 := 0
      have ha0 : (a : Fin 2) = zeroFin := (eqSetoid_r _ _).mp ha
      change (if ce2Val i 0 = true then (1 : ℝ) else 0) =
        if ce2Val i (a : Fin 2) = true then 1 else 0
      rw [ha0]), inferInstance, ?_⟩
  rintro ⟨i, hi⟩
  have h0 : ce2Val i 0 = false := by fin_cases i <;> rfl
  dsimp only at hi
  rw [h0] at hi
  norm_num at hi

end Dirac2Counterexample2

/-- Counterexample to Proposition 6.7 without `(PMS_3)` positivity: on `X = Fin 2` with
`I = Fin 2`, `x₀ = 0`, `f_0 = (false, false)` and `f_1 = (false, true)`, all hypotheses of
Proposition 6.7 plus `PartialFunFamily.IsPartialFunSet` hold (including the `B`-difference
hypothesis for every `B : ComplementedSubset (Fin 2)`), yet `¬ ∃ i, 0 < mu i`. -/
theorem dirac2_counterexample_not_pms3 :
    ∃ (Λ : @PartialFunFamily.{0, 0, 0, 0} (Fin 2) (Fin 2) Bool
        (eqSetoid (Fin 2)) (eqSetoid (Fin 2)) _)
      (hse : @PartialFunFamily.IsStronglyExtensional (Fin 2) (Fin 2) Bool
        (eqSetoid (Fin 2)) (eqSetoid (Fin 2)) _ (neInequality (Fin 2)) _ Λ)
      (orOp andOp diffOp : Fin 2 → Fin 2 → Fin 2) (mu : Fin 2 → ℝ),
      (∀ i j : Fin 2, @PartialFun.Equiv (Fin 2) Bool (eqSetoid (Fin 2)) _
        (@PartialFunFamily.partialFun (Fin 2) (Fin 2) Bool
          (eqSetoid (Fin 2)) (eqSetoid (Fin 2)) _ Λ (orOp i j))
        (@pOr (Fin 2) (eqSetoid (Fin 2))
          (@PartialFunFamily.partialFun (Fin 2) (Fin 2) Bool
            (eqSetoid (Fin 2)) (eqSetoid (Fin 2)) _ Λ i)
          (@PartialFunFamily.partialFun (Fin 2) (Fin 2) Bool
            (eqSetoid (Fin 2)) (eqSetoid (Fin 2)) _ Λ j))) ∧
      (∀ i j : Fin 2, @PartialFun.Equiv (Fin 2) Bool (eqSetoid (Fin 2)) _
        (@PartialFunFamily.partialFun (Fin 2) (Fin 2) Bool
          (eqSetoid (Fin 2)) (eqSetoid (Fin 2)) _ Λ (andOp i j))
        (@pAnd (Fin 2) (eqSetoid (Fin 2))
          (@PartialFunFamily.partialFun (Fin 2) (Fin 2) Bool
            (eqSetoid (Fin 2)) (eqSetoid (Fin 2)) _ Λ i)
          (@PartialFunFamily.partialFun (Fin 2) (Fin 2) Bool
            (eqSetoid (Fin 2)) (eqSetoid (Fin 2)) _ Λ j))) ∧
      (∀ i j : Fin 2, @PartialFun.Equiv (Fin 2) Bool (eqSetoid (Fin 2)) _
        (@PartialFunFamily.partialFun (Fin 2) (Fin 2) Bool
          (eqSetoid (Fin 2)) (eqSetoid (Fin 2)) _ Λ (diffOp i j))
        (@pDiff (Fin 2) (eqSetoid (Fin 2))
          (@PartialFunFamily.partialFun (Fin 2) (Fin 2) Bool
            (eqSetoid (Fin 2)) (eqSetoid (Fin 2)) _ Λ i)
          (@PartialFunFamily.partialFun (Fin 2) (Fin 2) Bool
            (eqSetoid (Fin 2)) (eqSetoid (Fin 2)) _ Λ j))) ∧
      (∀ (i k : Fin 2) (B : @ComplementedSubset.{0, 0} (Fin 2) (eqSetoid (Fin 2))
        (neInequality (Fin 2))),
        @ComplementedSubset.Equiv (Fin 2) (eqSetoid (Fin 2)) (neInequality (Fin 2))
          (@cAnd (Fin 2) (eqSetoid (Fin 2)) (neInequality (Fin 2))
            (@delta (Fin 2) (eqSetoid (Fin 2)) (neInequality (Fin 2))
              (@PartialFunFamily.toSEPartialFun (Fin 2) (Fin 2) Bool
                (eqSetoid (Fin 2)) (eqSetoid (Fin 2)) _ (neInequality (Fin 2)) _ Λ hse i)) B)
          (@delta (Fin 2) (eqSetoid (Fin 2)) (neInequality (Fin 2))
            (@PartialFunFamily.toSEPartialFun (Fin 2) (Fin 2) Bool
              (eqSetoid (Fin 2)) (eqSetoid (Fin 2)) _ (neInequality (Fin 2)) _ Λ hse k)) →
        @ComplementedSubset.Equiv (Fin 2) (eqSetoid (Fin 2)) (neInequality (Fin 2))
          (@cDiff (Fin 2) (eqSetoid (Fin 2)) (neInequality (Fin 2))
            (@delta (Fin 2) (eqSetoid (Fin 2)) (neInequality (Fin 2))
              (@PartialFunFamily.toSEPartialFun (Fin 2) (Fin 2) Bool
                (eqSetoid (Fin 2)) (eqSetoid (Fin 2)) _ (neInequality (Fin 2)) _ Λ hse i)) B)
          (@delta (Fin 2) (eqSetoid (Fin 2)) (neInequality (Fin 2))
            (@PartialFunFamily.toSEPartialFun (Fin 2) (Fin 2) Bool
              (eqSetoid (Fin 2)) (eqSetoid (Fin 2)) _ (neInequality (Fin 2)) _ Λ hse
              (diffOp i k)))) ∧
      (∀ i : Fin 2, ∃ a :
          @BishopSubset.Carrier (Fin 2) (eqSetoid (Fin 2))
            (@SubsetFamily.subset (Fin 2) (Fin 2) (eqSetoid (Fin 2)) (eqSetoid (Fin 2))
              (@PartialFunFamily.domFamily (Fin 2) (Fin 2) Bool
                (eqSetoid (Fin 2)) (eqSetoid (Fin 2)) _ Λ) i),
        (eqSetoid (Fin 2)).r (@BishopSubset.toFun (Fin 2) (eqSetoid (Fin 2))
          (@SubsetFamily.subset (Fin 2) (Fin 2) (eqSetoid (Fin 2)) (eqSetoid (Fin 2))
            (@PartialFunFamily.domFamily (Fin 2) (Fin 2) Bool
              (eqSetoid (Fin 2)) (eqSetoid (Fin 2)) _ Λ) i) a) 0) ∧
      (∀ (i : Fin 2) (a :
          @BishopSubset.Carrier (Fin 2) (eqSetoid (Fin 2))
            (@SubsetFamily.subset (Fin 2) (Fin 2) (eqSetoid (Fin 2)) (eqSetoid (Fin 2))
              (@PartialFunFamily.domFamily (Fin 2) (Fin 2) Bool
                (eqSetoid (Fin 2)) (eqSetoid (Fin 2)) _ Λ) i)),
        (eqSetoid (Fin 2)).r (@BishopSubset.toFun (Fin 2) (eqSetoid (Fin 2))
          (@SubsetFamily.subset (Fin 2) (Fin 2) (eqSetoid (Fin 2)) (eqSetoid (Fin 2))
            (@PartialFunFamily.domFamily (Fin 2) (Fin 2) Bool
              (eqSetoid (Fin 2)) (eqSetoid (Fin 2)) _ Λ) i) a) 0 →
        mu i = if @PartialFunFamily.apply (Fin 2) (Fin 2) Bool
            (eqSetoid (Fin 2)) (eqSetoid (Fin 2)) _ Λ i a = true then 1 else 0) ∧
      @PartialFunFamily.IsPartialFunSet (Fin 2) (Fin 2) Bool
        (eqSetoid (Fin 2)) (eqSetoid (Fin 2)) _ Λ ∧
      ¬ ∃ i : Fin 2, 0 < mu i :=
  ce2_not_pms3

section DiracPartialWitness

private local instance instSetoidFin2DiracW : Setoid (Fin 2) := eqSetoid (Fin 2)
private local instance instInequalityFin2DiracW : Inequality (Fin 2) := neInequality (Fin 2)

private def fin2PartialBoolFamily : PartialFunFamily.{0, 0, 0, 0} (Fin 2) (Fin 2) Bool where
  domFamily := SubsetFamily.constFamily (Fin 2) (Fin 2)
    (BishopSubset.ofPred (fun x : Fin 2 ↦ x = 0))
  apply i _ := decide (i = 1)
  apply_map_equiv _ {_ _} _ := rfl
  apply_trans {i j} h _ := by
    have hij : i = j := (eqSetoid_r i j).mp h
    subst hij
    rfl

private instance instIsStronglyExtensionalFin2PartialBool :
    fin2PartialBoolFamily.IsStronglyExtensional where
  se' _ a b hab := by
    obtain ⟨a, ha⟩ := a; obtain ⟨b, hb⟩ := b
    have h0 : (⟨a, ha⟩ : { x : Fin 2 // x = 0 }) = ⟨b, hb⟩ := Subtype.ext (ha.trans hb.symm)
    rw [h0] at hab
    exact False.elim ((neq_bool_iff _ _).mp hab rfl)

private instance instIsPartialFunSetFin2PartialBool :
    fin2PartialBoolFamily.IsPartialFunSet where
  inj_equiv {i j} h := by
    obtain ⟨e⟩ := h.1
    let z : (fin2PartialBoolFamily.partialFun i).dom.Carrier := (⟨0, rfl⟩ : { x : Fin 2 // x = 0 })
    have hc : decide (j = 1) = decide (i = 1) := (equiv_bool_iff _ _).mp (e.comm z)
    fin_cases i <;> fin_cases j <;> simp_all

private def fin2PBoolOr (i j : Fin 2) : Fin 2 := if i = 1 || j = 1 then 1 else 0
private def fin2PBoolAnd (i j : Fin 2) : Fin 2 := if i = 1 && j = 1 then 1 else 0
private def fin2PBoolDiff (i j : Fin 2) : Fin 2 := if i = 1 && j = 0 then 1 else 0

private lemma fin2PBool_equiv_binOp (op : Bool → Bool → Bool) (opIdx : Fin 2 → Fin 2 → Fin 2)
    (hop : ∀ i j : Fin 2, decide (opIdx i j = 1) = op (decide (i = 1)) (decide (j = 1)))
    (i j : Fin 2) :
    PartialFun.Equiv (fin2PartialBoolFamily.partialFun (opIdx i j))
      ⟨(fin2PartialBoolFamily.partialFun i).dom.inter (fin2PartialBoolFamily.partialFun j).dom,
        fun p ↦ op ((fin2PartialBoolFamily.partialFun i).toFun p.1.1)
          ((fin2PartialBoolFamily.partialFun j).toFun p.1.2),
        fun _ ↦ rfl⟩ := by
  let z : (BishopSubset.ofPred (fun x : Fin 2 ↦ x = 0)).Carrier := ⟨0, rfl⟩
  refine ⟨⟨⟨⟨fun _ ↦ ⟨(z, z), rfl⟩, fun a ↦ (eqSetoid_r _ _).mpr a.2.symm⟩, fun _ ↦ ?_⟩⟩,
    ⟨⟨⟨fun _ ↦ z, fun p ↦ ?_⟩, fun _ ↦ ?_⟩⟩⟩
  · exact (equiv_bool_iff _ _).mpr (hop i j).symm
  · exact (eqSetoid_r _ _).mpr p.1.1.2.symm
  · exact (equiv_bool_iff _ _).mpr (hop i j)

private lemma fin2PBool_hB (i k : Fin 2) (B : ComplementedSubset.{0, 0} (Fin 2))
    (hk : (cAnd (delta (fin2PartialBoolFamily.toSEPartialFun i)) B).Equiv
      (delta (fin2PartialBoolFamily.toSEPartialFun k))) :
    (cDiff (delta (fin2PartialBoolFamily.toSEPartialFun i)) B).Equiv
      (delta (fin2PartialBoolFamily.toSEPartialFun (fin2PBoolDiff i k))) := by
  classical
  let z : (BishopSubset.ofPred (fun x : Fin 2 ↦ x = 0)).Carrier := ⟨0, rfl⟩
  have inPos_d : ∀ (j x : Fin 2),
      (∃ a : (delta (fin2PartialBoolFamily.toSEPartialFun j)).pos.Carrier,
        (delta (fin2PartialBoolFamily.toSEPartialFun j)).pos.toFun a ≈ x) ↔
      x = 0 ∧ decide (j = 1) = true := fun j x ↦
    ⟨fun ⟨⟨a, ha⟩, hax⟩ ↦ ⟨(eqSetoid_r _ _).mp (Setoid.trans (Setoid.symm hax) a.2), ha⟩,
     fun ⟨hx0, hv⟩ ↦ ⟨⟨z, hv⟩, hx0 ▸ (Setoid.refl _ : z.1 ≈ z.1)⟩⟩
  have inNeg_d : ∀ (j x : Fin 2),
      (∃ b : (delta (fin2PartialBoolFamily.toSEPartialFun j)).neg.Carrier,
        (delta (fin2PartialBoolFamily.toSEPartialFun j)).neg.toFun b ≈ x) ↔
      x = 0 ∧ decide (j = 1) = false := fun j x ↦
    ⟨fun ⟨⟨b, hb⟩, hbx⟩ ↦ ⟨(eqSetoid_r _ _).mp (Setoid.trans (Setoid.symm hbx) b.2), hb⟩,
     fun ⟨hx0, hv⟩ ↦ ⟨⟨z, hv⟩, hx0 ▸ (Setoid.refl _ : z.1 ≈ z.1)⟩⟩
  let bp0 := ∃ a : B.pos.Carrier, B.pos.toFun a ≈ 0
  let bn0 := ∃ b : B.neg.Carrier, B.neg.toFun b ≈ 0
  have hnot0 : ¬ (bp0 ∧ bn0) := fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ↦
    not_equiv_of_neq (B.apart a b) (Setoid.trans ha (Setoid.symm hb))
  rw [ComplementedSubset.equiv_iff_subsetEquiv] at hk
  have hp0 : (decide (i = 1) = true ∧ bp0) ↔ decide (k = 1) = true := by
    have h1 := (subsetLE_iff_inSub.mp hk.1.1) 0; have h2 := (subsetLE_iff_inSub.mp hk.1.2) 0
    simp only [cAnd_pos, exists_inter_equiv_iff, inPos_d, true_and] at h1 h2; exact ⟨h1, h2⟩
  have hn0 : ((decide (i = 1) = true ∧ bn0) ∨ (decide (i = 1) = false ∧ bp0)) ∨
      (decide (i = 1) = false ∧ bn0) ↔ decide (k = 1) = false := by
    have h1 := (subsetLE_iff_inSub.mp hk.2.1) 0; have h2 := (subsetLE_iff_inSub.mp hk.2.2) 0
    simp only [cAnd_neg, exists_union_equiv_iff, exists_inter_equiv_iff,
      inPos_d, inNeg_d, true_and] at h1 h2
    exact ⟨h1, h2⟩
  rw [ComplementedSubset.equiv_iff_subsetEquiv]
  refine ⟨subsetEquiv_of_forall_iff fun x ↦ ?_, subsetEquiv_of_forall_iff fun x ↦ ?_⟩
  · simp only [cDiff_pos, exists_inter_equiv_iff, inPos_d]
    rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl
    · simp only [true_and]
      change (decide (i = 1) = true ∧ bn0) ↔ decide (fin2PBoolDiff i k = 1) = true
      fin_cases i <;> fin_cases k <;> simp_all [fin2PBoolDiff]
    · simp
  · simp only [cDiff_neg, exists_union_equiv_iff, exists_inter_equiv_iff, inPos_d, inNeg_d]
    rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl
    · simp only [true_and]
      change ((decide (i = 1) = true ∧ bp0) ∨ (decide (i = 1) = false ∧ bn0)) ∨
        (decide (i = 1) = false ∧ bp0) ↔ decide (fin2PBoolDiff i k = 1) = false
      fin_cases i <;> fin_cases k <;> simp_all [fin2PBoolDiff]; tauto
    · simp

private lemma diracPartialPreMeasure_witness :
    ∃ (M : PreMeasureSpace.{0, 0, 0} (Fin 2) (Fin 2)) (i j : Fin 2),
      0 < M.mu i ∧ M.mu j = 0 ∧ ¬ (M.family.complSubset i).IsTotal := by
  let z : (BishopSubset.ofPred (fun x : Fin 2 ↦ x = 0)).Carrier := ⟨0, rfl⟩
  have hx0 : ∀ i : Fin 2, ∃ a : (fin2PartialBoolFamily.domFamily.subset i).Carrier,
      (fin2PartialBoolFamily.domFamily.subset i).toFun a ≈ (0 : Fin 2) := fun _ ↦ ⟨z, rfl⟩
  let hpos : ∃ i : Fin 2, ∃ a : (fin2PartialBoolFamily.domFamily.subset i).Carrier,
      (fin2PartialBoolFamily.domFamily.subset i).toFun a ≈ (0 : Fin 2) ∧
      fin2PartialBoolFamily.apply i a = true :=
    ⟨1, z, rfl, rfl⟩
  let hor := fin2PBool_equiv_binOp (· || ·) fin2PBoolOr
    (fun a b ↦ by fin_cases a <;> fin_cases b <;> rfl)
  let hand := fin2PBool_equiv_binOp (· && ·) fin2PBoolAnd
    (fun a b ↦ by fin_cases a <;> fin_cases b <;> rfl)
  let hdiff := fin2PBool_equiv_binOp (fun a b ↦ a && !b) fin2PBoolDiff
    (fun a b ↦ by fin_cases a <;> fin_cases b <;> rfl)
  let M := diracPartialPreMeasure fin2PartialBoolFamily fin2PBoolOr fin2PBoolAnd fin2PBoolDiff
    hor hand hdiff fin2PBool_hB (0 : Fin 2) hx0 hpos
  refine ⟨M, 1, 0, ?_, ?_, ?_⟩
  · have hmu1 := diracPartialPreMeasure_mu_eq_of_equiv fin2PartialBoolFamily fin2PBoolOr
      fin2PBoolAnd fin2PBoolDiff hor hand hdiff fin2PBool_hB (0 : Fin 2) hx0 hpos
      (i := 1) (a := z) rfl
    change (0 : ℝ) < M.mu 1
    rw [hmu1]
    simp [fin2PartialBoolFamily]
  · have hmu0 := diracPartialPreMeasure_mu_eq_of_equiv fin2PartialBoolFamily fin2PBoolOr
      fin2PBoolAnd fin2PBoolDiff hor hand hdiff fin2PBool_hB (0 : Fin 2) hx0 hpos
      (i := 0) (a := z) rfl
    change M.mu 0 = 0
    rw [hmu0]
    simp [fin2PartialBoolFamily]
  · intro htot
    obtain ⟨e⟩ := htot.1
    have hcomm := (eqSetoid_r _ _).mp (e.comm (1 : Fin 2))
    rcases he1 : e.toFun (1 : Fin 2) with a | b
    · rw [he1] at hcomm
      have h01 : (0 : Fin 2) = 1 := a.1.2.symm.trans hcomm
      exact absurd h01 (by decide)
    · rw [he1] at hcomm
      have h01 : (0 : Fin 2) = 1 := b.1.2.symm.trans hcomm
      exact absurd h01 (by decide)

end DiracPartialWitness

/-- Non-vacuity witness for `diracPartialPreMeasure` (repaired Proposition 6.7) on a genuinely
partial (non-total) strongly extensional Boolean partial function set: `fin2PartialBoolFamily`
over `Fin 2` supported on `{0}` and concentrated at `0` yields a `PreMeasureSpace` with
non-total complemented subset at index `1` and positive measure `M.mu 1 = 1`. -/
theorem diracPartialPreMeasure_nontrivial_partial :
    ∃ (M : @PreMeasureSpace.{0, 0, 0} (Fin 2) (Fin 2)
        (eqSetoid (Fin 2)) (neInequality (Fin 2)) (eqSetoid (Fin 2)) ⟨0⟩)
      (i j : Fin 2),
      0 < (@PreMeasureSpace.mu (Fin 2) (Fin 2)
          (eqSetoid (Fin 2)) (neInequality (Fin 2)) (eqSetoid (Fin 2)) ⟨0⟩ M i) ∧
      (@PreMeasureSpace.mu (Fin 2) (Fin 2)
          (eqSetoid (Fin 2)) (neInequality (Fin 2)) (eqSetoid (Fin 2)) ⟨0⟩ M j) = 0 ∧
      ¬ @ComplementedSubset.IsTotal (Fin 2) (eqSetoid (Fin 2)) (neInequality (Fin 2))
          (@ComplementedFamily.complSubset (Fin 2) (Fin 2)
            (eqSetoid (Fin 2)) (eqSetoid (Fin 2)) (neInequality (Fin 2))
            (@PreMeasureSpace.family (Fin 2) (Fin 2)
              (eqSetoid (Fin 2)) (neInequality (Fin 2)) (eqSetoid (Fin 2)) ⟨0⟩ M) i) :=
  diracPartialPreMeasure_witness

end Papers.arxiv_2207_08684.BishopMeasure
