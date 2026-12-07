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

public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Papers.arxiv_2207_08684.ComplementedFamily

/-!
# Real-Valued Partial Functions and Pre-Integration Spaces

This module formalizes Section 7 and the core definitions and operational properties of Section 8
of Petrakis and Zeuner, *Pre-measure spaces and pre-integration spaces in predicative Bishop-Cheng
measure theory*: the real numbers as a discrete tight set with inequality, operations on
real-valued partial functions, `ℕ+`-indexed subsequences and ordinary sequential series
(`HasSeriesSum`, `seriesSum`) of partial functions, and the definition and basic congruence
theory of pre-integration spaces.

## Main declarations

- `Papers.arxiv_2207_08684.BishopMeasure.instSetoidPNat`,
  `Papers.arxiv_2207_08684.BishopMeasure.instSetoidReal`,
  `Papers.arxiv_2207_08684.BishopMeasure.realInequality`,
  `Papers.arxiv_2207_08684.BishopMeasure.instInequalityReal`,
  `Papers.arxiv_2207_08684.BishopMeasure.instIsDiscreteReal`,
  `Papers.arxiv_2207_08684.BishopMeasure.instIsTightReal`
- `Papers.arxiv_2207_08684.BishopMeasure.pAbs`, `Papers.arxiv_2207_08684.BishopMeasure.pSmul`,
  `Papers.arxiv_2207_08684.BishopMeasure.pAdd`, `Papers.arxiv_2207_08684.BishopMeasure.pMul`,
  `Papers.arxiv_2207_08684.BishopMeasure.pMin`, `Papers.arxiv_2207_08684.BishopMeasure.pMax`,
  `Papers.arxiv_2207_08684.BishopMeasure.pConst`,
  `Papers.arxiv_2207_08684.BishopMeasure.pMinConst`,
  `Papers.arxiv_2207_08684.BishopMeasure.pSub`, and their `StronglyExtPartialFun` counterparts
  `Papers.arxiv_2207_08684.BishopMeasure.seAbs`,
  `Papers.arxiv_2207_08684.BishopMeasure.seSmul`,
  `Papers.arxiv_2207_08684.BishopMeasure.seAdd`,
  `Papers.arxiv_2207_08684.BishopMeasure.seMul`,
  `Papers.arxiv_2207_08684.BishopMeasure.seMin`,
  `Papers.arxiv_2207_08684.BishopMeasure.seMax`,
  `Papers.arxiv_2207_08684.BishopMeasure.seConst`,
  `Papers.arxiv_2207_08684.BishopMeasure.seMinConst`,
  `Papers.arxiv_2207_08684.BishopMeasure.seSub`
- `Papers.arxiv_2207_08684.BishopMeasure.PartialFun.IsNonneg`,
  `Papers.arxiv_2207_08684.BishopMeasure.partialFun_real_le_iff`,
  `Papers.arxiv_2207_08684.BishopMeasure.partialFun_real_equiv_iff`,
  `Papers.arxiv_2207_08684.BishopMeasure.exists_eq_of_le`
- `Papers.arxiv_2207_08684.BishopMeasure.SubsetFamily.subseq`,
  `Papers.arxiv_2207_08684.BishopMeasure.PartialFunFamily.subseq`,
  `Papers.arxiv_2207_08684.BishopMeasure.HasSeriesSum`,
  `Papers.arxiv_2207_08684.BishopMeasure.seriesSum`,
  `Papers.arxiv_2207_08684.BishopMeasure.sigmaDomain`,
  `Papers.arxiv_2207_08684.BishopMeasure.sigmaPartialFun`,
  `Papers.arxiv_2207_08684.BishopMeasure.sigmaPartialFun_isStronglyExtensional`
- `Papers.arxiv_2207_08684.BishopMeasure.PreIntegrationSpace`,
  `Papers.arxiv_2207_08684.BishopMeasure.PreIntegrationSpace.UnrepairedPIS5`,
  `Papers.arxiv_2207_08684.BishopMeasure.PreIntegrationSpace.cutOp`,
  `Papers.arxiv_2207_08684.BishopMeasure.PreIntegrationSpace.subOp`

## Source correspondence

`PetrakisZeuner.tex` (Sections 7–8, lines 2145–2473):
- Definition 7.1 (lines 2155–2189): `realInequality`, `real_neq_def`, `real_neq_iff`, `pAbs`,
  `pSmul`, `pAdd`, `pMul`, `pMin`, `pMax`, `pConst`, `pMinConst`, `pSub`, `p*_isSE`, `se*`.
- Definition 7.2 (lines 2229–2243): `SubsetFamily.subseq`, `PartialFunFamily.subseq`.
- Definition 7.3 (lines 2260–2269): `HasSeriesSum`, `seriesSum`, `sigmaDomain`,
  `sigmaPartialFun`.
- Proposition 7.4 (lines 2282–2305): `sigmaPartialFun_isStronglyExtensional`.
- Definition 8.2 (lines 2425–2473): `PreIntegrationSpace`, `cutOp`, `subOp`, and the congruence
  and operational laws `smulOp_congr`, `addOp_congr`, `absOp_congr`, `cutOneOp_congr`,
  `cutOp_congr`, `subOp_congr`, `pis_cutOp_fun`, `pis_sub_fun`, `pis_sub_int`, `pis7_tendsto`,
  `pis8_tendsto`.

## Formalization Notes

In Definition 8.2 (`PetrakisZeuner.tex:2449-2456`), the continuity axiom `(PIS_5)` as printed
omits the non-negativity assumption on the sequence `κ : ℕ+ → I` (even though the informal
Bishop-Cheng axiom `(BCIS_2)` in Definition 8.1 at `PetrakisZeuner.tex:2366-2368` requires
non-negative functions). `PreIntegrationSpace.pis5` includes the repaired hypothesis
`∀ n : ℕ+, (family.partialFun (κ n)).IsNonneg`, while `PreIntegrationSpace.UnrepairedPIS5`
preserves the literal unrepaired sequential-series condition (`HasSeriesSum`) for counterexample
verification.
-/

public section

namespace Papers.arxiv_2207_08684.BishopMeasure

open scoped Papers.arxiv_2207_08684.BishopMeasure

universe uᵢ u v v' v₁ v₂ v₃ v₄ w

/-! ### 1. Real Numbers and Positive Naturals as Bishop Sets -/

/-- Scoped equality setoid instance on `ℕ+`. -/
scoped instance instSetoidPNat : Setoid ℕ+ := eqSetoid ℕ+

/-- Equivalence on `ℕ+` coincides with propositional equality. -/
@[grind =] lemma pnat_equiv_iff (n m : ℕ+) : (n ≈ m) ↔ n = m := Iff.rfl

/-- Scoped equality setoid instance on `ℝ`. -/
scoped instance instSetoidReal : Setoid ℝ := eqSetoid ℝ

/-- The standard tight inequality `a < b ∨ b < a` on `(ℝ, eqSetoid ℝ)`. -/
@[expose, instance_reducible]
noncomputable def realInequality : @Inequality ℝ (eqSetoid ℝ) where
  rel := { p : ℝ × ℝ | p.1 < p.2 ∨ p.2 < p.1 }
  symm' h := h.symm
  not_of_equiv' h hne := lt_or_lt_iff_ne.mp hne ((eqSetoid_r _ _).mp h)
  respects' hx hy h := by
    have hx' : _ = _ := (eqSetoid_r _ _).mp hx
    have hy' : _ = _ := (eqSetoid_r _ _).mp hy
    rwa [← hx', ← hy']

/-- Scoped inequality instance on `ℝ`. -/
noncomputable scoped instance instInequalityReal : Inequality ℝ := realInequality

/-- Equivalence on `ℝ` coincides with propositional equality. -/
@[grind =] lemma real_equiv_iff (a b : ℝ) : (a ≈ b) ↔ a = b := Iff.rfl

/-- Definitional unfolding of `≢` on `ℝ` as `a < b ∨ b < a`. -/
lemma real_neq_def (a b : ℝ) : (a ≢ b) ↔ a < b ∨ b < a := by
  rw [neq_def]; rfl

/-- Inequality `≢` on `ℝ` coincides with `≠`. -/
@[simp, grind =] lemma real_neq_iff (a b : ℝ) : (a ≢ b) ↔ a ≠ b := by
  rw [real_neq_def]; exact lt_or_lt_iff_ne

/-- Scoped discreteness instance on `ℝ` induced by `lt_trichotomy`. -/
scoped instance instIsDiscreteReal : IsDiscrete ℝ where
  discrete' a b := by
    rcases lt_trichotomy a b with h | h | h
    · exact Or.inr ((real_neq_def a b).mpr (Or.inl h))
    · exact Or.inl ((real_equiv_iff a b).mpr h)
    · exact Or.inr ((real_neq_def a b).mpr (Or.inr h))

/-- Scoped tightness instance on `ℝ`. -/
scoped instance instIsTightReal : IsTight ℝ := isTight_of_isDiscrete

/-! ### 2. Operations on Real-Valued Partial Functions -/

section ConstPartialFun

/-- The total constant partial function `x ↦ c` on `X`. -/
@[expose] def pConst (X : Type u) [Setoid X] (c : ℝ) : PartialFun.{u, u, 0} X ℝ where
  dom := BishopSubset.univ X
  toFun _ := c
  map_equiv _ := Setoid.refl c

/-- Domain of `pConst X c`. -/
@[simp] lemma pConst_dom (X : Type u) [Setoid X] (c : ℝ) :
    (pConst X c).dom = BishopSubset.univ X := rfl

/-- Evaluation of `pConst X c`. -/
@[simp, grind =] lemma pConst_toFun (X : Type u) [Setoid X] (c : ℝ) (x : X) :
    (pConst X c).toFun x = c := rfl

/-- Every constant partial function is strongly extensional. -/
theorem pConst_isSE (X : Type u) [Setoid X] [Inequality X] (c : ℝ) :
    (pConst X c).IsStronglyExtensional := by
  intro _ _ h
  rw [real_neq_iff] at h
  exact False.elim (h rfl)

/-- Constant function as a strongly extensional real-valued partial function. -/
@[expose] def seConst (X : Type u) [Setoid X] [Inequality X] (c : ℝ) :
    StronglyExtPartialFun.{u, u, 0} X ℝ :=
  ⟨pConst X c, pConst_isSE X c⟩

/-- Underlying partial function of `seConst X c`. -/
@[simp] lemma seConst_val (X : Type u) [Setoid X] [Inequality X] (c : ℝ) :
    (seConst X c).1 = pConst X c := rfl

end ConstPartialFun

section RealPartialOps
variable {X : Type u} [Setoid X]

/-- Auxiliary `map_equiv` congruence lemma for binary pointwise operations on `f.dom ∩ g.dom`. -/
lemma inter_op_map_equiv (f : PartialFun.{u, v₁, 0} X ℝ)
    (g : PartialFun.{u, v₂, 0} X ℝ) (op : ℝ → ℝ → ℝ)
    {p q : (f.dom.inter g.dom).Carrier} (hpq : p ≈ q) :
    op (f.toFun p.1.1) (g.toFun p.1.2) ≈ op (f.toFun q.1.1) (g.toFun q.1.2) := by
  have hdom : f.dom.toFun p.1.1 ≈ f.dom.toFun q.1.1 := by
    simpa only [BishopSubset.equiv_iff, BishopSubset.inter_toFun] using hpq
  have hf : f.toFun p.1.1 = f.toFun q.1.1 :=
    (real_equiv_iff _ _).mp (f.map_equiv (f.dom.inj_of_equiv hdom))
  have hgdom : g.dom.toFun p.1.2 ≈ g.dom.toFun q.1.2 :=
    Setoid.trans (Setoid.symm p.2) (Setoid.trans hdom q.2)
  have hg : g.toFun p.1.2 = g.toFun q.1.2 :=
    (real_equiv_iff _ _).mp (g.map_equiv (g.dom.inj_of_equiv hgdom))
  rw [real_equiv_iff, hf, hg]

/-- Pointwise absolute value `|f|` of a real-valued partial function. -/
@[expose] noncomputable def pAbs (f : PartialFun.{u, v, 0} X ℝ) : PartialFun.{u, v, 0} X ℝ where
  dom := f.dom
  toFun a := |f.toFun a|
  map_equiv h := by
    rw [real_equiv_iff]
    exact congrArg abs ((real_equiv_iff _ _).mp (f.map_equiv h))

/-- Pointwise scalar multiple `c • f` of a real-valued partial function. -/
@[expose] noncomputable def pSmul (c : ℝ) (f : PartialFun.{u, v, 0} X ℝ) :
    PartialFun.{u, v, 0} X ℝ where
  dom := f.dom
  toFun a := c * f.toFun a
  map_equiv h := by
    rw [real_equiv_iff]
    exact congrArg (c * ·) ((real_equiv_iff _ _).mp (f.map_equiv h))

/-- Pointwise sum `f + g` of two real-valued partial functions on `dom f ∩ dom g`. -/
@[expose] noncomputable def pAdd (f : PartialFun.{u, v₁, 0} X ℝ) (g : PartialFun.{u, v₂, 0} X ℝ) :
    PartialFun.{u, max v₁ v₂, 0} X ℝ where
  dom := f.dom.inter g.dom
  toFun p := f.toFun p.1.1 + g.toFun p.1.2
  map_equiv h := inter_op_map_equiv f g (· + ·) h

/-- Pointwise product `f * g` of two real-valued partial functions on `dom f ∩ dom g`. -/
@[expose] noncomputable def pMul (f : PartialFun.{u, v₁, 0} X ℝ) (g : PartialFun.{u, v₂, 0} X ℝ) :
    PartialFun.{u, max v₁ v₂, 0} X ℝ where
  dom := f.dom.inter g.dom
  toFun p := f.toFun p.1.1 * g.toFun p.1.2
  map_equiv h := inter_op_map_equiv f g (· * ·) h

/-- Pointwise minimum `f ∧ g` of two real-valued partial functions on `dom f ∩ dom g`. -/
@[expose] noncomputable def pMin (f : PartialFun.{u, v₁, 0} X ℝ) (g : PartialFun.{u, v₂, 0} X ℝ) :
    PartialFun.{u, max v₁ v₂, 0} X ℝ where
  dom := f.dom.inter g.dom
  toFun p := min (f.toFun p.1.1) (g.toFun p.1.2)
  map_equiv h := inter_op_map_equiv f g min h

/-- Pointwise maximum `f ∨ g` of two real-valued partial functions on `dom f ∩ dom g`. -/
@[expose] noncomputable def pMax (f : PartialFun.{u, v₁, 0} X ℝ) (g : PartialFun.{u, v₂, 0} X ℝ) :
    PartialFun.{u, max v₁ v₂, 0} X ℝ where
  dom := f.dom.inter g.dom
  toFun p := max (f.toFun p.1.1) (g.toFun p.1.2)
  map_equiv h := inter_op_map_equiv f g max h

/-- Pointwise truncation `f ∧ c` against a constant `c : ℝ` on `dom f ∩ X`. -/
@[expose] noncomputable def pMinConst (f : PartialFun.{u, v, 0} X ℝ) (c : ℝ) :
    PartialFun.{u, max v u, 0} X ℝ :=
  pMin f (pConst X c)

/-- Pointwise difference `f - g := f + (-1) • g` of two real-valued partial functions. -/
@[expose] noncomputable def pSub (f : PartialFun.{u, v₁, 0} X ℝ) (g : PartialFun.{u, v₂, 0} X ℝ) :
    PartialFun.{u, max v₁ v₂, 0} X ℝ :=
  pAdd f (pSmul (-1) g)

/-- Domain of `pAbs f`. -/
@[simp] lemma pAbs_dom (f : PartialFun.{u, v, 0} X ℝ) : (pAbs f).dom = f.dom := rfl
/-- Evaluation of `pAbs f`. -/
@[simp, grind =] lemma pAbs_toFun (f : PartialFun.{u, v, 0} X ℝ) (a : (pAbs f).dom.Carrier) :
    (pAbs f).toFun a = |f.toFun a| := rfl
/-- Domain of `pSmul c f`. -/
@[simp] lemma pSmul_dom (c : ℝ) (f : PartialFun.{u, v, 0} X ℝ) : (pSmul c f).dom = f.dom := rfl
/-- Evaluation of `pSmul c f`. -/
@[simp, grind =] lemma pSmul_toFun (c : ℝ) (f : PartialFun.{u, v, 0} X ℝ)
    (a : (pSmul c f).dom.Carrier) :
    (pSmul c f).toFun a = c * f.toFun a := rfl
/-- Domain of `pAdd f g`. -/
@[simp] lemma pAdd_dom (f : PartialFun.{u, v₁, 0} X ℝ) (g : PartialFun.{u, v₂, 0} X ℝ) :
    (pAdd f g).dom = f.dom.inter g.dom := rfl
/-- Evaluation of `pAdd f g`. -/
@[simp, grind =] lemma pAdd_toFun (f : PartialFun.{u, v₁, 0} X ℝ)
    (g : PartialFun.{u, v₂, 0} X ℝ) (p : (pAdd f g).dom.Carrier) :
    (pAdd f g).toFun p = f.toFun p.1.1 + g.toFun p.1.2 := rfl
/-- Domain of `pMul f g`. -/
@[simp] lemma pMul_dom (f : PartialFun.{u, v₁, 0} X ℝ) (g : PartialFun.{u, v₂, 0} X ℝ) :
    (pMul f g).dom = f.dom.inter g.dom := rfl
/-- Evaluation of `pMul f g`. -/
@[simp, grind =] lemma pMul_toFun (f : PartialFun.{u, v₁, 0} X ℝ)
    (g : PartialFun.{u, v₂, 0} X ℝ) (p : (pMul f g).dom.Carrier) :
    (pMul f g).toFun p = f.toFun p.1.1 * g.toFun p.1.2 := rfl
/-- Domain of `pMin f g`. -/
@[simp] lemma pMin_dom (f : PartialFun.{u, v₁, 0} X ℝ) (g : PartialFun.{u, v₂, 0} X ℝ) :
    (pMin f g).dom = f.dom.inter g.dom := rfl
/-- Evaluation of `pMin f g`. -/
@[simp, grind =] lemma pMin_toFun (f : PartialFun.{u, v₁, 0} X ℝ)
    (g : PartialFun.{u, v₂, 0} X ℝ) (p : (pMin f g).dom.Carrier) :
    (pMin f g).toFun p = min (f.toFun p.1.1) (g.toFun p.1.2) := rfl
/-- Domain of `pMax f g`. -/
@[simp] lemma pMax_dom (f : PartialFun.{u, v₁, 0} X ℝ) (g : PartialFun.{u, v₂, 0} X ℝ) :
    (pMax f g).dom = f.dom.inter g.dom := rfl
/-- Evaluation of `pMax f g`. -/
@[simp, grind =] lemma pMax_toFun (f : PartialFun.{u, v₁, 0} X ℝ)
    (g : PartialFun.{u, v₂, 0} X ℝ) (p : (pMax f g).dom.Carrier) :
    (pMax f g).toFun p = max (f.toFun p.1.1) (g.toFun p.1.2) := rfl
/-- Definitional unfolding of `pMinConst`. -/
lemma pMinConst_def (f : PartialFun.{u, v, 0} X ℝ) (c : ℝ) :
    pMinConst f c = pMin f (pConst X c) := rfl
/-- Domain of `pMinConst f c`. -/
@[simp] lemma pMinConst_dom (f : PartialFun.{u, v, 0} X ℝ) (c : ℝ) :
    (pMinConst f c).dom = f.dom.inter (BishopSubset.univ X) := rfl
/-- Evaluation of `pMinConst f c`. -/
@[simp, grind =] lemma pMinConst_toFun (f : PartialFun.{u, v, 0} X ℝ) (c : ℝ)
    (p : (pMinConst f c).dom.Carrier) :
    (pMinConst f c).toFun p = min (f.toFun p.1.1) c := rfl
/-- Definitional unfolding of `pSub`. -/
lemma pSub_def (f : PartialFun.{u, v₁, 0} X ℝ) (g : PartialFun.{u, v₂, 0} X ℝ) :
    pSub f g = pAdd f (pSmul (-1) g) := rfl
/-- Domain of `pSub f g`. -/
@[simp] lemma pSub_dom (f : PartialFun.{u, v₁, 0} X ℝ) (g : PartialFun.{u, v₂, 0} X ℝ) :
    (pSub f g).dom = f.dom.inter g.dom := rfl
/-- Evaluation of `pSub f g`. -/
@[simp, grind =] lemma pSub_toFun (f : PartialFun.{u, v₁, 0} X ℝ)
    (g : PartialFun.{u, v₂, 0} X ℝ) (p : (pSub f g).dom.Carrier) :
    (pSub f g).toFun p = f.toFun p.1.1 - g.toFun p.1.2 := by
  change f.toFun p.1.1 + (-1) * g.toFun p.1.2 = f.toFun p.1.1 - g.toFun p.1.2
  ring

section StrongExtensionality
variable [Inequality X]

private lemma inter_op_isSE_aux {f : PartialFun.{u, v₁, 0} X ℝ}
    {g : PartialFun.{u, v₂, 0} X ℝ}
    (hf : f.IsStronglyExtensional) (hg : g.IsStronglyExtensional)
    {op : ℝ → ℝ → ℝ} {p q : (f.dom.inter g.dom).Carrier}
    (hpq : op (f.toFun p.1.1) (g.toFun p.1.2) ≢ op (f.toFun q.1.1) (g.toFun q.1.2)) :
    (f.dom.inter g.dom).toFun p ≢ (f.dom.inter g.dom).toFun q := by
  rw [real_neq_iff] at hpq
  rw [BishopSubset.inter_toFun, BishopSubset.inter_toFun]
  by_cases hfe : f.toFun p.1.1 = f.toFun q.1.1
  · have hge : g.toFun p.1.2 ≢ g.toFun q.1.2 :=
      (real_neq_iff _ _).mpr fun h ↦ hpq (by rw [hfe, h])
    exact neq_respects (Setoid.symm p.2) (Setoid.symm q.2) (hg hge)
  · exact hf ((real_neq_iff _ _).mpr hfe)

/-- Absolute value preserves strong extensionality. -/
theorem pAbs_isSE {f : PartialFun.{u, v, 0} X ℝ} (hf : f.IsStronglyExtensional) :
    (pAbs f).IsStronglyExtensional := by
  intro a b hab
  rw [pAbs_toFun, pAbs_toFun, real_neq_iff] at hab
  exact hf ((real_neq_iff _ _).mpr fun h ↦ hab (congrArg abs h))

/-- Scalar multiplication preserves strong extensionality. -/
theorem pSmul_isSE (c : ℝ) {f : PartialFun.{u, v, 0} X ℝ} (hf : f.IsStronglyExtensional) :
    (pSmul c f).IsStronglyExtensional := by
  intro a b hab
  rw [pSmul_toFun, pSmul_toFun, real_neq_iff] at hab
  exact hf ((real_neq_iff _ _).mpr fun h ↦ hab (congrArg (c * ·) h))

/-- Addition preserves strong extensionality. -/
theorem pAdd_isSE {f : PartialFun.{u, v₁, 0} X ℝ} {g : PartialFun.{u, v₂, 0} X ℝ}
    (hf : f.IsStronglyExtensional) (hg : g.IsStronglyExtensional) :
    (pAdd f g).IsStronglyExtensional :=
  fun {_ _} hpq ↦ inter_op_isSE_aux hf hg hpq

/-- Multiplication preserves strong extensionality. -/
theorem pMul_isSE {f : PartialFun.{u, v₁, 0} X ℝ} {g : PartialFun.{u, v₂, 0} X ℝ}
    (hf : f.IsStronglyExtensional) (hg : g.IsStronglyExtensional) :
    (pMul f g).IsStronglyExtensional :=
  fun {_ _} hpq ↦ inter_op_isSE_aux hf hg hpq

/-- Pointwise minimum preserves strong extensionality. -/
theorem pMin_isSE {f : PartialFun.{u, v₁, 0} X ℝ} {g : PartialFun.{u, v₂, 0} X ℝ}
    (hf : f.IsStronglyExtensional) (hg : g.IsStronglyExtensional) :
    (pMin f g).IsStronglyExtensional :=
  fun {_ _} hpq ↦ inter_op_isSE_aux hf hg hpq

/-- Pointwise maximum preserves strong extensionality. -/
theorem pMax_isSE {f : PartialFun.{u, v₁, 0} X ℝ} {g : PartialFun.{u, v₂, 0} X ℝ}
    (hf : f.IsStronglyExtensional) (hg : g.IsStronglyExtensional) :
    (pMax f g).IsStronglyExtensional :=
  fun {_ _} hpq ↦ inter_op_isSE_aux hf hg hpq

/-- Constant truncation preserves strong extensionality. -/
theorem pMinConst_isSE {f : PartialFun.{u, v, 0} X ℝ} (hf : f.IsStronglyExtensional) (c : ℝ) :
    (pMinConst f c).IsStronglyExtensional :=
  pMin_isSE hf (pConst_isSE X c)

/-- Subtraction preserves strong extensionality. -/
theorem pSub_isSE {f : PartialFun.{u, v₁, 0} X ℝ} {g : PartialFun.{u, v₂, 0} X ℝ}
    (hf : f.IsStronglyExtensional) (hg : g.IsStronglyExtensional) :
    (pSub f g).IsStronglyExtensional :=
  pAdd_isSE hf (pSmul_isSE (-1) hg)

/-- Absolute value on strongly extensional real-valued partial functions. -/
@[expose] noncomputable def seAbs (f : StronglyExtPartialFun.{u, v, 0} X ℝ) :
    StronglyExtPartialFun.{u, v, 0} X ℝ :=
  ⟨pAbs f.1, pAbs_isSE f.2⟩

/-- Scalar multiplication on strongly extensional real-valued partial functions. -/
@[expose] noncomputable def seSmul (c : ℝ) (f : StronglyExtPartialFun.{u, v, 0} X ℝ) :
    StronglyExtPartialFun.{u, v, 0} X ℝ :=
  ⟨pSmul c f.1, pSmul_isSE c f.2⟩

/-- Addition on strongly extensional real-valued partial functions. -/
@[expose] noncomputable def seAdd (f : StronglyExtPartialFun.{u, v₁, 0} X ℝ)
    (g : StronglyExtPartialFun.{u, v₂, 0} X ℝ) :
    StronglyExtPartialFun.{u, max v₁ v₂, 0} X ℝ :=
  ⟨pAdd f.1 g.1, pAdd_isSE f.2 g.2⟩

/-- Multiplication on strongly extensional real-valued partial functions. -/
@[expose] noncomputable def seMul (f : StronglyExtPartialFun.{u, v₁, 0} X ℝ)
    (g : StronglyExtPartialFun.{u, v₂, 0} X ℝ) :
    StronglyExtPartialFun.{u, max v₁ v₂, 0} X ℝ :=
  ⟨pMul f.1 g.1, pMul_isSE f.2 g.2⟩

/-- Minimum on strongly extensional real-valued partial functions. -/
@[expose] noncomputable def seMin (f : StronglyExtPartialFun.{u, v₁, 0} X ℝ)
    (g : StronglyExtPartialFun.{u, v₂, 0} X ℝ) :
    StronglyExtPartialFun.{u, max v₁ v₂, 0} X ℝ :=
  ⟨pMin f.1 g.1, pMin_isSE f.2 g.2⟩

/-- Maximum on strongly extensional real-valued partial functions. -/
@[expose] noncomputable def seMax (f : StronglyExtPartialFun.{u, v₁, 0} X ℝ)
    (g : StronglyExtPartialFun.{u, v₂, 0} X ℝ) :
    StronglyExtPartialFun.{u, max v₁ v₂, 0} X ℝ :=
  ⟨pMax f.1 g.1, pMax_isSE f.2 g.2⟩

/-- Constant truncation on strongly extensional real-valued partial functions. -/
@[expose] noncomputable def seMinConst (f : StronglyExtPartialFun.{u, v, 0} X ℝ) (c : ℝ) :
    StronglyExtPartialFun.{u, max v u, 0} X ℝ :=
  ⟨pMinConst f.1 c, pMinConst_isSE f.2 c⟩

/-- Subtraction on strongly extensional real-valued partial functions. -/
@[expose] noncomputable def seSub (f : StronglyExtPartialFun.{u, v₁, 0} X ℝ)
    (g : StronglyExtPartialFun.{u, v₂, 0} X ℝ) :
    StronglyExtPartialFun.{u, max v₁ v₂, 0} X ℝ :=
  ⟨pSub f.1 g.1, pSub_isSE f.2 g.2⟩

/-- Underlying partial function of `seAbs f`. -/
@[simp] lemma seAbs_val (f : StronglyExtPartialFun.{u, v, 0} X ℝ) :
    (seAbs f).1 = pAbs f.1 := rfl
/-- Underlying partial function of `seSmul c f`. -/
@[simp] lemma seSmul_val (c : ℝ) (f : StronglyExtPartialFun.{u, v, 0} X ℝ) :
    (seSmul c f).1 = pSmul c f.1 := rfl
/-- Underlying partial function of `seAdd f g`. -/
@[simp] lemma seAdd_val (f : StronglyExtPartialFun.{u, v₁, 0} X ℝ)
    (g : StronglyExtPartialFun.{u, v₂, 0} X ℝ) : (seAdd f g).1 = pAdd f.1 g.1 := rfl
/-- Underlying partial function of `seMul f g`. -/
@[simp] lemma seMul_val (f : StronglyExtPartialFun.{u, v₁, 0} X ℝ)
    (g : StronglyExtPartialFun.{u, v₂, 0} X ℝ) : (seMul f g).1 = pMul f.1 g.1 := rfl
/-- Underlying partial function of `seMin f g`. -/
@[simp] lemma seMin_val (f : StronglyExtPartialFun.{u, v₁, 0} X ℝ)
    (g : StronglyExtPartialFun.{u, v₂, 0} X ℝ) : (seMin f g).1 = pMin f.1 g.1 := rfl
/-- Underlying partial function of `seMax f g`. -/
@[simp] lemma seMax_val (f : StronglyExtPartialFun.{u, v₁, 0} X ℝ)
    (g : StronglyExtPartialFun.{u, v₂, 0} X ℝ) : (seMax f g).1 = pMax f.1 g.1 := rfl
/-- Underlying partial function of `seMinConst f c`. -/
@[simp] lemma seMinConst_val (f : StronglyExtPartialFun.{u, v, 0} X ℝ) (c : ℝ) :
    (seMinConst f c).1 = pMinConst f.1 c := rfl
/-- Underlying partial function of `seSub f g`. -/
@[simp] lemma seSub_val (f : StronglyExtPartialFun.{u, v₁, 0} X ℝ)
    (g : StronglyExtPartialFun.{u, v₂, 0} X ℝ) : (seSub f g).1 = pSub f.1 g.1 := rfl

end StrongExtensionality

section RealPartialOrder

/-- Pointwise characterization of subfunction inclusion `PartialFun.LE` for real-valued
partial functions. -/
lemma partialFun_real_le_iff
    {f : PartialFun.{u, v₁, 0} X ℝ} {g : PartialFun.{u, v₂, 0} X ℝ} :
    PartialFun.LE f g ↔
      ∀ a : f.dom.Carrier, ∃ b : g.dom.Carrier,
        g.dom.toFun b ≈ f.dom.toFun a ∧ g.toFun b = f.toFun a :=
  PartialFun.le_iff_forall_exists

/-- Pointwise graph characterization of `PartialFun.Equiv` for real-valued partial functions. -/
lemma partialFun_real_equiv_iff
    {f : PartialFun.{u, v₁, 0} X ℝ} {g : PartialFun.{u, v₂, 0} X ℝ} :
    PartialFun.Equiv f g ↔
      ∀ (x : X) (y : ℝ),
        (∃ a : f.dom.Carrier, f.dom.toFun a ≈ x ∧ f.toFun a = y) ↔
          (∃ b : g.dom.Carrier, g.dom.toFun b ≈ x ∧ g.toFun b = y) := by
  constructor
  · intro h x y
    constructor
    · rintro ⟨a, ha, hfa⟩
      obtain ⟨b, hb, hgb⟩ := partialFun_real_le_iff.mp h.1 a
      exact ⟨b, Setoid.trans hb ha, hgb.trans hfa⟩
    · rintro ⟨b, hb, hgb⟩
      obtain ⟨a, ha, hfa⟩ := partialFun_real_le_iff.mp h.2 b
      exact ⟨a, Setoid.trans ha hb, hfa.trans hgb⟩
  · intro h
    refine (PartialFun.equiv_def).mpr ⟨partialFun_real_le_iff.mpr fun a ↦ ?_,
        partialFun_real_le_iff.mpr fun b ↦ ?_⟩
    · exact (h (f.dom.toFun a) (f.toFun a)).mp ⟨a, Setoid.refl _, rfl⟩
    · exact (h (g.dom.toFun b) (g.toFun b)).mpr ⟨b, Setoid.refl _, rfl⟩

/-- Mutual inclusion characterization of `PartialFun.Equiv` for real-valued partial functions. -/
lemma partialFun_real_equiv_iff_forall_exists
    {f : PartialFun.{u, v₁, 0} X ℝ} {g : PartialFun.{u, v₂, 0} X ℝ} :
    PartialFun.Equiv f g ↔
      (∀ a : f.dom.Carrier, ∃ b : g.dom.Carrier,
        g.dom.toFun b ≈ f.dom.toFun a ∧ g.toFun b = f.toFun a) ∧
      (∀ b : g.dom.Carrier, ∃ a : f.dom.Carrier,
        f.dom.toFun a ≈ g.dom.toFun b ∧ f.toFun a = g.toFun b) := by
  rw [PartialFun.equiv_def, partialFun_real_le_iff, partialFun_real_le_iff]

/-- Extract a matching point in `g.dom` with equal value from `PartialFun.LE f g`. -/
lemma exists_eq_of_le {f : PartialFun.{u, v₁, 0} X ℝ} {g : PartialFun.{u, v₂, 0} X ℝ}
    (h : PartialFun.LE f g) (a : f.dom.Carrier) :
    ∃ b : g.dom.Carrier, g.dom.toFun b ≈ f.dom.toFun a ∧ g.toFun b = f.toFun a :=
  partialFun_real_le_iff.mp h a

/-- Two points with equivalent images in `X` have equal values under a subfunction `f ≤ g`. -/
lemma toFun_eq_of_le {f : PartialFun.{u, v₁, 0} X ℝ} {g : PartialFun.{u, v₂, 0} X ℝ}
    (h : PartialFun.LE f g) {a : f.dom.Carrier} {b : g.dom.Carrier}
    (hab : f.dom.toFun a ≈ g.dom.toFun b) : f.toFun a = g.toFun b := by
  obtain ⟨b', hb', hval⟩ := exists_eq_of_le h a
  have hbb' : b' ≈ b := g.dom.inj_of_equiv (Setoid.trans hb' hab)
  exact hval.symm.trans ((real_equiv_iff _ _).mp (g.map_equiv hbb'))

/-- Two points with equivalent images in `X` have equal values under equivalent real-valued
partial functions. -/
lemma toFun_eq_of_equiv {f : PartialFun.{u, v₁, 0} X ℝ} {g : PartialFun.{u, v₂, 0} X ℝ}
    (h : PartialFun.Equiv f g) {a : f.dom.Carrier} {b : g.dom.Carrier}
    (hab : f.dom.toFun a ≈ g.dom.toFun b) : f.toFun a = g.toFun b :=
  toFun_eq_of_le h.1 hab

/-- Two domain elements with equivalent images in `X` have equal values under a real-valued
partial function. -/
lemma toFun_eq_of_dom_equiv (f : PartialFun.{u, v, 0} X ℝ) {a b : f.dom.Carrier}
    (hab : f.dom.toFun a ≈ f.dom.toFun b) : f.toFun a = f.toFun b :=
  (real_equiv_iff _ _).mp (f.map_equiv (f.dom.inj_of_equiv hab))

end RealPartialOrder

section Nonneg
variable {f : PartialFun.{u, v₁, 0} X ℝ} {g : PartialFun.{u, v₂, 0} X ℝ}

/-- Non-negativity predicate on real-valued partial functions: `0 ≤ f.toFun a` for all `a`. -/
@[expose] def PartialFun.IsNonneg (f : PartialFun.{u, v, 0} X ℝ) : Prop :=
  ∀ a : f.dom.Carrier, 0 ≤ f.toFun a

/-- Unfolding lemma for `PartialFun.IsNonneg`. -/
lemma PartialFun.isNonneg_iff (f : PartialFun.{u, v, 0} X ℝ) :
    f.IsNonneg ↔ ∀ a : f.dom.Carrier, 0 ≤ f.toFun a := Iff.rfl

/-- Non-negativity is downward-closed along subfunction inclusion `f ≤ g`. -/
lemma PartialFun.isNonneg_of_le (h : PartialFun.LE f g) (hg : g.IsNonneg) : f.IsNonneg := by
  intro a
  obtain ⟨b, _, hval⟩ := exists_eq_of_le h a
  rw [← hval]
  exact hg b

/-- Non-negativity is invariant under `PartialFun.Equiv`. -/
lemma PartialFun.isNonneg_congr (h : PartialFun.Equiv f g) : f.IsNonneg ↔ g.IsNonneg :=
  ⟨fun hf ↦ PartialFun.isNonneg_of_le h.2 hf, fun hg ↦ PartialFun.isNonneg_of_le h.1 hg⟩

/-- The absolute value `pAbs f` is always non-negative. -/
lemma pAbs_isNonneg (f : PartialFun.{u, v, 0} X ℝ) : (pAbs f).IsNonneg :=
  fun a ↦ abs_nonneg (f.toFun a)

/-- Non-negative scalar multiples preserve non-negativity. -/
lemma pSmul_isNonneg {c : ℝ} (hc : 0 ≤ c) (hf : f.IsNonneg) : (pSmul c f).IsNonneg :=
  fun a ↦ mul_nonneg hc (hf a)

/-- Sum of two non-negative partial functions is non-negative. -/
lemma pAdd_isNonneg (hf : f.IsNonneg) (hg : g.IsNonneg) : (pAdd f g).IsNonneg :=
  fun p ↦ add_nonneg (hf p.1.1) (hg p.1.2)

/-- Minimum of two non-negative partial functions is non-negative. -/
lemma pMin_isNonneg (hf : f.IsNonneg) (hg : g.IsNonneg) : (pMin f g).IsNonneg :=
  fun p ↦ le_min (hf p.1.1) (hg p.1.2)

/-- Maximum with a non-negative left partial function is non-negative. -/
lemma pMax_isNonneg_left (hf : f.IsNonneg) (g : PartialFun.{u, v₂, 0} X ℝ) :
    (pMax f g).IsNonneg :=
  fun p ↦ le_trans (hf p.1.1) (le_max_left _ _)

/-- Maximum with a non-negative right partial function is non-negative. -/
lemma pMax_isNonneg_right (f : PartialFun.{u, v₁, 0} X ℝ) (hg : g.IsNonneg) :
    (pMax f g).IsNonneg :=
  fun p ↦ le_trans (hg p.1.2) (le_max_right _ _)

end Nonneg

section Congruence

private lemma inter_op_le_of_le {f₁ : PartialFun.{u, v₁, 0} X ℝ}
    {f₂ : PartialFun.{u, v₂, 0} X ℝ} {g₁ : PartialFun.{u, v₃, 0} X ℝ}
    {g₂ : PartialFun.{u, v₄, 0} X ℝ}
    (hf : PartialFun.LE f₁ f₂) (hg : PartialFun.LE g₁ g₂) (op : ℝ → ℝ → ℝ) :
    ∀ a : (f₁.dom.inter g₁.dom).Carrier,
      ∃ b : (f₂.dom.inter g₂.dom).Carrier,
        (f₂.dom.inter g₂.dom).toFun b ≈ (f₁.dom.inter g₁.dom).toFun a ∧
        op (f₂.toFun b.1.1) (g₂.toFun b.1.2) = op (f₁.toFun a.1.1) (g₁.toFun a.1.2) := by
  intro a
  obtain ⟨b₁, hb₁, hval₁⟩ := exists_eq_of_le hf a.1.1
  obtain ⟨b₂, hb₂, hval₂⟩ := exists_eq_of_le hg a.1.2
  have hb12 : f₂.dom.toFun b₁ ≈ g₂.dom.toFun b₂ :=
    Setoid.trans hb₁ (Setoid.trans a.2 (Setoid.symm hb₂))
  let q : (f₂.dom.inter g₂.dom).Carrier := ⟨(b₁, b₂), hb12⟩
  refine ⟨q, ?_, ?_⟩
  · simpa only [BishopSubset.inter_toFun] using hb₁
  · rw [hval₁, hval₂]

/-- `pAbs` respects `PartialFun.Equiv`. -/
lemma pAbs_congr {f : PartialFun.{u, v₁, 0} X ℝ} {g : PartialFun.{u, v₂, 0} X ℝ}
    (h : PartialFun.Equiv f g) : PartialFun.Equiv (pAbs f) (pAbs g) := by
  refine partialFun_real_equiv_iff_forall_exists.mpr ⟨fun a ↦ ?_, fun b ↦ ?_⟩
  · obtain ⟨b, hb, hval⟩ := exists_eq_of_le h.1 a
    exact ⟨b, hb, congrArg abs hval⟩
  · obtain ⟨a, ha, hval⟩ := exists_eq_of_le h.2 b
    exact ⟨a, ha, congrArg abs hval⟩

/-- `pSmul c` respects `PartialFun.Equiv`. -/
lemma pSmul_congr (c : ℝ) {f : PartialFun.{u, v₁, 0} X ℝ} {g : PartialFun.{u, v₂, 0} X ℝ}
    (h : PartialFun.Equiv f g) : PartialFun.Equiv (pSmul c f) (pSmul c g) := by
  refine partialFun_real_equiv_iff_forall_exists.mpr ⟨fun a ↦ ?_, fun b ↦ ?_⟩
  · obtain ⟨b, hb, hval⟩ := exists_eq_of_le h.1 a
    exact ⟨b, hb, congrArg (c * ·) hval⟩
  · obtain ⟨a, ha, hval⟩ := exists_eq_of_le h.2 b
    exact ⟨a, ha, congrArg (c * ·) hval⟩

/-- `pAdd` respects `PartialFun.Equiv`. -/
lemma pAdd_congr {f₁ : PartialFun.{u, v₁, 0} X ℝ} {f₂ : PartialFun.{u, v₂, 0} X ℝ}
    {g₁ : PartialFun.{u, v₃, 0} X ℝ} {g₂ : PartialFun.{u, v₄, 0} X ℝ}
    (hf : PartialFun.Equiv f₁ f₂) (hg : PartialFun.Equiv g₁ g₂) :
    PartialFun.Equiv (pAdd f₁ g₁) (pAdd f₂ g₂) :=
  (PartialFun.equiv_def).mpr
    ⟨partialFun_real_le_iff.mpr (inter_op_le_of_le hf.1 hg.1 (· + ·)),
     partialFun_real_le_iff.mpr (inter_op_le_of_le hf.2 hg.2 (· + ·))⟩

/-- `pMul` respects `PartialFun.Equiv`. -/
lemma pMul_congr {f₁ : PartialFun.{u, v₁, 0} X ℝ} {f₂ : PartialFun.{u, v₂, 0} X ℝ}
    {g₁ : PartialFun.{u, v₃, 0} X ℝ} {g₂ : PartialFun.{u, v₄, 0} X ℝ}
    (hf : PartialFun.Equiv f₁ f₂) (hg : PartialFun.Equiv g₁ g₂) :
    PartialFun.Equiv (pMul f₁ g₁) (pMul f₂ g₂) :=
  (PartialFun.equiv_def).mpr
    ⟨partialFun_real_le_iff.mpr (inter_op_le_of_le hf.1 hg.1 (· * ·)),
     partialFun_real_le_iff.mpr (inter_op_le_of_le hf.2 hg.2 (· * ·))⟩

/-- `pMin` respects `PartialFun.Equiv`. -/
lemma pMin_congr {f₁ : PartialFun.{u, v₁, 0} X ℝ} {f₂ : PartialFun.{u, v₂, 0} X ℝ}
    {g₁ : PartialFun.{u, v₃, 0} X ℝ} {g₂ : PartialFun.{u, v₄, 0} X ℝ}
    (hf : PartialFun.Equiv f₁ f₂) (hg : PartialFun.Equiv g₁ g₂) :
    PartialFun.Equiv (pMin f₁ g₁) (pMin f₂ g₂) :=
  (PartialFun.equiv_def).mpr
    ⟨partialFun_real_le_iff.mpr (inter_op_le_of_le hf.1 hg.1 min),
     partialFun_real_le_iff.mpr (inter_op_le_of_le hf.2 hg.2 min)⟩

/-- `pMax` respects `PartialFun.Equiv`. -/
lemma pMax_congr {f₁ : PartialFun.{u, v₁, 0} X ℝ} {f₂ : PartialFun.{u, v₂, 0} X ℝ}
    {g₁ : PartialFun.{u, v₃, 0} X ℝ} {g₂ : PartialFun.{u, v₄, 0} X ℝ}
    (hf : PartialFun.Equiv f₁ f₂) (hg : PartialFun.Equiv g₁ g₂) :
    PartialFun.Equiv (pMax f₁ g₁) (pMax f₂ g₂) :=
  (PartialFun.equiv_def).mpr
    ⟨partialFun_real_le_iff.mpr (inter_op_le_of_le hf.1 hg.1 max),
     partialFun_real_le_iff.mpr (inter_op_le_of_le hf.2 hg.2 max)⟩

/-- `pMinConst` respects `PartialFun.Equiv`. -/
lemma pMinConst_congr (c : ℝ) {f : PartialFun.{u, v₁, 0} X ℝ} {g : PartialFun.{u, v₂, 0} X ℝ}
    (h : PartialFun.Equiv f g) : PartialFun.Equiv (pMinConst f c) (pMinConst g c) :=
  pMin_congr h (PartialFun.equiv_refl (pConst X c))

/-- `pSub` respects `PartialFun.Equiv`. -/
lemma pSub_congr {f₁ : PartialFun.{u, v₁, 0} X ℝ} {f₂ : PartialFun.{u, v₂, 0} X ℝ}
    {g₁ : PartialFun.{u, v₃, 0} X ℝ} {g₂ : PartialFun.{u, v₄, 0} X ℝ}
    (hf : PartialFun.Equiv f₁ f₂) (hg : PartialFun.Equiv g₁ g₂) :
    PartialFun.Equiv (pSub f₁ g₁) (pSub f₂ g₂) :=
  pAdd_congr hf (pSmul_congr (-1) hg)

end Congruence

section AlgebraicLaws

private lemma inter_comm_le {f : PartialFun.{u, v₁, 0} X ℝ} {g : PartialFun.{u, v₂, 0} X ℝ}
    {op : ℝ → ℝ → ℝ} (hop : ∀ x y, op x y = op y x) :
    ∀ p : (f.dom.inter g.dom).Carrier,
      ∃ q : (g.dom.inter f.dom).Carrier,
        (g.dom.inter f.dom).toFun q ≈ (f.dom.inter g.dom).toFun p ∧
        op (g.toFun q.1.1) (f.toFun q.1.2) = op (f.toFun p.1.1) (g.toFun p.1.2) := by
  intro p
  let q : (g.dom.inter f.dom).Carrier := ⟨(p.1.2, p.1.1), Setoid.symm p.2⟩
  refine ⟨q, ?_, hop _ _⟩
  simpa only [BishopSubset.inter_toFun] using Setoid.symm p.2

/-- Scaling `f ∧ 1` after `a⁻¹ • f` equals `f ∧ a` for `0 < a`. -/
theorem pSmul_pMinConst_inv_equiv (f : PartialFun.{u, v, 0} X ℝ) {a : ℝ} (ha : 0 < a) :
    PartialFun.Equiv (pSmul a (pMinConst (pSmul a⁻¹ f) 1)) (pMinConst f a) := by
  have hval : ∀ p : (pMinConst f a).dom.Carrier,
      a * min (a⁻¹ * f.toFun p.1.1) 1 = min (f.toFun p.1.1) a := fun p ↦ by
    rw [mul_min_of_nonneg _ _ ha.le, mul_inv_cancel_left₀ ha.ne', mul_one]
  refine partialFun_real_equiv_iff_forall_exists.mpr ⟨fun p ↦ ?_, fun p ↦ ?_⟩
  · exact ⟨p, Setoid.refl _, (hval p).symm⟩
  · exact ⟨p, Setoid.refl _, hval p⟩

/-- Commutativity of pointwise addition `f + g ≈ g + f` on partial functions. -/
theorem pAdd_comm (f : PartialFun.{u, v₁, 0} X ℝ) (g : PartialFun.{u, v₂, 0} X ℝ) :
    PartialFun.Equiv (pAdd f g) (pAdd g f) :=
  partialFun_real_equiv_iff_forall_exists.mpr
    ⟨inter_comm_le add_comm, inter_comm_le add_comm⟩

/-- Associativity of pointwise addition `(f + g) + h ≈ f + (g + h)` on partial functions. -/
theorem pAdd_assoc (f : PartialFun.{u, v₁, 0} X ℝ) (g : PartialFun.{u, v₂, 0} X ℝ)
    (h : PartialFun.{u, v₃, 0} X ℝ) :
    PartialFun.Equiv (pAdd (pAdd f g) h) (pAdd f (pAdd g h)) := by
  refine partialFun_real_equiv_iff_forall_exists.mpr ⟨fun p ↦ ?_, fun q ↦ ?_⟩
  · have hp12 : f.dom.toFun p.1.1.1.1 ≈ g.dom.toFun p.1.1.1.2 := p.1.1.2
    have hgh : g.dom.toFun p.1.1.1.2 ≈ h.dom.toFun p.1.2 :=
      Setoid.trans (Setoid.symm hp12) p.2
    let pgh : (g.dom.inter h.dom).Carrier := ⟨(p.1.1.1.2, p.1.2), hgh⟩
    have hfg : f.dom.toFun p.1.1.1.1 ≈ (g.dom.inter h.dom).toFun pgh := hp12
    let p' : (pAdd f (pAdd g h)).dom.Carrier := ⟨(p.1.1.1.1, pgh), hfg⟩
    refine ⟨p', Setoid.refl _, ?_⟩
    change f.toFun p.1.1.1.1 + (g.toFun p.1.1.1.2 + h.toFun p.1.2) =
      f.toFun p.1.1.1.1 + g.toFun p.1.1.1.2 + h.toFun p.1.2
    ring
  · have hq12 : f.dom.toFun q.1.1 ≈ g.dom.toFun q.1.2.1.1 := q.2
    let qfg : (f.dom.inter g.dom).Carrier := ⟨(q.1.1, q.1.2.1.1), hq12⟩
    have hfgh : (f.dom.inter g.dom).toFun qfg ≈ h.dom.toFun q.1.2.1.2 :=
      Setoid.trans hq12 q.1.2.2
    let q' : (pAdd (pAdd f g) h).dom.Carrier := ⟨(qfg, q.1.2.1.2), hfgh⟩
    refine ⟨q', Setoid.refl _, ?_⟩
    change f.toFun q.1.1 + g.toFun q.1.2.1.1 + h.toFun q.1.2.1.2 =
      f.toFun q.1.1 + (g.toFun q.1.2.1.1 + h.toFun q.1.2.1.2)
    ring

/-- Distributivity of scalar multiplication over pointwise addition. -/
theorem pSmul_add (c : ℝ) (f : PartialFun.{u, v₁, 0} X ℝ)
    (g : PartialFun.{u, v₂, 0} X ℝ) :
    PartialFun.Equiv (pSmul c (pAdd f g)) (pAdd (pSmul c f) (pSmul c g)) := by
  refine partialFun_real_equiv_iff_forall_exists.mpr ⟨fun p ↦ ?_, fun p ↦ ?_⟩
  · refine ⟨p, Setoid.refl _, ?_⟩
    change c * f.toFun p.1.1 + c * g.toFun p.1.2 = c * (f.toFun p.1.1 + g.toFun p.1.2)
    ring
  · refine ⟨p, Setoid.refl _, ?_⟩
    change c * (f.toFun p.1.1 + g.toFun p.1.2) = c * f.toFun p.1.1 + c * g.toFun p.1.2
    ring

/-- Associativity of scalar multiplication `a • (b • f) ≈ (a * b) • f`. -/
theorem pSmul_smul (a b : ℝ) (f : PartialFun.{u, v, 0} X ℝ) :
    PartialFun.Equiv (pSmul a (pSmul b f)) (pSmul (a * b) f) := by
  refine partialFun_real_equiv_iff_forall_exists.mpr ⟨fun p ↦ ?_, fun p ↦ ?_⟩
  · refine ⟨p, Setoid.refl _, ?_⟩
    change (a * b) * f.toFun p = a * (b * f.toFun p)
    ring
  · refine ⟨p, Setoid.refl _, ?_⟩
    change a * (b * f.toFun p) = (a * b) * f.toFun p
    ring

/-- Unit law `1 • f ≈ f` for scalar multiplication. -/
theorem pSmul_one (f : PartialFun.{u, v, 0} X ℝ) :
    PartialFun.Equiv (pSmul 1 f) f := by
  refine partialFun_real_equiv_iff_forall_exists.mpr ⟨fun a ↦ ?_, fun a ↦ ?_⟩
  · exact ⟨a, Setoid.refl _, (one_mul (f.toFun a)).symm⟩
  · exact ⟨a, Setoid.refl _, one_mul (f.toFun a)⟩

/-- Adding a zero scalar multiple `f + 0 • f` yields a partial function equivalent to `f`. -/
theorem pSmul_zero_add (f : PartialFun.{u, v, 0} X ℝ) :
    PartialFun.Equiv (pAdd f (pSmul 0 f)) f := by
  refine partialFun_real_equiv_iff_forall_exists.mpr ⟨fun p ↦ ?_, fun a ↦ ?_⟩
  · refine ⟨p.1.1, Setoid.refl _, ?_⟩
    change f.toFun p.1.1 = f.toFun p.1.1 + 0 * f.toFun p.1.2
    ring
  · let p' : (pAdd f (pSmul 0 f)).dom.Carrier := ⟨(a, a), Setoid.refl _⟩
    refine ⟨p', Setoid.refl _, ?_⟩
    change f.toFun a + 0 * f.toFun a = f.toFun a
    ring

/-- Adding two scalar multiples `a • f + b • f` equals `(a + b) • f`. -/
theorem pAdd_smul (a b : ℝ) (f : PartialFun.{u, v, 0} X ℝ) :
    PartialFun.Equiv (pAdd (pSmul a f) (pSmul b f)) (pSmul (a + b) f) := by
  refine partialFun_real_equiv_iff_forall_exists.mpr ⟨fun p ↦ ?_, fun p ↦ ?_⟩
  · have hval : f.toFun p.1.1 = f.toFun p.1.2 := toFun_eq_of_dom_equiv f p.2
    refine ⟨p.1.1, Setoid.refl _, ?_⟩
    change (a + b) * f.toFun p.1.1 = a * f.toFun p.1.1 + b * f.toFun p.1.2
    rw [hval]; ring
  · let p' : (pAdd (pSmul a f) (pSmul b f)).dom.Carrier := ⟨(p, p), Setoid.refl _⟩
    refine ⟨p', Setoid.refl _, ?_⟩
    change a * f.toFun p + b * f.toFun p = (a + b) * f.toFun p
    ring

/-- Absolute value commutes with scalar multiplication: `|c • f| ≈ |c| • |f|`. -/
theorem pAbs_smul (c : ℝ) (f : PartialFun.{u, v, 0} X ℝ) :
    PartialFun.Equiv (pAbs (pSmul c f)) (pSmul |c| (pAbs f)) := by
  refine partialFun_real_equiv_iff_forall_exists.mpr ⟨fun a ↦ ?_, fun a ↦ ?_⟩
  · exact ⟨a, Setoid.refl _, (abs_mul c (f.toFun a)).symm⟩
  · exact ⟨a, Setoid.refl _, abs_mul c (f.toFun a)⟩

/-- Commutativity of pointwise multiplication `f * g ≈ g * f`. -/
theorem pMul_comm (f : PartialFun.{u, v₁, 0} X ℝ) (g : PartialFun.{u, v₂, 0} X ℝ) :
    PartialFun.Equiv (pMul f g) (pMul g f) :=
  partialFun_real_equiv_iff_forall_exists.mpr
    ⟨inter_comm_le mul_comm, inter_comm_le mul_comm⟩

/-- Commutativity of pointwise minimum `f ∧ g ≈ g ∧ f`. -/
theorem pMin_comm (f : PartialFun.{u, v₁, 0} X ℝ) (g : PartialFun.{u, v₂, 0} X ℝ) :
    PartialFun.Equiv (pMin f g) (pMin g f) :=
  partialFun_real_equiv_iff_forall_exists.mpr
    ⟨inter_comm_le min_comm, inter_comm_le min_comm⟩

/-- Commutativity of pointwise maximum `f ∨ g ≈ g ∨ f`. -/
theorem pMax_comm (f : PartialFun.{u, v₁, 0} X ℝ) (g : PartialFun.{u, v₂, 0} X ℝ) :
    PartialFun.Equiv (pMax f g) (pMax g f) :=
  partialFun_real_equiv_iff_forall_exists.mpr
    ⟨inter_comm_le max_comm, inter_comm_le max_comm⟩

end AlgebraicLaws

end RealPartialOps

/-- A constant partial function with `0 ≤ c` is non-negative. -/
lemma pConst_isNonneg (X : Type u) [Setoid X] {c : ℝ} (hc : 0 ≤ c) :
    (pConst X c).IsNonneg :=
  fun _ ↦ hc

/-! ### 3. Subsequences and Infinite Series of Partial Functions -/

namespace SubsetFamily

/-- The `ℕ+`-indexed `κ`-subsequence `Λ ∘ κ` of a subset family `Λ`. -/
@[expose] def subseq {I : Type uᵢ} {X : Type u} [Setoid I] [Setoid X]
    (Λ : SubsetFamily.{uᵢ, u, v} I X) (κ : ℕ+ → I) :
    @SubsetFamily ℕ+ X (eqSetoid ℕ+) _ where
  subset n := Λ.subset (κ n)
  trans {n m} h := (eqSetoid_r n m).mp h ▸ SubsetEmbedding.id (Λ.subset (κ n))
  trans_refl _ a := Setoid.refl a

/-- Component evaluation of `SubsetFamily.subseq`. -/
@[simp] lemma subseq_subset {I : Type uᵢ} {X : Type u} [Setoid I] [Setoid X]
    (Λ : SubsetFamily.{uᵢ, u, v} I X) (κ : ℕ+ → I) (n : ℕ+) :
    (Λ.subseq κ).subset n = Λ.subset (κ n) := rfl

end SubsetFamily

namespace PartialFunFamily

/-- The `ℕ+`-indexed `κ`-subsequence `F ∘ κ` of a partial function family `F`. -/
@[expose] def subseq {I : Type uᵢ} {X : Type u} {Y : Type w} [Setoid I] [Setoid X] [Setoid Y]
    (F : PartialFunFamily.{uᵢ, u, v, w} I X Y) (κ : ℕ+ → I) :
    @PartialFunFamily ℕ+ X Y (eqSetoid ℕ+) _ _ where
  domFamily := F.domFamily.subseq κ
  apply n := F.apply (κ n)
  apply_map_equiv n {_ _} h := F.apply_map_equiv (κ n) h
  apply_trans {n m} h a := by
    have hnm : n = m := (eqSetoid_r n m).mp h
    subst hnm
    exact F.apply_map_equiv (κ n) ((F.domFamily.subseq κ).trans_self h a)

/-- Domain family of `PartialFunFamily.subseq`. -/
@[simp] lemma subseq_domFamily {I : Type uᵢ} {X : Type u} {Y : Type w}
    [Setoid I] [Setoid X] [Setoid Y]
    (F : PartialFunFamily.{uᵢ, u, v, w} I X Y) (κ : ℕ+ → I) :
    (F.subseq κ).domFamily = F.domFamily.subseq κ := rfl

/-- Component evaluation of `(F.subseq κ).partialFun`. -/
@[simp] lemma subseq_partialFun {I : Type uᵢ} {X : Type u} {Y : Type w}
    [Setoid I] [Setoid X] [Setoid Y]
    (F : PartialFunFamily.{uᵢ, u, v, w} I X Y) (κ : ℕ+ → I) (n : ℕ+) :
    (F.subseq κ).partialFun n = F.partialFun (κ n) := rfl

/-- Component application of `PartialFunFamily.subseq`. -/
@[simp, grind =] lemma subseq_apply {I : Type uᵢ} {X : Type u} {Y : Type w}
    [Setoid I] [Setoid X] [Setoid Y]
    (F : PartialFunFamily.{uᵢ, u, v, w} I X Y) (κ : ℕ+ → I) (n : ℕ+)
    (a : (F.domFamily.subset (κ n)).Carrier) :
    (F.subseq κ).apply n a = F.apply (κ n) a := rfl

/-- Two domain points with equivalent images in `X` give equal values under `F.apply i`. -/
lemma apply_eq_of_toFun_equiv {I : Type uᵢ} {X : Type u} [Setoid I] [Setoid X]
    (F : PartialFunFamily.{uᵢ, u, v, 0} I X ℝ) {i : I}
    {a b : (F.domFamily.subset i).Carrier}
    (hab : (F.domFamily.subset i).toFun a ≈ (F.domFamily.subset i).toFun b) :
    F.apply i a = F.apply i b :=
  (real_equiv_iff _ _).mp (F.apply_map_equiv i ((F.domFamily.subset i).inj_of_equiv hab))

/-- Two domain points at equivalent indices `i ≈ j` with equivalent images in `X` give equal
values under `F.apply`. -/
lemma apply_eq_of_equiv {I : Type uᵢ} {X : Type u} [Setoid I] [Setoid X]
    (F : PartialFunFamily.{uᵢ, u, v, 0} I X ℝ) {i j : I} (hij : i ≈ j)
    {a : (F.domFamily.subset i).Carrier} {b : (F.domFamily.subset j).Carrier}
    (hab : (F.domFamily.subset i).toFun a ≈ (F.domFamily.subset j).toFun b) :
    F.apply i a = F.apply j b :=
  toFun_eq_of_equiv (F.partialFun_equiv_of_equiv hij) hab

end PartialFunFamily

section SigmaPartialFun
variable {I : Type uᵢ} {X : Type u} [Setoid I] [Setoid X]

/-- The domain subset `(A, e^{F ∘ κ} ∘ i_A)` for the infinite sum `∑_{n ∈ ℕ+} F_{κ(n)}`
restricted along `iA : A ⊆ ⋂_{n ∈ ℕ+} dom(F_{κ(n)})`. -/
@[expose] def sigmaDomain (F : PartialFunFamily.{uᵢ, u, v, 0} I X ℝ) (κ : ℕ+ → I)
    (A : BishopSubset.{u, v'} X)
    (iA : SubsetEmbedding A ((F.subseq κ).domFamily.interiorInter 1)) :
    BishopSubset.{u, v'} X where
  Carrier := A.Carrier
  setoid := A.setoid
  toFun a := ((F.subseq κ).domFamily.interiorInter 1).toFun (iA a)
  map_equiv {a b} hab :=
    Setoid.trans (iA.comm a) (Setoid.trans (A.map_equiv hab) (Setoid.symm (iA.comm b)))
  inj_of_equiv {a b} hab :=
    A.inj_of_equiv (Setoid.trans (Setoid.symm (iA.comm a)) (Setoid.trans hab (iA.comm b)))

/-- Definitional characterization of `(sigmaDomain F κ A iA).toFun`. -/
lemma sigmaDomain_toFun_def (F : PartialFunFamily.{uᵢ, u, v, 0} I X ℝ) (κ : ℕ+ → I)
    (A : BishopSubset.{u, v'} X)
    (iA : SubsetEmbedding A ((F.subseq κ).domFamily.interiorInter 1))
    (a : A.Carrier) :
    (sigmaDomain F κ A iA).toFun a =
      ((F.subseq κ).domFamily.interiorInter 1).toFun (iA a) := rfl

/-- Evaluation of `(sigmaDomain F κ A iA).toFun` at index `1`. -/
@[simp, grind =] lemma sigmaDomain_toFun (F : PartialFunFamily.{uᵢ, u, v, 0} I X ℝ)
    (κ : ℕ+ → I) (A : BishopSubset.{u, v'} X)
    (iA : SubsetEmbedding A ((F.subseq κ).domFamily.interiorInter 1)) (a : A.Carrier) :
    (sigmaDomain F κ A iA).toFun a = (F.domFamily.subset (κ 1)).toFun ((iA a).1 1) := rfl

/-- `sigmaDomain F κ A iA` is subset-equivalent to `A`. -/
theorem sigmaDomain_subsetEquiv (F : PartialFunFamily.{uᵢ, u, v, 0} I X ℝ) (κ : ℕ+ → I)
    (A : BishopSubset.{u, v'} X)
    (iA : SubsetEmbedding A ((F.subseq κ).domFamily.interiorInter 1)) :
    SubsetEquiv (sigmaDomain F κ A iA) A :=
  ⟨⟨⟨fun a ↦ a, fun a ↦ Setoid.symm (iA.comm a)⟩⟩, ⟨⟨fun a ↦ a, fun a ↦ iA.comm a⟩⟩⟩

/-- Ordinary sequential partial-sum convergence of a `ℕ+`-indexed real series
`∑_{n=1}^∞ g n = l`. -/
@[expose] def HasSeriesSum (g : ℕ+ → ℝ) (l : ℝ) : Prop :=
  Filter.Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, g ⟨k + 1, Nat.succ_pos k⟩)
    Filter.atTop (nhds l)

/-- Ordinary sequential series sum `∑_{n=1}^∞ g n` in `ℝ`, defined as the limit of partial
sums. -/
@[expose] noncomputable def seriesSum (g : ℕ+ → ℝ) : ℝ :=
  Filter.limUnder Filter.atTop (fun N : ℕ ↦ ∑ k ∈ Finset.range N, g ⟨k + 1, Nat.succ_pos k⟩)

/-- Unfolding characterization of `HasSeriesSum`. -/
lemma hasSeriesSum_iff (g : ℕ+ → ℝ) (l : ℝ) :
    HasSeriesSum g l ↔
      Filter.Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, g ⟨k + 1, Nat.succ_pos k⟩)
        Filter.atTop (nhds l) :=
  Iff.rfl

/-- Limits of sequentially convergent `ℕ+`-indexed real series are unique. -/
lemma HasSeriesSum.unique {g : ℕ+ → ℝ} {l₁ l₂ : ℝ}
    (hg₁ : HasSeriesSum g l₁) (hg₂ : HasSeriesSum g l₂) : l₁ = l₂ :=
  tendsto_nhds_unique hg₁ hg₂

/-- Pointwise equality of terms preserves sequential series convergence. -/
lemma HasSeriesSum.congr_fun {g₁ g₂ : ℕ+ → ℝ} {l : ℝ}
    (hg : HasSeriesSum g₁ l) (h : ∀ n : ℕ+, g₂ n = g₁ n) : HasSeriesSum g₂ l :=
  hg.congr fun _ ↦ Finset.sum_congr rfl fun k _ ↦ (h ⟨k + 1, Nat.succ_pos k⟩).symm

/-- The terms of a sequentially convergent `ℕ+`-indexed real series converge to `0`. -/
lemma HasSeriesSum.tendsto_zero {g : ℕ+ → ℝ} {l : ℝ} (hg : HasSeriesSum g l) :
    Filter.Tendsto (fun k : ℕ ↦ g ⟨k + 1, Nat.succ_pos k⟩) Filter.atTop (nhds 0) := by
  have hg1 : Filter.Tendsto
      (fun N : ℕ ↦ ∑ k ∈ Finset.range (N + 1), g ⟨k + 1, Nat.succ_pos k⟩)
      Filter.atTop (nhds l) :=
    (Filter.tendsto_add_atTop_iff_nat 1).mpr hg
  have hsub : Filter.Tendsto
      (fun k : ℕ ↦ (∑ j ∈ Finset.range (k + 1), g ⟨j + 1, Nat.succ_pos j⟩) -
        ∑ j ∈ Finset.range k, g ⟨j + 1, Nat.succ_pos j⟩)
      Filter.atTop (nhds (l - l)) :=
    hg1.sub hg
  rw [sub_self] at hsub
  refine hsub.congr fun k ↦ ?_
  rw [Finset.sum_range_succ, add_sub_cancel_left]

/-- Unconditional `HasSum` on `ℕ+ → ℝ` implies sequential partial-sum convergence
`HasSeriesSum`. -/
lemma HasSum.hasSeriesSum {g : ℕ+ → ℝ} {l : ℝ} (hg : HasSum g l) : HasSeriesSum g l := by
  let e : ℕ ≃ ℕ+ :=
    { toFun := fun k ↦ ⟨k + 1, Nat.succ_pos k⟩
      invFun := fun n ↦ n.natPred
      left_inv := fun k ↦ by simp [PNat.natPred]
      right_inv := fun n ↦ Subtype.ext (Nat.sub_add_cancel n.pos) }
  exact ((Equiv.hasSum_iff e).mpr hg).tendsto_sum_nat

/-- If `g` sequentially sums to `l`, then `seriesSum g = l`. -/
lemma HasSeriesSum.seriesSum_eq {g : ℕ+ → ℝ} {l : ℝ} (hg : HasSeriesSum g l) :
    seriesSum g = l :=
  hg.limUnder_eq

/-- For an unconditionally summable `g : ℕ+ → ℝ`, `seriesSum g` coincides with
`∑' n : ℕ+, g n`. -/
lemma seriesSum_eq_tsum {g : ℕ+ → ℝ} (hg : Summable g) :
    seriesSum g = ∑' n : ℕ+, g n :=
  (HasSum.hasSeriesSum hg.hasSum).seriesSum_eq.trans hg.hasSum.tsum_eq.symm

/-- Two sequentially convergent series with unequal limits differ at some index `n : ℕ+`. -/
lemma HasSeriesSum.exists_ne_of_ne {g₁ g₂ : ℕ+ → ℝ} {l₁ l₂ : ℝ}
    (hg₁ : HasSeriesSum g₁ l₁) (hg₂ : HasSeriesSum g₂ l₂) (hne : l₁ ≠ l₂) :
    ∃ n : ℕ+, g₁ n ≠ g₂ n := by
  by_contra hcon
  push Not at hcon
  exact hne (hg₁.unique (hg₂.congr_fun hcon))

/-- The series partial function `∑_{n ∈ ℕ+} F_{κ(n)}` on `sigmaDomain F κ A iA`, given
sequential convergence of the pointwise series for every `a : A.Carrier`. -/
@[expose] noncomputable def sigmaPartialFun (F : PartialFunFamily.{uᵢ, u, v, 0} I X ℝ) (κ : ℕ+ → I)
    (A : BishopSubset.{u, v'} X)
    (iA : SubsetEmbedding A ((F.subseq κ).domFamily.interiorInter 1))
    (hsum : ∀ a : A.Carrier,
      ∃ l : ℝ, HasSeriesSum (fun n : ℕ+ ↦ F.apply (κ n) ((iA a).1 n)) l) :
    PartialFun.{u, v', 0} X ℝ where
  dom := sigmaDomain F κ A iA
  toFun a := seriesSum fun n : ℕ+ ↦ F.apply (κ n) ((iA a).1 n)
  map_equiv {a b} hab := by
    have hdep : DepOpEquiv (iA a).1 (iA b).1 :=
      (SubsetFamily.interiorInter_equiv_iff_depOpEquiv
        ((F.subseq κ).domFamily) 1 (iA a) (iA b)).mp (iA.map_equiv hab)
    have hterm : ∀ n : ℕ+, F.apply (κ n) ((iA a).1 n) = F.apply (κ n) ((iA b).1 n) := by
      intro n
      exact (real_equiv_iff _ _).mp (F.apply_map_equiv (κ n) ((depOpEquiv_def _ _).mp hdep n))
    obtain ⟨la, hla⟩ := hsum a
    have hlb : HasSeriesSum (fun n : ℕ+ ↦ F.apply (κ n) ((iA b).1 n)) la :=
      hla.congr_fun fun n ↦ (hterm n).symm
    rw [real_equiv_iff, hla.seriesSum_eq, hlb.seriesSum_eq]

/-- Domain of `sigmaPartialFun F κ A iA hsum`. -/
@[simp] lemma sigmaPartialFun_dom (F : PartialFunFamily.{uᵢ, u, v, 0} I X ℝ) (κ : ℕ+ → I)
    (A : BishopSubset.{u, v'} X)
    (iA : SubsetEmbedding A ((F.subseq κ).domFamily.interiorInter 1))
    (hsum : ∀ a : A.Carrier,
      ∃ l : ℝ, HasSeriesSum (fun n : ℕ+ ↦ F.apply (κ n) ((iA a).1 n)) l) :
    (sigmaPartialFun F κ A iA hsum).dom = sigmaDomain F κ A iA := rfl

/-- Evaluation of `sigmaPartialFun F κ A iA hsum`. -/
@[simp, grind =] lemma sigmaPartialFun_toFun (F : PartialFunFamily.{uᵢ, u, v, 0} I X ℝ)
    (κ : ℕ+ → I) (A : BishopSubset.{u, v'} X)
    (iA : SubsetEmbedding A ((F.subseq κ).domFamily.interiorInter 1))
    (hsum : ∀ a : A.Carrier,
      ∃ l : ℝ, HasSeriesSum (fun n : ℕ+ ↦ F.apply (κ n) ((iA a).1 n)) l)
    (a : (sigmaPartialFun F κ A iA hsum).dom.Carrier) :
    (sigmaPartialFun F κ A iA hsum).toFun a =
      seriesSum fun n : ℕ+ ↦ F.apply (κ n) ((iA a).1 n) := rfl

/-- When the pointwise series at `a` is unconditionally summable, `sigmaPartialFun` evaluates to
`∑' n : ℕ+, F.apply (κ n) ((iA a).1 n)`. -/
lemma sigmaPartialFun_toFun_of_summable (F : PartialFunFamily.{uᵢ, u, v, 0} I X ℝ) (κ : ℕ+ → I)
    (A : BishopSubset.{u, v'} X)
    (iA : SubsetEmbedding A ((F.subseq κ).domFamily.interiorInter 1))
    (hsum : ∀ a : A.Carrier,
      ∃ l : ℝ, HasSeriesSum (fun n : ℕ+ ↦ F.apply (κ n) ((iA a).1 n)) l)
    (a : (sigmaPartialFun F κ A iA hsum).dom.Carrier)
    (hs : Summable fun n : ℕ+ ↦ F.apply (κ n) ((iA a).1 n)) :
    (sigmaPartialFun F κ A iA hsum).toFun a = ∑' n : ℕ+, F.apply (κ n) ((iA a).1 n) :=
  seriesSum_eq_tsum hs

/-- If every component `F.partialFun (κ n)` is strongly extensional, then
`sigmaPartialFun F κ A iA hsum` is strongly extensional. -/
theorem sigmaPartialFun_isStronglyExtensional_of_forall [Inequality X]
    (F : PartialFunFamily.{uᵢ, u, v, 0} I X ℝ) (κ : ℕ+ → I)
    (A : BishopSubset.{u, v'} X)
    (iA : SubsetEmbedding A ((F.subseq κ).domFamily.interiorInter 1))
    (hsum : ∀ a : A.Carrier,
      ∃ l : ℝ, HasSeriesSum (fun n : ℕ+ ↦ F.apply (κ n) ((iA a).1 n)) l)
    (hse : ∀ n : ℕ+, (F.partialFun (κ n)).IsStronglyExtensional) :
    (sigmaPartialFun F κ A iA hsum).IsStronglyExtensional := by
  intro a b hab
  rw [sigmaPartialFun_toFun, sigmaPartialFun_toFun, real_neq_iff] at hab
  obtain ⟨la, hla⟩ := hsum a
  obtain ⟨lb, hlb⟩ := hsum b
  rw [hla.seriesSum_eq, hlb.seriesSum_eq] at hab
  obtain ⟨n, hn⟩ := hla.exists_ne_of_ne hlb hab
  have hfn : (F.partialFun (κ n)).toFun ((iA a).1 n) ≢
      (F.partialFun (κ n)).toFun ((iA b).1 n) :=
    (real_neq_iff _ _).mpr hn
  have hdn : (F.domFamily.subset (κ n)).toFun ((iA a).1 n) ≢
      (F.domFamily.subset (κ n)).toFun ((iA b).1 n) :=
    hse n hfn
  have ha1 : (F.domFamily.subset (κ n)).toFun ((iA a).1 n) ≈
      (sigmaDomain F κ A iA).toFun a :=
    (iA a).2 n 1
  have hb1 : (F.domFamily.subset (κ n)).toFun ((iA b).1 n) ≈
      (sigmaDomain F κ A iA).toFun b :=
    (iA b).2 n 1
  exact neq_respects ha1 hb1 hdn

/-- If `F` is a strongly extensional partial function family, then
`sigmaPartialFun F κ A iA hsum` is strongly extensional. -/
theorem sigmaPartialFun_isStronglyExtensional [Inequality X]
    (F : PartialFunFamily.{uᵢ, u, v, 0} I X ℝ) [F.IsStronglyExtensional] (κ : ℕ+ → I)
    (A : BishopSubset.{u, v'} X)
    (iA : SubsetEmbedding A ((F.subseq κ).domFamily.interiorInter 1))
    (hsum : ∀ a : A.Carrier,
      ∃ l : ℝ, HasSeriesSum (fun n : ℕ+ ↦ F.apply (κ n) ((iA a).1 n)) l) :
    (sigmaPartialFun F κ A iA hsum).IsStronglyExtensional :=
  sigmaPartialFun_isStronglyExtensional_of_forall F κ A iA hsum
    fun n ↦ PartialFunFamily.IsStronglyExtensional.se' (κ n)

end SigmaPartialFun

/-! ### 4. Pre-Integration Spaces -/

/-- A predicative pre-integration space `(X, I, Λ(X, ℝ), ∫)` over an inhabited set with
inequality `(X, =_X, ≠_X)`: a set `family` of strongly extensional real-valued partial functions
indexed by `I`, closed under scaling, addition, absolute value, and truncation by `1`, together
with a linear, continuous, normalized integral `integral : I → ℝ`. -/
structure PreIntegrationSpace.{uᵢ₀, u₀, v₀} (X : Type u₀) (I : Type uᵢ₀)
    [Setoid X] [Inequality X] [Setoid I] [Nonempty X] where
  /-- The underlying `I`-indexed family of real-valued partial functions on `X`. -/
  family : PartialFunFamily.{uᵢ₀, u₀, v₀, 0} I X ℝ
  /-- Every partial function in `family` is strongly extensional. -/
  isSE : family.IsStronglyExtensional
  /-- `family` is a set of partial functions: `PartialFun.Equiv` implies `≈` on `I`. -/
  isSet : family.IsPartialFunSet
  /-- Scalar multiplication operation `a • i` on indices. -/
  smulOp : ℝ → I → I
  /-- Addition operation `i + j` on indices. -/
  addOp : I → I → I
  /-- Absolute value operation `|i|` on indices. -/
  absOp : I → I
  /-- Unit truncation operation `i ∧ 1` on indices. -/
  cutOneOp : I → I
  /-- The integral functional `∫ i` on indices. -/
  integral : I → ℝ
  /-- Extensionality of the integral with respect to `≈` on `I`. -/
  integral_congr : ∀ {i j : I}, i ≈ j → integral i = integral j
  /-- `(PIS_1)` functional part: `a • f_i ≈ f_{a • i}`. -/
  pis1_fun : ∀ (i : I) (a : ℝ),
    PartialFun.Equiv (pSmul a (family.partialFun i)) (family.partialFun (smulOp a i))
  /-- `(PIS_1)` integral part: `∫ (a • i) = a * ∫ i`. -/
  pis1_int : ∀ (i : I) (a : ℝ), integral (smulOp a i) = a * integral i
  /-- `(PIS_2)` functional part: `f_i + f_j ≈ f_{i + j}`. -/
  pis2_fun : ∀ (i j : I),
    PartialFun.Equiv (pAdd (family.partialFun i) (family.partialFun j))
      (family.partialFun (addOp i j))
  /-- `(PIS_2)` integral part: `∫ (i + j) = ∫ i + ∫ j`. -/
  pis2_int : ∀ (i j : I), integral (addOp i j) = integral i + integral j
  /-- `(PIS_3)`: `|f_i| ≈ f_{|i|}`. -/
  pis3 : ∀ i : I, PartialFun.Equiv (pAbs (family.partialFun i)) (family.partialFun (absOp i))
  /-- `(PIS_4)`: `f_i ∧ 1 ≈ f_{i ∧ 1}`. -/
  pis4 : ∀ i : I,
    PartialFun.Equiv (pMinConst (family.partialFun i) 1) (family.partialFun (cutOneOp i))
  /-- Repaired `(PIS_5)` (Daniell continuity): for any non-negative sequence `κ : ℕ+ → I`
  whose integrals sum to `l < ∫ i`, there is a common domain point where `∑_n f_{κ n}` converges
  to `s < f_i`. -/
  pis5 : ∀ (i : I) (κ : ℕ+ → I),
    (∀ n : ℕ+, (family.partialFun (κ n)).IsNonneg) →
    ∀ l : ℝ, HasSum (fun n : ℕ+ ↦ integral (κ n)) l → l < integral i →
    ∃ (Φ : ((family.subseq κ).domFamily.interiorInter 1).Carrier)
      (u : (family.domFamily.subset i).Carrier),
      ((family.subseq κ).domFamily.interiorInter 1).toFun Φ ≈
        (family.domFamily.subset i).toFun u ∧
      ∃ s : ℝ, HasSum (fun n : ℕ+ ↦ family.apply (κ n) (Φ.1 n)) s ∧ s < family.apply i u
  /-- `(PIS_6)` normalization: there exists an index with integral `1`. -/
  pis6 : ∃ i : I, integral i = 1
  /-- `(PIS_7)` upward truncation limit: `∫ (n • ((n⁻¹ • i) ∧ 1)) → ∫ i`. -/
  pis7 : ∀ i : I,
    Filter.Tendsto
      (fun n : ℕ+ ↦ integral (smulOp (n : ℝ) (cutOneOp (smulOp ((n : ℝ)⁻¹) i))))
      Filter.atTop (nhds (integral i))
  /-- `(PIS_8)` downward truncation limit: `∫ (n⁻¹ • ((n • |i|) ∧ 1)) → 0`. -/
  pis8 : ∀ i : I,
    Filter.Tendsto
      (fun n : ℕ+ ↦ integral (smulOp ((n : ℝ)⁻¹) (cutOneOp (smulOp (n : ℝ) (absOp i)))))
      Filter.atTop (nhds 0)

namespace PreIntegrationSpace

section Ops
variable {X : Type u} {I : Type uᵢ} [Setoid X] [Inequality X] [Setoid I] [Nonempty X]

/-- The partial function `L.family.partialFun i` associated to an index `i : I`. -/
@[expose] def partialFun (L : PreIntegrationSpace.{uᵢ, u, v} X I) (i : I) :
    PartialFun.{u, v, 0} X ℝ :=
  L.family.partialFun i

/-- Definitional unfolding of `PreIntegrationSpace.partialFun`. -/
lemma partialFun_def (L : PreIntegrationSpace.{uᵢ, u, v} X I) (i : I) :
    L.partialFun i = L.family.partialFun i := rfl

/-- Domain of `L.partialFun i`. -/
@[simp] lemma partialFun_dom (L : PreIntegrationSpace.{uᵢ, u, v} X I) (i : I) :
    (L.partialFun i).dom = L.family.domFamily.subset i := rfl

/-- Evaluation of `L.partialFun i`. -/
@[simp, grind =] lemma partialFun_toFun (L : PreIntegrationSpace.{uᵢ, u, v} X I) (i : I)
    (a : (L.family.domFamily.subset i).Carrier) :
    (L.partialFun i).toFun a = L.family.apply i a := rfl

/-- The derived truncation operation `∧_a := •_a ∘ ∧_1 ∘ •_{a⁻¹}` on indices. -/
@[expose] noncomputable def cutOp (L : PreIntegrationSpace.{uᵢ, u, v} X I) (a : ℝ) (i : I) : I :=
  L.smulOp a (L.cutOneOp (L.smulOp a⁻¹ i))

/-- Definitional unfolding of `PreIntegrationSpace.cutOp`. -/
lemma cutOp_def (L : PreIntegrationSpace.{uᵢ, u, v} X I) (a : ℝ) (i : I) :
    L.cutOp a i = L.smulOp a (L.cutOneOp (L.smulOp a⁻¹ i)) := rfl

/-- The derived subtraction operation `i - j := i + (-1) • j` on indices. -/
@[expose] noncomputable def subOp (L : PreIntegrationSpace.{uᵢ, u, v} X I) (i j : I) : I :=
  L.addOp i (L.smulOp (-1) j)

/-- Definitional unfolding of `PreIntegrationSpace.subOp`. -/
lemma subOp_def (L : PreIntegrationSpace.{uᵢ, u, v} X I) (i j : I) :
    L.subOp i j = L.addOp i (L.smulOp (-1) j) := rfl

/-- The unrepaired `(PIS_5)` condition omitting non-negativity of `κ : ℕ+ → I`. -/
@[expose] def UnrepairedPIS5 (L : PreIntegrationSpace.{uᵢ, u, v} X I) : Prop :=
  ∀ (i : I) (κ : ℕ+ → I) (l : ℝ),
    HasSeriesSum (fun n : ℕ+ ↦ L.integral (κ n)) l → l < L.integral i →
    ∃ (Φ : ((L.family.subseq κ).domFamily.interiorInter 1).Carrier)
      (u : (L.family.domFamily.subset i).Carrier),
      ((L.family.subseq κ).domFamily.interiorInter 1).toFun Φ ≈
        (L.family.domFamily.subset i).toFun u ∧
      ∃ s : ℝ, HasSeriesSum (fun n : ℕ+ ↦ L.family.apply (κ n) (Φ.1 n)) s ∧
        s < L.family.apply i u

/-- Unfolding characterization of `PreIntegrationSpace.UnrepairedPIS5`. -/
lemma unrepairedPIS5_iff (L : PreIntegrationSpace.{uᵢ, u, v} X I) :
    L.UnrepairedPIS5 ↔
      ∀ (i : I) (κ : ℕ+ → I) (l : ℝ),
        HasSeriesSum (fun n : ℕ+ ↦ L.integral (κ n)) l → l < L.integral i →
        ∃ (Φ : ((L.family.subseq κ).domFamily.interiorInter 1).Carrier)
          (u : (L.family.domFamily.subset i).Carrier),
          ((L.family.subseq κ).domFamily.interiorInter 1).toFun Φ ≈
            (L.family.domFamily.subset i).toFun u ∧
          ∃ s : ℝ, HasSeriesSum (fun n : ℕ+ ↦ L.family.apply (κ n) (Φ.1 n)) s ∧
            s < L.family.apply i u :=
  Iff.rfl

/-- Every component `L.partialFun i` in a pre-integration space is strongly extensional. -/
lemma isSE_se (L : PreIntegrationSpace.{uᵢ, u, v} X I) (i : I) :
    (L.partialFun i).IsStronglyExtensional :=
  L.isSE.se' i

/-- Equivalence of partial functions `L.partialFun i` and `L.partialFun j` implies `i ≈ j`. -/
lemma isSet_inj_equiv (L : PreIntegrationSpace.{uᵢ, u, v} X I) {i j : I}
    (h : PartialFun.Equiv (L.partialFun i) (L.partialFun j)) : i ≈ j :=
  L.isSet.inj_equiv h

/-- Equivalence of indices `i ≈ j` induces `PartialFun.Equiv` of `L.partialFun i` and
`L.partialFun j`. -/
lemma partialFun_equiv_of_equiv (L : PreIntegrationSpace.{uᵢ, u, v} X I) {i j : I}
    (h : i ≈ j) : PartialFun.Equiv (L.partialFun i) (L.partialFun j) :=
  L.family.partialFun_equiv_of_equiv h

/-- Every absolute value index `L.absOp i` represents a non-negative partial function. -/
lemma isNonneg_absOp (L : PreIntegrationSpace.{uᵢ, u, v} X I) (i : I) :
    (L.partialFun (L.absOp i)).IsNonneg :=
  (PartialFun.isNonneg_congr (L.pis3 i)).mp (pAbs_isNonneg (L.partialFun i))

/-- Two domain points with equivalent images in `X` give equal values under `L.family.apply i`. -/
lemma apply_eq_of_toFun_equiv (L : PreIntegrationSpace.{uᵢ, u, v} X I) {i : I}
    {a b : (L.family.domFamily.subset i).Carrier}
    (hab : (L.family.domFamily.subset i).toFun a ≈ (L.family.domFamily.subset i).toFun b) :
    L.family.apply i a = L.family.apply i b :=
  L.family.apply_eq_of_toFun_equiv hab

/-- Scalar multiplication `L.smulOp a` respects `≈` on `I`. -/
theorem smulOp_congr (L : PreIntegrationSpace.{uᵢ, u, v} X I) {a : ℝ} {i j : I}
    (h : i ≈ j) : L.smulOp a i ≈ L.smulOp a j :=
  L.isSet_inj_equiv
    (PartialFun.equiv_trans (PartialFun.equiv_symm (L.pis1_fun i a))
      (PartialFun.equiv_trans (pSmul_congr a (L.partialFun_equiv_of_equiv h))
        (L.pis1_fun j a)))

/-- Addition `L.addOp` respects `≈` on `I`. -/
theorem addOp_congr (L : PreIntegrationSpace.{uᵢ, u, v} X I) {i₁ i₂ j₁ j₂ : I}
    (hi : i₁ ≈ i₂) (hj : j₁ ≈ j₂) : L.addOp i₁ j₁ ≈ L.addOp i₂ j₂ :=
  L.isSet_inj_equiv
    (PartialFun.equiv_trans (PartialFun.equiv_symm (L.pis2_fun i₁ j₁))
      (PartialFun.equiv_trans
        (pAdd_congr (L.partialFun_equiv_of_equiv hi)
          (L.partialFun_equiv_of_equiv hj))
        (L.pis2_fun i₂ j₂)))

/-- Absolute value `L.absOp` respects `≈` on `I`. -/
theorem absOp_congr (L : PreIntegrationSpace.{uᵢ, u, v} X I) {i j : I}
    (h : i ≈ j) : L.absOp i ≈ L.absOp j :=
  L.isSet_inj_equiv
    (PartialFun.equiv_trans (PartialFun.equiv_symm (L.pis3 i))
      (PartialFun.equiv_trans (pAbs_congr (L.partialFun_equiv_of_equiv h))
        (L.pis3 j)))

/-- Unit truncation `L.cutOneOp` respects `≈` on `I`. -/
theorem cutOneOp_congr (L : PreIntegrationSpace.{uᵢ, u, v} X I) {i j : I}
    (h : i ≈ j) : L.cutOneOp i ≈ L.cutOneOp j :=
  L.isSet_inj_equiv
    (PartialFun.equiv_trans (PartialFun.equiv_symm (L.pis4 i))
      (PartialFun.equiv_trans (pMinConst_congr 1 (L.partialFun_equiv_of_equiv h))
        (L.pis4 j)))

/-- General truncation `L.cutOp a` respects `≈` on `I`. -/
theorem cutOp_congr (L : PreIntegrationSpace.{uᵢ, u, v} X I) {a : ℝ} {i j : I}
    (h : i ≈ j) : L.cutOp a i ≈ L.cutOp a j :=
  L.smulOp_congr (L.cutOneOp_congr (L.smulOp_congr h))

/-- Subtraction `L.subOp` respects `≈` on `I`. -/
theorem subOp_congr (L : PreIntegrationSpace.{uᵢ, u, v} X I) {i₁ i₂ j₁ j₂ : I}
    (hi : i₁ ≈ i₂) (hj : j₁ ≈ j₂) : L.subOp i₁ j₁ ≈ L.subOp i₂ j₂ :=
  L.addOp_congr hi (L.smulOp_congr hj)

/-- Functional identity for `cutOp`: for `0 < a`, `f_i ∧ a ≈ f_{cutOp a i}`. -/
theorem pis_cutOp_fun (L : PreIntegrationSpace.{uᵢ, u, v} X I) (i : I) {a : ℝ} (ha : 0 < a) :
    PartialFun.Equiv (pMinConst (L.partialFun i) a) (L.partialFun (L.cutOp a i)) := by
  have h1 : PartialFun.Equiv (pMinConst (L.partialFun i) a)
      (pSmul a (pMinConst (pSmul a⁻¹ (L.partialFun i)) 1)) :=
    PartialFun.equiv_symm (pSmul_pMinConst_inv_equiv (L.partialFun i) ha)
  have h2 : PartialFun.Equiv (pSmul a (pMinConst (pSmul a⁻¹ (L.partialFun i)) 1))
      (pSmul a (L.partialFun (L.cutOneOp (L.smulOp a⁻¹ i)))) :=
    pSmul_congr a (PartialFun.equiv_trans (pMinConst_congr 1 (L.pis1_fun i a⁻¹))
      (L.pis4 (L.smulOp a⁻¹ i)))
  exact PartialFun.equiv_trans h1 (PartialFun.equiv_trans h2
    (L.pis1_fun (L.cutOneOp (L.smulOp a⁻¹ i)) a))

/-- Functional identity for `subOp`: `f_i - f_j ≈ f_{subOp i j}`. -/
theorem pis_sub_fun (L : PreIntegrationSpace.{uᵢ, u, v} X I) (i j : I) :
    PartialFun.Equiv (pSub (L.partialFun i) (L.partialFun j)) (L.partialFun (L.subOp i j)) :=
  PartialFun.equiv_trans
    (pAdd_congr (PartialFun.equiv_refl (L.partialFun i)) (L.pis1_fun j (-1)))
    (L.pis2_fun i (L.smulOp (-1) j))

/-- Linearity of the integral under subtraction: `∫ (subOp i j) = ∫ i - ∫ j`. -/
theorem pis_sub_int (L : PreIntegrationSpace.{uᵢ, u, v} X I) (i j : I) :
    L.integral (L.subOp i j) = L.integral i - L.integral j := by
  rw [subOp_def, L.pis2_int, L.pis1_int]
  ring

/-- `(PIS_7)` restated using `cutOp`: `∫ (cutOp n i) → ∫ i` as `n → ∞`. -/
theorem pis7_tendsto (L : PreIntegrationSpace.{uᵢ, u, v} X I) (i : I) :
    Filter.Tendsto (fun n : ℕ+ ↦ L.integral (L.cutOp (n : ℝ) i))
      Filter.atTop (nhds (L.integral i)) := by
  simpa only [cutOp_def] using L.pis7 i

/-- `(PIS_8)` restated using `cutOp`: `∫ (cutOp n⁻¹ |i|) → 0` as `n → ∞`. -/
theorem pis8_tendsto (L : PreIntegrationSpace.{uᵢ, u, v} X I) (i : I) :
    Filter.Tendsto (fun n : ℕ+ ↦ L.integral (L.cutOp (n : ℝ)⁻¹ (L.absOp i)))
      Filter.atTop (nhds 0) := by
  simpa only [cutOp_def, inv_inv] using L.pis8 i

end Ops

end PreIntegrationSpace

end Papers.arxiv_2207_08684.BishopMeasure
