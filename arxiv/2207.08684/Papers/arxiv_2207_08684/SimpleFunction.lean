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

public import Papers.arxiv_2207_08684.SimpleApprox

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Pre-Integration Space of Simple Functions

This module formalizes Theorem 9.9 from Section 9 of Petrakis and Zeuner,
*Pre-measure spaces and pre-integration spaces in predicative Bishop-Cheng measure theory*:
the absolute value operation `simpleAbsOp` and unit truncation operation `simpleCutOneOp` on
simple functions via their disjoint representation `disjrep`, the construction of the
pre-integration spaces `simplePreIntegrationSpaceStar` and `simplePreIntegrationSpace` on simple
functions over a pre-measure space, and a two-point counting counterexample showing that the
unrepaired `(PIS_5)` condition fails.

## Main declarations

- `Papers.arxiv_2207_08684.BishopMeasure.simpleAbsOp`,
  `Papers.arxiv_2207_08684.BishopMeasure.simplePartialFun_simpleAbsOp`
- `Papers.arxiv_2207_08684.BishopMeasure.simpleCutOneOp`,
  `Papers.arxiv_2207_08684.BishopMeasure.simplePartialFun_simpleCutOneOp`
- `Papers.arxiv_2207_08684.BishopMeasure.simplePreIntegrationSpaceStar`,
  `Papers.arxiv_2207_08684.BishopMeasure.simplePreIntegrationSpace`,
  and `@[simp]` accessor lemmas
- `Papers.arxiv_2207_08684.BishopMeasure.fin2CountingPreMeasure`,
  `Papers.arxiv_2207_08684.BishopMeasure.simple_unrepaired_pis5_false`

## Source correspondence

`PetrakisZeuner.tex` (Section 9, lines 2831–2833):
- Theorem 9.9 (lines 2831–2833): `simpleAbsOp`, `simpleCutOneOp`,
  `simplePartialFun_simpleAbsOp`, `simplePartialFun_simpleCutOneOp`,
  `simplePreIntegrationSpaceStar`, `simplePreIntegrationSpace`.

## Formalization Notes

In Theorem 9.9 (`PetrakisZeuner.tex:2831-2833`), the pre-integration space structure on simple
functions requires the repaired continuity axiom `(PIS_5)` (`PreIntegrationSpace.pis5`), which
restricts the sequence `κ : ℕ+ → SimpleFun I` to non-negative simple functions; the literal
unrepaired condition `PreIntegrationSpace.UnrepairedPIS5` fails even on a two-point counting
pre-measure space `fin2CountingPreMeasure` over `Fin 2` (`simple_unrepaired_pis5_false`).
-/

public section

namespace Papers.arxiv_2207_08684.BishopMeasure

open scoped Papers.arxiv_2207_08684.BishopMeasure

universe uᵢ u v

/-! ### 1. Absolute Value and Unit Truncation on Simple Functions -/

section SimpleOps
variable {X : Type u} {I : Type uᵢ} [Setoid X] [Inequality X] [Setoid I]

private lemma simplePartialFun_eq_coeff_of_disjoint' {C : ComplementedFamily.{uᵢ, u, v} I X}
    {d : SimpleFun I} (hd : IsDisjointSimple C d) {k : Fin d.len}
    {Φ : (simpleDom C d).Carrier}
    (hk : (C.complSubset (d.idx k)).InPos ((simpleDom C d).toFun Φ)) :
    (simplePartialFun C d).toFun Φ = d.coeff k := by
  rw [simplePartialFun_toFun]
  have hk_coord : (C.complSubset (d.idx k)).InPos ((C.complSubset (d.idx k)).dom.toFun (Φ.1 k)) :=
    (ComplementedSubset.inPos_iff _ _).mpr (by
      obtain ⟨a, ha⟩ := hk
      exact ⟨a, Setoid.trans ha (Setoid.symm (simpleDom_toFun_equiv C d Φ k))⟩)
  rw [Finset.sum_eq_single k]
  · rw [charReal_eq_one_of_inPos hk_coord, mul_one]
  · intro l _ hlk
    have hnot : ¬ (C.complSubset (d.idx l)).InPos
        ((C.complSubset (d.idx l)).dom.toFun (Φ.1 l)) := fun ⟨b, hb⟩ ↦
      ((isDisjointSimple_iff_not_inPos_and C d).mp hd l k hlk) _
        ⟨⟨b, Setoid.trans hb (simpleDom_toFun_equiv C d Φ l)⟩, hk⟩
    rw [charReal_eq_zero_of_not_inPos hnot, mul_zero]
  · intro hk_abs; exact False.elim (hk_abs (Finset.mem_univ k))

private lemma simplePartialFun_eq_zero_of_not_inPos {C : ComplementedFamily.{uᵢ, u, v} I X}
    {d : SimpleFun I} {Φ : (simpleDom C d).Carrier}
    (hnot : ∀ k : Fin d.len, ¬ (C.complSubset (d.idx k)).InPos ((simpleDom C d).toFun Φ)) :
    (simplePartialFun C d).toFun Φ = 0 := by
  rw [simplePartialFun_toFun]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hk : ¬ (C.complSubset (d.idx k)).InPos ((C.complSubset (d.idx k)).dom.toFun (Φ.1 k)) :=
    fun ⟨a, ha⟩ ↦ hnot k ⟨a, Setoid.trans ha (simpleDom_toFun_equiv C d Φ k)⟩
  rw [charReal_eq_zero_of_not_inPos hk, mul_zero]

private lemma simplePartialFun_comp_disjoint (C : ComplementedFamily.{uᵢ, u, v} I X)
    {d : SimpleFun I} (hd : IsDisjointSimple C d) (g : ℝ → ℝ) (hg0 : g 0 = 0)
    (Φ : (simpleDom C d).Carrier) :
    (simplePartialFun C ⟨d.len, fun k ↦ g (d.coeff k), d.idx⟩).toFun Φ =
      g ((simplePartialFun C d).toFun Φ) := by
  classical
  let d' : SimpleFun I := ⟨d.len, fun k ↦ g (d.coeff k), d.idx⟩
  have hd' : IsDisjointSimple C d' := by
    rw [isDisjointSimple_iff_not_inPos_and] at hd ⊢; exact hd
  by_cases hex : ∃ k : Fin d.len, (C.complSubset (d.idx k)).InPos ((simpleDom C d).toFun Φ)
  · obtain ⟨k, hk⟩ := hex
    rw [simplePartialFun_eq_coeff_of_disjoint' hd hk,
      simplePartialFun_eq_coeff_of_disjoint' hd' (k := k) hk]
  · push Not at hex
    rw [simplePartialFun_eq_zero_of_not_inPos hex,
      simplePartialFun_eq_zero_of_not_inPos (d := d') hex, hg0]

variable [Nonempty X]

/-- Pointwise absolute value `|v|` on simple functions via `disjrep M v`. -/
@[expose] noncomputable def simpleAbsOp (M : PreMeasureSpaceStar.{uᵢ, u, v} X I) (v : SimpleFun I) :
    SimpleFun I where
  len := (disjrep M v).len
  coeff k := |(disjrep M v).coeff k|
  idx := (disjrep M v).idx

/-- Definitional characterization of `simpleAbsOp`. -/
lemma simpleAbsOp_def (M : PreMeasureSpaceStar.{uᵢ, u, v} X I) (v : SimpleFun I) :
    simpleAbsOp M v =
      ⟨(disjrep M v).len, fun k ↦ |(disjrep M v).coeff k|, (disjrep M v).idx⟩ := rfl

@[simp] lemma simpleAbsOp_len (M : PreMeasureSpaceStar.{uᵢ, u, v} X I) (v : SimpleFun I) :
    (simpleAbsOp M v).len = (disjrep M v).len := rfl
@[simp, grind =] lemma simpleAbsOp_coeff (M : PreMeasureSpaceStar.{uᵢ, u, v} X I)
    (v : SimpleFun I) (k : Fin (disjrep M v).len) :
    (simpleAbsOp M v).coeff k = |(disjrep M v).coeff k| := rfl
@[simp, grind =] lemma simpleAbsOp_idx (M : PreMeasureSpaceStar.{uᵢ, u, v} X I)
    (v : SimpleFun I) (k : Fin (disjrep M v).len) :
    (simpleAbsOp M v).idx k = (disjrep M v).idx k := rfl
@[simp] lemma simpleDom_simpleAbsOp (M : PreMeasureSpaceStar.{uᵢ, u, v} X I) (v : SimpleFun I) :
    simpleDom M.family (simpleAbsOp M v) = simpleDom M.family (disjrep M v) := rfl

/-- Absolute value compatibility: `simplePartialFun M.family (simpleAbsOp M v)` is equivalent
to `pAbs (simplePartialFun M.family v)`. -/
theorem simplePartialFun_simpleAbsOp (M : PreMeasureSpaceStar.{uᵢ, u, v} X I) (v : SimpleFun I) :
    PartialFun.Equiv (simplePartialFun M.family (simpleAbsOp M v))
      (pAbs (simplePartialFun M.family v)) := by
  refine PartialFun.equiv_trans ?_ (pAbs_congr (disjrep_equiv M v))
  refine partialFun_real_equiv_iff_dom_inter.mpr ⟨subsetEquiv_refl _, fun p ↦ ?_⟩
  let Φ₁ : (simpleDom M.family (simpleAbsOp M v)).Carrier := p.1.1
  let Φ₂ : (simpleDom M.family (disjrep M v)).Carrier := p.1.2
  have hval := toFun_eq_of_dom_equiv (simplePartialFun M.family (disjrep M v))
    (p.2 : (simpleDom M.family (disjrep M v)).toFun Φ₁ ≈
      (simpleDom M.family (disjrep M v)).toFun Φ₂)
  change (simplePartialFun M.family (simpleAbsOp M v)).toFun Φ₁ =
    |(simplePartialFun M.family (disjrep M v)).toFun Φ₂|
  rw [← hval]
  exact simplePartialFun_comp_disjoint M.family (disjrep_isDisjointSimple M v) abs abs_zero Φ₁

/-- Pointwise unit truncation `v ∧ 1` on simple functions via `disjrep M v`. -/
@[expose]
noncomputable def simpleCutOneOp (M : PreMeasureSpaceStar.{uᵢ, u, v} X I) (v : SimpleFun I) :
    SimpleFun I where
  len := (disjrep M v).len
  coeff k := min ((disjrep M v).coeff k) 1
  idx := (disjrep M v).idx

/-- Definitional characterization of `simpleCutOneOp`. -/
lemma simpleCutOneOp_def (M : PreMeasureSpaceStar.{uᵢ, u, v} X I) (v : SimpleFun I) :
    simpleCutOneOp M v =
      ⟨(disjrep M v).len, fun k ↦ min ((disjrep M v).coeff k) 1, (disjrep M v).idx⟩ := rfl

@[simp] lemma simpleCutOneOp_len (M : PreMeasureSpaceStar.{uᵢ, u, v} X I) (v : SimpleFun I) :
    (simpleCutOneOp M v).len = (disjrep M v).len := rfl
@[simp, grind =] lemma simpleCutOneOp_coeff (M : PreMeasureSpaceStar.{uᵢ, u, v} X I)
    (v : SimpleFun I) (k : Fin (disjrep M v).len) :
    (simpleCutOneOp M v).coeff k = min ((disjrep M v).coeff k) 1 := rfl
@[simp, grind =] lemma simpleCutOneOp_idx (M : PreMeasureSpaceStar.{uᵢ, u, v} X I)
    (v : SimpleFun I) (k : Fin (disjrep M v).len) :
    (simpleCutOneOp M v).idx k = (disjrep M v).idx k := rfl
@[simp] lemma simpleDom_simpleCutOneOp (M : PreMeasureSpaceStar.{uᵢ, u, v} X I) (v : SimpleFun I) :
    simpleDom M.family (simpleCutOneOp M v) = simpleDom M.family (disjrep M v) := rfl

/-- Unit truncation compatibility: `simplePartialFun M.family (simpleCutOneOp M v)` is equivalent
to `pMinConst (simplePartialFun M.family v) 1`. -/
theorem simplePartialFun_simpleCutOneOp (M : PreMeasureSpaceStar.{uᵢ, u, v} X I)
    (v : SimpleFun I) :
    PartialFun.Equiv (simplePartialFun M.family (simpleCutOneOp M v))
      (pMinConst (simplePartialFun M.family v) 1) := by
  refine PartialFun.equiv_trans ?_ (pMinConst_congr 1 (disjrep_equiv M v))
  refine partialFun_real_equiv_iff_dom_inter.mpr ⟨?_, fun p ↦ ?_⟩
  · refine subsetEquiv_of_forall_iff fun x ↦ ?_
    rw [pMinConst_dom, simplePartialFun_dom, simplePartialFun_dom, simpleDom_simpleCutOneOp,
      exists_inter_equiv_iff]
    exact ⟨fun hx ↦ ⟨hx, ⟨x, by simp only [BishopSubset.univ_toFun]; exact Setoid.refl x⟩⟩,
      fun hx ↦ hx.1⟩
  · let Φ₁ : (simpleDom M.family (simpleCutOneOp M v)).Carrier := p.1.1
    let Φ₂ : (simpleDom M.family (disjrep M v)).Carrier := p.1.2.1.1
    have hval := toFun_eq_of_dom_equiv (simplePartialFun M.family (disjrep M v))
      (p.2 : (simpleDom M.family (disjrep M v)).toFun Φ₁ ≈
        (simpleDom M.family (disjrep M v)).toFun Φ₂)
    change (simplePartialFun M.family (simpleCutOneOp M v)).toFun Φ₁ =
      min ((simplePartialFun M.family (disjrep M v)).toFun Φ₂) 1
    rw [← hval]
    exact simplePartialFun_comp_disjoint M.family (disjrep_isDisjointSimple M v)
      (fun t ↦ min t 1) (min_eq_left zero_le_one) Φ₁

end SimpleOps

/-! ### 2. Measure, Summation, and Series Helpers for `(PIS_5)`–`(PIS_8)` -/

section PisHelpers
variable {X : Type u} {I : Type uᵢ} [Setoid X] [Inequality X] [Setoid I]

private lemma exists_simpleDom_add_iff (C : ComplementedFamily.{uᵢ, u, v} I X)
    (v w : SimpleFun I) (x : X) :
    (∃ Φ : (simpleDom C (v.add w)).Carrier, (simpleDom C (v.add w)).toFun Φ ≈ x) ↔
      (∃ Φ₁ : (simpleDom C v).Carrier, (simpleDom C v).toFun Φ₁ ≈ x) ∧
      (∃ Φ₂ : (simpleDom C w).Carrier, (simpleDom C w).toFun Φ₂ ≈ x) := by
  have heqv := simpleDom_add C v w
  rw [← exists_inter_equiv_iff]
  exact ⟨fun ⟨Φ, hΦ⟩ ↦ let ⟨e⟩ := heqv.1; ⟨e Φ, Setoid.trans (e.comm Φ) hΦ⟩,
    fun ⟨p, hp⟩ ↦ let ⟨e⟩ := heqv.2; ⟨e p, Setoid.trans (e.comm p) hp⟩⟩

private def sumSimpleFun : (m : ℕ) → (Fin (m + 1) → SimpleFun I) → SimpleFun I
  | 0, f => f 0
  | m + 1, f => (sumSimpleFun m (fun k ↦ f k.castSucc)).add (f (Fin.last (m + 1)))

private lemma exists_simpleDom_sumSimpleFun_iff (C : ComplementedFamily.{uᵢ, u, v} I X) :
    ∀ (m : ℕ) (f : Fin (m + 1) → SimpleFun I) (x : X),
      (∃ Φ : (simpleDom C (sumSimpleFun m f)).Carrier,
        (simpleDom C (sumSimpleFun m f)).toFun Φ ≈ x) ↔
        ∀ k : Fin (m + 1), ∃ Ψ : (simpleDom C (f k)).Carrier, (simpleDom C (f k)).toFun Ψ ≈ x
  | 0, f, x => ⟨fun ⟨Φ, hΦ⟩ k ↦ by rw [Fin.eq_zero k]; exact ⟨Φ, hΦ⟩, fun h ↦ h 0⟩
  | m + 1, f, x => by
    rw [sumSimpleFun, exists_simpleDom_add_iff, exists_simpleDom_sumSimpleFun_iff C m]
    exact ⟨fun ⟨h1, h2⟩ k ↦ Fin.lastCases h2 h1 k,
      fun h ↦ ⟨fun k ↦ h k.castSucc, h (Fin.last (m + 1))⟩⟩

private lemma simplePartialFun_sumSimpleFun_eq (C : ComplementedFamily.{uᵢ, u, v} I X) :
    ∀ (m : ℕ) (f : Fin (m + 1) → SimpleFun I)
      (Φ : (simpleDom C (sumSimpleFun m f)).Carrier)
      (Ψ : ∀ k : Fin (m + 1), (simpleDom C (f k)).Carrier),
      (∀ k : Fin (m + 1),
        (simpleDom C (f k)).toFun (Ψ k) ≈ (simpleDom C (sumSimpleFun m f)).toFun Φ) →
      (simplePartialFun C (sumSimpleFun m f)).toFun Φ =
        ∑ k : Fin (m + 1), (simplePartialFun C (f k)).toFun (Ψ k)
  | 0, f, Φ, Ψ, hΨ => by
    rw [Fin.sum_univ_one]
    exact toFun_eq_of_dom_equiv (simplePartialFun C (f 0)) (Setoid.symm (hΨ 0))
  | m + 1, f, Φ, Ψ, hΨ => by
    let v₀ := sumSimpleFun m (fun k ↦ f k.castSucc)
    let w₀ := f (Fin.last (m + 1))
    obtain ⟨q, hq, hval⟩ := exists_eq_of_le (simplePartialFun_add C v₀ w₀).1 Φ
    have hq1 : (simpleDom C v₀).toFun q.1.1 ≈ (simpleDom C (sumSimpleFun (m + 1) f)).toFun Φ := hq
    have hq2 : (simpleDom C w₀).toFun q.1.2 ≈
        (simpleDom C (sumSimpleFun (m + 1) f)).toFun Φ := Setoid.trans (Setoid.symm q.2) hq1
    have ih := simplePartialFun_sumSimpleFun_eq C m (fun k ↦ f k.castSucc) q.1.1
      (fun k ↦ Ψ k.castSucc) fun k ↦ Setoid.trans (hΨ k.castSucc) (Setoid.symm hq1)
    have hlast := toFun_eq_of_dom_equiv (simplePartialFun C w₀)
      (Setoid.trans hq2 (Setoid.symm (hΨ (Fin.last (m + 1)))))
    change (simplePartialFun C (v₀.add w₀)).toFun Φ = _
    rw [← hval, pAdd_toFun, ih, hlast, Fin.sum_univ_castSucc (n := m + 1)]

private lemma simplePartialFun_sumSimpleFun_isNonneg (C : ComplementedFamily.{uᵢ, u, v} I X)
    (m : ℕ) (f : Fin (m + 1) → SimpleFun I)
    (hf : ∀ k : Fin (m + 1), (simplePartialFun C (f k)).IsNonneg) :
    (simplePartialFun C (sumSimpleFun m f)).IsNonneg := by
  intro Φ; classical
  have hex := (exists_simpleDom_sumSimpleFun_iff C m f
    ((simpleDom C (sumSimpleFun m f)).toFun Φ)).mp ⟨Φ, Setoid.refl _⟩
  rw [simplePartialFun_sumSimpleFun_eq C m f Φ (fun k ↦ Classical.choose (hex k))
    fun k ↦ Classical.choose_spec (hex k)]
  exact Finset.sum_nonneg fun k _ ↦ hf k _

private def natEquivPNat : ℕ ≃ ℕ+ where
  toFun n := ⟨n + 1, Nat.succ_pos n⟩
  invFun n := n.natPred
  left_inv n := by simp [PNat.natPred]
  right_inv n := Subtype.ext (Nat.sub_add_cancel n.pos)

private noncomputable def blockStep (a : ℕ → ℝ) (l : ℝ) (prev : ℕ) (eps : ℝ) : ℕ := by
  classical
  exact if h : ∃ N : ℕ, prev < N ∧ l - eps < ∑ k ∈ Finset.range N, a k then
    Classical.choose h else prev + 1

private lemma blockStep_spec {a : ℕ → ℝ} {l : ℝ} (hl : HasSum a l) (prev : ℕ) {eps : ℝ}
    (heps : 0 < eps) :
    prev < blockStep a l prev eps ∧ l - eps < ∑ k ∈ Finset.range (blockStep a l prev eps), a k := by
  classical
  have hex : ∃ N : ℕ, prev < N ∧ l - eps < ∑ k ∈ Finset.range N, a k :=
    ((Filter.eventually_gt_atTop prev).and
      ((tendsto_order.mp hl.tendsto_sum_nat).1 (l - eps) (sub_lt_self l heps))).exists
  simpa only [blockStep, dite_eq_left hex] using Classical.choose_spec hex

private noncomputable def blockPartition (a : ℕ → ℝ) (l : ℝ) (δ : ℕ → ℝ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => blockStep a l (blockPartition a l δ m) (δ m)

private lemma blockPartition_lt_succ {a : ℕ → ℝ} {l : ℝ} (hl : HasSum a l)
    {δ : ℕ → ℝ} (hδ : ∀ m, 0 < δ m) (m : ℕ) :
    blockPartition a l δ m < blockPartition a l δ (m + 1) :=
  (blockStep_spec hl (blockPartition a l δ m) (hδ m)).1

private lemma blockPartition_tail_lt {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) {l : ℝ} (hl : HasSum a l)
    {δ : ℕ → ℝ} (hδ : ∀ m, 0 < δ m) (m : ℕ) :
    ∑ k ∈ Finset.Ico (blockPartition a l δ (m + 1)) (blockPartition a l δ (m + 2)), a k < δ m := by
  have hlt1 := (blockStep_spec hl (blockPartition a l δ m) (hδ m)).2
  change l - δ m < ∑ k ∈ Finset.range (blockPartition a l δ (m + 1)), a k at hlt1
  have hsum_split := Finset.sum_range_add_sum_Ico a (blockPartition_lt_succ hl hδ (m + 1)).le
  have hsum_le : ∑ k ∈ Finset.range (blockPartition a l δ (m + 2)), a k ≤ l :=
    sum_le_hasSum (Finset.range _) (fun k _ ↦ ha k) hl
  linarith

private lemma exists_block_mem {η : ℕ → ℕ} (hη0 : η 0 = 0) (hη_mono : ∀ m, η m < η (m + 1))
    (k : ℕ) : ∃ m : ℕ, η m ≤ k ∧ k < η (m + 1) := by
  induction k with
  | zero => have h0 := hη_mono 0; rw [hη0] at h0; exact ⟨0, hη0.le, h0⟩
  | succ k ih =>
    obtain ⟨m, hm1, hm2⟩ := ih
    by_cases hlt : k + 1 < η (m + 1)
    · exact ⟨m, Nat.le_succ_of_le hm1, hlt⟩
    · have heq : k + 1 = η (m + 1) := le_antisymm hm2 (not_lt.mp hlt)
      exact ⟨m + 1, heq.ge, heq ▸ hη_mono (m + 1)⟩

private lemma block_le_self {η : ℕ → ℕ} (hη_mono : ∀ m, η m < η (m + 1)) (m : ℕ) : m ≤ η m := by
  induction m with
  | zero => exact Nat.zero_le _
  | succ m ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (hη_mono m))

private lemma sum_block_range_eq {b : ℕ → ℝ} {η : ℕ → ℕ} (hη0 : η 0 = 0)
    (hη_mono : ∀ m, η m < η (m + 1)) (N : ℕ) :
    ∑ m ∈ Finset.range N, ∑ k ∈ Finset.Ico (η m) (η (m + 1)), b k =
      ∑ k ∈ Finset.range (η N), b k := by
  induction N with
  | zero => simp [hη0]
  | succ N ih => rw [Finset.sum_range_succ, ih, Finset.sum_range_add_sum_Ico b (hη_mono N).le]

private lemma hasSum_of_block_hasSum {b : ℕ → ℝ} (hb : ∀ k, 0 ≤ b k)
    {η : ℕ → ℕ} (hη0 : η 0 = 0) (hη_mono : ∀ m, η m < η (m + 1)) {s : ℝ}
    (hblock : HasSum (fun m ↦ ∑ k ∈ Finset.Ico (η m) (η (m + 1)), b k) s) : HasSum b s := by
  have hb_sum : Summable b := by
    refine summable_of_sum_range_le (c := s) hb fun N ↦ ?_
    calc ∑ k ∈ Finset.range N, b k
        ≤ ∑ k ∈ Finset.range (η N), b k :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (block_le_self hη_mono N))
            fun k _ _ ↦ hb k
      _ = ∑ m ∈ Finset.range N, ∑ k ∈ Finset.Ico (η m) (η (m + 1)), b k :=
          (sum_block_range_eq hη0 hη_mono N).symm
      _ ≤ s := sum_le_hasSum (Finset.range N) (fun m _ ↦ Finset.sum_nonneg fun k _ ↦ hb k) hblock
  have htend_b : Filter.Tendsto (fun N ↦ ∑ k ∈ Finset.range (η N), b k)
      Filter.atTop (nhds (∑' k, b k)) :=
    hb_sum.hasSum.tendsto_sum_nat.comp
      (Filter.tendsto_atTop_mono (block_le_self hη_mono) Filter.tendsto_id)
  have htend_s : Filter.Tendsto (fun N ↦ ∑ k ∈ Finset.range (η N), b k)
      Filter.atTop (nhds s) := by
    simpa only [← sum_block_range_eq hη0 hη_mono] using hblock.tendsto_sum_nat
  exact (tendsto_nhds_unique htend_b htend_s) ▸ hb_sum.hasSum

private lemma sum_ico_eq_fin {f : ℕ → ℝ} {a b : ℕ} (hab : a < b) :
    ∑ k ∈ Finset.Ico a b, f k = ∑ t : Fin ((b - a - 1) + 1), f (a + t.1) := by
  have hlen : b - a - 1 + 1 = b - a := Nat.sub_add_cancel (Nat.sub_pos_of_lt hab)
  rw [Fin.sum_univ_eq_sum_range (fun t ↦ f (a + t)) (b - a - 1 + 1), hlen,
    Finset.sum_Ico_eq_sum_range]

private lemma hasSum_half_pow_mul (x : ℝ) :
    HasSum (fun m : ℕ ↦ (1 / 2 : ℝ) ^ (m + 2) * x) (x / 2) := by
  have hgeom : HasSum (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m) 2 := by
    have h := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    norm_num at h; exact h
  have hmul := hgeom.mul_left ((1 / 4 : ℝ) * x)
  have heq : (fun m : ℕ ↦ (1 / 4 : ℝ) * x * (1 / 2 : ℝ) ^ m) =
      fun m : ℕ ↦ (1 / 2 : ℝ) ^ (m + 2) * x := by
    ext m; rw [pow_add]; ring
  rw [heq] at hmul; convert hmul using 1; ring

variable [Nonempty X]

private lemma simpleRawIntegral_sumSimpleFun (M : PreMeasureSpaceStar.{uᵢ, u, v} X I) :
    ∀ (m : ℕ) (f : Fin (m + 1) → SimpleFun I),
      simpleRawIntegral M (sumSimpleFun m f) = ∑ k : Fin (m + 1), simpleRawIntegral M (f k)
  | 0, f => by simp [sumSimpleFun]
  | m + 1, f => by
    rw [sumSimpleFun, simpleRawIntegral_add, simpleRawIntegral_sumSimpleFun M m,
      Fin.sum_univ_castSucc (n := m + 1)]

private lemma mu_andOp_diffOp_ge (M : PreMeasureSpaceStar.{uᵢ, u, v} X I)
    {a j k : I} (hpos : SubsetLE (M.complSubset a).pos (M.complSubset j).pos) :
    M.mu a - M.mu k ≤ M.mu (M.andOp a (M.diffOp j k)) := by
  have hpms := M.pms2Star a (M.diffOp j k)
  have hle : M.mu (M.diffOp a (M.diffOp j k)) ≤ M.mu k := by
    refine M.pre10_2_iv (n := 1) (fun _ : Fin (1 : ℕ+) ↦ a) fun p ↦ ?_
    let z₁ : (M.complSubset (M.diffOp a (M.diffOp j k))).dom.Carrier := p.1.1.1.1
    let z₂ : (M.complSubset k).dom.Carrier := p.1.1.1.2
    let x := (M.complSubset (M.diffOp a (M.diffOp j k))).dom.toFun z₁
    by_cases hx : (M.complSubset (M.diffOp a (M.diffOp j k))).InPos x
    · rw [ComplementedSubset.inPos_congr (M.complSubset_diffOp a (M.diffOp j k)) x,
        inPos_cDiff] at hx
      obtain ⟨pa, hpa⟩ := hx.1; obtain ⟨e⟩ := hpos
      have hj_pos : (M.complSubset j).InPos x := ⟨e pa, Setoid.trans (e.comm pa) hpa⟩
      have hd_neg := hx.2
      rw [ComplementedSubset.inNeg_congr (M.complSubset_diffOp j k) x, inNeg_cDiff] at hd_neg
      have hk_pos : (M.complSubset k).InPos x := by
        rcases hd_neg with (⟨_, hkp⟩ | ⟨hjn, _⟩) | ⟨hjn, _⟩
        · exact hkp
        · exact False.elim ((M.complSubset j).not_inPos_and_inNeg x ⟨hj_pos, hjn⟩)
        · exact False.elim ((M.complSubset j).not_inPos_and_inNeg x ⟨hj_pos, hjn⟩)
      obtain ⟨pk, hpk⟩ := hk_pos
      rw [charReal_eq_one_of_inPos ⟨pk, Setoid.trans hpk p.1.1.2⟩]
      exact charReal_le_one _ _
    · rw [charReal_eq_zero_of_not_inPos hx]; exact charReal_nonneg _ _
  linarith

private lemma simple_eval_neg_finOrOp (M : PreMeasureSpaceStar.{uᵢ, u, v} X I)
    (v : SimpleFun I) :
    (∀ p : ((M.complSubset (M.finOrOp v.idx)).neg.inter (simpleDom M.family v)).Carrier,
        (simplePartialFun M.family v).toFun p.1.2 ≤ 0) ∧
      ∀ Φ : (simpleDom M.family v).Carrier,
        (simplePartialFun M.family v).toFun Φ ≤ (∑ k : Fin v.len, |v.coeff k|) + 1 := by
  refine ⟨fun p ↦ ?_, fun Φ ↦ ?_⟩
  · have hneg : (M.complSubset (M.finOrOp v.idx)).InNeg ((simpleDom M.family v).toFun p.1.2) :=
      ⟨p.1.1, p.2⟩
    rw [M.inNeg_finOrOp_iff v.idx] at hneg
    rw [simplePartialFun_toFun]
    have hsum0 : (∑ k : Fin v.len,
        v.coeff k * (charReal (M.family.complSubset (v.idx k))).toFun (p.1.2.1 k)) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by
        obtain ⟨b, hb⟩ := hneg k
        have hchar0 : (charReal (M.family.complSubset (v.idx k))).toFun (p.1.2.1 k) = 0 :=
          (charReal_eq_zero_iff (M.family.complSubset (v.idx k)) (p.1.2.1 k)).mpr
            ⟨b, Setoid.trans hb (Setoid.symm (simpleDom_toFun_equiv M.family v p.1.2 k))⟩
        rw [hchar0, mul_zero]
    linarith
  · rw [simplePartialFun_toFun]
    have hle : ∑ k : Fin v.len,
        v.coeff k * (charReal (M.family.complSubset (v.idx k))).toFun (Φ.1 k) ≤
        ∑ k : Fin v.len, |v.coeff k| := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have h0 := charReal_nonneg (M.family.complSubset (v.idx k)) (Φ.1 k)
      have h1 := charReal_le_one (M.family.complSubset (v.idx k)) (Φ.1 k)
      rcases le_total 0 (v.coeff k) with hpos | hneg
      · exact le_trans (mul_le_mul_of_nonneg_left h1 hpos) (by rw [mul_one]; exact le_abs_self _)
      · exact le_trans (mul_nonpos_of_nonpos_of_nonneg hneg h0) (abs_nonneg _)
    linarith

private lemma pis5_pms4_inhabitant (M : PreMeasureSpaceStar.{uᵢ, u, v} X I)
    (j : I) (jSeq : ℕ → I) {α : ℝ} (hα : 0 < α) (hα_le : α ≤ M.mu j)
    (hjSeq_mu : ∀ m : ℕ, M.mu (jSeq m) ≤ (1 / 2 : ℝ) ^ (m + 2) * α) :
    ∃ x : X, (M.complSubset j).InPos x ∧ ∀ m : ℕ, (M.complSubset (jSeq m)).InNeg x := by
  let αSeq : ℕ → I := fun m ↦ match m with | 0 => j | m + 1 => M.diffOp j (jSeq m)
  let δSeq : ℕ → I := iterBinOp M.andOp αSeq
  have hδ_pos_sub : ∀ m : ℕ, SubsetLE (M.complSubset (δSeq m)).pos (M.complSubset j).pos := by
    intro m; induction m with
    | zero =>
      change SubsetLE (M.complSubset (iterBinOp M.andOp αSeq 0)).pos (M.complSubset j).pos
      rw [iterBinOp_zero]; exact subsetLE_refl _
    | succ m ih =>
      change SubsetLE (M.complSubset (iterBinOp M.andOp αSeq (m + 1))).pos (M.complSubset j).pos
      rw [iterBinOp_succ]; refine subsetLE_trans ?_ ih; rw [subsetLE_iff_forall_exists]; intro a'
      have ha_pos : (M.complSubset (M.andOp (δSeq m) (αSeq (m + 1)))).InPos
          ((M.complSubset _).pos.toFun a') := ⟨a', Setoid.refl _⟩
      rw [ComplementedSubset.inPos_congr (M.complSubset_andOp _ _) _, inPos_cAnd] at ha_pos
      exact ha_pos.1
  have hδ_mu_ge : ∀ m : ℕ, M.mu j - ∑ t ∈ Finset.range m, M.mu (jSeq t) ≤ M.mu (δSeq m) := by
    intro m; induction m with
    | zero =>
      change M.mu j - ∑ t ∈ Finset.range 0, M.mu (jSeq t) ≤ M.mu (iterBinOp M.andOp αSeq 0)
      rw [iterBinOp_zero, Finset.range_zero, Finset.sum_empty, sub_zero]
    | succ m ih =>
      change M.mu j - ∑ t ∈ Finset.range (m + 1), M.mu (jSeq t) ≤
        M.mu (iterBinOp M.andOp αSeq (m + 1))
      rw [iterBinOp_succ, Finset.sum_range_succ]
      linarith [mu_andOp_diffOp_ge M (k := jSeq m) (hδ_pos_sub m)]
  have hδ_anti : Antitone (fun m ↦ M.mu (δSeq m)) := antitone_nat_of_succ_le fun m ↦ by
    change M.mu (iterBinOp M.andOp αSeq (m + 1)) ≤ M.mu (iterBinOp M.andOp αSeq m)
    rw [iterBinOp_succ]
    linarith [M.pms2Star (δSeq m) (αSeq (m + 1)), M.mu_nonneg (M.diffOp (δSeq m) (αSeq (m + 1)))]
  have hδ_tend : Filter.Tendsto (fun m ↦ M.mu (δSeq m)) Filter.atTop
      (nhds (⨅ m, M.mu (δSeq m))) :=
    tendsto_atTop_ciInf hδ_anti ⟨0, fun _ ⟨m, hm⟩ ↦ hm ▸ M.mu_nonneg _⟩
  have hδ_inf_pos : 0 < ⨅ m, M.mu (δSeq m) := by
    have hhalf_le : α / 2 ≤ ⨅ m, M.mu (δSeq m) := le_ciInf fun m ↦ by
      have hsum_bound : ∑ t ∈ Finset.range m, M.mu (jSeq t) ≤ α / 2 :=
        (Finset.sum_le_sum fun t _ ↦ hjSeq_mu t).trans
          (sum_le_hasSum (Finset.range m) (fun _ _ ↦ by positivity) (hasSum_half_pow_mul α))
      linarith [hδ_mu_ge m]
    linarith
  obtain ⟨x, hx⟩ := M.pms4 αSeq (⨅ m, M.mu (δSeq m)) hδ_tend hδ_inf_pos
  refine ⟨x, let ⟨a0, ha0⟩ := hx 0; ⟨a0, ha0⟩, fun m ↦ ?_⟩
  obtain ⟨am, ham⟩ := hx (m + 1)
  have ham_pos : (M.complSubset (M.diffOp j (jSeq m))).InPos x := ⟨am, ham⟩
  rw [ComplementedSubset.inPos_congr (M.complSubset_diffOp j (jSeq m)) x, inPos_cDiff] at ham_pos
  exact ham_pos.2

private lemma pis5_finish_series (M : PreMeasureSpaceStar.{uᵢ, u, v} X I)
    (v : SimpleFun I) (κ : ℕ+ → SimpleFun I)
    (hnonneg : ∀ n : ℕ+, (simplePartialFun M.family (κ n)).IsNonneg)
    {η : ℕ → ℕ} (hη0 : η 0 = 0) (hη_lt : ∀ m, η m < η (m + 1))
    {x : X} {ε : ℝ} (hε : 0 < ε) (u : (simpleDom M.family v).Carrier)
    (hu_x : (simpleDom M.family v).toFun u ≈ x)
    (Ψ : ∀ m : ℕ, (simpleDom M.family
      (sumSimpleFun (η (m + 1) - η m - 1) fun t ↦ κ (natEquivPNat (η m + t.1)))).Carrier)
    (hΨ_x : ∀ m : ℕ, (simpleDom M.family
      (sumSimpleFun (η (m + 1) - η m - 1) fun t ↦ κ (natEquivPNat (η m + t.1)))).toFun
        (Ψ m) ≈ x)
    (hΨ_lt : ∀ m : ℕ, (simplePartialFun M.family
      (sumSimpleFun (η (m + 1 + 1) - η (m + 1) - 1)
        fun t ↦ κ (natEquivPNat (η (m + 1) + t.1)))).toFun
        (Ψ (m + 1)) < (1 / 2 : ℝ) ^ (m + 2) * ε)
    (h_gap : ε < (simplePartialFun M.family v).toFun u -
      (simplePartialFun M.family
        (sumSimpleFun (η (0 + 1) - η 0 - 1) fun t ↦ κ (natEquivPNat (η 0 + t.1)))).toFun (Ψ 0)) :
    ∃ (Φ : ((@PartialFunFamily.subseq (SimpleFun I) X ℝ (simpleIndexSetoid M.family) _ _
          (simpleSet M.family) κ).domFamily.interiorInter 1).Carrier)
      (u' : (simpleDom M.family v).Carrier),
      ((@PartialFunFamily.subseq (SimpleFun I) X ℝ (simpleIndexSetoid M.family) _ _
          (simpleSet M.family) κ).domFamily.interiorInter 1).toFun Φ ≈
        (simpleDom M.family v).toFun u' ∧
      ∃ s : ℝ, HasSum (fun n : ℕ+ ↦ (simplePartialFun M.family (κ n)).toFun (Φ.1 n)) s ∧
        s < (simplePartialFun M.family v).toFun u' := by
  classical
  let γ : ℕ → SimpleFun I := fun m ↦
    sumSimpleFun (η (m + 1) - η m - 1) fun t ↦ κ (natEquivPNat (η m + t.1))
  have hγ_nonneg : ∀ m, (simplePartialFun M.family (γ m)).IsNonneg := fun m ↦
    simplePartialFun_sumSimpleFun_isNonneg M.family _ _ fun _ ↦ hnonneg _
  have hx_κ : ∀ n : ℕ+, ∃ a_n : (simpleDom M.family (κ n)).Carrier,
      (simpleDom M.family (κ n)).toFun a_n ≈ x := by
    intro n; let k : ℕ := natEquivPNat.symm n
    obtain ⟨m, hm1, hm2⟩ := exists_block_mem hη0 hη_lt k
    have hdom_γm := (exists_simpleDom_sumSimpleFun_iff M.family (η (m + 1) - η m - 1)
      (fun t ↦ κ (natEquivPNat (η m + t.1))) x).mp ⟨Ψ m, hΨ_x m⟩
    have hlt_sub : k - η m < η (m + 1) - η m - 1 + 1 := by omega
    have heq_n : natEquivPNat (η m + (⟨k - η m, hlt_sub⟩ : Fin _).1) = n := by
      change natEquivPNat (η m + (k - η m)) = n
      rw [Nat.add_sub_of_le hm1]; exact natEquivPNat.apply_symm_apply n
    obtain ⟨an, han⟩ := hdom_γm ⟨k - η m, hlt_sub⟩
    rw [← heq_n]; exact ⟨an, han⟩
  let Φ : ((@PartialFunFamily.subseq (SimpleFun I) X ℝ (simpleIndexSetoid M.family) _ _
      (simpleSet M.family) κ).domFamily.interiorInter 1).Carrier :=
    ⟨fun n ↦ Classical.choose (hx_κ n), fun n₁ n₂ ↦
      Setoid.trans (Classical.choose_spec (hx_κ n₁))
        (Setoid.symm (Classical.choose_spec (hx_κ n₂)))⟩
  have hΦ_u : ((@PartialFunFamily.subseq (SimpleFun I) X ℝ (simpleIndexSetoid M.family) _ _
      (simpleSet M.family) κ).domFamily.interiorInter 1).toFun Φ ≈
      (simpleDom M.family v).toFun u := by
    rw [@SubsetFamily.interiorInter_toFun ℕ+ X (eqSetoid ℕ+) _]
    exact Setoid.trans (Classical.choose_spec (hx_κ 1)) (Setoid.symm hu_x)
  let b : ℕ → ℝ := fun k ↦
    (simplePartialFun M.family (κ (natEquivPNat k))).toFun (Φ.1 (natEquivPNat k))
  let cSeq : ℕ → ℝ := fun m ↦ (simplePartialFun M.family (γ m)).toFun (Ψ m)
  have hcSeq_eq : ∀ m : ℕ, cSeq m = ∑ k ∈ Finset.Ico (η m) (η (m + 1)), b k := fun m ↦ by
    dsimp only [cSeq]; rw [sum_ico_eq_fin (hη_lt m)]
    refine simplePartialFun_sumSimpleFun_eq M.family _ _ (Ψ m)
      (fun t ↦ Φ.1 (natEquivPNat (η m + t.1))) fun t ↦ ?_
    exact Setoid.trans (Classical.choose_spec (hx_κ (natEquivPNat (η m + t.1))))
      (Setoid.symm (hΨ_x m))
  have hcSeq_tail_sum : Summable (fun m : ℕ ↦ cSeq (m + 1)) :=
    Summable.of_nonneg_of_le (fun m ↦ hγ_nonneg (m + 1) (Ψ (m + 1)))
      (fun m ↦ (hΨ_lt m).le) (hasSum_half_pow_mul ε).summable
  have hcSeq_sum : Summable cSeq := (summable_nat_add_iff 1).mp hcSeq_tail_sum
  let s : ℝ := ∑' m : ℕ, cSeq m
  have hs_block : HasSum (fun m ↦ ∑ k ∈ Finset.Ico (η m) (η (m + 1)), b k) s := by
    simpa only [← hcSeq_eq] using hcSeq_sum.hasSum
  have hs_pnat : HasSum (fun n : ℕ+ ↦ (simplePartialFun M.family (κ n)).toFun (Φ.1 n)) s :=
    (Equiv.hasSum_iff natEquivPNat).mp
      (hasSum_of_block_hasSum (fun k ↦ hnonneg _ _) hη0 hη_lt hs_block)
  have hs_split : s = cSeq 0 + ∑' m : ℕ, cSeq (m + 1) := hcSeq_sum.tsum_eq_zero_add
  have htail_le : ∑' m : ℕ, cSeq (m + 1) ≤ ε / 2 :=
    (hcSeq_tail_sum.tsum_le_tsum (fun m ↦ (hΨ_lt m).le) (hasSum_half_pow_mul ε).summable).trans_eq
      (hasSum_half_pow_mul ε).tsum_eq
  have h_gap' : ε < (simplePartialFun M.family v).toFun u - cSeq 0 := h_gap
  exact ⟨Φ, u, hΦ_u, s, hs_pnat, by linarith⟩

private lemma pis5_aux (M : PreMeasureSpaceStar.{uᵢ, u, v} X I)
    (v : SimpleFun I) (κ : ℕ+ → SimpleFun I)
    (hnonneg : ∀ n : ℕ+, (simplePartialFun M.family (κ n)).IsNonneg)
    {l : ℝ} (hl : HasSum (fun n : ℕ+ ↦ simpleRawIntegral M (κ n)) l)
    (hli : l < simpleRawIntegral M v) :
    ∃ (Φ : ((@PartialFunFamily.subseq (SimpleFun I) X ℝ (simpleIndexSetoid M.family) _ _
          (simpleSet M.family) κ).domFamily.interiorInter 1).Carrier)
      (u : (simpleDom M.family v).Carrier),
      ((@PartialFunFamily.subseq (SimpleFun I) X ℝ (simpleIndexSetoid M.family) _ _
          (simpleSet M.family) κ).domFamily.interiorInter 1).toFun Φ ≈
        (simpleDom M.family v).toFun u ∧
      ∃ s : ℝ, HasSum (fun n : ℕ+ ↦ (simplePartialFun M.family (κ n)).toFun (Φ.1 n)) s ∧
        s < (simplePartialFun M.family v).toFun u := by
  classical
  obtain ⟨hvi0, hvc⟩ := simple_eval_neg_finOrOp M v
  let i₀ : I := M.finOrOp v.idx
  let c : ℝ := (∑ k : Fin v.len, |v.coeff k|) + 1
  have hc : 0 < c := by
    have hs : 0 ≤ ∑ k : Fin v.len, |v.coeff k| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith
  let r : ℝ := simpleRawIntegral M v - l
  have hr : 0 < r := sub_pos.mpr hli
  have hden : 0 < 2 * (1 + M.mu i₀) := by linarith [M.mu_nonneg i₀]
  let ε : ℝ := r / (2 * (1 + M.mu i₀))
  have hε : 0 < ε := div_pos hr hden
  have hε_bound : 2 * ε * M.mu i₀ < r := by
    have hmul : ε * (2 * (1 + M.mu i₀)) = r := div_mul_cancel₀ r hden.ne'
    linarith
  let α : ℝ := c⁻¹ * (r - 2 * ε * M.mu i₀)
  have hα : 0 < α := mul_pos (inv_pos.mpr hc) (sub_pos.mpr hε_bound)
  obtain ⟨Nq, hNq⟩ := exists_nat_gt ε⁻¹
  let q : ℕ+ := ⟨Nq + 1, Nat.succ_pos Nq⟩
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast q.pos
  have hq_inv_lt : (q : ℝ)⁻¹ < ε :=
    inv_lt_of_inv_lt₀ hε (lt_of_lt_of_le hNq (by exact_mod_cast Nat.le_succ Nq))
  let a : ℕ → ℝ := fun k ↦ simpleRawIntegral M (κ (natEquivPNat k))
  have ha_nonneg : ∀ k, 0 ≤ a k := fun k ↦ simpleRawIntegral_nonneg M (hnonneg _)
  have ha_sum : HasSum a l := (Equiv.hasSum_iff natEquivPNat).mpr hl
  let δ : ℕ → ℝ := fun m ↦ (1 / 2 : ℝ) ^ (2 * m + 5) * (α / (q : ℝ))
  have hδ_pos : ∀ m, 0 < δ m := fun m ↦ mul_pos (pow_pos (by norm_num) _) (div_pos hα hq_pos)
  let η : ℕ → ℕ := blockPartition a l δ
  have hη0 : η 0 = 0 := rfl
  have hη_lt : ∀ m, η m < η (m + 1) := blockPartition_lt_succ ha_sum hδ_pos
  let γ : ℕ → SimpleFun I := fun m ↦
    sumSimpleFun (η (m + 1) - η m - 1) fun t ↦ κ (natEquivPNat (η m + t.1))
  have hγ_nonneg : ∀ m, (simplePartialFun M.family (γ m)).IsNonneg := fun m ↦
    simplePartialFun_sumSimpleFun_isNonneg M.family _ _ fun _ ↦ hnonneg _
  have hγ_int_eq : ∀ m, simpleRawIntegral M (γ m) = ∑ k ∈ Finset.Ico (η m) (η (m + 1)), a k :=
    fun m ↦ by rw [simpleRawIntegral_sumSimpleFun, sum_ico_eq_fin (hη_lt m)]
  have hγ_tail_lt : ∀ m, simpleRawIntegral M (γ (m + 1)) < δ m := fun m ↦
    hγ_int_eq (m + 1) ▸ blockPartition_tail_lt ha_nonneg ha_sum hδ_pos m
  have hγ0_le : simpleRawIntegral M (γ 0) ≤ l := by
    rw [hγ_int_eq 0, hη0, Nat.Ico_zero_eq_range]
    exact sum_le_hasSum (Finset.range (η 1)) (fun k _ ↦ ha_nonneg k) ha_sum
  let N_idx : ℕ → ℕ+ := fun m ↦ ⟨2 ^ (m + 2) * (q : ℕ), Nat.mul_pos (pow_pos (by norm_num) _) q.pos⟩
  let jSeq : ℕ → I := fun m ↦ simpleApproxIdx M (N_idx m) (γ (m + 1))
  have hjSeq_mu : ∀ m, M.mu (jSeq m) ≤ (1 / 2 : ℝ) ^ (m + 2) * α := fun m ↦ by
    have hle1 := simpleApproxIdx_mu_le M (N_idx m) (γ (m + 1)) (hγ_nonneg (m + 1))
    have hN_cast : (N_idx m : ℝ) = (2 : ℝ) ^ (m + 2) * (q : ℝ) := by
      simp only [N_idx, PNat.mk_coe, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    have hlt2 : 2 * (N_idx m : ℝ) * simpleRawIntegral M (γ (m + 1)) ≤ 2 * (N_idx m : ℝ) * δ m :=
      mul_le_mul_of_nonneg_left (hγ_tail_lt m).le (by positivity)
    have heq3 : 2 * (N_idx m : ℝ) * δ m = (1 / 2 : ℝ) ^ (m + 2) * α := by
      rw [hN_cast]; dsimp only [δ]
      have hpow : (2 : ℝ) * ((2 : ℝ) ^ (m + 2) * (q : ℝ)) *
          ((1 / 2 : ℝ) ^ (2 * m + 5) * (α / (q : ℝ))) =
          ((2 : ℝ) * (1 / 2 : ℝ)) ^ (m + 3) * (1 / 2 : ℝ) ^ (m + 2) * ((q : ℝ) / (q : ℝ)) * α := by
        rw [show 2 * m + 5 = (m + 3) + (m + 2) by omega, pow_add, pow_add, mul_pow]; ring
      rw [hpow, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_pow, one_mul,
        div_self hq_pos.ne', mul_one]
    exact hle1.trans (hlt2.trans heq3.le)
  let w : SimpleFun I := v.add (SimpleFun.smul (-1) (γ 0))
  have hw_equiv : PartialFun.Equiv (simplePartialFun M.family w)
      (pAdd (simplePartialFun M.family v) (pSmul (-1) (simplePartialFun M.family (γ 0)))) :=
    PartialFun.equiv_trans (simplePartialFun_add M.family v (SimpleFun.smul (-1) (γ 0)))
      (pAdd_congr (PartialFun.equiv_refl _) (simplePartialFun_smul M.family (-1) (γ 0)))
  have hwc : ∀ Φ : (simpleDom M.family w).Carrier, (simplePartialFun M.family w).toFun Φ ≤ c := by
    intro Φ; obtain ⟨p, _, hpval⟩ := exists_eq_of_le hw_equiv.1 Φ
    rw [← hpval, pAdd_toFun, pSmul_toFun]
    linarith [hγ_nonneg 0 p.1.2, hvc p.1.1]
  have hwi : ∀ p : ((M.complSubset i₀).neg.inter (simpleDom M.family w)).Carrier,
      (simplePartialFun M.family w).toFun p.1.2 ≤ 0 := by
    intro p; obtain ⟨q0, hq0, hqval⟩ := exists_eq_of_le hw_equiv.1 p.1.2
    have hq1 : (simpleDom M.family v).toFun q0.1.1 ≈ (simpleDom M.family w).toFun p.1.2 := hq0
    rw [← hqval, pAdd_toFun, pSmul_toFun]
    linarith [hvi0 ⟨(p.1.1, q0.1.1), Setoid.trans p.2 (Setoid.symm hq1)⟩, hγ_nonneg 0 q0.1.2]
  obtain ⟨j, hdom_j, hpos_j, hmu_j⟩ :=
    exists_pos_subset_of_le_const M w c hc hwc i₀ hwi ε hε
  have hα_le_j : α ≤ M.mu j := by
    have hw_int : simpleRawIntegral M w = simpleRawIntegral M v - simpleRawIntegral M (γ 0) := by
      rw [simpleRawIntegral_add, simpleRawIntegral_smul]; ring
    have hr_le : r ≤ simpleRawIntegral M w := by dsimp only [r]; linarith
    exact (mul_le_mul_of_nonneg_left (sub_le_sub_right hr_le _) (inv_nonneg.mpr hc.le)).trans hmu_j
  obtain ⟨x, ⟨aj, haj⟩, hx_neg⟩ := pis5_pms4_inhabitant M j jSeq hα hα_le_j hjSeq_mu
  obtain ⟨ej⟩ := hdom_j
  let Φw : (simpleDom M.family w).Carrier := ej (Sum.inl aj)
  have hΦw_x : (simpleDom M.family w).toFun Φw ≈ x := by
    have hc2 : (M.complSubset j).dom.toFun (Sum.inl aj) ≈ (M.complSubset j).pos.toFun aj := by
      simp only [ComplementedSubset.dom_def, BishopSubset.union_toFun_inl]; exact Setoid.refl _
    exact Setoid.trans (ej.comm (Sum.inl aj)) (Setoid.trans hc2 haj)
  have hw_gt_eps : ε < (simplePartialFun M.family w).toFun Φw :=
    hpos_j aj Φw (Setoid.trans haj (Setoid.symm hΦw_x))
  obtain ⟨qw, hqw, hqw_val⟩ := exists_eq_of_le hw_equiv.1 Φw
  let u : (simpleDom M.family v).Carrier := qw.1.1
  let Ψ0 : (simpleDom M.family (γ 0)).Carrier := qw.1.2
  have hu_x : (simpleDom M.family v).toFun u ≈ x := Setoid.trans hqw hΦw_x
  have hΨ0_x : (simpleDom M.family (γ 0)).toFun Ψ0 ≈ x :=
    Setoid.trans (Setoid.symm qw.2) hu_x
  have hjSeq_neg : ∀ m, ∃ Ψ : (simpleDom M.family (γ (m + 1))).Carrier,
      (simpleDom M.family (γ (m + 1))).toFun Ψ ≈ x ∧
      (simplePartialFun M.family (γ (m + 1))).toFun Ψ < (1 / 2 : ℝ) ^ (m + 2) * ε := by
    intro m; obtain ⟨bm, hbm⟩ := hx_neg m
    obtain ⟨em⟩ := simpleApproxIdx_dom_le M (N_idx m) (γ (m + 1)) (hγ_nonneg (m + 1))
    let Ψm : (simpleDom M.family (γ (m + 1))).Carrier := em (Sum.inr bm)
    have hΨm_x : (simpleDom M.family (γ (m + 1))).toFun Ψm ≈ x := by
      have hc2 : (M.complSubset (jSeq m)).dom.toFun (Sum.inr bm) ≈
          (M.complSubset (jSeq m)).neg.toFun bm := by
        simp only [ComplementedSubset.dom_def, BishopSubset.union_toFun_inr]; exact Setoid.refl _
      exact Setoid.trans (em.comm (Sum.inr bm)) (Setoid.trans hc2 hbm)
    have hlt_N := simpleApproxIdx_neg_lt M (N_idx m) (γ (m + 1)) (hγ_nonneg (m + 1)) bm Ψm
      (Setoid.trans hbm (Setoid.symm hΨm_x))
    have hN_cast : (N_idx m : ℝ) = (2 : ℝ) ^ (m + 2) * (q : ℝ) := by
      simp only [N_idx, PNat.mk_coe, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    have hNinv_lt : (N_idx m : ℝ)⁻¹ < (1 / 2 : ℝ) ^ (m + 2) * ε := by
      rw [hN_cast, mul_inv, ← inv_pow, one_div]
      exact mul_lt_mul_of_pos_left hq_inv_lt (pow_pos (by norm_num) _)
    exact ⟨Ψm, hΨm_x, hlt_N.trans hNinv_lt⟩
  let Ψ : ∀ m : ℕ, (simpleDom M.family (γ m)).Carrier := fun m ↦ match m with
    | 0 => Ψ0 | m + 1 => Classical.choose (hjSeq_neg m)
  have hΨ_x : ∀ m : ℕ, (simpleDom M.family (γ m)).toFun (Ψ m) ≈ x := fun m ↦ match m with
    | 0 => hΨ0_x | m + 1 => (Classical.choose_spec (hjSeq_neg m)).1
  have hΨ_lt : ∀ m : ℕ, (simplePartialFun M.family (γ (m + 1))).toFun (Ψ (m + 1)) <
      (1 / 2 : ℝ) ^ (m + 2) * ε := fun m ↦ (Classical.choose_spec (hjSeq_neg m)).2
  have h_gap : ε < (simplePartialFun M.family v).toFun u -
      (simplePartialFun M.family (γ 0)).toFun (Ψ 0) := by
    rw [← hqw_val, pAdd_toFun, pSmul_toFun] at hw_gt_eps
    change ε < (simplePartialFun M.family v).toFun u + (-1) *
      (simplePartialFun M.family (γ 0)).toFun (Ψ 0) at hw_gt_eps
    linarith
  exact pis5_finish_series M v κ hnonneg hη0 hη_lt hε u hu_x Ψ hΨ_x hΨ_lt h_gap

private lemma simple_pis7 (M : PreMeasureSpaceStar.{uᵢ, u, v} X I) (v : SimpleFun I) :
    Filter.Tendsto
      (fun n : ℕ+ ↦ simpleRawIntegral M
        (SimpleFun.smul (n : ℝ) (simpleCutOneOp M (SimpleFun.smul ((n : ℝ)⁻¹) v))))
      Filter.atTop (nhds (simpleRawIntegral M v)) := by
  let bd : ℝ := (∑ k : Fin v.len, |v.coeff k|) + 1
  obtain ⟨N, hN⟩ := exists_nat_ge bd
  refine tendsto_const_nhds.congr'
    (Filter.eventually_atTop.mpr ⟨⟨N + 1, Nat.succ_pos N⟩, fun n hn ↦ ?_⟩)
  symm
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast n.pos
  have hbd_le : bd ≤ (n : ℝ) := le_trans hN (by exact_mod_cast le_trans (Nat.le_succ N) hn)
  have hle_n : ∀ Φ : (simpleDom M.family v).Carrier, (simplePartialFun M.family v).toFun Φ ≤ n :=
    fun Φ ↦ ((simple_eval_neg_finOrOp M v).2 Φ).trans hbd_le
  have heqv_min : PartialFun.Equiv
      (pMinConst (simplePartialFun M.family v) (n : ℝ)) (simplePartialFun M.family v) := by
    refine partialFun_real_equiv_iff_dom_inter.mpr ⟨?_, fun p ↦ ?_⟩
    · refine subsetEquiv_of_forall_iff fun x ↦ ?_
      rw [pMinConst_dom, simplePartialFun_dom, exists_inter_equiv_iff]
      exact ⟨fun hx ↦ hx.1,
        fun hx ↦ ⟨hx, ⟨x, by simp only [BishopSubset.univ_toFun]; exact Setoid.refl x⟩⟩⟩
    · rw [pMinConst_toFun, min_eq_left (hle_n p.1.1.1.1)]
      exact toFun_eq_of_dom_equiv (simplePartialFun M.family v) p.2
  exact simpleRawIntegral_congr M
    (PartialFun.equiv_trans (simplePartialFun_smul M.family (n : ℝ) _)
      (PartialFun.equiv_trans (pSmul_congr (n : ℝ) (simplePartialFun_simpleCutOneOp M _))
        (PartialFun.equiv_trans
          (pSmul_congr (n : ℝ) (pMinConst_congr 1 (simplePartialFun_smul M.family _ v)))
          (PartialFun.equiv_trans (pSmul_pMinConst_inv_equiv _ hn_pos) heqv_min))))

private lemma simple_pis8 (M : PreMeasureSpaceStar.{uᵢ, u, v} X I) (v : SimpleFun I) :
    Filter.Tendsto
      (fun n : ℕ+ ↦ simpleRawIntegral M
        (SimpleFun.smul ((n : ℝ)⁻¹) (simpleCutOneOp M (SimpleFun.smul (n : ℝ) (simpleAbsOp M v)))))
      Filter.atTop (nhds 0) := by
  let d := disjrep M v
  have hd_disj := disjrep_isDisjointSimple M v
  let w1 : SimpleFun I := ⟨d.len, fun _ ↦ 1, d.idx⟩
  have hw1_disj : IsDisjointSimple M.family w1 := by
    rw [isDisjointSimple_iff_not_inPos_and] at hd_disj ⊢; exact hd_disj
  have hle : ∀ n : ℕ+,
      0 ≤ simpleRawIntegral M
        (SimpleFun.smul ((n : ℝ)⁻¹)
          (simpleCutOneOp M (SimpleFun.smul (n : ℝ) (simpleAbsOp M v)))) ∧
      simpleRawIntegral M
        (SimpleFun.smul ((n : ℝ)⁻¹)
          (simpleCutOneOp M (SimpleFun.smul (n : ℝ) (simpleAbsOp M v)))) ≤
        (n : ℝ)⁻¹ * simpleRawIntegral M w1 := by
    intro n
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast n.pos
    have hninv_pos : (0 : ℝ) < (n : ℝ)⁻¹ := inv_pos.mpr hn_pos
    let un := SimpleFun.smul ((n : ℝ)⁻¹)
      (simpleCutOneOp M (SimpleFun.smul (n : ℝ) (simpleAbsOp M v)))
    have hun_equiv : PartialFun.Equiv (simplePartialFun M.family un)
        (pMinConst (pAbs (simplePartialFun M.family d)) (n : ℝ)⁻¹) := by
      have h5 := pSmul_pMinConst_inv_equiv (pAbs (simplePartialFun M.family d)) hninv_pos
      rw [inv_inv] at h5
      exact PartialFun.equiv_trans (simplePartialFun_smul M.family _ _)
        (PartialFun.equiv_trans (pSmul_congr _ (simplePartialFun_simpleCutOneOp M _))
          (PartialFun.equiv_trans
            (pSmul_congr _ (pMinConst_congr 1 (simplePartialFun_smul M.family _ _)))
            (PartialFun.equiv_trans
              (pSmul_congr _ (pMinConst_congr 1 (pSmul_congr _
                (PartialFun.equiv_trans (simplePartialFun_simpleAbsOp M v)
                  (pAbs_congr (PartialFun.equiv_symm (disjrep_equiv M v))))))) h5)))
    have hun_nonneg : (simplePartialFun M.family un).IsNonneg :=
      (PartialFun.isNonneg_congr hun_equiv).mpr fun p ↦ by
        rw [pMinConst_toFun, pAbs_toFun]; exact le_min (abs_nonneg _) hninv_pos.le
    refine ⟨simpleRawIntegral_nonneg M hun_nonneg, ?_⟩
    rw [← simpleRawIntegral_smul M (n : ℝ)⁻¹ w1]
    refine simpleRawIntegral_le_of_le M fun p ↦ ?_
    obtain ⟨q, hq, hval⟩ := exists_eq_of_le hun_equiv.1 p.1.1
    rw [← hval, pMinConst_toFun, pAbs_toFun]
    let Φd : (simpleDom M.family d).Carrier := q.1.1
    let Φw : (simpleDom M.family (SimpleFun.smul (n : ℝ)⁻¹ w1)).Carrier := p.1.2
    have hdw_eq : (simpleDom M.family d).toFun Φd ≈
        (simpleDom M.family (SimpleFun.smul (n : ℝ)⁻¹ w1)).toFun Φw := Setoid.trans hq p.2
    change min |(simplePartialFun M.family d).toFun Φd| (n : ℝ)⁻¹ ≤
      (simplePartialFun M.family (SimpleFun.smul (n : ℝ)⁻¹ w1)).toFun Φw
    by_cases hex : ∃ k : Fin d.len,
        (M.family.complSubset (d.idx k)).InPos ((simpleDom M.family d).toFun Φd)
    · obtain ⟨k, ⟨ak, hak⟩⟩ := hex
      have hw_disj : IsDisjointSimple M.family (SimpleFun.smul (n : ℝ)⁻¹ w1) := by
        rw [isDisjointSimple_iff_not_inPos_and] at hw1_disj ⊢; exact hw1_disj
      rw [simplePartialFun_eq_coeff_of_disjoint' hw_disj ⟨ak, Setoid.trans hak hdw_eq⟩]
      change min |(simplePartialFun M.family d).toFun Φd| (n : ℝ)⁻¹ ≤ (n : ℝ)⁻¹ * 1
      rw [mul_one]; exact min_le_right _ _
    · push Not at hex
      have hex_w : ∀ k : Fin (SimpleFun.smul (n : ℝ)⁻¹ w1).len,
          ¬ (M.family.complSubset ((SimpleFun.smul (n : ℝ)⁻¹ w1).idx k)).InPos
            ((simpleDom M.family (SimpleFun.smul (n : ℝ)⁻¹ w1)).toFun Φw) :=
        fun k ⟨ak, hak⟩ ↦ hex k ⟨ak, Setoid.trans hak (Setoid.symm hdw_eq)⟩
      rw [simplePartialFun_eq_zero_of_not_inPos hex, abs_zero,
        min_eq_left hninv_pos.le, simplePartialFun_eq_zero_of_not_inPos hex_w]
  have h0 : Filter.Tendsto (fun n : ℕ+ ↦ (n : ℝ)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp
      (Filter.tendsto_atTop_atTop.mpr fun N ↦ ⟨⟨N + 1, Nat.succ_pos N⟩,
        fun _ hn ↦ le_trans (Nat.le_succ N) hn⟩))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using h0.mul_const (simpleRawIntegral M w1)) (fun n ↦ (hle n).1) (fun n ↦ (hle n).2)

end PisHelpers

/-! ### 3. Pre-Integration Space of Simple Functions (Theorem 9.9) -/

section SimplePreIntegrationSpace
variable {X : Type u} {I : Type uᵢ} [Setoid X] [Inequality X] [Setoid I] [Nonempty X]

/-- Theorem 9.9: the simple functions over a `PreMeasureSpaceStar` form a
`PreIntegrationSpace` over `(X, SimpleFun I, simpleIndexSetoid M.family)`. -/
@[expose] noncomputable def simplePreIntegrationSpaceStar (M : PreMeasureSpaceStar.{uᵢ, u, v} X I) :
    @PreIntegrationSpace.{uᵢ, u, v} X (SimpleFun I) _ _ (simpleIndexSetoid M.family) _ :=
  @PreIntegrationSpace.mk X (SimpleFun I) _ _ (simpleIndexSetoid M.family) _
    (simpleSet M.family)
    (simpleSet_isStronglyExtensional M.family)
    (simpleSet_isPartialFunSet M.family)
    SimpleFun.smul
    SimpleFun.add
    (simpleAbsOp M)
    (simpleCutOneOp M)
    (simpleRawIntegral M)
    (fun {v w} h ↦ simpleRawIntegral_congr M ((simpleIndexSetoid_r M.family v w).mp h))
    (fun v a ↦ by
      rw [simpleSet_partialFun, simpleSet_partialFun]
      exact PartialFun.equiv_symm (simplePartialFun_smul M.family a v))
    (fun v a ↦ simpleRawIntegral_smul M a v)
    (fun v w ↦ by
      rw [simpleSet_partialFun, simpleSet_partialFun]
      exact PartialFun.equiv_symm (simplePartialFun_add M.family v w))
    (fun v w ↦ simpleRawIntegral_add M v w)
    (fun v ↦ by
      rw [simpleSet_partialFun, simpleSet_partialFun]
      exact PartialFun.equiv_symm (simplePartialFun_simpleAbsOp M v))
    (fun v ↦ by
      rw [simpleSet_partialFun, simpleSet_partialFun]
      exact PartialFun.equiv_symm (simplePartialFun_simpleCutOneOp M v))
    (fun v κ hnonneg l hl hli ↦ by
      have hnonneg' : ∀ n : ℕ+, (simplePartialFun M.family (κ n)).IsNonneg := fun n ↦ by
        simpa only [simpleSet_partialFun] using hnonneg n
      exact pis5_aux M v κ hnonneg' hl hli)
    (by
      obtain ⟨i₀, hi₀⟩ := M.pms3
      refine ⟨SimpleFun.single (M.mu i₀)⁻¹ i₀, ?_⟩
      rw [simpleRawIntegral_single, inv_mul_cancel₀ hi₀.ne'])
    (fun v ↦ by exact simple_pis7 M v)
    (fun v ↦ by exact simple_pis8 M v)

/-- Underlying partial function family of `simplePreIntegrationSpaceStar`. -/
@[simp] lemma simplePreIntegrationSpaceStar_family (M : PreMeasureSpaceStar.{uᵢ, u, v} X I) :
    @PreIntegrationSpace.family X (SimpleFun I) _ _ (simpleIndexSetoid M.family) _
      (simplePreIntegrationSpaceStar M) = simpleSet M.family := rfl
/-- Integral functional of `simplePreIntegrationSpaceStar`. -/
@[simp] lemma simplePreIntegrationSpaceStar_integral (M : PreMeasureSpaceStar.{uᵢ, u, v} X I) :
    @PreIntegrationSpace.integral X (SimpleFun I) _ _ (simpleIndexSetoid M.family) _
      (simplePreIntegrationSpaceStar M) = simpleRawIntegral M := rfl
/-- Scalar multiplication operation of `simplePreIntegrationSpaceStar`. -/
@[simp] lemma simplePreIntegrationSpaceStar_smulOp (M : PreMeasureSpaceStar.{uᵢ, u, v} X I) :
    @PreIntegrationSpace.smulOp X (SimpleFun I) _ _ (simpleIndexSetoid M.family) _
      (simplePreIntegrationSpaceStar M) = SimpleFun.smul := rfl
/-- Addition operation of `simplePreIntegrationSpaceStar`. -/
@[simp] lemma simplePreIntegrationSpaceStar_addOp (M : PreMeasureSpaceStar.{uᵢ, u, v} X I) :
    @PreIntegrationSpace.addOp X (SimpleFun I) _ _ (simpleIndexSetoid M.family) _
      (simplePreIntegrationSpaceStar M) = SimpleFun.add := rfl
/-- Absolute value operation of `simplePreIntegrationSpaceStar`. -/
@[simp] lemma simplePreIntegrationSpaceStar_absOp (M : PreMeasureSpaceStar.{uᵢ, u, v} X I) :
    @PreIntegrationSpace.absOp X (SimpleFun I) _ _ (simpleIndexSetoid M.family) _
      (simplePreIntegrationSpaceStar M) = simpleAbsOp M := rfl
/-- Unit truncation operation of `simplePreIntegrationSpaceStar`. -/
@[simp] lemma simplePreIntegrationSpaceStar_cutOneOp (M : PreMeasureSpaceStar.{uᵢ, u, v} X I) :
    @PreIntegrationSpace.cutOneOp X (SimpleFun I) _ _ (simpleIndexSetoid M.family) _
      (simplePreIntegrationSpaceStar M) = simpleCutOneOp M := rfl

/-- Theorem 9.9: the simple functions over a `PreMeasureSpace` form a
`PreIntegrationSpace`. -/
@[expose] noncomputable def simplePreIntegrationSpace (M : PreMeasureSpace.{uᵢ, u, v} X I) :
    @PreIntegrationSpace.{uᵢ, u, v} X (SimpleFun I) _ _ (simpleIndexSetoid M.family) _ :=
  simplePreIntegrationSpaceStar M.toStar

/-- Underlying partial function family of `simplePreIntegrationSpace`. -/
@[simp] lemma simplePreIntegrationSpace_family (M : PreMeasureSpace.{uᵢ, u, v} X I) :
    @PreIntegrationSpace.family X (SimpleFun I) _ _ (simpleIndexSetoid M.family) _
      (simplePreIntegrationSpace M) = simpleSet M.family := rfl
/-- Integral functional of `simplePreIntegrationSpace`. -/
@[simp] lemma simplePreIntegrationSpace_integral (M : PreMeasureSpace.{uᵢ, u, v} X I) :
    @PreIntegrationSpace.integral X (SimpleFun I) _ _ (simpleIndexSetoid M.family) _
      (simplePreIntegrationSpace M) = simpleRawIntegral M.toStar := rfl
/-- Scalar multiplication operation of `simplePreIntegrationSpace`. -/
@[simp] lemma simplePreIntegrationSpace_smulOp (M : PreMeasureSpace.{uᵢ, u, v} X I) :
    @PreIntegrationSpace.smulOp X (SimpleFun I) _ _ (simpleIndexSetoid M.family) _
      (simplePreIntegrationSpace M) = SimpleFun.smul := rfl
/-- Addition operation of `simplePreIntegrationSpace`. -/
@[simp] lemma simplePreIntegrationSpace_addOp (M : PreMeasureSpace.{uᵢ, u, v} X I) :
    @PreIntegrationSpace.addOp X (SimpleFun I) _ _ (simpleIndexSetoid M.family) _
      (simplePreIntegrationSpace M) = SimpleFun.add := rfl
/-- Absolute value operation of `simplePreIntegrationSpace`. -/
@[simp] lemma simplePreIntegrationSpace_absOp (M : PreMeasureSpace.{uᵢ, u, v} X I) :
    @PreIntegrationSpace.absOp X (SimpleFun I) _ _ (simpleIndexSetoid M.family) _
      (simplePreIntegrationSpace M) = simpleAbsOp M.toStar := rfl
/-- Unit truncation operation of `simplePreIntegrationSpace`. -/
@[simp] lemma simplePreIntegrationSpace_cutOneOp (M : PreMeasureSpace.{uᵢ, u, v} X I) :
    @PreIntegrationSpace.cutOneOp X (SimpleFun I) _ _ (simpleIndexSetoid M.family) _
      (simplePreIntegrationSpace M) = simpleCutOneOp M.toStar := rfl

end SimplePreIntegrationSpace

/-! ### 4. Source Discrepancies: Counterexample to Unrepaired `(PIS_5)` -/

section Fin2Counterexample

/-- Local equality setoid on `Fin 2` for the two-point counting pre-measure counterexample. -/
local instance instSetoidFin2 : Setoid (Fin 2) := eqSetoid (Fin 2)
/-- Local detachable inequality on `Fin 2` for the two-point counting pre-measure counterexample. -/
local instance instInequalityFin2 : Inequality (Fin 2) := detachableInequality (Fin 2)
/-- Local equality setoid on `SetoidHom (Fin 2) Bool`. -/
local instance instSetoidFin2BoolHom : Setoid (SetoidHom (Fin 2) Bool) :=
  eqSetoid (SetoidHom (Fin 2) Bool)

/-- Pointwise binary Boolean operation on `SetoidHom (Fin 2) Bool`. -/
@[expose] def fin2BoolBinOp (op : Bool → Bool → Bool) (f g : SetoidHom (Fin 2) Bool) :
    SetoidHom (Fin 2) Bool where
  toFun x := op (f x) (g x)
  map_equiv {x y} h := by have hxy : x = y := (eqSetoid_r x y).mp h; subst hxy; exact Setoid.refl _

/-- Evaluation of `fin2BoolBinOp`. -/
@[simp, grind =] lemma fin2BoolBinOp_apply (op : Bool → Bool → Bool)
    (f g : SetoidHom (Fin 2) Bool) (x : Fin 2) :
    fin2BoolBinOp op f g x = op (f x) (g x) := rfl

private lemma exists_fin2Delta0Pos_iff (f : SetoidHom (Fin 2) Bool) (x : Fin 2) :
    (∃ a : (delta0Pos f).Carrier, (delta0Pos f).toFun a ≈ x) ↔ f x = true :=
  ⟨fun ⟨a, ha⟩ ↦ ((equiv_bool_iff _ _).mp (f.map_equiv ha)).symm.trans a.2,
   fun hx ↦ ⟨⟨x, hx⟩, Setoid.refl x⟩⟩

private lemma exists_fin2Delta0Neg_iff (f : SetoidHom (Fin 2) Bool) (x : Fin 2) :
    (∃ b : (delta0Neg f).Carrier, (delta0Neg f).toFun b ≈ x) ↔ f x = false :=
  ⟨fun ⟨b, hb⟩ ↦ ((equiv_bool_iff _ _).mp (f.map_equiv hb)).symm.trans b.2,
   fun hx ↦ ⟨⟨x, hx⟩, Setoid.refl x⟩⟩

private lemma inPos_detachableSubset_iff (f : SetoidHom (Fin 2) Bool) (x : Fin 2) :
    (detachableSubset f).InPos x ↔ f x = true := by
  rw [ComplementedSubset.inPos_iff, detachableSubset_pos, exists_fin2Delta0Pos_iff]

private lemma inNeg_detachableSubset_iff (f : SetoidHom (Fin 2) Bool) (x : Fin 2) :
    (detachableSubset f).InNeg x ↔ f x = false := by
  rw [ComplementedSubset.inNeg_iff, detachableSubset_neg, exists_fin2Delta0Neg_iff]

private lemma fin2Detachable_equiv_of_forall
    {A : ComplementedSubset.{0, 0} (Fin 2)} {f : SetoidHom (Fin 2) Bool}
    (hpos : ∀ x : Fin 2, A.InPos x ↔ f x = true)
    (hneg : ∀ x : Fin 2, A.InNeg x ↔ f x = false) :
    A.Equiv (detachableSubset f) := by
  rw [ComplementedSubset.equiv_iff_subsetEquiv]
  exact ⟨subsetEquiv_of_forall_iff fun x ↦ by
      rw [detachableSubset_pos, exists_fin2Delta0Pos_iff]; exact hpos x,
    subsetEquiv_of_forall_iff fun x ↦ by
      rw [detachableSubset_neg, exists_fin2Delta0Neg_iff]; exact hneg x⟩

private lemma iterBinOp_fin2And_apply
    (α : ℕ → SetoidHom (Fin 2) Bool) (x : Fin 2) (m : ℕ) :
    iterBinOp (fin2BoolBinOp (· && ·)) α m x = true ↔ ∀ k ≤ m, α k x = true := by
  induction m with
  | zero => simp only [iterBinOp_zero, Nat.le_zero, forall_eq]
  | succ m ih =>
    rw [iterBinOp_succ, fin2BoolBinOp_apply, Bool.and_eq_true, ih]
    exact ⟨fun ⟨hm, hm1⟩ k hk ↦ (Nat.le_succ_iff.mp hk).elim (hm k) (· ▸ hm1),
      fun h ↦ ⟨fun k hk ↦ h k (Nat.le_succ_of_le hk), h (m + 1) (Nat.le_refl _)⟩⟩

private lemma fin2_pms2 (f : SetoidHom (Fin 2) Bool)
    (A : @ComplementedFamily.{0, 0, 0} PUnit (Fin 2) (eqSetoid PUnit) _ _)
    (g : SetoidHom (Fin 2) Bool)
    (hk : (cAnd ((detachableComplementedFamily (Fin 2)).complSubset f)
      (@ComplementedFamily.complSubset PUnit (Fin 2) (eqSetoid PUnit) _ _ A PUnit.unit)).Equiv
        ((detachableComplementedFamily (Fin 2)).complSubset g)) :
    (cDiff ((detachableComplementedFamily (Fin 2)).complSubset f)
      (@ComplementedFamily.complSubset PUnit (Fin 2) (eqSetoid PUnit) _ _ A PUnit.unit)).Equiv
        ((detachableComplementedFamily (Fin 2)).complSubset
          (fin2BoolBinOp (fun a b ↦ a && !b) f g)) ∧
    ((if f 0 = true then (1 : ℝ) else 0) + (if f 1 = true then 1 else 0)) =
      ((if g 0 = true then 1 else 0) + (if g 1 = true then 1 else 0)) +
        ((if fin2BoolBinOp (fun a b ↦ a && !b) f g 0 = true then 1 else 0) +
          (if fin2BoolBinOp (fun a b ↦ a && !b) f g 1 = true then 1 else 0)) := by
  set B := @ComplementedFamily.complSubset PUnit (Fin 2) (eqSetoid PUnit) _ _ A PUnit.unit
  have hgx_true : ∀ x : Fin 2, g x = true → f x = true ∧ B.InPos x := fun x hgx ↦ by
    have hx : (cAnd (detachableSubset f) B).InPos x := by
      obtain ⟨e⟩ := hk.2.1; obtain ⟨a, ha⟩ := (exists_fin2Delta0Pos_iff g x).mpr hgx
      exact ⟨e a, Setoid.trans (e.comm a) ha⟩
    rwa [inPos_cAnd, inPos_detachableSubset_iff] at hx
  have hgx_false : ∀ x : Fin 2, g x = false →
      (f x = true ∧ B.InNeg x) ∨ (f x = false ∧ (B.InPos x ∨ B.InNeg x)) := fun x hgx ↦ by
    have hx : (cAnd (detachableSubset f) B).InNeg x := by
      obtain ⟨e⟩ := hk.1.2; obtain ⟨b, hb⟩ := (exists_fin2Delta0Neg_iff g x).mpr hgx
      exact ⟨e b, Setoid.trans (e.comm b) hb⟩
    rw [inNeg_cAnd, inPos_detachableSubset_iff, inNeg_detachableSubset_iff] at hx
    rcases hx with (⟨hf, hb⟩ | ⟨hf, ha⟩) | ⟨hf, hb⟩
    · exact Or.inl ⟨hf, hb⟩
    · exact Or.inr ⟨hf, Or.inl ha⟩
    · exact Or.inr ⟨hf, Or.inr hb⟩
  refine ⟨fin2Detachable_equiv_of_forall (fun x ↦ ?_) (fun x ↦ ?_), ?_⟩
  · simp only [detachableComplementedFamily_complSubset, inPos_cDiff,
      inPos_detachableSubset_iff, fin2BoolBinOp_apply]
    constructor
    · rintro ⟨hf, hb⟩; cases hgx : g x
      · simp [hf]
      · exact False.elim (B.not_inPos_and_inNeg x ⟨(hgx_true x hgx).2, hb⟩)
    · intro hfg; obtain ⟨hf, hg⟩ := Bool.and_eq_true_iff.mp hfg
      have hg' : g x = false := Bool.eq_false_of_not_eq_true (by simpa using hg)
      rcases hgx_false x hg' with ⟨_, hb⟩ | ⟨hf0, _⟩
      · exact ⟨hf, hb⟩
      · exact False.elim (Bool.noConfusion (hf.symm.trans hf0))
  · simp only [detachableComplementedFamily_complSubset, inNeg_cDiff,
      inPos_detachableSubset_iff, inNeg_detachableSubset_iff, fin2BoolBinOp_apply]
    constructor
    · rintro ((⟨hf, ha⟩ | ⟨hf, _⟩) | ⟨hf, _⟩)
      · have hx' : (cAnd (detachableSubset f) B).InPos x := by
          rw [inPos_cAnd, inPos_detachableSubset_iff]; exact ⟨hf, ha⟩
        obtain ⟨e⟩ := hk.1.1; obtain ⟨p, hp⟩ := hx'
        have hg := (exists_fin2Delta0Pos_iff g x).mp ⟨e p, Setoid.trans (e.comm p) hp⟩
        simp [hg]
      · simp [hf]
      · simp [hf]
    · intro hfg; cases hfx : f x
      · cases hgx : g x
        · rcases hgx_false x hgx with ⟨hf1, _⟩ | ⟨_, ha | hb⟩
          · exact False.elim (Bool.noConfusion (hfx.symm.trans hf1))
          · exact Or.inr ⟨rfl, ha⟩
          · exact Or.inl (Or.inr ⟨rfl, hb⟩)
        · exact False.elim (Bool.noConfusion (hfx.symm.trans (hgx_true x hgx).1))
      · simp only [hfx, Bool.true_and, Bool.not_eq_false'] at hfg
        exact Or.inl (Or.inl ⟨rfl, (hgx_true x hfg).2⟩)
  · have hpt : ∀ x : Fin 2,
        (if f x = true then (1 : ℝ) else 0) = (if g x = true then 1 else 0) +
          (if fin2BoolBinOp (fun a b ↦ a && !b) f g x = true then 1 else 0) := fun x ↦ by
      cases hgx : g x
      · cases hfx : f x <;> simp [fin2BoolBinOp_apply, hfx, hgx]
      · have hfx := (hgx_true x hgx).1; simp [fin2BoolBinOp_apply, hfx, hgx]
    linarith [hpt 0, hpt 1]

/-- The two-point counting pre-measure space on `Fin 2` over detachable subsets, with
`μ(f) = (if f 0 then 1 else 0) + (if f 1 then 1 else 0)`. -/
@[expose] def fin2CountingPreMeasure :
    @PreMeasureSpace.{0, 0, 0} (Fin 2) (SetoidHom (Fin 2) Bool) _ _ _ ⟨0⟩ :=
  @PreMeasureSpace.mk (Fin 2) (SetoidHom (Fin 2) Bool) _ _ _ ⟨0⟩
    (detachableComplementedFamily (Fin 2))
    (detachableComplementedFamily_isComplementedSet (Fin 2))
    (fin2BoolBinOp (· || ·))
    (fin2BoolBinOp (· && ·))
    (fin2BoolBinOp (fun a b ↦ a && !b))
    (fun f ↦ (if f 0 = true then 1 else 0) + (if f 1 = true then 1 else 0))
    (fun h ↦ by rw [(eqSetoid_r _ _).mp h])
    (fun f ↦ by split_ifs <;> norm_num)
    (fun f g ↦ by
      refine fin2Detachable_equiv_of_forall
        (fun x ↦ by
          simp only [detachableComplementedFamily_complSubset, inPos_cOr,
            inPos_detachableSubset_iff, inNeg_detachableSubset_iff, fin2BoolBinOp_apply]
          cases f x <;> cases g x <;> simp)
        (fun x ↦ by
          simp only [detachableComplementedFamily_complSubset, inNeg_cOr,
            inNeg_detachableSubset_iff, fin2BoolBinOp_apply]
          cases f x <;> cases g x <;> simp))
    (fun f g ↦ by
      refine fin2Detachable_equiv_of_forall
        (fun x ↦ by
          simp only [detachableComplementedFamily_complSubset, inPos_cAnd,
            inPos_detachableSubset_iff, fin2BoolBinOp_apply]
          cases f x <;> cases g x <;> simp)
        (fun x ↦ by
          simp only [detachableComplementedFamily_complSubset, inNeg_cAnd,
            inPos_detachableSubset_iff, inNeg_detachableSubset_iff, fin2BoolBinOp_apply]
          cases f x <;> cases g x <;> simp))
    (fun f g ↦ by
      refine fin2Detachable_equiv_of_forall
        (fun x ↦ by
          simp only [detachableComplementedFamily_complSubset, inPos_cDiff,
            inPos_detachableSubset_iff, inNeg_detachableSubset_iff, fin2BoolBinOp_apply]
          cases f x <;> cases g x <;> simp)
        (fun x ↦ by
          simp only [detachableComplementedFamily_complSubset, inNeg_cDiff,
            inPos_detachableSubset_iff, inNeg_detachableSubset_iff, fin2BoolBinOp_apply]
          cases f x <;> cases g x <;> simp))
    (fun f g ↦ by
      simp only [fin2BoolBinOp_apply]
      by_cases hf0 : f 0 = true <;> by_cases hf1 : f 1 = true <;>
        by_cases hg0 : g 0 = true <;> by_cases hg1 : g 1 = true <;>
        simp only [hf0, hf1, hg0, hg1, Bool.or_true, Bool.or_false, Bool.and_true, Bool.and_false,
          Bool.false_eq_true, ↓reduceIte] <;> norm_num)
    (fun f A g hk ↦ by exact fin2_pms2 f A g hk)
    ⟨⟨fun _ ↦ true, fun _ ↦ Setoid.refl _⟩, by norm_num⟩
    (fun α l hl hlpos ↦ by
      by_cases h0 : ∀ n : ℕ, α n 0 = true
      · exact ⟨0, fun n ↦ ⟨⟨0, h0 n⟩, Setoid.refl _⟩⟩
      · by_cases h1 : ∀ n : ℕ, α n 1 = true
        · exact ⟨1, fun n ↦ ⟨⟨1, h1 n⟩, Setoid.refl _⟩⟩
        · push Not at h0 h1; obtain ⟨n0, hn0⟩ := h0; obtain ⟨n1, hn1⟩ := h1
          have hzero : ∀ m ≥ max n0 n1,
              (if iterBinOp (fin2BoolBinOp (· && ·)) α m 0 = true then (1 : ℝ) else 0) +
                (if iterBinOp (fin2BoolBinOp (· && ·)) α m 1 = true then 1 else 0) = 0 := by
            intro m hm
            have hm0 : ¬ iterBinOp (fin2BoolBinOp (· && ·)) α m 0 = true := fun hall ↦
              hn0 (((iterBinOp_fin2And_apply α 0 m).mp hall) n0 (le_trans (le_max_left _ _) hm))
            have hm1 : ¬ iterBinOp (fin2BoolBinOp (· && ·)) α m 1 = true := fun hall ↦
              hn1 (((iterBinOp_fin2And_apply α 1 m).mp hall) n1 (le_trans (le_max_right _ _) hm))
            simp [hm0, hm1]
          have hz := tendsto_const_nhds.congr'
            (Filter.eventually_atTop.mpr ⟨max n0 n1, fun m hm ↦ (hzero m hm).symm⟩)
          have hl0 : l = 0 := tendsto_nhds_unique hl hz
          linarith)

/-- Underlying complemented family of `fin2CountingPreMeasure`. -/
@[simp] lemma fin2CountingPreMeasure_family :
    fin2CountingPreMeasure.family = detachableComplementedFamily (Fin 2) := rfl

/-- Measure function of `fin2CountingPreMeasure`. -/
@[simp] lemma fin2CountingPreMeasure_mu (f : SetoidHom (Fin 2) Bool) :
    fin2CountingPreMeasure.mu f =
      (if f 0 = true then 1 else 0) + (if f 1 = true then 1 else 0) := rfl

private def fin2Indicator (b0 b1 : Bool) : SetoidHom (Fin 2) Bool where
  toFun | 0 => b0 | 1 => b1
  map_equiv {x y} h := by have hxy : x = y := (eqSetoid_r x y).mp h; subst hxy; exact Setoid.refl _

private lemma fin2Indicator_zero (b0 b1 : Bool) : fin2Indicator b0 b1 0 = b0 := rfl
private lemma fin2Indicator_one (b0 b1 : Bool) : fin2Indicator b0 b1 1 = b1 := rfl

private lemma fin2_charReal_at (b0 b1 : Bool) (x : Fin 2) :
    ∃ z : (fin2CountingPreMeasure.family.complSubset (fin2Indicator b0 b1)).dom.Carrier,
      (fin2CountingPreMeasure.family.complSubset (fin2Indicator b0 b1)).dom.toFun z = x ∧
      (charReal (fin2CountingPreMeasure.family.complSubset (fin2Indicator b0 b1))).toFun z =
        if fin2Indicator b0 b1 x = true then 1 else 0 := by
  by_cases hx : fin2Indicator b0 b1 x = true
  · exact ⟨Sum.inl ⟨x, hx⟩, rfl, (charReal_toFun_inl _ _).trans (ite_eq_left hx).symm⟩
  · exact ⟨Sum.inr ⟨x, Bool.eq_false_iff.mpr hx⟩, rfl,
      (charReal_toFun_inr _ _).trans (ite_eq_right hx).symm⟩

/-- Local simple-function index setoid over `fin2CountingPreMeasure`. -/
noncomputable local instance instSetoidFin2SimpleFun :
    Setoid (SimpleFun (SetoidHom (Fin 2) Bool)) :=
  simpleIndexSetoid fin2CountingPreMeasure.family

/-- Counterexample showing that `simplePreIntegrationSpace` does not satisfy
`PreIntegrationSpace.UnrepairedPIS5`: on `Fin 2` with the two-point counting pre-measure,
taking `i = 0 • χ_∅`, `κ 1 = -1 • χ_{0}`, and `κ n = χ_{0} - χ_{1}` for `n ≥ 2` gives
`∑ μ(κ n) = -1 < 0 = ∫ i`, whereas at either point `0` or `1` the pointwise terms for `n ≥ 2`
are constantly `1` or `-1` and fail to converge to `0`. -/
theorem simple_unrepaired_pis5_false :
    ¬ (simplePreIntegrationSpace fin2CountingPreMeasure).UnrepairedPIS5 := by
  intro hunrep
  rw [PreIntegrationSpace.unrepairedPIS5_iff] at hunrep
  simp only [simplePreIntegrationSpace_integral, simplePreIntegrationSpace_family] at hunrep
  let χ0 := fin2Indicator true false
  let χ1 := fin2Indicator false true
  let χe := fin2Indicator false false
  let i0 : SimpleFun (SetoidHom (Fin 2) Bool) := SimpleFun.single 0 χe
  let κ : ℕ+ → SimpleFun (SetoidHom (Fin 2) Bool) := fun n ↦
    if n = 1 then SimpleFun.single (-1) χ0
    else (SimpleFun.single 1 χ0).add (SimpleFun.single (-1) χ1)
  have hsum_int : HasSum
      (fun n : ℕ+ ↦ simpleRawIntegral fin2CountingPreMeasure.toStar (κ n)) (-1) := by
    have hfun : (fun n : ℕ+ ↦ simpleRawIntegral fin2CountingPreMeasure.toStar (κ n)) =
        fun n : ℕ+ ↦ if n = 1 then (-1 : ℝ) else 0 := by
      ext n; by_cases hn : n = 1
      · simp only [κ, hn, ↓reduceIte, simpleRawIntegral_single, PreMeasureSpace.toStar_mu,
          fin2CountingPreMeasure_mu, χ0, fin2Indicator_zero, fin2Indicator_one]; norm_num
      · simp only [κ, hn, ↓reduceIte, simpleRawIntegral_add, simpleRawIntegral_single,
          PreMeasureSpace.toStar_mu, fin2CountingPreMeasure_mu, χ0, χ1, fin2Indicator_zero,
          fin2Indicator_one]; norm_num
    rw [hfun]; exact hasSum_ite_eq 1 (-1)
  have hlt : (-1 : ℝ) < simpleRawIntegral fin2CountingPreMeasure.toStar i0 := by
    simp only [i0, simpleRawIntegral_single, zero_mul]; norm_num
  obtain ⟨Φ, _, _, _, hs_sum, _⟩ := hunrep i0 κ (-1) (HasSum.hasSeriesSum hsum_int) hlt
  let x : Fin 2 := (simpleDom fin2CountingPreMeasure.family (κ 1)).toFun (Φ.1 1)
  have hΦ_x : ∀ n : ℕ+,
      (simpleDom fin2CountingPreMeasure.family (κ n)).toFun (Φ.1 n) = x := fun n ↦ Φ.2 n 1
  let shift : ℕ → ℕ+ := fun k ↦ ⟨k + 2, Nat.succ_pos _⟩
  have htend_shift : Filter.Tendsto
      (fun k : ℕ ↦
        (simpleSet fin2CountingPreMeasure.family).apply (κ (shift k)) (Φ.1 (shift k)))
      Filter.atTop (nhds 0) :=
    (Filter.tendsto_add_atTop_iff_nat 1).mpr hs_sum.tendsto_zero
  let w0 : SimpleFun (SetoidHom (Fin 2) Bool) :=
    (SimpleFun.single 1 χ0).add (SimpleFun.single (-1) χ1)
  let F := pAdd (pSmul 1 (charReal (fin2CountingPreMeasure.family.complSubset χ0)))
    (pSmul (-1) (charReal (fin2CountingPreMeasure.family.complSubset χ1)))
  have hw0_equiv : PartialFun.Equiv (simplePartialFun fin2CountingPreMeasure.family w0) F :=
    PartialFun.equiv_trans (simplePartialFun_add fin2CountingPreMeasure.family _ _)
      (pAdd_congr (simplePartialFun_single fin2CountingPreMeasure.family 1 χ0)
        (simplePartialFun_single fin2CountingPreMeasure.family (-1) χ1))
  obtain ⟨z0, hz0_dom, hz0_val⟩ := fin2_charReal_at true false x
  obtain ⟨z1, hz1_dom, hz1_val⟩ := fin2_charReal_at false true x
  let qF : F.dom.Carrier := ⟨(z0, z1), Setoid.trans hz0_dom (Setoid.symm hz1_dom)⟩
  have hconst_val : ∀ k : ℕ,
      (simpleSet fin2CountingPreMeasure.family).apply (κ (shift k)) (Φ.1 (shift k)) =
        F.toFun qF := fun k ↦ by
    have hne : shift k ≠ 1 := fun h ↦ by have hval : k + 2 = 1 := congrArg PNat.val h; omega
    have hκ_eq : κ (shift k) = w0 := ite_eq_right hne
    have heqv_k : PartialFun.Equiv
        (simplePartialFun fin2CountingPreMeasure.family (κ (shift k))) F := by
      rw [hκ_eq]; exact hw0_equiv
    exact toFun_eq_of_equiv heqv_k (Setoid.trans (hΦ_x (shift k)) (Setoid.symm hz0_dom))
  have hF_val : F.toFun qF = 0 :=
    (tendsto_nhds_unique (htend_shift.congr hconst_val) tendsto_const_nhds).symm
  rw [pAdd_toFun, pSmul_toFun, pSmul_toFun, hz0_val, hz1_val] at hF_val
  match x with
  | ⟨0, _⟩ =>
    change 1 * (if χ0 0 = true then (1 : ℝ) else 0) +
      (-1) * (if χ1 0 = true then 1 else 0) = 0 at hF_val
    simp [χ0, χ1, fin2Indicator_zero] at hF_val
  | ⟨1, _⟩ =>
    change 1 * (if χ0 1 = true then (1 : ℝ) else 0) +
      (-1) * (if χ1 1 = true then 1 else 0) = 0 at hF_val
    simp [χ0, χ1, fin2Indicator_one] at hF_val

end Fin2Counterexample

end Papers.arxiv_2207_08684.BishopMeasure
