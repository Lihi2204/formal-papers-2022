module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Be’eri Greenfeld, "Affine Noetherian
   algebras, filtrations and presentations", arXiv:2211.00935, https://arxiv.org/abs/2211.00935,
   DOI: https://doi.org/10.1090/proc/16230. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.LinearAlgebra.FreeAlgebra.GeneratingSet
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import Mathlib.RingTheory.Noetherian.Defs

import PaperLib.LinearAlgebra.FreeAlgebra.Presentation
import Mathlib.Algebra.Module.RingHom
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.TwoSidedIdeal.Operations
import TauCeti.RingTheory.GradedAlgebra.Subalgebra

/-!
# Graded Noetherian Algebras and Finite Presentations

This module formalizes Section 2 of Be'eri Greenfeld (`arXiv:2211.00935`, lines 122–154) together
with the finite-codimension Noetherian descent lemma of Stafford (1985, Lemma 1.4):

1. **Graded affine generation (`finiteType_of_graded_isNoetherianRing`)**: every $\mathbb{N}$-graded
   left Noetherian $F$-algebra with finite-dimensional homogeneous components is of finite type over
   $F$ (Lemma 2.3).
2. **Lewin's theorem for non-standard connected gradings
   (`isAssocFinitelyPresented_of_connected_graded`)**: every finitely generated connected
   $\mathbb{N}$-graded left Noetherian $F$-algebra is associatively finitely presented over $F$
   (Theorem 2.1, generalizing Lewin 1974, Theorem 17; finite-dimensionality of the positive-degree
   components is not needed separately).
3. **Stafford's finite-codimension descent (`isNoetherianRing_of_finiteDimensional_quotient`)**: if
   $S$ is a left Noetherian $F$-algebra and $T \subseteq S$ is an $F$-subalgebra with
   $\dim_F(S / T) < \infty$, then $T$ is left Noetherian (Stafford 1985, Lemma 1.4).
4. **Module-finite presentation lifting (`isAssocFinitelyPresented_of_module_finite_subalgebra`)**
   and **extended Lewin theorem (`isAssocFinitelyPresented_of_graded_isNoetherianRing`)**: for any
   $\mathbb{N}$-graded left Noetherian $F$-algebra $S = \bigoplus_{n \ge 0} \mathcal{S}_n$ with
   $\dim_F \mathcal{S}_n < \infty$ for all $n \ge 0$, the connected core
   `connectedCore F 𝒮` ($F + \bigoplus_{n \ge 1} \mathcal{S}_n$) is left Noetherian, affine, and
   finitely presented over $F$, and $S$ is finitely generated as a left module over it, hence $S$ is
   associatively finitely presented over $F$ (Theorem 2.2, without requiring finite generation of
   $S$ separately).

## Main declarations

- `Papers.arxiv_2211_00935.finiteType_of_graded_isNoetherianRing`: Lemma 2.3.
- `Papers.arxiv_2211_00935.isAssocFinitelyPresented_of_connected_graded`: Theorem 2.1.
- `Papers.arxiv_2211_00935.isNoetherianRing_of_finiteDimensional_quotient`: Stafford (1985),
  Lemma 1.4.
- `Papers.arxiv_2211_00935.isAssocFinitelyPresented_of_module_finite_subalgebra`: module-finite
  lifting of associative finite presentation from a Noetherian subalgebra.
- `Papers.arxiv_2211_00935.connectedCore`, `Papers.arxiv_2211_00935.connectedCore_def`,
  `Papers.arxiv_2211_00935.mem_connectedCore_iff`,
  `Papers.arxiv_2211_00935.isHomogeneous_connectedCore`,
  `Papers.arxiv_2211_00935.finiteDimensional_quotient_connectedCore`,
  `Papers.arxiv_2211_00935.moduleFinite_of_connectedCore`: the connected core subalgebra
  $F + \bigoplus_{n \ge 1} \mathcal{S}_n$.
- `Papers.arxiv_2211_00935.isAssocFinitelyPresented_of_graded_isNoetherianRing`: Theorem 2.2.

## Source correspondence

- `main.tex` (`arXiv:2211.00935`):
  - Section 2 (`\label{Lewin's}`, lines 126–128): `isAssocFinitelyPresented_of_connected_graded`.
  - Section 2 (`\label{extended}`, lines 132–134, 149–154):
    `isNoetherianRing_of_finiteDimensional_quotient`,
    `isAssocFinitelyPresented_of_module_finite_subalgebra`, `connectedCore`,
    `isAssocFinitelyPresented_of_graded_isNoetherianRing`.
  - Section 2 (`\label{gr_aff}`, lines 138–143): `finiteType_of_graded_isNoetherianRing`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2211_00935

open DirectSum

/-! ### 1. Graded Noetherian algebras are affine (Lemma 2.3) -/

/-- Every $\mathbb{N}$-graded left Noetherian $F$-algebra whose homogeneous components are
finite-dimensional over $F$ is of finite type as an $F$-algebra. -/
theorem finiteType_of_graded_isNoetherianRing {F S : Type*} [Field F] [Ring S] [Algebra F S]
    (𝒮 : ℕ → Submodule F S) [GradedAlgebra 𝒮]
    (hfin : ∀ n : ℕ, FiniteDimensional F (𝒮 n)) [IsNoetherianRing S] :
    Algebra.FiniteType F S := by
  classical
  obtain ⟨g, hg⟩ := Ideal.fg_of_isNoetherianRing (HomogeneousIdeal.irrelevant 𝒮).toIdeal
  let k : ℕ := g.sup fun b ↦ (decompose 𝒮 b).support.sup id
  let A : Subalgebra F S := Algebra.adjoin F (⋃ m ≤ k, (𝒮 m : Set S))
  have hmem_adjoin : ∀ m : ℕ, ∀ x ∈ 𝒮 m, x ∈ A := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro x hx
      by_cases hm : m ≤ k
      · exact Algebra.subset_adjoin (Set.mem_iUnion₂.mpr ⟨m, hm, hx⟩)
      · have hm_pos : 0 < m := by omega
        have hx_irr : x ∈ (HomogeneousIdeal.irrelevant 𝒮).toIdeal :=
          HomogeneousIdeal.mem_irrelevant_of_mem 𝒮 hm_pos hx
        rw [← hg, Submodule.mem_span_finset] at hx_irr
        obtain ⟨c, -, hcx⟩ := hx_irr
        have hx_decomp : (decompose 𝒮 x m : S) = x := decompose_of_mem_same 𝒮 hx
        rw [← hx_decomp, ← hcx, decompose_sum]
        simp only [DirectSum.sum_apply, AddSubmonoidClass.coe_finsetSum, smul_eq_mul]
        refine A.sum_mem fun b hb ↦ ?_
        have hb_irr : b ∈ HomogeneousIdeal.irrelevant 𝒮 := by
          change b ∈ (HomogeneousIdeal.irrelevant 𝒮).toIdeal
          rw [← hg]
          exact Ideal.subset_span hb
        have hb0 : (decompose 𝒮 b 0 : S) = 0 :=
          (HomogeneousIdeal.mem_irrelevant_iff 𝒮 b).mp hb_irr
        have hb_sum : b = ∑ l ∈ (decompose 𝒮 b).support, (decompose 𝒮 b l : S) :=
          (sum_support_decompose 𝒮 b).symm
        have hb_prod : c b * b = ∑ l ∈ (decompose 𝒮 b).support, c b * (decompose 𝒮 b l : S) := by
          conv_lhs => rhs; rw [hb_sum]
          rw [Finset.mul_sum]
        rw [hb_prod, decompose_sum]
        simp only [DirectSum.sum_apply, AddSubmonoidClass.coe_finsetSum]
        refine A.sum_mem fun l hl ↦ ?_
        by_cases hl0 : l = 0
        · subst hl0
          rw [hb0, mul_zero, decompose_zero, DirectSum.zero_apply, ZeroMemClass.coe_zero]
          exact A.zero_mem
        · have hl_pos : 0 < l := Nat.pos_of_ne_zero hl0
          have hl_le_k : l ≤ k :=
            (Finset.le_sup (f := id) hl).trans
              (Finset.le_sup (f := fun b ↦ (decompose 𝒮 b).support.sup id) hb)
          have hl_lt_m : l < m := by omega
          rw [coe_decompose_mul_of_right_mem_of_le 𝒮 (decompose 𝒮 b l).2 hl_lt_m.le]
          exact A.mul_mem (ih (m - l) (by omega) _ (decompose 𝒮 (c b) (m - l)).2)
            (Algebra.subset_adjoin (Set.mem_iUnion₂.mpr ⟨l, hl_le_k, (decompose 𝒮 b l).2⟩))
  have hfg : ∀ j ≤ k, ∃ B : Finset S, (𝒮 j : Set S) ⊆ Algebra.adjoin F (B : Set S) := by
    intro j _
    have _ : FiniteDimensional F (𝒮 j) := hfin j
    obtain ⟨B, hB⟩ := (inferInstance : Module.Finite F (𝒮 j)).fg_top
    refine ⟨B.image Subtype.val, fun x hx ↦ ?_⟩
    have hx' : (⟨x, hx⟩ : 𝒮 j) ∈ Submodule.span F (B : Set (𝒮 j)) :=
      hB.symm ▸ Submodule.mem_top
    have hmap := Submodule.mem_map_of_mem (f := (𝒮 j).subtype) hx'
    rw [Submodule.map_span, ← Finset.coe_image] at hmap
    exact Algebra.span_le_adjoin F _ hmap
  choose B hB using fun j : Fin (k + 1) ↦ hfg j.1 (Nat.lt_succ_iff.mp j.2)
  let s : Finset S := Finset.univ.biUnion B
  refine ⟨⟨s, eq_top_iff.mpr fun x _ ↦ ?_⟩⟩
  have hle : A ≤ Algebra.adjoin F (s : Set S) := by
    refine Algebra.adjoin_le fun y hy ↦ ?_
    obtain ⟨j, hj, hyj⟩ := Set.mem_iUnion₂.mp hy
    have hBj : Algebra.adjoin F (B ⟨j, Nat.lt_succ_of_le hj⟩ : Set S) ≤
        Algebra.adjoin F (s : Set S) :=
      Algebra.adjoin_mono
        (Finset.coe_subset.mpr (Finset.subset_biUnion_of_mem B (Finset.mem_univ _)))
    exact hBj (hB ⟨j, Nat.lt_succ_of_le hj⟩ hyj)
  rw [← sum_support_decompose 𝒮 x]
  exact sum_mem fun m _ ↦ hle (hmem_adjoin m _ (decompose 𝒮 x m).2)

/-! ### 2. Lewin's theorem for non-standard connected gradings (Theorem 2.1) -/

private theorem lift_mem_grade_of_mem_weightedGrade {F S : Type*} [Field F] [Ring S] [Algebra F S]
    (𝒮 : ℕ → Submodule F S) [GradedAlgebra 𝒮] {n : ℕ} {w : Fin n → ℕ} {g : Fin n → S}
    (hg : ∀ i, g i ∈ 𝒮 (w i)) {d : ℕ} {p : FreeAlgebra F (Fin n)}
    (hp : p ∈ FreeAlgebra.weightedGrade F w d) :
    FreeAlgebra.lift F g p ∈ 𝒮 d := by
  classical
  let φ : FreeAlgebra F (Fin n) →ₐ[F] S := FreeAlgebra.lift F g
  have hword : ∀ u : FreeMonoid (Fin n),
      φ (FreeAlgebra.basisFreeMonoid F (Fin n) u) ∈ 𝒮 (FreeMonoid.weightedLength w u) := by
    intro u
    induction u using FreeMonoid.inductionOn' with
    | one =>
      have h1 : FreeAlgebra.basisFreeMonoid F (Fin n) (1 : FreeMonoid (Fin n)) = 1 := by simp
      rw [h1, map_one, FreeMonoid.weightedLength_one]
      exact SetLike.GradedOne.one_mem
    | of_mul a v ih =>
      have hmul : FreeAlgebra.basisFreeMonoid F (Fin n) (FreeMonoid.of a * v) =
          FreeAlgebra.ι F a * FreeAlgebra.basisFreeMonoid F (Fin n) v := by
        simp
      rw [hmul, map_mul, FreeMonoid.weightedLength_mul, FreeMonoid.weightedLength_of]
      have hι : φ (FreeAlgebra.ι F a) = g a := FreeAlgebra.lift_ι_apply g a
      rw [hι]
      exact SetLike.GradedMul.mul_mem (hg a) ih
  let B := FreeAlgebra.basisFreeMonoid F (Fin n)
  have hrepr : p = ∑ u ∈ (B.repr p).support, FreeAlgebra.coeff F u p • B u := by
    conv_lhs => rw [← B.linearCombination_repr p]
    rw [Finsupp.linearCombination_apply, Finsupp.sum]
    rfl
  rw [hrepr, map_sum]
  refine Submodule.sum_mem _ fun u hu ↦ ?_
  have hlen : FreeMonoid.weightedLength w u = d := by
    by_contra hne
    exact Finsupp.mem_support_iff.mp hu (hp u hne)
  rw [map_smul]
  exact Submodule.smul_mem _ _ (hlen ▸ hword u)

private theorem lift_weightedProj_eq_decompose {F S : Type*} [Field F] [Ring S] [Algebra F S]
    (𝒮 : ℕ → Submodule F S) [GradedAlgebra 𝒮] {n : ℕ} {w : Fin n → ℕ} {g : Fin n → S}
    (hg : ∀ i, g i ∈ 𝒮 (w i)) (d : ℕ) (p : FreeAlgebra F (Fin n)) :
    FreeAlgebra.lift F g (FreeAlgebra.weightedProj F w d p) =
      (decompose 𝒮 (FreeAlgebra.lift F g p) d : S) := by
  classical
  have hcomp : ∀ k : ℕ,
      ((decompose (FreeAlgebra.weightedGrade F w) p k :
        FreeAlgebra.weightedGrade F w k) : FreeAlgebra F (Fin n)) =
        FreeAlgebra.weightedProj F w k p := fun k ↦ by
    refine FreeAlgebra.ext_coeff fun u ↦ ?_
    rw [FreeAlgebra.coeff_decompose_weightedGrade, FreeAlgebra.coeff_weightedProj]
  have hp : p = ∑ k ∈ (decompose (FreeAlgebra.weightedGrade F w) p).support,
      FreeAlgebra.weightedProj F w k p := by
    conv_lhs => rw [← sum_support_decompose (FreeAlgebra.weightedGrade F w) p]
    refine Finset.sum_congr rfl fun k _ ↦ hcomp k
  conv_rhs => rw [hp, map_sum, decompose_sum]
  simp only [DirectSum.sum_apply, AddSubmonoidClass.coe_finsetSum]
  by_cases hd : d ∈ (decompose (FreeAlgebra.weightedGrade F w) p).support
  · rw [Finset.sum_eq_single d]
    · exact (decompose_of_mem_same 𝒮 (lift_mem_grade_of_mem_weightedGrade 𝒮 hg
        (FreeAlgebra.weightedProj_mem_weightedGrade w d p))).symm
    · intro k _ hkd
      exact decompose_of_mem_ne 𝒮 (lift_mem_grade_of_mem_weightedGrade 𝒮 hg
        (FreeAlgebra.weightedProj_mem_weightedGrade w k p)) hkd
    · intro hnot
      exact absurd hd hnot
  · have hd0 : FreeAlgebra.weightedProj F w d p = 0 := by
      rw [← hcomp d]
      simp [DFinsupp.notMem_support_iff.mp hd]
    rw [hd0, map_zero]
    symm
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hkd : k ≠ d := fun h ↦ hd (h ▸ hk)
    exact decompose_of_mem_ne 𝒮 (lift_mem_grade_of_mem_weightedGrade 𝒮 hg
      (FreeAlgebra.weightedProj_mem_weightedGrade w k p)) hkd

private theorem rightLetterCoord_mem_weightedGrade {F : Type*} [Field F] {n : ℕ} {w : Fin n → ℕ}
    {D : ℕ} {u : FreeAlgebra F (Fin n)} (hu : u ∈ FreeAlgebra.weightedGrade F w D) (j : Fin n) :
    (w j ≤ D → FreeAlgebra.rightLetterCoord F j u ∈ FreeAlgebra.weightedGrade F w (D - w j)) ∧
      (D < w j → FreeAlgebra.rightLetterCoord F j u = 0) := by
  refine ⟨fun hle v hv ↦ ?_, fun hlt ↦ FreeAlgebra.ext_coeff fun v ↦ ?_⟩
  · rw [FreeAlgebra.coeff_rightLetterCoord]
    refine hu (v * FreeMonoid.of j) ?_
    rw [FreeMonoid.weightedLength_mul, FreeMonoid.weightedLength_of]
    omega
  · rw [FreeAlgebra.coeff_rightLetterCoord, map_zero]
    refine hu (v * FreeMonoid.of j) ?_
    rw [FreeMonoid.weightedLength_mul, FreeMonoid.weightedLength_of]
    omega

/-- **Lewin's theorem for non-standard connected gradings**: every finitely generated, connected
($\mathcal{S}_0 = F$), $\mathbb{N}$-graded left Noetherian $F$-algebra is associatively finitely
presented over $F$. -/
theorem isAssocFinitelyPresented_of_connected_graded {F S : Type*} [Field F] [Ring S]
    [Algebra F S] (𝒮 : ℕ → Submodule F S) [GradedAlgebra 𝒮]
    (hconn : ∀ x ∈ 𝒮 0, x ∈ (⊥ : Subalgebra F S))
    (hft : Algebra.FiniteType F S) [IsNoetherianRing S] :
    Algebra.IsAssocFinitelyPresented F S := by
  classical
  by_cases hsub : Subsingleton S
  · exact Algebra.IsAssocFinitelyPresented.subsingleton
  have _ : Nontrivial S := not_subsingleton_iff_nontrivial.mp hsub
  obtain ⟨s₀, hs₀⟩ := hft.out
  let pairs : Finset (ℕ × S) :=
    s₀.biUnion fun a ↦
      ((decompose 𝒮 a).support.filter (· ≠ 0)).image fun d ↦ (d, (decompose 𝒮 a d : S))
  let n : ℕ := pairs.card
  let e : Fin n ≃ pairs := (Fintype.equivFinOfCardEq (Fintype.card_coe pairs)).symm
  let w : Fin n → ℕ := fun i ↦ (e i).1.1
  let g : Fin n → S := fun i ↦ (e i).1.2
  have hw_pos : ∀ i : Fin n, 0 < w i := fun i ↦ by
    have hmem : (e i).1 ∈ pairs := (e i).2
    simp only [pairs, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter] at hmem
    rcases hmem with ⟨a, -, d, ⟨-, hd0⟩, hpair⟩
    have hd : d = w i := congrArg Prod.fst hpair
    exact Nat.pos_of_ne_zero (hd ▸ hd0)
  have hg_mem : ∀ i : Fin n, g i ∈ 𝒮 (w i) := fun i ↦ by
    have hmem : (e i).1 ∈ pairs := (e i).2
    simp only [pairs, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter] at hmem
    rcases hmem with ⟨a, -, d, _, hpair⟩
    have hfst : d = w i := congrArg Prod.fst hpair
    have hsnd : (decompose 𝒮 a d : S) = g i := congrArg Prod.snd hpair
    rw [← hsnd, ← hfst]
    exact (decompose 𝒮 a d).2
  let φ : FreeAlgebra F (Fin n) →ₐ[F] S := FreeAlgebra.lift F g
  have hφ_surj : Function.Surjective φ := by
    rw [← AlgHom.range_eq_top, ← Algebra.adjoin_range_eq_range_freeAlgebra_lift, ← top_le_iff,
      ← hs₀, Algebra.adjoin_le_iff]
    intro a ha
    rw [← sum_support_decompose 𝒮 a]
    refine sum_mem fun d hd ↦ ?_
    by_cases hd0 : d = 0
    · subst hd0
      obtain ⟨c, hc⟩ := Algebra.mem_bot.mp (hconn _ (decompose 𝒮 a 0).2)
      rw [← hc]
      exact algebraMap_mem _ c
    · have hpair : (d, (decompose 𝒮 a d : S)) ∈ pairs := by
        simp only [pairs, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
        exact ⟨a, ha, d, ⟨hd, hd0⟩, rfl⟩
      let i : Fin n := e.symm ⟨(d, (decompose 𝒮 a d : S)), hpair⟩
      have hgi : g i = (decompose 𝒮 a d : S) := by simp [g, i]
      rw [← hgi]
      exact Algebra.subset_adjoin ⟨i, rfl⟩
  let U : TwoSidedIdeal (FreeAlgebra F (Fin n)) := TwoSidedIdeal.ker φ
  have hU_proj : ∀ {u : FreeAlgebra F (Fin n)}, u ∈ U →
      ∀ d : ℕ, FreeAlgebra.weightedProj F w d u ∈ U := by
    intro u hu d
    rw [TwoSidedIdeal.mem_ker] at hu ⊢
    rw [lift_weightedProj_eq_decompose 𝒮 hg_mem d u, hu, decompose_zero, DirectSum.zero_apply,
      ZeroMemClass.coe_zero]
  have hU_coeff1 : ∀ {u : FreeAlgebra F (Fin n)}, u ∈ U →
      FreeAlgebra.coeff F (1 : FreeMonoid (Fin n)) u = 0 := by
    intro u hu
    have h0U : FreeAlgebra.weightedProj F w 0 u ∈ U := hU_proj hu 0
    obtain ⟨c, hc⟩ := (FreeAlgebra.mem_weightedGrade_zero_iff_of_pos hw_pos).mp
      (FreeAlgebra.weightedProj_mem_weightedGrade w 0 u)
    have hc0 : algebraMap F S c = 0 := by
      have hφ0 := (TwoSidedIdeal.mem_ker φ).mp h0U
      simpa [hc, AlgHom.commutes] using hφ0
    have hc_eq : c = 0 := (RingHom.injective (algebraMap F S)) (hc0.trans (map_zero _).symm)
    have hproj0 : FreeAlgebra.weightedProj F w 0 u = 0 := by rw [hc, hc_eq, map_zero]
    have hcoeff := FreeAlgebra.coeff_weightedProj (R := F) w 0 (1 : FreeMonoid (Fin n)) u
    rw [FreeMonoid.weightedLength_one, ite_eq_left rfl, hproj0, map_zero] at hcoeff
    exact hcoeff.symm
  let vec : FreeAlgebra F (Fin n) → (Fin n → S) :=
    fun u j ↦ φ (FreeAlgebra.rightLetterCoord F j u)
  let V : Set (FreeAlgebra F (Fin n)) :=
    {u | u ∈ U ∧ ∃ d : ℕ, u ∈ FreeAlgebra.weightedGrade F w d}
  let W : Submodule S (Fin n → S) := Submodule.span S (vec '' V)
  have hW_fg : W.FG := IsNoetherian.noetherian W
  obtain ⟨s, hsV, hsW⟩ : ∃ s : Finset (FreeAlgebra F (Fin n)),
      (s : Set (FreeAlgebra F (Fin n))) ⊆ V ∧ W = Submodule.span S (vec '' (s : Set _)) := by
    obtain ⟨t, ht⟩ := hW_fg
    have htW : ∀ y ∈ t, y ∈ W := fun y hy ↦ by
      rw [← ht]
      exact Submodule.subset_span hy
    have hfin_ex : ∀ y : t, ∃ k : Finset (Fin n → S),
        (k : Set (Fin n → S)) ⊆ vec '' V ∧ y.1 ∈ Submodule.span S (k : Set (Fin n → S)) :=
      fun y ↦ Submodule.mem_span_finite_of_mem_span (htW y.1 y.2)
    choose fin_y hfin_y_sub hfin_y_mem using hfin_ex
    let imgSet : Finset (Fin n → S) := Finset.univ.biUnion fun y : t ↦ fin_y y
    have himgV : ∀ z ∈ imgSet, ∃ u ∈ V, vec u = z := fun z hz ↦ by
      simp only [imgSet, Finset.mem_biUnion, Finset.mem_univ, true_and] at hz
      rcases hz with ⟨y, hy⟩
      exact hfin_y_sub y hy
    choose liftV hliftV using fun z : imgSet ↦ himgV z.1 z.2
    let s : Finset (FreeAlgebra F (Fin n)) := Finset.univ.image liftV
    refine ⟨s, fun u hu ↦ ?_, le_antisymm ?_ (Submodule.span_mono (Set.image_mono ?_))⟩
    · simp only [s, Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and] at hu
      rcases hu with ⟨z, rfl⟩
      exact (hliftV z).1
    · rw [← ht, Submodule.span_le]
      intro y hy
      have hy_span := hfin_y_mem ⟨y, hy⟩
      have hle : Submodule.span S (fin_y ⟨y, hy⟩ : Set (Fin n → S)) ≤
          Submodule.span S (vec '' (s : Set (FreeAlgebra F (Fin n)))) := by
        refine Submodule.span_mono fun z hz ↦ ?_
        have hz_img : z ∈ imgSet :=
          Finset.mem_biUnion.mpr ⟨⟨y, hy⟩, Finset.mem_univ _, hz⟩
        exact ⟨liftV ⟨z, hz_img⟩, Finset.mem_coe.mpr
          (Finset.mem_image_of_mem liftV (Finset.mem_univ _)), (hliftV ⟨z, hz_img⟩).2⟩
      exact hle hy_span
    · intro u hu
      simp only [s, Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and] at hu
      rcases hu with ⟨z, rfl⟩
      exact (hliftV z).1
  let U₀ : TwoSidedIdeal (FreeAlgebra F (Fin n)) := TwoSidedIdeal.span (s : Set _)
  have hU₀_le : U₀ ≤ U := TwoSidedIdeal.span_le.mpr fun u hu ↦ (hsV hu).1
  have hhom_mem : ∀ D : ℕ, ∀ u : FreeAlgebra F (Fin n),
      u ∈ U → u ∈ FreeAlgebra.weightedGrade F w D → u ∈ U₀ := by
    intro D
    induction D using Nat.strong_induction_on with
    | ind D ih =>
      intro u huU huD
      rcases Nat.eq_zero_or_pos D with rfl | hD_pos
      · obtain ⟨c, hc⟩ := (FreeAlgebra.mem_weightedGrade_zero_iff_of_pos hw_pos).mp huD
        have hc0 : algebraMap F S c = 0 := by
          have hφ0 := (TwoSidedIdeal.mem_ker φ).mp huU
          simpa [hc, AlgHom.commutes] using hφ0
        have hc_eq : c = 0 := (RingHom.injective (algebraMap F S)) (hc0.trans (map_zero _).symm)
        rw [hc, hc_eq, map_zero]
        exact U₀.zero_mem
      · have hvec_u : vec u ∈ W := by
          have hu_sum : u = ∑ d ∈ (decompose (FreeAlgebra.weightedGrade F w) u).support,
              FreeAlgebra.weightedProj F w d u := by
            conv_lhs => rw [← sum_support_decompose (FreeAlgebra.weightedGrade F w) u]
            refine Finset.sum_congr rfl fun d _ ↦ FreeAlgebra.ext_coeff fun v ↦ ?_
            rw [FreeAlgebra.coeff_decompose_weightedGrade, FreeAlgebra.coeff_weightedProj]
          have hvec_add : ∀ a b, vec (a + b) = vec a + vec b := fun a b ↦ by
            ext j
            simp [vec, map_add]
          have hvec_sum : ∀ (K : Finset ℕ) (f : ℕ → FreeAlgebra F (Fin n)),
              (∀ d ∈ K, vec (f d) ∈ W) → vec (∑ d ∈ K, f d) ∈ W := by
            intro K f hf
            induction K using Finset.induction with
            | empty =>
              have h0 : vec 0 = 0 := by ext j; simp [vec]
              rw [Finset.sum_empty, h0]
              exact W.zero_mem
            | insert a K ha ihK =>
              rw [Finset.sum_insert ha, hvec_add]
              exact W.add_mem (hf a (Finset.mem_insert_self a K))
                (ihK fun d hd ↦ hf d (Finset.mem_insert_of_mem hd))
          rw [hu_sum]
          refine hvec_sum _ _ fun d _ ↦ Submodule.subset_span ?_
          exact ⟨FreeAlgebra.weightedProj F w d u,
            ⟨hU_proj huU d, d, FreeAlgebra.weightedProj_mem_weightedGrade w d u⟩, rfl⟩
        rw [hsW, Fintype.mem_span_image_iff_exists_fun] at hvec_u
        obtain ⟨a, ha_sum⟩ := hvec_u
        have hdeg_s : ∀ r : s, ∃ d : ℕ, r.1 ∈ FreeAlgebra.weightedGrade F w d :=
          fun r ↦ (hsV r.2).2
        choose deg hdeg using hdeg_s
        have hpre : ∀ r : s, ∃ p : FreeAlgebra F (Fin n),
            (deg r ≤ D → p ∈ FreeAlgebra.weightedGrade F w (D - deg r) ∧
              φ p = (decompose 𝒮 (a r) (D - deg r) : S)) ∧
            (D < deg r → p = 0) := fun r ↦ by
          by_cases hr : deg r ≤ D
          · obtain ⟨q, hq⟩ := hφ_surj (decompose 𝒮 (a r) (D - deg r) : S)
            refine ⟨FreeAlgebra.weightedProj F w (D - deg r) q, fun _ ↦
              ⟨FreeAlgebra.weightedProj_mem_weightedGrade w (D - deg r) q, ?_⟩,
              fun hlt ↦ absurd hr (not_le_of_gt hlt)⟩
            rw [lift_weightedProj_eq_decompose 𝒮 hg_mem, hq,
              decompose_of_mem_same 𝒮 (decompose 𝒮 (a r) (D - deg r)).2]
          · exact ⟨0, fun hle ↦ absurd hle hr, fun _ ↦ rfl⟩
        choose p hp using hpre
        let v : FreeAlgebra F (Fin n) := ∑ r : s, p r * r.1
        have hvU₀ : v ∈ U₀ := by
          rw [← TwoSidedIdeal.mem_asIdeal]
          exact U₀.asIdeal.sum_mem fun r _ ↦
            U₀.mul_mem_left _ _ (TwoSidedIdeal.subset_span r.2)
        have hvU : v ∈ U := hU₀_le hvU₀
        have hvD : v ∈ FreeAlgebra.weightedGrade F w D := by
          refine Submodule.sum_mem _ fun r _ ↦ ?_
          by_cases hr : deg r ≤ D
          · have hmul := SetLike.GradedMul.mul_mem ((hp r).1 hr).1 (hdeg r)
            rwa [Nat.sub_add_cancel hr] at hmul
          · rw [(hp r).2 (lt_of_not_ge hr), zero_mul]
            exact (FreeAlgebra.weightedGrade F w D).zero_mem
        have hcoordU : ∀ j : Fin n, FreeAlgebra.rightLetterCoord F j (u - v) ∈ U := by
          intro j
          rw [TwoSidedIdeal.mem_ker, map_sub, map_sub, sub_eq_zero]
          by_cases hj : w j ≤ D
          · have hj_u : FreeAlgebra.rightLetterCoord F j u ∈
                FreeAlgebra.weightedGrade F w (D - w j) :=
              (rightLetterCoord_mem_weightedGrade huD j).1 hj
            have hφu_mem : φ (FreeAlgebra.rightLetterCoord F j u) ∈ 𝒮 (D - w j) :=
              lift_mem_grade_of_mem_weightedGrade 𝒮 hg_mem hj_u
            have hcoord_j : φ (FreeAlgebra.rightLetterCoord F j u) =
                ∑ r : s, a r * φ (FreeAlgebra.rightLetterCoord F j r.1) := by
              have hj' := congrFun ha_sum j
              simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vec] at hj'
              exact hj'.symm
            have hdecomp := congrArg (fun x : S ↦ (decompose 𝒮 x (D - w j) : S)) hcoord_j
            rw [decompose_of_mem_same 𝒮 hφu_mem] at hdecomp
            have hdecomp_sum :
                (decompose 𝒮 (∑ r : s, a r * φ (FreeAlgebra.rightLetterCoord F j r.1))
                  (D - w j) : S) = ∑ r : s, (decompose 𝒮 (a r *
                    φ (FreeAlgebra.rightLetterCoord F j r.1)) (D - w j) : S) := by
              rw [decompose_sum]
              simp only [DirectSum.sum_apply, AddSubmonoidClass.coe_finsetSum]
            rw [hdecomp, hdecomp_sum]
            have hv_coord : FreeAlgebra.rightLetterCoord F j v =
                ∑ r : s, p r * FreeAlgebra.rightLetterCoord F j r.1 := by
              simp only [v, map_sum]
              refine Finset.sum_congr rfl fun r _ ↦ ?_
              exact FreeAlgebra.rightLetterCoord_mul_of_coeff_one_eq_zero j
                (hU_coeff1 (hsV r.2).1)
            rw [hv_coord, map_sum]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            conv_rhs => rw [map_mul]
            by_cases hwr : w j ≤ deg r
            · have hr_mem : FreeAlgebra.rightLetterCoord F j r.1 ∈
                  FreeAlgebra.weightedGrade F w (deg r - w j) :=
                (rightLetterCoord_mem_weightedGrade (hdeg r) j).1 hwr
              have hφr_mem : φ (FreeAlgebra.rightLetterCoord F j r.1) ∈ 𝒮 (deg r - w j) :=
                lift_mem_grade_of_mem_weightedGrade 𝒮 hg_mem hr_mem
              by_cases hrD : deg r ≤ D
              · have hle_sub : deg r - w j ≤ D - w j := Nat.sub_le_sub_right hrD (w j)
                rw [coe_decompose_mul_of_right_mem_of_le 𝒮 hφr_mem hle_sub]
                have hsub_eq : D - w j - (deg r - w j) = D - deg r := by omega
                rw [hsub_eq, ((hp r).1 hrD).2]
              · have hnot_le : ¬ deg r - w j ≤ D - w j := by omega
                rw [coe_decompose_mul_of_right_mem_of_not_le 𝒮 hφr_mem hnot_le,
                  (hp r).2 (lt_of_not_ge hrD), map_zero, zero_mul]
            · have hr0 : FreeAlgebra.rightLetterCoord F j r.1 = 0 :=
                (rightLetterCoord_mem_weightedGrade (hdeg r) j).2 (lt_of_not_ge hwr)
              rw [hr0, map_zero, mul_zero, mul_zero, decompose_zero, DirectSum.zero_apply,
                ZeroMemClass.coe_zero]
          · have hu0 : FreeAlgebra.rightLetterCoord F j u = 0 :=
              (rightLetterCoord_mem_weightedGrade huD j).2 (lt_of_not_ge hj)
            have hv0 : FreeAlgebra.rightLetterCoord F j v = 0 :=
              (rightLetterCoord_mem_weightedGrade hvD j).2 (lt_of_not_ge hj)
            rw [hu0, hv0]
        have hcoordU₀ : ∀ j : Fin n, FreeAlgebra.rightLetterCoord F j (u - v) ∈ U₀ := by
          intro j
          by_cases hj : w j ≤ D
          · exact ih (D - w j) (Nat.sub_lt hD_pos (hw_pos j)) _ (hcoordU j)
              ((rightLetterCoord_mem_weightedGrade ((FreeAlgebra.weightedGrade F w D).sub_mem
                huD hvD) j).1 hj)
          · have h0 := (rightLetterCoord_mem_weightedGrade
              ((FreeAlgebra.weightedGrade F w D).sub_mem huD hvD) j).2 (lt_of_not_ge hj)
            rw [h0]
            exact U₀.zero_mem
        have hdiff_decomp :
            u - v = ∑ j : Fin n, FreeAlgebra.rightLetterCoord F j (u - v) * FreeAlgebra.ι F j :=
          (FreeAlgebra.sum_rightLetterCoord_mul_ι (hU_coeff1 (U.sub_mem huU hvU))).symm
        have hdiff_mem : u - v ∈ U₀ := by
          rw [hdiff_decomp, ← TwoSidedIdeal.mem_asIdeal]
          exact U₀.asIdeal.sum_mem fun j _ ↦ U₀.mul_mem_right _ _ (hcoordU₀ j)
        simpa only [sub_add_cancel] using U₀.add_mem hdiff_mem hvU₀
  refine ⟨n, φ, s, hφ_surj, le_antisymm (fun u hu ↦ ?_) hU₀_le⟩
  have hu_sum : u = ∑ d ∈ (decompose (FreeAlgebra.weightedGrade F w) u).support,
      FreeAlgebra.weightedProj F w d u := by
    conv_lhs => rw [← sum_support_decompose (FreeAlgebra.weightedGrade F w) u]
    refine Finset.sum_congr rfl fun d _ ↦ FreeAlgebra.ext_coeff fun v ↦ ?_
    rw [FreeAlgebra.coeff_decompose_weightedGrade, FreeAlgebra.coeff_weightedProj]
  rw [hu_sum, ← TwoSidedIdeal.mem_asIdeal]
  exact U₀.asIdeal.sum_mem fun d _ ↦
    hhom_mem d _ (hU_proj hu d) (FreeAlgebra.weightedProj_mem_weightedGrade w d u)

/-! ### 3. Stafford's finite-codimension Noetherian descent (Stafford 1985, Lemma 1.4) -/

/-- **Stafford's finite-codimension descent**: if $S$ is a left Noetherian $F$-algebra and
$T \subseteq S$ is an $F$-subalgebra with finite $F$-codimension $\dim_F(S / T) < \infty$, then
$T$ is a left Noetherian ring. -/
theorem isNoetherianRing_of_finiteDimensional_quotient {F S : Type*} [Field F] [Ring S]
    [Algebra F S] [IsNoetherianRing S] (T : Subalgebra F S)
    (hfin : FiniteDimensional F (S ⧸ Subalgebra.toSubmodule T)) :
    IsNoetherianRing T := by
  classical
  let Q := (Subalgebra.toSubmodule T).mkQ
  have _ : FiniteDimensional F (S ⧸ Subalgebra.toSubmodule T) := hfin
  obtain ⟨d, v, hv⟩ := Module.Finite.exists_fin (R := F) (M := S ⧸ Subalgebra.toSubmodule T)
  choose e he using fun i : Fin d ↦
    Submodule.Quotient.mk_surjective (Subalgebra.toSubmodule T) (v i)
  have hS_decomp : ∀ s : S, ∃ (t : T) (c : Fin d → F), s = (t : S) + ∑ i, c i • e i := by
    intro s
    have hmem : Q s ∈ Submodule.span F (Set.range v) := hv ▸ Submodule.mem_top
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hmem
    have hker : s - ∑ i, c i • e i ∈ Subalgebra.toSubmodule T := by
      rw [← Submodule.ker_mkQ (Subalgebra.toSubmodule T)]
      change Q (s - ∑ i, c i • e i) = 0
      rw [map_sub, map_sum]
      have hsum_v : ∑ i, Q (c i • e i) = ∑ i, c i • v i :=
        Finset.sum_congr rfl fun i _ ↦ by rw [map_smul]; exact congrArg (c i • ·) (he i)
      rw [hsum_v, hc, sub_self]
    refine ⟨⟨s - ∑ i, c i • e i, hker⟩, c, ?_⟩
    simp [sub_add_cancel]
  let Cod := (Fin d → S ⧸ Subalgebra.toSubmodule T) ×
    (Fin d → S ⧸ Subalgebra.toSubmodule T) × (Fin d × Fin d → S ⧸ Subalgebra.toSubmodule T)
  let Φ : T →ₗ[F] Cod :=
    { toFun := fun t ↦
        (fun i ↦ Q (e i * (t : S)), fun j ↦ Q ((t : S) * e j),
          fun p ↦ Q (e p.1 * (t : S) * e p.2))
      map_add' := fun t₁ t₂ ↦ by
        ext
        · change Q (e _ * ((t₁ : S) + (t₂ : S))) = Q (e _ * (t₁ : S)) + Q (e _ * (t₂ : S))
          rw [mul_add, map_add]
        · change Q (((t₁ : S) + (t₂ : S)) * e _) = Q ((t₁ : S) * e _) + Q ((t₂ : S) * e _)
          rw [add_mul, map_add]
        · change Q (e _ * ((t₁ : S) + (t₂ : S)) * e _) =
              Q (e _ * (t₁ : S) * e _) + Q (e _ * (t₂ : S) * e _)
          rw [mul_add, add_mul, map_add]
      map_smul' := fun a t ↦ by
        ext
        · change Q (e _ * (a • (t : S))) = a • Q (e _ * (t : S))
          rw [mul_smul_comm, map_smul]
        · change Q ((a • (t : S)) * e _) = a • Q ((t : S) * e _)
          rw [smul_mul_assoc, map_smul]
        · change Q (e _ * (a • (t : S)) * e _) = a • Q (e _ * (t : S) * e _)
          rw [mul_smul_comm, smul_mul_assoc, map_smul] }
  have _ : IsNoetherian F (T ⧸ LinearMap.ker Φ) :=
    isNoetherian_of_ker_bot ((LinearMap.ker Φ).liftQ Φ le_rfl)
      (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl)
  obtain ⟨m, ubar, hubar⟩ := Module.Finite.exists_fin (R := F) (M := T ⧸ LinearMap.ker Φ)
  choose u hu using fun k : Fin m ↦ Submodule.Quotient.mk_surjective (LinearMap.ker Φ) (ubar k)
  let C : TwoSidedIdeal S :=
    TwoSidedIdeal.mk' {x : S | ∀ s₁ s₂ : S, s₁ * x * s₂ ∈ T}
      (fun s₁ s₂ ↦ by simp)
      (fun hx hy s₁ s₂ ↦ by
        simpa [mul_add, add_mul] using T.add_mem (hx s₁ s₂) (hy s₁ s₂))
      (fun hx s₁ s₂ ↦ by simp [hx s₁ s₂])
      (fun {a x} hx s₁ s₂ ↦ by
        simpa [mul_assoc] using hx (s₁ * a) s₂)
      (fun {x b} hx s₁ s₂ ↦ by
        simpa [mul_assoc] using hx s₁ (b * s₂))
  have hC_sub : ∀ {x : S}, x ∈ C → x ∈ T := fun {x} hx ↦ by
    have hx' : ∀ s₁ s₂ : S, s₁ * x * s₂ ∈ T :=
      (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _).mp hx
    simpa using hx' 1 1
  have hker_C : ∀ {t : T}, t ∈ LinearMap.ker Φ → (t : S) ∈ C := by
    intro t ht s₁ s₂
    have h1 : ∀ i : Fin d, e i * (t : S) ∈ T := fun i ↦ by
      have hQ : Q (e i * (t : S)) = 0 := congrFun (congrArg Prod.fst ht) i
      exact (Submodule.Quotient.mk_eq_zero _).mp hQ
    have h2 : ∀ j : Fin d, (t : S) * e j ∈ T := fun j ↦ by
      have hQ : Q ((t : S) * e j) = 0 := congrFun (congrArg (Prod.fst ∘ Prod.snd) ht) j
      exact (Submodule.Quotient.mk_eq_zero _).mp hQ
    have h3 : ∀ i j : Fin d, e i * (t : S) * e j ∈ T := fun i j ↦ by
      have hQ : Q (e i * (t : S) * e j) = 0 := congrFun (congrArg (Prod.snd ∘ Prod.snd) ht) (i, j)
      exact (Submodule.Quotient.mk_eq_zero _).mp hQ
    obtain ⟨t₁, c₁, rfl⟩ := hS_decomp s₁
    obtain ⟨t₂, c₂, rfl⟩ := hS_decomp s₂
    have hexp :
        ((t₁ : S) + ∑ i, c₁ i • e i) * (t : S) * ((t₂ : S) + ∑ j, c₂ j • e j) =
          (t₁ : S) * (t : S) * (t₂ : S) +
          (∑ j, c₂ j • ((t₁ : S) * ((t : S) * e j))) +
          (∑ i, c₁ i • ((e i * (t : S)) * (t₂ : S))) +
          (∑ i, ∑ j, (c₁ i * c₂ j) • (e i * (t : S) * e j)) := by
      simp only [add_mul, mul_add, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc,
        mul_smul_comm, mul_assoc]
      have hcross :
          (∑ j, c₂ j • ∑ i, c₁ i • (e i * ((t : S) * e j))) =
            ∑ i, ∑ j, (c₁ i * c₂ j) • (e i * ((t : S) * e j)) := by
        calc
          ∑ j, c₂ j • ∑ i, c₁ i • (e i * ((t : S) * e j))
              = ∑ j, ∑ i, c₂ j • (c₁ i • (e i * ((t : S) * e j))) :=
            Finset.sum_congr rfl fun j _ ↦ Finset.smul_sum
          _ = ∑ i, ∑ j, c₂ j • (c₁ i • (e i * ((t : S) * e j))) := Finset.sum_comm
          _ = ∑ i, ∑ j, (c₁ i * c₂ j) • (e i * ((t : S) * e j)) :=
            Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
              rw [smul_smul, mul_comm (c₂ j) (c₁ i)]
      have hdist :
          ∑ j, c₂ j • ((t₁ : S) * ((t : S) * e j) + ∑ i, c₁ i • (e i * ((t : S) * e j))) =
            (∑ j, c₂ j • ((t₁ : S) * ((t : S) * e j))) +
              ∑ j, c₂ j • ∑ i, c₁ i • (e i * ((t : S) * e j)) := by
        simp only [smul_add, Finset.sum_add_distrib]
      rw [hdist, hcross]
      abel
    rw [show (t : S) - 0 = (t : S) from sub_zero _, hexp]
    refine T.add_mem (T.add_mem (T.add_mem (T.mul_mem (T.mul_mem t₁.2 t.2) t₂.2) ?_) ?_) ?_
    · exact T.sum_mem fun j _ ↦ T.smul_mem (T.mul_mem t₁.2 (h2 j)) _
    · exact T.sum_mem fun i _ ↦ T.smul_mem (T.mul_mem (h1 i) t₂.2) _
    · exact T.sum_mem fun i _ ↦ T.sum_mem fun j _ ↦ T.smul_mem (h3 i j) _
  let M : ℕ := m + d
  let b : Fin M → S := Sum.elim (fun k ↦ (u k : S)) e ∘ finSumFinEquiv.symm
  have hS_modC : ∀ s : S, ∃ x ∈ C, ∃ a : Fin M → F, s = x + ∑ j, a j • b j := by
    intro s
    obtain ⟨t, c₁, rfl⟩ := hS_decomp s
    have ht_span : (LinearMap.ker Φ).mkQ t ∈ Submodule.span F (Set.range ubar) :=
      hubar ▸ Submodule.mem_top
    obtain ⟨c₂, hc₂⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp ht_span
    have ht₀ : t - ∑ k, c₂ k • u k ∈ LinearMap.ker Φ := by
      rw [← Submodule.ker_mkQ (LinearMap.ker Φ)]
      change (LinearMap.ker Φ).mkQ (t - ∑ k, c₂ k • u k) = 0
      rw [map_sub, map_sum]
      have hsum_u : ∑ k, (LinearMap.ker Φ).mkQ (c₂ k • u k) = ∑ k, c₂ k • ubar k :=
        Finset.sum_congr rfl fun k _ ↦ by
          rw [map_smul]
          exact congrArg (c₂ k • ·) (hu k)
      rw [hsum_u, hc₂, sub_self]
    refine ⟨((t - ∑ k, c₂ k • u k : T) : S), hker_C ht₀, Sum.elim c₂ c₁ ∘ finSumFinEquiv.symm,
      ?_⟩
    have hsum_split :
        ∑ j : Fin M, (Sum.elim c₂ c₁ ∘ finSumFinEquiv.symm) j • b j =
          (∑ k : Fin m, c₂ k • (u k : S)) + (∑ i : Fin d, c₁ i • e i) := by
      have h1 :
          ∑ j : Fin M, (Sum.elim c₂ c₁ ∘ finSumFinEquiv.symm) j • b j =
            ∑ q : Fin m ⊕ Fin d, (Sum.elim c₂ c₁ q) • (Sum.elim (fun k ↦ (u k : S)) e q) :=
        Fintype.sum_equiv finSumFinEquiv.symm _ (fun q : Fin m ⊕ Fin d ↦
          (Sum.elim c₂ c₁ q) • (Sum.elim (fun k ↦ (u k : S)) e q)) (fun _ ↦ rfl)
      rw [h1, Fintype.sum_sum_type]
      simp
    rw [hsum_split]
    have hcoe_sub : ((t - ∑ k, c₂ k • u k : T) : S) = (t : S) - ∑ k, c₂ k • (u k : S) := by
      simp [AddSubmonoidClass.coe_finsetSum, Algebra.smul_def]
    rw [hcoe_sub]
    abel
  rw [isNoetherianRing_iff_ideal_fg]
  intro I
  let I_left : Ideal S := Ideal.span (Subtype.val '' (I : Set T))
  let G : Set S := {z : S | ∃ (c : S) (y : T), c ∈ C ∧ y ∈ I ∧ z = c * (y : S)}
  let J : Ideal S := Ideal.span G
  have hJ_mem_I : ∀ z ∈ J, ∃ y ∈ I, (y : S) = z := by
    intro z hz
    refine Submodule.closure_induction (s := G) (R := S) (M := S)
      (p := fun z _ ↦ ∃ y ∈ I, (y : S) = z) ?_ ?_ ?_ hz
    · exact ⟨0, I.zero_mem, rfl⟩
    · rintro x y _ _ ⟨yx, hyx, rfl⟩ ⟨yy, hyy, rfl⟩
      exact ⟨yx + yy, I.add_mem hyx hyy, rfl⟩
    · rintro s g ⟨c, y, hc, hy, rfl⟩
      have hsc : s * c ∈ C := C.mul_mem_left s c hc
      exact ⟨⟨s * c, hC_sub hsc⟩ * y, I.mul_mem_left _ hy, by simp [smul_eq_mul, mul_assoc]⟩
  have hJ_le : J ≤ I_left := by
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨c, y, _, hy, rfl⟩
    exact I_left.mul_mem_left c (Ideal.subset_span ⟨y, hy, rfl⟩)
  have hC_mul_I_left : ∀ {x z : S}, x ∈ C → z ∈ I_left → x * z ∈ J := by
    intro x z hx hz
    change z ∈ Submodule.span S (Subtype.val '' (I : Set T)) at hz
    refine Submodule.closure_induction (s := Subtype.val '' (I : Set T)) (R := S) (M := S)
      (p := fun z _ ↦ x * z ∈ J) ?_ ?_ ?_ hz
    · rw [mul_zero]
      exact J.zero_mem
    · intro u v _ _ hu hv
      rw [mul_add]
      exact J.add_mem hu hv
    · rintro s _ ⟨y, hy, rfl⟩
      have hxs : x * s ∈ C := C.mul_mem_right x s hx
      rw [smul_eq_mul, ← mul_assoc]
      exact Ideal.subset_span ⟨x * s, y, hxs, hy, rfl⟩
  obtain ⟨w_fin, hw_fin⟩ := Ideal.fg_of_isNoetherianRing J
  obtain ⟨z_fin, hz_fin⟩ := Ideal.fg_of_isNoetherianRing I_left
  have hw_mem : ∀ w : w_fin, w.1 ∈ J := fun w ↦ hw_fin ▸ Ideal.subset_span w.2
  have hew_mem : ∀ p : w_fin × Fin d, e p.2 * p.1.1 ∈ J :=
    fun p ↦ J.mul_mem_left (e p.2) (hw_mem p.1)
  choose w_T hw_T_mem hw_T_eq using fun w : w_fin ↦ hJ_mem_I w.1 (hw_mem w)
  choose ew_T hew_T_mem hew_T_eq using fun p : w_fin × Fin d ↦ hJ_mem_I _ (hew_mem p)
  let J_gens : Finset T :=
    (Finset.univ.image w_T) ∪ (Finset.univ.image ew_T)
  have hJ_gens_sub : (J_gens : Set T) ⊆ I := by
    intro y hy
    simp only [J_gens, Finset.coe_union, Finset.coe_image, Finset.coe_univ, Set.image_univ,
      Set.mem_union, Set.mem_range] at hy
    rcases hy with ⟨w, rfl⟩ | ⟨p, rfl⟩
    · exact hw_T_mem w
    · exact hew_T_mem p
  have hJ_pull : ∀ y : T, (y : S) ∈ J → y ∈ Ideal.span (J_gens : Set T) := by
    intro y hy
    rw [← hw_fin, Submodule.mem_span_finset] at hy
    obtain ⟨s_coeff, _, hs_sum⟩ := hy
    have hcomp : ∀ w ∈ w_fin, ∃ (t : T) (α : Fin d → F),
        s_coeff w = (t : S) + ∑ i, α i • e i := fun w _ ↦ hS_decomp (s_coeff w)
    choose t_w α_w ht_w using fun w : w_fin ↦ hcomp w.1 w.2
    let y' : T :=
      (∑ w : w_fin, t_w w * w_T w) +
        ∑ w : w_fin, ∑ i : Fin d, algebraMap F T (α_w w i) * ew_T (w, i)
    have hy_eq : y = y' := Subtype.val_injective <| by
      rw [← hs_sum, ← Finset.sum_coe_sort w_fin (fun a ↦ s_coeff a • a)]
      simp only [y', Subalgebra.coe_add, AddSubmonoidClass.coe_finsetSum, Subalgebra.coe_mul,
        Subalgebra.coe_algebraMap]
      have hterm : ∀ w : w_fin, s_coeff w.1 • w.1 =
          (t_w w : S) * (w_T w : S) +
            ∑ i : Fin d, (algebraMap F S (α_w w i)) * (ew_T (w, i) : S) := by
        intro w
        rw [smul_eq_mul, ht_w w, add_mul, hw_T_eq w, Finset.sum_mul]
        refine congrArg (_ + ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
        rw [smul_mul_assoc, hew_T_eq (w, i), Algebra.smul_def]
      simp_rw [hterm, Finset.sum_add_distrib]
    rw [hy_eq]
    refine Ideal.add_mem _ (Ideal.sum_mem _ fun w _ ↦ ?_)
      (Ideal.sum_mem _ fun w _ ↦ Ideal.sum_mem _ fun i _ ↦ ?_)
    · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Finset.mem_coe.mpr
        (Finset.mem_union_left _ (Finset.mem_image_of_mem w_T (Finset.mem_univ w)))))
    · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Finset.mem_coe.mpr
        (Finset.mem_union_right _ (Finset.mem_image_of_mem ew_T (Finset.mem_univ (w, i))))))
  let IL : Submodule F S := I_left.restrictScalars F
  let Jsub : Submodule F IL := (J.restrictScalars F).comap IL.subtype
  have hIL_fin : FiniteDimensional F (IL ⧸ Jsub) := by
    let gen : Fin M × z_fin → (IL ⧸ Jsub) := fun p ↦
      Jsub.mkQ ⟨b p.1 * p.2.1, I_left.mul_mem_left (b p.1) (hz_fin ▸ Ideal.subset_span p.2.2)⟩
    have hspan_top : Submodule.span F (Set.range gen) = ⊤ := by
      rw [eq_top_iff]
      intro q _
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective Jsub q
      have hz_mem : z.1 ∈ I_left := z.2
      rw [← hz_fin, Submodule.mem_span_finset] at hz_mem
      obtain ⟨s_coeff, _, hs_sum⟩ := hz_mem
      choose x_u hx_u a_u ha_u using fun u : z_fin ↦ hS_modC (s_coeff u.1)
      let z' : IL :=
        ⟨∑ u : z_fin, ∑ j : Fin M, a_u u j • (b j * u.1),
          IL.sum_mem fun u _ ↦ IL.sum_mem fun j _ ↦
            IL.smul_mem _ (I_left.mul_mem_left (b j) (hz_fin ▸ Ideal.subset_span u.2))⟩
      have hdiff : z - z' ∈ Jsub := by
        change z.1 - z'.1 ∈ J
        have hz_split : z.1 = (∑ u : z_fin, x_u u * u.1) + z'.1 := by
          rw [← hs_sum]
          have hterm : ∀ u : z_fin, s_coeff u.1 • u.1 =
              x_u u * u.1 + ∑ j : Fin M, a_u u j • (b j * u.1) := by
            intro u
            rw [smul_eq_mul, ha_u u, add_mul, Finset.sum_mul]
            refine congrArg (_ + ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
            rw [smul_mul_assoc]
          have hsum_eq : ∑ a ∈ z_fin, s_coeff a • a =
              ∑ u : z_fin, (x_u u * u.1 + ∑ j : Fin M, a_u u j • (b j * u.1)) := by
            rw [← Finset.sum_coe_sort z_fin (fun a ↦ s_coeff a • a)]
            exact Finset.sum_congr rfl fun u _ ↦ hterm u
          rw [hsum_eq, Finset.sum_add_distrib]
        have hsub : z.1 - z'.1 = ∑ u : z_fin, x_u u * u.1 := sub_eq_of_eq_add hz_split
        rw [hsub]
        exact J.sum_mem fun u _ ↦ hC_mul_I_left (hx_u u) (hz_fin ▸ Ideal.subset_span u.2)
      have hq_eq : Submodule.Quotient.mk (p := Jsub) z = Jsub.mkQ z' :=
        (Submodule.Quotient.eq Jsub).mpr hdiff
      rw [hq_eq]
      have hz'_eq : Jsub.mkQ z' = ∑ u : z_fin, ∑ j : Fin M, a_u u j • gen (j, u) := by
        have hsum_z' : z' = ∑ u : z_fin, ∑ j : Fin M, a_u u j •
            (⟨b j * u.1, I_left.mul_mem_left (b j) (hz_fin ▸ Ideal.subset_span u.2)⟩ : IL) := by
          ext
          simp [z']
        rw [hsum_z', map_sum]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_smul]
      rw [hz'_eq]
      exact Submodule.sum_mem _ fun u _ ↦ Submodule.sum_mem _ fun j _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨(j, u), rfl⟩)
    exact Module.finite_def.mpr ⟨Finset.univ.image gen, by
      simpa only [Finset.coe_image, Finset.coe_univ, Set.image_univ] using hspan_top⟩
  let I_in_IL : Submodule F IL :=
    { carrier := {z : IL | ∃ y ∈ I, (y : S) = z.1}
      zero_mem' := ⟨0, I.zero_mem, rfl⟩
      add_mem' := by
        rintro _ _ ⟨y₁, hy₁, h₁⟩ ⟨y₂, hy₂, h₂⟩
        exact ⟨y₁ + y₂, I.add_mem hy₁ hy₂, by simp [h₁, h₂]⟩
      smul_mem' := by
        rintro a _ ⟨y, hy, h⟩
        refine ⟨algebraMap F T a * y, I.mul_mem_left _ hy, ?_⟩
        change (algebraMap F S a * (y : S)) = a • _
        rw [h, Algebra.smul_def] }
  have _ : FiniteDimensional F (IL ⧸ Jsub) := hIL_fin
  have hQ_fg : (I_in_IL.map Jsub.mkQ).FG := IsNoetherian.noetherian _
  obtain ⟨K_fin, hK_fin⟩ := hQ_fg
  have hK_mem : ∀ q : K_fin, q.1 ∈ I_in_IL.map Jsub.mkQ :=
    fun q ↦ hK_fin ▸ Submodule.subset_span q.2
  have hK_lift : ∀ q : K_fin, ∃ (y : T) (hy : y ∈ I),
      Jsub.mkQ ⟨(y : S), Ideal.subset_span ⟨y, hy, rfl⟩⟩ = q.1 := by
    intro q
    obtain ⟨z, ⟨y, hy, hyz⟩, hzq⟩ := Submodule.mem_map.mp (hK_mem q)
    refine ⟨y, hy, ?_⟩
    have hz_eq : (⟨(y : S), Ideal.subset_span ⟨y, hy, rfl⟩⟩ : IL) = z := Subtype.ext hyz
    rw [hz_eq, hzq]
  choose y_K hy_K_mem hy_K_eq using hK_lift
  let U_gens : Finset T := Finset.univ.image y_K
  have hU_gens_sub : (U_gens : Set T) ⊆ I := by
    intro y hy
    simp only [U_gens, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hy
    rcases hy with ⟨q, rfl⟩
    exact hy_K_mem q
  refine ⟨J_gens ∪ U_gens, le_antisymm (Ideal.span_le.mpr (Finset.coe_union J_gens U_gens ▸
    Set.union_subset hJ_gens_sub hU_gens_sub)) fun y hy ↦ ?_⟩
  have hy_in : (⟨(y : S), Ideal.subset_span ⟨y, hy, rfl⟩⟩ : IL) ∈ I_in_IL := ⟨y, hy, rfl⟩
  have hq_mem : Jsub.mkQ ⟨(y : S), Ideal.subset_span ⟨y, hy, rfl⟩⟩ ∈
      Submodule.span F (K_fin : Set (IL ⧸ Jsub)) := by
    rw [hK_fin]
    exact Submodule.mem_map_of_mem hy_in
  rw [Submodule.mem_span_finset] at hq_mem
  obtain ⟨c_K, _, hc_sum⟩ := hq_mem
  let y' : T := ∑ q : K_fin, algebraMap F T (c_K q.1) * y_K q
  have hy'_mem : y' ∈ Ideal.span (U_gens : Set T) :=
    Ideal.sum_mem _ fun q _ ↦ Ideal.mul_mem_left _ _ (Ideal.subset_span (Finset.mem_coe.mpr
      (Finset.mem_image_of_mem y_K (Finset.mem_univ q))))
  have hdiff_J : ((y - y' : T) : S) ∈ J := by
    have hq_y' : Jsub.mkQ ⟨(y' : S), Ideal.subset_span ⟨y', Ideal.span_le.mpr hU_gens_sub hy'_mem,
        rfl⟩⟩ = ∑ q : K_fin, c_K q.1 • q.1 := by
      have hy'_sum : (⟨(y' : S), Ideal.subset_span ⟨y', Ideal.span_le.mpr hU_gens_sub hy'_mem,
          rfl⟩⟩ : IL) = ∑ q : K_fin, c_K q.1 •
            (⟨(y_K q : S), Ideal.subset_span ⟨y_K q, hy_K_mem q, rfl⟩⟩ : IL) := by
        ext
        simp [y', Algebra.smul_def]
      rw [hy'_sum, map_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [map_smul, hy_K_eq q]
    let x_y : IL := ⟨(y : S), Ideal.subset_span ⟨y, hy, rfl⟩⟩
    let x_y' : IL := ⟨(y' : S), Ideal.subset_span ⟨y', Ideal.span_le.mpr hU_gens_sub hy'_mem, rfl⟩⟩
    have hker_sub : x_y - x_y' ∈ Jsub := by
      have hq0 : Jsub.mkQ (x_y - x_y') = 0 := by
        rw [map_sub, hq_y']
        have hc_sum' : ∑ q : K_fin, c_K q.1 • q.1 = Jsub.mkQ x_y := by
          rw [Finset.sum_coe_sort K_fin (fun q ↦ c_K q • q)]
          exact hc_sum
        rw [hc_sum', sub_self]
      have hmem_ker : x_y - x_y' ∈ LinearMap.ker Jsub.mkQ := LinearMap.mem_ker.mpr hq0
      rwa [Submodule.ker_mkQ] at hmem_ker
    exact hker_sub
  have hdiff_mem : y - y' ∈ Ideal.span (J_gens : Set T) := hJ_pull (y - y') hdiff_J
  have hle1 : Ideal.span (J_gens : Set T) ≤ Ideal.span ((J_gens ∪ U_gens : Finset T) : Set T) :=
    Ideal.span_mono (Finset.coe_subset.mpr Finset.subset_union_left)
  have hle2 : Ideal.span (U_gens : Set T) ≤ Ideal.span ((J_gens ∪ U_gens : Finset T) : Set T) :=
    Ideal.span_mono (Finset.coe_subset.mpr Finset.subset_union_right)
  have hsum_mem : (y - y') + y' ∈ Ideal.span ((J_gens ∪ U_gens : Finset T) : Set T) :=
    Ideal.add_mem _ (hle1 hdiff_mem) (hle2 hy'_mem)
  simpa only [sub_add_cancel] using hsum_mem

/-! ### 4. Module-finite presentation lifting and extended Lewin theorem (Theorem 2.2) -/

/-- **Module-finite lifting of associative finite presentation**: if $T \subseteq S$ is a left
Noetherian, associatively finitely presented $F$-subalgebra and $S$ is finitely generated as a left
$T$-module, then $S$ is associatively finitely presented over $F$. -/
theorem isAssocFinitelyPresented_of_module_finite_subalgebra {F S : Type*} [Field F] [Ring S]
    [Algebra F S] (T : Subalgebra F S) [IsNoetherianRing T]
    (hTfp : Algebra.IsAssocFinitelyPresented F T) [Module.Finite T S] :
    Algebra.IsAssocFinitelyPresented F S := by
  classical
  rcases hTfp with ⟨n, φT, sT, hφT_surj, hφT_ker⟩
  obtain ⟨p, e, he⟩ := Module.Finite.exists_fin (R := T) (M := S)
  have hspan_mul : ∀ i j : Fin p, ∃ q : Fin p → FreeAlgebra F (Fin n),
      e i * e j = ∑ k, (φT (q k) : S) * e k := fun i j ↦ by
    have hmem : e i * e j ∈ Submodule.span T (Set.range e) := he ▸ Submodule.mem_top
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun T).mp hmem
    choose q hq using fun k : Fin p ↦ hφT_surj (c k)
    refine ⟨q, ?_⟩
    rw [← hc]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hq k]
    rfl
  choose q_mul hq_mul using hspan_mul
  have hspan_comm : ∀ (i : Fin p) (r : Fin n), ∃ q : Fin p → FreeAlgebra F (Fin n),
      e i * (φT (FreeAlgebra.ι F r) : S) = ∑ k, (φT (q k) : S) * e k := fun i r ↦ by
    have hmem : e i * (φT (FreeAlgebra.ι F r) : S) ∈ Submodule.span T (Set.range e) :=
      he ▸ Submodule.mem_top
    obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun T).mp hmem
    choose q hq using fun k : Fin p ↦ hφT_surj (d k)
    refine ⟨q, ?_⟩
    rw [← hd]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hq k]
    rfl
  choose q_comm hq_comm using hspan_comm
  have hspan_one : ∃ q : Fin p → FreeAlgebra F (Fin n),
      (1 : S) = ∑ k, (φT (q k) : S) * e k := by
    have hmem : (1 : S) ∈ Submodule.span T (Set.range e) := he ▸ Submodule.mem_top
    obtain ⟨v, hv⟩ := (Submodule.mem_span_range_iff_exists_fun T).mp hmem
    choose q hq using fun k : Fin p ↦ hφT_surj (v k)
    refine ⟨q, ?_⟩
    rw [← hv]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hq k]
    rfl
  obtain ⟨q_one, hq_one⟩ := hspan_one
  let ιX : Fin n → FreeAlgebra F (Fin (n + p)) :=
    fun r ↦ FreeAlgebra.ι F (finSumFinEquiv (Sum.inl r))
  let ιY : Fin p → FreeAlgebra F (Fin (n + p)) :=
    fun i ↦ FreeAlgebra.ι F (finSumFinEquiv (Sum.inr i))
  let embedX : FreeAlgebra F (Fin n) →ₐ[F] FreeAlgebra F (Fin (n + p)) := FreeAlgebra.lift F ιX
  let relT : Finset (FreeAlgebra F (Fin (n + p))) := sT.image embedX
  let relMul : Finset (FreeAlgebra F (Fin (n + p))) :=
    (Finset.univ : Finset (Fin p × Fin p)).image fun q ↦
      ιY q.1 * ιY q.2 - ∑ k : Fin p, embedX (q_mul q.1 q.2 k) * ιY k
  let relComm : Finset (FreeAlgebra F (Fin (n + p))) :=
    (Finset.univ : Finset (Fin p × Fin n)).image fun q ↦
      ιY q.1 * ιX q.2 - ∑ k : Fin p, embedX (q_comm q.1 q.2 k) * ιY k
  let relOne : Finset (FreeAlgebra F (Fin (n + p))) :=
    {1 - ∑ k : Fin p, embedX (q_one k) * ιY k}
  let rels : Finset (FreeAlgebra F (Fin (n + p))) := relT ∪ relMul ∪ relComm ∪ relOne
  let J : TwoSidedIdeal (FreeAlgebra F (Fin (n + p))) := TwoSidedIdeal.span (rels : Set _)
  let T' := FreeAlgebra F (Fin (n + p)) ⧸ J.asIdeal
  let π' : FreeAlgebra F (Fin (n + p)) →ₐ[F] T' := Ideal.Quotient.mkₐ F J.asIdeal
  have hT'_fp : Algebra.IsAssocFinitelyPresented F T' :=
    Algebra.isAssocFinitelyPresented_quotient_span rels
  let g_free : Fin (n + p) → S :=
    Sum.elim (fun r ↦ (φT (FreeAlgebra.ι F r) : S)) e ∘ finSumFinEquiv.symm
  let ψ_free : FreeAlgebra F (Fin (n + p)) →ₐ[F] S := FreeAlgebra.lift F g_free
  have hψ_embedX : ∀ u : FreeAlgebra F (Fin n), ψ_free (embedX u) = (φT u : S) := by
    have hcomp : ψ_free.comp embedX = T.val.comp φT := by
      refine FreeAlgebra.hom_ext (funext fun r ↦ ?_)
      simp [ψ_free, embedX, ιX, g_free]
    exact fun u ↦ AlgHom.congr_fun hcomp u
  have hψ_ιX : ∀ r : Fin n, ψ_free (ιX r) = (φT (FreeAlgebra.ι F r) : S) := fun r ↦ by
    simp [ψ_free, ιX, g_free]
  have hψ_ιY : ∀ i : Fin p, ψ_free (ιY i) = e i := fun i ↦ by
    simp [ψ_free, ιY, g_free]
  have hJ_ker : J ≤ TwoSidedIdeal.ker ψ_free := by
    rw [TwoSidedIdeal.span_le]
    intro z hz
    rw [Finset.mem_coe] at hz
    simp only [rels, Finset.mem_union] at hz
    rw [SetLike.mem_coe, TwoSidedIdeal.mem_ker]
    rcases hz with ((hz | hz) | hz) | hz
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
      have hwker : w ∈ TwoSidedIdeal.ker φT := by
        rw [hφT_ker]
        exact TwoSidedIdeal.subset_span (Finset.mem_coe.mpr hw)
      rw [hψ_embedX, (TwoSidedIdeal.mem_ker φT).mp hwker, Subalgebra.coe_zero]
    · obtain ⟨⟨i, j⟩, _, rfl⟩ := Finset.mem_image.mp hz
      simp only [map_sub, map_mul, map_sum, hψ_ιY, hψ_embedX, hq_mul i j, sub_self]
    · obtain ⟨⟨i, r⟩, _, rfl⟩ := Finset.mem_image.mp hz
      simp only [map_sub, map_mul, map_sum, hψ_ιY, hψ_ιX, hψ_embedX, hq_comm i r, sub_self]
    · rw [Finset.mem_singleton] at hz
      subst hz
      simp only [map_sub, map_one, map_sum, map_mul, hψ_embedX, hψ_ιY, hq_one, sub_self]
  let ψ : T' →ₐ[F] S :=
    Ideal.Quotient.liftₐ J.asIdeal ψ_free fun a ha ↦
      (TwoSidedIdeal.mem_ker ψ_free).mp (hJ_ker (TwoSidedIdeal.mem_asIdeal.mp ha))
  have hψ_surj : Function.Surjective ψ := by
    intro s
    have hs : s ∈ Submodule.span T (Set.range e) := he ▸ Submodule.mem_top
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun T).mp hs
    choose a ha using fun k : Fin p ↦ hφT_surj (c k)
    refine ⟨π' (∑ k : Fin p, embedX (a k) * ιY k), ?_⟩
    change ψ_free (∑ k : Fin p, embedX (a k) * ιY k) = s
    simp only [map_sum, map_mul, hψ_embedX, hψ_ιY, ← hc]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [ha k]
    rfl
  have hker_sub : RingHom.ker φT ≤ RingHom.ker (π'.comp embedX) := by
    intro w hw
    rw [RingHom.mem_ker] at hw ⊢
    change π' (embedX w) = 0
    have hw_ker : w ∈ TwoSidedIdeal.ker φT := (TwoSidedIdeal.mem_ker φT).mpr hw
    rw [hφT_ker] at hw_ker
    have hemb : embedX w ∈ J := by
      refine TwoSidedIdeal.span_induction (s := (sT : Set (FreeAlgebra F (Fin n))))
        (p := fun w _ ↦ embedX w ∈ J) ?_ ?_ ?_ ?_ ?_ ?_ hw_ker
      · intro z hz
        exact TwoSidedIdeal.subset_span (Finset.mem_coe.mpr (Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_image_of_mem embedX (Finset.mem_coe.mp hz))))))
      · rw [map_zero]; exact J.zero_mem
      · intro x y _ _ ihx ihy; rw [map_add]; exact J.add_mem ihx ihy
      · intro x _ ihx; rw [map_neg]; exact J.neg_mem ihx
      · intro a x _ ihx; rw [map_mul]; exact J.mul_mem_left _ _ ihx
      · intro b x _ ihx; rw [map_mul]; exact J.mul_mem_right _ _ ihx
    rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem, TwoSidedIdeal.mem_asIdeal]
    exact hemb
  let α_quot : (FreeAlgebra F (Fin n) ⧸ RingHom.ker φT) →ₐ[F] T' :=
    Ideal.Quotient.liftₐ (RingHom.ker φT) (π'.comp embedX)
      (fun a ha ↦ hker_sub ha)
  let α : T →ₐ[F] T' := α_quot.comp (Ideal.quotientKerAlgEquivOfSurjective hφT_surj).symm.toAlgHom
  have hα_φT : ∀ u : FreeAlgebra F (Fin n), α (φT u) = π' (embedX u) := fun u ↦ by
    simp only [α, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
      Ideal.quotientKerAlgEquivOfSurjective_symm_apply]
    rfl
  let : Module T T' := α.toRingHom.toModule
  let : IsScalarTower T T' T' := ⟨fun t x y ↦ mul_assoc (α t) x y⟩
  have hL_top : (⊤ : Submodule T T') = Submodule.span T (Set.range fun i : Fin p ↦ π' (ιY i)) := by
    let L : Submodule T T' := Submodule.span T (Set.range fun i : Fin p ↦ π' (ιY i))
    have h_one : (1 : T') ∈ L := by
      have hrel1 : 1 - ∑ k : Fin p, embedX (q_one k) * ιY k ∈ J :=
        TwoSidedIdeal.subset_span (Finset.mem_coe.mpr (Finset.mem_union_right _
          (Finset.mem_singleton_self _)))
      have hπ1 : π' (1 - ∑ k : Fin p, embedX (q_one k) * ιY k) = 0 :=
        (Ideal.Quotient.eq_zero_iff_mem).mpr (TwoSidedIdeal.mem_asIdeal.mpr hrel1)
      have h1_eq : (1 : T') = ∑ k : Fin p, (φT (q_one k)) • π' (ιY k) := by
        rw [map_sub, map_one, map_sum, sub_eq_zero] at hπ1
        rw [hπ1]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [map_mul]
        change π' (embedX (q_one k)) * π' (ιY k) = α (φT (q_one k)) * π' (ιY k)
        rw [hα_φT]
      rw [h1_eq]
      exact L.sum_mem fun k _ ↦ L.smul_mem _ (Submodule.subset_span ⟨k, rfl⟩)
    have hmul_ιX : ∀ (r : Fin n) {y : T'}, y ∈ L → y * π' (ιX r) ∈ L := by
      intro r y hy
      refine Submodule.span_induction (R := T) (M := T') ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨i, rfl⟩
        have hrel : ιY i * ιX r - ∑ k : Fin p, embedX (q_comm i r k) * ιY k ∈ J :=
          TwoSidedIdeal.subset_span (Finset.mem_coe.mpr (Finset.mem_union_left _
            (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ (i, r))))))
        have hπr : π' (ιY i * ιX r - ∑ k : Fin p, embedX (q_comm i r k) * ιY k) = 0 :=
          (Ideal.Quotient.eq_zero_iff_mem).mpr (TwoSidedIdeal.mem_asIdeal.mpr hrel)
        have heq : π' (ιY i) * π' (ιX r) = ∑ k : Fin p, (φT (q_comm i r k)) • π' (ιY k) := by
          rw [map_sub, map_mul, map_sum, sub_eq_zero] at hπr
          rw [hπr]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [map_mul]
          change π' (embedX (q_comm i r k)) * π' (ιY k) = α (φT (q_comm i r k)) * π' (ιY k)
          rw [hα_φT]
        rw [heq]
        exact L.sum_mem fun k _ ↦ L.smul_mem _ (Submodule.subset_span ⟨k, rfl⟩)
      · rw [zero_mul]; exact L.zero_mem
      · intro a b _ _ ha hb; rw [add_mul]; exact L.add_mem ha hb
      · intro t a _ ha
        have hsmul : (t • a) * π' (ιX r) = t • (a * π' (ιX r)) := smul_mul_assoc t a _
        rw [hsmul]
        exact L.smul_mem t ha
    have hmul_ιY : ∀ (j : Fin p) {y : T'}, y ∈ L → y * π' (ιY j) ∈ L := by
      intro j y hy
      refine Submodule.span_induction (R := T) (M := T') ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨i, rfl⟩
        have hrel : ιY i * ιY j - ∑ k : Fin p, embedX (q_mul i j k) * ιY k ∈ J :=
          TwoSidedIdeal.subset_span (Finset.mem_coe.mpr (Finset.mem_union_left _
            (Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_image_of_mem _ (Finset.mem_univ (i, j)))))))
        have hπr : π' (ιY i * ιY j - ∑ k : Fin p, embedX (q_mul i j k) * ιY k) = 0 :=
          (Ideal.Quotient.eq_zero_iff_mem).mpr (TwoSidedIdeal.mem_asIdeal.mpr hrel)
        have heq : π' (ιY i) * π' (ιY j) = ∑ k : Fin p, (φT (q_mul i j k)) • π' (ιY k) := by
          rw [map_sub, map_mul, map_sum, sub_eq_zero] at hπr
          rw [hπr]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [map_mul]
          change π' (embedX (q_mul i j k)) * π' (ιY k) = α (φT (q_mul i j k)) * π' (ιY k)
          rw [hα_φT]
        rw [heq]
        exact L.sum_mem fun k _ ↦ L.smul_mem _ (Submodule.subset_span ⟨k, rfl⟩)
      · rw [zero_mul]; exact L.zero_mem
      · intro a b _ _ ha hb; rw [add_mul]; exact L.add_mem ha hb
      · intro t a _ ha
        have hsmul : (t • a) * π' (ιY j) = t • (a * π' (ιY j)) := smul_mul_assoc t a _
        rw [hsmul]
        exact L.smul_mem t ha
    have hmul_all : ∀ u : FreeAlgebra F (Fin (n + p)), ∀ y ∈ L, y * π' u ∈ L := by
      intro u
      induction u using FreeAlgebra.induction with
      | grade0 c =>
        intro y hy
        rw [AlgHom.commutes]
        have heq : y * algebraMap F T' c = (algebraMap F T c) • y := by
          change y * algebraMap F T' c = α (algebraMap F T c) * y
          rw [AlgHom.commutes, Algebra.commutes]
        rw [heq]
        exact L.smul_mem _ hy
      | grade1 idx =>
        intro y hy
        have hidx : idx = finSumFinEquiv (finSumFinEquiv.symm idx) :=
          (finSumFinEquiv.apply_symm_apply idx).symm
        rw [hidx]
        cases finSumFinEquiv.symm idx with
        | inl r => exact hmul_ιX r hy
        | inr j => exact hmul_ιY j hy
      | mul u₁ u₂ ih₁ ih₂ =>
        intro y hy
        rw [map_mul, ← mul_assoc]
        exact ih₂ _ (ih₁ y hy)
      | add u₁ u₂ ih₁ ih₂ =>
        intro y hy
        rw [map_add, mul_add]
        exact L.add_mem (ih₁ y hy) (ih₂ y hy)
    refine (eq_top_iff.mpr fun z _ ↦ ?_).symm
    obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective z
    have hmul1 : (1 : T') * π' u ∈ L := hmul_all u 1 h_one
    rwa [one_mul] at hmul1
  have _ : Module.Finite T T' := Module.finite_def.mpr
    ⟨Finset.univ.image fun i : Fin p ↦ π' (ιY i), by
      simpa only [Finset.coe_image, Finset.coe_univ, Set.image_univ] using hL_top.symm⟩
  have _ : IsNoetherianRing T' := IsNoetherianRing.of_finite T T'
  exact hT'_fp.of_surjective_of_isNoetherianRing hψ_surj

/-- The connected core subalgebra $F + \bigoplus_{n \ge 1} \mathcal{S}_n$ of an
$\mathbb{N}$-graded $F$-algebra $S$, consisting of elements whose degree-`0` homogeneous component
lies in the scalar subalgebra `⊥ : Subalgebra F S`. -/
def connectedCore (F : Type*) {S : Type*} [Field F] [Ring S] [Algebra F S]
    (𝒮 : ℕ → Submodule F S) [GradedAlgebra 𝒮] : Subalgebra F S where
  carrier := {x : S | (decompose 𝒮 x 0 : S) ∈ (⊥ : Subalgebra F S)}
  zero_mem' := by simp
  one_mem' := by
    change GradedRing.projZeroRingHom 𝒮 1 ∈ (⊥ : Subalgebra F S)
    rw [map_one]
    exact one_mem _
  add_mem' {x y} hx hy := by
    change GradedRing.projZeroRingHom 𝒮 (x + y) ∈ (⊥ : Subalgebra F S)
    rw [map_add]
    exact add_mem hx hy
  mul_mem' {x y} hx hy := by
    change GradedRing.projZeroRingHom 𝒮 (x * y) ∈ (⊥ : Subalgebra F S)
    rw [map_mul]
    exact mul_mem hx hy
  algebraMap_mem' r := by
    have h0 : algebraMap F S r ∈ 𝒮 0 := by
      rw [Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ r SetLike.GradedOne.one_mem
    change (decompose 𝒮 (algebraMap F S r) 0 : S) ∈ (⊥ : Subalgebra F S)
    rw [decompose_of_mem_same 𝒮 h0]
    exact algebraMap_mem _ r

/-- Definitional expansion of `connectedCore F 𝒮`. -/
theorem connectedCore_def (F : Type*) {S : Type*} [Field F] [Ring S] [Algebra F S]
    (𝒮 : ℕ → Submodule F S) [GradedAlgebra 𝒮] :
    (connectedCore F 𝒮 : Set S) =
      {x : S | (decompose 𝒮 x 0 : S) ∈ (⊥ : Subalgebra F S)} := by
  unfold connectedCore
  rfl

/-- An element $x \in S$ belongs to `connectedCore F 𝒮` if and only if its degree-`0` component
is a scalar multiple of $1$. -/
@[simp, grind =]
theorem mem_connectedCore_iff {F S : Type*} [Field F] [Ring S] [Algebra F S]
    {𝒮 : ℕ → Submodule F S} [GradedAlgebra 𝒮] {x : S} :
    x ∈ connectedCore F 𝒮 ↔ ∃ c : F, algebraMap F S c = (decompose 𝒮 x 0 : S) := by
  rw [← SetLike.mem_coe, connectedCore_def]
  exact Algebra.mem_bot

/-- `connectedCore F 𝒮` is a homogeneous subalgebra of $S$ with respect to `𝒮`. -/
theorem isHomogeneous_connectedCore (F : Type*) {S : Type*} [Field F] [Ring S] [Algebra F S]
    (𝒮 : ℕ → Submodule F S) [GradedAlgebra 𝒮] :
    SetLike.IsHomogeneous 𝒮 (connectedCore F 𝒮) := by
  intro n x hx
  rw [← SetLike.mem_coe, connectedCore_def] at hx ⊢
  by_cases hn : n = 0
  · subst hn
    simpa [decompose_of_mem_same 𝒮 (decompose 𝒮 x 0).2] using hx
  · have h0 : (decompose 𝒮 (decompose 𝒮 x n : S) 0 : S) = 0 :=
      decompose_of_mem_ne 𝒮 (decompose 𝒮 x n).2 hn
    change (decompose 𝒮 (decompose 𝒮 x n : S) 0 : S) ∈ (⊥ : Subalgebra F S)
    rw [h0]
    exact zero_mem _

/-- When $\mathcal{S}_0$ is finite-dimensional over $F$, the quotient
$S / \mathrm{connectedCore}(F, \mathcal{S})$ is finite-dimensional over $F$. -/
theorem finiteDimensional_quotient_connectedCore {F S : Type*} [Field F] [Ring S] [Algebra F S]
    (𝒮 : ℕ → Submodule F S) [GradedAlgebra 𝒮] (hfin0 : FiniteDimensional F (𝒮 0)) :
    FiniteDimensional F (S ⧸ Subalgebra.toSubmodule (connectedCore F 𝒮)) := by
  let qmap : 𝒮 0 →ₗ[F] (S ⧸ Subalgebra.toSubmodule (connectedCore F 𝒮)) :=
    (Subalgebra.toSubmodule (connectedCore F 𝒮)).mkQ.comp (𝒮 0).subtype
  have hsurj : Function.Surjective qmap := fun q ↦ by
    obtain ⟨s, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    refine ⟨decompose 𝒮 s 0, ?_⟩
    change (Subalgebra.toSubmodule (connectedCore F 𝒮)).mkQ (decompose 𝒮 s 0 : S) =
      (Subalgebra.toSubmodule (connectedCore F 𝒮)).mkQ s
    symm
    rw [← sub_eq_zero, ← map_sub]
    change (Subalgebra.toSubmodule (connectedCore F 𝒮)).mkQ (s - (decompose 𝒮 s 0 : S)) = 0
    rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
    change s - (decompose 𝒮 s 0 : S) ∈ connectedCore F 𝒮
    rw [← SetLike.mem_coe, connectedCore_def]
    change GradedRing.projZeroRingHom 𝒮 (s - (decompose 𝒮 s 0 : S)) ∈ (⊥ : Subalgebra F S)
    rw [map_sub]
    have h0 : GradedRing.projZeroRingHom 𝒮 (decompose 𝒮 s 0 : S) =
        GradedRing.projZeroRingHom 𝒮 s := by
      change (decompose 𝒮 (decompose 𝒮 s 0 : S) 0 : S) = (decompose 𝒮 s 0 : S)
      exact decompose_of_mem_same 𝒮 (decompose 𝒮 s 0).2
    rw [h0, sub_self]
    exact zero_mem _
  exact FiniteDimensional.of_surjective qmap hsurj

/-- When $\mathcal{S}_0$ is finite-dimensional over $F$, $S$ is finitely generated as a left
module over `connectedCore F 𝒮`. -/
theorem moduleFinite_of_connectedCore {F S : Type*} [Field F] [Ring S] [Algebra F S]
    (𝒮 : ℕ → Submodule F S) [GradedAlgebra 𝒮] (hfin0 : FiniteDimensional F (𝒮 0)) :
    Module.Finite (connectedCore F 𝒮) S := by
  classical
  have _ : FiniteDimensional F (𝒮 0) := hfin0
  obtain ⟨k, v, hv⟩ := Module.Finite.exists_fin (R := F) (M := 𝒮 0)
  let gen : Fin (1 + k) → S := Sum.elim (fun _ : Fin 1 ↦ (1 : S)) (fun i ↦ (v i : S)) ∘
    finSumFinEquiv.symm
  have hspan : Submodule.span (connectedCore F 𝒮) (Set.range gen) = ⊤ := by
    rw [eq_top_iff]
    intro s _
    have h0 : (decompose 𝒮 s 0 : 𝒮 0) ∈ Submodule.span F (Set.range v) := hv ▸ Submodule.mem_top
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp h0
    have hs_core : s - (decompose 𝒮 s 0 : S) ∈ connectedCore F 𝒮 := by
      rw [← SetLike.mem_coe, connectedCore_def]
      change GradedRing.projZeroRingHom 𝒮 (s - (decompose 𝒮 s 0 : S)) ∈ (⊥ : Subalgebra F S)
      rw [map_sub]
      have hidem : GradedRing.projZeroRingHom 𝒮 (decompose 𝒮 s 0 : S) =
          GradedRing.projZeroRingHom 𝒮 s := by
        change (decompose 𝒮 (decompose 𝒮 s 0 : S) 0 : S) = (decompose 𝒮 s 0 : S)
        exact decompose_of_mem_same 𝒮 (decompose 𝒮 s 0).2
      rw [hidem, sub_self]
      exact zero_mem _
    let t : connectedCore F 𝒮 := ⟨s - (decompose 𝒮 s 0 : S), hs_core⟩
    have hs_eq : s = t • gen (finSumFinEquiv (Sum.inl 0)) +
        ∑ i : Fin k, (algebraMap F (connectedCore F 𝒮) (c i)) •
          gen (finSumFinEquiv (Sum.inr i)) := by
      have hgen0 : gen (finSumFinEquiv (Sum.inl 0)) = 1 := by simp [gen]
      have hgeni : ∀ i : Fin k, gen (finSumFinEquiv (Sum.inr i)) = (v i : S) :=
        fun i ↦ by simp [gen]
      rw [hgen0]
      change s = (t : S) * 1 + ∑ i : Fin k, (algebraMap F (connectedCore F 𝒮) (c i)) •
        gen (finSumFinEquiv (Sum.inr i))
      rw [mul_one]
      have hsum_v : ∑ i : Fin k, (algebraMap F (connectedCore F 𝒮) (c i)) •
            gen (finSumFinEquiv (Sum.inr i)) = (decompose 𝒮 s 0 : S) := by
        have hcoe : (decompose 𝒮 s 0 : S) = ∑ i : Fin k, c i • (v i : S) := by
          have := congrArg Subtype.val hc
          simpa using this.symm
        rw [hcoe]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hgeni i, Algebra.smul_def]
        rfl
      rw [hsum_v]
      exact (sub_add_cancel s (decompose 𝒮 s 0 : S)).symm
    rw [hs_eq]
    refine Submodule.add_mem _ (Submodule.smul_mem _ t (Submodule.subset_span ⟨_, rfl⟩))
      (Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
  exact Module.finite_def.mpr ⟨Finset.univ.image gen, by simpa using hspan⟩

/-- **Extended Lewin's theorem**: every $\mathbb{N}$-graded left Noetherian $F$-algebra with
finite-dimensional homogeneous components is associatively finitely presented over $F$. -/
theorem isAssocFinitelyPresented_of_graded_isNoetherianRing {F S : Type*} [Field F] [Ring S]
    [Algebra F S] (𝒮 : ℕ → Submodule F S) [GradedAlgebra 𝒮]
    (hfin : ∀ n : ℕ, FiniteDimensional F (𝒮 n)) [IsNoetherianRing S] :
    Algebra.IsAssocFinitelyPresented F S := by
  let T : Subalgebra F S := connectedCore F 𝒮
  have hT_hom : SetLike.IsHomogeneous 𝒮 T := isHomogeneous_connectedCore F 𝒮
  let : GradedAlgebra (T.grading 𝒮) := Subalgebra.gradedAlgebra hT_hom
  have _ : FiniteDimensional F (S ⧸ Subalgebra.toSubmodule T) :=
    finiteDimensional_quotient_connectedCore 𝒮 (hfin 0)
  have _ : IsNoetherianRing T := isNoetherianRing_of_finiteDimensional_quotient T inferInstance
  have hT_fin : ∀ n : ℕ, FiniteDimensional F (T.grading 𝒮 n) := fun n ↦ by
    have _ : FiniteDimensional F (𝒮 n) := hfin n
    let emb : T.grading 𝒮 n →ₗ[F] 𝒮 n :=
      { toFun := fun x ↦ ⟨(x.1 : S), (Subalgebra.mem_grading_iff T 𝒮).mp x.2⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    refine FiniteDimensional.of_injective emb fun x y h ↦ ?_
    have hval1 : (emb x : S) = (emb y : S) := congrArg Subtype.val h
    exact Subtype.ext (Subtype.ext hval1)
  have _ : Algebra.FiniteType F T := finiteType_of_graded_isNoetherianRing (T.grading 𝒮) hT_fin
  have hT_conn : ∀ x ∈ T.grading 𝒮 0, x ∈ (⊥ : Subalgebra F T) := fun x hx ↦ by
    have hx_core : (x : S) ∈ connectedCore F 𝒮 := x.2
    obtain ⟨c, hc⟩ := mem_connectedCore_iff.mp hx_core
    have h0 : (decompose 𝒮 (x : S) 0 : S) = (x : S) :=
      decompose_of_mem_same 𝒮 ((Subalgebra.mem_grading_iff T 𝒮).mp hx)
    rw [h0] at hc
    exact Algebra.mem_bot.mpr ⟨c, Subtype.val_injective (by simpa using hc)⟩
  have hT_fp : Algebra.IsAssocFinitelyPresented F T :=
    isAssocFinitelyPresented_of_connected_graded (T.grading 𝒮) hT_conn inferInstance
  have _ : Module.Finite T S := moduleFinite_of_connectedCore 𝒮 (hfin 0)
  exact isAssocFinitelyPresented_of_module_finite_subalgebra T hT_fp

end Papers.arxiv_2211_00935

end
