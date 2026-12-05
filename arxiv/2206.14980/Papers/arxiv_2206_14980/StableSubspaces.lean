module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolay Kolomeec, Denis Bykov, "On the
   image of an affine subspace under the inverse function within a finite field",
   arXiv:2206.14980 (v1), https://arxiv.org/abs/2206.14980. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.Finite.SubfieldLattice
public import Papers.arxiv_2206_14980.Defs

import PaperLib.Algebra.DivisionRing.HuaIdentity
import Mathlib.Algebra.Group.Pointwise.Set.Card
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.LinearCombination

/-!
# Affine Subspaces Mapped to Affine Subspaces Under Finite Field Inversion

This module formalizes Section 2 of Nikolay Kolomeec and Denis Bykov,
*On the image of an affine subspace under the inverse function within a finite field*
(`arXiv:2206.14980v1`) on canonical `Submodule (ZMod p) F`, `AffineSubspace (ZMod p) F`,
`IntermediateField.frobeniusPow`, and `DivisionRing.hua_identity` (see
`Papers.arxiv_2206_14980.ApnFlats` for Remark 1 and the Section 1 APN–$2$-flat results):

1. **Vanishing of element sums over linear and affine subspaces of cardinality $> 2$**:
   every finite `W : Submodule (ZMod p) F` with $|W| > 2$ satisfies
   $\sum_{x \in W} x = 0$ (`lemma_linersum0`), and every `U : AffineSubspace (ZMod p) F` with
   $|U| > 2$ satisfies $\sum_{y \in U} y = 0$ (`sum_affineSubspace_eq_zero`).
2. **Reduction from affine to linear subspaces**:
   if $U$ is an `AffineSubspace (ZMod p) F` with $|U| > 2$ such that $\sigma(U)$ is also an
   affine subspace carrier, then $\sum_{s \in U.\mathrm{direction}} \sigma(x + s) = 0$ for all
   $x \in U$ (`eq_solutionsFromU`), the auxiliary polynomial
   $h(Y) = \sum_{s \in L} \prod_{t \in L \setminus \{s\}} (Y + t)$ (`noaffinePoly`) has degree
   $< |L|$ and constant term $h(0) \neq 0$, and root counting forces $0 \in U$, so $U$ is a
   `Submodule (ZMod p) F` (`th_noaffine`).
3. **Hua's identity and quadratic-inverse closure**:
   from `DivisionRing.hua_identity`, whenever $W$ and $\sigma(W)$ are `Submodule (ZMod p) F`
   carriers, $a^2 \sigma(b) \in W$ for all $a, b \in W$ (`lemma_a2b`).
4. **Complete classification of affine subspaces mapped to affine subspaces by $\sigma$**:
   for any `U : AffineSubspace (ZMod p) F` of a finite field $F$ with $|U| > 2$, $\sigma(U)$ is
   an affine subspace carrier iff $(U : \mathrm{Set}\ F) = q \cdot \mathbb{F}_{p^k}$ for some
   $k \mid [F : \mathbb{F}_p]$ and $q \in F^\times$ (`th_stableSubspaces`,
   `th_stableSubspaces_subfield`, `th_stableSubspaces_galoisField`).

## Main declarations

* `Papers.arxiv_2206_14980.lemma_linersum0`,
  `Papers.arxiv_2206_14980.sum_affineSubspace_eq_zero`: vanishing of sums over linear and
  affine subspaces of cardinality $> 2$.
* `Papers.arxiv_2206_14980.eq_solutionsFromU`, `Papers.arxiv_2206_14980.noaffinePoly`,
  `Papers.arxiv_2206_14980.th_noaffine`: affine-to-linear reduction for $|U| > 2$.
* `Papers.arxiv_2206_14980.lemma_a2b`, `Papers.arxiv_2206_14980.th_stableSubspaces`,
  `Papers.arxiv_2206_14980.th_stableSubspaces_subfield`,
  `Papers.arxiv_2206_14980.th_stableSubspaces_galoisField`: classification of stable affine
  subspaces under $\sigma$.

## Source correspondence

* `main.tex` (`arXiv:2206.14980v1`, Section 2, lines 173–264):
  * Lemma 1 (`\label{lemma:linersum0}`, lines 177–191): `sum_submodule_coe_eq_zero`,
    `lemma_linersum0`, `sum_addSubgroup_eq_zero`, `sum_affineSubspace_eq_zero`
  * Equation (1) (`\label{eq:solutionsFromU}`, line 205) and Theorem 1 (`\label{th:noaffine}`,
    lines 194–222): `eq_solutionsFromU`, `noaffinePoly`, `natDegree_noaffinePoly_lt`,
    `eval_zero_noaffinePoly`, `eval_noaffinePoly_eq_zero_of_mem`,
    `zero_mem_of_affine_image_sigmaInv`, `th_noaffine`
  * Lemma 2 (`\label{lemma:a2b}`, lines 225–244): `lemma_a2b`
  * Theorem 2 (`\label{th:stableSubspaces}`, lines 247–264): `th_stableSubspaces`,
    `th_stableSubspaces_subfield`, `th_stableSubspaces_galoisField`

## Formalization Notes

None in this module; see `README.md#formalization-notes` for paper-wide notes.
-/

public section

open Polynomial
open scoped Pointwise

namespace Papers.arxiv_2206_14980

/-! ### 1. Vanishing of Element Sums Over Linear and Affine Subspaces -/

section LinearSumZero

variable {p : ℕ} [Fact p.Prime] {F : Type*} [Field F] [Algebra (ZMod p) F]

private lemma natCast_eq_zero_of_one_lt_natCard_submodule [Finite F]
    (V : Submodule (ZMod p) F) (hcard : 1 < Nat.card V) :
    ((Nat.card V : ℕ) : F) = 0 := by
  have hpow : Nat.card V = p ^ Module.finrank (ZMod p) V := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod p) (V := V), Nat.card_zmod]
  have hpos : 0 < Module.finrank (ZMod p) V := by
    by_contra h0
    have hzero : Module.finrank (ZMod p) V = 0 := Nat.eq_zero_of_not_pos h0
    rw [hzero, pow_zero] at hpow
    omega
  have hdvd : p ∣ Nat.card V := by
    rw [hpow]
    exact dvd_pow_self p (Nat.ne_of_gt hpos)
  have hmap : ((Nat.card V : ℕ) : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff (Nat.card V) p).mpr hdvd
  have halg : ((Nat.card V : ℕ) : F) =
      algebraMap (ZMod p) F ((Nat.card V : ℕ) : ZMod p) := by
    simp
  rw [halg, hmap, map_zero]

/-- If $W$ is a $(\mathrm{ZMod}\ p)$-submodule of a finite field $F$ with $|W| > 2$, then the sum
of all elements of $W$ vanishes: $\sum_{x \in W} x = 0$. -/
theorem sum_submodule_coe_eq_zero [Fintype F] (W : Submodule (ZMod p) F) [DecidablePred (· ∈ W)]
    (hcard : 2 < Nat.card W) :
    ∑ x : W, (x : F) = 0 := by
  classical
  by_cases hp2 : p = 2
  · have hexists : ∃ a : W, a ≠ 0 := by
      have _ : Nontrivial W := Finite.one_lt_card_iff_nontrivial.mp (by omega)
      exact exists_ne 0
    rcases hexists with ⟨a, ha⟩
    set K : Submodule (ZMod p) W := Submodule.span (ZMod p) {a}
    rcases Submodule.exists_isCompl K with ⟨L', hCompl⟩
    let e : (K × L') ≃ₗ[ZMod p] W := Submodule.prodEquivOfIsCompl K L' hCompl
    have hK_le : Nat.card K ≤ p := by
      have hsurj : Function.Surjective (fun c : ZMod p ↦
          (⟨c • a, Submodule.mem_span_singleton.mpr ⟨c, rfl⟩⟩ : K)) := by
        rintro ⟨x, hx⟩
        rcases Submodule.mem_span_singleton.mp hx with ⟨c, rfl⟩
        exact ⟨c, rfl⟩
      simpa [Nat.card_zmod] using Nat.card_le_card_of_surjective _ hsurj
    have hK_gt : 1 < Nat.card K := by
      have haK : (⟨a, Submodule.mem_span_singleton_self a⟩ : K) ≠ 0 := by
        intro h
        exact ha (Subtype.ext_iff.mp h)
      have _ : Nontrivial K := ⟨⟨⟨a, Submodule.mem_span_singleton_self a⟩, 0, haK⟩⟩
      exact Finite.one_lt_card
    have hmul : Nat.card K * Nat.card L' = Nat.card W := by
      rw [← Nat.card_prod]
      exact Nat.card_congr e.toEquiv
    have hL'_gt : 1 < Nat.card L' := by
      by_contra hle
      have h1 : Nat.card L' ≤ 1 := not_lt.mp hle
      have hW_le : Nat.card W ≤ p := by
        calc
          Nat.card W = Nat.card K * Nat.card L' := hmul.symm
          _ ≤ p * 1 := Nat.mul_le_mul hK_le h1
          _ = p := mul_one p
      omega
    have hK_zero : ((Fintype.card K : ℕ) : F) = 0 := by
      rw [← Nat.card_eq_fintype_card]
      have hmap : Nat.card (K.map W.subtype) = Nat.card K :=
        Nat.card_congr
          (Submodule.equivMapOfInjective W.subtype Subtype.val_injective K).toEquiv.symm
      rw [← hmap]
      exact natCast_eq_zero_of_one_lt_natCard_submodule (K.map W.subtype) (by omega)
    have hL'_zero : ((Fintype.card L' : ℕ) : F) = 0 := by
      rw [← Nat.card_eq_fintype_card]
      have hmap : Nat.card (L'.map W.subtype) = Nat.card L' :=
        Nat.card_congr
          (Submodule.equivMapOfInjective W.subtype Subtype.val_injective L').toEquiv.symm
      rw [← hmap]
      exact natCast_eq_zero_of_one_lt_natCard_submodule (L'.map W.subtype) (by omega)
    rw [← Equiv.sum_comp e.toEquiv (fun x : W ↦ (x : F))]
    have hval : ∀ q : K × L', ((e.toEquiv q : W) : F) = ((q.1 : W) : F) + ((q.2 : W) : F) :=
      fun _ ↦ rfl
    simp_rw [hval, Fintype.sum_prod_type]
    have hinner : ∀ u : K,
        (∑ v : L', (((u : W) : F) + ((v : W) : F))) = ∑ v : L', ((v : W) : F) := by
      intro u
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        hL'_zero, zero_mul, zero_add]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hK_zero, zero_mul]
  · set s : F := ∑ x : W, (x : F)
    have hneg : s = -s := by
      calc
        s = ∑ x : W, ((Equiv.neg W x : W) : F) :=
          (Equiv.sum_comp (Equiv.neg W) (fun x : W ↦ (x : F))).symm
        _ = ∑ x : W, -(x : F) := rfl
        _ = -s := Finset.sum_neg_distrib (f := fun x : W ↦ (x : F))
    have htwo : (2 : F) * s = 0 := by
      calc
        (2 : F) * s = s + s := two_mul s
        _ = s + -s := by nth_rw 2 [hneg]
        _ = 0 := add_neg_cancel s
    have h2ne : (2 : F) ≠ 0 := by
      intro h2
      have h2z : ((2 : ℕ) : ZMod p) = 0 := by
        apply RingHom.injective (algebraMap (ZMod p) F)
        rw [map_natCast, Nat.cast_two, h2, map_zero]
      have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2z
      have hp_ge : 2 ≤ p := (Fact.out : p.Prime).two_le
      have hp_le : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
      omega
    exact (mul_eq_zero.mp htwo).resolve_left h2ne

/-- **Lemma 1**: if $W$ is a $(\mathrm{ZMod}\ p)$-submodule of a
finite field $F$ with $|W| > 2$, then $\sum_{x \in W} x = 0$. -/
theorem lemma_linersum0 [Finite F] (W : Submodule (ZMod p) F) (hcard : 2 < Nat.card W) :
    ∑ x ∈ (Set.toFinite (W : Set F)).toFinset, x = 0 := by
  let _ := Fintype.ofFinite F
  classical
  have hsum : ∑ x ∈ (Set.toFinite (W : Set F)).toFinset, x = ∑ x : W, (x : F) := by
    refine Finset.sum_bij (fun x hx ↦ (⟨x, (Set.Finite.mem_toFinset _).mp hx⟩ : W))
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.ext_iff.mp h)
      (fun ⟨x, hx⟩ _ ↦ ⟨x, (Set.Finite.mem_toFinset _).mpr hx, rfl⟩) (fun _ _ ↦ rfl)
  rw [hsum]
  exact sum_submodule_coe_eq_zero W hcard

/-- If $U$ is an affine $\mathbb{F}_p$-subspace of a finite field $F$ and $|U| > 2$, then
$\sum_{y \in U} y = 0$. -/
theorem sum_affineSubspace_eq_zero [Finite F] (U : AffineSubspace (ZMod p) F)
    (hcard : 2 < Nat.card U) :
    ∑ y ∈ (Set.toFinite (U : Set F)).toFinset, y = 0 := by
  have hne : (U : Set F).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have h0 : Nat.card U = 0 := by
      change Nat.card (U : Set F) = 0
      simp [hempty]
    omega
  rcases hne with ⟨a, ha⟩
  have hU_eq : (U : Set F) = a +ᵥ (U.direction : Set F) := coe_affineSubspace_eq_vaddSet ha
  have hcardW : 2 < Nat.card U.direction := by
    rw [← AffineSubspace.natCard_eq_natCard_direction ⟨a, ha⟩]
    exact hcard
  have hbij : ∑ y ∈ (Set.toFinite (U : Set F)).toFinset, y =
      ∑ x ∈ (Set.toFinite (U.direction : Set F)).toFinset, (a + x) := by
    refine (Finset.sum_bij (fun x _ ↦ a + x)
      (fun x hx ↦ ?_) (fun x₁ _ x₂ _ h ↦ add_left_cancel h) (fun y hy ↦ ?_)
      (fun _ _ ↦ rfl)).symm
    · rw [Set.Finite.mem_toFinset, hU_eq, Set.mem_vadd_set]
      exact ⟨x, (Set.Finite.mem_toFinset _).mp hx, vadd_eq_add a x⟩
    · rw [Set.Finite.mem_toFinset, hU_eq, Set.mem_vadd_set] at hy
      rcases hy with ⟨x, hx, rfl⟩
      exact ⟨x, (Set.Finite.mem_toFinset _).mpr hx, vadd_eq_add a x⟩
  have hW_card : ((Set.toFinite (U.direction : Set F)).toFinset.card : ℕ) =
      Nat.card U.direction := by
    let _ := Fintype.ofFinite F
    classical
    rw [Set.Finite.card_toFinset]
    exact (Nat.card_eq_fintype_card (α := U.direction)).symm
  have hW_zero : (((Set.toFinite (U.direction : Set F)).toFinset.card : ℕ) : F) = 0 := by
    rw [hW_card]
    exact natCast_eq_zero_of_one_lt_natCard_submodule U.direction (by omega)
  rw [hbij, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hW_zero, zero_mul, zero_add]
  exact lemma_linersum0 U.direction hcardW

end LinearSumZero

/-- Additive-subgroup version of `lemma_linersum0`: if $A$ is an additive subgroup of a finite
field $F$ of characteristic $p$ with $|A| > 2$, then $\sum_{x \in A} x = 0$. -/
theorem sum_addSubgroup_eq_zero (p : ℕ) [Fact p.Prime] {F : Type*} [Field F] [Algebra (ZMod p) F]
    [Finite F] (A : AddSubgroup F) (hcard : 2 < Nat.card A) :
    ∑ x ∈ (Set.toFinite (A : Set F)).toFinset, x = 0 := by
  classical
  have hfin : (Set.toFinite (A : Set F)).toFinset =
      (Set.toFinite ((addSubgroupToSubmodule p A : Submodule (ZMod p) F) : Set F)).toFinset := by
    ext x
    simp [coe_addSubgroupToSubmodule]
  have hcard' : 2 < Nat.card (addSubgroupToSubmodule p A) := by
    change 2 < Nat.card ↥((addSubgroupToSubmodule p A : Submodule (ZMod p) F) : Set F)
    rw [coe_addSubgroupToSubmodule]
    exact hcard
  rw [hfin]
  exact lemma_linersum0 (addSubgroupToSubmodule p A) hcard'

/-! ### 2. Reduction From Affine Subspaces to Linear Subspaces -/

section NoAffine

variable {p : ℕ} [Fact p.Prime] {F : Type*} [Field F] [Algebra (ZMod p) F]

/-- Equation (1): if $U$ is an `AffineSubspace (ZMod p) F` of a
finite field $F$ with $|U| > 2$ and $\sigma(U)$ is also an affine subspace carrier, then for every
$x \in U$, $\sum_{s \in U.\mathrm{direction}} \sigma(x + s) = 0$. -/
theorem eq_solutionsFromU [Finite F] {U : AffineSubspace (ZMod p) F} (hcard : 2 < Nat.card U)
    (hinv : ∃ V : AffineSubspace (ZMod p) F, (V : Set F) = sigmaInv '' (U : Set F))
    {x : F} (hx : x ∈ U) :
    ∑ s ∈ (Set.toFinite (U.direction : Set F)).toFinset, sigmaInv (x + s) = 0 := by
  classical
  rcases hinv with ⟨V, hV⟩
  have hVcard : 2 < Nat.card V := by
    have h1 : Nat.card V = Nat.card ↥(V : Set F) := rfl
    rw [h1, hV, natCard_image_sigmaInv]
    exact hcard
  have hVfin : (Set.toFinite (sigmaInv '' (U : Set F))).toFinset =
      (Set.toFinite (V : Set F)).toFinset := by
    ext y
    simp [hV]
  have hsum_inv : ∑ y ∈ (Set.toFinite (sigmaInv '' (U : Set F))).toFinset, y = 0 := by
    rw [hVfin]
    exact sum_affineSubspace_eq_zero V hVcard
  have hU_eq : (U : Set F) = x +ᵥ (U.direction : Set F) := coe_affineSubspace_eq_vaddSet hx
  rw [← hsum_inv]
  refine Finset.sum_bij (fun s _ ↦ sigmaInv (x + s))
    (fun s hs ↦ ?_)
    (fun s₁ _ s₂ _ h ↦ add_left_cancel (sigmaInv_injective h))
    (fun y hy ↦ ?_)
    (fun _ _ ↦ rfl)
  · rw [Set.Finite.mem_toFinset, hU_eq]
    refine ⟨x + s, ⟨s, (Set.Finite.mem_toFinset _).mp hs, vadd_eq_add x s⟩, rfl⟩
  · rw [Set.Finite.mem_toFinset, hU_eq] at hy
    rcases hy with ⟨z, ⟨s, hs, rfl⟩, rfl⟩
    exact ⟨s, (Set.Finite.mem_toFinset _).mpr hs, by dsimp only; rw [vadd_eq_add]⟩

/-- The auxiliary polynomial
$h(Y) = \sum_{s \in L} \prod_{t \in L \setminus \{s\}} (Y + t) \in F[Y]$
associated to a finite subset $L \subseteq F$. -/
noncomputable def noaffinePoly [DecidableEq F] (L : Finset F) : F[X] :=
  ∑ s ∈ L, ∏ t ∈ L.erase s, (X + C t)

/-- Definitional unfolding of `noaffinePoly`. -/
theorem noaffinePoly_def [DecidableEq F] (L : Finset F) :
    noaffinePoly L = ∑ s ∈ L, ∏ t ∈ L.erase s, (X + C t) := by rfl

/-- Pointwise evaluation of `noaffinePoly`:
$h(x) = \sum_{s \in L} \prod_{t \in L \setminus \{s\}} (x + t)$. -/
@[simp, grind =]
theorem eval_noaffinePoly [DecidableEq F] (L : Finset F) (x : F) :
    (noaffinePoly L).eval x = ∑ s ∈ L, ∏ t ∈ L.erase s, (x + t) := by
  rw [noaffinePoly_def, ← coe_evalRingHom, map_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [map_prod]
  refine Finset.prod_congr rfl fun t _ ↦ ?_
  simp

/-- For any nonempty finite set $L \subseteq F$, $\deg h < |L|$. -/
theorem natDegree_noaffinePoly_lt [DecidableEq F] (L : Finset F) (hL : L.Nonempty) :
    (noaffinePoly L).natDegree < L.card := by
  have hpos : 0 < L.card := Finset.card_pos.mpr hL
  have hle : (noaffinePoly L).natDegree ≤ L.card - 1 := by
    rw [noaffinePoly_def]
    refine (Polynomial.natDegree_sum_le L (fun s ↦ ∏ t ∈ L.erase s, (X + C t))).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun s hs ↦ ?_⟩
    dsimp only [Function.comp_apply]
    have h1 : (∏ t ∈ L.erase s, (X + C t)).natDegree ≤
        ∑ t ∈ L.erase s, (X + C t).natDegree :=
      Polynomial.natDegree_prod_le (L.erase s) (fun t ↦ X + C t)
    have h2 : (∑ t ∈ L.erase s, (X + C t).natDegree) = L.card - 1 := by
      calc
        (∑ t ∈ L.erase s, (X + C t).natDegree) = ∑ _t ∈ L.erase s, 1 :=
          Finset.sum_congr rfl fun t _ ↦ Polynomial.natDegree_X_add_C t
        _ = (L.erase s).card := by simp
        _ = L.card - 1 := Finset.card_erase_of_mem hs
    omega
  omega

/-- If $0 \in L$, then $h(0) = \prod_{t \in L \setminus \{0\}} t \neq 0$. -/
theorem eval_zero_noaffinePoly [DecidableEq F] {L : Finset F} (h0 : (0 : F) ∈ L) :
    (noaffinePoly L).eval 0 = ∏ t ∈ L.erase 0, t := by
  rw [eval_noaffinePoly]
  simp only [zero_add]
  rw [Finset.sum_eq_single 0]
  · intro s _ hs0
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hs0.symm, h0⟩) rfl
  · intro hnot
    exact (hnot h0).elim

/-- If $0 \in L$, then $h(0) \neq 0$. -/
theorem eval_zero_noaffinePoly_ne_zero [DecidableEq F] {L : Finset F} (h0 : (0 : F) ∈ L) :
    (noaffinePoly L).eval 0 ≠ 0 := by
  rw [eval_zero_noaffinePoly h0, Finset.prod_ne_zero_iff]
  intro t ht
  exact (Finset.mem_erase.mp ht).1

/-- If $0 \in L$, then `noaffinePoly L` is a nonzero polynomial. -/
theorem noaffinePoly_ne_zero [DecidableEq F] {L : Finset F} (h0 : (0 : F) ∈ L) :
    noaffinePoly L ≠ 0 := by
  intro h
  exact eval_zero_noaffinePoly_ne_zero h0 (by simp [h])

/-- Factorization of $h(x)$ when $x + t \neq 0$ for all $t \in L$:
$h(x) = (\prod_{t \in L} (x + t)) \cdot \sum_{s \in L} \sigma(x + s)$. -/
theorem eval_noaffinePoly_eq_prod_mul_sum_sigmaInv [DecidableEq F] (L : Finset F) (x : F)
    (hne : ∀ s ∈ L, x + s ≠ 0) :
    (noaffinePoly L).eval x = (∏ t ∈ L, (x + t)) * ∑ s ∈ L, sigmaInv (x + s) := by
  rw [eval_noaffinePoly, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [← Finset.mul_prod_erase L (fun t ↦ x + t) hs, sigmaInv_apply,
    mul_comm (x + s), mul_assoc, mul_inv_cancel₀ (hne s hs), mul_one]

/-- If $0 \notin U$, then every $x \in U$ is a root of `noaffinePoly L` for
$L = U.\mathrm{direction}$. -/
theorem eval_noaffinePoly_eq_zero_of_mem [Finite F] [DecidableEq F]
    {U : AffineSubspace (ZMod p) F} (hcard : 2 < Nat.card U)
    (hinv : ∃ V : AffineSubspace (ZMod p) F, (V : Set F) = sigmaInv '' (U : Set F))
    (h0not : (0 : F) ∉ U) {x : F} (hx : x ∈ U) :
    (noaffinePoly (Set.toFinite (U.direction : Set F)).toFinset).eval x = 0 := by
  have hne : ∀ s ∈ (Set.toFinite (U.direction : Set F)).toFinset, x + s ≠ 0 := by
    intro s hs hxs
    apply h0not
    rw [← hxs, add_comm]
    exact AffineSubspace.vadd_mem_of_mem_direction ((Set.Finite.mem_toFinset _).mp hs) hx
  rw [eval_noaffinePoly_eq_prod_mul_sum_sigmaInv _ x hne,
    eq_solutionsFromU hcard hinv hx, mul_zero]

/-- If $U : \mathrm{AffineSubspace}\ (\mathrm{ZMod}\ p)\ F$ has $|U| > 2$ and $\sigma(U)$ is
also an affine subspace carrier, then $0 \in U$. -/
theorem zero_mem_of_affine_image_sigmaInv [Finite F] {U : AffineSubspace (ZMod p) F}
    (hcard : 2 < Nat.card U)
    (hinv : ∃ V : AffineSubspace (ZMod p) F, (V : Set F) = sigmaInv '' (U : Set F)) :
    (0 : F) ∈ U := by
  let _ := Fintype.ofFinite F
  classical
  by_contra h0not
  set L : Finset F := (Set.toFinite (U.direction : Set F)).toFinset
  have h0L : (0 : F) ∈ L := (Set.Finite.mem_toFinset _).mpr U.direction.zero_mem
  have hne : noaffinePoly L ≠ 0 := noaffinePoly_ne_zero h0L
  set Ufin : Finset F := (Set.toFinite (U : Set F)).toFinset
  have hsub : Ufin ⊆ (noaffinePoly L).roots.toFinset := by
    intro x hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def]
    exact eval_noaffinePoly_eq_zero_of_mem hcard hinv h0not ((Set.Finite.mem_toFinset _).mp hx)
  have hne_U : (U : Set F).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have h0 : Nat.card U = 0 := by
      change Nat.card (U : Set F) = 0
      simp [hempty]
    omega
  have hcard_eq : Ufin.card = L.card := by
    rw [Set.Finite.card_toFinset, Set.Finite.card_toFinset, ← Nat.card_eq_fintype_card,
      ← Nat.card_eq_fintype_card]
    exact AffineSubspace.natCard_eq_natCard_direction hne_U
  have hroots_le : Ufin.card ≤ (noaffinePoly L).natDegree := by
    calc
      Ufin.card ≤ (noaffinePoly L).roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ (noaffinePoly L).roots.card := Multiset.toFinset_card_le _
      _ ≤ (noaffinePoly L).natDegree := Polynomial.card_roots' _
  have hdeg_lt : (noaffinePoly L).natDegree < L.card := natDegree_noaffinePoly_lt L ⟨0, h0L⟩
  omega

/-- **Theorem 1**: if $U : \mathrm{AffineSubspace}\ (\mathrm{ZMod}\ p)\ F$
of a finite field $F$ has $|U| > 2$ and $\sigma(U)$ is also an affine subspace carrier, then $U$
is a linear subspace (`Submodule (ZMod p) F`). -/
theorem th_noaffine [Finite F] {U : AffineSubspace (ZMod p) F} (hcard : 2 < Nat.card U)
    (hinv : ∃ V : AffineSubspace (ZMod p) F, (V : Set F) = sigmaInv '' (U : Set F)) :
    ∃ L : Submodule (ZMod p) F, (L : Set F) = (U : Set F) :=
  ⟨Submodule.ofAffineSubspace U (zero_mem_of_affine_image_sigmaInv hcard hinv), rfl⟩

end NoAffine

/-! ### 3. Hua's Identity and Quadratic-Inverse Closure -/

section HuaAndLemmaA2B

variable {p : ℕ} [Fact p.Prime] {F : Type*} [Field F] [Algebra (ZMod p) F]

private lemma hua_identity_field {a b' : F} (ha : a ≠ 0) (hb' : b' ≠ 0) (hab' : a * b' ≠ 1) :
    a - (a⁻¹ + (b'⁻¹ - a)⁻¹)⁻¹ = a ^ 2 * b' := by
  have hsub : a - a * b' * a ≠ 0 := by
    have hfac : a - a * b' * a = a * (1 - a * b') := by ring
    rw [hfac]
    exact mul_ne_zero ha (sub_ne_zero.mpr hab'.symm)
  have hhua := DivisionRing.hua_identity ha hb' hab'
  have hinv := congrArg Inv.inv hhua
  rw [inv_inv] at hinv
  rw [← hinv]
  ring

/-- **Lemma 2**: if $W$ and $\sigma(W)$ are carriers of
$(\mathrm{ZMod}\ p)$-submodules of $F$, then $a^2 \sigma(b) \in W$ for all $a, b \in W$. -/
theorem lemma_a2b (W : Submodule (ZMod p) F)
    (hinv : ∃ W' : Submodule (ZMod p) F, (W' : Set F) = sigmaInv '' (W : Set F))
    {a b : F} (ha : a ∈ W) (hb : b ∈ W) :
    a ^ 2 * sigmaInv b ∈ W := by
  by_cases ha0 : a = 0
  · subst ha0
    simp [W.zero_mem]
  by_cases hb0 : b = 0
  · subst hb0
    simp [W.zero_mem]
  have hb'0 : sigmaInv b ≠ 0 := sigmaInv_ne_zero hb0
  by_cases hab' : a * sigmaInv b = 1
  · have hsq : a ^ 2 * sigmaInv b = a := by
      calc
        a ^ 2 * sigmaInv b = a * (a * sigmaInv b) := by ring
        _ = a := by rw [hab', mul_one]
    rwa [hsq]
  · rcases hinv with ⟨W', hW'⟩
    have hba : (sigmaInv b)⁻¹ - a ∈ W := by simpa using W.sub_mem hb ha
    have hainv : a⁻¹ ∈ W' := by
      rw [← SetLike.mem_coe, hW']
      exact ⟨a, ha, sigmaInv_apply a⟩
    have hbainv : ((sigmaInv b)⁻¹ - a)⁻¹ ∈ W' := by
      rw [← SetLike.mem_coe, hW']
      exact ⟨(sigmaInv b)⁻¹ - a, hba, sigmaInv_apply _⟩
    have hsum_inv : a⁻¹ + ((sigmaInv b)⁻¹ - a)⁻¹ ∈ (W' : Set F) := W'.add_mem hainv hbainv
    have hinv_mem : (a⁻¹ + ((sigmaInv b)⁻¹ - a)⁻¹)⁻¹ ∈ W := by
      rw [hW'] at hsum_inv
      have himg : (a⁻¹ + ((sigmaInv b)⁻¹ - a)⁻¹)⁻¹ ∈ sigmaInv '' (sigmaInv '' (W : Set F)) :=
        ⟨_, hsum_inv, sigmaInv_apply _⟩
      rwa [image_sigmaInv_image_sigmaInv] at himg
    have hsub_mem : a - (a⁻¹ + ((sigmaInv b)⁻¹ - a)⁻¹)⁻¹ ∈ W := W.sub_mem ha hinv_mem
    rwa [hua_identity_field ha0 hb'0 hab'] at hsub_mem

end HuaAndLemmaA2B

/-! ### 4. Complete Classification of Stable Affine Subspaces Under Inversion -/

section StableSubspaces

variable {p : ℕ} [Fact p.Prime] {F : Type*} [Field F] [Algebra (ZMod p) F]

private lemma mul_mem_of_submodule_of_one_mem [Finite F] {W : Submodule (ZMod p) F}
    (hinv : ∃ W' : Submodule (ZMod p) F, (W' : Set F) = sigmaInv '' (W : Set F))
    (h1 : (1 : F) ∈ W) {b c : F} (hb : b ∈ W) (hc : c ∈ W) :
    b * c ∈ W := by
  have hinv_mem : ∀ x ∈ W, x⁻¹ ∈ W := fun x hx ↦ by
    simpa using lemma_a2b W hinv h1 hx
  have hsq_mul_mem : ∀ x ∈ W, ∀ y ∈ W, x ^ 2 * y ∈ W := fun x hx y hy ↦ by
    simpa using lemma_a2b W hinv hx (hinv_mem y hy)
  have hsq_mem : ∀ x ∈ W, x ^ 2 ∈ W := fun x hx ↦ by
    simpa using hsq_mul_mem x hx 1 h1
  by_cases hp2 : p = 2
  · have h2F : (2 : F) = 0 := by
      rw [← Nat.cast_two, ← hp2, ← map_natCast (algebraMap (ZMod p) F),
        ZMod.natCast_self, map_zero]
    let sqMap : W → W := fun x ↦ ⟨(x : F) ^ 2, hsq_mem x.1 x.2⟩
    have hinj : Function.Injective sqMap := by
      intro x y hxy
      ext
      have hsq_eq : (x : F) ^ 2 = (y : F) ^ 2 := Subtype.ext_iff.mp hxy
      have hsub_sq : ((x : F) - (y : F)) ^ 2 = 0 := by
        calc
          ((x : F) - (y : F)) ^ 2
              = ((x : F) ^ 2 - (y : F) ^ 2) +
                (2 : F) * ((y : F) ^ 2 - (x : F) * (y : F)) := by ring
          _ = 0 := by rw [hsq_eq, sub_self, h2F, zero_mul, add_zero]
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsub_sq)
    have hsurj : Function.Surjective sqMap := Finite.surjective_of_injective hinj
    rcases hsurj ⟨c, hc⟩ with ⟨⟨a, ha⟩, hac⟩
    have hac' : a ^ 2 = c := Subtype.ext_iff.mp hac
    rw [← hac', mul_comm]
    exact hsq_mul_mem a ha b hb
  · have hc1 : c + 1 ∈ W := W.add_mem hc h1
    have hterm1 : (c + 1) ^ 2 * b ∈ W := hsq_mul_mem (c + 1) hc1 b hb
    have hterm2 : c ^ 2 * b ∈ W := hsq_mul_mem c hc b hb
    have hdiff : (c + 1) ^ 2 * b - b - c ^ 2 * b ∈ W :=
      W.sub_mem (W.sub_mem hterm1 hb) hterm2
    have hring : (c + 1) ^ 2 * b - b - c ^ 2 * b = (2 : ZMod p) • (b * c) := by
      rw [Algebra.smul_def, map_ofNat]
      ring
    rw [hring] at hdiff
    have h2ne : (2 : ZMod p) ≠ 0 := by
      rw [Ne, ← Nat.cast_two, ZMod.natCast_eq_zero_iff]
      intro hdvd
      have hp_ge : 2 ≤ p := (Fact.out : p.Prime).two_le
      have hp_le : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
      omega
    have hsmul := W.smul_mem (2 : ZMod p)⁻¹ hdiff
    rwa [smul_smul, inv_mul_cancel₀ h2ne, one_smul] at hsmul

/-- If $W : \mathrm{Submodule}\ (\mathrm{ZMod}\ p)\ F$ and $\sigma(W)$ are linear subspace
carriers in a finite field $F$ and $1 \in W$, then $W$ is the carrier of an
`IntermediateField (ZMod p) F`. -/
noncomputable def intermediateFieldOfSubmoduleOfOneMem [Finite F]
    (W : Submodule (ZMod p) F)
    (hinv : ∃ W' : Submodule (ZMod p) F, (W' : Set F) = sigmaInv '' (W : Set F))
    (h1 : (1 : F) ∈ W) : IntermediateField (ZMod p) F where
  toSubalgebra :=
    { carrier := (W : Set F)
      add_mem' := fun hx hy ↦ W.add_mem hx hy
      zero_mem' := W.zero_mem
      mul_mem' := fun hx hy ↦ mul_mem_of_submodule_of_one_mem hinv h1 hx hy
      one_mem' := h1
      algebraMap_mem' := fun c ↦ by
        rw [Algebra.algebraMap_eq_smul_one]
        exact W.smul_mem c h1 }
  inv_mem' _ hx := by simpa using lemma_a2b W hinv h1 hx

/-- Carrier coercion of `intermediateFieldOfSubmoduleOfOneMem`. -/
@[simp]
theorem coe_intermediateFieldOfSubmoduleOfOneMem [Finite F] (W : Submodule (ZMod p) F)
    (hinv : ∃ W' : Submodule (ZMod p) F, (W' : Set F) = sigmaInv '' (W : Set F))
    (h1 : (1 : F) ∈ W) :
    (intermediateFieldOfSubmoduleOfOneMem W hinv h1 : Set F) = (W : Set F) := by rfl

/-- Classification of affine subspaces mapped to affine subspaces by $\sigma$ in terms of
subfields: for any `U : AffineSubspace (ZMod p) F` of a finite field $F$ with $|U| > 2$,
$\sigma(U)$ is an affine subspace carrier if and only if $(U : \mathrm{Set}\ F) = q \cdot K$ for
some `K : Subfield F` and some $q \neq 0$. -/
theorem th_stableSubspaces_subfield [Finite F] (U : AffineSubspace (ZMod p) F)
    (hcard : 2 < Nat.card U) :
    (∃ V : AffineSubspace (ZMod p) F, (V : Set F) = sigmaInv '' (U : Set F)) ↔
      ∃ (K : Subfield F) (q : F), q ≠ 0 ∧ (U : Set F) = q • (K : Set F) := by
  refine ⟨fun hinv ↦ ?_, fun ⟨K, q, _, hU_eq⟩ ↦ ?_⟩
  · rcases th_noaffine hcard hinv with ⟨W, hW⟩
    have h0_inv : (0 : F) ∈ sigmaInv '' (U : Set F) :=
      ⟨0, hW ▸ W.zero_mem, sigmaInv_zero⟩
    have hW_inv : ∃ W' : Submodule (ZMod p) F, (W' : Set F) = sigmaInv '' (W : Set F) := by
      rcases (exists_submodule_coe_eq_iff_affineSubspace (sigmaInv '' (U : Set F))).mpr
        ⟨hinv, h0_inv⟩ with ⟨W', hW'⟩
      exact ⟨W', by rw [hW, hW']⟩
    have hq_exists : ∃ q ∈ W, q ≠ 0 := by
      have hcardW : 2 < Nat.card W := by
        change 2 < Nat.card (W : Set F)
        rw [hW]
        exact hcard
      have _ : Nontrivial W := Finite.one_lt_card_iff_nontrivial.mp (by omega)
      rcases exists_ne (0 : W) with ⟨⟨q, hqW⟩, hq0⟩
      exact ⟨q, hqW, fun h ↦ hq0 (Subtype.ext h)⟩
    rcases hq_exists with ⟨q, hqW, hq0⟩
    set W₁ : Submodule (ZMod p) F := W.map (LinearMap.mulLeft (ZMod p) q⁻¹)
    have hW₁_coe : (W₁ : Set F) = q⁻¹ • (W : Set F) := coe_map_mulLeft q⁻¹ W
    have hW₁_inv : ∃ W₁' : Submodule (ZMod p) F, (W₁' : Set F) = sigmaInv '' (W₁ : Set F) := by
      rcases hW_inv with ⟨W', hW'⟩
      refine ⟨W'.map (LinearMap.mulLeft (ZMod p) q), ?_⟩
      rw [coe_map_mulLeft, hW₁_coe, image_sigmaInv_smul_set, inv_inv, hW']
    have h1_W₁ : (1 : F) ∈ W₁ := by
      rw [← SetLike.mem_coe, hW₁_coe, Set.mem_smul_set]
      exact ⟨q, hqW, inv_mul_cancel₀ hq0⟩
    let E := intermediateFieldOfSubmoduleOfOneMem W₁ hW₁_inv h1_W₁
    refine ⟨E.toSubfield, q, hq0, ?_⟩
    change (U : Set F) = q • (W₁ : Set F)
    rw [← hW, hW₁_coe, smul_inv_smul₀ hq0]
  · rw [hU_eq, image_sigmaInv_smul_set, image_sigmaInv_subfield]
    rcases exists_submodule_smul_subfield (p := p) q⁻¹ K with ⟨L, hL⟩
    exact ⟨L.toAffineSubspace, hL⟩

/-- **Theorem 2**: for any `U : AffineSubspace (ZMod p) F` of a
finite field $F$ with $|U| > 2$, $\sigma(U)$ is an affine subspace carrier if and only if
$(U : \mathrm{Set}\ F) = q \cdot \mathbb{F}_{p^k}$ for some $k \mid [F : \mathbb{F}_p]$ and
some $q \in F^\times$. -/
theorem th_stableSubspaces [Finite F] (U : AffineSubspace (ZMod p) F) (hcard : 2 < Nat.card U) :
    (∃ V : AffineSubspace (ZMod p) F, (V : Set F) = sigmaInv '' (U : Set F)) ↔
      ∃ k, k ∣ Module.finrank (ZMod p) F ∧
        ∃ q : F, q ≠ 0 ∧
          (U : Set F) = q • (IntermediateField.frobeniusPow (ZMod p) F k : Set F) := by
  rw [th_stableSubspaces_subfield U hcard]
  refine ⟨fun ⟨K, q, hq, hU_eq⟩ ↦ ?_, fun ⟨k, _, q, hq, hU_eq⟩ ↦ ?_⟩
  · let E : IntermediateField (ZMod p) F :=
      { toSubalgebra :=
          { K.toSubring with
            algebraMap_mem' := fun c ↦ by
              rw [Algebra.algebraMap_eq_smul_one]
              have hc : ((c.val : ℕ) : ZMod p) = c := ZMod.natCast_zmod_val c
              rw [← hc, Nat.cast_smul_eq_nsmul (ZMod p) c.val (1 : F), nsmul_one]
              exact natCast_mem K c.val }
        inv_mem' := fun _ hx ↦ K.inv_mem hx }
    refine ⟨Module.finrank (ZMod p) E,
      ⟨Module.finrank E F, (Module.finrank_mul_finrank (ZMod p) E F).symm⟩, q, hq, ?_⟩
    rw [IntermediateField.frobeniusPow_finrank E]
    exact hU_eq
  · exact ⟨(IntermediateField.frobeniusPow (ZMod p) F k).toSubfield, q, hq, hU_eq⟩

end StableSubspaces

/-- Specialization of `th_stableSubspaces` to `GaloisField p n`. -/
theorem th_stableSubspaces_galoisField (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : n ≠ 0)
    (U : AffineSubspace (ZMod p) (GaloisField p n)) (hcard : 2 < Nat.card U) :
    (∃ V : AffineSubspace (ZMod p) (GaloisField p n),
        (V : Set (GaloisField p n)) = sigmaInv '' (U : Set (GaloisField p n))) ↔
      ∃ k, k ∣ n ∧
        ∃ q : GaloisField p n, q ≠ 0 ∧
          (U : Set (GaloisField p n)) =
            q • (IntermediateField.frobeniusPow (ZMod p) (GaloisField p n) k :
              Set (GaloisField p n)) := by
  rw [th_stableSubspaces U hcard, GaloisField.finrank p hn]

/-- Concrete non-vacuity witness on $\mathbb{F}_{2^4}$: the intermediate field $\mathbb{F}_{2^2}$
inside $\mathbb{F}_{2^4}$ is a nontrivial affine $\mathbb{F}_2$-subspace of cardinality $4$
($2 < 4 < 16$) whose image under $\sigma$ is also an affine $\mathbb{F}_2$-subspace. -/
theorem stableSubspace_witness_galoisField_two_four :
    ∃ U : AffineSubspace (ZMod 2) (GaloisField 2 4),
      2 < Nat.card U ∧
        Nat.card U < Nat.card (GaloisField 2 4) ∧
        ∃ V : AffineSubspace (ZMod 2) (GaloisField 2 4),
          (V : Set (GaloisField 2 4)) = sigmaInv '' (U : Set (GaloisField 2 4)) := by
  let E := IntermediateField.frobeniusPow (ZMod 2) (GaloisField 2 4) 2
  have hdvd : 2 ∣ Module.finrank (ZMod 2) (GaloisField 2 4) := by
    rw [GaloisField.finrank 2 (by decide : 4 ≠ 0)]
    decide
  have hcardE : Nat.card (E.toSubmodule.toAffineSubspace) = 4 := by
    change Nat.card ↥(E : Set (GaloisField 2 4)) = 4
    have hsub : Nat.card ↥(E : Set (GaloisField 2 4)) = Nat.card ↥E := rfl
    rw [hsub, IntermediateField.natCard_frobeniusPow_of_dvd hdvd, Nat.card_zmod]
    rfl
  have hcardF : Nat.card (GaloisField 2 4) = 16 := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2) (V := GaloisField 2 4), Nat.card_zmod,
      GaloisField.finrank 2 (by decide : 4 ≠ 0)]
    rfl
  refine ⟨E.toSubmodule.toAffineSubspace, by omega, by omega,
    E.toSubmodule.toAffineSubspace, ?_⟩
  exact (image_sigmaInv_intermediateField E).symm

end Papers.arxiv_2206_14980
