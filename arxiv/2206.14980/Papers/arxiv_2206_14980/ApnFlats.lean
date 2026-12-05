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

public import PaperLib.FieldTheory.Finite.DifferentialUniformity
public import Papers.arxiv_2206_14980.StableSubspaces

import Mathlib.FieldTheory.Finite.Trace
import Mathlib.Tactic.LinearCombination

/-!
# APN Functions, $2$-Dimensional Affine Subspaces, and Prime-Degree Inversion

This module formalizes the APN results from Section 1 (`main.tex:163-164`) and Remark 1
(`main.tex:266-268`) of Nikolay Kolomeec and Denis Bykov, *On the image of an affine subspace
under the inverse function within a finite field* (`arXiv:2206.14980v1`):

1. **Inversion on odd-degree binary fields**: `isAPN_sigmaInv` proves that
   `sigmaInv : F → F` satisfies `Function.IsAPN` whenever `[F : ZMod 2]` is odd (`main.tex:164`),
   and `remark_apn_prime_finrank` combines this with `th_stableSubspaces` for prime
   `[F : ZMod 2] > 2` (Remark 1).
2. **APN vs. $2$-dimensional affine subspaces (`main.tex:163`, Case-1 erratum)**:
   - `isAPN_of_not_affine_image_isFlatOfDim_two` proves unconditionally that if no $2$-flat
     maps onto an affine subspace under $f$, then $f$ is APN.
   - `not_twoFlat_image_isFlatOfDim_two_of_isAPN` proves that an APN function never maps a
     $2$-flat onto a $2$-flat.
   - `not_affine_image_isFlatOfDim_two_iff_isAPN_of_injective` proves the sharp equivalence
     when $f$ is injective.
   - `apn_two_flat_converse_counterexample` refutes the unqualified converse on
     $\mathbb{F}_{2^4}$: $f(x) = x^3$ is APN (`FiniteField.isAPN_cube`), yet maps the
     $2$-dimensional affine subspace $U = \mathbb{F}_{2^2}$ (`2 < |U| < 16`) onto the
     $1$-dimensional affine subspace $\{0, 1\}$.

## Main declarations

* `Papers.arxiv_2206_14980.isAPN_sigmaInv`: $\sigma$ is APN on $\mathbb{F}_{2^n}$ for odd $n$.
* `Papers.arxiv_2206_14980.remark_apn_prime_finrank`: Remark 1 for prime $n > 2$.
* `Papers.arxiv_2206_14980.isAPN_of_not_affine_image_isFlatOfDim_two`: forward $2$-flat APN
  criterion.
* `Papers.arxiv_2206_14980.not_twoFlat_image_isFlatOfDim_two_of_isAPN`: an APN map sends no
  $2$-flat to a $2$-flat.
* `Papers.arxiv_2206_14980.not_affine_image_isFlatOfDim_two_iff_isAPN_of_injective`: sharp
  iff for injective functions.
* `Papers.arxiv_2206_14980.apn_two_flat_converse_counterexample`: Case-1 counterexample to the
  unqualified converse using $x \mapsto x^3$ on $\mathbb{F}_{2^4}$.

## Source correspondence

* `main.tex` (`arXiv:2206.14980v1`):
  * Section 1 (`main.tex:163`): `isAPN_of_not_affine_image_isFlatOfDim_two`,
    `not_twoFlat_image_isFlatOfDim_two_of_isAPN`,
    `not_affine_image_isFlatOfDim_two_iff_isAPN_of_injective`,
    `apn_two_flat_converse_counterexample`
  * Section 1 (`main.tex:164`): `isAPN_sigmaInv`
  * Section 2 Remark 1 (`main.tex:266-268`): `remark_apn_prime_finrank`

## Formalization Notes

* `main.tex:163`: the claim that only APN functions satisfy "$f(U)$ is not an affine subspace for
  any $2$-dimensional affine subspace $U$ of $\mathbb{F}_{2^n}$" fails for non-injective APN
  functions (`apn_two_flat_converse_counterexample` on $x \mapsto x^3$ over $\mathbb{F}_{2^4}$
  restricted to $\mathbb{F}_{2^2}$). See `README.md#formalization-notes` and the sharp
  repair `not_affine_image_isFlatOfDim_two_iff_isAPN_of_injective`.
-/

public section

open scoped Pointwise

namespace Papers.arxiv_2206_14980

private lemma two_eq_zero_char_two {F : Type*} [Field F] [Algebra (ZMod 2) F] :
    (2 : F) = 0 := by
  rw [← Nat.cast_two, ← map_natCast (algebraMap (ZMod 2) F), ZMod.natCast_self, map_zero]

private lemma add_self_char_two {F : Type*} [Field F] [Algebra (ZMod 2) F] (x : F) :
    x + x = 0 := by
  linear_combination x * (two_eq_zero_char_two (F := F))

private lemma trace_sq_eq_trace_char_two {F : Type*} [Field F] [Finite F] [Algebra (ZMod 2) F]
    (t : F) :
    Algebra.trace (ZMod 2) F (t ^ 2) = Algebra.trace (ZMod 2) F t := by
  let _ := Fintype.ofFinite F
  apply (algebraMap (ZMod 2) F).injective
  rw [FiniteField.algebraMap_trace_eq_sum_pow, FiniteField.algebraMap_trace_eq_sum_pow,
    Nat.card_zmod]
  have hcardF : Fintype.card F = 2 ^ Module.finrank (ZMod 2) F := by
    rw [← Nat.card_eq_fintype_card,
      Module.natCard_eq_pow_finrank (K := ZMod 2) (V := F), Nat.card_zmod]
  have hpow : ∀ i : ℕ, (t ^ 2) ^ (2 ^ i) = t ^ (2 ^ (i + 1)) := fun i ↦ by
    rw [← pow_mul, pow_succ']
  simp_rw [hpow]
  set n := Module.finrank (ZMod 2) F
  have h0 : 0 < n := Module.finrank_pos
  rcases Nat.exists_eq_succ_of_ne_zero h0.ne' with ⟨m, hm⟩
  rw [hm]
  have hleft : ∑ i ∈ Finset.range (m + 1), t ^ 2 ^ (i + 1) =
      (∑ i ∈ Finset.range m, t ^ 2 ^ (i + 1)) + t ^ 2 ^ (m + 1) :=
    Finset.sum_range_succ _ m
  have hright : ∑ i ∈ Finset.range (m + 1), t ^ 2 ^ i =
      (∑ i ∈ Finset.range m, t ^ 2 ^ (i + 1)) + t ^ 2 ^ 0 :=
    Finset.sum_range_succ' (fun i ↦ t ^ 2 ^ i) m
  have hfermat : t ^ 2 ^ (m + 1) = t := by
    have h := FiniteField.pow_card t
    rwa [hcardF, hm] at h
  rw [hleft, hright, pow_zero, pow_one, hfermat]

private lemma sq_add_self_add_one_ne_zero_of_odd {F : Type*} [Field F] [Finite F]
    [Algebra (ZMod 2) F] (hodd : Odd (Module.finrank (ZMod 2) F)) (t : F) :
    t ^ 2 + t + 1 ≠ 0 := by
  intro ht
  have htr : Algebra.trace (ZMod 2) F (t ^ 2 + t + 1) = 0 := by
    rw [ht, map_zero]
  rw [map_add, map_add, trace_sq_eq_trace_char_two] at htr
  have h2z : ∀ y : ZMod 2, y + y = 0 := by decide
  rw [h2z, zero_add] at htr
  have h1 : Algebra.trace (ZMod 2) F (1 : F) = (Module.finrank (ZMod 2) F : ZMod 2) := by
    rw [← map_one (algebraMap (ZMod 2) F), Algebra.trace_algebraMap, nsmul_eq_mul, mul_one]
  rw [h1] at htr
  have hodd_zmod : (Module.finrank (ZMod 2) F : ZMod 2) = 1 := by
    rcases hodd with ⟨k, hk⟩
    rw [hk, Nat.cast_add, Nat.cast_mul, Nat.cast_two,
      show (2 : ZMod 2) = 0 by rfl, zero_mul, zero_add, Nat.cast_one]
  rw [hodd_zmod] at htr
  exact one_ne_zero htr

private lemma inv_add_inv_add_inv_add_ne_zero_of_odd {F : Type*} [Field F] [Finite F]
    [Algebra (ZMod 2) F] (hodd : Odd (Module.finrank (ZMod 2) F)) {u v : F}
    (hu : u ≠ 0) (hv : v ≠ 0) (huv : u ≠ v) :
    u⁻¹ + v⁻¹ + (u + v)⁻¹ ≠ 0 := by
  intro hsum
  have huv0 : u + v ≠ 0 := by
    intro h0
    apply huv
    linear_combination -h0 + u * (two_eq_zero_char_two (F := F))
  have hmul : u * v * (u + v) * (u⁻¹ + v⁻¹ + (u + v)⁻¹) = u ^ 2 + u * v + v ^ 2 := by
    have h1 : u * v * (u + v) * (u⁻¹ + v⁻¹ + (u + v)⁻¹) =
        v * (u + v) * (u * u⁻¹) + u * (u + v) * (v * v⁻¹) +
          u * v * ((u + v) * (u + v)⁻¹) := by ring
    rw [h1, mul_inv_cancel₀ hu, mul_inv_cancel₀ hv, mul_inv_cancel₀ huv0,
      mul_one, mul_one, mul_one]
    linear_combination u * v * (two_eq_zero_char_two (F := F))
  rw [hsum, mul_zero] at hmul
  have hquad : (u * v⁻¹) ^ 2 + (u * v⁻¹) + 1 = (v ^ 2)⁻¹ * (u ^ 2 + u * v + v ^ 2) := by
    have hv2 : v ^ 2 ≠ 0 := pow_ne_zero 2 hv
    field_simp
  rw [← hmul, mul_zero] at hquad
  exact sq_add_self_add_one_ne_zero_of_odd hodd (u * v⁻¹) hquad

/-- **Section 1 (`main.tex:164`)**: for $p = 2$ and odd $n = [F : \mathbb{F}_2]$, the inversion map
$\sigma : F \to F$ is an APN function (`Function.IsAPN`). -/
theorem isAPN_sigmaInv {F : Type*} [Field F] [Finite F] [Algebra (ZMod 2) F]
    (hodd : Odd (Module.finrank (ZMod 2) F)) :
    Function.IsAPN (sigmaInv : F → F) := by
  rw [Function.isAPN_iff_add_eq_zero (fun x ↦ add_self_char_two x)
    (fun y ↦ add_self_char_two y)]
  intro x y z
  refine ⟨fun hsum ↦ ?_, fun hcase ↦ ?_⟩
  · by_contra hdist
    push Not at hdist
    rcases hdist with ⟨hxy, hxz, hyz⟩
    simp only [sigmaInv_apply] at hsum
    by_cases hx0 : x = 0
    · subst hx0
      rw [inv_zero, zero_add, zero_add] at hsum
      exact inv_add_inv_add_inv_add_ne_zero_of_odd hodd hxy.symm hxz.symm hyz hsum
    by_cases hy0 : y = 0
    · subst hy0
      rw [inv_zero, add_zero, add_zero] at hsum
      exact inv_add_inv_add_inv_add_ne_zero_of_odd hodd hxy hyz.symm hxz hsum
    by_cases hz0 : z = 0
    · subst hz0
      rw [inv_zero, add_zero, add_zero] at hsum
      exact inv_add_inv_add_inv_add_ne_zero_of_odd hodd hxz hyz hxy hsum
    by_cases hxyz0 : x + y + z = 0
    · have hz_eq : z = x + y := by
        linear_combination hxyz0 - (x + y) * (two_eq_zero_char_two (F := F))
      rw [hxyz0, inv_zero, add_zero, hz_eq] at hsum
      exact inv_add_inv_add_inv_add_ne_zero_of_odd hodd hx0 hy0 hxy hsum
    have hprod : x * y * z * (x + y + z) * (x⁻¹ + y⁻¹ + z⁻¹ + (x + y + z)⁻¹) =
        (x + y) * (y + z) * (z + x) := by
      have h1 : x * y * z * (x + y + z) * (x⁻¹ + y⁻¹ + z⁻¹ + (x + y + z)⁻¹) =
          y * z * (x + y + z) * (x * x⁻¹) + x * z * (x + y + z) * (y * y⁻¹) +
            x * y * (x + y + z) * (z * z⁻¹) + x * y * z * ((x + y + z) * (x + y + z)⁻¹) := by
        ring
      rw [h1, mul_inv_cancel₀ hx0, mul_inv_cancel₀ hy0, mul_inv_cancel₀ hz0,
        mul_inv_cancel₀ hxyz0, mul_one, mul_one, mul_one, mul_one]
      linear_combination (x * y * z) * (two_eq_zero_char_two (F := F))
    rw [hsum, mul_zero] at hprod
    rcases mul_eq_zero.mp hprod.symm with h12 | hzx
    · rcases mul_eq_zero.mp h12 with hxy' | hyz'
      · exact hxy (by linear_combination hxy' - y * (two_eq_zero_char_two (F := F)))
      · exact hyz (by linear_combination hyz' - z * (two_eq_zero_char_two (F := F)))
    · exact hxz (by linear_combination -hzx + x * (two_eq_zero_char_two (F := F)))
  · rcases hcase with rfl | rfl | rfl
    · have h1 : x + x + z = z := by rw [add_self_char_two, zero_add]
      rw [h1]
      linear_combination (sigmaInv x + sigmaInv z) * (two_eq_zero_char_two (F := F))
    · have h1 : x + y + x = y := by
        rw [add_comm x y, add_assoc, add_self_char_two, add_zero]
      rw [h1]
      linear_combination (sigmaInv x + sigmaInv y) * (two_eq_zero_char_two (F := F))
    · have h1 : x + y + y = x := by
        rw [add_assoc, add_self_char_two, add_zero]
      rw [h1]
      linear_combination (sigmaInv x + sigmaInv y) * (two_eq_zero_char_two (F := F))

/-- **Remark 1**: when $p = 2$ and $n = [F : \mathbb{F}_2] > 2$ is prime, $\sigma$ is an APN
function (`Function.IsAPN`) that maps every nontrivial affine $\mathbb{F}_2$-subspace
$U \subseteq F$ ($2 < |U| < |F|$) to a set that is not an affine $\mathbb{F}_2$-subspace. -/
theorem remark_apn_prime_finrank {F : Type*} [Field F] [Finite F] [Algebra (ZMod 2) F]
    (hprime : (Module.finrank (ZMod 2) F).Prime) (hgt2 : 2 < Module.finrank (ZMod 2) F)
    (U : AffineSubspace (ZMod 2) F) (hgt : 2 < Nat.card U) (hlt : Nat.card U < Nat.card F) :
    Function.IsAPN (sigmaInv : F → F) ∧
      ¬ ∃ V : AffineSubspace (ZMod 2) F, (V : Set F) = sigmaInv '' (U : Set F) := by
  refine ⟨isAPN_sigmaInv (hprime.odd_of_ne_two (by omega)), fun hinv ↦ ?_⟩
  rcases (th_stableSubspaces U hgt).mp hinv with ⟨k, hk, q, hq, hU_eq⟩
  have hcardU : Nat.card U = 2 ^ k := by
    change Nat.card (U : Set F) = 2 ^ k
    rw [hU_eq, natCard_smul_set_of_ne_zero hq]
    have hsub : Nat.card (IntermediateField.frobeniusPow (ZMod 2) F k : Set F) =
        Nat.card ↥(IntermediateField.frobeniusPow (ZMod 2) F k) := rfl
    rw [hsub, IntermediateField.natCard_frobeniusPow_of_dvd hk, Nat.card_zmod]
  have hcardF : Nat.card F = 2 ^ Module.finrank (ZMod 2) F := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2) (V := F), Nat.card_zmod]
  rcases hprime.eq_one_or_self_of_dvd k hk with rfl | rfl
  · omega
  · omega

private lemma four_points_two_flat {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {x y z : F} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    let U := affineSpan (ZMod 2) ({x, y, z} : Set F)
    (U : Set F) = {x, y, z, x + y + z} ∧ U.IsFlatOfDim 2 := by
  let W : Submodule (ZMod 2) F := Submodule.span (ZMod 2) {y - x, z - x}
  let A : AffineSubspace (ZMod 2) F := AffineSubspace.mk' x W
  have hA : (A : Set F) = {x, y, z, x + y + z} := by
    ext w
    rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub,
      Submodule.mem_span_pair, Set.mem_insert_iff, Set.mem_insert_iff, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    refine ⟨fun ⟨a, b, hab⟩ ↦ ?_, fun h ↦ ?_⟩
    · have ha : a = 0 ∨ a = 1 := by
        have hlt := ZMod.val_lt a
        rcases (by omega : a.val = 0 ∨ a.val = 1) with h0 | h1
        · left; rw [← ZMod.natCast_zmod_val a, h0, Nat.cast_zero]
        · right; rw [← ZMod.natCast_zmod_val a, h1, Nat.cast_one]
      have hb : b = 0 ∨ b = 1 := by
        have hlt := ZMod.val_lt b
        rcases (by omega : b.val = 0 ∨ b.val = 1) with h0 | h1
        · left; rw [← ZMod.natCast_zmod_val b, h0, Nat.cast_zero]
        · right; rw [← ZMod.natCast_zmod_val b, h1, Nat.cast_one]
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · left; simp only [zero_smul, add_zero] at hab; exact (sub_eq_zero.mp hab.symm)
      · right; right; left
        simp only [zero_smul, zero_add, one_smul] at hab
        linear_combination -hab
      · right; left
        simp only [one_smul, zero_smul, add_zero] at hab
        linear_combination -hab
      · right; right; right
        simp only [one_smul] at hab
        linear_combination -hab - x * (two_eq_zero_char_two (F := F))
    · rcases h with rfl | rfl | rfl | rfl
      · exact ⟨0, 0, by simp⟩
      · exact ⟨1, 0, by simp⟩
      · exact ⟨0, 1, by simp⟩
      · refine ⟨1, 1, ?_⟩
        simp only [one_smul]
        linear_combination -x * (two_eq_zero_char_two (F := F))
  have hspan : affineSpan (ZMod 2) ({x, y, z} : Set F) = A := by
    apply le_antisymm
    · refine affineSpan_le.mpr ?_
      intro u hu
      rw [hA]
      rcases hu with rfl | rfl | rfl
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
      · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    · rw [← SetLike.coe_subset_coe, hA]
      have hxA : x ∈ affineSpan (ZMod 2) ({x, y, z} : Set F) :=
        subset_affineSpan (ZMod 2) _ (Set.mem_insert _ _)
      have hyA : y ∈ affineSpan (ZMod 2) ({x, y, z} : Set F) :=
        subset_affineSpan (ZMod 2) _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
      have hzA : z ∈ affineSpan (ZMod 2) ({x, y, z} : Set F) :=
        subset_affineSpan (ZMod 2) _
          (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      have h4A : x + y + z ∈ affineSpan (ZMod 2) ({x, y, z} : Set F) := by
        have heq : x + y + z = (y -ᵥ x) +ᵥ z := by
          rw [vadd_eq_add, vsub_eq_sub]
          linear_combination x * (two_eq_zero_char_two (F := F))
        rw [heq]
        exact AffineSubspace.vadd_mem_of_mem_direction
          (AffineSubspace.vsub_mem_direction hyA hxA) hzA
      intro w hw
      rcases hw with rfl | rfl | rfl | rfl
      · exact hxA
      · exact hyA
      · exact hzA
      · exact h4A
  have hli : LinearIndependent (ZMod 2) ![y - x, z - x] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    rw [Fin.sum_univ_two] at hg
    have hg0 : g 0 = 0 ∨ g 0 = 1 := by
      have hlt := ZMod.val_lt (g 0)
      rcases (by omega : (g 0).val = 0 ∨ (g 0).val = 1) with h0 | h1
      · left; rw [← ZMod.natCast_zmod_val (g 0), h0, Nat.cast_zero]
      · right; rw [← ZMod.natCast_zmod_val (g 0), h1, Nat.cast_one]
    have hg1 : g 1 = 0 ∨ g 1 = 1 := by
      have hlt := ZMod.val_lt (g 1)
      rcases (by omega : (g 1).val = 0 ∨ (g 1).val = 1) with h0 | h1
      · left; rw [← ZMod.natCast_zmod_val (g 1), h0, Nat.cast_zero]
      · right; rw [← ZMod.natCast_zmod_val (g 1), h1, Nat.cast_one]
    rcases hg0 with h0 | h0 <;> rcases hg1 with h1 | h1
    · fin_cases i <;> simp [h0, h1]
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, h0, h1, zero_smul, one_smul,
        zero_add] at hg
      exact False.elim (hxz (sub_eq_zero.mp hg).symm)
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, h0, h1, one_smul, zero_smul,
        add_zero] at hg
      exact False.elim (hxy (sub_eq_zero.mp hg).symm)
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, h0, h1, one_smul] at hg
      exfalso
      apply hyz
      linear_combination hg + (x - z) * (two_eq_zero_char_two (F := F))
  have hset : ({y - x, z - x} : Set F) = Set.range ![y - x, z - x] := by
    ext v
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, eq_comm]
  have hdir_eq : W = Submodule.span (ZMod 2) (Set.range ![y - x, z - x]) := by
    dsimp only [W]
    rw [hset]
  have hdim : Module.finrank (ZMod 2) W = 2 := by
    rw [hdir_eq, finrank_span_eq_card hli, Fintype.card_fin]
  refine ⟨by rw [hspan, hA], ?_⟩
  rw [hspan, AffineSubspace.isFlatOfDim_mk']
  exact hdim

/-- **Section 1 (`main.tex:163`, unconditional direction)**: if $f : F \to F$ maps no
$2$-dimensional affine $\mathbb{F}_2$-subspace $U$ to an affine $\mathbb{F}_2$-subspace, then $f$
is an APN function (`Function.IsAPN`). -/
theorem isAPN_of_not_affine_image_isFlatOfDim_two {F : Type*} [Field F] [Finite F]
    [Algebra (ZMod 2) F] {f : F → F}
    (hno : ∀ U : AffineSubspace (ZMod 2) F, U.IsFlatOfDim 2 →
      ¬ ∃ V : AffineSubspace (ZMod 2) F, (V : Set F) = f '' (U : Set F)) :
    Function.IsAPN f := by
  rw [Function.isAPN_iff_add_eq_zero (fun x ↦ add_self_char_two x)
    (fun y ↦ add_self_char_two y)]
  intro x y z
  refine ⟨fun hsum ↦ ?_, fun hcase ↦ ?_⟩
  · by_contra hdist
    push Not at hdist
    rcases hdist with ⟨hxy, hxz, hyz⟩
    rcases four_points_two_flat hxy hxz hyz with ⟨hU, hUflat⟩
    apply hno (affineSpan (ZMod 2) {x, y, z}) hUflat
    let W : Submodule (ZMod 2) F := Submodule.span (ZMod 2) {f y - f x, f z - f x}
    refine ⟨AffineSubspace.mk' (f x) W, ?_⟩
    rw [hU]
    ext w
    rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, Submodule.mem_span_pair,
      Set.mem_image]
    refine ⟨fun ⟨a, b, hab⟩ ↦ ?_, ?_⟩
    · have ha : a = 0 ∨ a = 1 := by
        have hlt := ZMod.val_lt a
        rcases (by omega : a.val = 0 ∨ a.val = 1) with h0 | h1
        · left; rw [← ZMod.natCast_zmod_val a, h0, Nat.cast_zero]
        · right; rw [← ZMod.natCast_zmod_val a, h1, Nat.cast_one]
      have hb : b = 0 ∨ b = 1 := by
        have hlt := ZMod.val_lt b
        rcases (by omega : b.val = 0 ∨ b.val = 1) with h0 | h1
        · left; rw [← ZMod.natCast_zmod_val b, h0, Nat.cast_zero]
        · right; rw [← ZMod.natCast_zmod_val b, h1, Nat.cast_one]
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · refine ⟨x, Set.mem_insert _ _, ?_⟩
        simp only [zero_smul, add_zero] at hab
        exact (sub_eq_zero.mp hab.symm).symm
      · refine ⟨z, Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)), ?_⟩
        simp only [zero_smul, zero_add, one_smul] at hab
        linear_combination hab
      · refine ⟨y, Set.mem_insert_of_mem _ (Set.mem_insert _ _), ?_⟩
        simp only [one_smul, zero_smul, add_zero] at hab
        linear_combination hab
      · refine ⟨x + y + z,
          Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)), ?_⟩
        simp only [one_smul] at hab
        linear_combination hsum + hab - (f y + f z) * (two_eq_zero_char_two (F := F))
    · rintro ⟨u, hu, rfl⟩
      rcases hu with rfl | rfl | rfl | rfl
      · exact ⟨0, 0, by simp⟩
      · exact ⟨1, 0, by simp⟩
      · exact ⟨0, 1, by simp⟩
      · refine ⟨1, 1, ?_⟩
        simp only [one_smul]
        linear_combination -hsum + (f y + f z) * (two_eq_zero_char_two (F := F))
  · rcases hcase with rfl | rfl | rfl
    · have h1 : x + x + z = z := by rw [add_self_char_two, zero_add]
      rw [h1]
      linear_combination (f x + f z) * (two_eq_zero_char_two (F := F))
    · have h1 : x + y + x = y := by
        rw [add_comm x y, add_assoc, add_self_char_two, add_zero]
      rw [h1]
      linear_combination (f x + f y) * (two_eq_zero_char_two (F := F))
    · have h1 : x + y + y = x := by
        rw [add_assoc, add_self_char_two, add_zero]
      rw [h1]
      linear_combination (f x + f y) * (two_eq_zero_char_two (F := F))

/-- **Section 1 (`main.tex:163`, no-$2$-flat-image necessity)**: an APN function $f : F \to F$
never maps a $2$-dimensional affine $\mathbb{F}_2$-subspace $U$ onto a $2$-dimensional affine
$\mathbb{F}_2$-subspace $V$. -/
theorem not_twoFlat_image_isFlatOfDim_two_of_isAPN {F : Type*} [Field F] [Finite F]
    [Algebra (ZMod 2) F] {f : F → F} (hapn : Function.IsAPN f)
    {U : AffineSubspace (ZMod 2) F} (hU : U.IsFlatOfDim 2) :
    ¬ ∃ V : AffineSubspace (ZMod 2) F, V.IsFlatOfDim 2 ∧ (V : Set F) = f '' (U : Set F) := by
  rintro ⟨V, hVflat, hV⟩
  have hU4 : Nat.card U = 4 := by
    rw [AffineSubspace.natCard_eq_pow_finrank_direction hU.nonempty,
      hU.finrank_direction, Nat.card_zmod]
    rfl
  have hV4 : Nat.card V = 4 := by
    rw [AffineSubspace.natCard_eq_pow_finrank_direction hVflat.nonempty,
      hVflat.finrank_direction, Nat.card_zmod]
    rfl
  have hinjOn : Set.InjOn f (U : Set F) := by
    classical
    let Ufin := (Set.toFinite (U : Set F)).toFinset
    let Vfin := (Set.toFinite (V : Set F)).toFinset
    have himg : Ufin.image f = Vfin := by
      ext w
      simp [Ufin, Vfin, hV]
    have hcard_eq : (Ufin.image f).card = Ufin.card := by
      let _ := Fintype.ofFinite F
      rw [himg, Set.Finite.card_toFinset, Set.Finite.card_toFinset,
        ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
      change Nat.card V = Nat.card U
      omega
    intro a ha b hb hab
    exact Finset.injOn_of_card_image_eq hcard_eq
      ((Set.Finite.mem_toFinset _).mpr ha) ((Set.Finite.mem_toFinset _).mpr hb) hab
  rcases hU.nonempty with ⟨x, hx⟩
  have hdir2 : 2 < Nat.card U.direction := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2) (V := U.direction),
      hU.finrank_direction, Nat.card_zmod]
    decide
  have hex_y : ∃ v₁ ∈ U.direction, v₁ ≠ 0 := by
    have _ : Nontrivial U.direction := Finite.one_lt_card_iff_nontrivial.mp (by omega)
    rcases exists_ne (0 : U.direction) with ⟨⟨v₁, hv₁⟩, hv₁0⟩
    exact ⟨v₁, hv₁, fun h ↦ hv₁0 (Subtype.ext h)⟩
  rcases hex_y with ⟨v₁, hv₁, hv₁0⟩
  have hex_z : ∃ v₂ ∈ U.direction, v₂ ≠ 0 ∧ v₂ ≠ v₁ := by
    classical
    by_contra hno'
    push Not at hno'
    let g : U.direction → Fin 2 := fun w ↦ if w = 0 then 0 else 1
    have hginj : Function.Injective g := by
      intro a b hab
      by_cases ha0 : a = 0 <;> by_cases hb0 : b = 0
      · rw [ha0, hb0]
      · simp [g, ha0, hb0] at hab
      · simp [g, ha0, hb0] at hab
      · have hb1 : b.1 = v₁ := hno' b.1 b.2 (fun h ↦ hb0 (Subtype.ext h))
        have ha1 : a.1 = v₁ := hno' a.1 a.2 (fun h ↦ ha0 (Subtype.ext h))
        exact Subtype.ext (ha1.trans hb1.symm)
    have hle : Nat.card U.direction ≤ 2 := by
      simpa using Nat.card_le_card_of_injective g hginj
    omega
  rcases hex_z with ⟨v₂, hv₂, hv₂0, hv₁₂⟩
  let y := v₁ +ᵥ x
  let z := v₂ +ᵥ x
  have hyU : y ∈ U := AffineSubspace.vadd_mem_of_mem_direction hv₁ hx
  have hzU : z ∈ U := AffineSubspace.vadd_mem_of_mem_direction hv₂ hx
  have hxyU : x + y + z ∈ U := by
    have hsum : x + y + z = (v₁ + v₂) +ᵥ x := by
      simp only [y, z, vadd_eq_add]
      linear_combination x * (two_eq_zero_char_two (F := F))
    rw [hsum]
    exact AffineSubspace.vadd_mem_of_mem_direction (U.direction.add_mem hv₁ hv₂) hx
  have hxy : x ≠ y := fun h ↦ hv₁0 (by dsimp [y, vadd_eq_add] at h; linear_combination -h)
  have hxz : x ≠ z := fun h ↦ hv₂0 (by dsimp [z, vadd_eq_add] at h; linear_combination -h)
  have hyz : y ≠ z := fun h ↦ hv₁₂ (by
    dsimp [y, z, vadd_eq_add] at h
    exact (add_right_cancel h).symm)
  have hV_sub : {f x, f y, f z, f (x + y + z)} ⊆ (V : Set F) := by
    intro w hw
    rw [hV]
    rcases hw with rfl | rfl | rfl | rfl
    · exact ⟨x, hx, rfl⟩
    · exact ⟨y, hyU, rfl⟩
    · exact ⟨z, hzU, rfl⟩
    · exact ⟨x + y + z, hxyU, rfl⟩
  have hV_eq : (V : Set F) = {f x, f y, f z, f (x + y + z)} := by
    classical
    have hsub_fin : ({f x, f y, f z, f (x + y + z)} : Finset F) ⊆
        (Set.toFinite (V : Set F)).toFinset := fun w hw ↦ by
      rw [Set.Finite.mem_toFinset, SetLike.mem_coe]
      exact hV_sub (by simpa using hw)
    have hne_xy : f x ≠ f y := fun h ↦ hxy (hinjOn hx hyU h)
    have hne_xz : f x ≠ f z := fun h ↦ hxz (hinjOn hx hzU h)
    have hne_x4 : f x ≠ f (x + y + z) := fun h ↦ hv₁₂ (by
      have heq := hinjOn hx hxyU h
      dsimp [y, z, vadd_eq_add] at heq
      linear_combination -heq - (v₁ + x) * (two_eq_zero_char_two (F := F)))
    have hne_yz : f y ≠ f z := fun h ↦ hyz (hinjOn hyU hzU h)
    have hne_y4 : f y ≠ f (x + y + z) := fun h ↦ hv₂0 (by
      have heq := hinjOn hyU hxyU h
      dsimp [y, z, vadd_eq_add] at heq
      linear_combination -heq - x * (two_eq_zero_char_two (F := F)))
    have hne_z4 : f z ≠ f (x + y + z) := fun h ↦ hv₁0 (by
      have heq := hinjOn hzU hxyU h
      dsimp [y, z, vadd_eq_add] at heq
      linear_combination -heq - x * (two_eq_zero_char_two (F := F)))
    have hcard4 : ({f x, f y, f z, f (x + y + z)} : Finset F).card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hne_z4]
      · simp [hne_yz, hne_y4]
      · simp [hne_xy, hne_xz, hne_x4]
    have hVfin_card : (Set.toFinite (V : Set F)).toFinset.card = 4 := by
      let _ := Fintype.ofFinite F
      rw [Set.Finite.card_toFinset, ← Nat.card_eq_fintype_card]
      exact hV4
    have hfin_eq : ({f x, f y, f z, f (x + y + z)} : Finset F) =
        (Set.toFinite (V : Set F)).toFinset :=
      Finset.eq_of_subset_of_card_le hsub_fin (by omega)
    ext w
    have hmem := Finset.ext_iff.mp hfin_eq w
    simpa [Set.Finite.mem_toFinset] using hmem.symm
  have hsumV : ∑ w ∈ (Set.toFinite (V : Set F)).toFinset, w = 0 :=
    sum_affineSubspace_eq_zero V (by omega)
  classical
  have hVfin : (Set.toFinite (V : Set F)).toFinset = {f x, f y, f z, f (x + y + z)} := by
    ext w; simp [hV_eq]
  rw [hVfin] at hsumV
  have hne1 : f x ∉ ({f y, f z, f (x + y + z)} : Finset F) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨fun h ↦ hxy (hinjOn hx hyU h), fun h ↦ hxz (hinjOn hx hzU h), fun h ↦ hv₁₂ (by
      have heq := hinjOn hx hxyU h
      dsimp [y, z, vadd_eq_add] at heq
      linear_combination -heq - (v₁ + x) * (two_eq_zero_char_two (F := F)))⟩
  have hne2 : f y ∉ ({f z, f (x + y + z)} : Finset F) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨fun h ↦ hyz (hinjOn hyU hzU h), fun h ↦ hv₂0 (by
      have heq := hinjOn hyU hxyU h
      dsimp [y, z, vadd_eq_add] at heq
      linear_combination -heq - x * (two_eq_zero_char_two (F := F)))⟩
  have hne3 : f z ∉ ({f (x + y + z)} : Finset F) := by
    simp only [Finset.mem_singleton]
    intro h
    apply hv₁0
    have heq := hinjOn hzU hxyU h
    dsimp [y, z, vadd_eq_add] at heq
    linear_combination -heq - x * (two_eq_zero_char_two (F := F))
  rw [Finset.sum_insert hne1, Finset.sum_insert hne2, Finset.sum_insert hne3,
    Finset.sum_singleton] at hsumV
  have hf_sum : f x + f y + f z + f (x + y + z) = 0 := by linear_combination hsumV
  rw [Function.isAPN_iff_add_eq_zero (fun x ↦ add_self_char_two x)
    (fun y ↦ add_self_char_two y)] at hapn
  rcases (hapn x y z).mp hf_sum with h | h | h
  · exact hxy h
  · exact hxz h
  · exact hyz h

/-- **Section 1 (`main.tex:163`, sharp repair)**: for an *injective* function $f : F \to F$,
$f(U)$ is never an affine $\mathbb{F}_2$-subspace for any $2$-dimensional affine
$\mathbb{F}_2$-subspace $U \subseteq F$ if and only if $f$ is an APN function. -/
theorem not_affine_image_isFlatOfDim_two_iff_isAPN_of_injective {F : Type*} [Field F] [Finite F]
    [Algebra (ZMod 2) F] {f : F → F} (hinj : Function.Injective f) :
    (∀ U : AffineSubspace (ZMod 2) F, U.IsFlatOfDim 2 →
      ¬ ∃ V : AffineSubspace (ZMod 2) F, (V : Set F) = f '' (U : Set F)) ↔
      Function.IsAPN f := by
  refine ⟨isAPN_of_not_affine_image_isFlatOfDim_two, fun hapn U hU ⟨V, hV⟩ ↦ ?_⟩
  have hcardU : Nat.card U = 4 := by
    rw [AffineSubspace.natCard_eq_pow_finrank_direction hU.nonempty,
      hU.finrank_direction, Nat.card_zmod]
    rfl
  have hVne : (V : Set F).Nonempty := by
    rcases hU.nonempty with ⟨x, hx⟩
    rw [hV]
    exact ⟨f x, ⟨x, hx, rfl⟩⟩
  have hcardV : Nat.card V = 4 := by
    have h1 : Nat.card V = Nat.card ↥(V : Set F) := rfl
    rw [h1, hV, Nat.card_image_of_injective hinj]
    exact hcardU
  have hpow := AffineSubspace.natCard_eq_pow_finrank_direction hVne
  rw [hcardV, Nat.card_zmod] at hpow
  have hlt2 : ¬ Module.finrank (ZMod 2) V.direction < 2 := fun hlt ↦ by
    have : 2 ^ Module.finrank (ZMod 2) V.direction < 2 ^ 2 :=
      Nat.pow_lt_pow_right (by decide) hlt
    omega
  have hgt2 : ¬ 2 < Module.finrank (ZMod 2) V.direction := fun hgt ↦ by
    have : 2 ^ 2 < 2 ^ Module.finrank (ZMod 2) V.direction :=
      Nat.pow_lt_pow_right (by decide) hgt
    omega
  have hVflat : V.IsFlatOfDim 2 := (AffineSubspace.isFlatOfDim_iff).mpr ⟨hVne, by omega⟩
  exact not_twoFlat_image_isFlatOfDim_two_of_isAPN hapn hU ⟨V, hVflat, hV⟩

/-- **Section 1 (`main.tex:163`, Case-1 counterexample)**: without injectivity, an APN function
need not map every $2$-dimensional affine $\mathbb{F}_2$-subspace to a non-affine set. Over
$\mathbb{F}_{2^4}$, $f(x) = x^3$ is APN (`FiniteField.isAPN_cube`), yet maps the $2$-dimensional
affine subspace $U = \mathbb{F}_{2^2}$ ($2 < |U| = 4 < 16$) onto the $1$-dimensional affine
subspace $\{0, 1\}$. -/
theorem apn_two_flat_converse_counterexample :
    ∃ (U : AffineSubspace (ZMod 2) (GaloisField 2 4)),
      Function.IsAPN (fun x : GaloisField 2 4 ↦ x ^ 3) ∧
        U.IsFlatOfDim 2 ∧
        2 < Nat.card U ∧
        Nat.card U < Nat.card (GaloisField 2 4) ∧
        ∃ V : AffineSubspace (ZMod 2) (GaloisField 2 4),
          (V : Set (GaloisField 2 4)) = (fun x : GaloisField 2 4 ↦ x ^ 3) '' (U : Set _) := by
  let _ : CharP (GaloisField 2 4) 2 :=
    ⟨fun n ↦ by
      rw [← map_natCast (algebraMap (ZMod 2) (GaloisField 2 4)),
        ← map_zero (algebraMap (ZMod 2) (GaloisField 2 4)),
        (algebraMap (ZMod 2) (GaloisField 2 4)).injective.eq_iff, ZMod.natCast_eq_zero_iff]⟩
  let E := IntermediateField.frobeniusPow (ZMod 2) (GaloisField 2 4) 2
  let U : AffineSubspace (ZMod 2) (GaloisField 2 4) := E.toSubmodule.toAffineSubspace
  have hdvd : 2 ∣ Module.finrank (ZMod 2) (GaloisField 2 4) := by
    rw [GaloisField.finrank 2 (by decide : 4 ≠ 0)]
    decide
  have hflat : U.IsFlatOfDim 2 := by
    rw [AffineSubspace.isFlatOfDim_toAffineSubspace]
    exact IntermediateField.finrank_frobeniusPow_of_dvd hdvd
  have hcardU : Nat.card U = 4 := by
    change Nat.card ↥(E : Set (GaloisField 2 4)) = 4
    have hsub : Nat.card ↥(E : Set (GaloisField 2 4)) = Nat.card ↥E := rfl
    rw [hsub, IntermediateField.natCard_frobeniusPow_of_dvd hdvd, Nat.card_zmod]
    rfl
  have hcardF : Nat.card (GaloisField 2 4) = 16 := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2) (V := GaloisField 2 4), Nat.card_zmod,
      GaloisField.finrank 2 (by decide : 4 ≠ 0)]
    rfl
  refine ⟨U, FiniteField.isAPN_cube, hflat, by omega, by omega,
    affineSpan (ZMod 2) {(0 : GaloisField 2 4), 1}, ?_⟩
  rw [(isFlatOfDim_one_pair_char_two (zero_ne_one : (0 : GaloisField 2 4) ≠ 1)).1]
  ext y
  rw [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun hy ↦ ?_, ?_⟩
  · rcases hy with rfl | rfl
    · exact ⟨0, E.zero_mem, by norm_num⟩
    · exact ⟨1, E.one_mem, by norm_num⟩
  · rintro ⟨x, hxU, rfl⟩
    have hxE : x ∈ E := hxU
    rw [IntermediateField.mem_frobeniusPow, Nat.card_zmod] at hxE
    have hfac : x * (x ^ 3 - 1) = 0 := by
      have h1 : x * (x ^ 3 - 1) = x ^ 4 - x := by ring
      rw [h1, show x ^ 4 = x ^ (2 ^ 2) by rfl, hxE, sub_self]
    rcases mul_eq_zero.mp hfac with rfl | h3
    · left; norm_num
    · right; exact sub_eq_zero.mp h3

end Papers.arxiv_2206_14980
