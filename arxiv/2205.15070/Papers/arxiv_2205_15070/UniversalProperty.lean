module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Anbarloei, "Krasner (m,n)-hyperring of
   fractions", arXiv:2205.15070, https://arxiv.org/abs/2205.15070. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_15070.Localization

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators

/-!
# Universal Property and Domain Results for Krasner $(m, n)$-Hyperrings of Fractions

This module formalizes the remaining Section 3 results of M. Anbarloei, *"Krasner $(m,n)$-hyperring
of fractions"* (`arXiv:2205.15070`, dated 2022-05-30 in `SOURCE_LICENSE.txt`), under standard Lean
axioms:

- **Properties of the natural localization map** (`theorem_13_part1`, `naturalMapHom_inv_eq`,
  `theorem_13_part2`, `theorem_13_part3`): every element of `S` maps to an invertible element with
  inverse `1 / s`, kernel characterization for `naturalMapHom S r = 0`, and fraction decomposition
  `r / s = mulN (φ r, (φ s)⁻¹, 1, …, 1)`.
- **Universal property** (`liftOfInvertible`, `liftOfInvertible_mkFrac`, `liftOfInvertible_comp`,
  `liftOfInvertible_unique`, `theorem_14`): any homomorphism `k : R₁ → R₂` mapping every `s ∈ S`
  to an invertible element factors uniquely through `naturalMapHom S` via `h (r / s) =
  (k r ⊙ (k s)⁻¹) ⊙ k 1`, valid unconditionally without assuming `k 0 = 0` or `k 1 = 1`.
- **Isomorphism criterion** (`equivOfCriteria`, `corollary_1361`): exact three-condition
  characterization of when `S⁻¹R₁ ≅ R₂` compatibly with `naturalMapHom S`.
- **Preservation of hyperintegral domains and hyperfield of fractions** (`theorem_1362`,
  `theorem_15`): localization preserves `IsHyperIntegralDomain` (including the degenerate case
  `0 ∈ S`), and localizing a nontrivial hyperintegral domain at `R \ {0}` makes every nonzero
  element invertible.
-/

public section

namespace Papers.arxiv_2205_15070

open NAryHyperstructure

/-! ### Properties of the Natural Localization Homomorphism -/

section NaturalMapProperties
variable {R : Type*} {m n : ℕ} [CommKrasnerNAryHyperring R m n]

private lemma naturalMapHom_mul2_one_over (S : NAryMultSubset R m n) (s : S) :
    mul2 (m := m) (n := n) (naturalMapHom S s.1) (mkFrac S 1 s) = 1 := by
  rw [naturalMapHom_apply, mul2_mkFrac, mul2_one]
  have hd : (⟨mul2 (m := m) (n := n) (1 : R) s.1, S.mul2_mem S.one_mem s.2⟩ : S) = s :=
    Subtype.ext (one_mul2 s.1)
  rw [hd]
  exact (lemma_11_part3 S s).1.trans (lemma_11_part3 S s).2

/-- Every element `s ∈ S` maps under `naturalMapHom S` to an invertible element of
`HyperringFrac R m n S`. -/
theorem theorem_13_part1 (S : NAryMultSubset R m n) (s : S) :
    IsInvertible (m := m) (n := n) (naturalMapHom S s.1) :=
  isInvertible_iff_mul2.mpr ⟨mkFrac S 1 s, naturalMapHom_mul2_one_over S s⟩

/-- The multiplicative inverse of `naturalMapHom S s.1` in `HyperringFrac R m n S` is `1 / s`. -/
theorem naturalMapHom_inv_eq (S : NAryMultSubset R m n) (s : S) :
    (theorem_13_part1 S s).inv = mkFrac S 1 s :=
  ((theorem_13_part1 S s).eq_inv_of_mul2_eq_one (naturalMapHom_mul2_one_over S s)).symm

/-- If `naturalMapHom S r = 0`, then some `t ∈ S` satisfies `mulN (t, r, 1, …, 1) = 0`. -/
theorem theorem_13_part2 (S : NAryMultSubset R m n) (r : R) :
    naturalMapHom S r = 0 →
      ∃ t ∈ S, HasNAryMul.mulN (NAryTuple.pair
        (KrasnerNAryHyperring.two_le_mul (R := R) (m := m) (n := n)) t r 1) = 0 := by
  rw [naturalMapHom_apply]
  exact lemma_11_part2.mp

/-- Every fraction decomposes as `r / s = mulN (φ r, (φ s)⁻¹, 1, …, 1)`. -/
theorem theorem_13_part3 (S : NAryMultSubset R m n) (r : R) (s : S) :
    mkFrac S r s = HasNAryMul.mulN (NAryTuple.pair
      (KrasnerNAryHyperring.two_le_mul (R := HyperringFrac R m n S) (m := m) (n := n))
      (naturalMapHom S r) (theorem_13_part1 S s).inv 1) := by
  rw [← mul2_def (m := m) (n := n), naturalMapHom_apply, naturalMapHom_inv_eq, mul2_mkFrac,
    mul2_one]
  have hd : (⟨mul2 (m := m) (n := n) (1 : R) s.1, S.mul2_mem S.one_mem s.2⟩ : S) = s :=
    Subtype.ext (one_mul2 s.1)
  rw [hd]

end NaturalMapProperties

/-! ### Universal Property of the Hyperring of Fractions -/

section UniversalProperty
variable {R₁ R₂ : Type*} {m n : ℕ}
variable [CommKrasnerNAryHyperring R₁ m n] [CommKrasnerNAryHyperring R₂ m n]

private lemma mul2_haddN_eq {R : Type*} [CommKrasnerNAryHyperring R m n]
    (a : R) (v : Fin m → R) :
    (mul2 (m := m) (n := n) a ·) '' HasNAryHyperAdd.haddN v =
      HasNAryHyperAdd.haddN (fun i ↦ mul2 (m := m) (n := n) a (v i)) := by
  have hn := KrasnerNAryHyperring.two_le_mul (R := R) (m := m) (n := n)
  have hdist := NAryHyperop.isDistributive_iff.mp
    (KrasnerNAryHyperring.mulN_haddN (R := R) (m := m) (n := n))
    ⟨1, by omega⟩ (NAryTuple.pair hn a 0 1) v
  have hfun :
      (fun y ↦ HasNAryMul.mulN (Function.update (NAryTuple.pair hn a 0 1) ⟨1, by omega⟩ y)) =
        (mul2 (m := m) (n := n) a ·) := by
    funext y; simp [mul2_def]
  rw [hfun] at hdist
  simpa only [NAryTuple.update_pair_one, ← mul2_def] using hdist

private lemma k_mul2_binary (k : NAryHyperringHom R₁ R₂ m n)
    (hk1 : IsInvertible (m := m) (n := n) (k 1)) (a b : R₁) :
    BinarySlice.mk (m := m) (n := n) (k (mul2 (m := m) (n := n) a b)) =
      BinarySlice.mk (k a) * BinarySlice.mk (k b) * BinarySlice.mk hk1.inv :=
  BinarySlice.ext (k.map_mul2_of_invertible_one hk1 a b)

private lemma k_finset_prod_binary {ι : Type*} (k : NAryHyperringHom R₁ R₂ m n)
    (hk1 : IsInvertible (m := m) (n := n) (k 1)) (t : Finset ι) (ht : t.Nonempty) (f : ι → R₁) :
    BinarySlice.mk (m := m) (n := n)
        (k (∏ i ∈ t, BinarySlice.mk (m := m) (n := n) (f i)).val) =
      (∏ i ∈ t, BinarySlice.mk (m := m) (n := n) (k (f i))) *
        (BinarySlice.mk (m := m) (n := n) hk1.inv) ^ (t.card - 1) := by
  classical
  induction t using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty ht).elim
  | insert a u ha ih =>
    by_cases hu : u.Nonempty
    · rw [Finset.prod_insert ha, BinarySlice.val_mul, BinarySlice.val_mk,
        k_mul2_binary k hk1, ih hu, Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
      have hpos : 1 ≤ u.card := Finset.card_pos.mpr hu
      have hexp : u.card + 1 - 1 = (u.card - 1) + 1 := by omega
      rw [hexp, pow_succ]
      ac_rfl
    · rw [Finset.not_nonempty_iff_eq_empty.mp hu]
      simp

private lemma liftOfInvertible_wellDefined (S : NAryMultSubset R₁ m n)
    (k : NAryHyperringHom R₁ R₂ m n) (hk : ∀ s : S, IsInvertible (m := m) (n := n) (k s.1))
    {p q : R₁ × S} (hpq : fracRel S p q) :
    mul2 (m := m) (n := n) (mul2 (m := m) (n := n) (k p.1) (hk p.2).inv) (k 1) =
      mul2 (m := m) (n := n) (mul2 (m := m) (n := n) (k q.1) (hk q.2).inv) (k 1) := by
  obtain ⟨t, ht, heq⟩ := fracRel_iff_mul2.mp hpq
  have hk1 : IsInvertible (m := m) (n := n) (k 1) := hk ⟨1, S.one_mem⟩
  have hkt : BinarySlice.mk (m := m) (n := n) (k t) * BinarySlice.mk (hk ⟨t, ht⟩).inv = 1 :=
    BinarySlice.ext (hk ⟨t, ht⟩).mul2_inv
  have hks1 : BinarySlice.mk (m := m) (n := n) (k p.2.1) * BinarySlice.mk (hk p.2).inv = 1 :=
    BinarySlice.ext (hk p.2).mul2_inv
  have hks2 : BinarySlice.mk (m := m) (n := n) (k q.2.1) * BinarySlice.mk (hk q.2).inv = 1 :=
    BinarySlice.ext (hk q.2).mul2_inv
  have hk1_inv : BinarySlice.mk (m := m) (n := n) (k 1) * BinarySlice.mk hk1.inv = 1 :=
    BinarySlice.ext hk1.mul2_inv
  have hkeq :
      BinarySlice.mk (m := m) (n := n)
          (k (mul2 (m := m) (n := n) t (mul2 (m := m) (n := n) p.1 q.2.1))) =
        BinarySlice.mk (m := m) (n := n)
          (k (mul2 (m := m) (n := n) t (mul2 (m := m) (n := n) q.1 p.2.1))) :=
    BinarySlice.ext (congrArg k heq)
  rw [k_mul2_binary k hk1, k_mul2_binary k hk1, k_mul2_binary k hk1, k_mul2_binary k hk1] at hkeq
  let b : R₂ → BinarySlice R₂ m n := BinarySlice.mk
  change b (k t) * (b (k p.1) * b (k q.2.1) * b hk1.inv) * b hk1.inv =
    b (k t) * (b (k q.1) * b (k p.2.1) * b hk1.inv) * b hk1.inv at hkeq
  let c : BinarySlice R₂ m n := b (hk ⟨t, ht⟩).inv * b (hk p.2).inv * b (hk q.2).inv *
    (b (k 1) * b (k 1) * b (k 1))
  have hmul := congrArg (· * c) hkeq
  have hlhs :
      b (k t) * (b (k p.1) * b (k q.2.1) * b hk1.inv) * b hk1.inv * c =
        b (k p.1) * b (hk p.2).inv * b (k 1) := by
    dsimp only [c]
    calc b (k t) * (b (k p.1) * b (k q.2.1) * b hk1.inv) * b hk1.inv *
          (b (hk ⟨t, ht⟩).inv * b (hk p.2).inv * b (hk q.2).inv * (b (k 1) * b (k 1) * b (k 1)))
      _ = (b (k t) * b (hk ⟨t, ht⟩).inv) * (b (k q.2.1) * b (hk q.2).inv) *
            (b (k 1) * b hk1.inv) * (b (k 1) * b hk1.inv) *
            (b (k p.1) * b (hk p.2).inv * b (k 1)) := by ac_rfl
      _ = b (k p.1) * b (hk p.2).inv * b (k 1) := by
            rw [hkt, hks2, hk1_inv, one_mul, one_mul, one_mul, one_mul]
  have hrhs :
      b (k t) * (b (k q.1) * b (k p.2.1) * b hk1.inv) * b hk1.inv * c =
        b (k q.1) * b (hk q.2).inv * b (k 1) := by
    dsimp only [c]
    calc b (k t) * (b (k q.1) * b (k p.2.1) * b hk1.inv) * b hk1.inv *
          (b (hk ⟨t, ht⟩).inv * b (hk p.2).inv * b (hk q.2).inv * (b (k 1) * b (k 1) * b (k 1)))
      _ = (b (k t) * b (hk ⟨t, ht⟩).inv) * (b (k p.2.1) * b (hk p.2).inv) *
            (b (k 1) * b hk1.inv) * (b (k 1) * b hk1.inv) *
            (b (k q.1) * b (hk q.2).inv * b (k 1)) := by ac_rfl
      _ = b (k q.1) * b (hk q.2).inv * b (k 1) := by
            rw [hkt, hks1, hk1_inv, one_mul, one_mul, one_mul, one_mul]
  rw [hlhs, hrhs] at hmul
  exact congrArg BinarySlice.val hmul

private noncomputable def liftFun (S : NAryMultSubset R₁ m n)
    (k : NAryHyperringHom R₁ R₂ m n) (hk : ∀ s : S, IsInvertible (m := m) (n := n) (k s.1))
    (x : HyperringFrac R₁ m n S) : R₂ :=
  let r := Classical.choose (mkFrac_surjective S x)
  let s := Classical.choose (Classical.choose_spec (mkFrac_surjective S x))
  mul2 (m := m) (n := n) (mul2 (m := m) (n := n) (k r) (hk s).inv) (k 1)

private lemma liftFun_mkFrac (S : NAryMultSubset R₁ m n)
    (k : NAryHyperringHom R₁ R₂ m n) (hk : ∀ s : S, IsInvertible (m := m) (n := n) (k s.1))
    (r : R₁) (s : S) :
    liftFun S k hk (mkFrac S r s) =
      mul2 (m := m) (n := n) (mul2 (m := m) (n := n) (k r) (hk s).inv) (k 1) := by
  dsimp only [liftFun]
  have hrep : mkFrac S (Classical.choose (mkFrac_surjective S (mkFrac S r s)))
      (Classical.choose (Classical.choose_spec (mkFrac_surjective S (mkFrac S r s)))) =
      mkFrac S r s :=
    Classical.choose_spec (Classical.choose_spec (mkFrac_surjective S (mkFrac S r s)))
  exact liftOfInvertible_wellDefined S k hk (mkFrac_eq_iff.mp hrep)

private lemma liftFun_map_haddN (S : NAryMultSubset R₁ m n)
    (k : NAryHyperringHom R₁ R₂ m n) (hk : ∀ s : S, IsInvertible (m := m) (n := n) (k s.1))
    (x : Fin m → HyperringFrac R₁ m n S) :
    liftFun S k hk '' HasNAryHyperAdd.haddN x =
      HasNAryHyperAdd.haddN (liftFun S k hk ∘ x) := by
  have hm := CanonicalNAryHypergroup.two_le (H := R₁) (m := m)
  have hrep : ∀ i : Fin m, ∃ (r : R₁) (s : S), mkFrac S r s = x i :=
    fun i ↦ mkFrac_surjective S (x i)
  choose r s hrs using hrep
  have hx : x = fun i ↦ mkFrac S (r i) (s i) := funext fun i ↦ (hrs i).symm
  rw [hx, haddN_mkFrac]
  let d : S := ⟨(∏ j : Fin m, BinarySlice.mk (m := m) (n := n) (s j).1).val,
    S.finset_prod_mem Finset.univ fun j _ ↦ (s j).2⟩
  let u : Fin m → R₁ := fun i ↦ mul2 (m := m) (n := n) (r i)
    (∏ j ∈ Finset.univ.erase i, BinarySlice.mk (m := m) (n := n) (s j).1).val
  let c : R₂ := mul2 (m := m) (n := n) (hk d).inv (k 1)
  have hcomp :
      liftFun S k hk '' ((fun w ↦ mkFrac S w d) '' HasNAryHyperAdd.haddN u) =
        (mul2 (m := m) (n := n) c ·) '' (k '' HasNAryHyperAdd.haddN u) := by
    rw [Set.image_image, Set.image_image]
    congr 1; funext w
    rw [liftFun_mkFrac, mul2_assoc, mul2_comm (k w)]
  rw [hcomp, k.map_haddN, mul2_haddN_eq]
  congr 1; funext i
  simp only [Function.comp_apply, liftFun_mkFrac]
  have hk1 : IsInvertible (m := m) (n := n) (k 1) := hk ⟨1, S.one_mem⟩
  let b : R₂ → BinarySlice R₂ m n := BinarySlice.mk
  have hkd : b (k d.1) * b (hk d).inv = 1 := BinarySlice.ext (hk d).mul2_inv
  have hks : b (k (s i).1) * b (hk (s i)).inv = 1 := BinarySlice.ext (hk (s i)).mul2_inv
  have hne_univ : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hne_erase : (Finset.univ.erase i : Finset (Fin m)).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin]
    omega
  have hkd_prod : b (k d.1) =
      (∏ j : Fin m, b (k (s j).1)) * (b hk1.inv) ^ (m - 1) := by
    simpa [d, b, Finset.card_univ, Fintype.card_fin] using
      k_finset_prod_binary k hk1 Finset.univ hne_univ (fun j : Fin m ↦ (s j).1)
  have hkerase_prod :
      b (k (∏ j ∈ Finset.univ.erase i, BinarySlice.mk (m := m) (n := n) (s j).1).val) =
        (∏ j ∈ Finset.univ.erase i, b (k (s j).1)) * (b hk1.inv) ^ (m - 2) := by
    have hcard : (Finset.univ.erase i : Finset (Fin m)).card - 1 = m - 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      omega
    have h := k_finset_prod_binary k hk1 (Finset.univ.erase i) hne_erase (fun j : Fin m ↦ (s j).1)
    rwa [hcard] at h
  have hku : b (k (u i)) =
      b (k (r i)) * (∏ j ∈ Finset.univ.erase i, b (k (s j).1)) * (b hk1.inv) ^ (m - 1) := by
    have h1 : b (k (u i)) =
        b (k (r i)) *
          b (k (∏ j ∈ Finset.univ.erase i, BinarySlice.mk (m := m) (n := n) (s j).1).val) *
          b hk1.inv := k_mul2_binary k hk1 _ _
    rw [h1, hkerase_prod]
    have hexp : m - 2 + 1 = m - 1 := by omega
    rw [← hexp, pow_succ]
    ac_rfl
  have hprod_split : (∏ j : Fin m, b (k (s j).1)) =
      b (k (s i).1) * ∏ j ∈ Finset.univ.erase i, b (k (s j).1) :=
    (Finset.mul_prod_erase Finset.univ (fun j ↦ b (k (s j).1)) (Finset.mem_univ i)).symm
  have hprod_eq : b (k d.1) * b (k (r i)) * b (hk (s i)).inv = b (k (u i)) := by
    rw [hkd_prod, hprod_split, hku]
    calc (b (k (s i).1) * ∏ j ∈ Finset.univ.erase i, b (k (s j).1)) * (b hk1.inv) ^ (m - 1) *
          b (k (r i)) * b (hk (s i)).inv
      _ = (b (k (s i).1) * b (hk (s i)).inv) *
            (b (k (r i)) * (∏ j ∈ Finset.univ.erase i, b (k (s j).1)) *
              (b hk1.inv) ^ (m - 1)) := by ac_rfl
      _ = b (k (r i)) * (∏ j ∈ Finset.univ.erase i, b (k (s j).1)) * (b hk1.inv) ^ (m - 1) := by
            rw [hks, one_mul]
  refine congrArg BinarySlice.val (show b (hk d).inv * b (k 1) * b (k (u i)) =
      b (k (r i)) * b (hk (s i)).inv * b (k 1) from ?_)
  calc b (hk d).inv * b (k 1) * b (k (u i))
    _ = b (hk d).inv * b (k 1) * (b (k d.1) * b (k (r i)) * b (hk (s i)).inv) := by
          rw [← hprod_eq]
    _ = (b (k d.1) * b (hk d).inv) * (b (k (r i)) * b (hk (s i)).inv * b (k 1)) := by ac_rfl
    _ = b (k (r i)) * b (hk (s i)).inv * b (k 1) := by rw [hkd, one_mul]

private lemma liftFun_map_mulN (S : NAryMultSubset R₁ m n)
    (k : NAryHyperringHom R₁ R₂ m n) (hk : ∀ s : S, IsInvertible (m := m) (n := n) (k s.1))
    (x : Fin n → HyperringFrac R₁ m n S) :
    liftFun S k hk (HasNAryMul.mulN x) = HasNAryMul.mulN (liftFun S k hk ∘ x) := by
  have hrep : ∀ i : Fin n, ∃ (r : R₁) (s : S), mkFrac S r s = x i :=
    fun i ↦ mkFrac_surjective S (x i)
  choose r s hrs using hrep
  have hx : x = fun i ↦ mkFrac S (r i) (s i) := funext fun i ↦ (hrs i).symm
  rw [hx, mulN_mkFrac, liftFun_mkFrac]
  have hcomp : liftFun S k hk ∘ (fun i ↦ mkFrac S (r i) (s i)) =
      fun i ↦ mul2 (m := m) (n := n) (mul2 (m := m) (n := n) (k (r i)) (hk (s i)).inv) (k 1) := by
    funext i; exact liftFun_mkFrac S k hk (r i) (s i)
  rw [hcomp]
  let rs : S := ⟨HasNAryMul.mulN (fun i ↦ (s i).1), S.mulN_mem fun i ↦ (s i).2⟩
  let b : R₂ → BinarySlice R₂ m n := BinarySlice.mk
  have hkr : b (k (HasNAryMul.mulN r)) = ∏ i : Fin n, b (k (r i)) := by
    rw [k.map_mulN, mulN_eq_finset_prod (m := m) (n := n)]; rfl
  have hks_prod : b (k rs.1) = ∏ i : Fin n, b (k (s i).1) := by
    dsimp only [rs]; rw [k.map_mulN, mulN_eq_finset_prod (m := m) (n := n)]; rfl
  have hinv_prod : b (hk rs).inv = ∏ i : Fin n, b (hk (s i)).inv := by
    have h1 : (∏ i : Fin n, b (k (s i).1)) * (∏ i : Fin n, b (hk (s i)).inv) = 1 := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun i _ ↦ BinarySlice.ext (hk (s i)).mul2_inv
    rw [← hks_prod] at h1
    exact BinarySlice.ext
      ((hk rs).eq_inv_of_mul2_eq_one (congrArg BinarySlice.val h1)).symm
  rw [mulN_eq_finset_prod (R := R₂) (m := m) (n := n)]
  refine congrArg BinarySlice.val (show b (k (HasNAryMul.mulN r)) * b (hk rs).inv * b (k 1) =
      ∏ i : Fin n, (b (k (r i)) * b (hk (s i)).inv * b (k 1)) from ?_)
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, k.map_one_pow_n, hkr, hinv_prod]

/-- The unique extension homomorphism `h : S⁻¹R₁ → R₂` induced by `k : R₁ → R₂` when `k s` is
invertible for every `s ∈ S`, given on fractions by `h (r / s) = (k r ⊙ (k s)⁻¹) ⊙ k 1`. -/
noncomputable def liftOfInvertible (S : NAryMultSubset R₁ m n)
    (k : NAryHyperringHom R₁ R₂ m n)
    (hk : ∀ s : S, IsInvertible (m := m) (n := n) (k s.1)) :
    NAryHyperringHom (HyperringFrac R₁ m n S) R₂ m n where
  toFun := liftFun S k hk
  map_haddN' := liftFun_map_haddN S k hk
  map_mulN' := liftFun_map_mulN S k hk

/-- Explicit evaluation of `liftOfInvertible S k hk` on a fraction `mkFrac S r s`. -/
@[simp] theorem liftOfInvertible_mkFrac (S : NAryMultSubset R₁ m n)
    (k : NAryHyperringHom R₁ R₂ m n)
    (hk : ∀ s : S, IsInvertible (m := m) (n := n) (k s.1)) (r : R₁) (s : S) :
    liftOfInvertible S k hk (mkFrac S r s) =
      mul2 (m := m) (n := n) (mul2 (m := m) (n := n) (k r) (hk s).inv) (k 1) :=
  liftFun_mkFrac S k hk r s

/-- The universal lift `liftOfInvertible S k hk` satisfies `h ∘ φ = k`. -/
@[simp] theorem liftOfInvertible_comp (S : NAryMultSubset R₁ m n)
    (k : NAryHyperringHom R₁ R₂ m n)
    (hk : ∀ s : S, IsInvertible (m := m) (n := n) (k s.1)) :
    (liftOfInvertible S k hk).comp (naturalMapHom S) = k := by
  ext r
  rw [NAryHyperringHom.comp_apply, naturalMapHom_apply, liftOfInvertible_mkFrac, mul2_assoc,
    (hk ⟨1, S.one_mem⟩).inv_mul2, mul2_one]

/-- Uniqueness of the homomorphism `h : S⁻¹R₁ → R₂` satisfying `h ∘ φ = k`. -/
theorem liftOfInvertible_unique (S : NAryMultSubset R₁ m n)
    (k : NAryHyperringHom R₁ R₂ m n)
    (hk : ∀ s : S, IsInvertible (m := m) (n := n) (k s.1)) :
    ∀ h' : NAryHyperringHom (HyperringFrac R₁ m n S) R₂ m n,
      h'.comp (naturalMapHom S) = k → h' = liftOfInvertible S k hk := by
  intro h' hh'
  have hk1 : IsInvertible (m := m) (n := n) (k 1) := hk ⟨1, S.one_mem⟩
  have hh'phi : ∀ r : R₁, h' (naturalMapHom S r) = k r := fun r ↦ by
    have := DFunLike.congr_fun hh' r
    simpa only [NAryHyperringHom.comp_apply] using this
  have hh'1 : h' 1 = k 1 := by
    rw [← naturalMapHom_one S]; exact hh'phi 1
  have hh'1_inv : IsInvertible (m := m) (n := n) (h' 1) := by
    rw [hh'1]; exact hk1
  have hh'1_inv_eq : hh'1_inv.inv = hk1.inv := hh'1_inv.inv_eq_of_eq hk1 hh'1
  ext x
  obtain ⟨r, s, rfl⟩ := mkFrac_surjective S x
  rw [liftOfInvertible_mkFrac]
  have h1s : h' (mkFrac S 1 s) = mul2 (m := m) (n := n) (mul2 (m := m) (n := n) (k 1) (k 1))
      (hk s).inv := by
    have hmul : mul2 (m := m) (n := n) (naturalMapHom S s.1) (mkFrac S 1 s) = 1 :=
      naturalMapHom_mul2_one_over S s
    have hmap := h'.map_mul2_of_invertible_one hh'1_inv (naturalMapHom S s.1) (mkFrac S 1 s)
    rw [hmul, hh'phi s.1, hh'1_inv_eq, hh'1] at hmap
    let b : R₂ → BinarySlice R₂ m n := BinarySlice.mk
    have hks : b (k s.1) * b (hk s).inv = 1 := BinarySlice.ext (hk s).mul2_inv
    have hk1' : b (k 1) * b hk1.inv = 1 := BinarySlice.ext hk1.mul2_inv
    have hmap' : b (k 1) = b (k s.1) * b (h' (mkFrac S 1 s)) * b hk1.inv := BinarySlice.ext hmap
    refine congrArg BinarySlice.val (show b (h' (mkFrac S 1 s)) =
        b (k 1) * b (k 1) * b (hk s).inv from ?_)
    calc b (h' (mkFrac S 1 s))
      _ = (b (k s.1) * b (hk s).inv) * (b (k 1) * b hk1.inv) * b (h' (mkFrac S 1 s)) := by
            rw [hks, hk1', one_mul, one_mul]
      _ = (b (k s.1) * b (h' (mkFrac S 1 s)) * b hk1.inv) * b (k 1) * b (hk s).inv := by ac_rfl
      _ = b (k 1) * b (k 1) * b (hk s).inv := by rw [← hmap']
  have hdecomp : mkFrac S r s = mul2 (m := m) (n := n) (naturalMapHom S r) (mkFrac S 1 s) := by
    rw [naturalMapHom_apply, mul2_mkFrac, mul2_one]
    have hd : (⟨mul2 (m := m) (n := n) (1 : R₁) s.1, S.mul2_mem S.one_mem s.2⟩ : S) = s :=
      Subtype.ext (one_mul2 s.1)
    rw [hd]
  rw [hdecomp, h'.map_mul2_of_invertible_one hh'1_inv, hh'phi r, h1s, hh'1_inv_eq]
  let b : R₂ → BinarySlice R₂ m n := BinarySlice.mk
  have hk1' : b (k 1) * b hk1.inv = 1 := BinarySlice.ext hk1.mul2_inv
  refine congrArg BinarySlice.val (show b (k r) * (b (k 1) * b (k 1) * b (hk s).inv) * b hk1.inv =
      b (k r) * b (hk s).inv * b (k 1) from ?_)
  calc b (k r) * (b (k 1) * b (k 1) * b (hk s).inv) * b hk1.inv
    _ = (b (k 1) * b hk1.inv) * (b (k r) * b (hk s).inv * b (k 1)) := by ac_rfl
    _ = b (k r) * b (hk s).inv * b (k 1) := by rw [hk1', one_mul]

/-- Universal property of `HyperringFrac R₁ m n S`: every homomorphism `k : R₁ → R₂` inverting
`S` factors uniquely through `naturalMapHom S`. -/
theorem theorem_14 (S : NAryMultSubset R₁ m n) (k : NAryHyperringHom R₁ R₂ m n)
    (hk : ∀ s : S, IsInvertible (m := m) (n := n) (k s.1)) :
    ∃! h : NAryHyperringHom (HyperringFrac R₁ m n S) R₂ m n, h.comp (naturalMapHom S) = k :=
  ⟨liftOfInvertible S k hk, liftOfInvertible_comp S k hk,
    fun h' hh' ↦ liftOfInvertible_unique S k hk h' hh'⟩

end UniversalProperty

/-! ### Isomorphism Criterion for the Hyperring of Fractions -/

section IsomorphismCriterion
variable {R₁ R₂ : Type*} {m n : ℕ}
variable [CommKrasnerNAryHyperring R₁ m n] [CommKrasnerNAryHyperring R₂ m n]

private lemma liftOfInvertible_bijective (S : NAryMultSubset R₁ m n)
    (k : NAryHyperringHom R₁ R₂ m n)
    (hi : ∀ s : S, IsInvertible (m := m) (n := n) (k s.1))
    (hii : ∀ r₁ : R₁, k r₁ = 0 →
      ∃ t ∈ S, HasNAryMul.mulN (NAryTuple.pair
        (KrasnerNAryHyperring.two_le_mul (R := R₁) (m := m) (n := n)) t r₁ 1) = 0)
    (hiii : ∀ r₂ : R₂, ∃ (r₁ : R₁) (s : S),
      r₂ = HasNAryMul.mulN (NAryTuple.pair
        (KrasnerNAryHyperring.two_le_mul (R := R₂) (m := m) (n := n)) (k r₁) (hi s).inv 1)) :
    Function.Bijective (liftOfInvertible S k hi) := by
  have hk1 : IsInvertible (m := m) (n := n) (k 1) := hi ⟨1, S.one_mem⟩
  have hk0 : k 0 = 0 := by
    obtain ⟨r₁, s, hr0⟩ := hiii 0
    have hkr0 : k r₁ = 0 := by
      rw [← mul2_def] at hr0
      calc k r₁ = mul2 (m := m) (n := n) (k r₁) 1 := (mul2_one _).symm
        _ = mul2 (m := m) (n := n) (k r₁) (mul2 (m := m) (n := n) (hi s).inv (k s.1)) := by
              rw [(hi s).inv_mul2]
        _ = mul2 (m := m) (n := n) (mul2 (m := m) (n := n) (k r₁) (hi s).inv) (k s.1) := by
              rw [mul2_assoc]
        _ = 0 := by rw [← hr0, zero_mul2]
    exact k.map_zero_of_exists_map_eq_zero ⟨r₁, hkr0⟩
  constructor
  · intro x y hxy
    obtain ⟨r₁, s₁, rfl⟩ := mkFrac_surjective S x
    obtain ⟨r₂, s₂, rfl⟩ := mkFrac_surjective S y
    rw [liftOfInvertible_mkFrac, liftOfInvertible_mkFrac] at hxy
    have hks1 : BinarySlice.mk (m := m) (n := n) (k s₁.1) * BinarySlice.mk (hi s₁).inv = 1 :=
      BinarySlice.ext (hi s₁).mul2_inv
    have hks2 : BinarySlice.mk (m := m) (n := n) (k s₂.1) * BinarySlice.mk (hi s₂).inv = 1 :=
      BinarySlice.ext (hi s₂).mul2_inv
    have hk1' : BinarySlice.mk (m := m) (n := n) (k 1) * BinarySlice.mk hk1.inv = 1 :=
      BinarySlice.ext hk1.mul2_inv
    have hxy' :
        BinarySlice.mk (m := m) (n := n) (k r₁) * BinarySlice.mk (hi s₁).inv *
            BinarySlice.mk (k 1) =
          BinarySlice.mk (m := m) (n := n) (k r₂) * BinarySlice.mk (hi s₂).inv *
            BinarySlice.mk (k 1) :=
      BinarySlice.ext hxy
    have hcross_b :
        BinarySlice.mk (m := m) (n := n) (k (mul2 (m := m) (n := n) r₁ s₂.1)) =
          BinarySlice.mk (m := m) (n := n) (k (mul2 (m := m) (n := n) r₂ s₁.1)) := by
      rw [k_mul2_binary k hk1, k_mul2_binary k hk1]
      let b : R₂ → BinarySlice R₂ m n := BinarySlice.mk
      change b (k r₁) * b (k s₂.1) * b hk1.inv = b (k r₂) * b (k s₁.1) * b hk1.inv
      calc b (k r₁) * b (k s₂.1) * b hk1.inv
        _ = (b (k r₁) * b (hi s₁).inv * b (k 1)) * (b (k s₁.1) * b (k s₂.1) * b hk1.inv *
              b hk1.inv) := by
              calc b (k r₁) * b (k s₂.1) * b hk1.inv
                _ = (b (k s₁.1) * b (hi s₁).inv) * (b (k 1) * b hk1.inv) *
                      (b (k r₁) * b (k s₂.1) * b hk1.inv) := by
                      rw [hks1, hk1', one_mul, one_mul]
                _ = (b (k r₁) * b (hi s₁).inv * b (k 1)) *
                      (b (k s₁.1) * b (k s₂.1) * b hk1.inv * b hk1.inv) := by ac_rfl
        _ = (b (k r₂) * b (hi s₂).inv * b (k 1)) * (b (k s₁.1) * b (k s₂.1) * b hk1.inv *
              b hk1.inv) := by rw [hxy']
        _ = (b (k s₂.1) * b (hi s₂).inv) * (b (k 1) * b hk1.inv) *
              (b (k r₂) * b (k s₁.1) * b hk1.inv) := by ac_rfl
        _ = b (k r₂) * b (k s₁.1) * b hk1.inv := by rw [hks2, hk1', one_mul, one_mul]
    have hcross : k (mul2 (m := m) (n := n) r₁ s₂.1) = k (mul2 (m := m) (n := n) r₂ s₁.1) :=
      congrArg BinarySlice.val hcross_b
    have h0mem : (0 : R₂) ∈ k '' add2 (m := m) (mul2 (m := m) (n := n) r₁ s₂.1)
        (-(mul2 (m := m) (n := n) r₂ s₁.1)) := by
      rw [k.map_add2_of_map_zero hk0, k.map_neg_of_map_zero hk0, zero_mem_add2_neg_iff]
      exact hcross
    rcases h0mem with ⟨w, hw, hkw0⟩
    obtain ⟨t, ht, htw0⟩ := hii w hkw0
    rw [← mul2_def] at htw0
    refine mkFrac_eq_iff_mul2.mpr ⟨t, ht, ?_⟩
    have h0mul : (0 : R₁) ∈ add2 (m := m)
        (mul2 (m := m) (n := n) t (mul2 (m := m) (n := n) r₁ s₂.1))
        (-(mul2 (m := m) (n := n) t (mul2 (m := m) (n := n) r₂ s₁.1))) := by
      rw [← mul2_neg, ← mul2_add2]
      exact ⟨w, hw, htw0⟩
    exact zero_mem_add2_neg_iff.mp h0mul
  · intro r₂
    obtain ⟨r₁, s, hr₂⟩ := hiii (mul2 (m := m) (n := n) r₂ hk1.inv)
    rw [← mul2_def] at hr₂
    refine ⟨mkFrac S r₁ s, ?_⟩
    rw [liftOfInvertible_mkFrac, ← hr₂, mul2_assoc, hk1.inv_mul2, mul2_one]

/-- Isomorphism `S⁻¹R₁ ≅ R₂` obtained from a homomorphism `k : R₁ → R₂` satisfying the three
localization isomorphism criteria. -/
noncomputable def equivOfCriteria (S : NAryMultSubset R₁ m n)
    (k : NAryHyperringHom R₁ R₂ m n)
    (hi : ∀ s : S, IsInvertible (m := m) (n := n) (k s.1))
    (hii : ∀ r₁ : R₁, k r₁ = 0 →
      ∃ t ∈ S, HasNAryMul.mulN (NAryTuple.pair
        (KrasnerNAryHyperring.two_le_mul (R := R₁) (m := m) (n := n)) t r₁ 1) = 0)
    (hiii : ∀ r₂ : R₂, ∃ (r₁ : R₁) (s : S),
      r₂ = HasNAryMul.mulN (NAryTuple.pair
        (KrasnerNAryHyperring.two_le_mul (R := R₂) (m := m) (n := n)) (k r₁) (hi s).inv 1)) :
    NAryHyperringEquiv (HyperringFrac R₁ m n S) R₂ m n :=
  NAryHyperringEquiv.ofBijective (liftOfInvertible S k hi)
    (liftOfInvertible_bijective S k hi hii hiii)

/-- Evaluation of `equivOfCriteria` agrees with `liftOfInvertible`. -/
@[simp] theorem equivOfCriteria_apply (S : NAryMultSubset R₁ m n)
    (k : NAryHyperringHom R₁ R₂ m n)
    (hi : ∀ s : S, IsInvertible (m := m) (n := n) (k s.1))
    (hii : ∀ r₁ : R₁, k r₁ = 0 →
      ∃ t ∈ S, HasNAryMul.mulN (NAryTuple.pair
        (KrasnerNAryHyperring.two_le_mul (R := R₁) (m := m) (n := n)) t r₁ 1) = 0)
    (hiii : ∀ r₂ : R₂, ∃ (r₁ : R₁) (s : S),
      r₂ = HasNAryMul.mulN (NAryTuple.pair
        (KrasnerNAryHyperring.two_le_mul (R := R₂) (m := m) (n := n)) (k r₁) (hi s).inv 1))
    (x : HyperringFrac R₁ m n S) :
    equivOfCriteria S k hi hii hiii x = liftOfInvertible S k hi x :=
  NAryHyperringEquiv.ofBijective_apply _ _ x

/-- Under the three localization isomorphism criteria, there exists a unique isomorphism
`h : S⁻¹R₁ ≅ R₂` such that `h ∘ φ = k`. -/
theorem corollary_1361 (S : NAryMultSubset R₁ m n)
    (k : NAryHyperringHom R₁ R₂ m n)
    (hi : ∀ s : S, IsInvertible (m := m) (n := n) (k s.1))
    (hii : ∀ r₁ : R₁, k r₁ = 0 →
      ∃ t ∈ S, HasNAryMul.mulN (NAryTuple.pair
        (KrasnerNAryHyperring.two_le_mul (R := R₁) (m := m) (n := n)) t r₁ 1) = 0)
    (hiii : ∀ r₂ : R₂, ∃ (r₁ : R₁) (s : S),
      r₂ = HasNAryMul.mulN (NAryTuple.pair
        (KrasnerNAryHyperring.two_le_mul (R := R₂) (m := m) (n := n)) (k r₁) (hi s).inv 1)) :
    ∃! h : NAryHyperringEquiv (HyperringFrac R₁ m n S) R₂ m n,
      h.toHom.comp (naturalMapHom S) = k := by
  refine ⟨equivOfCriteria S k hi hii hiii, ?_, ?_⟩
  · ext r
    rw [NAryHyperringHom.comp_apply, NAryHyperringEquiv.toHom_apply, equivOfCriteria_apply,
      ← NAryHyperringHom.comp_apply]
    exact DFunLike.congr_fun (liftOfInvertible_comp S k hi) r
  · intro h' hh'
    have hhom := liftOfInvertible_unique S k hi h'.toHom hh'
    ext x
    rw [← NAryHyperringEquiv.toHom_apply, equivOfCriteria_apply]
    exact DFunLike.congr_fun hhom x

end IsomorphismCriterion

/-! ### Localization of Hyperintegral Domains and Hyperfield of Fractions -/

section DomainLocalization
variable {R : Type*} {m n : ℕ} [CommKrasnerNAryHyperring R m n]

/-- Localization preserves the `n`-ary hyperintegral domain property for every `n`-ary
multiplicative subset `S` (including the degenerate case `0 ∈ S`). -/
theorem theorem_1362 (S : NAryMultSubset R m n) (hdom : IsHyperIntegralDomain R m n) :
    IsHyperIntegralDomain (HyperringFrac R m n S) m n := by
  rw [isHyperIntegralDomain_iff_mul2] at hdom ⊢
  intro x y hxy
  obtain ⟨r₁, s₁, rfl⟩ := mkFrac_surjective S x
  obtain ⟨r₂, s₂, rfl⟩ := mkFrac_surjective S y
  rw [mul2_mkFrac, lemma_11_part2] at hxy
  obtain ⟨t, ht, htr⟩ := hxy
  rw [← mul2_def] at htr
  rcases hdom t (mul2 (m := m) (n := n) r₁ r₂) htr with rfl | hr12
  · left
    refine lemma_11_part2.mpr ⟨0, ht, ?_⟩
    rw [← mul2_def, zero_mul2]
  · rcases hdom r₁ r₂ hr12 with rfl | rfl
    · left; exact (lemma_11_part1 S s₁).2
    · right; exact (lemma_11_part1 S s₂).2

/-- In the hyperfield of fractions of a nontrivial `n`-ary hyperintegral domain `R` at
`S = R \ {0}`, every nonzero element is invertible. -/
theorem theorem_15 [Nontrivial R] (hdom : IsHyperIntegralDomain R m n) :
    ∀ x : HyperringFrac R m n hdom.nonZeroMultSubset,
      x ≠ 0 → IsInvertible (m := m) (n := n) x := by
  intro x hx
  obtain ⟨r, s, rfl⟩ := mkFrac_surjective hdom.nonZeroMultSubset x
  have hr : r ∈ hdom.nonZeroMultSubset := hdom.mem_nonZeroMultSubset_iff.mpr fun hr0 ↦ by
    subst hr0
    exact hx (lemma_11_part1 hdom.nonZeroMultSubset s).2
  rw [isInvertible_iff_mul2]
  refine ⟨mkFrac hdom.nonZeroMultSubset s.1 ⟨r, hr⟩, ?_⟩
  rw [mul2_mkFrac]
  let rs : hdom.nonZeroMultSubset :=
    ⟨mul2 (m := m) (n := n) r s.1, hdom.nonZeroMultSubset.mul2_mem hr s.2⟩
  have hcomm :
      (⟨mul2 (m := m) (n := n) s.1 r, hdom.nonZeroMultSubset.mul2_mem s.2 hr⟩ :
          hdom.nonZeroMultSubset) = rs :=
    Subtype.ext (mul2_comm s.1 r)
  rw [hcomm]
  exact (lemma_11_part3 hdom.nonZeroMultSubset rs).1.trans
    (lemma_11_part3 hdom.nonZeroMultSubset rs).2

end DomainLocalization

end Papers.arxiv_2205_15070

end
