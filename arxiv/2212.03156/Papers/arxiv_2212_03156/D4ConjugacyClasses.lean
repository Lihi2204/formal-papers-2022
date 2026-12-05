module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael Stekolshchik, "Extending Snow's
   algorithm for computations in the finite Weyl groups", arXiv:2212.03156 (v1),
   https://arxiv.org/abs/2212.03156, DOI: https://doi.org/10.1186/s13663-023-00755-w. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.ConjFinite
public import Mathlib.Data.Multiset.Sort
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import TauCeti.LinearAlgebra.RootSystem.Coxeter.Presentation
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Reduced
public import Papers.arxiv_2212_03156.TypeD4RootSystem

import all Papers.arxiv_2212_03156.TypeD4RootSystem
import PaperLib.Combinatorics.SignedPermutation.Coxeter

/-!
# Signed Cycle-Types and the Thirteen Conjugacy Classes of $W(D_4)$

This module formalizes the signed Euclidean basis action, Carter's signed cycle-types on the
hyperoctahedral group $B_n$ (`SignedPerm n`) and even-signed subgroup $D_n$, the worked basis-action
and signed cycle-type derivations, and the complete classification and verification of all $13$
conjugacy classes ($192$ reduced words) and element-order partition of the finite Weyl group
$W(D_4)$ studied by Rafael Stekolshchik (arXiv:2212.03156v1), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2212_03156.signedPermEuclidAct`, `Papers.arxiv_2212_03156.signedDiffRefl`,
  `Papers.arxiv_2212_03156.signedSumRefl`: left Euclidean action of `SignedPerm n` on `Fin n → R`
  and root reflections $s_{e_i - e_j}$, $s_{e_i + e_j}$, and $s_{e_i - e_j} s_{e_i + e_j}$.
- `Papers.arxiv_2212_03156.signedCycleOrbit`, `Papers.arxiv_2212_03156.signedCycleSign`,
  `Papers.arxiv_2212_03156.signedOrbits`, `Papers.arxiv_2212_03156.signedCycleType`,
  `Papers.arxiv_2212_03156.signedCycleType_eq_of_isConj`: Carter's signed cycle-type
  `(posCycles, negCycles)` on `SignedPerm n`, basis-iteration characterization $g^m(e_i) = \pm e_i$,
  and conjugacy invariance in $B_n$ and $D_n$.
- `Papers.arxiv_2212_03156.d4WeylEuclidAct`, `Papers.arxiv_2212_03156.d4SignedCycleType`:
  transported Euclidean action and signed cycle-type on `d4RootDatum.weylGroup`, worked derivations
  for conjugacy classes $8$ through $12$, and the $B_4 \to D_4$ splitting of `[22]` and `[4]`.
- `Papers.arxiv_2212_03156.d4ConjClassRepWord`, `Papers.arxiv_2212_03156.d4ConjClassRep`,
  `Papers.arxiv_2212_03156.d4ConjClassSize`, `Papers.arxiv_2212_03156.d4ConjClassOrder`,
  `Papers.arxiv_2212_03156.d4ConjClassCycleType`,
  `Papers.arxiv_2212_03156.d4ConjClassTableWords`,
  `Papers.arxiv_2212_03156.d4ConjClassesEquiv`: the $13$ conjugacy classes ($192$ reduced words),
  completeness and pairwise disjointness, `Nat.card (ConjClasses d4RootDatum.weylGroup) = 13`, and
  the partition of $W(D_4)$ by element orders $\{1, 2, 3, 4, 6\}$ (`1 + 43 + 32 + 84 + 32 = 192`).

## Source correspondence

- §4.1, Table 4.1 and Table 4.2:
  `d4ConjClassRepWord`, `d4ConjClassRep`, `d4ConjClassSize`, `d4ConjClassOrder`,
  `d4ConjClassCycleType`, `sum_d4ConjClassSize`, `isReduced_d4ConjClassRepWord`,
  `orderOf_d4ConjClassRep`, `orderOf_eq_of_isConj_d4ConjClassRep`,
  `d4SignedCycleType_d4ConjClassRep`, `d4SignedCycleType_eq_of_isConj_d4ConjClassRep`,
  `d4Split_cycleType_22`, `d4Split_cycleType_4`, `orderOf_mem_d4OrderSpectrum`,
  `card_d4WeylGroup_orderOf_eq_one`, `card_d4WeylGroup_orderOf_eq_two`,
  `card_d4WeylGroup_orderOf_eq_three`, `card_d4WeylGroup_orderOf_eq_four`,
  `card_d4WeylGroup_orderOf_eq_six`.
- §4.2, Eq. : `signedPermEuclidAct_one`, `signedPermEuclidAct_mul`,
  `signedPermEuclidAct_single`, `signedPermEuclidAct_dotProduct`,
  `signedDiffRefl_mem_typeDSubgroup`, `signedSumRefl_mem_typeDSubgroup`,
  `signedPermEuclidAct_signedDiffRefl_left`, `signedPermEuclidAct_signedDiffRefl_right`,
  `signedPermEuclidAct_signedDiffRefl_of_ne`, `signedPermEuclidAct_signedSumRefl_left`,
  `signedPermEuclidAct_signedSumRefl_right`, `signedPermEuclidAct_signedSumRefl_of_ne`,
  `signedPermEuclidAct_signedDiffRefl_mul_signedSumRefl_left`,
  `signedPermEuclidAct_signedDiffRefl_mul_signedSumRefl_right`,
  `signedPermEuclidAct_signedDiffRefl_mul_signedSumRefl_of_ne`.
- §4.2 and Carter `\cite[§7]{Ca72}`: `mem_signedCycleOrbit_iff_sameCycle`,
  `signedPermEuclidAct_pow_card_orbit`, `pairwise_ge_signedCycleType_fst`,
  `pairwise_ge_signedCycleType_snd`, `pos_of_mem_signedCycleType_fst`,
  `pos_of_mem_signedCycleType_snd`, `sum_signedCycleType_eq`, `signedCycleType_conj`,
  `signedCycleType_eq_of_isConj`, `signedCycleType_eq_of_isConj_typeDSubgroup`,
  `d4SignedCycleType_eq_of_isConj`.
- §4.2.1–§4.2.5: `coe_d4WeylEquivTypeD_simpleRefl_eq_euclid`,
  `d4WeylEuclidAct_simpleRefl_eq_euclidRootRefl`, `d4Class8_basis_and_cycleType`,
  `d4Class9_basis_and_cycleType`, `d4Class10_basis_and_cycleType`,
  `d4Class11_conj_s1_euclid_factorization`, `d4Class11_basis_and_cycleType`,
  `d4Class12_euclid_factorization`, `d4Class12_basis_and_cycleType`.
- §6 (, Tables –):
  `d4ConjClassTableWords`, `length_d4ConjClassTableWords`, `ncard_inversions_d4ConjClassTableWords`,
  `isReduced_d4ConjClassTableWords`, `nodup_map_d4WordProd_d4ConjClassTableWords`,
  `mem_map_d4WordProd_d4ConjClassTableWords_iff`, `not_isConj_d4ConjClassRep_of_ne`,
  `existsUnique_isConj_d4ConjClassRep`, `d4ConjClassesEquiv`, `natCard_conjClasses_d4WeylGroup`,
  `natCard_isConj_d4ConjClassRep`, `orderOf_d4WordProd_of_mem_tableWords`,
  `d4SignedCycleType_d4WordProd_of_mem_tableWords`.

## Formalization Notes

- §4.2.4 (`CCL_D4_explain.tex`, first display) and §4.2.5 (`CCL_D4_explain.tex`, first display):
  minor typographical slips print $e_{e_2 - e_3}$ for $s_{e_2 - e_3}$ in class $11$ and
  $e_{e_2 - e_3} e_{e_1 - e_4} e_{e_1 + e_4} e_{e_2 + e_3}$ for
  $s_{e_2 - e_3} s_{e_1 - e_4} s_{e_1 + e_4} s_{e_2 + e_3}$ in class $12$
  (`d4Class11_conj_s1_euclid_factorization` and `d4Class12_euclid_factorization`).
-/

public section

namespace Papers.arxiv_2212_03156

open Function Set

/-! ## Section 1: Euclidean Basis Action of Signed Permutations and Root Reflections -/

/-- Natural left linear action of a signed permutation `g : SignedPerm n` on `v : Fin n → R`,
sending $e_i$ to $\pm e_{g.\mathrm{perm}(i)}$ according to `g.sign i`. -/
def signedPermEuclidAct {n : ℕ} {R : Type*} [Ring R] (g : SignedPerm n) (v : Fin n → R) :
    Fin n → R :=
  fun k ↦ (if g.sign (g.perm.symm k) then (-1 : R) else 1) * v (g.perm.symm k)
lemma signedPermEuclidAct_def {n : ℕ} {R : Type*} [Ring R] (g : SignedPerm n) (v : Fin n → R) :
    signedPermEuclidAct g v =
      fun k ↦ (if g.sign (g.perm.symm k) then (-1 : R) else 1) * v (g.perm.symm k) := by rfl
@[simp, grind =] lemma signedPermEuclidAct_apply {n : ℕ} {R : Type*} [Ring R] (g : SignedPerm n)
    (v : Fin n → R) (k : Fin n) :
    signedPermEuclidAct g v k =
      (if g.sign (g.perm.symm k) then (-1 : R) else 1) * v (g.perm.symm k) := by rfl
/-- The identity signed permutation acts trivially on every coordinate vector. -/
@[simp] theorem signedPermEuclidAct_one {n : ℕ} {R : Type*} [Ring R] (v : Fin n → R) :
    signedPermEuclidAct 1 v = v := by ext k; rw [signedPermEuclidAct_apply]; exact one_mul (v k)

/-- Compatibility of `signedPermEuclidAct` with multiplication in `SignedPerm n`. -/
theorem signedPermEuclidAct_mul {n : ℕ} {R : Type*} [Ring R] (a b : SignedPerm n) (v : Fin n → R) :
    signedPermEuclidAct (a * b) v = signedPermEuclidAct a (signedPermEuclidAct b v) := by
  ext k
  have hsymm : (a * b).perm.symm k = b.perm.symm (a.perm.symm k) := rfl
  have hsign : (a * b).sign (b.perm.symm (a.perm.symm k)) =
      xor (a.sign (a.perm.symm k)) (b.sign (b.perm.symm (a.perm.symm k))) := by
    rw [SignedPerm.mul_sign]; simp
  rw [signedPermEuclidAct_apply, signedPermEuclidAct_apply, signedPermEuclidAct_apply, hsymm, hsign]
  cases a.sign (a.perm.symm k) <;> cases b.sign (b.perm.symm (a.perm.symm k)) <;> simp

@[simp] theorem signedPermEuclidAct_neg {n : ℕ} {R : Type*} [Ring R] (g : SignedPerm n)
    (v : Fin n → R) : signedPermEuclidAct g (-v) = -signedPermEuclidAct g v := by ext k; simp
theorem signedPermEuclidAct_smul {n : ℕ} {R : Type*} [CommRing R] (g : SignedPerm n) (c : R)
    (v : Fin n → R) : signedPermEuclidAct g (c • v) = c • signedPermEuclidAct g v := by
  ext k; simp only [signedPermEuclidAct_apply, Pi.smul_apply, smul_eq_mul]; ring
/-- Action of `g : SignedPerm n` on a scaled standard basis vector `Pi.single i r`. -/
@[simp] theorem signedPermEuclidAct_single {n : ℕ} {R : Type*} [Ring R] (g : SignedPerm n)
    (i : Fin n) (r : R) :
    signedPermEuclidAct g (Pi.single i r) =
      Pi.single (g.perm i) ((if g.sign i then (-1 : R) else 1) * r) := by
  ext k; simp only [signedPermEuclidAct_apply, Pi.single_apply]
  by_cases hk : k = g.perm i
  · subst hk; simp
  · have hne : g.perm.symm k ≠ i := fun h ↦ hk (by rw [← h, Equiv.apply_symm_apply])
    simp [hk, hne]

/-- Every signed permutation preserves the standard dot product on `Fin n → R`. -/
theorem signedPermEuclidAct_dotProduct {n : ℕ} {R : Type*} [CommRing R] (g : SignedPerm n)
    (u v : Fin n → R) : signedPermEuclidAct g u ⬝ᵥ signedPermEuclidAct g v = u ⬝ᵥ v := by
  simp only [dotProduct, signedPermEuclidAct_apply]
  have hterm (k : Fin n) :
      ((if g.sign (g.perm.symm k) = true then (-1 : R) else 1) * u (g.perm.symm k)) *
        ((if g.sign (g.perm.symm k) = true then (-1 : R) else 1) * v (g.perm.symm k)) =
      u (g.perm.symm k) * v (g.perm.symm k) := by split_ifs <;> ring
  simp_rw [hterm]; exact g.perm.symm.sum_comp (fun j ↦ u j * v j)

/-- Classical difference-root reflection $s_{e_i - e_j} \in B_n$ swapping `i` and `j`. -/
def signedDiffRefl {n : ℕ} (i j : Fin n) : SignedPerm n :=
  SignedPerm.permEmbedHom n (Equiv.swap i j)
lemma signedDiffRefl_def {n : ℕ} (i j : Fin n) :
    signedDiffRefl i j = SignedPerm.permEmbedHom n (Equiv.swap i j) := by rfl
@[simp, grind =] lemma signedDiffRefl_perm {n : ℕ} (i j : Fin n) :
    (signedDiffRefl i j).perm = Equiv.swap i j := by rfl
@[simp, grind =] lemma signedDiffRefl_sign {n : ℕ} (i j k : Fin n) :
    (signedDiffRefl i j).sign k = false := by rfl
/-- Every difference-root reflection `signedDiffRefl i j` lies in `SignedPerm.typeDSubgroup n`. -/
theorem signedDiffRefl_mem_typeDSubgroup {n : ℕ} (i j : Fin n) :
    signedDiffRefl i j ∈ SignedPerm.typeDSubgroup n :=
  SignedPerm.permEmbedHom_mem_typeDSubgroup (Equiv.swap i j)
@[simp] theorem signedDiffRefl_mul_self {n : ℕ} (i j : Fin n) :
    signedDiffRefl i j * signedDiffRefl i j = 1 := by
  rw [signedDiffRefl_def, ← map_mul, Equiv.swap_mul_self, map_one]

/-- Classical sum-root reflection $s_{e_i + e_j} \in B_n$ swapping `i` and `j` with negation. -/
def signedSumRefl {n : ℕ} (i j : Fin n) : SignedPerm n :=
  ⟨Equiv.swap i j, fun k ↦ decide (k = i ∨ k = j)⟩
lemma signedSumRefl_def {n : ℕ} (i j : Fin n) :
    signedSumRefl i j = ⟨Equiv.swap i j, fun k ↦ decide (k = i ∨ k = j)⟩ := by rfl
@[simp, grind =] lemma signedSumRefl_perm {n : ℕ} (i j : Fin n) :
    (signedSumRefl i j).perm = Equiv.swap i j := by rfl
@[simp, grind =] lemma signedSumRefl_sign {n : ℕ} (i j k : Fin n) :
    (signedSumRefl i j).sign k = decide (k = i ∨ k = j) := by rfl
/-- For `i ≠ j`, `signedSumRefl i j` has two negative signs and lies in `typeDSubgroup n`. -/
theorem signedSumRefl_mem_typeDSubgroup {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    signedSumRefl i j ∈ SignedPerm.typeDSubgroup n := by
  rw [SignedPerm.mem_typeDSubgroup_iff, SignedPerm.negCount_def]
  have hfilt : Finset.univ.filter (signedSumRefl i j).IsNegative = {i, j} := by
    ext k; simp [SignedPerm.isNegative_iff]
  rw [hfilt, Finset.card_pair hij]; exact ⟨1, rfl⟩
@[simp] theorem signedSumRefl_mul_self {n : ℕ} (i j : Fin n) :
    signedSumRefl i j * signedSumRefl i j = 1 := by
  refine SignedPerm.ext (Equiv.swap_mul_self i j) (funext fun k ↦ ?_)
  simp only [SignedPerm.mul_sign, signedSumRefl_perm, signedSumRefl_sign, SignedPerm.one_sign]
  by_cases hki : k = i
  · subst hki; simp
  · by_cases hkj : k = j
    · subst hkj; simp
    · simp [hki, hkj, Equiv.swap_apply_of_ne_of_ne hki hkj]

/-- Basis formula $s_{e_i - e_j}(e_i) = e_j$. -/
theorem signedPermEuclidAct_signedDiffRefl_left {n : ℕ} {R : Type*} [Ring R]
    (i j : Fin n) :
    signedPermEuclidAct (signedDiffRefl i j) (Pi.single i (1 : R)) = Pi.single j 1 := by simp
/-- Basis formula $s_{e_i - e_j}(e_j) = e_i$. -/
theorem signedPermEuclidAct_signedDiffRefl_right {n : ℕ} {R : Type*} [Ring R]
    (i j : Fin n) :
    signedPermEuclidAct (signedDiffRefl i j) (Pi.single j (1 : R)) = Pi.single i 1 := by simp
/-- Basis formula $s_{e_i - e_j}(e_k) = e_k$ for $k \ne i, j$. -/
theorem signedPermEuclidAct_signedDiffRefl_of_ne {n : ℕ} {R : Type*} [Ring R] {i j k : Fin n}
    (hki : k ≠ i) (hkj : k ≠ j) :
    signedPermEuclidAct (signedDiffRefl i j) (Pi.single k (1 : R)) = Pi.single k 1 := by
  simp [Equiv.swap_apply_of_ne_of_ne hki hkj]
/-- Basis formula $s_{e_i + e_j}(e_i) = -e_j$. -/
theorem signedPermEuclidAct_signedSumRefl_left {n : ℕ} {R : Type*} [Ring R] (i j : Fin n) :
    signedPermEuclidAct (signedSumRefl i j) (Pi.single i (1 : R)) = -Pi.single j 1 := by
  simp [Pi.single_neg]
/-- Basis formula $s_{e_i + e_j}(e_j) = -e_i$. -/
theorem signedPermEuclidAct_signedSumRefl_right {n : ℕ} {R : Type*} [Ring R]
    (i j : Fin n) :
    signedPermEuclidAct (signedSumRefl i j) (Pi.single j (1 : R)) = -Pi.single i 1 := by
  simp [Pi.single_neg]
/-- Basis formula $s_{e_i + e_j}(e_k) = e_k$ for $k \ne i, j$. -/
theorem signedPermEuclidAct_signedSumRefl_of_ne {n : ℕ} {R : Type*} [Ring R] {i j k : Fin n}
    (hki : k ≠ i) (hkj : k ≠ j) :
    signedPermEuclidAct (signedSumRefl i j) (Pi.single k (1 : R)) = Pi.single k 1 := by
  simp [hki, hkj, Equiv.swap_apply_of_ne_of_ne hki hkj]
/-- Product formula $s_{e_i - e_j} s_{e_i + e_j}(e_i) = -e_i$. -/
theorem signedPermEuclidAct_signedDiffRefl_mul_signedSumRefl_left {n : ℕ} {R : Type*} [Ring R]
    (i j : Fin n) :
    signedPermEuclidAct (signedDiffRefl i j * signedSumRefl i j) (Pi.single i (1 : R)) =
      -Pi.single i 1 := by
  rw [signedPermEuclidAct_mul, signedPermEuclidAct_signedSumRefl_left, signedPermEuclidAct_neg,
    signedPermEuclidAct_signedDiffRefl_right]
/-- Product formula $s_{e_i - e_j} s_{e_i + e_j}(e_j) = -e_j$. -/
theorem signedPermEuclidAct_signedDiffRefl_mul_signedSumRefl_right {n : ℕ} {R : Type*} [Ring R]
    (i j : Fin n) :
    signedPermEuclidAct (signedDiffRefl i j * signedSumRefl i j) (Pi.single j (1 : R)) =
      -Pi.single j 1 := by
  rw [signedPermEuclidAct_mul, signedPermEuclidAct_signedSumRefl_right, signedPermEuclidAct_neg,
    signedPermEuclidAct_signedDiffRefl_left]
/-- Product formula $s_{e_i - e_j} s_{e_i + e_j}(e_k) = e_k$ for $k \ne i, j$. -/
theorem signedPermEuclidAct_signedDiffRefl_mul_signedSumRefl_of_ne {n : ℕ} {R : Type*} [Ring R]
    {i j k : Fin n} (hki : k ≠ i) (hkj : k ≠ j) :
    signedPermEuclidAct (signedDiffRefl i j * signedSumRefl i j) (Pi.single k (1 : R)) =
      Pi.single k 1 := by
  rw [signedPermEuclidAct_mul, signedPermEuclidAct_signedSumRefl_of_ne hki hkj,
    signedPermEuclidAct_signedDiffRefl_of_ne hki hkj]

/-! ## Section 2: Carter's Signed Cycle-Types on `SignedPerm n` and Conjugacy Invariance -/

/-- The `g.perm`-orbit of `i : Fin n` as the image of `Finset.range n` under `(g.perm ^ ·) i`. -/
def signedCycleOrbit {n : ℕ} (g : SignedPerm n) (i : Fin n) : Finset (Fin n) :=
  (Finset.range n).image (fun k ↦ (g.perm ^ k) i)
lemma signedCycleOrbit_def {n : ℕ} (g : SignedPerm n) (i : Fin n) :
    signedCycleOrbit g i = (Finset.range n).image (fun k ↦ (g.perm ^ k) i) := by rfl
private lemma exists_pos_le_pow_perm_eq {n : ℕ} (g : SignedPerm n) (i : Fin n) :
    ∃ p : ℕ, 0 < p ∧ p ≤ n ∧ (g.perm ^ p) i = i := by
  have hlt : Fintype.card (Fin n) < Fintype.card (Fin (n + 1)) := by simp
  obtain ⟨a, b, hab, heq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun r : Fin (n + 1) ↦ (g.perm ^ (r : ℕ)) i) hlt
  wlog hlt_ab : a < b generalizing a b
  · exact this b a hab.symm heq.symm (lt_of_le_of_ne (le_of_not_gt hlt_ab) hab.symm)
  refine ⟨(b : ℕ) - (a : ℕ), by omega, by omega, (g.perm ^ (a : ℕ)).injective ?_⟩
  rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le (le_of_lt hlt_ab)]; exact heq.symm
private lemma pow_perm_mul_eq_self {n : ℕ} {σ : Equiv.Perm (Fin n)} {i : Fin n} {p : ℕ}
    (hp : (σ ^ p) i = i) (q : ℕ) : (σ ^ (p * q)) i = i := by
  induction q with
  | zero => simp
  | succ q ih => rw [Nat.mul_succ, add_comm, pow_add, Equiv.Perm.mul_apply, ih, hp]
/-- Every coordinate `i : Fin n` belongs to `signedCycleOrbit g i`. -/
theorem self_mem_signedCycleOrbit {n : ℕ} (g : SignedPerm n) (i : Fin n) :
    i ∈ signedCycleOrbit g i := by
  rw [signedCycleOrbit_def, Finset.mem_image]
  exact ⟨0, Finset.mem_range.mpr (Nat.pos_of_ne_zero fun h0 ↦ Fin.elim0 (h0 ▸ i)), by simp⟩
/-- Every cycle orbit on `Fin n` has positive cardinality. -/
theorem card_signedCycleOrbit_pos {n : ℕ} (g : SignedPerm n) (i : Fin n) :
    0 < (signedCycleOrbit g i).card := Finset.card_pos.mpr ⟨i, self_mem_signedCycleOrbit g i⟩
/-- For any `k : ℕ`, `(g.perm ^ k) i` lies in `signedCycleOrbit g i`. -/
theorem pow_perm_mem_signedCycleOrbit {n : ℕ} (g : SignedPerm n) (i : Fin n) (k : ℕ) :
    (g.perm ^ k) i ∈ signedCycleOrbit g i := by
  obtain ⟨p, hp0, hpn, hpeq⟩ := exists_pos_le_pow_perm_eq g i
  rw [signedCycleOrbit_def, Finset.mem_image]
  refine ⟨k % p, Finset.mem_range.mpr ((Nat.mod_lt k hp0).trans_le hpn), ?_⟩
  conv_rhs => rw [← Nat.div_add_mod k p, add_comm, pow_add, Equiv.Perm.mul_apply,
    pow_perm_mul_eq_self hpeq]
/-- Membership in `signedCycleOrbit g i` coincides with `g.perm.SameCycle i j`. -/
@[simp, grind =] theorem mem_signedCycleOrbit_iff_sameCycle {n : ℕ} (g : SignedPerm n)
    (i j : Fin n) : j ∈ signedCycleOrbit g i ↔ g.perm.SameCycle i j := by
  refine ⟨fun h ↦ ?_, fun hsc ↦ ?_⟩
  · rw [signedCycleOrbit_def] at h; obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp h; exact ⟨k, by simp⟩
  · obtain ⟨k, rfl⟩ := hsc.exists_nat_pow_eq; exact pow_perm_mem_signedCycleOrbit g i k
/-- Each orbit `signedCycleOrbit g i` is invariant under `g.perm`. -/
theorem perm_mem_signedCycleOrbit {n : ℕ} (g : SignedPerm n) {i j : Fin n}
    (hj : j ∈ signedCycleOrbit g i) : g.perm j ∈ signedCycleOrbit g i := by
  rw [mem_signedCycleOrbit_iff_sameCycle] at hj ⊢; exact hj.apply_right
/-- Applying `g.perm` maps `signedCycleOrbit g i` bijectively onto itself. -/
theorem image_perm_signedCycleOrbit {n : ℕ} (g : SignedPerm n) (i : Fin n) :
    (signedCycleOrbit g i).image g.perm = signedCycleOrbit g i := by
  refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_)
    (by rw [Finset.card_image_of_injective _ g.perm.injective])
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx; exact perm_mem_signedCycleOrbit g hj
/-- Two coordinates in the same cycle determine the exact same orbit finset. -/
theorem signedCycleOrbit_eq_of_mem {n : ℕ} (g : SignedPerm n) {i j : Fin n}
    (hj : j ∈ signedCycleOrbit g i) : signedCycleOrbit g j = signedCycleOrbit g i := by
  have hsc := (mem_signedCycleOrbit_iff_sameCycle g i j).mp hj
  ext x; simp only [mem_signedCycleOrbit_iff_sameCycle]; exact ⟨hsc.trans, hsc.symm.trans⟩

/-- Sign of a cycle finset `O : Finset (Fin n)` under `g : SignedPerm n` in `ℤˣ`. -/
def signedCycleSign {n : ℕ} (g : SignedPerm n) (O : Finset (Fin n)) : ℤˣ :=
  ∏ j ∈ O, if g.sign j then (-1 : ℤˣ) else 1
lemma signedCycleSign_def {n : ℕ} (g : SignedPerm n) (O : Finset (Fin n)) :
    signedCycleSign g O = ∏ j ∈ O, if g.sign j then (-1 : ℤˣ) else 1 := by rfl
/-- `signedCycleSign g O` equals `(-1 : ℤˣ)` raised to the number of negative coordinates in `O`. -/
theorem signedCycleSign_eq_neg_one_pow {n : ℕ} (g : SignedPerm n) (O : Finset (Fin n)) :
    signedCycleSign g O = (-1 : ℤˣ) ^ (O.filter g.IsNegative).card := by
  have hf : O.filter (fun j ↦ g.sign j = true) = O.filter g.IsNegative := rfl
  rw [signedCycleSign_def, Finset.prod_ite, hf]; simp
/-- Characterization of positive cycles (`signedCycleSign g O = 1`) via even negativity count. -/
theorem signedCycleSign_eq_one_iff {n : ℕ} (g : SignedPerm n) (O : Finset (Fin n)) :
    signedCycleSign g O = 1 ↔ Even (O.filter g.IsNegative).card := by
  rw [signedCycleSign_eq_neg_one_pow]
  rcases Nat.even_or_odd (O.filter g.IsNegative).card with he | ho
  · rw [he.neg_one_pow]; exact ⟨fun _ ↦ he, fun _ ↦ rfl⟩
  · rw [ho.neg_one_pow]
    exact ⟨fun h ↦ absurd h (by decide), fun he ↦ absurd he (Nat.not_even_iff_odd.mpr ho)⟩
/-- Characterization of negative cycles (`signedCycleSign g O = -1`) via odd negativity count. -/
theorem signedCycleSign_eq_neg_one_iff {n : ℕ} (g : SignedPerm n) (O : Finset (Fin n)) :
    signedCycleSign g O = -1 ↔ Odd (O.filter g.IsNegative).card := by
  rw [signedCycleSign_eq_neg_one_pow]
  rcases Nat.even_or_odd (O.filter g.IsNegative).card with he | ho
  · rw [he.neg_one_pow]
    exact ⟨fun h ↦ absurd h (by decide), fun ho ↦ absurd ho (Nat.not_odd_iff_even.mpr he)⟩
  · rw [ho.neg_one_pow]; exact ⟨fun _ ↦ ho, fun _ ↦ rfl⟩

private lemma signedPermEuclidAct_pow_single {n : ℕ} (g : SignedPerm n) (i : Fin n) (k : ℕ) :
    signedPermEuclidAct (g ^ k) (Pi.single i (1 : ℤ)) =
      (((∏ r ∈ Finset.range k, if g.sign ((g.perm ^ r) i) then (-1 : ℤˣ) else 1) : ℤˣ) : ℤ) •
        Pi.single ((g.perm ^ k) i) 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', signedPermEuclidAct_mul, ih, signedPermEuclidAct_smul,
      signedPermEuclidAct_single, mul_one, Finset.prod_range_succ, Units.val_mul, mul_comm,
      mul_smul, pow_succ', Equiv.Perm.mul_apply]
    ext m; cases g.sign ((g.perm ^ k) i) <;> simp [Pi.single_apply]

/-- Carter's basis-iteration characterization: for `i : Fin n` and
`m = (signedCycleOrbit g i).card`, `m` is the minimal positive period of `i` under `g.perm` and
$g^m(e_i) = \pm e_i$ with sign `signedCycleSign g (signedCycleOrbit g i)`. -/
theorem signedPermEuclidAct_pow_card_orbit {n : ℕ} (g : SignedPerm n) (i : Fin n) :
    let m := (signedCycleOrbit g i).card
    0 < m ∧ (g.perm ^ m) i = i ∧ (∀ k, 0 < k → k < m → (g.perm ^ k) i ≠ i) ∧
      signedPermEuclidAct (g ^ m) (Pi.single i (1 : ℤ)) =
        ((signedCycleSign g (signedCycleOrbit g i) : ℤˣ) : ℤ) • Pi.single i 1 := by
  classical
  have hex : ∃ p : ℕ, 0 < p ∧ (g.perm ^ p) i = i := by
    obtain ⟨p₀, hp0, -, hpeq⟩ := exists_pos_le_pow_perm_eq g i; exact ⟨p₀, hp0, hpeq⟩
  let p := Nat.find hex
  have hp_spec : 0 < p ∧ (g.perm ^ p) i = i := Nat.find_spec hex
  have hp_min : ∀ k < p, ¬ (0 < k ∧ (g.perm ^ k) i = i) := fun k hk ↦ Nat.find_min hex hk
  have horb : signedCycleOrbit g i = (Finset.range p).image (fun r ↦ (g.perm ^ r) i) := by
    ext x; simp only [mem_signedCycleOrbit_iff_sameCycle, Finset.mem_image, Finset.mem_range]
    refine ⟨fun hsc ↦ ?_, fun ⟨r, _, hr⟩ ↦ ⟨r, by simpa using hr⟩⟩
    obtain ⟨k, rfl⟩ := hsc.exists_nat_pow_eq
    refine ⟨k % p, Nat.mod_lt k hp_spec.1, ?_⟩
    conv_rhs => rw [← Nat.div_add_mod k p, add_comm, pow_add, Equiv.Perm.mul_apply,
      pow_perm_mul_eq_self hp_spec.2]
  have hinj : Set.InjOn (fun r ↦ (g.perm ^ r) i) (Finset.range p) := by
    intro a ha b hb hab; simp only [Finset.coe_range, Set.mem_Iio] at ha hb
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · refine (hp_min (b - a) (by omega) ⟨by omega, (g.perm ^ a).injective ?_⟩).elim
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le (le_of_lt hlt)]; exact hab.symm
    · rfl
    · refine (hp_min (a - b) (by omega) ⟨by omega, (g.perm ^ b).injective ?_⟩).elim
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le (le_of_lt hgt)]; exact hab
  have hcard : (signedCycleOrbit g i).card = p := by
    rw [horb, Finset.card_image_of_injOn hinj, Finset.card_range]
  dsimp only; rw [hcard]
  refine ⟨hp_spec.1, hp_spec.2, fun k hk0 hkp hk ↦ hp_min k hkp ⟨hk0, hk⟩, ?_⟩
  rw [signedPermEuclidAct_pow_single, hp_spec.2, signedCycleSign_def, horb,
    Finset.prod_image hinj]

/-- The finset of distinct `g.perm`-orbits partitioning `Fin n`. -/
def signedOrbits {n : ℕ} (g : SignedPerm n) : Finset (Finset (Fin n)) :=
  Finset.univ.image (signedCycleOrbit g)
lemma signedOrbits_def {n : ℕ} (g : SignedPerm n) :
    signedOrbits g = Finset.univ.image (signedCycleOrbit g) := by rfl
/-- Carter's signed cycle-type `(posCycles, negCycles)` of `g : SignedPerm n`, sorted in
non-increasing order `(· ≥ ·)`. -/
def signedCycleType {n : ℕ} (g : SignedPerm n) : List ℕ × List ℕ :=
  ((((signedOrbits g).filter (fun O ↦ signedCycleSign g O = 1)).val.map Finset.card).sort (· ≥ ·),
   (((signedOrbits g).filter (fun O ↦ signedCycleSign g O = -1)).val.map Finset.card).sort (· ≥ ·))
lemma signedCycleType_def {n : ℕ} (g : SignedPerm n) :
    signedCycleType g =
      ((((signedOrbits g).filter (fun O ↦ signedCycleSign g O = 1)).val.map Finset.card).sort
          (· ≥ ·),
       (((signedOrbits g).filter (fun O ↦ signedCycleSign g O = -1)).val.map Finset.card).sort
          (· ≥ ·)) := by rfl
/-- Positive cycle lengths in `(signedCycleType g).1` are sorted in non-increasing order. -/
theorem pairwise_ge_signedCycleType_fst {n : ℕ} (g : SignedPerm n) :
    (signedCycleType g).1.Pairwise (· ≥ ·) := by
  rw [signedCycleType_def]; dsimp only; exact Multiset.pairwise_sort _ (· ≥ ·)
/-- Negative cycle lengths in `(signedCycleType g).2` are sorted in non-increasing order. -/
theorem pairwise_ge_signedCycleType_snd {n : ℕ} (g : SignedPerm n) :
    (signedCycleType g).2.Pairwise (· ≥ ·) := by
  rw [signedCycleType_def]; dsimp only; exact Multiset.pairwise_sort _ (· ≥ ·)
/-- Every positive cycle length in `(signedCycleType g).1` is at least `1`. -/
theorem pos_of_mem_signedCycleType_fst {n : ℕ} (g : SignedPerm n) {m : ℕ}
    (hm : m ∈ (signedCycleType g).1) : 1 ≤ m := by
  rw [signedCycleType_def, Multiset.mem_sort, Multiset.mem_map] at hm; obtain ⟨O, hO, rfl⟩ := hm
  have hO' : O ∈ signedOrbits g := Finset.mem_of_mem_filter O (Finset.mem_def.mpr hO)
  rw [signedOrbits_def] at hO'; obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hO'
  exact card_signedCycleOrbit_pos g i
/-- Every negative cycle length in `(signedCycleType g).2` is at least `1`. -/
theorem pos_of_mem_signedCycleType_snd {n : ℕ} (g : SignedPerm n) {m : ℕ}
    (hm : m ∈ (signedCycleType g).2) : 1 ≤ m := by
  rw [signedCycleType_def, Multiset.mem_sort, Multiset.mem_map] at hm; obtain ⟨O, hO, rfl⟩ := hm
  have hO' : O ∈ signedOrbits g := Finset.mem_of_mem_filter O (Finset.mem_def.mpr hO)
  rw [signedOrbits_def] at hO'; obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hO'
  exact card_signedCycleOrbit_pos g i

/-- The sum of all positive and negative cycle lengths of `g : SignedPerm n` equals `n`. -/
theorem sum_signedCycleType_eq {n : ℕ} (g : SignedPerm n) :
    (signedCycleType g).1.sum + (signedCycleType g).2.sum = n := by
  have hsum1 : (signedCycleType g).1.sum =
      ∑ O ∈ (signedOrbits g).filter (fun O ↦ signedCycleSign g O = 1), O.card := by
    rw [signedCycleType_def, ← Multiset.sum_coe, Multiset.sort_eq]; rfl
  have hsum2 : (signedCycleType g).2.sum =
      ∑ O ∈ (signedOrbits g).filter (fun O ↦ signedCycleSign g O = -1), O.card := by
    rw [signedCycleType_def, ← Multiset.sum_coe, Multiset.sort_eq]; rfl
  rw [hsum1, hsum2]
  have hpart : (signedOrbits g).filter (fun O ↦ signedCycleSign g O = 1) ∪
      (signedOrbits g).filter (fun O ↦ signedCycleSign g O = -1) = signedOrbits g := by
    ext O; simp only [Finset.mem_union, Finset.mem_filter]
    rcases Int.units_eq_one_or (signedCycleSign g O) with h | h <;> simp [h]
  have hdisj : Disjoint ((signedOrbits g).filter (fun O ↦ signedCycleSign g O = 1))
      ((signedOrbits g).filter (fun O ↦ signedCycleSign g O = -1)) := by
    rw [Finset.disjoint_filter]; intro O _ h1 h2; rw [h1] at h2; exact absurd h2 (by decide)
  rw [← Finset.sum_union hdisj, hpart]
  have hpwd : (signedOrbits g : Set (Finset (Fin n))).PairwiseDisjoint id := by
    intro O₁ hO₁ O₂ hO₂ hne; change Disjoint O₁ O₂; rw [Finset.disjoint_left]; intro x hx₁ hx₂
    rw [Finset.mem_coe, signedOrbits_def] at hO₁ hO₂
    obtain ⟨i₁, -, rfl⟩ := Finset.mem_image.mp hO₁
    obtain ⟨i₂, -, rfl⟩ := Finset.mem_image.mp hO₂
    exact hne ((signedCycleOrbit_eq_of_mem g hx₁).symm.trans (signedCycleOrbit_eq_of_mem g hx₂))
  have hbi : (signedOrbits g).biUnion id = Finset.univ := by
    ext x; simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
    refine ⟨signedCycleOrbit g x, ?_, self_mem_signedCycleOrbit g x⟩
    rw [signedOrbits_def]; exact Finset.mem_image_of_mem _ (Finset.mem_univ x)
  have hcard := Finset.card_biUnion hpwd
  rw [hbi, Finset.card_univ, Fintype.card_fin] at hcard; exact hcard.symm

private def insDesc (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => if y ≤ x then x :: y :: ys else y :: insDesc x ys
private def sortDesc : List ℕ → List ℕ | [] => [] | x :: xs => insDesc x (sortDesc xs)
private lemma insDesc_perm (x : ℕ) (l : List ℕ) : (insDesc x l).Perm (x :: l) := by
  induction l with
  | nil => exact .refl _
  | cons y ys ih =>
    unfold insDesc; split_ifs
    · exact .refl _
    · exact (ih.cons y).trans (List.Perm.swap x y ys)
private lemma sortDesc_perm (l : List ℕ) : (sortDesc l).Perm l := by
  induction l with
  | nil => exact .refl _
  | cons x xs ih => exact (insDesc_perm x _).trans (ih.cons x)
private lemma pairwise_insDesc {x : ℕ} {l : List ℕ} (hl : l.Pairwise (· ≥ ·)) :
    (insDesc x l).Pairwise (· ≥ ·) := by
  induction l with
  | nil => simp [insDesc]
  | cons y ys ih =>
    obtain ⟨hy, hys⟩ := List.pairwise_cons.mp hl
    unfold insDesc; split_ifs with hle
    · refine List.pairwise_cons.mpr ⟨fun z hz ↦ ?_, hl⟩
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact hle
      · exact (hy z hz').trans hle
    · refine List.pairwise_cons.mpr ⟨fun z hz ↦ ?_, ih hys⟩
      rcases ((insDesc_perm x ys).mem_iff.trans List.mem_cons).mp hz with rfl | hz'
      · omega
      · exact hy z hz'
private lemma pairwise_sortDesc (l : List ℕ) : (sortDesc l).Pairwise (· ≥ ·) := by
  induction l with | nil => simp [sortDesc] | cons _ _ ih => exact pairwise_insDesc ih
private lemma multiset_sort_eq_sortDesc (l : List ℕ) :
    (l : Multiset ℕ).sort (· ≥ ·) = sortDesc l := by
  apply List.Perm.eq_of_pairwise' (r := (· ≥ ·)) (Multiset.pairwise_sort _ (· ≥ ·))
    (pairwise_sortDesc l)
  rw [← Multiset.coe_eq_coe, Multiset.sort_eq]
  exact Multiset.coe_eq_coe.mpr (sortDesc_perm l).symm

private def finList : (n : ℕ) → List (Fin n) | 0 => [] | n + 1 => 0 :: (finList n).map Fin.succ
private lemma mem_finList {n : ℕ} (i : Fin n) : i ∈ finList n := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases (by simp [finList]) (fun j ↦ ?_) i
    simp only [finList, List.mem_cons, List.mem_map]; exact Or.inr ⟨j, ih j, rfl⟩
private lemma nodup_finList (n : ℕ) : (finList n).Nodup := by
  induction n with
  | zero => simp [finList]
  | succ n ih =>
    simp only [finList, List.nodup_cons, List.mem_map, not_exists, not_and]
    exact ⟨fun j _ h ↦ Fin.succ_ne_zero j h, ih.map (Fin.succ_injective n)⟩
private def iterPerm {n : ℕ} (g : SignedPerm n) : ℕ → Fin n → Fin n
  | 0, i => i
  | k + 1, i => g.perm (iterPerm g k i)
private lemma iterPerm_eq_pow {n : ℕ} (g : SignedPerm n) (k : ℕ) (i : Fin n) :
    iterPerm g k i = (g.perm ^ k) i := by
  induction k with
  | zero => simp [iterPerm]
  | succ k ih => rw [iterPerm, ih, pow_succ', Equiv.Perm.mul_apply]
private def orbitList {n : ℕ} (g : SignedPerm n) (i : Fin n) : List (Fin n) :=
  (finList n).filter (fun j ↦ (List.range n).any (fun k ↦ iterPerm g k i == j))
private lemma mem_orbitList_iff {n : ℕ} (g : SignedPerm n) (i j : Fin n) :
    j ∈ orbitList g i ↔ j ∈ signedCycleOrbit g i := by
  simp only [orbitList, List.mem_filter, mem_finList, true_and, List.any_eq_true, List.mem_range,
    beq_iff_eq, iterPerm_eq_pow, signedCycleOrbit_def, Finset.mem_image, Finset.mem_range]
private lemma nodup_orbitList {n : ℕ} (g : SignedPerm n) (i : Fin n) : (orbitList g i).Nodup :=
  (nodup_finList n).filter _
private lemma length_orbitList {n : ℕ} (g : SignedPerm n) (i : Fin n) :
    (orbitList g i).length = (signedCycleOrbit g i).card := by
  have htf : (orbitList g i).toFinset = signedCycleOrbit g i := by ext j; simp [mem_orbitList_iff]
  rw [← htf, List.toFinset_card_of_nodup (nodup_orbitList g i)]
private def orbitNegCount {n : ℕ} (g : SignedPerm n) (i : Fin n) : ℕ :=
  ((orbitList g i).filter (fun j ↦ g.sign j)).length
private lemma orbitNegCount_eq {n : ℕ} (g : SignedPerm n) (i : Fin n) :
    orbitNegCount g i = ((signedCycleOrbit g i).filter g.IsNegative).card := by
  have htf : ((orbitList g i).filter (fun j ↦ g.sign j)).toFinset =
      (signedCycleOrbit g i).filter g.IsNegative := by
    ext j; simp [mem_orbitList_iff, SignedPerm.isNegative_iff]
  rw [orbitNegCount, ← htf, List.toFinset_card_of_nodup ((nodup_orbitList g i).filter _)]
private def cycleRepList {n : ℕ} (g : SignedPerm n) : List (Fin n) :=
  (finList n).filter (fun i ↦ (orbitList g i).all (fun j ↦ decide (i ≤ j)))
private def fastSignedCycleType {n : ℕ} (g : SignedPerm n) : List ℕ × List ℕ :=
  (sortDesc (((cycleRepList g).filter (fun i ↦ orbitNegCount g i % 2 == 0)).map
      (fun i ↦ (orbitList g i).length)),
   sortDesc (((cycleRepList g).filter (fun i ↦ orbitNegCount g i % 2 == 1)).map
      (fun i ↦ (orbitList g i).length)))

private lemma signedCycleType_eq_fast {n : ℕ} (g : SignedPerm n) :
    signedCycleType g = fastSignedCycleType g := by
  have hrep_mem (i : Fin n) : i ∈ cycleRepList g ↔ ∀ j ∈ signedCycleOrbit g i, i ≤ j := by
    simp [cycleRepList, mem_finList, mem_orbitList_iff]
  have hinj_on : Set.InjOn (signedCycleOrbit g) {i : Fin n | i ∈ cycleRepList g} := by
    intro i₁ hi₁ i₂ hi₂ heq
    exact le_antisymm ((hrep_mem i₁).mp hi₁ i₂ (heq ▸ self_mem_signedCycleOrbit g i₂))
      ((hrep_mem i₂).mp hi₂ i₁ (heq.symm ▸ self_mem_signedCycleOrbit g i₁))
  have hpart (r : ℕ) (ε : ℤˣ)
      (hiff : ∀ i : Fin n, (orbitNegCount g i % 2 == r) = true ↔
        signedCycleSign g (signedCycleOrbit g i) = ε) :
      ((signedOrbits g).filter (fun O ↦ signedCycleSign g O = ε)).val.map Finset.card =
        ↑(((cycleRepList g).filter (fun i ↦ orbitNegCount g i % 2 == r)).map
          (fun i ↦ (orbitList g i).length)) := by
    let L := (cycleRepList g).filter (fun i ↦ orbitNegCount g i % 2 == r)
    have hL_nodup : L.Nodup := ((nodup_finList n).filter _).filter _
    have hL_inj : Set.InjOn (signedCycleOrbit g) (L.toFinset : Set (Fin n)) := fun i₁ h₁ i₂ h₂ h ↦
      hinj_on (List.mem_of_mem_filter (List.mem_toFinset.mp h₁))
        (List.mem_of_mem_filter (List.mem_toFinset.mp h₂)) h
    have himg : L.toFinset.image (signedCycleOrbit g) =
        (signedOrbits g).filter (fun O ↦ signedCycleSign g O = ε) := by
      ext O
      simp only [Finset.mem_image, List.mem_toFinset, L, List.mem_filter, Finset.mem_filter,
        signedOrbits_def, Finset.mem_univ, true_and]
      refine ⟨fun ⟨i, ⟨_, hb'⟩, hO⟩ ↦ hO ▸ ⟨⟨i, rfl⟩, (hiff i).mp hb'⟩, ?_⟩
      rintro ⟨⟨x, rfl⟩, hε⟩
      let m := (signedCycleOrbit g x).min' ⟨x, self_mem_signedCycleOrbit g x⟩
      have hm_mem : m ∈ signedCycleOrbit g x :=
        Finset.min'_mem (signedCycleOrbit g x) ⟨x, self_mem_signedCycleOrbit g x⟩
      have hm_orb : signedCycleOrbit g m = signedCycleOrbit g x :=
        signedCycleOrbit_eq_of_mem g hm_mem
      exact ⟨m, ⟨(hrep_mem m).mpr fun j hj ↦ Finset.min'_le _ j (hm_orb ▸ hj),
        (hiff m).mpr (hm_orb ▸ hε)⟩, hm_orb⟩
    have hval : L.toFinset.val = ↑L := by
      change ↑L.dedup = (↑L : Multiset (Fin n)); rw [List.dedup_eq_self.mpr hL_nodup]
    rw [← himg, Finset.image_val_of_injOn hL_inj, hval]
    change Multiset.map Finset.card (Multiset.map (signedCycleOrbit g) (Multiset.ofList L)) =
      Multiset.ofList (L.map (fun i ↦ (orbitList g i).length))
    rw [Multiset.map_map]
    exact congrArg Multiset.ofList (List.map_congr_left fun i _ ↦ (length_orbitList g i).symm)
  have hpos := hpart 0 1 fun i ↦ by
    rw [beq_iff_eq, orbitNegCount_eq, signedCycleSign_eq_one_iff, Nat.even_iff]
  have hneg := hpart 1 (-1) fun i ↦ by
    rw [beq_iff_eq, orbitNegCount_eq, signedCycleSign_eq_neg_one_iff, Nat.odd_iff]
  rw [signedCycleType_def, hpos, hneg, multiset_sort_eq_sortDesc, multiset_sort_eq_sortDesc]; rfl

/-- The identity signed permutation on `Fin n` has `n` positive fixed-point cycles `[1, ..., 1]`. -/
@[simp] theorem signedCycleType_one (n : ℕ) :
    signedCycleType (1 : SignedPerm n) = (List.replicate n 1, []) := by
  have horb (i : Fin n) : signedCycleOrbit (1 : SignedPerm n) i = {i} := by
    ext j; simp [mem_signedCycleOrbit_iff_sameCycle, eq_comm]
  have hsign (O : Finset (Fin n)) : signedCycleSign (1 : SignedPerm n) O = 1 := by
    simp [signedCycleSign_def]
  have hinj : Set.InjOn (signedCycleOrbit (1 : SignedPerm n))
      ((Finset.univ : Finset (Fin n)) : Set (Fin n)) := by
    intro a _ b _ h; rw [horb a, horb b] at h; exact Finset.singleton_injective h
  have hfilt : (signedOrbits (1 : SignedPerm n)).filter
      (fun O ↦ signedCycleSign (1 : SignedPerm n) O = 1) = signedOrbits 1 :=
    Finset.filter_true_of_mem fun O _ ↦ hsign O
  have hpos : ((signedOrbits (1 : SignedPerm n)).filter
      (fun O ↦ signedCycleSign (1 : SignedPerm n) O = 1)).val.map Finset.card =
      ↑(List.replicate n 1) := by
    rw [hfilt, signedOrbits_def, Finset.image_val_of_injOn hinj, Multiset.map_map]
    have hconst : (Finset.card ∘ signedCycleOrbit (1 : SignedPerm n)) =
        Function.const (Fin n) 1 := by ext i; simp [horb]
    have hcard : (Finset.univ : Finset (Fin n)).val.card = n := by
      change (Finset.univ : Finset (Fin n)).card = n; simp
    rw [hconst, Multiset.map_const, hcard, ← Multiset.coe_replicate]
  have hneg : ((signedOrbits (1 : SignedPerm n)).filter
      (fun O ↦ signedCycleSign (1 : SignedPerm n) O = -1)) = ∅ := by ext O; simp [hsign]
  have hrep : ∀ k, sortDesc (List.replicate k 1) = List.replicate k 1 := by
    intro k; induction k with
    | zero => rfl
    | succ m ih =>
      rw [List.replicate_succ, sortDesc, ih]
      cases m <;> rfl
  rw [signedCycleType_def, hpos, hneg, multiset_sort_eq_sortDesc, hrep n]; simp

private lemma bool_sign_xor (s t : Bool) :
    (if xor s t = true then (-1 : ℤˣ) else 1) =
      (if s = true then (-1 : ℤˣ) else 1) * (if t = true then (-1 : ℤˣ) else 1) := by
  cases s <;> cases t <;> rfl
private def mapOrbitEmbedding {n : ℕ} (u : SignedPerm n) : Finset (Fin n) ↪ Finset (Fin n) where
  toFun O := O.map u.perm.toEmbedding
  inj' O₁ O₂ h := by ext x; simpa using Finset.ext_iff.mp h (u.perm x)
@[simp] private lemma mapOrbitEmbedding_apply {n : ℕ} (u : SignedPerm n) (O : Finset (Fin n)) :
    mapOrbitEmbedding u O = O.map u.perm.toEmbedding := rfl
private lemma signedCycleOrbit_conj {n : ℕ} (u g : SignedPerm n) (i : Fin n) :
    signedCycleOrbit (u * g * u⁻¹) (u.perm i) =
      mapOrbitEmbedding u (signedCycleOrbit g i) := by
  ext x
  simp only [mapOrbitEmbedding_apply, mem_signedCycleOrbit_iff_sameCycle, Finset.mem_map,
    Equiv.coe_toEmbedding, SignedPerm.mul_perm, SignedPerm.inv_perm, Equiv.Perm.sameCycle_conj]
  exact ⟨fun h ↦ ⟨u.perm⁻¹ x, by simpa using h, by simp⟩, fun ⟨j, hj, hx⟩ ↦ hx ▸ by simpa using hj⟩
private lemma signedCycleSign_conj_orbit {n : ℕ} (u g : SignedPerm n) (i : Fin n) :
    signedCycleSign (u * g * u⁻¹) (mapOrbitEmbedding u (signedCycleOrbit g i)) =
      signedCycleSign g (signedCycleOrbit g i) := by
  rw [mapOrbitEmbedding_apply, signedCycleSign_def, Finset.prod_map]
  have hsign (j : Fin n) :
      (u * g * u⁻¹).sign (u.perm j) = xor (u.sign (g.perm j)) (xor (g.sign j) (u.sign j)) := by
    simp [mul_assoc]
  simp only [Equiv.coe_toEmbedding, hsign, bool_sign_xor, Finset.prod_mul_distrib]
  have hperm_prod :
      (∏ j ∈ signedCycleOrbit g i, if u.sign (g.perm j) = true then (-1 : ℤˣ) else 1) =
        ∏ j ∈ signedCycleOrbit g i, if u.sign j = true then (-1 : ℤˣ) else 1 := by
    conv_rhs => rw [← image_perm_signedCycleOrbit g i]
    rw [Finset.prod_image (fun a _ b _ hab ↦ g.perm.injective hab)]
  rw [hperm_prod]
  set z : ℤˣ := ∏ j ∈ signedCycleOrbit g i, if u.sign j = true then (-1 : ℤˣ) else 1
  set w : ℤˣ := ∏ j ∈ signedCycleOrbit g i, if g.sign j = true then (-1 : ℤˣ) else 1
  rw [mul_comm w z, ← mul_assoc, Int.units_mul_self z, one_mul]
  exact (signedCycleSign_def g (signedCycleOrbit g i)).symm

/-- Conjugating `g` by any `u : SignedPerm n` preserves Carter's signed cycle-type. -/
@[simp] theorem signedCycleType_conj {n : ℕ} (u g : SignedPerm n) :
    signedCycleType (u * g * u⁻¹) = signedCycleType g := by
  have horbs : signedOrbits (u * g * u⁻¹) = (signedOrbits g).map (mapOrbitEmbedding u) := by
    ext O'
    simp only [signedOrbits_def, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_map]
    refine ⟨?_, fun ⟨O, ⟨i, hi⟩, hO'⟩ ↦ ⟨u.perm i, hO' ▸ hi ▸ signedCycleOrbit_conj u g i⟩⟩
    rintro ⟨k, rfl⟩
    refine ⟨signedCycleOrbit g (u.perm⁻¹ k), ⟨u.perm⁻¹ k, rfl⟩, ?_⟩
    have hk := signedCycleOrbit_conj u g (u.perm⁻¹ k); simpa using hk.symm
  have hfilt (ε : ℤˣ) :
      ((signedOrbits (u * g * u⁻¹)).filter (fun O ↦ signedCycleSign (u * g * u⁻¹) O = ε)).val.map
          Finset.card =
        ((signedOrbits g).filter (fun O ↦ signedCycleSign g O = ε)).val.map Finset.card := by
    have hf : (signedOrbits (u * g * u⁻¹)).filter (fun O ↦ signedCycleSign (u * g * u⁻¹) O = ε) =
        ((signedOrbits g).filter (fun O ↦ signedCycleSign g O = ε)).map (mapOrbitEmbedding u) := by
      rw [horbs]; ext O'; simp only [Finset.mem_filter, Finset.mem_map]
      refine ⟨?_, ?_⟩
      · rintro ⟨⟨O, hO, rfl⟩, hε⟩
        rw [signedOrbits_def] at hO; obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hO
        refine ⟨signedCycleOrbit g i, ⟨?_, ?_⟩, rfl⟩
        · rw [signedOrbits_def]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
        · rwa [signedCycleSign_conj_orbit] at hε
      · rintro ⟨O, ⟨hO, hε⟩, rfl⟩
        rw [signedOrbits_def] at hO; obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hO
        refine ⟨⟨signedCycleOrbit g i, ?_, rfl⟩, ?_⟩
        · rw [signedOrbits_def]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
        · rwa [signedCycleSign_conj_orbit]
    rw [hf, Finset.map_val, Multiset.map_map]; refine Multiset.map_congr rfl fun O _ ↦ by simp
  rw [signedCycleType_def, signedCycleType_def, hfilt 1, hfilt (-1)]

/-- Conjugacy invariance of `signedCycleType` across `SignedPerm n`. -/
theorem signedCycleType_eq_of_isConj {n : ℕ} {g h : SignedPerm n} (hconj : IsConj g h) :
    signedCycleType g = signedCycleType h := by
  obtain ⟨u, rfl⟩ := isConj_iff.mp hconj; exact (signedCycleType_conj u g).symm
/-- Conjugacy invariance of `signedCycleType` across `SignedPerm.typeDSubgroup n`. -/
theorem signedCycleType_eq_of_isConj_typeDSubgroup {n : ℕ} {a b : SignedPerm.typeDSubgroup n}
    (hconj : IsConj a b) :
    signedCycleType (a : SignedPerm n) = signedCycleType (b : SignedPerm n) :=
  signedCycleType_eq_of_isConj ((SignedPerm.typeDSubgroup n).subtype.map_isConj hconj)

/-! ## Section 3: Basis Action, Signed Cycle-Types, and Worked Classes 8–12 in $W(D_4)$ -/

/-- Left Euclidean action of `w : d4RootDatum.weylGroup` on `Fin 4 → R`. -/
noncomputable def d4WeylEuclidAct {R : Type*} [Ring R] (w : d4RootDatum.weylGroup)
    (v : Fin 4 → R) : Fin 4 → R :=
  signedPermEuclidAct (d4WeylEquivTypeD w : SignedPerm 4) v
lemma d4WeylEuclidAct_def {R : Type*} [Ring R] (w : d4RootDatum.weylGroup) (v : Fin 4 → R) :
    d4WeylEuclidAct w v = signedPermEuclidAct (d4WeylEquivTypeD w : SignedPerm 4) v := by rfl
@[simp] theorem d4WeylEuclidAct_one {R : Type*} [Ring R] (v : Fin 4 → R) :
    d4WeylEuclidAct 1 v = v := by
  rw [d4WeylEuclidAct_def, map_one, Subgroup.coe_one, signedPermEuclidAct_one]
theorem d4WeylEuclidAct_mul {R : Type*} [Ring R] (w₁ w₂ : d4RootDatum.weylGroup) (v : Fin 4 → R) :
    d4WeylEuclidAct (w₁ * w₂) v = d4WeylEuclidAct w₁ (d4WeylEuclidAct w₂ v) := by
  rw [d4WeylEuclidAct_def, map_mul, Subgroup.coe_mul, signedPermEuclidAct_mul]; rfl
/-- Carter's signed cycle-type `(posCycles, negCycles)` on `d4RootDatum.weylGroup`. -/
noncomputable def d4SignedCycleType (w : d4RootDatum.weylGroup) : List ℕ × List ℕ :=
  signedCycleType (d4WeylEquivTypeD w : SignedPerm 4)
lemma d4SignedCycleType_def (w : d4RootDatum.weylGroup) :
    d4SignedCycleType w = signedCycleType (d4WeylEquivTypeD w : SignedPerm 4) := by rfl
@[simp] theorem d4SignedCycleType_one : d4SignedCycleType 1 = ([1, 1, 1, 1], []) := by
  rw [d4SignedCycleType_def, map_one, Subgroup.coe_one, signedCycleType_one]; rfl
/-- Conjugacy invariance of `d4SignedCycleType` in $W(D_4)$. -/
theorem d4SignedCycleType_eq_of_isConj {w₁ w₂ : d4RootDatum.weylGroup} (h : IsConj w₁ w₂) :
    d4SignedCycleType w₁ = d4SignedCycleType w₂ :=
  signedCycleType_eq_of_isConj_typeDSubgroup (d4WeylEquivTypeD.toMonoidHom.map_isConj h)

private def d4SignedPermWordProd (ω : List (Fin 4)) : SignedPerm 4 := (ω.map d4SignedPermGen).prod
private lemma coe_d4WeylEquivTypeD_wordProd (ω : List (Fin 4)) :
    (d4WeylEquivTypeD (d4WordProd ω) : SignedPerm 4) = d4SignedPermWordProd ω := by
  induction ω with
  | nil => simp [d4SignedPermWordProd]
  | cons i l ih =>
    rw [d4WordProd_cons, map_mul, Subgroup.coe_mul, d4WeylEquivTypeD_simpleRefl, coe_d4TypeDGen, ih]
    simp only [d4SignedPermWordProd, List.map_cons, List.prod_cons]
/-- Identification of the four Bourbaki simple reflections of $W(D_4)$ with $s_{e_1 - e_2}$,
$s_{e_2 - e_3}$, $s_{e_3 - e_4}$, and $s_{e_3 + e_4}$. -/
theorem coe_d4WeylEquivTypeD_simpleRefl_eq_euclid :
    (d4WeylEquivTypeD (d4SimpleRefl 0) : SignedPerm 4) = signedDiffRefl 0 1 ∧
      (d4WeylEquivTypeD (d4SimpleRefl 1) : SignedPerm 4) = signedDiffRefl 1 2 ∧
      (d4WeylEquivTypeD (d4SimpleRefl 2) : SignedPerm 4) = signedDiffRefl 2 3 ∧
      (d4WeylEquivTypeD (d4SimpleRefl 3) : SignedPerm 4) = signedSumRefl 2 3 := by
  simp only [d4WeylEquivTypeD_simpleRefl, coe_d4TypeDGen]
  exact ⟨by decide, by decide, by decide, by decide⟩

private lemma euclidAct_refl_helper {g : SignedPerm 4} {α v : Fin 4 → ℚ}
    (h : ∀ k : Fin 4, signedPermEuclidAct g v k = euclidRootRefl α v k) :
    signedPermEuclidAct g v = euclidRootRefl α v := funext h
/-- Each simple reflection `d4SimpleRefl i` acts on $\mathbb{Q}^4$ via `d4WeylEuclidAct` as the
orthogonal root reflection `euclidRootRefl (d4SimpleRootEuclid i)`. -/
theorem d4WeylEuclidAct_simpleRefl_eq_euclidRootRefl (i : Fin 4) (v : Fin 4 → ℚ) :
    d4WeylEuclidAct (d4SimpleRefl i) v = euclidRootRefl (d4SimpleRootEuclid i) v := by
  obtain ⟨h0, h1, h2, h3⟩ := coe_d4WeylEquivTypeD_simpleRefl_eq_euclid
  rw [d4WeylEuclidAct_def]
  match i with
  | 0 =>
    rw [h0, d4SimpleRootEuclid_zero]; refine euclidAct_refl_helper fun k ↦ ?_
    fin_cases k <;> simp [euclidRootRefl_apply, dotProduct, Fin.sum_univ_four, d4StdBasis_apply,
      Equiv.swap_apply_def]
  | 1 =>
    rw [h1, d4SimpleRootEuclid_one]; refine euclidAct_refl_helper fun k ↦ ?_
    fin_cases k <;> simp [euclidRootRefl_apply, dotProduct, Fin.sum_univ_four, d4StdBasis_apply,
      Equiv.swap_apply_def]
  | 2 =>
    rw [h2, d4SimpleRootEuclid_two]; refine euclidAct_refl_helper fun k ↦ ?_
    fin_cases k <;> simp [euclidRootRefl_apply, dotProduct, Fin.sum_univ_four, d4StdBasis_apply,
      Equiv.swap_apply_def]
  | 3 =>
    rw [h3, d4SimpleRootEuclid_three]; refine euclidAct_refl_helper fun k ↦ ?_
    fin_cases k <;> simp [euclidRootRefl_apply, dotProduct, Fin.sum_univ_four, d4StdBasis_apply,
      Equiv.swap_apply_def]

private lemma d4WeylEuclidAct_wordProd_stdBasis_eq {ω : List (Fin 4)} {i j : Fin 4}
    (hp : (d4SignedPermWordProd ω).perm i = j) (hs : (d4SignedPermWordProd ω).sign i = false) :
    d4WeylEuclidAct (d4WordProd ω) (d4StdBasis i) = d4StdBasis j := by
  rw [d4WeylEuclidAct_def, coe_d4WeylEquivTypeD_wordProd, d4StdBasis_def, d4StdBasis_def,
    signedPermEuclidAct_single, hp, hs]; simp
private lemma d4WeylEuclidAct_wordProd_stdBasis_eq_neg {ω : List (Fin 4)} {i j : Fin 4}
    (hp : (d4SignedPermWordProd ω).perm i = j) (hs : (d4SignedPermWordProd ω).sign i = true) :
    d4WeylEuclidAct (d4WordProd ω) (d4StdBasis i) = -d4StdBasis j := by
  rw [d4WeylEuclidAct_def, coe_d4WeylEquivTypeD_wordProd, d4StdBasis_def, d4StdBasis_def,
    signedPermEuclidAct_single, hp, hs]; simp [Pi.single_neg]
private lemma d4SignedCycleType_wordProd_eq {ω : List (Fin 4)} {ct : List ℕ × List ℕ}
    (h : fastSignedCycleType (d4SignedPermWordProd ω) = ct) :
    d4SignedCycleType (d4WordProd ω) = ct := by
  rw [d4SignedCycleType_def, coe_d4WeylEquivTypeD_wordProd, signedCycleType_eq_fast, h]

/-- Worked derivation for conjugacy class $8$ ($w = s_1 s_3 s_4$): $e_1 \leftrightarrow e_2$,
$e_3 \mapsto -e_3$, $e_4 \mapsto -e_4$, and signed cycle-type `([2], [1, 1])`. -/
theorem d4Class8_basis_and_cycleType :
    d4WeylEuclidAct (d4WordProd [0, 2, 3]) (d4StdBasis 0) = d4StdBasis 1 ∧
      d4WeylEuclidAct (d4WordProd [0, 2, 3]) (d4StdBasis 1) = d4StdBasis 0 ∧
      d4WeylEuclidAct (d4WordProd [0, 2, 3]) (d4StdBasis 2) = -d4StdBasis 2 ∧
      d4WeylEuclidAct (d4WordProd [0, 2, 3]) (d4StdBasis 3) = -d4StdBasis 3 ∧
      d4SignedCycleType (d4WordProd [0, 2, 3]) = ([2], [1, 1]) :=
  ⟨d4WeylEuclidAct_wordProd_stdBasis_eq (by decide) (by decide),
   d4WeylEuclidAct_wordProd_stdBasis_eq (by decide) (by decide),
   d4WeylEuclidAct_wordProd_stdBasis_eq_neg (by decide) (by decide),
   d4WeylEuclidAct_wordProd_stdBasis_eq_neg (by decide) (by decide),
   d4SignedCycleType_wordProd_eq (by decide)⟩
/-- Worked derivation for conjugacy class $9$ ($w = s_3 s_2 s_4$): $e_1 \mapsto e_1$,
$e_2 \mapsto e_4$, $e_3 \mapsto -e_3$, $e_4 \mapsto -e_2$, and signed cycle-type `([1], [2, 1])`. -/
theorem d4Class9_basis_and_cycleType :
    d4WeylEuclidAct (d4WordProd [2, 1, 3]) (d4StdBasis 0) = d4StdBasis 0 ∧
      d4WeylEuclidAct (d4WordProd [2, 1, 3]) (d4StdBasis 1) = d4StdBasis 3 ∧
      d4WeylEuclidAct (d4WordProd [2, 1, 3]) (d4StdBasis 2) = -d4StdBasis 2 ∧
      d4WeylEuclidAct (d4WordProd [2, 1, 3]) (d4StdBasis 3) = -d4StdBasis 1 ∧
      d4SignedCycleType (d4WordProd [2, 1, 3]) = ([1], [2, 1]) :=
  ⟨d4WeylEuclidAct_wordProd_stdBasis_eq (by decide) (by decide),
   d4WeylEuclidAct_wordProd_stdBasis_eq (by decide) (by decide),
   d4WeylEuclidAct_wordProd_stdBasis_eq_neg (by decide) (by decide),
   d4WeylEuclidAct_wordProd_stdBasis_eq_neg (by decide) (by decide),
   d4SignedCycleType_wordProd_eq (by decide)⟩
/-- Worked derivation for conjugacy class $10$ ($w = s_1 s_4 s_2 s_3$): $e_1 \mapsto e_2$,
$e_2 \mapsto -e_4$, $e_3 \mapsto -e_3$, $e_4 \mapsto e_1$, and signed cycle-type `([], [3, 1])`. -/
theorem d4Class10_basis_and_cycleType :
    d4WeylEuclidAct (d4WordProd [0, 3, 1, 2]) (d4StdBasis 0) = d4StdBasis 1 ∧
      d4WeylEuclidAct (d4WordProd [0, 3, 1, 2]) (d4StdBasis 1) = -d4StdBasis 3 ∧
      d4WeylEuclidAct (d4WordProd [0, 3, 1, 2]) (d4StdBasis 2) = -d4StdBasis 2 ∧
      d4WeylEuclidAct (d4WordProd [0, 3, 1, 2]) (d4StdBasis 3) = d4StdBasis 0 ∧
      d4SignedCycleType (d4WordProd [0, 3, 1, 2]) = ([], [3, 1]) :=
  ⟨d4WeylEuclidAct_wordProd_stdBasis_eq (by decide) (by decide),
   d4WeylEuclidAct_wordProd_stdBasis_eq_neg (by decide) (by decide),
   d4WeylEuclidAct_wordProd_stdBasis_eq_neg (by decide) (by decide),
   d4WeylEuclidAct_wordProd_stdBasis_eq (by decide) (by decide),
   d4SignedCycleType_wordProd_eq (by decide)⟩
/-- Classical reflection factorization of the $s_1$-conjugate of `d4Class11Word`:
$s_1 (s_3 s_2 s_4 s_3 s_2 s_1) s_1 = s_{e_1 - e_4} s_{e_1 - e_2} s_{e_3 + e_4} s_{e_2 - e_3}$. -/
theorem d4Class11_conj_s1_euclid_factorization :
    (d4WeylEquivTypeD (d4SimpleRefl 0 * d4WordProd d4Class11Word * d4SimpleRefl 0) :
        SignedPerm 4) =
      signedDiffRefl 0 3 * signedDiffRefl 0 1 * signedSumRefl 2 3 * signedDiffRefl 1 2 := by
  have hw : d4SimpleRefl 0 * d4WordProd d4Class11Word * d4SimpleRefl 0 =
      d4WordProd ([0] ++ d4Class11Word ++ [0]) := by simp [mul_assoc]
  rw [hw, coe_d4WeylEquivTypeD_wordProd]; decide
/-- Worked derivation for conjugacy class $11$ ($D_4(a_1)$): $e_1 \mapsto e_2 \mapsto -e_1$,
$e_3 \mapsto e_4 \mapsto -e_3$, and signed cycle-type `([], [2, 2])`. -/
theorem d4Class11_basis_and_cycleType :
    let w' := d4SimpleRefl 0 * d4WordProd d4Class11Word * d4SimpleRefl 0
    d4WeylEuclidAct w' (d4StdBasis 0) = d4StdBasis 1 ∧
      d4WeylEuclidAct w' (d4StdBasis 1) = -d4StdBasis 0 ∧
      d4WeylEuclidAct w' (d4StdBasis 2) = d4StdBasis 3 ∧
      d4WeylEuclidAct w' (d4StdBasis 3) = -d4StdBasis 2 ∧
      d4SignedCycleType (d4WordProd d4Class11Word) = ([], [2, 2]) ∧
      d4SignedCycleType w' = ([], [2, 2]) := by
  have hw' : d4SimpleRefl 0 * d4WordProd d4Class11Word * d4SimpleRefl 0 =
      d4WordProd ([0] ++ d4Class11Word ++ [0]) := by simp [mul_assoc]
  dsimp only; rw [hw']
  exact ⟨d4WeylEuclidAct_wordProd_stdBasis_eq (by decide) (by decide),
    d4WeylEuclidAct_wordProd_stdBasis_eq_neg (by decide) (by decide),
    d4WeylEuclidAct_wordProd_stdBasis_eq (by decide) (by decide),
    d4WeylEuclidAct_wordProd_stdBasis_eq_neg (by decide) (by decide),
    d4SignedCycleType_wordProd_eq (by decide),
    d4SignedCycleType_wordProd_eq (by decide)⟩
/-- Classical reflection factorization of the class-$12$ element ($4A_1$):
$s_1 s_2 s_3 s_4 s_2 s_1 s_2 s_3 s_4 s_2 s_3 s_4 =
s_{e_2 - e_3} s_{e_1 - e_4} s_{e_1 + e_4} s_{e_2 + e_3}$. -/
theorem d4Class12_euclid_factorization :
    (d4WeylEquivTypeD (d4WordProd d4Class12Word) : SignedPerm 4) =
      signedDiffRefl 1 2 * signedDiffRefl 0 3 * signedSumRefl 0 3 * signedSumRefl 1 2 := by
  rw [coe_d4WeylEquivTypeD_wordProd]; decide
/-- Worked derivation for conjugacy class $12$ ($4A_1$): $e_i \mapsto -e_i$ for all $i$ and signed
cycle-type `([], [1, 1, 1, 1])`. -/
theorem d4Class12_basis_and_cycleType :
    (∀ i : Fin 4, d4WeylEuclidAct (d4WordProd d4Class12Word) (d4StdBasis i) = -d4StdBasis i) ∧
      d4SignedCycleType (d4WordProd d4Class12Word) = ([], [1, 1, 1, 1]) := by
  refine ⟨fun i ↦ ?_, d4SignedCycleType_wordProd_eq (by decide)⟩
  fin_cases i <;> exact d4WeylEuclidAct_wordProd_stdBasis_eq_neg (by decide) (by decide)

/-! ## Section 4: The Thirteen Conjugacy Classes ($192$ Reduced Words) and Order Partition -/

/-- Representative words of the $13$ conjugacy classes of $W(D_4)$. -/
def d4ConjClassRepWord : Fin 13 → List (Fin 4)
  | 0 => [] | 1 => [0] | 2 => [0, 1] | 3 => [0, 2] | 4 => [0, 3] | 5 => [2, 3]
  | 6 => [0, 1, 2] | 7 => [0, 1, 3] | 8 => [0, 2, 3] | 9 => [2, 1, 3]
  | 10 => [0, 3, 1, 2] | 11 => [2, 1, 3, 2, 1, 0]
  | 12 => [0, 1, 2, 3, 1, 0, 1, 2, 3, 1, 2, 3]
/-- Representative element `d4WordProd (d4ConjClassRepWord c)` of conjugacy class `c`. -/
noncomputable def d4ConjClassRep (c : Fin 13) : d4RootDatum.weylGroup :=
  d4WordProd (d4ConjClassRepWord c)
lemma d4ConjClassRep_def (c : Fin 13) :
    d4ConjClassRep c = d4WordProd (d4ConjClassRepWord c) := by rfl
/-- Cardinality of each of the $13$ conjugacy classes of $W(D_4)$. -/
def d4ConjClassSize : Fin 13 → ℕ
  | 0 => 1 | 1 => 12 | 2 => 32 | 3 => 6 | 4 => 6 | 5 => 6
  | 6 => 24 | 7 => 24 | 8 => 12 | 9 => 24 | 10 => 32 | 11 => 12 | 12 => 1
/-- Element order of each of the $13$ conjugacy classes of $W(D_4)$. -/
def d4ConjClassOrder : Fin 13 → ℕ
  | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 2 | 4 => 2 | 5 => 2
  | 6 => 4 | 7 => 4 | 8 => 2 | 9 => 4 | 10 => 6 | 11 => 4 | 12 => 2
/-- Carter signed cycle-type `(posCycles, negCycles)` of each conjugacy class of $W(D_4)$. -/
def d4ConjClassCycleType : Fin 13 → List ℕ × List ℕ
  | 0 => ([1, 1, 1, 1], []) | 1 => ([2, 1, 1], []) | 2 => ([3, 1], [])
  | 3 => ([2, 2], []) | 4 => ([2, 2], []) | 5 => ([1, 1], [1, 1])
  | 6 => ([4], []) | 7 => ([4], []) | 8 => ([2], [1, 1]) | 9 => ([1], [2, 1])
  | 10 => ([], [3, 1]) | 11 => ([], [2, 2]) | 12 => ([], [1, 1, 1, 1])

/-- Complete list of $192$ reduced words across the $13$ conjugacy classes of $W(D_4)$. -/
def d4ConjClassTableWords : Fin 13 → List (List (Fin 4))
  | 0 => [[]]
  | 1 => [[0], [1], [2], [3], [1, 0, 1], [2, 1, 2], [3, 1, 3], [2, 1, 0, 1, 2], [3, 2, 1, 3, 2],
          [3, 1, 0, 1, 3], [3, 2, 1, 0, 1, 3, 2], [1, 3, 2, 1, 0, 1, 3, 2, 1]]
  | 2 => [[1, 0], [0, 1], [2, 1], [3, 1], [1, 2], [1, 3], [2, 1, 2, 0], [3, 1, 3, 0],
          [2, 1, 0, 1], [3, 1, 0, 1], [1, 0, 1, 2], [2, 0, 1, 2], [3, 2, 1, 2], [2, 1, 3, 2],
          [3, 1, 3, 2], [1, 0, 1, 3], [3, 0, 1, 3], [3, 2, 1, 3], [3, 2, 1, 3, 2, 0],
          [3, 2, 1, 0, 1, 2], [2, 1, 0, 1, 3, 2], [3, 1, 0, 1, 3, 2], [3, 2, 0, 1, 3, 2],
          [3, 2, 1, 0, 1, 3], [3, 2, 1, 3, 2, 1, 0, 1], [3, 2, 1, 0, 1, 3, 2, 1],
          [2, 1, 2, 0, 1, 3, 2, 1], [1, 3, 2, 0, 1, 3, 2, 1], [3, 1, 3, 0, 1, 3, 2, 1],
          [3, 1, 3, 2, 1, 0, 1, 2], [1, 3, 2, 1, 0, 1, 3, 2], [2, 1, 3, 2, 1, 0, 1, 3]]
  | 3 => [[2, 0], [1, 2, 0, 1], [2, 1, 2, 0, 1, 2], [3, 1, 2, 0, 1, 3], [3, 2, 1, 2, 0, 1, 3, 2],
          [3, 1, 3, 2, 1, 0, 1, 3, 2, 1]]
  | 4 => [[3, 0], [1, 3, 0, 1], [3, 1, 3, 0, 1, 3], [2, 1, 3, 0, 1, 2], [3, 2, 1, 3, 0, 1, 3, 2],
          [2, 1, 3, 2, 1, 0, 1, 3, 2, 1]]
  | 5 => [[3, 2], [1, 3, 2, 1], [0, 1, 3, 2, 1, 0], [3, 2, 1, 3, 2, 1], [3, 2, 0, 1, 3, 2, 1, 0],
          [1, 3, 2, 1, 0, 1, 3, 2, 1, 0]]
  | 6 => [[2, 1, 0], [1, 2, 0], [2, 0, 1], [0, 1, 2], [3, 1, 3, 2, 0], [3, 2, 1, 3, 0],
          [2, 1, 2, 0, 1], [3, 1, 2, 0, 1], [1, 2, 0, 1, 2], [3, 0, 1, 3, 2], [1, 2, 0, 1, 3],
          [3, 2, 0, 1, 3], [2, 1, 3, 2, 1, 0, 1], [2, 1, 0, 1, 3, 2, 1], [1, 3, 0, 1, 3, 2, 1],
          [1, 3, 2, 1, 0, 1, 2], [3, 2, 1, 2, 0, 1, 2], [2, 1, 2, 0, 1, 3, 2],
          [3, 1, 2, 0, 1, 3, 2], [3, 2, 1, 2, 0, 1, 3], [3, 2, 1, 2, 0, 1, 3, 2, 1],
          [3, 1, 3, 2, 0, 1, 3, 2, 1], [3, 1, 3, 2, 1, 0, 1, 3, 2], [3, 2, 1, 3, 2, 1, 0, 1, 3]]
  | 7 => [[3, 1, 0], [1, 3, 0], [3, 0, 1], [0, 1, 3], [3, 2, 1, 2, 0], [2, 1, 3, 2, 0],
          [2, 1, 3, 0, 1], [3, 1, 3, 0, 1], [3, 2, 0, 1, 2], [1, 3, 0, 1, 2], [2, 0, 1, 3, 2],
          [1, 3, 0, 1, 3], [3, 1, 3, 2, 1, 0, 1], [3, 1, 0, 1, 3, 2, 1], [1, 2, 0, 1, 3, 2, 1],
          [3, 2, 1, 3, 0, 1, 2], [2, 1, 3, 0, 1, 3, 2], [3, 1, 3, 0, 1, 3, 2],
          [1, 3, 2, 1, 0, 1, 3], [3, 2, 1, 3, 0, 1, 3], [2, 1, 3, 2, 0, 1, 3, 2, 1],
          [3, 2, 1, 3, 0, 1, 3, 2, 1], [3, 2, 1, 3, 2, 1, 0, 1, 2], [2, 1, 3, 2, 1, 0, 1, 3, 2]]
  | 8 => [[3, 2, 0], [1, 3, 2, 0, 1], [1, 0, 1, 3, 2, 1, 0], [2, 1, 3, 2, 0, 1, 2],
          [3, 1, 3, 2, 0, 1, 3], [3, 1, 2, 0, 1, 3, 2, 1, 0], [2, 1, 3, 0, 1, 3, 2, 1, 0],
          [3, 2, 1, 3, 2, 0, 1, 3, 2], [2, 1, 3, 2, 1, 0, 1, 3, 2, 1, 0],
          [3, 1, 3, 2, 1, 0, 1, 3, 2, 1, 0], [3, 2, 1, 3, 2, 0, 1, 3, 2, 1, 0],
          [3, 2, 1, 3, 2, 1, 0, 1, 3, 2, 1]]
  | 9 => [[3, 2, 1], [3, 1, 2], [1, 3, 2], [2, 1, 3], [1, 3, 2, 1, 0], [3, 2, 1, 0, 1],
          [0, 1, 3, 2, 1], [2, 1, 3, 2, 1], [3, 1, 3, 2, 1], [3, 1, 0, 1, 2], [1, 0, 1, 3, 2],
          [2, 1, 0, 1, 3], [2, 0, 1, 3, 2, 1, 0], [3, 0, 1, 3, 2, 1, 0], [3, 2, 1, 3, 2, 1, 0],
          [3, 2, 1, 3, 2, 0, 1], [3, 2, 0, 1, 3, 2, 1], [3, 1, 3, 2, 0, 1, 2],
          [1, 3, 2, 0, 1, 3, 2], [2, 1, 3, 2, 0, 1, 3], [3, 2, 1, 0, 1, 3, 2, 1, 0],
          [2, 1, 2, 0, 1, 3, 2, 1, 0], [1, 3, 2, 0, 1, 3, 2, 1, 0], [3, 1, 3, 0, 1, 3, 2, 1, 0]]
  | 10 => [[3, 2, 1, 0], [3, 1, 2, 0], [1, 3, 2, 0], [2, 1, 3, 0], [3, 2, 0, 1], [3, 0, 1, 2],
           [0, 1, 3, 2], [2, 0, 1, 3], [1, 3, 2, 1, 0, 1], [2, 1, 3, 2, 0, 1], [3, 1, 3, 2, 0, 1],
           [1, 0, 1, 3, 2, 1], [1, 3, 2, 0, 1, 2], [1, 3, 2, 0, 1, 3], [2, 1, 0, 1, 3, 2, 1, 0],
           [3, 1, 0, 1, 3, 2, 1, 0], [1, 2, 0, 1, 3, 2, 1, 0], [1, 3, 0, 1, 3, 2, 1, 0],
           [3, 1, 2, 0, 1, 3, 2, 1], [2, 1, 3, 0, 1, 3, 2, 1], [2, 1, 3, 2, 1, 0, 1, 2],
           [3, 2, 1, 3, 2, 0, 1, 2], [2, 1, 3, 2, 0, 1, 3, 2], [3, 1, 3, 2, 0, 1, 3, 2],
           [3, 1, 3, 2, 1, 0, 1, 3], [3, 2, 1, 3, 2, 0, 1, 3], [3, 2, 1, 2, 0, 1, 3, 2, 1, 0],
           [2, 1, 3, 2, 0, 1, 3, 2, 1, 0], [3, 1, 3, 2, 0, 1, 3, 2, 1, 0],
           [3, 2, 1, 3, 0, 1, 3, 2, 1, 0], [3, 2, 1, 3, 2, 0, 1, 3, 2, 1],
           [3, 2, 1, 3, 2, 1, 0, 1, 3, 2]]
  | 11 => [[2, 1, 3, 2, 1, 0], [3, 1, 3, 2, 1, 0], [3, 2, 1, 2, 0, 1], [3, 2, 1, 3, 0, 1],
           [2, 0, 1, 3, 2, 1], [3, 0, 1, 3, 2, 1], [3, 1, 2, 0, 1, 2], [3, 1, 3, 0, 1, 2],
           [1, 2, 0, 1, 3, 2], [1, 3, 0, 1, 3, 2], [2, 1, 2, 0, 1, 3], [2, 1, 3, 0, 1, 3]]
  | 12 => [[3, 2, 1, 3, 2, 1, 0, 1, 3, 2, 1, 0]]
private def d4ConjClassWitnesses : Fin 13 → List (List (Fin 4))
  | 0 => [[]]
  | 1 => [[], [0, 1], [1, 2, 0, 1], [1, 3, 0, 1], [1], [2, 0, 1], [3, 0, 1], [2, 1], [3, 2, 0, 1],
          [3, 1], [3, 2, 1], [1, 3, 2, 1]]
  | 2 => [[0], [], [0, 1, 2, 0], [0, 1, 3, 0], [0, 1, 2], [0, 1, 3], [2, 0], [3, 0], [1, 2, 0],
          [1, 3, 0], [1, 2], [2], [2, 0, 1, 3, 0], [2, 0, 1, 3], [3, 0, 1, 2], [1, 3], [3],
          [3, 0, 1, 2, 0], [3, 2, 0], [2, 1, 3, 0], [2, 1, 3], [3, 1, 2], [3, 2], [3, 1, 2, 0],
          [1, 3, 2, 0], [0, 1, 3, 2, 0], [2, 1, 3, 2], [1, 3, 2], [1, 3, 1, 2], [2, 1, 3, 2, 0],
          [0, 1, 3, 2], [1, 3, 1, 2, 0]]
  | 3 => [[], [1], [0, 1], [3, 1], [3, 0, 1], [1, 3, 0, 1]]
  | 4 => [[], [1], [0, 1], [2, 1], [2, 0, 1], [1, 2, 0, 1]]
  | 5 => [[], [1], [0, 1], [2, 1], [2, 0, 1], [1, 2, 0, 1]]
  | 6 => [[2, 0], [0], [2], [], [3, 0], [3, 2, 0], [0, 1], [1, 3, 0], [1], [3], [1, 3, 2], [3, 2],
          [1, 3, 2, 0], [2, 1, 3], [1, 3], [0, 1, 3], [0, 1, 3, 0], [0, 1, 3, 2], [3, 1],
          [3, 0, 1], [2, 1, 3, 1], [1, 3, 1], [0, 1, 3, 1], [1, 3, 0, 1]]
  | 7 => [[3, 0], [0], [3], [], [3, 2, 0], [2, 0], [1, 2, 0], [0, 1], [3, 2], [1, 3, 2], [2], [1],
          [1, 3, 2, 0], [3, 1, 2], [1, 2], [2, 0, 1], [2, 1], [1, 3, 1, 2], [0, 1, 2],
          [0, 1, 2, 0], [1, 2, 1], [3, 1, 2, 1], [1, 2, 0, 1], [0, 1, 2, 1]]
  | 8 => [[], [1], [0, 1], [2, 1], [3, 1], [3, 0, 1], [2, 0, 1], [3, 2, 1], [1, 2, 0, 1],
          [1, 3, 0, 1], [3, 2, 0, 1], [1, 3, 2, 1]]
  | 9 => [[3], [3, 2], [2], [], [1, 3, 0], [3, 0], [1, 2, 0], [1], [2, 1], [3, 2, 0], [2, 0], [0],
          [0, 1], [2, 0, 1], [1, 3, 1, 0], [3, 1, 0], [1, 2, 1, 0], [3, 2, 1, 0], [2, 1, 0],
          [1, 0], [3, 0, 1, 0], [0, 1, 0], [2, 0, 1, 0], [1, 2, 0, 1]]
  | 10 => [[2, 0], [0], [3, 0], [3, 2, 0], [2], [], [3], [3, 2], [1, 2, 0], [2, 1], [1, 0],
           [1, 3], [1], [3, 1, 0], [2, 0, 1], [0, 1, 0], [3, 0, 1, 0], [0, 1], [1, 3, 1],
           [2, 1, 3], [1, 2, 1, 0], [2, 1, 0], [3, 2, 1, 0], [3, 1], [3, 1, 2, 0], [3, 2, 1],
           [3, 2, 0, 1], [1, 2, 0, 1, 0], [3, 0, 1], [2, 0, 1, 0], [2, 1, 3, 1], [3, 1, 2, 1, 0]]
  | 11 => [[], [2], [1, 2], [1], [0], [2, 0], [3, 1, 0], [2, 1], [1, 0], [1, 2, 0], [0, 1, 0],
           [0, 1]]
  | 12 => [[]]

/-- Each conjugacy-class word table has length equal to `d4ConjClassSize c`. -/
@[simp] theorem length_d4ConjClassTableWords (c : Fin 13) :
    (d4ConjClassTableWords c).length = d4ConjClassSize c := by fin_cases c <;> decide
/-- The sizes of the $13$ conjugacy classes sum to $|W(D_4)| = 192$. -/
theorem sum_d4ConjClassSize : ∑ c : Fin 13, d4ConjClassSize c = 192 := by decide

/-! ### Reducedness of All 192 Words and 13 Representatives -/

private def mkVec4 (a b c d : ℤ) : Fin 4 → ℤ | 0 => a | 1 => b | 2 => c | 3 => d
private def vec4Tuple (v : Fin 4 → ℤ) : ℤ × ℤ × ℤ × ℤ := (v 0, v 1, v 2, v 3)
private def vec4Eq (u v : Fin 4 → ℤ) : Bool :=
  (u 0 == v 0) && (u 1 == v 1) && (u 2 == v 2) && (u 3 == v 3)
private lemma vec4Eq_iff (u v : Fin 4 → ℤ) : vec4Eq u v = true ↔ u = v := by
  simp only [vec4Eq, Bool.and_eq_true, beq_iff_eq]
  refine ⟨fun ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ ↦ ?_, fun h ↦ by subst h; simp⟩
  ext i; fin_cases i <;> assumption
private def d4PosRootList : List (Fin 4 → ℤ) :=
  [mkVec4 1 (-1) 0 0, mkVec4 0 1 (-1) 0, mkVec4 0 0 1 (-1), mkVec4 0 0 1 1,
   mkVec4 1 0 (-1) 0, mkVec4 0 1 0 (-1), mkVec4 0 1 0 1, mkVec4 1 0 0 (-1),
   mkVec4 1 0 0 1, mkVec4 0 1 1 0, mkVec4 1 0 1 0, mkVec4 1 1 0 0]
private def d4TypeDInvCount (g : SignedPerm 4) : ℕ :=
  (d4PosRootList.filter
    (fun v ↦ !(d4PosRootList.any (fun u ↦ vec4Eq (signedPermEuclidAct g v) u)))).length
private lemma nodup_d4PosRootList : d4PosRootList.Nodup :=
  List.Nodup.of_map vec4Tuple (by decide)
private lemma mkVec4_dot {a b c d : ℤ} (h : a * a + b * b + c * c + d * d = 2) :
    mkVec4 a b c d ⬝ᵥ mkVec4 a b c d = 2 := by
  simpa [dotProduct, Fin.sum_univ_four, mkVec4] using h
private noncomputable def d4ClassicalIdx (v : Fin 4 → ℤ) (hv : v ⬝ᵥ v = 2) : Fin 24 :=
  (TauCeti.DynkinType.typeDRootEquiv 4 (by decide)).symm ⟨v, hv⟩
private lemma typeDRootEquiv_d4ClassicalIdx (v : Fin 4 → ℤ) (hv : v ⬝ᵥ v = 2) :
    (TauCeti.DynkinType.typeDRootEquiv 4 (by decide) (d4ClassicalIdx v hv)).1 = v := by
  simp [d4ClassicalIdx]
private lemma d4ClassicalIdx_add_mem_posRoots {v₁ v₂ v₃ : Fin 4 → ℤ}
    (h₁ : v₁ ⬝ᵥ v₁ = 2) (h₂ : v₂ ⬝ᵥ v₂ = 2) (h₃ : v₃ ⬝ᵥ v₃ = 2) (hsum : v₃ = v₁ + v₂)
    (hp₁ : d4ClassicalIdx v₁ h₁ ∈ TauCeti.posRoots d4RootDatum d4Base)
    (hp₂ : d4ClassicalIdx v₂ h₂ ∈ TauCeti.posRoots d4RootDatum d4Base) :
    d4ClassicalIdx v₃ h₃ ∈ TauCeti.posRoots d4RootDatum d4Base := by
  refine TauCeti.add_mem_posRoots d4RootDatum d4Base hp₁ hp₂ ?_
  ext j
  rw [Pi.add_apply, TauCeti.DynkinType.root_typeDSimplyConnectedRootDatum (by decide),
    TauCeti.DynkinType.root_typeDSimplyConnectedRootDatum (by decide),
    TauCeti.DynkinType.root_typeDSimplyConnectedRootDatum (by decide),
    typeDRootEquiv_d4ClassicalIdx, typeDRootEquiv_d4ClassicalIdx, typeDRootEquiv_d4ClassicalIdx,
    hsum, add_dotProduct]
private lemma d4ClassicalIdx_simple_mem_posRoots (i : Fin 4) {v : Fin 4 → ℤ} (hv : v ⬝ᵥ v = 2)
    (heq : v = TauCeti.DynkinType.typeDSimpleRoot 4 (by decide) i) :
    d4ClassicalIdx v hv ∈ TauCeti.posRoots d4RootDatum d4Base := by
  have hidx : d4ClassicalIdx v hv = d4SimpleIndex i := by
    apply (TauCeti.DynkinType.typeDRootEquiv 4 (by decide)).injective; apply Subtype.ext
    rw [typeDRootEquiv_d4ClassicalIdx, heq, d4SimpleIndex_def,
      TauCeti.DynkinType.typeDRootEquiv_apply_typeDSimpleIndex]
  rw [hidx, TauCeti.mem_posRoots]; exact d4Base.isPos_of_mem_support (d4SimpleIndex_mem_support i)

private lemma image_typeDRootEquiv_posRoots :
    (fun k : Fin 24 ↦ (TauCeti.DynkinType.typeDRootEquiv 4 (by decide) k).1) ''
        TauCeti.posRoots d4RootDatum d4Base =
      {v : Fin 4 → ℤ | v ∈ d4PosRootList} := by
  have d0 := mkVec4_dot (a := 1) (b := -1) (c := 0) (d := 0) (by decide)
  have d1 := mkVec4_dot (a := 0) (b := 1) (c := -1) (d := 0) (by decide)
  have d2 := mkVec4_dot (a := 0) (b := 0) (c := 1) (d := -1) (by decide)
  have d3 := mkVec4_dot (a := 0) (b := 0) (c := 1) (d := 1) (by decide)
  have d4 := mkVec4_dot (a := 1) (b := 0) (c := -1) (d := 0) (by decide)
  have d5 := mkVec4_dot (a := 0) (b := 1) (c := 0) (d := -1) (by decide)
  have d6 := mkVec4_dot (a := 0) (b := 1) (c := 0) (d := 1) (by decide)
  have d7 := mkVec4_dot (a := 1) (b := 0) (c := 0) (d := -1) (by decide)
  have d8 := mkVec4_dot (a := 1) (b := 0) (c := 0) (d := 1) (by decide)
  have d9 := mkVec4_dot (a := 0) (b := 1) (c := 1) (d := 0) (by decide)
  have d10 := mkVec4_dot (a := 1) (b := 0) (c := 1) (d := 0) (by decide)
  have d11 := mkVec4_dot (a := 1) (b := 1) (c := 0) (d := 0) (by decide)
  have hp0 := d4ClassicalIdx_simple_mem_posRoots 0 d0 (by
    rw [TauCeti.DynkinType.typeDSimpleRoot_of_add_one_lt (by decide) (by decide)]
    ext j; fin_cases j <;> decide)
  have hp1 := d4ClassicalIdx_simple_mem_posRoots 1 d1 (by
    rw [TauCeti.DynkinType.typeDSimpleRoot_of_add_one_lt (by decide) (by decide)]
    ext j; fin_cases j <;> decide)
  have hp2 := d4ClassicalIdx_simple_mem_posRoots 2 d2 (by
    rw [TauCeti.DynkinType.typeDSimpleRoot_of_add_one_lt (by decide) (by decide)]
    ext j; fin_cases j <;> decide)
  have hp3 := d4ClassicalIdx_simple_mem_posRoots 3 d3 (by
    rw [TauCeti.DynkinType.typeDSimpleRoot_of_not_add_one_lt (by decide) (by decide)]
    ext j; fin_cases j <;> decide)
  have hp4 := d4ClassicalIdx_add_mem_posRoots d0 d1 d4 (by ext j; fin_cases j <;> decide) hp0 hp1
  have hp5 := d4ClassicalIdx_add_mem_posRoots d1 d2 d5 (by ext j; fin_cases j <;> decide) hp1 hp2
  have hp6 := d4ClassicalIdx_add_mem_posRoots d1 d3 d6 (by ext j; fin_cases j <;> decide) hp1 hp3
  have hp7 := d4ClassicalIdx_add_mem_posRoots d4 d2 d7 (by ext j; fin_cases j <;> decide) hp4 hp2
  have hp8 := d4ClassicalIdx_add_mem_posRoots d4 d3 d8 (by ext j; fin_cases j <;> decide) hp4 hp3
  have hp9 := d4ClassicalIdx_add_mem_posRoots d5 d3 d9 (by ext j; fin_cases j <;> decide) hp5 hp3
  have hp10 := d4ClassicalIdx_add_mem_posRoots d7 d3 d10 (by ext j; fin_cases j <;> decide) hp7 hp3
  have hp11 := d4ClassicalIdx_add_mem_posRoots d10 d1 d11
    (by ext j; fin_cases j <;> decide) hp10 hp1
  have hsub : {v : Fin 4 → ℤ | v ∈ d4PosRootList} ⊆
      (fun k : Fin 24 ↦ (TauCeti.DynkinType.typeDRootEquiv 4 (by decide) k).1) ''
        TauCeti.posRoots d4RootDatum d4Base := by
    intro v hv
    simp only [Set.mem_ofPred_eq, d4PosRootList, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ⟨_, by assumption, typeDRootEquiv_d4ClassicalIdx _ _⟩
  symm; refine Set.eq_of_subset_of_ncard_le hsub ?_
  have hinj : Function.Injective
      (fun k : Fin 24 ↦ (TauCeti.DynkinType.typeDRootEquiv 4 (by decide) k).1) :=
    Subtype.val_injective.comp (TauCeti.DynkinType.typeDRootEquiv 4 (by decide)).injective
  rw [Set.ncard_image_of_injective _ hinj, ncard_posRoots_d4]
  have hset : {v : Fin 4 → ℤ | v ∈ d4PosRootList} = (d4PosRootList.toFinset : Set (Fin 4 → ℤ)) := by
    ext v; simp
  rw [hset, Set.ncard_coe_finset, List.toFinset_card_of_nodup nodup_d4PosRootList]; decide

private lemma typeDRootEquiv_weylGroupToPerm (w : d4RootDatum.weylGroup) (k : Fin 24) :
    (TauCeti.DynkinType.typeDRootEquiv 4 (by decide) (d4RootDatum.weylGroupToPerm w k)).1 =
      d4WeylEuclidAct w (TauCeti.DynkinType.typeDRootEquiv 4 (by decide) k).1 := by
  rw [← d4SignedPermToRootPerm_d4WeylEquivTypeD, typeDRootEquiv_d4SignedPermToRootPermHom]; rfl
private lemma ncard_inversions_d4_eq (w : d4RootDatum.weylGroup) :
    (TauCeti.inversions d4RootDatum d4Base w).ncard =
      d4TypeDInvCount (d4WeylEquivTypeD w : SignedPerm 4) := by
  let f : Fin 24 → (Fin 4 → ℤ) := fun k ↦ (TauCeti.DynkinType.typeDRootEquiv 4 (by decide) k).1
  have hinj : Function.Injective f :=
    Subtype.val_injective.comp (TauCeti.DynkinType.typeDRootEquiv 4 (by decide)).injective
  have hpos_iff (k : Fin 24) : d4Base.IsPos k ↔ f k ∈ d4PosRootList := by
    rw [← TauCeti.mem_posRoots]; refine ⟨fun hk ↦ ?_, fun hk ↦ ?_⟩
    · have hmem : f k ∈ f '' TauCeti.posRoots d4RootDatum d4Base := ⟨k, hk, rfl⟩
      rwa [image_typeDRootEquiv_posRoots] at hmem
    · have hmem : f k ∈ {v : Fin 4 → ℤ | v ∈ d4PosRootList} := hk
      rw [← image_typeDRootEquiv_posRoots] at hmem; obtain ⟨k', hk', heq⟩ := hmem; rwa [← hinj heq]
  let filtList := d4PosRootList.filter
    (fun v ↦ !(d4PosRootList.any (fun u ↦ vec4Eq (d4WeylEuclidAct w v) u)))
  have hmem_filt (v : Fin 4 → ℤ) :
      v ∈ filtList ↔ v ∈ d4PosRootList ∧ ∀ u ∈ d4PosRootList, d4WeylEuclidAct w v ≠ u := by
    simp only [filtList, List.mem_filter, Bool.not_eq_true', List.any_eq_false]
    exact and_congr_right' (forall₂_congr fun u _ ↦ not_congr (vec4Eq_iff _ _))
  have himg : f '' TauCeti.inversions d4RootDatum d4Base w = {v | v ∈ filtList} := by
    ext v; simp only [Set.mem_image, TauCeti.mem_inversions, hpos_iff, Set.mem_ofPred_eq, hmem_filt]
    refine ⟨?_, ?_⟩
    · rintro ⟨k, ⟨hk1, hk2⟩, rfl⟩; refine ⟨hk1, fun u hu heq ↦ hk2 ?_⟩
      change (TauCeti.DynkinType.typeDRootEquiv 4 (by decide)
        (d4RootDatum.weylGroupToPerm w k)).1 ∈ d4PosRootList
      rw [typeDRootEquiv_weylGroupToPerm, heq]; exact hu
    · rintro ⟨hv, hnot⟩; have hmem : v ∈ {x | x ∈ d4PosRootList} := hv
      rw [← image_typeDRootEquiv_posRoots] at hmem; obtain ⟨k, hk, rfl⟩ := hmem
      refine ⟨k, ⟨(hpos_iff k).mp ((TauCeti.mem_posRoots d4RootDatum d4Base k).mp hk),
        fun hpos ↦ ?_⟩, rfl⟩
      change (TauCeti.DynkinType.typeDRootEquiv 4 (by decide)
        (d4RootDatum.weylGroupToPerm w k)).1 ∈ d4PosRootList at hpos
      rw [typeDRootEquiv_weylGroupToPerm] at hpos; exact hnot _ hpos rfl
  rw [← Set.ncard_image_of_injective _ hinj, himg]
  have hset : {v : Fin 4 → ℤ | v ∈ filtList} = (filtList.toFinset : Set (Fin 4 → ℤ)) := by
    ext v; simp
  rw [hset, Set.ncard_coe_finset, List.toFinset_card_of_nodup (nodup_d4PosRootList.filter _)]; rfl

private lemma tauCeti_wordProd_map_d4SupportEquiv (ω : List (Fin 4)) :
    TauCeti.wordProd d4RootDatum d4Base (ω.map d4SupportEquiv) = d4WordProd ω := by
  induction ω with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons, TauCeti.wordProd_cons, coe_d4SupportEquiv, ← d4SimpleRefl_def,
      d4WordProd_cons, ih]
/-- Every word `ω` listed in `d4ConjClassTableWords c` has root-inversion count equal to `ω.length`.
-/
theorem ncard_inversions_d4ConjClassTableWords {c : Fin 13} {ω : List (Fin 4)}
    (hω : ω ∈ d4ConjClassTableWords c) :
    (TauCeti.inversions d4RootDatum d4Base (d4WordProd ω)).ncard = ω.length := by
  rw [ncard_inversions_d4_eq, coe_d4WeylEquivTypeD_wordProd]
  have hall : ∀ l ∈ d4ConjClassTableWords c,
      d4TypeDInvCount (d4SignedPermWordProd l) = l.length := by fin_cases c <;> decide
  exact hall ω hω
/-- The root datum `d4RootDatum` is reduced. -/
scoped instance instIsReducedD4RootDatum : d4RootDatum.IsReduced :=
  TauCeti.DynkinType.isReduced_typeDSimplyConnectedRootDatum 4 (by decide)

/-- Every word `ω` listed in `d4ConjClassTableWords c` is reduced in
`TauCeti.weylCoxeterSystem d4RootDatum d4Base`. -/
theorem isReduced_d4ConjClassTableWords {c : Fin 13} {ω : List (Fin 4)}
    (hω : ω ∈ d4ConjClassTableWords c) :
    (TauCeti.weylCoxeterSystem d4RootDatum d4Base).IsReduced (ω.map d4SupportEquiv) := by
  rw [TauCeti.isReduced_weylCoxeterSystem_iff, tauCeti_wordProd_map_d4SupportEquiv, List.length_map]
  exact ncard_inversions_d4ConjClassTableWords hω

/-- All $13$ representative words `d4ConjClassRepWord c` are reduced expressions in $W(D_4)$. -/
theorem isReduced_d4ConjClassRepWord (c : Fin 13) :
    (TauCeti.weylCoxeterSystem d4RootDatum d4Base).IsReduced
      ((d4ConjClassRepWord c).map d4SupportEquiv) := by
  rw [TauCeti.isReduced_weylCoxeterSystem_iff, tauCeti_wordProd_map_d4SupportEquiv,
    List.length_map, ncard_inversions_d4_eq, coe_d4WeylEquivTypeD_wordProd]
  fin_cases c <;> decide

/-! ### Conjugacy-Class Completeness, Pairwise Disjointness, and `ConjClasses` Cardinality -/

private def signedValTuple (a : SignedPerm 4) : ℤ × ℤ × ℤ × ℤ :=
  (a.signedVal 0, a.signedVal 1, a.signedVal 2, a.signedVal 3)
private lemma signedValTuple_injective : Function.Injective signedValTuple := by
  intro a b h; simp only [signedValTuple, Prod.mk.injEq] at h
  apply SignedPerm.eq_of_forall_signedVal
  intro k; fin_cases k <;> [exact h.1; exact h.2.1; exact h.2.2.1; exact h.2.2.2]
private lemma d4WordProd_eq_of_signedValTuple {ω₁ ω₂ : List (Fin 4)}
    (h : signedValTuple (d4SignedPermWordProd ω₁) = signedValTuple (d4SignedPermWordProd ω₂)) :
    d4WordProd ω₁ = d4WordProd ω₂ := by
  apply d4WeylEquivTypeD.injective; apply Subtype.ext
  rw [coe_d4WeylEquivTypeD_wordProd, coe_d4WeylEquivTypeD_wordProd]
  exact signedValTuple_injective h
/-- Mapping `d4WordProd` across each conjugacy-class word table yields a duplicate-free list. -/
theorem nodup_map_d4WordProd_d4ConjClassTableWords (c : Fin 13) :
    ((d4ConjClassTableWords c).map d4WordProd).Nodup := by
  have hnodup : ((d4ConjClassTableWords c).map
      (fun ω ↦ signedValTuple (d4SignedPermWordProd ω))).Nodup := by fin_cases c <;> decide
  have hcomp : (d4ConjClassTableWords c).map (fun ω ↦ signedValTuple (d4SignedPermWordProd ω)) =
      ((d4ConjClassTableWords c).map d4WordProd).map
        (fun w ↦ signedValTuple (d4WeylEquivTypeD w : SignedPerm 4)) := by
    simp [List.map_map, Function.comp_def, coe_d4WeylEquivTypeD_wordProd]
  rw [hcomp] at hnodup; exact List.Nodup.of_map _ hnodup

private lemma isConj_d4ConjClassRep_of_mem_tableWords {c : Fin 13} {ω : List (Fin 4)}
    (hω : ω ∈ d4ConjClassTableWords c) : IsConj (d4ConjClassRep c) (d4WordProd ω) := by
  have hlen : (d4ConjClassTableWords c).length = (d4ConjClassWitnesses c).length := by
    fin_cases c <;> decide
  have hzip : ∀ p ∈ (d4ConjClassTableWords c).zip (d4ConjClassWitnesses c),
      signedValTuple (d4SignedPermWordProd (p.2 ++ d4ConjClassRepWord c ++ p.2.reverse)) =
        signedValTuple (d4SignedPermWordProd p.1) := by fin_cases c <;> decide
  obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hω
  have hidx_w : idx < (d4ConjClassWitnesses c).length := by omega
  have hmem_zip : ((d4ConjClassTableWords c)[idx], (d4ConjClassWitnesses c)[idx]'hidx_w) ∈
      (d4ConjClassTableWords c).zip (d4ConjClassWitnesses c) :=
    List.mem_iff_getElem.mpr ⟨idx, by rw [List.length_zip, ← hlen, min_self]; exact hidx, by simp⟩
  have heq := d4WordProd_eq_of_signedValTuple (hzip _ hmem_zip)
  rw [d4WordProd_append, d4WordProd_append, d4WordProd_reverse, ← d4ConjClassRep_def] at heq
  exact isConj_iff.mpr ⟨d4WordProd _, heq⟩
private lemma conj_simpleRefl_mem_map_tableWords (c : Fin 13) (i : Fin 4)
    {w : d4RootDatum.weylGroup} (hw : w ∈ (d4ConjClassTableWords c).map d4WordProd) :
    d4SimpleRefl i * w * (d4SimpleRefl i)⁻¹ ∈ (d4ConjClassTableWords c).map d4WordProd := by
  have hclosed : ∀ (j : Fin 4), ∀ ω ∈ d4ConjClassTableWords c,
      signedValTuple (d4SignedPermWordProd ([j] ++ ω ++ [j])) ∈
        (d4ConjClassTableWords c).map (fun l ↦ signedValTuple (d4SignedPermWordProd l)) := by
    fin_cases c <;> decide
  obtain ⟨ω, hω, rfl⟩ := List.mem_map.mp hw
  obtain ⟨ω', hω', htuple⟩ := List.mem_map.mp (hclosed i ω hω)
  have heq := d4WordProd_eq_of_signedValTuple htuple.symm
  simp only [d4WordProd_append, d4WordProd_singleton, d4SimpleRefl_inv] at heq ⊢
  rw [heq]; exact List.mem_map_of_mem hω'
private lemma rep_mem_map_tableWords (c : Fin 13) :
    d4ConjClassRep c ∈ (d4ConjClassTableWords c).map d4WordProd := by
  have hmem : signedValTuple (d4SignedPermWordProd (d4ConjClassRepWord c)) ∈
      (d4ConjClassTableWords c).map (fun l ↦ signedValTuple (d4SignedPermWordProd l)) := by
    fin_cases c <;> decide
  obtain ⟨ω, hω, htuple⟩ := List.mem_map.mp hmem
  rw [d4ConjClassRep_def, d4WordProd_eq_of_signedValTuple htuple.symm]
  exact List.mem_map_of_mem hω

/-- Exact completeness of each conjugacy-class table: `w ∈ (d4ConjClassTableWords c).map d4WordProd`
if and only if `IsConj (d4ConjClassRep c) w`. -/
theorem mem_map_d4WordProd_d4ConjClassTableWords_iff (c : Fin 13) (w : d4RootDatum.weylGroup) :
    w ∈ (d4ConjClassTableWords c).map d4WordProd ↔ IsConj (d4ConjClassRep c) w := by
  refine ⟨fun hw ↦ ?_, fun hconj ↦ ?_⟩
  · obtain ⟨ω, hω, rfl⟩ := List.mem_map.mp hw
    exact isConj_d4ConjClassRep_of_mem_tableWords hω
  let _ : d4RootDatum.IsReduced :=
    TauCeti.DynkinType.isReduced_typeDSimplyConnectedRootDatum 4 (by decide)
  obtain ⟨g, rfl⟩ := isConj_iff.mp hconj
  obtain ⟨l, hl⟩ := TauCeti.exists_wordProd_eq d4RootDatum d4Base g
  have hmap : ∀ m : List d4Base.support, (m.map d4SupportEquiv.symm).map d4SupportEquiv = m := by
    intro m; induction m with | nil => rfl | cons s ms ih => simp [ih]
  have hg_eq : g = d4WordProd (l.map d4SupportEquiv.symm) := by
    rw [← hl, ← tauCeti_wordProd_map_d4SupportEquiv, hmap]
  rw [hg_eq]; generalize l.map d4SupportEquiv.symm = ω
  suffices ∀ x ∈ (d4ConjClassTableWords c).map d4WordProd,
      d4WordProd ω * x * (d4WordProd ω)⁻¹ ∈ (d4ConjClassTableWords c).map d4WordProd from
    this (d4ConjClassRep c) (rep_mem_map_tableWords c)
  induction ω with
  | nil => intro x hx; simpa using hx
  | cons i rest ih =>
    intro x hx; rw [d4WordProd_cons, mul_inv_rev]
    simpa [mul_assoc] using conj_simpleRefl_mem_map_tableWords c i (ih x hx)

/-- Distinct conjugacy-class representatives in `Fin 13` are non-conjugate in $W(D_4)$. -/
theorem not_isConj_d4ConjClassRep_of_ne {c₁ c₂ : Fin 13} (hne : c₁ ≠ c₂) :
    ¬ IsConj (d4ConjClassRep c₁) (d4ConjClassRep c₂) := by
  intro hconj
  obtain ⟨ω, hω, heq⟩ :=
    List.mem_map.mp ((mem_map_d4WordProd_d4ConjClassTableWords_iff c₁ _).mpr hconj)
  have htuple : signedValTuple (d4SignedPermWordProd (d4ConjClassRepWord c₂)) ∈
      (d4ConjClassTableWords c₁).map (fun l ↦ signedValTuple (d4SignedPermWordProd l)) := by
    have ht : signedValTuple (d4SignedPermWordProd (d4ConjClassRepWord c₂)) =
        signedValTuple (d4SignedPermWordProd ω) := by
      rw [← coe_d4WeylEquivTypeD_wordProd, ← coe_d4WeylEquivTypeD_wordProd, ← d4ConjClassRep_def,
        heq]
    rw [ht]; exact List.mem_map_of_mem hω
  have hdisj : ∀ a b : Fin 13, a ≠ b →
      signedValTuple (d4SignedPermWordProd (d4ConjClassRepWord b)) ∉
        (d4ConjClassTableWords a).map (fun l ↦ signedValTuple (d4SignedPermWordProd l)) := by
    decide
  exact hdisj c₁ c₂ hne htuple

/-- Splitting of the even-only signed cycle-type `[22]` (`([2, 2], [])`) from $B_4$ to $W(D_4)$:
$s_1 s_3$ (class $3$) and $s_1 s_4$ (class $4$) share signed cycle-type `([2, 2], [])` and are
conjugate in `SignedPerm 4`, yet are not conjugate in `d4RootDatum.weylGroup`. -/
theorem d4Split_cycleType_22 :
    d4SignedCycleType (d4SimpleRefl 0 * d4SimpleRefl 2) = ([2, 2], []) ∧
      d4SignedCycleType (d4SimpleRefl 0 * d4SimpleRefl 3) = ([2, 2], []) ∧
      IsConj (d4WeylEquivTypeD (d4SimpleRefl 0 * d4SimpleRefl 2) : SignedPerm 4)
        (d4WeylEquivTypeD (d4SimpleRefl 0 * d4SimpleRefl 3) : SignedPerm 4) ∧
      ¬ IsConj (d4SimpleRefl 0 * d4SimpleRefl 2) (d4SimpleRefl 0 * d4SimpleRefl 3) := by
  have hw3 : d4SimpleRefl 0 * d4SimpleRefl 2 = d4ConjClassRep 3 := by
    simp [d4ConjClassRep_def, d4ConjClassRepWord]
  have hw4 : d4SimpleRefl 0 * d4SimpleRefl 3 = d4ConjClassRep 4 := by
    simp [d4ConjClassRep_def, d4ConjClassRepWord]
  refine ⟨by rw [hw3, d4ConjClassRep_def]; exact d4SignedCycleType_wordProd_eq (by decide),
    by rw [hw4, d4ConjClassRep_def]; exact d4SignedCycleType_wordProd_eq (by decide), ?_,
    by rw [hw3, hw4]; exact not_isConj_d4ConjClassRep_of_ne (by decide)⟩
  rw [hw3, hw4, d4ConjClassRep_def, d4ConjClassRep_def, coe_d4WeylEquivTypeD_wordProd,
    coe_d4WeylEquivTypeD_wordProd, isConj_iff]
  exact ⟨SignedPerm.flipGen 3, by decide⟩
/-- Splitting of the even-only signed cycle-type `[4]` (`([4], [])`) from $B_4$ to $W(D_4)$:
$s_1 s_2 s_3$ (class $6$) and $s_1 s_2 s_4$ (class $7$) share signed cycle-type `([4], [])` and are
conjugate in `SignedPerm 4`, yet are not conjugate in `d4RootDatum.weylGroup`. -/
theorem d4Split_cycleType_4 :
    d4SignedCycleType (d4WordProd [0, 1, 2]) = ([4], []) ∧
      d4SignedCycleType (d4WordProd [0, 1, 3]) = ([4], []) ∧
      IsConj (d4WeylEquivTypeD (d4WordProd [0, 1, 2]) : SignedPerm 4)
        (d4WeylEquivTypeD (d4WordProd [0, 1, 3]) : SignedPerm 4) ∧
      ¬ IsConj (d4WordProd [0, 1, 2]) (d4WordProd [0, 1, 3]) := by
  refine ⟨d4SignedCycleType_wordProd_eq (by decide), d4SignedCycleType_wordProd_eq (by decide),
    ?_, not_isConj_d4ConjClassRep_of_ne (c₁ := 6) (c₂ := 7) (by decide)⟩
  rw [coe_d4WeylEquivTypeD_wordProd, coe_d4WeylEquivTypeD_wordProd, isConj_iff]
  exact ⟨SignedPerm.flipGen 3, by decide⟩

private noncomputable def d4ClassFinset (c : Fin 13) : Finset d4RootDatum.weylGroup :=
  ⟨↑((d4ConjClassTableWords c).map d4WordProd),
    Multiset.coe_nodup.mpr (nodup_map_d4WordProd_d4ConjClassTableWords c)⟩
private lemma mem_d4ClassFinset_iff (c : Fin 13) (w : d4RootDatum.weylGroup) :
    w ∈ d4ClassFinset c ↔ IsConj (d4ConjClassRep c) w := by
  rw [d4ClassFinset, Finset.mem_mk, Multiset.mem_coe, mem_map_d4WordProd_d4ConjClassTableWords_iff]
private lemma card_d4ClassFinset (c : Fin 13) :
    (d4ClassFinset c).card = d4ConjClassSize c := by
  change ((d4ConjClassTableWords c).map d4WordProd).length = d4ConjClassSize c
  simp
private lemma pairwiseDisjoint_d4ClassFinset :
    (Set.univ : Set (Fin 13)).PairwiseDisjoint d4ClassFinset := by
  intro c₁ _ c₂ _ hne
  change Disjoint (d4ClassFinset c₁) (d4ClassFinset c₂)
  rw [Finset.disjoint_left]; intro w hw₁ hw₂
  rw [mem_d4ClassFinset_iff] at hw₁ hw₂
  exact not_isConj_d4ConjClassRep_of_ne hne (hw₁.trans hw₂.symm)
/-- Every element of `d4RootDatum.weylGroup` is conjugate to a unique `d4ConjClassRep c`. -/
theorem existsUnique_isConj_d4ConjClassRep (w : d4RootDatum.weylGroup) :
    ∃! c : Fin 13, IsConj (d4ConjClassRep c) w := by
  classical
  have hbi : Finset.univ.biUnion d4ClassFinset = Finset.univ := by
    apply Finset.eq_univ_of_card
    have hpwd := Set.PairwiseDisjoint.subset pairwiseDisjoint_d4ClassFinset
      (Set.subset_univ ((Finset.univ : Finset (Fin 13)) : Set (Fin 13)))
    rw [Finset.card_biUnion hpwd, card_d4WeylGroup]
    simp_rw [card_d4ClassFinset]; exact sum_d4ConjClassSize
  have hw : w ∈ Finset.univ.biUnion d4ClassFinset := hbi ▸ Finset.mem_univ w
  obtain ⟨c, -, hcw⟩ := Finset.mem_biUnion.mp hw; rw [mem_d4ClassFinset_iff] at hcw
  exact ⟨c, hcw, fun c' hc' ↦ by_contra fun hne ↦
    not_isConj_d4ConjClassRep_of_ne hne (hc'.trans hcw.symm)⟩

/-- Explicit bijection between `Fin 13` and `ConjClasses d4RootDatum.weylGroup`. -/
noncomputable def d4ConjClassesEquiv : Fin 13 ≃ ConjClasses d4RootDatum.weylGroup :=
  Equiv.ofBijective (fun c ↦ ConjClasses.mk (d4ConjClassRep c))
    ⟨fun c₁ c₂ h ↦ by_contra fun hne ↦
        not_isConj_d4ConjClassRep_of_ne hne (ConjClasses.mk_eq_mk_iff_isConj.mp h),
     fun x ↦ by
        obtain ⟨w, rfl⟩ := ConjClasses.mk_surjective x
        obtain ⟨c, hc, -⟩ := existsUnique_isConj_d4ConjClassRep w
        exact ⟨c, ConjClasses.mk_eq_mk_iff_isConj.mpr hc⟩⟩
@[simp] lemma d4ConjClassesEquiv_apply (c : Fin 13) :
    d4ConjClassesEquiv c = ConjClasses.mk (d4ConjClassRep c) := by rfl
/-- The Weyl group $W(D_4)$ has exactly $13$ conjugacy classes (`Nat.card`). -/
theorem natCard_conjClasses_d4WeylGroup :
    Nat.card (ConjClasses d4RootDatum.weylGroup) = 13 := by
  rw [← Nat.card_congr d4ConjClassesEquiv]; simp
/-- The `c`-th conjugacy class in `d4RootDatum.weylGroup` has cardinality `d4ConjClassSize c`. -/
theorem natCard_isConj_d4ConjClassRep (c : Fin 13) :
    Nat.card {w : d4RootDatum.weylGroup // IsConj (d4ConjClassRep c) w} =
      d4ConjClassSize c := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hfilt : Finset.univ.filter (fun w ↦ IsConj (d4ConjClassRep c) w) = d4ClassFinset c := by
    ext w; simp [mem_d4ClassFinset_iff]
  rw [hfilt, card_d4ClassFinset]

/-! ### Element Orders, Signed Cycle-Types Across All Classes, and Order Partition -/

private lemma d4WordProd_pow_eq_one_iff (ω : List (Fin 4)) (k : ℕ) :
    d4WordProd ω ^ k = 1 ↔ d4SignedPermWordProd ω ^ k = 1 := by
  let φ : d4RootDatum.weylGroup →* SignedPerm 4 :=
    (SignedPerm.typeDSubgroup 4).subtype.comp d4WeylEquivTypeD.toMonoidHom
  have hφ_inj : Function.Injective φ := Subtype.val_injective.comp d4WeylEquivTypeD.injective
  have hφ_word : φ (d4WordProd ω) = d4SignedPermWordProd ω := coe_d4WeylEquivTypeD_wordProd ω
  rw [← hφ_inj.eq_iff, map_pow, map_one, hφ_word]
/-- The order of `d4ConjClassRep c` equals `d4ConjClassOrder c`. -/
@[simp] theorem orderOf_d4ConjClassRep (c : Fin 13) :
    orderOf (d4ConjClassRep c) = d4ConjClassOrder c := by
  have hpos : 0 < d4ConjClassOrder c := by fin_cases c <;> decide
  rw [d4ConjClassRep_def, orderOf_eq_iff hpos]
  have hdec : d4SignedPermWordProd (d4ConjClassRepWord c) ^ d4ConjClassOrder c = 1 ∧
      ∀ m : Fin (d4ConjClassOrder c), 0 < m.val →
        d4SignedPermWordProd (d4ConjClassRepWord c) ^ m.val ≠ 1 := by fin_cases c <;> decide
  exact ⟨(d4WordProd_pow_eq_one_iff _ _).mpr hdec.1,
    fun m hm0 hpos_m ↦ (d4WordProd_pow_eq_one_iff _ _).not.mpr (hdec.2 ⟨m, hm0⟩ hpos_m)⟩
private lemma orderOf_eq_of_isConj_group {G : Type*} [Group G] {a b : G} (h : IsConj a b) :
    orderOf a = orderOf b := by
  obtain ⟨u, rfl⟩ := isConj_iff.mp h
  by_cases hfin : IsOfFinOrder a
  · rw [orderOf_eq_iff (orderOf_pos_iff.mpr (hfin.mono (by
        rw [orderOf_dvd_iff_pow_eq_one, conj_pow, pow_orderOf_eq_one, mul_one, mul_inv_cancel])))]
    refine ⟨?_, fun m hm hpos hpow ↦
      pow_ne_one_of_lt_orderOf hpos.ne' hm (by rw [conj_pow, hpow, mul_one, mul_inv_cancel])⟩
    have hc := pow_orderOf_eq_one (u * a * u⁻¹)
    rwa [conj_pow, mul_inv_eq_one, mul_eq_left] at hc
  · have hfin' : ¬ IsOfFinOrder (u * a * u⁻¹) := fun h' ↦ by
      obtain ⟨n, hn0, hn⟩ := isOfFinOrder_iff_pow_eq_one.mp h'
      rw [conj_pow, mul_inv_eq_one, mul_eq_left] at hn
      exact hfin (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn0, hn⟩)
    rw [orderOf_eq_zero hfin, orderOf_eq_zero hfin']
/-- Every element `w` in conjugacy class `c` of $W(D_4)$ has order `d4ConjClassOrder c`. -/
theorem orderOf_eq_of_isConj_d4ConjClassRep {c : Fin 13} {w : d4RootDatum.weylGroup}
    (hw : IsConj (d4ConjClassRep c) w) : orderOf w = d4ConjClassOrder c := by
  rw [← orderOf_eq_of_isConj_group hw, orderOf_d4ConjClassRep]
/-- Every word `ω ∈ d4ConjClassTableWords c` spells an element of order `d4ConjClassOrder c`. -/
theorem orderOf_d4WordProd_of_mem_tableWords {c : Fin 13} {ω : List (Fin 4)}
    (hω : ω ∈ d4ConjClassTableWords c) : orderOf (d4WordProd ω) = d4ConjClassOrder c :=
  orderOf_eq_of_isConj_d4ConjClassRep (isConj_d4ConjClassRep_of_mem_tableWords hω)
/-- The signed cycle-type of `d4ConjClassRep c` equals `d4ConjClassCycleType c`. -/
@[simp] theorem d4SignedCycleType_d4ConjClassRep (c : Fin 13) :
    d4SignedCycleType (d4ConjClassRep c) = d4ConjClassCycleType c := by
  rw [d4ConjClassRep_def]; apply d4SignedCycleType_wordProd_eq; fin_cases c <;> decide
/-- Every element `w` in conjugacy class `c` has signed cycle-type `d4ConjClassCycleType c`. -/
theorem d4SignedCycleType_eq_of_isConj_d4ConjClassRep {c : Fin 13} {w : d4RootDatum.weylGroup}
    (hw : IsConj (d4ConjClassRep c) w) : d4SignedCycleType w = d4ConjClassCycleType c := by
  rw [← d4SignedCycleType_eq_of_isConj hw, d4SignedCycleType_d4ConjClassRep]
/-- Every word `ω ∈ d4ConjClassTableWords c` has signed cycle-type `d4ConjClassCycleType c`. -/
theorem d4SignedCycleType_d4WordProd_of_mem_tableWords {c : Fin 13} {ω : List (Fin 4)}
    (hω : ω ∈ d4ConjClassTableWords c) :
    d4SignedCycleType (d4WordProd ω) = d4ConjClassCycleType c :=
  d4SignedCycleType_eq_of_isConj_d4ConjClassRep (isConj_d4ConjClassRep_of_mem_tableWords hω)
/-- Every element of `d4RootDatum.weylGroup` has order in `{1, 2, 3, 4, 6}`. -/
theorem orderOf_mem_d4OrderSpectrum (w : d4RootDatum.weylGroup) :
    orderOf w ∈ ({1, 2, 3, 4, 6} : Finset ℕ) := by
  obtain ⟨c, hc, -⟩ := existsUnique_isConj_d4ConjClassRep w
  rw [orderOf_eq_of_isConj_d4ConjClassRep hc]; fin_cases c <;> decide

private lemma card_d4WeylGroup_orderOf_eq_sum (d : ℕ) :
    Fintype.card {w : d4RootDatum.weylGroup // orderOf w = d} =
      ∑ c ∈ Finset.univ.filter (fun c : Fin 13 ↦ d4ConjClassOrder c = d), d4ConjClassSize c := by
  classical
  rw [Fintype.card_subtype]
  have hfilt : Finset.univ.filter (fun w : d4RootDatum.weylGroup ↦ orderOf w = d) =
      (Finset.univ.filter (fun c : Fin 13 ↦ d4ConjClassOrder c = d)).biUnion d4ClassFinset := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      mem_d4ClassFinset_iff]
    refine ⟨fun hd ↦ ?_, fun ⟨c, hd, hc⟩ ↦ hd ▸ orderOf_eq_of_isConj_d4ConjClassRep hc⟩
    obtain ⟨c, hc, -⟩ := existsUnique_isConj_d4ConjClassRep w
    exact ⟨c, (orderOf_eq_of_isConj_d4ConjClassRep hc).symm.trans hd, hc⟩
  have hpwd : ((Finset.univ.filter (fun c : Fin 13 ↦ d4ConjClassOrder c = d)) :
      Set (Fin 13)).PairwiseDisjoint d4ClassFinset :=
    Set.PairwiseDisjoint.subset pairwiseDisjoint_d4ClassFinset (Set.subset_univ _)
  rw [hfilt, Finset.card_biUnion hpwd]; simp_rw [card_d4ClassFinset]
/-- Partition of $W(D_4)$ by element order: $1$ element of order $1$. -/
theorem card_d4WeylGroup_orderOf_eq_one :
    Fintype.card {w : d4RootDatum.weylGroup // orderOf w = 1} = 1 := by
  rw [card_d4WeylGroup_orderOf_eq_sum]; decide
/-- Partition of $W(D_4)$ by element order: $43$ elements ($12 + 6 + 6 + 6 + 12 + 1$) of order
$2$. -/
theorem card_d4WeylGroup_orderOf_eq_two :
    Fintype.card {w : d4RootDatum.weylGroup // orderOf w = 2} = 43 := by
  rw [card_d4WeylGroup_orderOf_eq_sum]; decide
/-- Partition of $W(D_4)$ by element order: $32$ elements of order $3$. -/
theorem card_d4WeylGroup_orderOf_eq_three :
    Fintype.card {w : d4RootDatum.weylGroup // orderOf w = 3} = 32 := by
  rw [card_d4WeylGroup_orderOf_eq_sum]; decide
/-- Partition of $W(D_4)$ by element order: $84$ elements ($24 + 24 + 24 + 12$) of order $4$. -/
theorem card_d4WeylGroup_orderOf_eq_four :
    Fintype.card {w : d4RootDatum.weylGroup // orderOf w = 4} = 84 := by
  rw [card_d4WeylGroup_orderOf_eq_sum]; decide
/-- Partition of $W(D_4)$ by element order: $32$ elements of order $6$. -/
theorem card_d4WeylGroup_orderOf_eq_six :
    Fintype.card {w : d4RootDatum.weylGroup // orderOf w = 6} = 32 := by
  rw [card_d4WeylGroup_orderOf_eq_sum]; decide

end Papers.arxiv_2212_03156

