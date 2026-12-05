module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleg Chistov, Ruslan Magdiev, "Geodesic
   words in central extension of the Klein bottle group", arXiv:2204.07383 (v1),
   https://arxiv.org/abs/2204.07383. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Surface.KleinBottle.Basic
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.Group.Commutator
public import Mathlib.Algebra.Ring.NegOnePow
public import Mathlib.GroupTheory.PresentedGroup

import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# Central Extension Model, Normal Forms, and Short Exact Sequence of the Klein Bottle Group

This module formalizes the group presentations, commutation identities, normal-form models,
topological fundamental-group bridge, center characterization, and short exact sequence for the
Klein bottle fundamental group $\pi_1(K)$ and its central extension $cK$ studied by Oleg Chistov
and Ruslan Magdiev (`arXiv:2204.07383v1`), proved unconditionally under standard Lean axioms.

## Main declarations

* `Gen`, `kleinRelWord`, `KleinBottleGroup`, `kleinA`, `kleinB`, `ckRelWordA`, `ckRelWordB`,
  `ckRelators`, `CentralKleinGroup`, `ckA`, `ckB`, `ckT`: presentations of
  $\pi_1(K) = \langle a, b \mid a b a^{-1} b \rangle$ and
  $cK = \langle a, b \mid [a b a^{-1} b, a] = [b, a b a^{-1} b] = 1 \rangle$.
* `ckT_mem_center`, `ckA_sq_mem_center`, `ckA_mul_ckB`, `ckA_inv_mul_ckB`, `ckA_mul_ckB_inv`,
  `ckA_inv_mul_ckB_inv`, `ckB_zpow_mul_ckA_mul_ckB_zpow`, `ckB_zpow_mul_ckA_inv_mul_ckB_zpow`,
  `ckA_zpow_mul_ckB_zpow`: centrality of $\{a, b\}$ and $a^2$ in $cK$, and generator and
  integer-power commutation identities.
* `KleinNormalForm`, `kleinNormalFormEquiv`, `existsUnique_kleinNormalForm`,
  `kleinBottleFundamentalGroupEquiv`: normal-form group structure on $\mathbb{Z}^2$ representing
  $b^m a^n \in \pi_1(K)$, isomorphism `KleinBottleGroup ≃* KleinNormalForm`, and topological
  isomorphism `KleinBottleGroup ≃* FundamentalGroup TauCeti.KleinBottle _`.
* `CKNormalForm`, `ckNormalFormEquiv`, `eq_ckNormalForm_word`, `existsUnique_ckNormalForm`,
  `mem_center_centralKleinGroup_iff`: normal-form group structure on $\mathbb{Z}^3$ representing
  $\{a, b\}^k b^m a^n \in cK$ with multiplication
  $(k_1 + k_2 + m_2 (n_1 \bmod 2), m_1 + m_2 (-1)^{n_1}, n_1 + n_2)$, isomorphism
  `CentralKleinGroup ≃* CKNormalForm`, and exact characterization of $Z(cK)$.
* `ckCenterInclusion`, `ckProj`, `ckCenterInclusion_injective`, `ckProj_surjective`,
  `ker_ckProj`, `mulExact_ckCenterInclusion_ckProj`, `ckProj_eq_iff`: short exact sequence
  $1 \to \langle t \rangle \xrightarrow{\alpha} cK \xrightarrow{\pi} \pi_1(K) \to 1$, torsion-free
  and `Infinite` instances on both groups.

## Source correspondence

Corresponds to `main.tex`:
* Section 1 (lines 105–132): presentations of $cK$ and $\pi_1(K)$ and short exact sequence
  $1 \to \langle t \rangle \xrightarrow{\alpha} cK \xrightarrow{\pi} \pi_1(K) \to 1$
  (`KleinBottleGroup`, `CentralKleinGroup`, `ckT`, `ckCenterInclusion`, `ckProj`,
  `ckCenterInclusion_injective`, `ckProj_surjective`, `mulExact_ckCenterInclusion_ckProj`).
* Section 4 & Subsection 4.1 (lines 206–271), including Lemma 4.1 (line 256): fiber equivalence
  modulo $\langle \{a, b\} \rangle$, normal-form models on $\mathbb{Z}^2$ and $\mathbb{Z}^3$,
  topological $\pi_1(K)$ identification, commutation relations, and $a^2 \in Z(cK)$
  (`ckProj_eq_iff`, `KleinNormalForm`, `kleinNormalFormEquiv`, `kleinBottleFundamentalGroupEquiv`,
  `CKNormalForm`, `ckNormalFormEquiv`, `ckA_sq_mem_center`, `mem_center_centralKleinGroup_iff`).
-/

@[expose] public section

open scoped commutatorElement

namespace Papers.arxiv_2204_07383

/-! ### Two-Generator Alphabet and Group Presentations -/

/-- Two-element generator alphabet $\{a, b\}$ for $\pi_1(K)$ and its central extension $cK$. -/
inductive Gen : Type
  | a
  | b
  deriving DecidableEq, Repr

/-- The generators `Gen.a` and `Gen.b` are distinct. -/
theorem Gen.a_ne_b : Gen.a ≠ Gen.b := by decide
/-- The generators `Gen.b` and `Gen.a` are distinct. -/
theorem Gen.b_ne_a : Gen.b ≠ Gen.a := by decide

/-- Explicit `Fintype` instance on the two-element alphabet `Gen`. -/
instance instFintypeGen : Fintype Gen where
  elems := {.a, .b}
  complete := by rintro (_ | _) <;> simp

@[simp, grind =] theorem Gen.univ_eq : (Finset.univ : Finset Gen) = {.a, .b} := rfl
@[simp, grind =] theorem Gen.card_eq : Fintype.card Gen = 2 := by decide

/-- The Klein bottle relator word $\{a, b\} = a b a^{-1} b \in F(\{a, b\})$. -/
def kleinRelWord : FreeGroup Gen :=
  FreeGroup.of .a * FreeGroup.of .b * (FreeGroup.of .a)⁻¹ * FreeGroup.of .b
theorem kleinRelWord_def :
    kleinRelWord = FreeGroup.of .a * FreeGroup.of .b * (FreeGroup.of .a)⁻¹ * FreeGroup.of .b := rfl

/-- The presented Klein bottle group $\pi_1(K) = \langle a, b \mid a b a^{-1} b \rangle$. -/
abbrev KleinBottleGroup : Type := PresentedGroup ({kleinRelWord} : Set (FreeGroup Gen))

/-- Generator $a \in \pi_1(K)$ in `KleinBottleGroup`. -/
def kleinA : KleinBottleGroup := PresentedGroup.of .a
theorem kleinA_def : kleinA = PresentedGroup.of .a := rfl

/-- Generator $b \in \pi_1(K)$ in `KleinBottleGroup`. -/
def kleinB : KleinBottleGroup := PresentedGroup.of .b
theorem kleinB_def : kleinB = PresentedGroup.of .b := rfl

/-- Defining relation $a b a^{-1} b = 1$ in `KleinBottleGroup`. -/
@[simp, grind =] theorem klein_rel : kleinA * kleinB * kleinA⁻¹ * kleinB = 1 := by
  have h1 : PresentedGroup.mk ({kleinRelWord} : Set (FreeGroup Gen)) kleinRelWord = 1 :=
    PresentedGroup.one_of_mem (Set.mem_singleton kleinRelWord)
  change PresentedGroup.mk _
    (FreeGroup.of Gen.a * FreeGroup.of Gen.b *
      (FreeGroup.of Gen.a)⁻¹ * FreeGroup.of Gen.b) = 1 at h1
  rw [map_mul, map_mul, map_mul, map_inv] at h1
  exact h1
/-- Commutation relation $a b = b^{-1} a$ in `KleinBottleGroup`. -/
theorem kleinA_mul_kleinB : kleinA * kleinB = kleinB⁻¹ * kleinA := by
  calc kleinA * kleinB = (kleinA * kleinB * kleinA⁻¹ * kleinB) * (kleinB⁻¹ * kleinA) := by group
    _ = kleinB⁻¹ * kleinA := by rw [klein_rel, one_mul]
/-- Commutation relation $a^{-1} b = b^{-1} a^{-1}$ in `KleinBottleGroup`. -/
theorem kleinA_inv_mul_kleinB : kleinA⁻¹ * kleinB = kleinB⁻¹ * kleinA⁻¹ := by
  have h := congrArg Inv.inv kleinA_mul_kleinB
  calc kleinA⁻¹ * kleinB = (kleinB⁻¹ * kleinA)⁻¹ := by group
    _ = (kleinA * kleinB)⁻¹ := h.symm
    _ = kleinB⁻¹ * kleinA⁻¹ := by group
/-- Commutation relation $a b^{-1} = b a$ in `KleinBottleGroup`. -/
theorem kleinA_mul_kleinB_inv : kleinA * kleinB⁻¹ = kleinB * kleinA := by
  calc kleinA * kleinB⁻¹ = kleinB * (kleinB⁻¹ * kleinA) * kleinB⁻¹ := by group
    _ = kleinB * (kleinA * kleinB) * kleinB⁻¹ := by rw [← kleinA_mul_kleinB]
    _ = kleinB * kleinA := by group
/-- Commutation relation $a^{-1} b^{-1} = b a^{-1}$ in `KleinBottleGroup`. -/
theorem kleinA_inv_mul_kleinB_inv : kleinA⁻¹ * kleinB⁻¹ = kleinB * kleinA⁻¹ := by
  calc kleinA⁻¹ * kleinB⁻¹ = kleinB * (kleinB⁻¹ * kleinA⁻¹) * kleinB⁻¹ := by group
    _ = kleinB * (kleinA⁻¹ * kleinB) * kleinB⁻¹ := by rw [← kleinA_inv_mul_kleinB]
    _ = kleinB * kleinA⁻¹ := by group

/-- First central-extension commutator relator $[a b a^{-1} b, a] \in F(\{a, b\})$. -/
def ckRelWordA : FreeGroup Gen := ⁅kleinRelWord, FreeGroup.of Gen.a⁆
theorem ckRelWordA_def : ckRelWordA = ⁅kleinRelWord, FreeGroup.of Gen.a⁆ := rfl
theorem ckRelWordA_eq :
    ckRelWordA = kleinRelWord * FreeGroup.of Gen.a * kleinRelWord⁻¹ * (FreeGroup.of Gen.a)⁻¹ := rfl

/-- Second central-extension commutator relator $[b, a b a^{-1} b] \in F(\{a, b\})$. -/
def ckRelWordB : FreeGroup Gen := ⁅FreeGroup.of Gen.b, kleinRelWord⁆
theorem ckRelWordB_def : ckRelWordB = ⁅FreeGroup.of Gen.b, kleinRelWord⁆ := rfl
theorem ckRelWordB_eq :
    ckRelWordB = FreeGroup.of Gen.b * kleinRelWord * (FreeGroup.of Gen.b)⁻¹ * kleinRelWord⁻¹ := rfl

/-- The two-element relator set $\{[a b a^{-1} b, a], [b, a b a^{-1} b]\}$ presenting $cK$. -/
def ckRelators : Set (FreeGroup Gen) := {ckRelWordA, ckRelWordB}
theorem ckRelators_def : ckRelators = {ckRelWordA, ckRelWordB} := rfl
@[simp, grind =] theorem mem_ckRelators_iff {w : FreeGroup Gen} :
    w ∈ ckRelators ↔ w = ckRelWordA ∨ w = ckRelWordB := by simp [ckRelators_def]

/-- The central extension $cK = \langle a, b \mid [a b a^{-1} b, a] = [b, a b a^{-1} b] = 1 \rangle$
of the Klein bottle group. -/
abbrev CentralKleinGroup : Type := PresentedGroup ckRelators

/-- Generator $a \in cK$ in `CentralKleinGroup`. -/
def ckA : CentralKleinGroup := PresentedGroup.of .a
theorem ckA_def : ckA = PresentedGroup.of .a := rfl
/-- Generator $b \in cK$ in `CentralKleinGroup`. -/
def ckB : CentralKleinGroup := PresentedGroup.of .b
theorem ckB_def : ckB = PresentedGroup.of .b := rfl
/-- The central element $\{a, b\} = a b a^{-1} b \in cK$. -/
def ckT : CentralKleinGroup := ckA * ckB * ckA⁻¹ * ckB
theorem ckT_def : ckT = ckA * ckB * ckA⁻¹ * ckB := rfl
theorem ckT_eq_mk_kleinRelWord : ckT = PresentedGroup.mk ckRelators kleinRelWord := by
  simp [ckT_def, kleinRelWord_def, ckA_def, ckB_def, PresentedGroup.of]

/-! ### Centrality of `{a, b}` and `a²` and Commutation Identities in `cK` -/

/-- `{a, b}` commutes with $a$ in `CentralKleinGroup`. -/
theorem ckT_mul_ckA : ckT * ckA = ckA * ckT := by
  have hrel : PresentedGroup.mk ckRelators ckRelWordA = 1 := PresentedGroup.one_of_mem (by simp)
  rw [ckRelWordA_eq, map_mul, map_mul, map_mul, map_inv, map_inv, ← ckT_eq_mk_kleinRelWord] at hrel
  change ckT * ckA * ckT⁻¹ * ckA⁻¹ = 1 at hrel
  calc ckT * ckA = (ckT * ckA * ckT⁻¹ * ckA⁻¹) * (ckA * ckT) := by group
    _ = ckA * ckT := by rw [hrel, one_mul]

/-- `{a, b}` commutes with $b$ in `CentralKleinGroup`. -/
theorem ckT_mul_ckB : ckT * ckB = ckB * ckT := by
  have hrel : PresentedGroup.mk ckRelators ckRelWordB = 1 := PresentedGroup.one_of_mem (by simp)
  rw [ckRelWordB_eq, map_mul, map_mul, map_mul, map_inv, map_inv, ← ckT_eq_mk_kleinRelWord] at hrel
  change ckB * ckT * ckB⁻¹ * ckT⁻¹ = 1 at hrel
  symm; calc ckB * ckT = (ckB * ckT * ckB⁻¹ * ckT⁻¹) * (ckT * ckB) := by group
    _ = ckT * ckB := by rw [hrel, one_mul]

/-- The element `ckT` ($\{a, b\} = a b a^{-1} b$) lies in the center $Z(cK)$. -/
theorem ckT_mem_center : ckT ∈ Subgroup.center CentralKleinGroup := by
  rw [Subgroup.mem_center_iff]; intro g
  have hg : g ∈ Subgroup.centralizer ({ckT} : Set CentralKleinGroup) := by
    refine PresentedGroup.generated_by ckRelators _ (fun j ↦ ?_) g
    cases j <;> rw [Subgroup.mem_centralizer_iff] <;> rintro _ rfl
    · exact ckT_mul_ckA
    · exact ckT_mul_ckB
  exact (Subgroup.mem_centralizer_iff.mp hg ckT rfl).symm
theorem ckT_comm (g : CentralKleinGroup) : ckT * g = g * ckT :=
  (Subgroup.mem_center_iff.mp ckT_mem_center g).symm
theorem ckT_zpow_mem_center (k : ℤ) : ckT ^ k ∈ Subgroup.center CentralKleinGroup :=
  Subgroup.zpow_mem _ ckT_mem_center k
theorem ckT_zpow_comm (k : ℤ) (g : CentralKleinGroup) : ckT ^ k * g = g * ckT ^ k :=
  (Subgroup.mem_center_iff.mp (ckT_zpow_mem_center k) g).symm

/-- Commutation identity $a b = \{a, b\} b^{-1} a$ in `CentralKleinGroup`. -/
theorem ckA_mul_ckB : ckA * ckB = ckT * ckB⁻¹ * ckA := by rw [ckT_def]; group
/-- Commutation identity $a b^{-1} = \{a, b\}^{-1} b a$ in `CentralKleinGroup`. -/
theorem ckA_mul_ckB_inv : ckA * ckB⁻¹ = ckT⁻¹ * ckB * ckA := by
  have h1 : ckA * ckB * ckA⁻¹ = ckT * ckB⁻¹ := by rw [ckT_def]; group
  have h3 : ckA * ckB⁻¹ * ckA⁻¹ = ckB * ckT⁻¹ := by
    calc ckA * ckB⁻¹ * ckA⁻¹ = (ckA * ckB * ckA⁻¹)⁻¹ := by group
      _ = ckB * ckT⁻¹ := by rw [h1]; group
  have h4 : ckB * ckT⁻¹ = ckT⁻¹ * ckB :=
    Subgroup.mem_center_iff.mp (Subgroup.inv_mem _ ckT_mem_center) ckB
  calc ckA * ckB⁻¹ = (ckA * ckB⁻¹ * ckA⁻¹) * ckA := by group
    _ = ckT⁻¹ * ckB * ckA := by rw [h3, h4]

/-- The square $a^2$ lies in the center $Z(cK)$ of `CentralKleinGroup`. -/
theorem ckA_sq_mem_center : ckA ^ 2 ∈ Subgroup.center CentralKleinGroup := by
  have hAB : ckA ^ 2 * ckB = ckB * ckA ^ 2 := by
    calc ckA ^ 2 * ckB = ckA * (ckT * ckB⁻¹ * ckA) := by rw [sq, mul_assoc, ckA_mul_ckB]
      _ = (ckA * ckT) * ckB⁻¹ * ckA := by group
      _ = ckT * (ckA * ckB⁻¹) * ckA := by rw [← ckT_mul_ckA]; group
      _ = ckB * (ckA * ckA) := by rw [ckA_mul_ckB_inv]; group
      _ = ckB * ckA ^ 2 := by rw [← sq]
  rw [Subgroup.mem_center_iff]; intro g
  have hg : g ∈ Subgroup.centralizer ({ckA ^ 2} : Set CentralKleinGroup) := by
    refine PresentedGroup.generated_by ckRelators _ (fun j ↦ ?_) g
    cases j <;> rw [Subgroup.mem_centralizer_iff] <;> rintro _ rfl
    · change ckA ^ 2 * ckA = ckA * ckA ^ 2; simp [sq, mul_assoc]
    · exact hAB
  exact (Subgroup.mem_centralizer_iff.mp hg (ckA ^ 2) rfl).symm
theorem ckA_sq_comm (g : CentralKleinGroup) : ckA ^ 2 * g = g * ckA ^ 2 :=
  (Subgroup.mem_center_iff.mp ckA_sq_mem_center g).symm
theorem ckA_zpow_mem_center_of_even {w : ℤ} (hw : Even w) :
    ckA ^ w ∈ Subgroup.center CentralKleinGroup := by
  obtain ⟨q, rfl⟩ := hw; rw [← two_mul, zpow_mul]
  exact Subgroup.zpow_mem _ (by simpa using ckA_sq_mem_center) q
theorem ckA_zpow_comm_of_even {w : ℤ} (hw : Even w) (g : CentralKleinGroup) :
    ckA ^ w * g = g * ckA ^ w :=
  (Subgroup.mem_center_iff.mp (ckA_zpow_mem_center_of_even hw) g).symm

/-- Commutation identity $a^{-1} b = \{a, b\} b^{-1} a^{-1}$ in `CentralKleinGroup`. -/
theorem ckA_inv_mul_ckB : ckA⁻¹ * ckB = ckT * ckB⁻¹ * ckA⁻¹ := by
  have hcomm : (ckA ^ 2)⁻¹ * (ckT * ckB⁻¹) = (ckT * ckB⁻¹) * (ckA ^ 2)⁻¹ :=
    (Subgroup.mem_center_iff.mp (Subgroup.inv_mem _ ckA_sq_mem_center) (ckT * ckB⁻¹)).symm
  calc ckA⁻¹ * ckB = (ckA ^ 2)⁻¹ * (ckA * ckB) := by simp [sq, mul_assoc]
    _ = ((ckT * ckB⁻¹) * (ckA ^ 2)⁻¹) * ckA := by rw [ckA_mul_ckB, ← mul_assoc, hcomm]
    _ = ckT * ckB⁻¹ * ckA⁻¹ := by simp [sq, mul_assoc]
/-- Commutation identity $a^{-1} b^{-1} = \{a, b\}^{-1} b a^{-1}$ in `CentralKleinGroup`. -/
theorem ckA_inv_mul_ckB_inv : ckA⁻¹ * ckB⁻¹ = ckT⁻¹ * ckB * ckA⁻¹ := by
  have hcomm : (ckA ^ 2)⁻¹ * (ckT⁻¹ * ckB) = (ckT⁻¹ * ckB) * (ckA ^ 2)⁻¹ :=
    (Subgroup.mem_center_iff.mp (Subgroup.inv_mem _ ckA_sq_mem_center) (ckT⁻¹ * ckB)).symm
  calc ckA⁻¹ * ckB⁻¹ = (ckA ^ 2)⁻¹ * (ckA * ckB⁻¹) := by simp [sq, mul_assoc]
    _ = ((ckT⁻¹ * ckB) * (ckA ^ 2)⁻¹) * ckA := by rw [ckA_mul_ckB_inv, ← mul_assoc, hcomm]
    _ = ckT⁻¹ * ckB * ckA⁻¹ := by simp [sq, mul_assoc]

/-- Integer-power commutation identity $a b^r = \{a, b\}^r b^{-r} a$ in `CentralKleinGroup`. -/
theorem ckA_mul_ckB_zpow (r : ℤ) : ckA * ckB ^ r = ckT ^ r * ckB ^ (-r) * ckA := by
  induction r using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have hcomm := ckT_comm (ckB ^ (-(k : ℤ)))
    calc ckA * ckB ^ ((k : ℤ) + 1)
        = (ckT ^ (k : ℤ) * ckB ^ (-(k : ℤ)) * ckA) * ckB := by rw [zpow_add_one, ← mul_assoc, ih]
      _ = ckT ^ (k : ℤ) * (ckB ^ (-(k : ℤ)) * ckT) * ckB⁻¹ * ckA := by
            rw [mul_assoc (ckT ^ (k : ℤ) * _), ckA_mul_ckB]; group
      _ = (ckT ^ (k : ℤ) * ckT) * (ckB ^ (-(k : ℤ)) * ckB⁻¹) * ckA := by rw [← hcomm]; group
      _ = ckT ^ ((k : ℤ) + 1) * ckB ^ (-((k : ℤ) + 1)) * ckA := by
            rw [← zpow_add_one, neg_add, ← zpow_sub_one, sub_eq_add_neg]
  | pred k ih =>
    have hcomm : ckB ^ (k : ℤ) * ckT⁻¹ = ckT⁻¹ * ckB ^ (k : ℤ) :=
      Subgroup.mem_center_iff.mp (Subgroup.inv_mem _ ckT_mem_center) (ckB ^ (k : ℤ))
    calc ckA * ckB ^ (-(k : ℤ) - 1)
        = (ckT ^ (-(k : ℤ)) * ckB ^ (k : ℤ) * ckA) * ckB⁻¹ := by
            rw [zpow_sub_one, ← mul_assoc]; simpa using congrArg (· * ckB⁻¹) ih
      _ = ckT ^ (-(k : ℤ)) * (ckB ^ (k : ℤ) * ckT⁻¹) * ckB * ckA := by
            rw [mul_assoc (ckT ^ (-(k : ℤ)) * _), ckA_mul_ckB_inv]; group
      _ = (ckT ^ (-(k : ℤ)) * ckT⁻¹) * (ckB ^ (k : ℤ) * ckB) * ckA := by rw [hcomm]; group
      _ = ckT ^ (-(k : ℤ) - 1) * ckB ^ (-(-(k : ℤ) - 1)) * ckA := by
            rw [← zpow_sub_one, ← zpow_add_one]
            have heq : -(-(k : ℤ) - 1) = (k : ℤ) + 1 := by ring
            rw [heq]

/-- Integer-power commutation identity $a^{-1} b^r = \{a, b\}^r b^{-r} a^{-1}$ in $cK$. -/
theorem ckA_inv_mul_ckB_zpow (r : ℤ) : ckA⁻¹ * ckB ^ r = ckT ^ r * ckB ^ (-r) * ckA⁻¹ := by
  have hcomm : (ckA ^ 2)⁻¹ * (ckT ^ r * ckB ^ (-r)) = (ckT ^ r * ckB ^ (-r)) * (ckA ^ 2)⁻¹ :=
    (Subgroup.mem_center_iff.mp (Subgroup.inv_mem _ ckA_sq_mem_center) _).symm
  calc ckA⁻¹ * ckB ^ r = (ckA ^ 2)⁻¹ * (ckA * ckB ^ r) := by simp [sq, mul_assoc]
    _ = ((ckT ^ r * ckB ^ (-r)) * (ckA ^ 2)⁻¹) * ckA := by
          rw [ckA_mul_ckB_zpow, ← mul_assoc, hcomm]
    _ = ckT ^ r * ckB ^ (-r) * ckA⁻¹ := by simp [sq, mul_assoc]

/-- Symmetric tower identity $b^r a b^r = \{a, b\}^r a$ for all $r \in \mathbb{Z}$. -/
@[simp, grind =] theorem ckB_zpow_mul_ckA_mul_ckB_zpow (r : ℤ) :
    ckB ^ r * ckA * ckB ^ r = ckT ^ r * ckA := by
  have hcomm := ckT_zpow_comm r (ckB ^ r)
  calc ckB ^ r * ckA * ckB ^ r
      = (ckB ^ r * ckT ^ r) * (ckB ^ (-r) * ckA) := by rw [mul_assoc, ckA_mul_ckB_zpow]; group
    _ = ckT ^ r * (ckB ^ r * ckB ^ (-r)) * ckA := by rw [← hcomm]; group
    _ = ckT ^ r * ckA := by simp

/-- Symmetric inverse-tower identity $b^r a^{-1} b^r = \{a, b\}^r a^{-1}$ for all
$r \in \mathbb{Z}$. -/
@[simp, grind =] theorem ckB_zpow_mul_ckA_inv_mul_ckB_zpow (r : ℤ) :
    ckB ^ r * ckA⁻¹ * ckB ^ r = ckT ^ r * ckA⁻¹ := by
  have hcomm := ckT_zpow_comm r (ckB ^ r)
  calc ckB ^ r * ckA⁻¹ * ckB ^ r
      = (ckB ^ r * ckT ^ r) * (ckB ^ (-r) * ckA⁻¹) := by
          rw [mul_assoc, ckA_inv_mul_ckB_zpow]; group
    _ = ckT ^ r * (ckB ^ r * ckB ^ (-r)) * ckA⁻¹ := by rw [← hcomm]; group
    _ = ckT ^ r * ckA⁻¹ := by simp

/-! ### Integer Parity Helpers -/

/-- Euclidean remainder `n % 2` equals `0` if `Even n` and `1` otherwise, for all `n : ℤ`. -/
theorem int_emod_two_eq_ite (n : ℤ) : n % 2 = if Even n then 0 else 1 := by
  split_ifs with hn
  · exact Int.even_iff.mp hn
  · exact Int.odd_iff.mp (Int.not_even_iff_odd.mp hn)

/-- Coerced integer sign power `(n.negOnePow : ℤ)` equals `1` if `Even n` and `-1` otherwise. -/
theorem int_negOnePow_coe_eq_ite (n : ℤ) : (n.negOnePow : ℤ) = if Even n then 1 else -1 := by
  split_ifs with hn
  · simp [Int.negOnePow_even n hn]
  · simp [Int.negOnePow_odd n (Int.not_even_iff_odd.mp hn)]

/-! ### Normal Form of the Klein Bottle Group and Topological Bridge -/

/-- Normal-form coordinate pair `(m, n) ∈ ℤ × ℤ` representing $b^m a^n \in \pi_1(K)$. -/
@[ext]
structure KleinNormalForm where
  /-- Exponent $m \in \mathbb{Z}$ of the vertical generator $b$. -/
  m : ℤ
  /-- Exponent $n \in \mathbb{Z}$ of the horizontal generator $a$. -/
  n : ℤ
  deriving DecidableEq, Repr

namespace KleinNormalForm

instance instOne : One KleinNormalForm where one := ⟨0, 0⟩
instance instInhabited : Inhabited KleinNormalForm where default := 1
instance instMul : Mul KleinNormalForm where
  mul g h := ⟨g.m + if Even g.n then h.m else -h.m, g.n + h.n⟩
instance instInv : Inv KleinNormalForm where
  inv g := ⟨if Even g.n then -g.m else g.m, -g.n⟩

@[simp, grind =] theorem one_m : (1 : KleinNormalForm).m = 0 := rfl
@[simp, grind =] theorem one_n : (1 : KleinNormalForm).n = 0 := rfl
@[simp, grind =] theorem mul_m (g h : KleinNormalForm) :
    (g * h).m = g.m + if Even g.n then h.m else -h.m := rfl
@[simp, grind =] theorem mul_n (g h : KleinNormalForm) : (g * h).n = g.n + h.n := rfl
@[simp, grind =] theorem inv_m (g : KleinNormalForm) :
    g⁻¹.m = if Even g.n then -g.m else g.m := rfl
@[simp, grind =] theorem inv_n (g : KleinNormalForm) : g⁻¹.n = -g.n := rfl

/-- Sign-power form $(g h)_m = m_1 + m_2 (-1)^{n_1}$ of vertical multiplication in $\pi_1(K)$. -/
theorem mul_m_eq_negOnePow (g h : KleinNormalForm) :
    (g * h).m = g.m + h.m * (g.n.negOnePow : ℤ) := by
  rw [mul_m, int_negOnePow_coe_eq_ite]; split_ifs <;> ring

instance instGroup : Group KleinNormalForm where
  mul_assoc a b c := by
    ext
    · simp only [mul_m, mul_n, Int.even_add]
      by_cases ha : Even a.n <;> by_cases hb : Even b.n <;> simp [ha, hb] <;> ring
    · exact add_assoc a.n b.n c.n
  one_mul a := by
    have hev : Even (0 : ℤ) := ⟨0, rfl⟩
    ext <;> simp [hev]
  mul_one a := by ext <;> simp
  inv_mul_cancel a := by
    ext
    · simp only [mul_m, inv_m, inv_n, even_neg, one_m]; split_ifs <;> ring
    · simp

@[simp, grind =] theorem zpow_genA (n : ℤ) : (⟨0, 1⟩ : KleinNormalForm) ^ n = ⟨0, n⟩ := by
  induction n using Int.induction_on with
  | zero => rfl
  | succ k ih => rw [zpow_add_one, ih]; ext <;> simp
  | pred k ih => rw [zpow_sub_one, ih]; ext <;> simp [sub_eq_add_neg]

@[simp, grind =] theorem zpow_genB (m : ℤ) : (⟨1, 0⟩ : KleinNormalForm) ^ m = ⟨m, 0⟩ := by
  have hev : Even (0 : ℤ) := ⟨0, rfl⟩
  induction m using Int.induction_on with
  | zero => rfl
  | succ k ih => rw [zpow_add_one, ih]; ext <;> simp [hev]
  | pred k ih => rw [zpow_sub_one, ih]; ext <;> simp [hev, sub_eq_add_neg]

end KleinNormalForm

/-- Generator assignment `Gen → KleinNormalForm` sending `a ↦ (0, 1)` and `b ↦ (1, 0)`. -/
def kleinGenToNormalForm : Gen → KleinNormalForm
  | .a => ⟨0, 1⟩
  | .b => ⟨1, 0⟩

lemma lift_kleinGenToNormalForm_rel :
    ∀ r ∈ ({kleinRelWord} : Set (FreeGroup Gen)),
      FreeGroup.lift kleinGenToNormalForm r = 1 := by
  intro r hr; rw [Set.mem_singleton_iff.mp hr, kleinRelWord_def]
  simp only [map_mul, map_inv, FreeGroup.lift_apply_of, kleinGenToNormalForm]; decide

/-- Forward homomorphism `KleinBottleGroup →* KleinNormalForm`. -/
def kleinToNormalFormHom : KleinBottleGroup →* KleinNormalForm :=
  PresentedGroup.toGroup lift_kleinGenToNormalForm_rel

private lemma kleinA_sq_mem_center : kleinA ^ 2 ∈ Subgroup.center KleinBottleGroup := by
  have hAB : kleinA ^ 2 * kleinB = kleinB * kleinA ^ 2 := by
    calc kleinA ^ 2 * kleinB = kleinA * (kleinA * kleinB) := by rw [sq, mul_assoc]
      _ = (kleinA * kleinB⁻¹) * kleinA := by rw [kleinA_mul_kleinB]; group
      _ = kleinB * kleinA ^ 2 := by rw [kleinA_mul_kleinB_inv, mul_assoc, ← sq]
  rw [Subgroup.mem_center_iff]; intro g
  have hg : g ∈ Subgroup.centralizer ({kleinA ^ 2} : Set KleinBottleGroup) := by
    refine PresentedGroup.generated_by _ _ (fun j ↦ ?_) g
    cases j <;> rw [Subgroup.mem_centralizer_iff] <;> rintro _ rfl
    · change kleinA ^ 2 * kleinA = kleinA * kleinA ^ 2; simp [sq, mul_assoc]
    · exact hAB
  exact (Subgroup.mem_centralizer_iff.mp hg (kleinA ^ 2) rfl).symm

private lemma kleinA_zpow_mul_kleinB_zpow (n m : ℤ) :
    kleinA ^ n * kleinB ^ m = kleinB ^ (if Even n then m else -m) * kleinA ^ n := by
  have h1B : ∀ r : ℤ, kleinA * kleinB ^ r = kleinB ^ (-r) * kleinA := fun r ↦ by
    induction r using Int.induction_on with
    | zero => simp
    | succ k ih =>
      calc kleinA * kleinB ^ ((k : ℤ) + 1)
          = (kleinB ^ (-(k : ℤ)) * kleinA) * kleinB := by rw [zpow_add_one, ← mul_assoc, ih]
        _ = kleinB ^ (-((k : ℤ) + 1)) * kleinA := by
              rw [mul_assoc, kleinA_mul_kleinB, ← mul_assoc, neg_add, ← zpow_sub_one,
                sub_eq_add_neg]
    | pred k ih =>
      calc kleinA * kleinB ^ (-(k : ℤ) - 1)
          = (kleinB ^ (k : ℤ) * kleinA) * kleinB⁻¹ := by
              rw [zpow_sub_one, ← mul_assoc]; simpa using congrArg (· * kleinB⁻¹) ih
        _ = kleinB ^ (-(-(k : ℤ) - 1)) * kleinA := by
              rw [mul_assoc, kleinA_mul_kleinB_inv, ← mul_assoc, ← zpow_add_one]
              have heq : -(-(k : ℤ) - 1) = (k : ℤ) + 1 := by ring
              rw [heq]
  split_ifs with hn
  · obtain ⟨q, rfl⟩ := hn
    have hcent : kleinA ^ (q + q) ∈ Subgroup.center KleinBottleGroup := by
      rw [← two_mul, zpow_mul]; exact Subgroup.zpow_mem _ (by simpa using kleinA_sq_mem_center) q
    exact (Subgroup.mem_center_iff.mp hcent (kleinB ^ m)).symm
  · obtain ⟨q, rfl⟩ := Int.not_even_iff_odd.mp hn
    have hcent : kleinA ^ ((2 : ℤ) * q) ∈ Subgroup.center KleinBottleGroup := by
      rw [zpow_mul]; exact Subgroup.zpow_mem _ (by simpa using kleinA_sq_mem_center) q
    have hcomm := (Subgroup.mem_center_iff.mp hcent (kleinB ^ (-m))).symm
    calc kleinA ^ (2 * q + 1) * kleinB ^ m
        = (kleinB ^ (-m) * kleinA ^ ((2 : ℤ) * q)) * kleinA := by
            rw [zpow_add_one, mul_assoc, h1B, ← mul_assoc, hcomm]
      _ = kleinB ^ (-m) * kleinA ^ (2 * q + 1) := by rw [mul_assoc, ← zpow_add_one]

/-- Inverse homomorphism `KleinNormalForm →* KleinBottleGroup` sending `(m, n) ↦ b^m a^n`. -/
def kleinFromNormalFormHom : KleinNormalForm →* KleinBottleGroup where
  toFun x := kleinB ^ x.m * kleinA ^ x.n
  map_one' := by simp
  map_mul' x y := by
    simp only [KleinNormalForm.mul_m, KleinNormalForm.mul_n]
    calc kleinB ^ (x.m + if Even x.n then y.m else -y.m) * kleinA ^ (x.n + y.n)
        = kleinB ^ x.m * (kleinB ^ (if Even x.n then y.m else -y.m) * kleinA ^ x.n) *
            kleinA ^ y.n := by rw [zpow_add, zpow_add]; group
      _ = (kleinB ^ x.m * kleinA ^ x.n) * (kleinB ^ y.m * kleinA ^ y.n) := by
            rw [← kleinA_zpow_mul_kleinB_zpow]; group

/-- Canonical normal-form isomorphism `KleinBottleGroup ≃* KleinNormalForm` sending
$b^m a^n \mapsto (m, n)$. -/
def kleinNormalFormEquiv : KleinBottleGroup ≃* KleinNormalForm :=
  MonoidHom.toMulEquiv kleinToNormalFormHom kleinFromNormalFormHom
    (PresentedGroup.ext fun j ↦ by
      cases j
      · change kleinB ^ (0 : ℤ) * kleinA ^ (1 : ℤ) = kleinA; simp
      · change kleinB ^ (1 : ℤ) * kleinA ^ (0 : ℤ) = kleinB; simp)
    (by
      ext x : 1
      have hA : kleinToNormalFormHom kleinA = ⟨0, 1⟩ := rfl
      have hB : kleinToNormalFormHom kleinB = ⟨1, 0⟩ := rfl
      have hev : Even (0 : ℤ) := ⟨0, rfl⟩
      change kleinToNormalFormHom (kleinB ^ x.m * kleinA ^ x.n) = x
      rw [map_mul, map_zpow, map_zpow, hB, hA, KleinNormalForm.zpow_genB,
        KleinNormalForm.zpow_genA]
      ext <;> simp [hev])

@[simp, grind =] theorem kleinNormalFormEquiv_kleinA : kleinNormalFormEquiv kleinA = ⟨0, 1⟩ := rfl
@[simp, grind =] theorem kleinNormalFormEquiv_kleinB : kleinNormalFormEquiv kleinB = ⟨1, 0⟩ := rfl
@[simp, grind =] theorem kleinNormalFormEquiv_symm_apply (x : KleinNormalForm) :
    kleinNormalFormEquiv.symm x = kleinB ^ x.m * kleinA ^ x.n := rfl
@[simp, grind =] theorem kleinNormalFormEquiv_normalWord (m n : ℤ) :
    kleinNormalFormEquiv (kleinB ^ m * kleinA ^ n) = ⟨m, n⟩ := by
  have hev : Even (0 : ℤ) := ⟨0, rfl⟩
  rw [map_mul, map_zpow, map_zpow, kleinNormalFormEquiv_kleinB, kleinNormalFormEquiv_kleinA,
    KleinNormalForm.zpow_genB, KleinNormalForm.zpow_genA]
  ext <;> simp [hev]

/-- Every element of `KleinBottleGroup` decomposes uniquely as $b^m a^n$ with
$(m, n) \in \mathbb{Z}^2$. -/
theorem existsUnique_kleinNormalForm (g : KleinBottleGroup) :
    ∃! p : ℤ × ℤ, kleinB ^ p.1 * kleinA ^ p.2 = g := by
  refine ⟨((kleinNormalFormEquiv g).m, (kleinNormalFormEquiv g).n),
    kleinNormalFormEquiv.symm_apply_apply g, ?_⟩
  rintro ⟨m, n⟩ rfl; simp

private lemma toAdd_zpowersHom_inv_apply (n m : ℤ) :
    Multiplicative.toAdd
      ((zpowersHom (MulAut (Multiplicative ℤ)) (MulEquiv.inv (Multiplicative ℤ))⁻¹
        (Multiplicative.ofAdd n)) (Multiplicative.ofAdd m)) =
      if Even n then m else -m := by
  rw [zpowersHom_apply, toAdd_ofAdd]
  induction n using Int.induction_on generalizing m with
  | zero => have hev : Even (0 : ℤ) := ⟨0, rfl⟩; simp [hev]
  | succ k ih =>
    rw [zpow_add_one, MulAut.mul_apply]
    have hstep : ((MulEquiv.inv (Multiplicative ℤ))⁻¹) (Multiplicative.ofAdd m) =
        Multiplicative.ofAdd (-m) := by
      change (Multiplicative.ofAdd m)⁻¹ = Multiplicative.ofAdd (-m); rw [ofAdd_neg]
    have hpar : Even ((k : ℤ) + 1) ↔ ¬ Even (k : ℤ) := by
      rw [Int.even_add, show Even (1 : ℤ) ↔ False by decide]; tauto
    rw [hstep, ih (-m)]
    by_cases hk : Even (k : ℤ) <;>
      simp only [hpar, hk, not_true_eq_false, not_false_eq_true, ↓reduceIte, neg_neg]
  | pred k ih =>
    rw [zpow_sub_one, MulAut.mul_apply]
    have hstep : (((MulEquiv.inv (Multiplicative ℤ))⁻¹)⁻¹) (Multiplicative.ofAdd m) =
        Multiplicative.ofAdd (-m) := by
      rw [inv_inv]; change (Multiplicative.ofAdd m)⁻¹ = Multiplicative.ofAdd (-m); rw [ofAdd_neg]
    have hpar : Even (-(k : ℤ) - 1) ↔ ¬ Even (-(k : ℤ)) := by
      rw [Int.even_sub, show Even (1 : ℤ) ↔ False by decide]; tauto
    rw [hstep, ih (-m)]
    by_cases hk : Even (-(k : ℤ)) <;>
      simp only [hpar, hk, not_true_eq_false, not_false_eq_true, ↓reduceIte, neg_neg]

/-- Group isomorphism between `KleinNormalForm` and the semidirect product
`FreeByCyclic (Multiplicative ℤ) (MulEquiv.inv (Multiplicative ℤ))`. -/
def kleinNormalFormFreeByCyclicEquiv :
    KleinNormalForm ≃* FreeByCyclic (Multiplicative ℤ) (MulEquiv.inv (Multiplicative ℤ)) where
  toFun x := ⟨Multiplicative.ofAdd x.m, Multiplicative.ofAdd x.n⟩
  invFun y := ⟨Multiplicative.toAdd y.left, Multiplicative.toAdd y.right⟩
  left_inv x := by ext <;> simp
  right_inv y := by ext <;> simp
  map_mul' x y := by
    ext
    · change Multiplicative.ofAdd (x.m + if Even x.n then y.m else -y.m) =
        Multiplicative.ofAdd x.m *
          (zpowersHom (MulAut (Multiplicative ℤ)) (MulEquiv.inv (Multiplicative ℤ))⁻¹
            (Multiplicative.ofAdd x.n)) (Multiplicative.ofAdd y.m)
      apply Multiplicative.toAdd.injective
      rw [toAdd_mul, toAdd_ofAdd, toAdd_ofAdd, toAdd_zpowersHom_inv_apply]
    · change Multiplicative.ofAdd (x.n + y.n) =
        Multiplicative.ofAdd x.n * Multiplicative.ofAdd y.n
      rw [ofAdd_add]

/-- Topological identification of `KleinBottleGroup` with the fundamental group
`π₁(KleinBottle, basepoint)` of the topological Klein bottle `TauCeti.KleinBottle`. -/
noncomputable def kleinBottleFundamentalGroupEquiv :
    KleinBottleGroup ≃* FundamentalGroup TauCeti.KleinBottle TauCeti.KleinBottle.basepoint :=
  kleinNormalFormEquiv.trans
    (kleinNormalFormFreeByCyclicEquiv.trans TauCeti.KleinBottle.fundamentalGroupMulEquiv.symm)

instance instIsMulTorsionFreeKleinBottleGroup : IsMulTorsionFree KleinBottleGroup := by
  rw [isMulTorsionFree_iff_not_isOfFinOrder]; intro g hg hfin
  have hne : kleinBottleFundamentalGroupEquiv g ≠ 1 := fun h ↦
    hg (kleinBottleFundamentalGroupEquiv.injective
      (h.trans kleinBottleFundamentalGroupEquiv.map_one.symm))
  exact (isMulTorsionFree_iff_not_isOfFinOrder.mp inferInstance) hne
    (kleinBottleFundamentalGroupEquiv.toMonoidHom.isOfFinOrder hfin)

instance instInfiniteKleinBottleGroup : Infinite KleinBottleGroup :=
  Infinite.of_injective (fun n : ℤ ↦ kleinNormalFormEquiv.symm ⟨0, n⟩) fun n₁ n₂ h ↦ by
    simpa using congrArg (fun g ↦ (kleinNormalFormEquiv g).n) h

/-! ### Normal Form of the Central Extension `cK` -/

/-- Normal-form coordinate triple `(k, m, n) ∈ ℤ³` representing $\{a, b\}^k b^m a^n \in cK$. -/
@[ext]
structure CKNormalForm where
  /-- Central Dehn-area exponent $k \in \mathbb{Z}$ of $\{a, b\}$. -/
  k : ℤ
  /-- Vertical exponent $m \in \mathbb{Z}$ of $b$. -/
  m : ℤ
  /-- Horizontal exponent $n \in \mathbb{Z}$ of $a$. -/
  n : ℤ
  deriving DecidableEq, Repr

namespace CKNormalForm

instance instOne : One CKNormalForm where one := ⟨0, 0, 0⟩
instance instInhabited : Inhabited CKNormalForm where default := 1
instance instMul : Mul CKNormalForm where
  mul g h := ⟨g.k + h.k + h.m * (g.n % 2), g.m + if Even g.n then h.m else -h.m, g.n + h.n⟩
instance instInv : Inv CKNormalForm where
  inv g := ⟨if Even g.n then -g.k else -g.k - g.m, if Even g.n then -g.m else g.m, -g.n⟩

@[simp, grind =] theorem one_k : (1 : CKNormalForm).k = 0 := rfl
@[simp, grind =] theorem one_m : (1 : CKNormalForm).m = 0 := rfl
@[simp, grind =] theorem one_n : (1 : CKNormalForm).n = 0 := rfl
@[simp, grind =] theorem mul_k (g h : CKNormalForm) :
    (g * h).k = g.k + h.k + h.m * (g.n % 2) := rfl
@[simp, grind =] theorem mul_m (g h : CKNormalForm) :
    (g * h).m = g.m + if Even g.n then h.m else -h.m := rfl
@[simp, grind =] theorem mul_n (g h : CKNormalForm) : (g * h).n = g.n + h.n := rfl
@[simp, grind =] theorem inv_k (g : CKNormalForm) :
    g⁻¹.k = if Even g.n then -g.k else -g.k - g.m := rfl
@[simp, grind =] theorem inv_m (g : CKNormalForm) :
    g⁻¹.m = if Even g.n then -g.m else g.m := rfl
@[simp, grind =] theorem inv_n (g : CKNormalForm) : g⁻¹.n = -g.n := rfl

/-- Sign-power form $(g h)_m = m_1 + m_2 (-1)^{n_1}$ of the vertical normal-form coordinate in
$cK$. -/
theorem mul_m_eq_negOnePow (g h : CKNormalForm) :
    (g * h).m = g.m + h.m * (g.n.negOnePow : ℤ) := by
  rw [mul_m, int_negOnePow_coe_eq_ite]; split_ifs <;> ring

/-- Conditional parity form of $(g h)_k$: adds $0$ when `Even g.n` and `h.m` otherwise. -/
theorem mul_k_eq_ite (g h : CKNormalForm) :
    (g * h).k = g.k + h.k + if Even g.n then 0 else h.m := by
  rw [mul_k, int_emod_two_eq_ite]; split_ifs <;> ring

instance instGroup : Group CKNormalForm where
  mul_assoc a b c := by
    ext
    · simp only [mul_k_eq_ite, mul_m, mul_n, Int.even_add]
      by_cases ha : Even a.n <;> by_cases hb : Even b.n <;> simp [ha, hb] <;> ring
    · simp only [mul_m, mul_n, Int.even_add]
      by_cases ha : Even a.n <;> by_cases hb : Even b.n <;> simp [ha, hb] <;> ring
    · exact add_assoc a.n b.n c.n
  one_mul a := by have hev : Even (0 : ℤ) := ⟨0, rfl⟩; ext <;> simp [hev]
  mul_one a := by ext <;> simp
  inv_mul_cancel a := by
    ext
    · simp only [mul_k_eq_ite, inv_k, inv_n, even_neg, one_k]; split_ifs <;> ring
    · simp only [mul_m, inv_m, inv_n, even_neg, one_m]; split_ifs <;> ring
    · simp

@[simp, grind =] theorem zpow_genT (k : ℤ) : (⟨1, 0, 0⟩ : CKNormalForm) ^ k = ⟨k, 0, 0⟩ := by
  have hev : Even (0 : ℤ) := ⟨0, rfl⟩
  induction k using Int.induction_on with
  | zero => rfl
  | succ r ih => rw [zpow_add_one, ih]; ext <;> simp [hev]
  | pred r ih => rw [zpow_sub_one, ih]; ext <;> simp [hev, sub_eq_add_neg]

@[simp, grind =] theorem zpow_genB (m : ℤ) : (⟨0, 1, 0⟩ : CKNormalForm) ^ m = ⟨0, m, 0⟩ := by
  have hev : Even (0 : ℤ) := ⟨0, rfl⟩
  induction m using Int.induction_on with
  | zero => rfl
  | succ r ih => rw [zpow_add_one, ih]; ext <;> simp [hev]
  | pred r ih => rw [zpow_sub_one, ih]; ext <;> simp [hev, sub_eq_add_neg]

@[simp, grind =] theorem zpow_genA (n : ℤ) : (⟨0, 0, 1⟩ : CKNormalForm) ^ n = ⟨0, 0, n⟩ := by
  induction n using Int.induction_on with
  | zero => rfl
  | succ r ih => rw [zpow_add_one, ih]; ext <;> simp
  | pred r ih => rw [zpow_sub_one, ih]; ext <;> simp [sub_eq_add_neg]

end CKNormalForm

/-- Generator assignment `Gen → CKNormalForm` sending `a ↦ (0, 0, 1)` and `b ↦ (0, 1, 0)`. -/
def ckGenToNormalForm : Gen → CKNormalForm
  | .a => ⟨0, 0, 1⟩
  | .b => ⟨0, 1, 0⟩

private lemma lift_ckGenToNormalForm_kleinRelWord :
    FreeGroup.lift ckGenToNormalForm kleinRelWord = ⟨1, 0, 0⟩ := by
  rw [kleinRelWord_def]
  simp only [map_mul, map_inv, FreeGroup.lift_apply_of, ckGenToNormalForm]; decide

lemma lift_ckGenToNormalForm_rel :
    ∀ r ∈ ckRelators, FreeGroup.lift ckGenToNormalForm r = 1 := by
  intro r hr; rcases mem_ckRelators_iff.mp hr with rfl | rfl
  · rw [ckRelWordA_eq]
    simp only [map_mul, map_inv, FreeGroup.lift_apply_of, lift_ckGenToNormalForm_kleinRelWord,
      ckGenToNormalForm]; decide
  · rw [ckRelWordB_eq]
    simp only [map_mul, map_inv, FreeGroup.lift_apply_of, lift_ckGenToNormalForm_kleinRelWord,
      ckGenToNormalForm]; decide

/-- Forward homomorphism `CentralKleinGroup →* CKNormalForm`. -/
def ckToNormalFormHom : CentralKleinGroup →* CKNormalForm :=
  PresentedGroup.toGroup lift_ckGenToNormalForm_rel

/-- General commutation formula $a^n b^m = \{a, b\}^{m (n \bmod 2)} b^{m (-1)^n} a^n$ in $cK$. -/
theorem ckA_zpow_mul_ckB_zpow (n m : ℤ) :
    ckA ^ n * ckB ^ m =
      ckT ^ (m * (n % 2)) * ckB ^ (if Even n then m else -m) * ckA ^ n := by
  rw [int_emod_two_eq_ite]; split_ifs with hn
  · simp only [mul_zero, zpow_zero, one_mul]; exact ckA_zpow_comm_of_even hn (ckB ^ m)
  · simp only [mul_one]; obtain ⟨q, rfl⟩ := Int.not_even_iff_odd.mp hn
    have hev : Even ((2 : ℤ) * q) := ⟨q, two_mul q⟩
    have hcomm := ckA_zpow_comm_of_even hev (ckT ^ m * ckB ^ (-m))
    calc ckA ^ (2 * q + 1) * ckB ^ m
        = ((ckT ^ m * ckB ^ (-m)) * ckA ^ ((2 : ℤ) * q)) * ckA := by
            rw [zpow_add_one, mul_assoc, ckA_mul_ckB_zpow, ← mul_assoc, hcomm]
      _ = ckT ^ m * ckB ^ (-m) * ckA ^ (2 * q + 1) := by
            rw [mul_assoc (ckT ^ m * ckB ^ (-m)), ← zpow_add_one]

/-- Inverse homomorphism `CKNormalForm →* CentralKleinGroup` sending `(k, m, n) ↦ t^k b^m a^n`. -/
def ckFromNormalFormHom : CKNormalForm →* CentralKleinGroup where
  toFun x := ckT ^ x.k * ckB ^ x.m * ckA ^ x.n
  map_one' := by simp
  map_mul' x y := by
    simp only [CKNormalForm.mul_k, CKNormalForm.mul_m, CKNormalForm.mul_n]
    have hcomm1 := ckT_zpow_comm y.k (ckB ^ x.m * ckA ^ x.n)
    have hcomm2 := ckT_zpow_comm (y.m * (x.n % 2)) (ckB ^ x.m)
    calc ckT ^ (x.k + y.k + y.m * (x.n % 2)) *
          ckB ^ (x.m + if Even x.n then y.m else -y.m) * ckA ^ (x.n + y.n)
        = ckT ^ (x.k + y.k) * (ckT ^ (y.m * (x.n % 2)) * ckB ^ x.m) *
            ckB ^ (if Even x.n then y.m else -y.m) * ckA ^ x.n * ckA ^ y.n := by
            rw [zpow_add, zpow_add (m := x.m), zpow_add (m := x.n)]; group
      _ = ckT ^ (x.k + y.k) * ckB ^ x.m *
            (ckT ^ (y.m * (x.n % 2)) * ckB ^ (if Even x.n then y.m else -y.m) * ckA ^ x.n) *
            ckA ^ y.n := by rw [hcomm2]; group
      _ = ckT ^ x.k * (ckT ^ y.k * (ckB ^ x.m * ckA ^ x.n)) * (ckB ^ y.m * ckA ^ y.n) := by
            rw [← ckA_zpow_mul_ckB_zpow, zpow_add]; group
      _ = (ckT ^ x.k * ckB ^ x.m * ckA ^ x.n) * (ckT ^ y.k * ckB ^ y.m * ckA ^ y.n) := by
            rw [hcomm1]; group

/-- Canonical normal-form group isomorphism `CentralKleinGroup ≃* CKNormalForm` sending
$\{a, b\}^k b^m a^n \mapsto (k, m, n)$. -/
def ckNormalFormEquiv : CentralKleinGroup ≃* CKNormalForm :=
  MonoidHom.toMulEquiv ckToNormalFormHom ckFromNormalFormHom
    (PresentedGroup.ext fun j ↦ by
      cases j
      · change ckT ^ (0 : ℤ) * ckB ^ (0 : ℤ) * ckA ^ (1 : ℤ) = ckA; simp
      · change ckT ^ (0 : ℤ) * ckB ^ (1 : ℤ) * ckA ^ (0 : ℤ) = ckB; simp)
    (by
      ext x : 1
      have hT : ckToNormalFormHom ckT = ⟨1, 0, 0⟩ := by
        rw [ckT_def, map_mul, map_mul, map_mul, map_inv]
        change (⟨0, 0, 1⟩ : CKNormalForm) * ⟨0, 1, 0⟩ * (⟨0, 0, 1⟩ : CKNormalForm)⁻¹ *
          ⟨0, 1, 0⟩ = ⟨1, 0, 0⟩; decide
      have hA : ckToNormalFormHom ckA = ⟨0, 0, 1⟩ := rfl
      have hB : ckToNormalFormHom ckB = ⟨0, 1, 0⟩ := rfl
      have hev : Even (0 : ℤ) := ⟨0, rfl⟩
      change ckToNormalFormHom (ckT ^ x.k * ckB ^ x.m * ckA ^ x.n) = x
      rw [map_mul, map_mul, map_zpow, map_zpow, map_zpow, hT, hB, hA, CKNormalForm.zpow_genT,
        CKNormalForm.zpow_genB, CKNormalForm.zpow_genA]
      ext <;> simp [hev])

@[simp, grind =] theorem ckNormalFormEquiv_ckA : ckNormalFormEquiv ckA = ⟨0, 0, 1⟩ := rfl
@[simp, grind =] theorem ckNormalFormEquiv_ckB : ckNormalFormEquiv ckB = ⟨0, 1, 0⟩ := rfl
@[simp, grind =] theorem ckNormalFormEquiv_ckT : ckNormalFormEquiv ckT = ⟨1, 0, 0⟩ := by
  rw [ckT_def, map_mul, map_mul, map_mul, map_inv, ckNormalFormEquiv_ckA, ckNormalFormEquiv_ckB]
  decide
@[simp, grind =] theorem ckNormalFormEquiv_ckT_zpow (k : ℤ) :
    ckNormalFormEquiv (ckT ^ k) = ⟨k, 0, 0⟩ := by
  rw [map_zpow, ckNormalFormEquiv_ckT, CKNormalForm.zpow_genT]
@[simp, grind =] theorem ckNormalFormEquiv_ckB_zpow (m : ℤ) :
    ckNormalFormEquiv (ckB ^ m) = ⟨0, m, 0⟩ := by
  rw [map_zpow, ckNormalFormEquiv_ckB, CKNormalForm.zpow_genB]
@[simp, grind =] theorem ckNormalFormEquiv_ckA_zpow (n : ℤ) :
    ckNormalFormEquiv (ckA ^ n) = ⟨0, 0, n⟩ := by
  rw [map_zpow, ckNormalFormEquiv_ckA, CKNormalForm.zpow_genA]
@[simp, grind =] theorem ckNormalFormEquiv_normalWord (k m n : ℤ) :
    ckNormalFormEquiv (ckT ^ k * ckB ^ m * ckA ^ n) = ⟨k, m, n⟩ := by
  have hev : Even (0 : ℤ) := ⟨0, rfl⟩
  rw [map_mul, map_mul, ckNormalFormEquiv_ckT_zpow, ckNormalFormEquiv_ckB_zpow,
    ckNormalFormEquiv_ckA_zpow]
  ext <;> simp [hev]
@[simp, grind =] theorem ckNormalFormEquiv_symm_apply (x : CKNormalForm) :
    ckNormalFormEquiv.symm x = ckT ^ x.k * ckB ^ x.m * ckA ^ x.n := rfl

/-- Canonical normal-form factorization of any $g \in cK$ as $\{a, b\}^k b^m a^n$. -/
theorem eq_ckNormalForm_word (g : CentralKleinGroup) :
    ckT ^ (ckNormalFormEquiv g).k * ckB ^ (ckNormalFormEquiv g).m *
      ckA ^ (ckNormalFormEquiv g).n = g :=
  ckNormalFormEquiv.symm_apply_apply g

/-- Every element of `CentralKleinGroup` decomposes uniquely as $\{a, b\}^k b^m a^n$ with
$(k, m, n) \in \mathbb{Z}^3$. -/
theorem existsUnique_ckNormalForm (g : CentralKleinGroup) :
    ∃! t : ℤ × ℤ × ℤ, ckT ^ t.1 * ckB ^ t.2.1 * ckA ^ t.2.2 = g := by
  refine ⟨((ckNormalFormEquiv g).k, (ckNormalFormEquiv g).m, (ckNormalFormEquiv g).n),
    eq_ckNormalForm_word g, ?_⟩
  rintro ⟨k, m, n⟩ rfl; simp

/-- Exact normal-form characterization of the center $Z(cK)$: an element $g \in cK$ is central if
and only if its vertical coordinate $m$ vanishes and its horizontal coordinate $n$ is even. -/
theorem mem_center_centralKleinGroup_iff (g : CentralKleinGroup) :
    g ∈ Subgroup.center CentralKleinGroup ↔
      (ckNormalFormEquiv g).m = 0 ∧ Even (ckNormalFormEquiv g).n := by
  rw [Subgroup.mem_center_iff]; constructor
  · intro hcent
    have hB := congrArg ckNormalFormEquiv (hcent ckB)
    rw [map_mul, map_mul, ckNormalFormEquiv_ckB] at hB
    have hBk := congrArg CKNormalForm.k hB; simp only [CKNormalForm.mul_k] at hBk
    have hn_even : Even (ckNormalFormEquiv g).n := Int.even_iff.mpr (by omega)
    have hA := congrArg ckNormalFormEquiv (hcent ckA)
    rw [map_mul, map_mul, ckNormalFormEquiv_ckA] at hA
    have hAm := congrArg CKNormalForm.m hA
    have hodd1 : ¬ Even (1 : ℤ) := by decide
    simp only [CKNormalForm.mul_m, hodd1, ↓reduceIte, zero_add] at hAm
    exact ⟨by omega, hn_even⟩
  · rintro ⟨hm, hn⟩ h; apply ckNormalFormEquiv.injective; rw [map_mul, map_mul]
    have hn_mod : (ckNormalFormEquiv g).n % 2 = 0 := Int.even_iff.mp hn
    ext
    · simp [hm, hn_mod]; ring
    · simp [hm, hn]
    · exact add_comm _ _

/-! ### Short Exact Sequence $1 \to \langle t \rangle \to cK \to \pi_1(K) \to 1$ -/

/-- Central subgroup inclusion $\alpha \colon \mathbb{Z} \to cK$ sending $k \mapsto \{a, b\}^k$. -/
def ckCenterInclusion : Multiplicative ℤ →* CentralKleinGroup :=
  zpowersHom CentralKleinGroup ckT
theorem ckCenterInclusion_def : ckCenterInclusion = zpowersHom CentralKleinGroup ckT := rfl
@[simp, grind =] theorem ckCenterInclusion_ofAdd (k : ℤ) :
    ckCenterInclusion (Multiplicative.ofAdd k) = ckT ^ k :=
  zpowersHom_apply CentralKleinGroup ckT (Multiplicative.ofAdd k)

/-- The central inclusion $\alpha \colon \mathbb{Z} \to cK$ is injective; in particular $\{a, b\}$
has infinite order in $cK$. -/
theorem ckCenterInclusion_injective : Function.Injective ckCenterInclusion := by
  intro x y hxy
  obtain ⟨k₁, rfl⟩ := Multiplicative.ofAdd.surjective x
  obtain ⟨k₂, rfl⟩ := Multiplicative.ofAdd.surjective y
  rw [ckCenterInclusion_ofAdd, ckCenterInclusion_ofAdd] at hxy
  have hk := congrArg (fun g ↦ (ckNormalFormEquiv g).k) hxy
  simp only [ckNormalFormEquiv_ckT_zpow] at hk
  exact congrArg Multiplicative.ofAdd hk

/-- `ckT` is non-identity in `CentralKleinGroup`. -/
theorem ckT_ne_one : ckT ≠ 1 := by
  intro h; have hk := congrArg (fun g ↦ (ckNormalFormEquiv g).k) h; simp at hk

instance instInfiniteCentralKleinGroup : Infinite CentralKleinGroup :=
  Infinite.of_injective ckCenterInclusion ckCenterInclusion_injective

/-- The subgroup image of `ckCenterInclusion` is `Subgroup.zpowers ckT`. -/
theorem range_ckCenterInclusion : ckCenterInclusion.range = Subgroup.zpowers ckT := by
  ext g; simp only [MonoidHom.mem_range, Subgroup.mem_zpowers_iff]
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨Multiplicative.toAdd x, ?_⟩,
    fun ⟨k, hk⟩ ↦ ⟨Multiplicative.ofAdd k, by simpa using hk⟩⟩
  rwa [← ckCenterInclusion_ofAdd, ofAdd_toAdd]

/-- Because `ckT` is central, the cyclic subgroup `Subgroup.zpowers ckT` coincides with the normal
closure of `{PresentedGroup.mk ckRelators kleinRelWord}` in `CentralKleinGroup`. -/
theorem zpowers_ckT_eq_normalClosure :
    Subgroup.zpowers ckT =
      Subgroup.normalClosure
        ({PresentedGroup.mk ckRelators kleinRelWord} : Set CentralKleinGroup) := by
  rw [← ckT_eq_mk_kleinRelWord]
  have hnorm : (Subgroup.zpowers ckT).Normal :=
    Subgroup.normal_of_le_center (Subgroup.zpowers_le.mpr ckT_mem_center)
  exact le_antisymm (Subgroup.zpowers_le.mpr (Subgroup.subset_normalClosure (Set.mem_singleton _)))
    (Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.mpr (Subgroup.mem_zpowers ckT)))

/-- Generator assignment `Gen → KleinBottleGroup` sending `a ↦ kleinA` and `b ↦ kleinB`. -/
def ckGenToKlein : Gen → KleinBottleGroup
  | .a => kleinA
  | .b => kleinB

lemma lift_ckGenToKlein_rel :
    ∀ r ∈ ckRelators, FreeGroup.lift ckGenToKlein r = 1 := by
  have hrel : FreeGroup.lift ckGenToKlein kleinRelWord = 1 := by
    calc FreeGroup.lift ckGenToKlein
          (FreeGroup.of .a * FreeGroup.of .b * (FreeGroup.of .a)⁻¹ * FreeGroup.of .b)
        = kleinA * kleinB * kleinA⁻¹ * kleinB := by simp [ckGenToKlein]
      _ = 1 := klein_rel
  intro r hr; rcases mem_ckRelators_iff.mp hr with rfl | rfl
  · rw [ckRelWordA_eq]; simp [hrel]
  · rw [ckRelWordB_eq]; simp [hrel]

/-- Canonical quotient projection $\pi \colon cK \to \pi_1(K)$ sending $a \mapsto a$ and
$b \mapsto b$. -/
def ckProj : CentralKleinGroup →* KleinBottleGroup :=
  PresentedGroup.toGroup lift_ckGenToKlein_rel

@[simp, grind =] theorem ckProj_ckA : ckProj ckA = kleinA := rfl
@[simp, grind =] theorem ckProj_ckB : ckProj ckB = kleinB := rfl
@[simp, grind =] theorem ckProj_ckT : ckProj ckT = 1 := by
  rw [ckT_def, map_mul, map_mul, map_mul, map_inv, ckProj_ckA, ckProj_ckB, klein_rel]

/-- In normal-form coordinates, `ckProj` drops the central coordinate $k$ and preserves $(m, n)$. -/
@[simp, grind =] theorem kleinNormalFormEquiv_ckProj (g : CentralKleinGroup) :
    kleinNormalFormEquiv (ckProj g) = ⟨(ckNormalFormEquiv g).m, (ckNormalFormEquiv g).n⟩ := by
  conv_lhs => rw [← eq_ckNormalForm_word g]
  rw [map_mul ckProj, map_mul ckProj, map_zpow ckProj, map_zpow ckProj, map_zpow ckProj,
    ckProj_ckT, ckProj_ckB, ckProj_ckA, one_zpow, one_mul, kleinNormalFormEquiv_normalWord]

/-- The canonical projection $\pi \colon cK \to \pi_1(K)$ is surjective. -/
theorem ckProj_surjective : Function.Surjective ckProj := fun y ↦
  ⟨ckB ^ (kleinNormalFormEquiv y).m * ckA ^ (kleinNormalFormEquiv y).n, by
    rw [map_mul, map_zpow, map_zpow, ckProj_ckB, ckProj_ckA]
    exact kleinNormalFormEquiv.symm_apply_apply y⟩

/-- The kernel of $\pi \colon cK \to \pi_1(K)$ is the cyclic subgroup $\langle \{a, b\} \rangle$. -/
theorem ker_ckProj : ckProj.ker = Subgroup.zpowers ckT := by
  ext g; rw [MonoidHom.mem_ker, Subgroup.mem_zpowers_iff]; constructor
  · intro hg
    have hnf := kleinNormalFormEquiv_ckProj g; rw [hg, map_one] at hnf
    have hm : (ckNormalFormEquiv g).m = 0 := (congrArg KleinNormalForm.m hnf).symm
    have hn : (ckNormalFormEquiv g).n = 0 := (congrArg KleinNormalForm.n hnf).symm
    refine ⟨(ckNormalFormEquiv g).k, ?_⟩
    have hword := eq_ckNormalForm_word g
    rwa [hm, hn, zpow_zero, zpow_zero, mul_one, mul_one] at hword
  · rintro ⟨k, rfl⟩; simp

/-- Kernel-range identity $\ker(\pi) = \mathrm{im}(\alpha)$ for the central extension sequence. -/
theorem ker_ckProj_eq_range_ckCenterInclusion : ckProj.ker = ckCenterInclusion.range := by
  rw [ker_ckProj, range_ckCenterInclusion]

/-- Exactness at $cK$ of
$1 \to \mathbb{Z} \xrightarrow{\alpha} cK \xrightarrow{\pi} \pi_1(K) \to 1$. -/
theorem mulExact_ckCenterInclusion_ckProj : Function.MulExact ckCenterInclusion ckProj :=
  MonoidHom.mulExact_iff.mpr ker_ckProj_eq_range_ckCenterInclusion

/-- Fiber equivalence criterion: $\pi(g) = \pi(h)$ in $\pi_1(K)$ if and only if
$g h^{-1} \in \langle \{a, b\} \rangle$. -/
theorem ckProj_eq_iff (g h : CentralKleinGroup) :
    ckProj g = ckProj h ↔ g * h⁻¹ ∈ Subgroup.zpowers ckT := by
  rw [← mul_inv_eq_one, ← map_inv, ← map_mul, ← MonoidHom.mem_ker, ker_ckProj]

instance instIsMulTorsionFreeCentralKleinGroup : IsMulTorsionFree CentralKleinGroup := by
  rw [isMulTorsionFree_iff_not_isOfFinOrder]; intro g hg hfin
  obtain ⟨r, hr_pos, hgr⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
  have hproj_fin : IsOfFinOrder (ckProj g) := ckProj.isOfFinOrder hfin
  have hproj_eq : ckProj g = 1 := by
    by_contra hne; exact (isMulTorsionFree_iff_not_isOfFinOrder.mp inferInstance) hne hproj_fin
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp (ker_ckProj ▸ MonoidHom.mem_ker.mpr hproj_eq)
  have hpow : ckT ^ (k * (r : ℤ)) = 1 := by simpa [← zpow_natCast, ← zpow_mul] using hgr
  have hk0 : k * (r : ℤ) = 0 := by simpa using congrArg (fun x ↦ (ckNormalFormEquiv x).k) hpow
  have hr_ne : (r : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hr_pos.ne'
  exact hg (by simp [(mul_eq_zero.mp hk0).resolve_right hr_ne])

end Papers.arxiv_2204_07383

end
