module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amartya Goswami, "Primitive ideals and
   Jacobson's structure spaces of noncommutative semigroups", arXiv:2209.12507,
   https://arxiv.org/abs/2209.12507. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_12507.JacobsonTopology
public import Mathlib.Algebra.Free
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.GroupWithZero.WithZero
import Mathlib.Tactic.FinCases

/-!
# Errata Counterexamples and Non-Vacuity Witness

This module provides compiling counterexamples on genuine noncommutative semigroups and monoids
for the Section 1 and Proposition `\label{conmap}` mathematical discrepancies in Amartya Goswami,
*Primitive ideals and Jacobson's structure spaces of noncommutative semigroups*
(`arXiv:2209.12507`), together with a non-degenerate noncommutative Noetherian monoid witness
demonstrating joint satisfiability of all hypotheses in Sections 1–2 and their repaired versions.
(For the Section 2 quasi-sobriety and finiteness errata, see `NonSoberCounterexample.lean`.)

## Main declarations

- **Erratum 1** (Section 1, line 80 — $\langle X \rangle = X \cup XS \cup SX \cup XSX$ vs. $SXS$):
  `Papers.arxiv_2209_12507.freeSemigroup_noncommutative`,
  `Papers.arxiv_2209_12507.erratum_idealGenerated_formula_false`
- **Erratum 2** (Section 1, Lemma, line 108 — empty annihilator):
  `Papers.arxiv_2209_12507.permFin3_noncommutative`,
  `Papers.arxiv_2209_12507.erratum_annihilator_empty_simple`
- **Erratum 3** (Section 1, proof of Proposition `\label{prtpr}`, line 145 — single $s \in S$):
  `Papers.arxiv_2209_12507.withZeroPermFin3_noncommutative`,
  `Papers.arxiv_2209_12507.erratum_prtpr_single_element_false`
- **Erratum 5** (Section 2, Proposition `\label{conmap}`, line 255 — non-surjective pullback):
  `Papers.arxiv_2209_12507.UpperTriTwo`, `Papers.arxiv_2209_12507.upperTriTwoIncl`,
  `Papers.arxiv_2209_12507.upperTriTwo_noncommutative`,
  `Papers.arxiv_2209_12507.erratum_conmap_preimage_not_primitive`
- **Non-vacuity intended-domain witness**:
  `Papers.arxiv_2209_12507.WitnessMonoid`, `Papers.arxiv_2209_12507.witnessProj`,
  `Papers.arxiv_2209_12507.witnessMonoid_nonvacuity`

## Source correspondence

- `main.tex` (`arXiv:2209.12507`), lines 80, 108–114, 145, 255–265,
  and `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2209_12507

open Set TopologicalSpace
open scoped Pointwise

/-! ### 1. Erratum 1: Generated Ideal Formula ($XSX$ vs. $SXS$, Section 1, Line 80) -/

section ErratumIdealGenerated

/-- The free semigroup on `Fin 3` is noncommutative. -/
theorem freeSemigroup_noncommutative :
    ∃ a b : FreeSemigroup (Fin 3), a * b ≠ b * a :=
  ⟨FreeSemigroup.of 0, FreeSemigroup.of 1, by decide⟩

/-- Counterexample to the formula $\langle X \rangle = X \cup XS \cup SX \cup XSX$ in Section 1
(line 80): in the noncommutative semigroup `FreeSemigroup (Fin 3)` with $X = \{1\}$, the word
$0 \cdot 1 \cdot 2$ lies in $\langle X \rangle$ but not in $X \cup XS \cup SX \cup XSX$. -/
theorem erratum_idealGenerated_formula_false :
    let S := FreeSemigroup (Fin 3)
    let X : Set S := {FreeSemigroup.of 1}
    let w : S := FreeSemigroup.of 0 * FreeSemigroup.of 1 * FreeSemigroup.of 2
    X.Nonempty ∧ w ∈ idealGenerated X ∧
      w ∉ X ∪ X * Set.univ ∪ Set.univ * X ∪ X * Set.univ * X := by
  intro S X w
  refine ⟨⟨FreeSemigroup.of 1, rfl⟩, ?_, ?_⟩
  · rw [← SetLike.mem_coe, coe_idealGenerated]
    exact Or.inr ⟨FreeSemigroup.of 0 * FreeSemigroup.of 1,
      ⟨FreeSemigroup.of 0, trivial, FreeSemigroup.of 1, rfl, rfl⟩,
      FreeSemigroup.of 2, trivial, rfl⟩
  · rintro (((hw | ⟨x, hx, t, -, hxt⟩) | ⟨t, -, x, hx, htx⟩) |
        ⟨_, ⟨x, hx, t, -, rfl⟩, y, hy, hxy⟩)
    · rw [Set.mem_singleton_iff] at hw
      have hhead : w.head = (FreeSemigroup.of (1 : Fin 3)).head := congrArg FreeSemigroup.head hw
      exact (by decide : (0 : Fin 3) ≠ 1) hhead
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      have hhead : (FreeSemigroup.of (1 : Fin 3) * t).head = w.head :=
        congrArg FreeSemigroup.head hxt
      rw [FreeSemigroup.head_mul] at hhead
      exact (by decide : (1 : Fin 3) ≠ 0) hhead
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      have htail : (t * FreeSemigroup.of (1 : Fin 3)).tail = w.tail :=
        congrArg FreeSemigroup.tail htx
      rw [FreeSemigroup.tail_mul] at htail
      have hlast := congrArg List.getLast? htail
      change (t.tail ++ [1]).getLast? = ([1, 2] : List (Fin 3)).getLast? at hlast
      simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton,
        List.getLast?_cons_cons, Option.some.injEq] at hlast
      exact (by decide : (1 : Fin 3) ≠ 2) hlast
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      have hhead : (FreeSemigroup.of (1 : Fin 3) * t * y).head = w.head :=
        congrArg FreeSemigroup.head hxy
      rw [FreeSemigroup.head_mul, FreeSemigroup.head_mul] at hhead
      exact (by decide : (1 : Fin 3) ≠ 0) hhead

end ErratumIdealGenerated

/-! ### 2. Erratum 2: Empty Annihilator of a Simple Module (Section 1, Line 108) -/

section ErratumEmptyAnnihilator

/-- The symmetric group `Equiv.Perm (Fin 3)` is a noncommutative monoid. -/
theorem permFin3_noncommutative :
    ∃ a b : Equiv.Perm (Fin 3), a * b ≠ b * a :=
  ⟨Equiv.swap 0 1, Equiv.swap 1 2, by decide⟩

@[instance_reducible]
private def trivialPermZMod2Action : DistribSemigroupAction (Equiv.Perm (Fin 3)) (ZMod 2) where
  smul _ m := m
  mul_smul _ _ _ := rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl

/-- Counterexample to Lemma (Section 1, line 108) under the paper's convention that ideals are
nonempty: the trivial action of the noncommutative monoid `Equiv.Perm (Fin 3)` on `ZMod 2` is
a simple left module whose annihilator is empty. -/
theorem erratum_annihilator_empty_simple :
    ∃ (_ : DistribSemigroupAction (Equiv.Perm (Fin 3)) (ZMod 2)),
      IsSimpleSemigroupModule (Equiv.Perm (Fin 3)) (ZMod 2) ∧
        (annihilator (Equiv.Perm (Fin 3)) (ZMod 2) : Set (Equiv.Perm (Fin 3))) = ∅ := by
  let _ : DistribSemigroupAction (Equiv.Perm (Fin 3)) (ZMod 2) := trivialPermZMod2Action
  refine ⟨trivialPermZMod2Action, ?_, ?_⟩
  · rw [isSimpleSemigroupModule_iff]
    refine ⟨⟨1, 1, by decide⟩, fun N ↦ ?_⟩
    by_cases h1 : (1 : ZMod 2) ∈ N
    · right
      ext m
      fin_cases m
      · exact ⟨fun _ ↦ trivial, fun _ ↦ N.zero_mem⟩
      · exact ⟨fun _ ↦ trivial, fun _ ↦ h1⟩
    · left
      ext m
      fin_cases m
      · exact ⟨fun _ ↦ rfl, fun _ ↦ N.zero_mem⟩
      · exact ⟨fun h ↦ False.elim (h1 h), fun h ↦ False.elim ((by decide : (1 : ZMod 2) ≠ 0) h)⟩
  · ext g
    simp only [SetLike.mem_coe, mem_annihilator_iff, Set.mem_empty_iff_false, iff_false]
    intro h
    exact (by decide : (1 : ZMod 2) ≠ 0) (h 1)

end ErratumEmptyAnnihilator

/-! ### 3. Erratum 3: Single-Element Surjectivity Claim in Proof of `\label{prtpr}` (Line 145) -/

section ErratumPrtprStep

@[instance_reducible]
private def zeroOrTrivialZMod5Action :
    DistribSemigroupAction (WithZero (Equiv.Perm (Fin 3))) (ZMod 5) where
  smul s m := WithZero.recZeroCoe 0 (fun _ ↦ m) s
  mul_smul s t m := by
    cases s using WithZero.recZeroCoe with
    | zero =>
      rw [zero_mul]
      rfl
    | coe _ =>
      cases t using WithZero.recZeroCoe with
      | zero =>
        rw [mul_zero]
        rfl
      | coe _ => rfl
  smul_zero s := by
    cases s using WithZero.recZeroCoe with
    | zero => rfl
    | coe _ => rfl
  smul_add s m m' := by
    cases s using WithZero.recZeroCoe with
    | zero =>
      change (0 : ZMod 5) = 0 + 0
      rfl
    | coe _ => rfl

/-- `WithZero (Equiv.Perm (Fin 3))` is a noncommutative monoid with zero. -/
theorem withZeroPermFin3_noncommutative :
    ∃ a b : WithZero (Equiv.Perm (Fin 3)), a * b ≠ b * a := by
  refine ⟨(Equiv.swap (0 : Fin 3) 1 : WithZero (Equiv.Perm (Fin 3))),
    (Equiv.swap (1 : Fin 3) 2 : WithZero (Equiv.Perm (Fin 3))), ?_⟩
  intro h
  have h' : Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 = Equiv.swap 1 2 * Equiv.swap 0 1 :=
    WithZero.coe_inj.mp h
  exact (by decide : Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 ≠
    Equiv.swap 1 2 * Equiv.swap 0 1) h'

/-- Counterexample to the proof step in Proposition `\label{prtpr}` (Section 1, line 145) claiming
that simplicity of $M$ produces a single $s \in S$ with $s(bm') = m$: over the noncommutative
monoid with zero $S = \mathrm{WithZero}(S_3)$, the simple $S$-module $M = \mathbb{Z}/5\mathbb{Z}$
has primitive annihilator $\{0\}$, and for $a = b = 1 \notin \mathrm{Ann}_S(M)$, $m' = 1$, $m = 2$,
we have $am \neq 0$ and $bm' \neq 0$, yet $s(bm') \neq m$ for every $s \in S$. -/
theorem erratum_prtpr_single_element_false :
    ∃ (_ : DistribSemigroupAction (WithZero (Equiv.Perm (Fin 3))) (ZMod 5)),
      IsSimpleSemigroupModule (WithZero (Equiv.Perm (Fin 3))) (ZMod 5) ∧
      IsPrimitiveIdeal (annihilator (WithZero (Equiv.Perm (Fin 3))) (ZMod 5)) ∧
      ∃ (a b : WithZero (Equiv.Perm (Fin 3))) (m m' : ZMod 5),
        a ∉ annihilator (WithZero (Equiv.Perm (Fin 3))) (ZMod 5) ∧
        b ∉ annihilator (WithZero (Equiv.Perm (Fin 3))) (ZMod 5) ∧
        a • m ≠ 0 ∧ b • m' ≠ 0 ∧
        ∀ s : WithZero (Equiv.Perm (Fin 3)), s • (b • m') ≠ m := by
  let _ : DistribSemigroupAction (WithZero (Equiv.Perm (Fin 3))) (ZMod 5) :=
    zeroOrTrivialZMod5Action
  have hsimple : IsSimpleSemigroupModule (WithZero (Equiv.Perm (Fin 3))) (ZMod 5) := by
    rw [isSimpleSemigroupModule_iff]
    refine ⟨⟨1, 1, by decide⟩, fun N ↦ ?_⟩
    by_cases h1 : (1 : ZMod 5) ∈ N
    · right
      ext m
      refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
      have h2 : (2 : ZMod 5) ∈ N := N.add_mem h1 h1
      have h3 : (3 : ZMod 5) ∈ N := N.add_mem h2 h1
      have h4 : (4 : ZMod 5) ∈ N := N.add_mem h3 h1
      fin_cases m
      · exact N.zero_mem
      · exact h1
      · exact h2
      · exact h3
      · exact h4
    · left
      ext m
      refine ⟨fun hm ↦ ?_, fun hm ↦ hm ▸ N.zero_mem⟩
      fin_cases m
      · rfl
      · exact False.elim (h1 hm)
      · have h4 : (4 : ZMod 5) ∈ N := N.add_mem hm hm
        have h1' : (1 : ZMod 5) ∈ N := (by decide : (4 : ZMod 5) + 2 = 1) ▸ N.add_mem h4 hm
        exact False.elim (h1 h1')
      · have h1' : (1 : ZMod 5) ∈ N := (by decide : (3 : ZMod 5) + 3 = 1) ▸ N.add_mem hm hm
        exact False.elim (h1 h1')
      · have h1' : (1 : ZMod 5) ∈ N := (by decide : -(4 : ZMod 5) = 1) ▸ N.neg_mem hm
        exact False.elim (h1 h1')
  have hprim : IsPrimitiveIdeal (annihilator (WithZero (Equiv.Perm (Fin 3))) (ZMod 5)) := by
    refine isPrimitiveIdeal_of_simple hsimple ⟨0, ?_⟩ ?_
    · rw [SetLike.mem_coe, mem_annihilator_iff]
      intro m
      rfl
    · intro huniv
      have h1mem : (1 : WithZero (Equiv.Perm (Fin 3))) ∈
          annihilator (WithZero (Equiv.Perm (Fin 3))) (ZMod 5) :=
        SetLike.mem_coe.mp (huniv.symm ▸ Set.mem_univ 1)
      have h10 : (1 : ZMod 5) = 0 := (mem_annihilator_iff.mp h1mem) 1
      exact (by decide : (1 : ZMod 5) ≠ 0) h10
  refine ⟨zeroOrTrivialZMod5Action, hsimple, hprim, 1, 1, 2, 1, ?_, ?_, by decide, by decide,
    fun s ↦ ?_⟩
  · intro h
    exact (by decide : (1 : ZMod 5) ≠ 0) ((mem_annihilator_iff.mp h) 1)
  · intro h
    exact (by decide : (1 : ZMod 5) ≠ 0) ((mem_annihilator_iff.mp h) 1)
  · cases s using WithZero.recZeroCoe with
    | zero => exact (by decide : (0 : ZMod 5) ≠ 2)
    | coe _ => exact (by decide : (1 : ZMod 5) ≠ 2)

end ErratumPrtprStep

/-! ### 4. Erratum 5: Pullback Along Non-Surjective Homomorphism (`\label{conmap}`, Line 255) -/

section ErratumConmap

/-- The finite noncommutative monoid of $2 \times 2$ upper-triangular matrices over
$\mathbb{Z}/2\mathbb{Z}$. -/
structure UpperTriTwo where
  /-- Underlying $2 \times 2$ matrix over $\mathbb{Z}/2\mathbb{Z}$. -/
  mat : Matrix (Fin 2) (Fin 2) (ZMod 2)
  /-- Upper-triangularity condition $A_{1, 0} = 0$. -/
  lower_zero : mat 1 0 = 0

@[ext]
theorem UpperTriTwo.ext {A B : UpperTriTwo} (h : A.mat = B.mat) : A = B := by
  cases A
  cases B
  congr

/-- Monoid structure on `UpperTriTwo` inherited from `Matrix (Fin 2) (Fin 2) (ZMod 2)`. -/
instance UpperTriTwo.instMonoid : Monoid UpperTriTwo where
  mul A B := ⟨A.mat * B.mat, by
    simp only [Matrix.mul_apply, Fin.sum_univ_two, A.lower_zero, B.lower_zero,
      zero_mul, mul_zero, add_zero]⟩
  mul_assoc A B C := UpperTriTwo.ext (Matrix.mul_assoc A.mat B.mat C.mat)
  one := ⟨1, by decide⟩
  one_mul A := UpperTriTwo.ext (Matrix.one_mul A.mat)
  mul_one A := UpperTriTwo.ext (Matrix.mul_one A.mat)

@[simp]
theorem UpperTriTwo.mul_mat (A B : UpperTriTwo) : (A * B).mat = A.mat * B.mat := by rfl

@[simp]
theorem UpperTriTwo.one_mat : (1 : UpperTriTwo).mat = 1 := by rfl

/-- The canonical inclusion homomorphism
$U_2(\mathbb{Z}/2\mathbb{Z}) \hookrightarrow M_2(\mathbb{Z}/2\mathbb{Z})$. -/
def upperTriTwoIncl : UpperTriTwo →ₙ* Matrix (Fin 2) (Fin 2) (ZMod 2) where
  toFun := UpperTriTwo.mat
  map_mul' _ _ := rfl

/-- `UpperTriTwo` is noncommutative. -/
theorem upperTriTwo_noncommutative :
    ∃ a b : UpperTriTwo, a * b ≠ b * a := by
  let d : UpperTriTwo := ⟨Matrix.of ![![1, 0], ![0, 0]], by decide⟩
  let e : UpperTriTwo := ⟨Matrix.of ![![0, 1], ![0, 0]], by decide⟩
  refine ⟨d, e, fun h ↦ ?_⟩
  have h01 := congrFun (congrFun (congrArg UpperTriTwo.mat h) 0) 1
  revert h01
  decide

/-- Canonical left `UpperTriTwo`-module structure on `Fin 2 → ZMod 2` via matrix-vector
multiplication, instantiating `DistribSemigroupAction` on a noncommutative monoid. -/
instance UpperTriTwo.instDistribSemigroupAction :
    DistribSemigroupAction UpperTriTwo (Fin 2 → ZMod 2) where
  smul A v := A.mat.mulVec v
  mul_smul A B v := (Matrix.mulVec_mulVec v A.mat B.mat).symm
  smul_zero A := Matrix.mulVec_zero A.mat
  smul_add A v w := Matrix.mulVec_add A.mat v w

@[instance_reducible]
private def mat2VecAction :
    DistribSemigroupAction (Matrix (Fin 2) (Fin 2) (ZMod 2)) (Fin 2 → ZMod 2) where
  smul A v := A.mulVec v
  mul_smul A B v := (Matrix.mulVec_mulVec v A B).symm
  smul_zero A := Matrix.mulVec_zero A
  smul_add A v w := Matrix.mulVec_add A v w

/-- Counterexample to Proposition `\label{conmap}` (lines 255–257) for non-surjective
homomorphisms: the zero ideal $\{0\}$ is primitive in $M_2(\mathbb{Z}/2\mathbb{Z})$, and its
preimage under the inclusion $\varphi : U_2(\mathbb{Z}/2\mathbb{Z}) \hookrightarrow
M_2(\mathbb{Z}/2\mathbb{Z})$ is a nonempty proper two-sided ideal of $U_2(\mathbb{Z}/2\mathbb{Z})$,
yet is neither prime nor primitive. -/
theorem erratum_conmap_preimage_not_primitive :
    ∃ p : Prim (Matrix (Fin 2) (Fin 2) (ZMod 2)),
      let pre : Semigroup.TwoSidedIdeal UpperTriTwo :=
        Semigroup.TwoSidedIdeal.ofSet (upperTriTwoIncl ⁻¹' (p.asIdeal : Set _))
          (p.asIdeal.isTwoSidedIdeal.preimage upperTriTwoIncl)
      (pre : Set UpperTriTwo).Nonempty ∧
      (pre : Set UpperTriTwo) ≠ Set.univ ∧
      ¬ IsPrimeIdeal pre ∧ ¬ IsPrimitiveIdeal pre := by
  let _ : DistribSemigroupAction (Matrix (Fin 2) (Fin 2) (ZMod 2)) (Fin 2 → ZMod 2) :=
    mat2VecAction
  have hz2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have hsimple : IsSimpleSemigroupModule (Matrix (Fin 2) (Fin 2) (ZMod 2)) (Fin 2 → ZMod 2) := by
    rw [isSimpleSemigroupModule_iff]
    refine ⟨⟨1, ![1, 0], by decide⟩, fun N ↦ ?_⟩
    by_cases hbot : N = ⊥
    · exact Or.inl hbot
    · right
      have hex : ∃ v ∈ N, v ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hbot
        ext v
        exact ⟨fun hv ↦ hall v hv, fun hv ↦ hv ▸ N.zero_mem⟩
      obtain ⟨v, hvN, hv0⟩ := hex
      ext w
      refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
      rcases hz2 (v 0) with hv0z | hv0o
      · have hv1o : v 1 = 1 := by
          rcases hz2 (v 1) with hv1z | hv1o
          · exfalso
            apply hv0
            ext i
            fin_cases i
            · exact hv0z
            · exact hv1z
          · exact hv1o
        let A : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.of ![![0, w 0], ![0, w 1]]
        have hAv : A • v = w := by
          change A.mulVec v = w
          ext i
          fin_cases i <;>
            simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hv1o]
        exact hAv ▸ N.smul_mem A hvN
      · let A : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.of ![![w 0, 0], ![w 1, 0]]
        have hAv : A • v = w := by
          change A.mulVec v = w
          ext i
          fin_cases i <;>
            simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hv0o]
        exact hAv ▸ N.smul_mem A hvN
  have hann_eq : ∀ A : Matrix (Fin 2) (Fin 2) (ZMod 2),
      A ∈ annihilator (Matrix (Fin 2) (Fin 2) (ZMod 2)) (Fin 2 → ZMod 2) ↔ A = 0 := by
    intro A
    rw [mem_annihilator_iff]
    constructor
    · intro h
      ext i j
      fin_cases j
      · have h0 : A.mulVec ![1, 0] i = 0 := congrFun (h ![1, 0]) i
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h0
      · have h1 : A.mulVec ![0, 1] i = 0 := congrFun (h ![0, 1]) i
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h1
    · rintro rfl v
      exact Matrix.zero_mulVec v
  have h1ne0 : (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) ≠ 0 := fun h ↦
    (by decide : (1 : ZMod 2) ≠ 0) (congrFun (congrFun h 0) 0)
  have hprim : IsPrimitiveIdeal (annihilator (Matrix (Fin 2) (Fin 2) (ZMod 2)) (Fin 2 → ZMod 2)) :=
    isPrimitiveIdeal_of_simple hsimple ⟨0, (hann_eq 0).mpr rfl⟩ fun huniv ↦
      h1ne0 ((hann_eq 1).mp (SetLike.mem_coe.mp
        (huniv.symm ▸ Set.mem_univ (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)))))
  let p : Prim (Matrix (Fin 2) (Fin 2) (ZMod 2)) :=
    ⟨annihilator (Matrix (Fin 2) (Fin 2) (ZMod 2)) (Fin 2 → ZMod 2), hprim⟩
  have hnot_prime : ¬ IsPrimeIdeal
      (Semigroup.TwoSidedIdeal.ofSet (upperTriTwoIncl ⁻¹' (p.asIdeal : Set _))
        (p.asIdeal.isTwoSidedIdeal.preimage upperTriTwoIncl)) := by
    intro hprime
    let e : UpperTriTwo := ⟨Matrix.of ![![0, 1], ![0, 0]], by decide⟩
    have he_mul : ∀ a : UpperTriTwo, e * a * e ∈
        Semigroup.TwoSidedIdeal.ofSet (upperTriTwoIncl ⁻¹' (p.asIdeal : Set _))
          (p.asIdeal.isTwoSidedIdeal.preimage upperTriTwoIncl) := by
      intro a
      change (e * a * e).mat ∈ p.asIdeal
      rw [hann_eq]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [e, UpperTriTwo.mul_mat, Matrix.mul_apply, Fin.sum_univ_two, a.lower_zero]
    rcases (isPrimeIdeal_iff_forall_mul_mul.mp hprime).2.2 e e he_mul with he | he <;>
      · have he0 : e.mat = 0 := (hann_eq e.mat).mp he
        exact (by decide : (1 : ZMod 2) ≠ 0) (congrFun (congrFun he0 0) 1)
  refine ⟨p, ?_, ?_, hnot_prime, fun hpr ↦ hnot_prime hpr.isPrimeIdeal⟩
  · refine ⟨⟨0, by decide⟩, ?_⟩
    change (0 : Matrix (Fin 2) (Fin 2) (ZMod 2)) ∈ p.asIdeal
    exact (hann_eq 0).mpr rfl
  · intro huniv
    have h1 : (1 : UpperTriTwo) ∈
        (Semigroup.TwoSidedIdeal.ofSet (upperTriTwoIncl ⁻¹' (p.asIdeal : Set _))
          (p.asIdeal.isTwoSidedIdeal.preimage upperTriTwoIncl) : Set UpperTriTwo) :=
      huniv.symm ▸ Set.mem_univ 1
    exact h1ne0 ((hann_eq 1).mp h1)

end ErratumConmap

/-! ### 5. Non-Vacuity Witness on a Noncommutative Noetherian Monoid with Quasi-Sober `Prim` -/

section NonVacuityWitness

/-- Non-degenerate noncommutative Noetherian monoid with zero:
$W = \mathrm{WithZero}(\mathrm{Multiplicative}\,\mathbb{N} \times S_3)$. -/
abbrev WitnessMonoid : Type := WithZero (Multiplicative ℕ × Equiv.Perm (Fin 3))

/-- The zero two-sided ideal $\{0\}$ of `WitnessMonoid`. -/
def witnessZeroIdeal : Semigroup.TwoSidedIdeal WitnessMonoid where
  carrier := {0}
  mul_mem' {a b} ha _ := by rw [Set.mem_singleton_iff] at ha ⊢; rw [ha, zero_mul]
  mul_left_mem' s {x} hx := by rw [Set.mem_singleton_iff] at hx ⊢; rw [hx, mul_zero]
  mul_right_mem' {x} s hx := by rw [Set.mem_singleton_iff] at hx ⊢; rw [hx, zero_mul]

/-- The two-sided ideal $I_n = \{0\} \cup \{((k, \sigma)) \mid k \ge n\}$ of `WitnessMonoid`. -/
def witnessPowerIdeal (n : ℕ) : Semigroup.TwoSidedIdeal WitnessMonoid where
  carrier := {x : WitnessMonoid | WithZero.recZeroCoe True (fun p ↦ n ≤ Multiplicative.toAdd p.1) x}
  mul_mem' {a b} ha _ := by
    cases a using WithZero.recZeroCoe with
    | zero =>
      rw [zero_mul]
      trivial
    | coe p =>
      cases b using WithZero.recZeroCoe with
      | zero =>
        rw [mul_zero]
        trivial
      | coe q =>
        change n ≤ Multiplicative.toAdd (p.1 * q.1)
        rw [toAdd_mul]
        exact le_trans ha (Nat.le_add_right _ _)
  mul_left_mem' s {x} hx := by
    cases s using WithZero.recZeroCoe with
    | zero =>
      rw [zero_mul]
      trivial
    | coe p =>
      cases x using WithZero.recZeroCoe with
      | zero =>
        rw [mul_zero]
        trivial
      | coe q =>
        change n ≤ Multiplicative.toAdd (p.1 * q.1)
        rw [toAdd_mul]
        exact le_trans hx (Nat.le_add_left _ _)
  mul_right_mem' {x} s hx := by
    cases x using WithZero.recZeroCoe with
    | zero =>
      rw [zero_mul]
      trivial
    | coe p =>
      cases s using WithZero.recZeroCoe with
      | zero =>
        rw [mul_zero]
        trivial
      | coe q =>
        change n ≤ Multiplicative.toAdd (p.1 * q.1)
        rw [toAdd_mul]
        exact le_trans hx (Nat.le_add_right _ _)

private theorem mem_witnessPowerIdeal_zero (n : ℕ) :
    (0 : WitnessMonoid) ∈ witnessPowerIdeal n := trivial

private theorem mem_witnessPowerIdeal_coe {n : ℕ} {p : Multiplicative ℕ × Equiv.Perm (Fin 3)} :
    (p : WitnessMonoid) ∈ witnessPowerIdeal n ↔ n ≤ Multiplicative.toAdd p.1 := Iff.rfl

private theorem witness_ideal_classify (I : Semigroup.TwoSidedIdeal WitnessMonoid)
    (hIne : (I : Set WitnessMonoid).Nonempty) :
    I = witnessZeroIdeal ∨ ∃ n : ℕ, I = witnessPowerIdeal n := by
  classical
  have h0I : (0 : WitnessMonoid) ∈ I := by
    obtain ⟨x, hx⟩ := hIne
    simpa only [zero_mul] using I.mul_left_mem 0 hx
  by_cases hex : ∃ k : ℕ, ∃ g : Equiv.Perm (Fin 3),
      ((Multiplicative.ofAdd k, g) : WitnessMonoid) ∈ I
  · right
    let n := Nat.find hex
    obtain ⟨g₀, hg₀⟩ := Nat.find_spec hex
    refine ⟨n, ?_⟩
    ext x
    cases x using WithZero.recZeroCoe with
    | zero => exact ⟨fun _ ↦ mem_witnessPowerIdeal_zero n, fun _ ↦ h0I⟩
    | coe p =>
      rw [mem_witnessPowerIdeal_coe]
      constructor
      · intro hpI
        exact Nat.find_min' hex ⟨p.2, by simpa only [ofAdd_toAdd] using hpI⟩
      · intro hle
        let d : ℕ := Multiplicative.toAdd p.1 - n
        have hmul : ((Multiplicative.ofAdd n, g₀) : WitnessMonoid) *
            ((Multiplicative.ofAdd d, g₀⁻¹ * p.2) : WitnessMonoid) = (p : WitnessMonoid) := by
          rw [← WithZero.coe_mul]
          apply congrArg (WithZero.coe : _ → WitnessMonoid)
          apply Prod.ext
          · change Multiplicative.ofAdd n * Multiplicative.ofAdd d = p.1
            rw [← ofAdd_add]
            have : n + d = Multiplicative.toAdd p.1 := by omega
            rw [this, ofAdd_toAdd]
          · simp
        exact hmul ▸ I.mul_right_mem hg₀ ((Multiplicative.ofAdd d, g₀⁻¹ * p.2) : WitnessMonoid)
  · left
    push Not at hex
    ext x
    cases x using WithZero.recZeroCoe with
    | zero => exact ⟨fun _ ↦ rfl, fun _ ↦ h0I⟩
    | coe p =>
      refine ⟨fun hpI ↦ False.elim (hex (Multiplicative.toAdd p.1) p.2
        (by simpa only [ofAdd_toAdd] using hpI)),
        fun h ↦ False.elim (WithZero.coe_ne_zero h)⟩

private theorem witnessZeroIdeal_isPrimitive : IsPrimitiveIdeal witnessZeroIdeal := by
  refine isPrimitiveIdeal_of_completelyPrime ⟨0, rfl⟩ ?_ ?_
  · intro huniv
    have h1 : (1 : WitnessMonoid) ∈ witnessZeroIdeal :=
      SetLike.mem_coe.mp (huniv.symm ▸ Set.mem_univ 1)
    exact one_ne_zero h1
  · intro a b hab
    exact mul_eq_zero.mp hab

private theorem witnessPowerIdeal_one_isPrimitive : IsPrimitiveIdeal (witnessPowerIdeal 1) := by
  refine isPrimitiveIdeal_of_completelyPrime ⟨0, mem_witnessPowerIdeal_zero 1⟩ ?_ ?_
  · intro huniv
    have h1 : ((Multiplicative.ofAdd 0, (1 : Equiv.Perm (Fin 3))) : WitnessMonoid) ∈
        witnessPowerIdeal 1 := SetLike.mem_coe.mp (huniv.symm ▸ Set.mem_univ _)
    rw [mem_witnessPowerIdeal_coe, toAdd_ofAdd] at h1
    omega
  · intro a b hab
    cases a using WithZero.recZeroCoe with
    | zero => exact Or.inl (mem_witnessPowerIdeal_zero 1)
    | coe p =>
      cases b using WithZero.recZeroCoe with
      | zero => exact Or.inr (mem_witnessPowerIdeal_zero 1)
      | coe q =>
        rw [← WithZero.coe_mul, mem_witnessPowerIdeal_coe] at hab
        change 1 ≤ Multiplicative.toAdd (p.1 * q.1) at hab
        rw [toAdd_mul] at hab
        rw [mem_witnessPowerIdeal_coe, mem_witnessPowerIdeal_coe]
        omega

/-- The projection homomorphism $\mathrm{WithZero}(\mathrm{Multiplicative}\,\mathbb{N} \times S_3)
\to \mathrm{WithZero}(S_3)$. -/
def witnessProj : WitnessMonoid →ₙ* WithZero (Equiv.Perm (Fin 3)) where
  toFun x := WithZero.recZeroCoe 0 (fun p ↦ (p.2 : WithZero (Equiv.Perm (Fin 3)))) x
  map_mul' a b := by
    cases a using WithZero.recZeroCoe with
    | zero => simp
    | coe p =>
      cases b using WithZero.recZeroCoe with
      | zero => simp
      | coe q => rfl

/-- The projection homomorphism `witnessProj` is surjective. -/
theorem witnessProj_surjective : Function.Surjective witnessProj := by
  intro y
  cases y using WithZero.recZeroCoe with
  | zero => exact ⟨0, rfl⟩
  | coe g => exact ⟨((Multiplicative.ofAdd 0, g) : WitnessMonoid), rfl⟩

private theorem witnessMonoid_isNoetherian : IsNoetherianSemigroup WitnessMonoid := by
  classical
  rw [isNoetherianSemigroup_iff_monotone_stabilizes]
  intro f
  by_cases hpow : ∃ k n : ℕ, f k = witnessPowerIdeal n
  · have hex : ∃ n : ℕ, ∃ k : ℕ, f k = witnessPowerIdeal n := by
      obtain ⟨k, n, hkn⟩ := hpow
      exact ⟨n, k, hkn⟩
    let n₀ := Nat.find hex
    obtain ⟨K, hK⟩ := Nat.find_spec hex
    refine ⟨K, fun m hm ↦ ?_⟩
    have hne : (f m : Set WitnessMonoid).Nonempty :=
      ⟨0, f.monotone hm (by rw [hK]; exact mem_witnessPowerIdeal_zero n₀)⟩
    rcases witness_ideal_classify (f m) hne with hzero | ⟨n, hn⟩
    · exfalso
      have hmem : ((Multiplicative.ofAdd n₀, (1 : Equiv.Perm (Fin 3))) : WitnessMonoid) ∈ f m :=
        f.monotone hm (by rw [hK, mem_witnessPowerIdeal_coe, toAdd_ofAdd])
      rw [hzero] at hmem
      exact WithZero.coe_ne_zero hmem
    · have hle1 : n₀ ≤ n := Nat.find_min' hex ⟨m, hn⟩
      have hle2 : n ≤ n₀ := by
        have hmem : ((Multiplicative.ofAdd n₀, (1 : Equiv.Perm (Fin 3))) : WitnessMonoid) ∈
            witnessPowerIdeal n := by
          rw [← hn]
          exact f.monotone hm (by rw [hK, mem_witnessPowerIdeal_coe, toAdd_ofAdd])
        rwa [mem_witnessPowerIdeal_coe, toAdd_ofAdd] at hmem
      rw [hn, hK, le_antisymm hle2 hle1]
  · push Not at hpow
    by_cases hzero : ∃ k : ℕ, f k = witnessZeroIdeal
    · obtain ⟨K, hK⟩ := hzero
      refine ⟨K, fun m hm ↦ ?_⟩
      have hne : (f m : Set WitnessMonoid).Nonempty :=
        ⟨0, f.monotone hm (by rw [hK]; rfl)⟩
      rcases witness_ideal_classify (f m) hne with hz | ⟨n, hn⟩
      · rw [hz, hK]
      · exact False.elim (hpow m n hn)
    · push Not at hzero
      refine ⟨0, fun m _ ↦ ?_⟩
      have hemp : ∀ k, (f k : Set WitnessMonoid) = ∅ := fun k ↦ by
        by_contra hne
        have hne' : (f k : Set WitnessMonoid).Nonempty := Set.nonempty_iff_ne_empty.mpr hne
        rcases witness_ideal_classify (f k) hne' with hz | ⟨n, hn⟩
        · exact hzero k hz
        · exact hpow k n hn
      exact SetLike.ext' (by rw [hemp m, hemp 0])

private theorem witnessMonoid_quasiSober : QuasiSober (Prim WitnessMonoid) := by
  refine Prim.quasiSober_of_prime_imp_primitive ⟨0, fun p ↦ ?_⟩ (fun q hq ↦ ?_)
  · obtain ⟨x, hx⟩ := p.nonempty
    simpa only [zero_mul] using p.asIdeal.mul_left_mem 0 hx
  · have hqne := (isPrimeIdeal_iff.mp hq).1
    have hqnu := (isPrimeIdeal_iff.mp hq).2.1
    rcases witness_ideal_classify q hqne with rfl | ⟨n, rfl⟩
    · exact witnessZeroIdeal_isPrimitive
    · match n with
      | 0 =>
        exfalso
        apply hqnu
        ext x
        simp only [SetLike.mem_coe, Set.mem_univ, iff_true]
        cases x using WithZero.recZeroCoe with
        | zero => exact mem_witnessPowerIdeal_zero 0
        | coe p =>
          rw [mem_witnessPowerIdeal_coe]
          exact Nat.zero_le _
      | 1 => exact witnessPowerIdeal_one_isPrimitive
      | n + 2 =>
        exfalso
        let a : WitnessMonoid := ((Multiplicative.ofAdd (n + 1), (1 : Equiv.Perm (Fin 3))) : _)
        have hmul : ∀ s : WitnessMonoid, a * s * a ∈ witnessPowerIdeal (n + 2) := by
          intro s
          cases s using WithZero.recZeroCoe with
          | zero =>
            rw [mul_zero, zero_mul]
            exact mem_witnessPowerIdeal_zero (n + 2)
          | coe p =>
            rw [← WithZero.coe_mul, ← WithZero.coe_mul, mem_witnessPowerIdeal_coe]
            change n + 2 ≤ Multiplicative.toAdd
              (Multiplicative.ofAdd (n + 1) * p.1 * Multiplicative.ofAdd (n + 1))
            rw [toAdd_mul, toAdd_mul, toAdd_ofAdd]
            omega
        rcases (isPrimeIdeal_iff_forall_mul_mul.mp hq).2.2 a a hmul with ha | ha <;>
          · rw [mem_witnessPowerIdeal_coe, toAdd_ofAdd] at ha
            omega

/-- Joint non-vacuity witness: `WitnessMonoid` is a noncommutative Noetherian monoid whose
structure space `Prim WitnessMonoid` is compact, $T_0$, Noetherian, quasi-sober, and contains at
least two distinct primitive ideals, together with a continuous pullback along the surjective
homomorphism `witnessProj`. -/
theorem witnessMonoid_nonvacuity :
    (∃ a b : WitnessMonoid, a * b ≠ b * a) ∧
    IsNoetherianSemigroup WitnessMonoid ∧
    QuasiSober (Prim WitnessMonoid) ∧
    NoetherianSpace (Prim WitnessMonoid) ∧
    CompactSpace (Prim WitnessMonoid) ∧
    T0Space (Prim WitnessMonoid) ∧
    (∃ p q : Prim WitnessMonoid, p ≠ q) ∧
    Continuous (Prim.comap witnessProj witnessProj_surjective) := by
  refine ⟨?_, witnessMonoid_isNoetherian, witnessMonoid_quasiSober,
    Prim.noetherianSpace_of_noetherian witnessMonoid_isNoetherian,
    inferInstance, inferInstance, ?_, Prim.continuous_comap witnessProj witnessProj_surjective⟩
  · refine ⟨((Multiplicative.ofAdd 0, Equiv.swap (0 : Fin 3) 1) : WitnessMonoid),
      ((Multiplicative.ofAdd 0, Equiv.swap (1 : Fin 3) 2) : WitnessMonoid), ?_⟩
    intro h
    have h' := congrArg Prod.snd (WithZero.coe_inj.mp h)
    exact (by decide : Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 ≠
      Equiv.swap 1 2 * Equiv.swap 0 1) h'
  · refine ⟨⟨witnessZeroIdeal, witnessZeroIdeal_isPrimitive⟩,
      ⟨witnessPowerIdeal 1, witnessPowerIdeal_one_isPrimitive⟩, ?_⟩
    intro h
    have hmem : ((Multiplicative.ofAdd 1, (1 : Equiv.Perm (Fin 3))) : WitnessMonoid) ∈
        witnessPowerIdeal 1 := by
      rw [mem_witnessPowerIdeal_coe, toAdd_ofAdd]
    have h0 : ((Multiplicative.ofAdd 1, (1 : Equiv.Perm (Fin 3))) : WitnessMonoid) ∈
        witnessZeroIdeal := by
      have hid : witnessZeroIdeal = witnessPowerIdeal 1 := congrArg Prim.asIdeal h
      exact hid.symm ▸ hmem
    exact WithZero.coe_ne_zero h0

end NonVacuityWitness

end Papers.arxiv_2209_12507
