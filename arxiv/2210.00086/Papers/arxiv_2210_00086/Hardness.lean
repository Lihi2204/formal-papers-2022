module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard Mandel, Alexander Ushakov, "The
   Diophantine problem for systems of algebraic equations with exponents", arXiv:2210.00086,
   https://arxiv.org/abs/2210.00086, DOI: https://doi.org/10.1016/j.jalgebra.2023.08.025.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_00086.Defs
public import PaperLib.Computability.Complexity.CookLevin.Reduction
public import PaperLib.NumberTheory.Cyclotomic.Evaluation

import PaperLib.Computability.Complexity.BinaryArith.PolyTime
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# Complexity Lower Bounds for a Single Equation: Root-of-Unity Bases (`arXiv:2210.00086`, §2.1)

This module formalizes Section 2.1 of Mandel–Ushakov (`arXiv:2210.00086v2`), establishing
$\mathrm{NP}$-completeness of the fixed-base single-equation Diophantine problem when the base
$\alpha \in \overline{\mathbb{Q}}^\times \setminus \{1\}$ is a root of unity, as well as
$\mathrm{NP}$-hardness of the uniform system problem `uniformExpSystemLanguage` (via $\alpha = -1$;
see `Papers.arxiv_2210_00086.HardnessNonROU` for non-root-of-unity bases in §2.2):

1. **Bounded-exponent certificates (`Corollary 2.2`)**:
   - `orderOf_le_two_mul_natDegree_sq`: $1 \le \mathrm{ord}(\alpha) \le 2 \deg(\alpha)^2$.
   - `exists_bounded_solution_of_isOfFinOrder`: bounded exponent certificates
     $0 \le x_j < \mathrm{ord}(\alpha)$.
2. **Reduction from positive binary `Partition` (`Proposition 2.1`)**:
   - `rouPartitionToExpEq` and `rouPartitionToExpEq_hasSolution_iff`: equivalence between
     $Q \in \mathrm{posPartitionLanguage}$ and solvability of $\sum q_j \alpha^{x_j} = L + L\alpha$
     via signed complex projection onto $1 + \alpha$.
   - `rouPartitionToRawInput`, `computableInPolyTime_rouPartitionToRawInput`,
     `polyTimeManyOneReducible_posPartition_fixedBaseSingleEq`, and
     `fixedBaseSingleEqLanguage_isNPHard_of_isOfFinOrder`.
3. **Uniform system $\mathrm{NP}$-hardness**:
   - `polyTimeManyOneReducible_posPartition_uniformExpSystem` and
     `uniformExpSystemLanguage_isNPHard`.
-/

public section

namespace Papers.arxiv_2210_00086

open Polynomial Computability

/-! ### Encoding Uniqueness and Unsolvable Fallback Equation -/

private lemma rat_eq_of_num_den_eq {q₁ q₂ : ℚ} (hn : q₁.num = q₂.num)
    (hd : (q₁.den : ℤ) = (q₂.den : ℤ)) : q₁ = q₂ := by
  rw [← Rat.num_div_den q₁, ← Rat.num_div_den q₂, hn]
  have hd' : q₁.den = q₂.den := Int.ofNat.inj hd
  rw [hd']

private lemma list_map_finRange_eq_iff {α : Type*} {n : ℕ} {f g : Fin n → α} :
    (List.finRange n).map f = (List.finRange n).map g ↔ ∀ i : Fin n, f i = g i := by
  refine ⟨fun h i ↦ ?_, fun h ↦ List.map_congr_left fun i _ ↦ h i⟩
  have hi := congrArg (fun l : List α ↦ l[i.1]?) h
  have hil : i.1 < ((List.finRange n).map f).length := by simp
  have hir : i.1 < ((List.finRange n).map g).length := by simp
  rw [List.getElem?_eq_getElem hil, List.getElem?_eq_getElem hir] at hi
  simpa using hi

/-- Two single equations with identical bases and identical `toRawInput` coordinate encodings are
equisolvable. -/
theorem encodes_hasSolution_iff_of_base_eq {k₀ k : ℕ} {E₀ : ExpEquation k₀}
    {E : ExpEquation k} (hbase : E.base 0 = E₀.base 0) (henc : E₀.toRawInput.Encodes E) :
    E.HasSolution ↔ E₀.HasSolution := by
  obtain ⟨_, hk, _, hlhs, hrhs⟩ := henc
  have hk_eq : k₀ = k := hk
  subst hk_eq
  have hd_eq : (minpoly ℚ (E₀.base 0)).natDegree = (minpoly ℚ (E.base 0)).natDegree := by
    rw [hbase]
  have hl0' := (E₀.toRawInput_encodes).2.2.2.1.symm.trans hlhs
  have hl0 : (List.finRange k₀).map (fun j ↦
      (List.finRange (minpoly ℚ (E₀.base 0)).natDegree).map fun h ↦
        ((E₀.lhsCoord 0 j h).num, ((E₀.lhsCoord 0 j h).den : ℤ))) =
      (List.finRange k₀).map (fun j ↦
        (List.finRange (minpoly ℚ (E.base 0)).natDegree).map fun h ↦
          ((E.lhsCoord 0 j h).num, ((E.lhsCoord 0 j h).den : ℤ))) := by
    have hhead := congrArg (fun l : List (List (List (ℤ × ℤ))) ↦ l.headD []) hl0'
    simpa [List.finRange_succ, List.finRange_zero] using hhead
  have hr0' := (E₀.toRawInput_encodes).2.2.2.2.symm.trans hrhs
  have hr0 : (List.finRange (minpoly ℚ (E₀.base 0)).natDegree).map (fun h ↦
      ((E₀.rhsCoord 0 h).num, ((E₀.rhsCoord 0 h).den : ℤ))) =
      (List.finRange (minpoly ℚ (E.base 0)).natDegree).map (fun h ↦
        ((E.rhsCoord 0 h).num, ((E.rhsCoord 0 h).den : ℤ))) := by
    have hhead := congrArg (fun l : List (List (ℤ × ℤ)) ↦ l.headD []) hr0'
    simpa [List.finRange_succ, List.finRange_zero] using hhead
  have hl_coeff : ∀ j : Fin k₀, E.lhsCoeff 0 j = E₀.lhsCoeff 0 j := by
    intro j
    have hj := (list_map_finRange_eq_iff.mp hl0) j
    rw [ExpSystem.lhsCoeff_def, ExpSystem.lhsCoeff_def]
    refine Finset.sum_bij (fun h _ ↦ Fin.cast hd_eq.symm h) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun b _ ↦ ⟨Fin.cast hd_eq b, Finset.mem_univ _, by ext; simp⟩) fun h _ ↦ ?_
    have hh := congrArg (fun l : List (ℤ × ℤ) ↦ l[h.1]?) hj
    have hl1 : h.1 < ((List.finRange (minpoly ℚ (E₀.base 0)).natDegree).map fun h ↦
        ((E₀.lhsCoord 0 j h).num, ((E₀.lhsCoord 0 j h).den : ℤ))).length := by
      simp [hd_eq]
    have hl2 : h.1 < ((List.finRange (minpoly ℚ (E.base 0)).natDegree).map fun h ↦
        ((E.lhsCoord 0 j h).num, ((E.lhsCoord 0 j h).den : ℤ))).length := by
      simp
    rw [List.getElem?_eq_getElem hl1, List.getElem?_eq_getElem hl2] at hh
    simp only [List.getElem_map, List.getElem_finRange, Option.some.injEq, Prod.mk.injEq] at hh
    have hq : E₀.lhsCoord 0 j (Fin.cast hd_eq.symm h) = E.lhsCoord 0 j h :=
      rat_eq_of_num_den_eq hh.1 hh.2
    have hpow : E.base 0 ^ (h : ℕ) = E₀.base 0 ^ ((Fin.cast hd_eq.symm h : Fin _) : ℕ) := by
      simp [hbase]
    rw [hq, hpow]
  have hr_coeff : E.rhsCoeff 0 = E₀.rhsCoeff 0 := by
    rw [ExpSystem.rhsCoeff_def, ExpSystem.rhsCoeff_def]
    refine Finset.sum_bij (fun h _ ↦ Fin.cast hd_eq.symm h) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun b _ ↦ ⟨Fin.cast hd_eq b, Finset.mem_univ _, by ext; simp⟩) fun h _ ↦ ?_
    have hh := congrArg (fun l : List (ℤ × ℤ) ↦ l[h.1]?) hr0
    have hl1 : h.1 < ((List.finRange (minpoly ℚ (E₀.base 0)).natDegree).map fun h ↦
        ((E₀.rhsCoord 0 h).num, ((E₀.rhsCoord 0 h).den : ℤ))).length := by
      simp [hd_eq]
    have hl2 : h.1 < ((List.finRange (minpoly ℚ (E.base 0)).natDegree).map fun h ↦
        ((E.rhsCoord 0 h).num, ((E.rhsCoord 0 h).den : ℤ))).length := by
      simp
    rw [List.getElem?_eq_getElem hl1, List.getElem?_eq_getElem hl2] at hh
    simp only [List.getElem_map, List.getElem_finRange, Option.some.injEq, Prod.mk.injEq] at hh
    have hq : E₀.rhsCoord 0 (Fin.cast hd_eq.symm h) = E.rhsCoord 0 h :=
      rat_eq_of_num_den_eq hh.1 hh.2
    have hpow : E.base 0 ^ (h : ℕ) = E₀.base 0 ^ ((Fin.cast hd_eq.symm h : Fin _) : ℕ) := by
      simp [hbase]
    rw [hq, hpow]
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨x, fun i ↦ ?_⟩, fun ⟨x, hx⟩ ↦ ⟨x, fun i ↦ ?_⟩⟩
  · rw [Subsingleton.elim i 0]
    have hx0 := hx 0
    simpa [hl_coeff, hr_coeff, hbase] using hx0
  · rw [Subsingleton.elim i 0]
    have hx0 := hx 0
    simpa [hl_coeff, hr_coeff, hbase] using hx0

/-- Membership of `encodeRawExpSystem E₀.toRawInput` in `fixedBaseSingleEqLanguage α` is equivalent
to `E₀.HasSolution` whenever `E₀.base 0 = α`. -/
theorem encodeRawExpSystem_toRawInput_mem_fixedBase_iff {k₀ : ℕ} {α : AlgebraicClosure ℚ}
    {E₀ : ExpEquation k₀} (hbase₀ : E₀.base 0 = α) :
    encodeRawExpSystem E₀.toRawInput ∈ fixedBaseSingleEqLanguage α ↔ E₀.HasSolution := by
  refine ⟨?_, fun hsol ↦ ⟨k₀, E₀, E₀.toRawInput, hbase₀, E₀.toRawInput_encodes, rfl, hsol⟩⟩
  rintro ⟨k, E, inp, hbase, henc, heq, hsol⟩
  have hinp : inp = E₀.toRawInput := encodeRawExpSystem_injective heq
  subst hinp
  exact (encodes_hasSolution_iff_of_base_eq (hbase.trans hbase₀.symm) henc).mp hsol

private lemma poly_eq_of_range_coeff_eq {P Q : ℤ[X]}
    (h : (List.range (P.natDegree + 1)).map P.coeff =
      (List.range (Q.natDegree + 1)).map Q.coeff) : P = Q := by
  have hdeg : P.natDegree = Q.natDegree := by
    have hlen := congrArg List.length h
    simp only [List.length_map, List.length_range] at hlen
    omega
  ext i
  by_cases hi : i < P.natDegree + 1
  · have hc := congrArg (fun l : List ℤ ↦ l[i]?) h
    have hiQ : i < Q.natDegree + 1 := hdeg ▸ hi
    simpa [List.getElem?_map, List.getElem?_range, hi, hiQ] using hc
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]

private lemma encodeRawExpSystem_toRawInput_neg_one_mem_uniform_iff {k₀ : ℕ}
    {E₀ : ExpEquation k₀} (hbase₀ : E₀.base 0 = -1) :
    encodeRawExpSystem E₀.toRawInput ∈ uniformExpSystemLanguage ↔ E₀.HasSolution := by
  refine ⟨?_, fun hsol ↦ ⟨1, k₀, E₀, E₀.toRawInput, E₀.toRawInput_encodes, rfl, hsol⟩⟩
  rintro ⟨s, k, E, inp, henc, heq, hsol⟩
  have hinp : inp = E₀.toRawInput := encodeRawExpSystem_injective heq
  subst hinp
  obtain ⟨hs, hk, hbase_poly, hlhs, hrhs⟩ := henc
  have hs1 : 1 = s := hs
  subst hs1
  have hpoly_list' := (E₀.toRawInput_encodes).2.2.1.symm.trans hbase_poly
  have hpoly_list : (List.range ((TauCeti.primitiveMinpoly (E₀.base 0)).natDegree + 1)).map
      (TauCeti.primitiveMinpoly (E₀.base 0)).coeff =
      (List.range ((TauCeti.primitiveMinpoly (E.base 0)).natDegree + 1)).map
        (TauCeti.primitiveMinpoly (E.base 0)).coeff := by
    have hhead := congrArg (fun l : List (List ℤ) ↦ l.headD []) hpoly_list'
    simpa [List.finRange_succ, List.finRange_zero] using hhead
  have hprim_eq : TauCeti.primitiveMinpoly (E₀.base 0) = TauCeti.primitiveMinpoly (E.base 0) :=
    poly_eq_of_range_coeff_eq hpoly_list
  have haeval :
      aeval (E.base 0) (TauCeti.primitiveMinpoly ((-1 : ℚ) : AlgebraicClosure ℚ)) = 0 := by
    have h1 : ((-1 : ℚ) : AlgebraicClosure ℚ) = E₀.base 0 := by simp [hbase₀]
    rw [h1, hprim_eq]
    exact TauCeti.aeval_primitiveMinpoly (Algebra.IsAlgebraic.isAlgebraic (E.base 0))
  rw [TauCeti.primitiveMinpoly_ratCast (-1 : ℚ)] at haeval
  have hbase_E : E.base 0 = -1 := by
    have h0 : (1 : AlgebraicClosure ℚ) * E.base 0 - (-1 : AlgebraicClosure ℚ) = 0 := by
      simpa [Rat.den_neg_eq_den, Rat.num_neg_eq_neg_num] using haeval
    linear_combination h0
  exact (encodes_hasSolution_iff_of_base_eq (hbase_E.trans hbase₀.symm)
    ⟨hs, hk, hbase_poly, hlhs, hrhs⟩).mp hsol

/-- Explicit `toIntList` expansion of `E.toRawInput` for any single equation `E : ExpEquation k`. -/
theorem toRawInput_toIntList_singleEq {k : ℕ} (E : ExpEquation k) :
    E.toRawInput.toIntList =
      [(1 : ℤ), (k : ℤ), 1, ((TauCeti.primitiveMinpoly (E.base 0)).natDegree + 1 : ℤ)] ++
        ((List.range ((TauCeti.primitiveMinpoly (E.base 0)).natDegree + 1)).map
          (TauCeti.primitiveMinpoly (E.base 0)).coeff) ++
        [(1 : ℤ), (k : ℤ)] ++
        ((List.finRange k).flatMap fun j ↦
          ((minpoly ℚ (E.base 0)).natDegree : ℤ) ::
            ((List.finRange (minpoly ℚ (E.base 0)).natDegree).flatMap fun h ↦
              [(E.lhsCoord 0 j h).num, ((E.lhsCoord 0 j h).den : ℤ)])) ++
        [(1 : ℤ), ((minpoly ℚ (E.base 0)).natDegree : ℤ)] ++
        ((List.finRange (minpoly ℚ (E.base 0)).natDegree).flatMap fun h ↦
          [(E.rhsCoord 0 h).num, ((E.rhsCoord 0 h).den : ℤ)]) := by
  change [(1 : ℤ), (k : ℤ),
      (([(List.range ((TauCeti.primitiveMinpoly (E.base 0)).natDegree + 1)).map
        (TauCeti.primitiveMinpoly (E.base 0)).coeff]).length : ℤ)] ++
      ([(List.range ((TauCeti.primitiveMinpoly (E.base 0)).natDegree + 1)).map
        (TauCeti.primitiveMinpoly (E.base 0)).coeff]).flatMap (fun cs ↦ (cs.length : ℤ) :: cs) ++
      [(([((List.finRange k).map fun j ↦ (List.finRange (minpoly ℚ (E.base 0)).natDegree).map
        fun h ↦ ((E.lhsCoord 0 j h).num, ((E.lhsCoord 0 j h).den : ℤ)))]).length : ℤ)] ++
      ([((List.finRange k).map fun j ↦ (List.finRange (minpoly ℚ (E.base 0)).natDegree).map
        fun h ↦ ((E.lhsCoord 0 j h).num, ((E.lhsCoord 0 j h).den : ℤ)))]).flatMap
          (fun row ↦ (row.length : ℤ) :: row.flatMap fun vec ↦
            (vec.length : ℤ) :: vec.flatMap fun p ↦ [p.1, p.2]) ++
      [(([((List.finRange (minpoly ℚ (E.base 0)).natDegree).map fun h ↦
        ((E.rhsCoord 0 h).num, ((E.rhsCoord 0 h).den : ℤ)))]).length : ℤ)] ++
      ([((List.finRange (minpoly ℚ (E.base 0)).natDegree).map fun h ↦
        ((E.rhsCoord 0 h).num, ((E.rhsCoord 0 h).den : ℤ)))]).flatMap
          (fun vec ↦ (vec.length : ℤ) :: vec.flatMap fun p ↦ [p.1, p.2]) = _
  simp only [List.length_cons, List.length_nil, Nat.zero_add, List.length_map,
    List.length_finRange, List.length_range, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.flatMap_map, List.cons_append, List.nil_append, List.append_assoc]
  rfl

/-- Canonical `0`-variable unsolvable equation `0 = 1` over a base `α ∈ ℚ̄ \ {0, 1}`. -/
noncomputable def unsolvableExpEq (α : AlgebraicClosure ℚ) (hα0 : α ≠ 0)
    (hα1 : α ≠ 1) : ExpEquation 0 where
  base _ := α
  base_ne_zero _ := hα0
  base_ne_one _ := hα1
  lhsCoord _ j := Fin.elim0 j
  rhsCoord _ h := if (h : ℕ) = 0 then 1 else 0

@[simp]
theorem unsolvableExpEq_base (α : AlgebraicClosure ℚ) (hα0 : α ≠ 0) (hα1 : α ≠ 1) (i : Fin 1) :
    (unsolvableExpEq α hα0 hα1).base i = α := by rfl

/-- `unsolvableExpEq` has no integer solutions. -/
theorem unsolvableExpEq_not_hasSolution {α : AlgebraicClosure ℚ} (hα0 : α ≠ 0)
    (hα1 : α ≠ 1) : ¬(unsolvableExpEq α hα0 hα1).HasSolution := by
  rintro ⟨x, hx⟩
  have hx0 := hx 0
  have hd : 1 ≤ (minpoly ℚ α).natDegree :=
    minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral α)
  have hrhs : (unsolvableExpEq α hα0 hα1).rhsCoeff 0 = 1 := by
    rw [ExpSystem.rhsCoeff_def]
    refine (Finset.sum_eq_single ⟨0, hd⟩ ?_ ?_).trans ?_
    · intro b _ hb
      have hb0 : (b : ℕ) ≠ 0 := fun h ↦ hb (Fin.ext h)
      simp [unsolvableExpEq, hb0]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · simp [unsolvableExpEq]
  rw [hrhs] at hx0
  simp at hx0

/-! ### Polynomial-Time Combinator Shorthands -/

section PolyTimeHelpers
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}

private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb
private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb
private lemma pconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b
private lemma padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary
private lemma pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary
private lemma psub {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary
private lemma pdiv {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary
private lemma pmod {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x % g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mod_unary
private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary
private lemma ple {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary
private lemma plt {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary
private lemma papp {f g : α → List Bool} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea id g) :
    ComputableInPolyTime ea id (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_append
private lemma pcons {b : α → Bool} {f : α → List Bool} (hb : ComputableInPolyTime ea encodeBool b)
    (hf : ComputableInPolyTime ea id f) :
    ComputableInPolyTime ea id (fun x ↦ b x :: f x) :=
  (hb.prodMk hf).comp computableInPolyTime_list_cons
private lemma pgetD {f : α → List Bool} {g : α → ℕ} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD
private lemma plen {f : α → List Bool} (hf : ComputableInPolyTime ea id f) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ (f x).length) :=
  hf.comp (computableInPolyTime_length (id : List Bool → List Bool))
private lemma prepl {n : α → ℕ} {b : α → Bool} (hn : ComputableInPolyTime ea unaryUnit n)
    (hb : ComputableInPolyTime ea encodeBool b) :
    ComputableInPolyTime ea id (fun x ↦ List.replicate (n x) (b x)) :=
  (hn.prodMk hb).comp computableInPolyTime_list_replicate
private lemma to_raw {f : α → β} (hf : ComputableInPolyTime ea eb f) :
    ComputableInPolyTime ea (id : List βΓ → List βΓ) (fun x ↦ eb (f x)) := by
  rcases computableInPolyTime_iff.mp hf with ⟨M⟩
  exact computableInPolyTime_iff.mpr ⟨{ M with outputsFun := fun a ↦ M.outputsFun a }⟩
private lemma of_raw {f : α → β}
    (hf : ComputableInPolyTime ea (id : List βΓ → List βΓ) (fun x ↦ eb (f x))) :
    ComputableInPolyTime ea eb f := by
  rcases computableInPolyTime_iff.mp hf with ⟨M⟩
  exact computableInPolyTime_iff.mpr ⟨{ M with outputsFun := fun a ↦ M.outputsFun a }⟩
private lemma encodeBinaryIntList_append_eq (a b : List ℤ) :
    encodeBinaryIntList (a ++ b) = encodeBinaryIntList a ++ encodeBinaryIntList b := by
  simp [encodeBinaryIntList_def]
private lemma pIntSingleton {f : α → ℤ} [Finite αΓ]
    (hf : ComputableInPolyTime ea encodeBinaryInt f) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ encodeBinaryIntList [f x]) := by
  have hcons := ((to_raw hf).prodMk
    (pconst (eb := encodeFramedBoolLists) ([] : List (List Bool)))).comp
      (to_raw computableInPolyTime_framedBoolLists_cons)
  exact hcons.of_eq fun x ↦ by simp [encodeBinaryIntList_def]

end PolyTimeHelpers

/-! ### Section 2.1: Root-of-Unity Base (`α ∈ 𝒰 \ {1}`, `main.tex:317–373`) -/

/-- For any root of unity `α ∈ AlgebraicClosure ℚ`, its multiplicative order `n = orderOf α`
satisfies `1 ≤ n` and `n ≤ 2 * (minpoly ℚ α).natDegree ^ 2` (`Corollary 2.2` / `pr:ROU`). -/
theorem orderOf_le_two_mul_natDegree_sq {α : AlgebraicClosure ℚ} (hROU : IsOfFinOrder α) :
    1 ≤ orderOf α ∧ orderOf α ≤ 2 * (minpoly ℚ α).natDegree ^ 2 := by
  have hn : 0 < orderOf α := orderOf_pos_iff.mpr hROU
  have hprim : IsPrimitiveRoot α (orderOf α) := IsPrimitiveRoot.orderOf α
  have hmin : cyclotomic (orderOf α) ℚ = minpoly ℚ α := cyclotomic_eq_minpoly_rat hprim hn
  have hdeg : (minpoly ℚ α).natDegree = (orderOf α).totient := by
    rw [← hmin, natDegree_cyclotomic]
  exact ⟨hn, hdeg ▸ Nat.le_two_mul_totient_sq (orderOf α)⟩

/-- **Bounded-exponent certificate for root-of-unity bases** (`Corollary 2.2`, `main.tex:370–372`):
an equation `E : ExpEquation k` whose base `α = E.base 0` is a root of unity has an integer
solution if and only if it has a solution `x` satisfying `0 ≤ x j < orderOf α` for all `j`. -/
theorem exists_bounded_solution_of_isOfFinOrder {k : ℕ} {E : ExpEquation k}
    (hROU : IsOfFinOrder (E.base 0)) :
    E.HasSolution ↔
      ∃ x : Fin k → ℤ, E.IsSolution x ∧ ∀ j : Fin k, 0 ≤ x j ∧ x j < (orderOf (E.base 0) : ℤ) := by
  refine ⟨?_, fun ⟨x, hx, _⟩ ↦ ⟨x, hx⟩⟩
  rintro ⟨x, hx⟩
  set n : ℕ := orderOf (E.base 0)
  have hn_pos : (0 : ℤ) < (n : ℤ) := by exact_mod_cast orderOf_pos_iff.mpr hROU
  refine ⟨fun j ↦ x j % (n : ℤ), fun i ↦ ?_, fun j ↦
    ⟨Int.emod_nonneg _ hn_pos.ne', Int.emod_lt_of_pos _ hn_pos⟩⟩
  rw [Subsingleton.elim i 0]
  rw [← hx 0]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  have hdiv : x j = (n : ℤ) * (x j / (n : ℤ)) + x j % (n : ℤ) :=
    (Int.mul_ediv_add_emod (x j) (n : ℤ)).symm
  have hpow1 : (E.base 0) ^ (n : ℤ) = 1 := by
    rw [zpow_natCast, pow_orderOf_eq_one]
  conv_rhs => rw [hdiv]
  rw [zpow_add₀ (E.base_ne_zero 0), zpow_mul, hpow1, one_zpow, one_mul]

private lemma two_le_natDegree_of_isOfFinOrder_of_ne {α : AlgebraicClosure ℚ}
    (hROU : IsOfFinOrder α) (hα1 : α ≠ 1) (hαm1 : α ≠ -1) :
    2 ≤ (minpoly ℚ α).natDegree := by
  have hn : 0 < orderOf α := orderOf_pos_iff.mpr hROU
  have hprim : IsPrimitiveRoot α (orderOf α) := IsPrimitiveRoot.orderOf α
  have hmin : cyclotomic (orderOf α) ℚ = minpoly ℚ α := cyclotomic_eq_minpoly_rat hprim hn
  rw [← hmin, natDegree_cyclotomic]
  have hn1 : orderOf α ≠ 1 := fun h ↦ hα1 (orderOf_eq_one_iff.mp h)
  have hn2 : orderOf α ≠ 2 := fun h ↦ by
    have hsq : α ^ 2 = 1 := h ▸ pow_orderOf_eq_one α
    rcases sq_eq_one_iff.mp hsq with rfl | rfl
    · exact hα1 rfl
    · exact hαm1 rfl
  have hn3 : 2 < orderOf α := by omega
  have htot_pos : 0 < (orderOf α).totient := Nat.totient_pos.mpr hn
  obtain ⟨m, hm⟩ := Nat.totient_even hn3
  omega

/-- The single exponential equation `E_Q : ExpEquation Q.length` (`eq:root-unity`, `main.tex:330`)
associated to a list `Q = [q_1, …, q_k]` of natural numbers and base `α ∈ ℚ̄ \ {0, 1}`,
representing `∑_{j=0}^{k-1} q_j α^{x_j} = L + L α` where `L = ⌊(∑ q_j) / 2⌋`. -/
noncomputable def rouPartitionToExpEq (α : AlgebraicClosure ℚ) (hα0 : α ≠ 0) (hα1 : α ≠ 1)
    (Q : List ℕ) : ExpEquation Q.length where
  base _ := α
  base_ne_zero _ := hα0
  base_ne_one _ := hα1
  lhsCoord _ j h := if (h : ℕ) = 0 then (Q[j] : ℚ) else 0
  rhsCoord _ h :=
    if (minpoly ℚ α).natDegree = 1 then
      if (h : ℕ) = 0 then ((Q.sum / 2 : ℕ) : ℚ) * (1 - (minpoly ℚ α).coeff 0) else 0
    else
      if (h : ℕ) = 0 ∨ (h : ℕ) = 1 then ((Q.sum / 2 : ℕ) : ℚ) else 0

@[simp]
theorem rouPartitionToExpEq_lhsCoeff {α : AlgebraicClosure ℚ} (hα0 : α ≠ 0) (hα1 : α ≠ 1)
    (Q : List ℕ) (j : Fin Q.length) :
    (rouPartitionToExpEq α hα0 hα1 Q).lhsCoeff 0 j = (Q[j] : AlgebraicClosure ℚ) := by
  have hd : 1 ≤ (minpoly ℚ α).natDegree :=
    minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral α)
  rw [ExpSystem.lhsCoeff_def]
  refine (Finset.sum_eq_single ⟨0, hd⟩ ?_ ?_).trans ?_
  · intro b _ hb
    have hb0 : (b : ℕ) ≠ 0 := fun h ↦ hb (Fin.ext h)
    simp [rouPartitionToExpEq, hb0]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · simp [rouPartitionToExpEq]

@[simp]
theorem rouPartitionToExpEq_rhsCoeff {α : AlgebraicClosure ℚ} (hα0 : α ≠ 0) (hα1 : α ≠ 1)
    (Q : List ℕ) :
    (rouPartitionToExpEq α hα0 hα1 Q).rhsCoeff 0 =
      ((Q.sum / 2 : ℕ) : AlgebraicClosure ℚ) + ((Q.sum / 2 : ℕ) : AlgebraicClosure ℚ) * α := by
  have hint : IsIntegral ℚ α := Algebra.IsIntegral.isIntegral α
  have hd : 1 ≤ (minpoly ℚ α).natDegree := minpoly.natDegree_pos hint
  rw [ExpSystem.rhsCoeff_def]
  by_cases hd1 : (minpoly ℚ α).natDegree = 1
  · have hpoly : minpoly ℚ α = X + C ((minpoly ℚ α).coeff 0) := by
      have heq := eq_X_add_C_of_degree_le_one (degree_le_of_natDegree_le hd1.le)
      rwa [show (minpoly ℚ α).coeff 1 = 1 by
        rw [← hd1]; exact (minpoly.monic hint).leadingCoeff, C_1, one_mul] at heq
    have hα_eq : α = -(((minpoly ℚ α).coeff 0 : ℚ) : AlgebraicClosure ℚ) := by
      have heval := minpoly.aeval ℚ α
      rw [hpoly, map_add, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one,
        Rat.smul_one_eq_cast] at heval
      exact eq_neg_of_add_eq_zero_left heval
    refine (Finset.sum_eq_single ⟨0, hd⟩ ?_ ?_).trans ?_
    · intro b _ hb
      have hb0 : (b : ℕ) ≠ 0 := fun h ↦ hb (Fin.ext h)
      simp [rouPartitionToExpEq, hd1, hb0]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · simp only [rouPartitionToExpEq, hd1, ↓reduceIte, pow_zero, mul_one]
      push_cast
      linear_combination -((Q.sum / 2 : ℕ) : AlgebraicClosure ℚ) * hα_eq
  · have hd2 : 2 ≤ (minpoly ℚ α).natDegree := by omega
    let h₀ : Fin (minpoly ℚ α).natDegree := ⟨0, by omega⟩
    let h₁ : Fin (minpoly ℚ α).natDegree := ⟨1, by omega⟩
    have hne : h₀ ≠ h₁ := fun h ↦ by injection h with h'; omega
    let f : Fin (minpoly ℚ α).natDegree → AlgebraicClosure ℚ := fun h ↦
      ((rouPartitionToExpEq α hα0 hα1 Q).rhsCoord 0 h : AlgebraicClosure ℚ) *
        (rouPartitionToExpEq α hα0 hα1 Q).base 0 ^ (h : ℕ)
    change ∑ h : Fin (minpoly ℚ α).natDegree, f h = _
    rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ h₀),
      ← Finset.add_sum_erase (Finset.univ.erase h₀) f
        (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ h₁⟩)]
    have hrest : ∑ x ∈ (Finset.univ.erase h₀).erase h₁, f x = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hx1 : x ≠ h₁ := (Finset.mem_erase.mp hx).1
      have hx0 : x ≠ h₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
      have hx0' : (x : ℕ) ≠ 0 := fun h ↦ hx0 (Fin.ext h)
      have hx1' : (x : ℕ) ≠ 1 := fun h ↦ hx1 (Fin.ext h)
      simp [f, rouPartitionToExpEq, hd1, hx0', hx1']
    rw [hrest, add_zero]
    simp [f, rouPartitionToExpEq, hd1, h₀, h₁]

private lemma cos_two_mul_sub_one_pi_div_le {n m : ℕ} (hn : 3 ≤ n) (hm : m < n) :
    Real.cos ((2 * (m : ℝ) - 1) * (Real.pi / (n : ℝ))) ≤ Real.cos (Real.pi / (n : ℝ)) ∧
      (Real.cos ((2 * (m : ℝ) - 1) * (Real.pi / (n : ℝ))) = Real.cos (Real.pi / (n : ℝ)) →
        m = 0 ∨ m = 1) := by
  set θ : ℝ := Real.pi / (n : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hθ_pos : 0 < θ := div_pos hpi_pos hn_pos
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hθ_le : θ ≤ Real.pi := by
    rw [div_le_iff₀ hn_pos]; nlinarith
  rcases (by omega : m = 0 ∨ m = 1 ∨ 2 ≤ m) with rfl | rfl | hm2
  · exact ⟨by simp [Real.cos_neg], fun _ ↦ Or.inl rfl⟩
  · exact ⟨by norm_num [Real.cos_neg], fun _ ↦ Or.inr rfl⟩
  · have hlt : Real.cos ((2 * (m : ℝ) - 1) * θ) < Real.cos θ := by
      have hm_hi : (m : ℝ) ≤ (n : ℝ) - 1 := by
        have : m + 1 ≤ n := hm
        have hc : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast this
        linarith
      have hm2' : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
      have harg_pos : 0 ≤ (2 * (m : ℝ) - 1) * θ :=
        mul_nonneg (by linarith) hθ_pos.le
      by_cases hle : (2 * (m : ℝ) - 1) * θ ≤ Real.pi
      · refine Real.strictAntiOn_cos ⟨hθ_pos.le, hθ_le⟩ ⟨harg_pos, hle⟩ ?_
        nlinarith
      · push Not at hle
        set φ' : ℝ := 2 * Real.pi - (2 * (m : ℝ) - 1) * θ
        have hφ_eq : Real.cos ((2 * (m : ℝ) - 1) * θ) = Real.cos φ' := by
          dsimp only [φ']
          rw [← Real.cos_neg (2 * Real.pi - _), neg_sub]
          rw [show (2 * (m : ℝ) - 1) * θ - 2 * Real.pi =
              ((2 * (m : ℝ) - 1) * θ) - 2 * Real.pi from rfl, Real.cos_sub_two_pi]
        rw [hφ_eq]
        have hn_θ : (n : ℝ) * θ = Real.pi := mul_div_cancel₀ Real.pi hn_pos.ne'
        have hφ_gt : θ < φ' := by dsimp only [φ']; nlinarith
        have hφ_le : φ' ≤ Real.pi := by dsimp only [φ']; linarith
        exact Real.strictAntiOn_cos ⟨hθ_pos.le, hθ_le⟩ ⟨by linarith, hφ_le⟩ hφ_gt
    exact ⟨hlt.le, fun heq ↦ absurd heq hlt.ne⟩

private lemma sum_list_ite_coeff (l : List ℕ) (m : List Bool) (hm : m.length = l.length)
    (a b : AlgebraicClosure ℚ) :
    (∑ j : Fin l.length, (l[j] : AlgebraicClosure ℚ) * (if m.getD j.1 false then a else b)) =
      (maskedSum l m true : AlgebraicClosure ℚ) * a +
        (maskedSum l m false : AlgebraicClosure ℚ) * b := by
  induction l generalizing m with
  | nil => simp
  | cons q qs ih =>
    cases m with
    | nil => simp at hm
    | cons x xs =>
      change (∑ j : Fin (qs.length + 1),
          ((q :: qs)[j] : AlgebraicClosure ℚ) * (if (x :: xs).getD j.1 false then a else b)) = _
      rw [Fin.sum_univ_succ]
      have htail : (∑ j : Fin qs.length,
          ((q :: qs)[j.succ] : AlgebraicClosure ℚ) *
            (if (x :: xs).getD (j.succ : ℕ) false then a else b)) =
          (maskedSum qs xs true : AlgebraicClosure ℚ) * a +
            (maskedSum qs xs false : AlgebraicClosure ℚ) * b := by
        simpa using ih xs (by simpa using hm)
      rw [htail]
      cases x <;> simp [maskedSum_cons] <;> ring

/-- **Proposition 2.1** (`main.tex:334–364`): for a root of unity `α ∈ 𝒰 \ {1}` and any list `Q`
of positive integers with even sum (`2 ≤ Q.length`), `Q` belongs to `posPartitionLanguage` if and
only if `rouPartitionToExpEq α hα0 hα1 Q` has an integer solution. -/
theorem rouPartitionToExpEq_hasSolution_iff {α : AlgebraicClosure ℚ} (hα0 : α ≠ 0) (hα1 : α ≠ 1)
    (hROU : IsOfFinOrder α) {Q : List ℕ} (hlen : 2 ≤ Q.length) (hpos : ∀ q ∈ Q, 1 ≤ q)
    (heven : Even Q.sum) :
    Q ∈ posPartitionLanguage ↔ (rouPartitionToExpEq α hα0 hα1 Q).HasSolution := by
  set L : ℕ := Q.sum / 2
  have hsum_eq : Q.sum = 2 * L := by
    obtain ⟨m, hm⟩ := heven
    dsimp only [L]; omega
  rw [mem_posPartitionLanguage_iff, mem_partitionLanguage_iff]
  refine ⟨fun ⟨_, _, mask, hmlen, hmsum⟩ ↦ ?_, fun ⟨x, hx⟩ ↦ ⟨hlen, hpos, ?_⟩⟩
  · have htot := maskedSum_true_add_false Q mask hmlen
    have hmT : maskedSum Q mask true = L := by omega
    have hmF : maskedSum Q mask false = L := by omega
    refine ⟨fun j ↦ if mask.getD j.1 false then 1 else 0, fun i ↦ ?_⟩
    rw [Subsingleton.elim i 0, rouPartitionToExpEq_rhsCoeff]
    simp only [rouPartitionToExpEq_lhsCoeff]
    have hbase : (rouPartitionToExpEq α hα0 hα1 Q).base 0 = α := rfl
    simp only [hbase]
    have hrew : (∑ j : Fin Q.length, (Q[j] : AlgebraicClosure ℚ) *
        α ^ (if mask.getD j.1 false then (1 : ℤ) else 0)) =
        ∑ j : Fin Q.length, (Q[j] : AlgebraicClosure ℚ) *
          (if mask.getD j.1 false then α else 1) :=
      Finset.sum_congr rfl fun j _ ↦ by
        cases mask.getD j.1 false <;> simp
    rw [hrew, sum_list_ite_coeff Q mask hmlen α 1, hmT, hmF]
    ring
  · have hx0 := hx 0
    rw [rouPartitionToExpEq_rhsCoeff] at hx0
    simp only [rouPartitionToExpEq_lhsCoeff] at hx0
    have hbase0 : (rouPartitionToExpEq α hα0 hα1 Q).base 0 = α := rfl
    simp only [hbase0] at hx0
    by_cases hαm1 : α = -1
    · subst hαm1
      let mask : List Bool := (List.finRange Q.length).map fun j ↦ decide (x j % 2 = 0)
      have hmlen : mask.length = Q.length := by simp [mask]
      have hget : ∀ j : Fin Q.length, mask.getD j.1 false = decide (x j % 2 = 0) := fun j ↦ by
        simp [mask, List.getD_eq_getElem?_getD]
      have hpow_m1 : ∀ z : ℤ, (-1 : AlgebraicClosure ℚ) ^ z =
          if decide (z % 2 = 0) then 1 else -1 := fun z ↦ by
        have hdiv : z = 2 * (z / 2) + z % 2 := (Int.mul_ediv_add_emod z 2).symm
        conv_lhs => rw [hdiv]
        rw [zpow_add₀ (by norm_num), zpow_mul, show (-1 : AlgebraicClosure ℚ) ^ (2 : ℤ) = 1 by
          norm_num, one_zpow, one_mul]
        rcases Int.emod_two_eq_zero_or_one z with hr0 | hr1
        · simp [hr0]
        · simp [hr1]
      have heq_alg : (maskedSum Q mask true : AlgebraicClosure ℚ) -
          (maskedSum Q mask false : AlgebraicClosure ℚ) = 0 := by
        have hsum_pm := sum_list_ite_coeff Q mask hmlen 1 (-1)
        have h1 : (∑ j : Fin Q.length, (Q[j] : AlgebraicClosure ℚ) *
            (if mask.getD j.1 false then (1 : AlgebraicClosure ℚ) else -1)) =
            ∑ j : Fin Q.length, (Q[j] : AlgebraicClosure ℚ) * (-1) ^ (x j) :=
          Finset.sum_congr rfl fun j _ ↦ by rw [hget j, hpow_m1 (x j)]
        rw [h1, hx0] at hsum_pm
        linear_combination -hsum_pm
      have heq_nat : maskedSum Q mask true = maskedSum Q mask false := by
        have hcast : ((maskedSum Q mask true : ℤ) : AlgebraicClosure ℚ) =
            ((maskedSum Q mask false : ℤ) : AlgebraicClosure ℚ) := by
          simpa [sub_eq_zero] using heq_alg
        exact Int.ofNat.inj (Int.cast_injective hcast)
      exact ⟨mask, hmlen, heq_nat⟩
    · set n : ℕ := orderOf α
      have hn_pos : 0 < n := orderOf_pos_iff.mpr hROU
      have hd2 : 2 ≤ (minpoly ℚ α).natDegree :=
        two_le_natDegree_of_isOfFinOrder_of_ne hROU hα1 hαm1
      have hn3 : 3 ≤ n := by
        by_contra hlt
        have hn1 : n ≠ 1 := fun h ↦ hα1 (orderOf_eq_one_iff.mp h)
        have hn2 : n ≠ 2 := fun h ↦ by
          have hsq : α ^ 2 = 1 := h ▸ pow_orderOf_eq_one α
          rcases sq_eq_one_iff.mp hsq with rfl | rfl <;> contradiction
        omega
      let r : Fin Q.length → ℕ := fun j ↦ (x j % (n : ℤ)).toNat
      have hr_lt : ∀ j, r j < n := fun j ↦ by
        have hpos_z : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hn_pos
        have hnn := Int.emod_nonneg (x j) hpos_z.ne'
        have hlt := Int.emod_lt_of_pos (x j) hpos_z
        dsimp only [r]; omega
      have hpow_r : ∀ j, α ^ (x j) = α ^ (r j) := fun j ↦ by
        have hpos_z : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hn_pos
        have hnn := Int.emod_nonneg (x j) hpos_z.ne'
        have hdiv : x j = (n : ℤ) * (x j / (n : ℤ)) + x j % (n : ℤ) :=
          (Int.mul_ediv_add_emod (x j) (n : ℤ)).symm
        conv_lhs => rw [hdiv]
        rw [zpow_add₀ hα0, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow, one_mul,
          ← zpow_natCast, Int.toNat_of_nonneg hnn]
      let P : ℚ[X] := (∑ j : Fin Q.length, C (Q[j] : ℚ) * X ^ (r j)) - (C (L : ℚ) + C (L : ℚ) * X)
      have haeval_α : aeval α P = 0 := by
        simp only [P, map_sub, map_sum, map_add, map_mul, map_pow, aeval_C, aeval_X,
          Algebra.algebraMap_eq_smul_one, Rat.smul_one_eq_cast, Rat.cast_natCast, ← hpow_r]
        exact sub_eq_zero.mpr hx0
      set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (n : ℝ))
      have hprim_α : IsPrimitiveRoot α n := IsPrimitiveRoot.orderOf α
      have hprim_ζ : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n hn_pos.ne'
      have hmin_eq : minpoly ℚ ζ = minpoly ℚ α := by
        rw [← cyclotomic_eq_minpoly_rat hprim_ζ hn_pos, cyclotomic_eq_minpoly_rat hprim_α hn_pos]
      have hdvd : minpoly ℚ ζ ∣ P := hmin_eq ▸ minpoly.dvd ℚ α haeval_α
      have haeval_ζ : aeval ζ P = 0 := by
        rcases hdvd with ⟨q, hq⟩
        rw [hq, map_mul, minpoly.aeval ℚ ζ, zero_mul]
      have hζ_eq : (∑ j : Fin Q.length, (Q[j] : ℂ) * ζ ^ (r j)) = (L : ℂ) + (L : ℂ) * ζ := by
        have h0 : (∑ j : Fin Q.length, (Q[j] : ℂ) * ζ ^ (r j)) - ((L : ℂ) + (L : ℂ) * ζ) = 0 := by
          simpa [P, map_sub, map_sum, map_add, map_mul, map_pow, aeval_C, aeval_X] using haeval_ζ
        exact sub_eq_zero.mp h0
      set θ : ℝ := Real.pi / (n : ℝ)
      let w : ℂ := Complex.exp (-(θ : ℂ) * Complex.I)
      have hre_pow : ∀ m : ℕ, (w * ζ ^ m).re = Real.cos ((2 * (m : ℝ) - 1) * θ) := fun m ↦ by
        dsimp only [w, ζ, θ]
        rw [← Complex.exp_nat_mul, ← Complex.exp_add]
        have hexp : -(θ : ℂ) * Complex.I +
            (m : ℂ) * (2 * Real.pi * Complex.I / ((n : ℝ) : ℂ)) =
            (((2 * (m : ℝ) - 1) * θ : ℝ) : ℂ) * Complex.I := by
          have hn0 : ((n : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hn_pos.ne'
          dsimp only [θ]; push_cast; field_simp [hn0]; ring
        rw [show -((Real.pi / (n : ℝ) : ℝ) : ℂ) * Complex.I = -(θ : ℂ) * Complex.I from rfl,
          hexp, Complex.exp_ofReal_mul_I_re]
      have hproj := congrArg (fun z : ℂ ↦ (w * z).re) hζ_eq
      have hlhs_re : (w * ∑ j : Fin Q.length, (Q[j] : ℂ) * ζ ^ (r j)).re =
          ∑ j : Fin Q.length, (Q[j] : ℝ) * Real.cos ((2 * (r j : ℝ) - 1) * θ) := by
        rw [Finset.mul_sum, Complex.re_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [show w * ((Q[j] : ℂ) * ζ ^ (r j)) = ((Q[j] : ℝ) : ℂ) * (w * ζ ^ (r j)) by
          push_cast; ring, Complex.re_ofReal_mul, hre_pow]
      have hrhs_re : (w * ((L : ℂ) + (L : ℂ) * ζ)).re = 2 * (L : ℝ) * Real.cos θ := by
        have h0 := hre_pow 0
        have h1 := hre_pow 1
        simp only [pow_zero, mul_one, Nat.cast_zero, mul_zero, zero_sub, neg_one_mul,
          Real.cos_neg] at h0
        simp only [pow_one, Nat.cast_one, mul_one, show (2 : ℝ) - 1 = 1 by norm_num,
          one_mul] at h1
        rw [mul_add, show w * (L : ℂ) = ((L : ℝ) : ℂ) * w by push_cast; ring,
          show w * ((L : ℂ) * ζ) = ((L : ℝ) : ℂ) * (w * ζ) by push_cast; ring,
          Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, h0, h1]
        ring
      rw [hlhs_re, hrhs_re] at hproj
      have hsum_fin : (∑ j : Fin Q.length, (Q[j] : ℝ)) = 2 * (L : ℝ) := by
        have hfin : (∑ j : Fin Q.length, Q[j]) = Q.sum := Fin.sum_univ_getElem Q
        have hcast : (∑ j : Fin Q.length, (Q[j] : ℝ)) = (Q.sum : ℝ) := by exact_mod_cast hfin
        rw [hcast, hsum_eq]; push_cast; ring
      have hdiff0 : ∑ j : Fin Q.length,
          (Q[j] : ℝ) * (Real.cos θ - Real.cos ((2 * (r j : ℝ) - 1) * θ)) = 0 := by
        have hsub : (∑ j : Fin Q.length, (Q[j] : ℝ) * Real.cos θ) -
            ∑ j : Fin Q.length, (Q[j] : ℝ) * Real.cos ((2 * (r j : ℝ) - 1) * θ) = 0 := by
          rw [← Finset.sum_mul, hsum_fin, hproj, sub_self]
        rw [← Finset.sum_sub_distrib] at hsub
        refine (Finset.sum_congr rfl fun j _ ↦ by ring).trans hsub
      have hall_zero := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_nonneg
        (Nat.cast_nonneg _) (sub_nonneg.mpr (cos_two_mul_sub_one_pi_div_le hn3 (hr_lt j)).1)).mp
          hdiff0
      have hr_01 : ∀ j : Fin Q.length, r j = 0 ∨ r j = 1 := fun j ↦ by
        have hj := hall_zero j (Finset.mem_univ j)
        have hqj_pos : (0 : ℝ) < (Q[j] : ℝ) := by
          exact_mod_cast hpos Q[j] (List.getElem_mem j.2)
        have hcos_eq : Real.cos ((2 * (r j : ℝ) - 1) * θ) = Real.cos θ :=
          (sub_eq_zero.mp ((mul_eq_zero.mp hj).resolve_left hqj_pos.ne')).symm
        exact (cos_two_mul_sub_one_pi_div_le hn3 (hr_lt j)).2 hcos_eq
      let mask : List Bool := (List.finRange Q.length).map fun j ↦ decide (r j = 1)
      have hmlen : mask.length = Q.length := by simp [mask]
      have hget : ∀ j : Fin Q.length, mask.getD j.1 false = decide (r j = 1) := fun j ↦ by
        simp [mask, List.getD_eq_getElem?_getD]
      have hpow_01 : ∀ j : Fin Q.length, α ^ (x j) =
          if mask.getD j.1 false then α else 1 := fun j ↦ by
        rw [hpow_r j, hget j]
        rcases hr_01 j with hr0 | hr1
        · simp [hr0]
        · simp [hr1]
      have hlin : (maskedSum Q mask false : AlgebraicClosure ℚ) +
          (maskedSum Q mask true : AlgebraicClosure ℚ) * α =
          (L : AlgebraicClosure ℚ) + (L : AlgebraicClosure ℚ) * α := by
        have h1 := sum_list_ite_coeff Q mask hmlen α 1
        have h2 : (∑ j : Fin Q.length, (Q[j] : AlgebraicClosure ℚ) *
            (if mask.getD j.1 false then α else 1)) =
            ∑ j : Fin Q.length, (Q[j] : AlgebraicClosure ℚ) * α ^ (x j) :=
          Finset.sum_congr rfl fun j _ ↦ by rw [hpow_01 j]
        rw [h2, hx0] at h1
        linear_combination -h1
      let g : ℚ[X] := C ((maskedSum Q mask false : ℚ) - (L : ℚ)) +
        C ((maskedSum Q mask true : ℚ) - (L : ℚ)) * X
      have hg_aeval : aeval α g = 0 := by
        simp only [g, map_add, map_mul, aeval_C, aeval_X, Algebra.algebraMap_eq_smul_one,
          Rat.smul_one_eq_cast, Rat.cast_sub, Rat.cast_natCast]
        linear_combination hlin
      have hg_deg : g.natDegree ≤ 1 := by dsimp only [g]; compute_degree
      have hg_zero : g = 0 := by
        by_contra hg0
        have hdvd_g := minpoly.dvd ℚ α hg_aeval
        have hle := natDegree_le_of_dvd hdvd_g hg0
        omega
      have hc1 : g.coeff 1 = 0 := by rw [hg_zero]; simp
      have hc0 : g.coeff 0 = 0 := by rw [hg_zero]; simp
      simp only [g, coeff_add, coeff_C_mul, coeff_X, coeff_C_zero,
        coeff_C_succ, zero_add] at hc0 hc1
      have hc0' : (maskedSum Q mask false : ℚ) - (L : ℚ) = 0 := by simpa using hc0
      have hc1' : (maskedSum Q mask true : ℚ) - (L : ℚ) = 0 := by simpa using hc1
      have hmF : maskedSum Q mask false = L := by
        have : (maskedSum Q mask false : ℚ) = (L : ℚ) := sub_eq_zero.mp hc0'
        exact_mod_cast this
      have hmT : maskedSum Q mask true = L := by
        have : (maskedSum Q mask true : ℚ) = (L : ℚ) := sub_eq_zero.mp hc1'
        exact_mod_cast this
      exact ⟨mask, hmlen, hmT.trans hmF.symm⟩

/-- Syntactic validity test for positive binary `Partition` instances (`2 ≤ Q.length`,
all entries `≥ 1`, and `Even Q.sum`). -/
private def isValidPosPartitionCand (Q : List ℕ) : Bool :=
  decide (2 ≤ Q.length) &&
    (List.range Q.length).all (fun j ↦ !decide (Q.getD j 0 = 0)) &&
    decide (Q.sum % 2 = 0)

private lemma isValidPosPartitionCand_eq_true_iff (Q : List ℕ) :
    isValidPosPartitionCand Q = true ↔
      2 ≤ Q.length ∧ (∀ q ∈ Q, 1 ≤ q) ∧ Even Q.sum := by
  simp only [isValidPosPartitionCand, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, Bool.not_eq_true', decide_eq_false_iff_not, Nat.even_iff]
  refine ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, fun q hq ↦ ?_, h3⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, fun j hj ↦ ?_⟩, h3⟩⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hq
    have hj' := h2 j hj
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some] at hj'
    omega
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
    have := h2 Q[j] (List.getElem_mem hj)
    omega

/-- Raw input encoding the root-of-unity reduction equation `rouPartitionToExpEq` on syntactically
valid `posPartitionLanguage` candidates, and `unsolvableExpEq` otherwise. -/
noncomputable def rouPartitionToRawInput (α : AlgebraicClosure ℚ) (hα0 : α ≠ 0) (hα1 : α ≠ 1)
    (Q : List ℕ) : RawExpSystemInput :=
  if isValidPosPartitionCand Q then
    (rouPartitionToExpEq α hα0 hα1 Q).toRawInput
  else
    (unsolvableExpEq α hα0 hα1).toRawInput

private lemma encodeBinaryNat_div_two (n : ℕ) :
    (encodeBinaryNat n).tail = encodeBinaryNat (n / 2) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [encodeBinaryNat_eq_cons hn, List.tail_cons]

private lemma computableInPolyTime_trimTrailingFalse_local :
    ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      trimTrailingFalse := by
  let step : (List Bool × ℕ) × List Bool → List Bool :=
    fun p ↦ if p.1.1.getD p.1.2 false then List.replicate (p.1.2 + 1) true else p.2
  have hinv : ∀ L k, iterUnary step (fun _ ↦ []) L k = List.replicate (effBitLenAux L k) true := by
    intro L k
    induction k with
    | zero => simp [effBitLenAux_zero]
    | succ k ih =>
      rw [iterUnary_succ, ih]
      simp only [step, effBitLenAux_succ]
      split_ifs <;> rfl
  have hstep : ComputableInPolyTime
      (encodeProdList (encodeProdList (id : List Bool → List Bool) unaryUnit)
        (id : List Bool → List Bool))
      (id : List Bool → List Bool) step :=
    ComputableInPolyTime.ite (pgetD (pfst.comp pfst) (pfst.comp psnd))
      (prepl (padd (pfst.comp psnd) (pconst 1)) (pconst true)) psnd
  have heff : ComputableInPolyTime (id : List Bool → List Bool) unaryUnit
      (fun L ↦ effBitLenAux L L.length) := by
    have hiter := (plen (computableInPolyTime_id (id : List Bool → List Bool))).iterate_unary
      (pconst []) hstep Polynomial.X fun L j hj ↦ by
        rw [hinv L j, List.length_replicate]
        exact (effBitLenAux_le L j).trans (by simpa using hj)
    exact (plen hiter).of_eq fun L ↦ by
      dsimp only [Function.comp_apply, id_eq]
      rw [hinv L L.length, List.length_replicate]
  exact (heff.build_bool_list (pgetD pfst psnd)).of_eq fun L ↦ (trimTrailingFalse_def L).symm

private lemma rat_mul_nat_num_den (L : ℕ) (q : ℚ) :
    let g := Nat.gcd (L % q.den) q.den
    (((L : ℚ) * q).num = ((L / g : ℕ) : ℤ) * q.num) ∧
      ((((L : ℚ) * q).den : ℤ) = (q.den / g : ℕ)) := by
  intro g
  have hqden_pos : 0 < q.den := q.den_pos
  have hg_dvd_den : g ∣ q.den := Nat.gcd_dvd_right _ _
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ hqden_pos
  have hg_dvd_L : g ∣ L := by
    have h1 : g ∣ L % q.den := Nat.gcd_dvd_left _ _
    have hdiv := Nat.div_add_mod L q.den
    have hg_mul : g ∣ q.den * (L / q.den) := dvd_mul_of_dvd_left hg_dvd_den _
    rw [← hdiv]
    exact Nat.dvd_add hg_mul h1
  have hcop_rem : Nat.Coprime ((L % q.den) / g) (q.den / g) :=
    Nat.coprime_div_gcd_div_gcd hg_pos
  have hcop_Lq : Nat.Coprime (L / g) (q.den / g) := by
    have hdiv_L : L / g = (q.den / g) * (L / q.den) + (L % q.den) / g := by
      have h1 := Nat.div_add_mod L q.den
      have h3 : g * ((q.den / g) * (L / q.den)) = q.den * (L / q.den) := by
        rw [← mul_assoc, Nat.mul_div_cancel' hg_dvd_den]
      have h4 : g * ((L % q.den) / g) = L % q.den :=
        Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
      have h5 : g * ((q.den / g) * (L / q.den) + (L % q.den) / g) = L := by
        rw [mul_add, h3, h4, h1]
      exact (Nat.eq_div_of_mul_eq_right hg_pos.ne' h5).symm
    rw [hdiv_L, add_comm, mul_comm (q.den / g), Nat.coprime_add_mul_right_left]
    exact hcop_rem
  have hcop_q : Nat.Coprime q.num.natAbs q.den := q.reduced
  have hcop_num_den' : Nat.Coprime q.num.natAbs (q.den / g) :=
    hcop_q.coprime_dvd_right (Nat.div_dvd_of_dvd hg_dvd_den)
  have hcop_prod : Nat.Coprime (((L / g : ℕ) : ℤ) * q.num).natAbs (q.den / g) := by
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    exact hcop_Lq.mul_left hcop_num_den'
  have hden'_pos : 0 < q.den / g := Nat.div_pos (Nat.le_of_dvd hqden_pos hg_dvd_den) hg_pos
  have heq : (L : ℚ) * q = mkRat (((L / g : ℕ) : ℤ) * q.num) (q.den / g) := by
    have hg_ne : (g : ℚ) ≠ 0 := by exact_mod_cast hg_pos.ne'
    have hL_cast : (L : ℚ) = ((L / g : ℕ) : ℚ) * (g : ℚ) := by
      exact_mod_cast (Nat.div_mul_cancel hg_dvd_L).symm
    have hden_cast : (q.den : ℚ) = ((q.den / g : ℕ) : ℚ) * (g : ℚ) := by
      exact_mod_cast (Nat.div_mul_cancel hg_dvd_den).symm
    have hq_rat : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
    rw [Rat.mkRat_eq_div]
    conv_lhs => rw [hq_rat, hL_cast, hden_cast]
    simp only [Int.cast_mul, Int.cast_natCast]
    field_simp [hg_ne]
  have hgcd_one : (q.den / g).gcd (((L / g : ℕ) : ℤ) * q.num).natAbs = 1 :=
    hcop_prod.symm.gcd_eq_one
  rw [heq]
  have hr_num :
      (mkRat (((L / g : ℕ) : ℤ) * q.num) (q.den / g)).num = ((L / g : ℕ) : ℤ) * q.num := by
    rw [Rat.num_mkRat, ite_eq_right_iff.mpr (fun h ↦ absurd h hden'_pos.ne'), hgcd_one]
    simp
  have hr_den : (mkRat (((L / g : ℕ) : ℤ) * q.num) (q.den / g)).den = q.den / g := by
    rw [Rat.den_mkRat, ite_eq_right_iff.mpr (fun h ↦ absurd h hden'_pos.ne'), hgcd_one, Nat.div_one]
  exact ⟨hr_num, congrArg Nat.cast hr_den⟩

private lemma computableInPolyTime_div_const_sum_half (m : ℕ) (hm : 1 ≤ m) :
    ComputableInPolyTime encodeBinaryNatList encodeBinaryNat
      (fun Q : List ℕ ↦ (Q.sum / 2) / m) := by
  let enc := encodeBinaryNatList
  let hL : ComputableInPolyTime enc encodeBinaryNat (fun Q : List ℕ ↦ Q.sum / 2) :=
    of_raw (((to_raw computableInPolyTime_binaryNatList_sum).comp
      computableInPolyTime_list_tail).of_eq fun Q ↦ encodeBinaryNat_div_two Q.sum)
  let stStep : (List ℕ × ℕ) × List Bool → List Bool := fun q ↦
    let n := q.1.1.sum / 2
    let Llen := (encodeBinaryNat n).length
    let b := if (encodeBinaryNat n).getD (Llen - 1 - q.1.2) false then 1 else 0
    let rem := ((List.range (q.2.length / 2)).flatMap fun p ↦
      if q.2.getD (2 * p) false && decide (framedDelimCount q.2 p = 0) then
        [q.2.getD (2 * p + 1) false] else []).length
    let bits := (List.range (q.2.length / 2)).flatMap fun p ↦
      if q.2.getD (2 * p) false && decide (framedDelimCount q.2 p = 1) then
        [q.2.getD (2 * p + 1) false] else []
    let twoRem := 2 * rem + b
    if decide (m ≤ twoRem) then
      encodeFramedBoolLists [List.replicate (twoRem - m) true, true :: bits]
    else
      encodeFramedBoolLists [List.replicate twoRem true, false :: bits]
  have hinv : ∀ Q k, k ≤ (encodeBinaryNat (Q.sum / 2)).length →
      let n := Q.sum / 2
      let nk := n / 2 ^ ((encodeBinaryNat n).length - k)
      ∃ bits : List Bool, bits.length = k ∧ evalBits bits = nk / m ∧
        iterUnary stStep (fun _ ↦ encodeFramedBoolLists [[], []]) Q k =
          encodeFramedBoolLists [List.replicate (nk % m) true, bits] := by
    intro Q k hk
    set n := Q.sum / 2
    induction k with
    | zero =>
      refine ⟨[], rfl, ?_, by
        simp [Nat.div_eq_of_lt (lt_two_pow_length_encodeBinaryNat n)]⟩
      simp [Nat.div_eq_of_lt (lt_two_pow_length_encodeBinaryNat n)]
    | succ k ih =>
      obtain ⟨bits, hblen, hbev, hst⟩ := ih (by omega)
      set t := (encodeBinaryNat n).length - (k + 1)
      have ht1 : (encodeBinaryNat n).length - k = t + 1 := by omega
      have ht2 : (encodeBinaryNat n).length - 1 - k = t := by omega
      rw [ht1] at hbev hst
      have hrec := div_two_pow_eq_encodeBinaryNat n t
      set q0 := (n / 2 ^ (t + 1)) / m
      set r0 := (n / 2 ^ (t + 1)) % m
      set b := if (encodeBinaryNat n).getD t false then 1 else 0
      have hr0_lt : r0 < m := Nat.mod_lt _ hm
      have hn_eq : n / 2 ^ t = m * (2 * q0) + (2 * r0 + b) := by
        have hd0 := (Nat.div_add_mod (n / 2 ^ (t + 1)) m).symm
        rw [hrec]
        conv_lhs => rw [hd0]
        dsimp only [q0, r0, b]; ring
      rw [iterUnary_succ, hst]
      have hg0 := framedGetD_encodeFramedBoolLists [List.replicate r0 true, bits] 0
      have hg1 := framedGetD_encodeFramedBoolLists [List.replicate r0 true, bits] 1
      simp only [List.getD_cons_zero, List.getD_cons_succ] at hg0 hg1
      dsimp only [stStep]
      have hrem_len : ((List.range ((encodeFramedBoolLists [List.replicate r0 true,
          bits]).length / 2)).flatMap fun p ↦
            if (encodeFramedBoolLists [List.replicate r0 true, bits]).getD (2 * p) false &&
                decide (framedDelimCount (encodeFramedBoolLists
                  [List.replicate r0 true, bits]) p = 0) then
              [(encodeFramedBoolLists [List.replicate r0 true, bits]).getD (2 * p + 1) false]
            else []).length = r0 := by
        rw [hg0, List.length_replicate]
      rw [hrem_len]
      have hb_eq : (if (encodeBinaryNat (Q.sum / 2)).getD
          ((encodeBinaryNat (Q.sum / 2)).length - 1 - k) false = true then 1 else 0) = b := by
        change (if (encodeBinaryNat n).getD ((encodeBinaryNat n).length - 1 - k) false = true
            then 1 else 0) = b
        rw [ht2]
      rw [hb_eq]
      have hb_le : b ≤ 1 := by dsimp only [b]; split_ifs <;> omega
      by_cases hle : m ≤ 2 * r0 + b
      · have hsub_lt : 2 * r0 + b - m < m := by omega
        have hdecomp : n / 2 ^ t = (2 * r0 + b - m) + m * (2 * q0 + 1) := by
          have : m * (2 * q0) + (2 * r0 + b) = (2 * r0 + b - m) + m * (2 * q0 + 1) := by
            rw [Nat.mul_add, Nat.mul_one]; omega
          exact hn_eq.trans this
        have hdiv_t : (n / 2 ^ t) / m = 2 * q0 + 1 := by
          rw [hdecomp, Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt hsub_lt, zero_add]
        have hmod_t : (n / 2 ^ t) % m = 2 * r0 + b - m := by
          rw [hdecomp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hsub_lt]
        refine ⟨true :: bits, by simp [hblen], ?_, ?_⟩
        · change evalBits (true :: bits) = (n / 2 ^ (t + 1 - 1)) / m
          rw [show t + 1 - 1 = t by omega, evalBits_cons, hbev, hdiv_t]
          simp; omega
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (decide_eq_true hle) h), hg1, hmod_t]
      · have hlt' : 2 * r0 + b < m := by omega
        have hdecomp : n / 2 ^ t = (2 * r0 + b) + m * (2 * q0) := by
          have : m * (2 * q0) + (2 * r0 + b) = (2 * r0 + b) + m * (2 * q0) := Nat.add_comm _ _
          exact hn_eq.trans this
        have hdiv_t : (n / 2 ^ t) / m = 2 * q0 := by
          rw [hdecomp, Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt hlt', zero_add]
        have hmod_t : (n / 2 ^ t) % m = 2 * r0 + b := by
          rw [hdecomp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt']
        refine ⟨false :: bits, by simp [hblen], ?_, ?_⟩
        · change evalBits (false :: bits) = (n / 2 ^ (t + 1 - 1)) / m
          rw [show t + 1 - 1 = t by omega, evalBits_cons, hbev, hdiv_t]
          simp
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (of_decide_eq_true h) hle), hg1, hmod_t]
  let encS := encodeProdList (encodeProdList enc unaryUnit) (id : List Bool → List Bool)
  have hnS : ComputableInPolyTime encS (id : List Bool → List Bool)
      (fun q : (List ℕ × ℕ) × List Bool ↦ encodeBinaryNat (q.1.1.sum / 2)) :=
    (pfst.comp pfst).comp (to_raw hL)
  have hremS : ComputableInPolyTime encS unaryUnit (fun q : (List ℕ × ℕ) × List Bool ↦
      ((List.range (q.2.length / 2)).flatMap fun p ↦
        if q.2.getD (2 * p) false && decide (framedDelimCount q.2 p = 0) then
          [q.2.getD (2 * p + 1) false] else []).length) := by
    let encP := encodeProdList encS unaryUnit
    have hq2P : ComputableInPolyTime encP (id : List Bool → List Bool)
        (fun r : (((List ℕ × ℕ) × List Bool) × ℕ) ↦ r.1.2) := pfst.comp psnd
    have hpP : ComputableInPolyTime encP unaryUnit Prod.snd := psnd
    have hdelP : ComputableInPolyTime encP unaryUnit
        (fun r ↦ framedDelimCount r.1.2 r.2) :=
      (hpP.count_lt (pgetD (pfst.comp hq2P) (pmul (pconst 2) psnd)).not).of_eq fun r ↦ by
        dsimp only [Function.comp_apply]; rw [← framedDelimCount_def]
    have hcond0 := (pgetD hq2P (pmul (pconst 2) hpP)).and (peq hdelP (pconst 0))
    have hfl0 := (pdiv (plen psnd) (pconst 2)).build_flatMap_bool
      (ComputableInPolyTime.ite hcond0
        ((pgetD hq2P (padd (pmul (pconst 2) hpP) (pconst 1))).comp
          computableInPolyTime_list_encodeBool_to_list) (pconst []))
    exact plen hfl0
  have hbitsS : ComputableInPolyTime encS (id : List Bool → List Bool)
      (fun q : (List ℕ × ℕ) × List Bool ↦
        (List.range (q.2.length / 2)).flatMap fun p ↦
          if q.2.getD (2 * p) false && decide (framedDelimCount q.2 p = 1) then
            [q.2.getD (2 * p + 1) false] else []) := by
    let encP := encodeProdList encS unaryUnit
    have hq2P : ComputableInPolyTime encP (id : List Bool → List Bool)
        (fun r : (((List ℕ × ℕ) × List Bool) × ℕ) ↦ r.1.2) := pfst.comp psnd
    have hpP : ComputableInPolyTime encP unaryUnit Prod.snd := psnd
    have hdelP : ComputableInPolyTime encP unaryUnit
        (fun r ↦ framedDelimCount r.1.2 r.2) :=
      (hpP.count_lt (pgetD (pfst.comp hq2P) (pmul (pconst 2) psnd)).not).of_eq fun r ↦ by
        dsimp only [Function.comp_apply]; rw [← framedDelimCount_def]
    have hcond1 := (pgetD hq2P (pmul (pconst 2) hpP)).and (peq hdelP (pconst 1))
    exact (pdiv (plen psnd) (pconst 2)).build_flatMap_bool
      (ComputableInPolyTime.ite hcond1
        ((pgetD hq2P (padd (pmul (pconst 2) hpP) (pconst 1))).comp
          computableInPolyTime_list_encodeBool_to_list) (pconst []))
  have hbS : ComputableInPolyTime encS unaryUnit
      (fun q : (List ℕ × ℕ) × List Bool ↦
        if (encodeBinaryNat (q.1.1.sum / 2)).getD
          ((encodeBinaryNat (q.1.1.sum / 2)).length - 1 - q.1.2) false then 1 else 0) :=
    ComputableInPolyTime.ite
      (pgetD hnS (psub (psub (plen hnS) (pconst 1)) (pfst.comp psnd)))
      (pconst 1) (pconst 0)
  have htwoRem := padd (pmul (pconst 2) hremS) hbS
  have mk2 : ∀ {f₁ f₂ : ((List ℕ × ℕ) × List Bool) → List Bool},
      ComputableInPolyTime encS id f₁ → ComputableInPolyTime encS id f₂ →
      ComputableInPolyTime encS id (fun q ↦ encodeFramedBoolLists [f₁ q, f₂ q]) := by
    intro f₁ f₂ hf₁ hf₂
    have hc2 := (hf₂.prodMk (pconst (eb := encodeFramedBoolLists) ([] : List (List Bool)))).comp
      computableInPolyTime_framedBoolLists_cons
    exact to_raw ((hf₁.prodMk hc2).comp computableInPolyTime_framedBoolLists_cons)
  have hstStep : ComputableInPolyTime encS id stStep :=
    (ComputableInPolyTime.ite (ple (pconst m) htwoRem)
      (mk2 (prepl (psub htwoRem (pconst m)) (pconst true))
        (pcons (pconst true) hbitsS))
      (mk2 (prepl htwoRem (pconst true)) (pcons (pconst false) hbitsS))).of_eq
      fun q ↦ rfl
  have hiter := (hL.comp computableInPolyTime_binaryNat_bitLen).iterate_unary
    (pconst (encodeFramedBoolLists [[], []])) hstStep
    (Polynomial.C 2 * Polynomial.X + Polynomial.C (2 * m + 4)) fun Q j hj ↦ by
      obtain ⟨bits, hblen, _, hst⟩ := hinv Q j hj
      rw [hst, length_encodeFramedBoolLists]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        List.length_replicate, hblen, List.length_cons, List.length_nil,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      have hr_lt : ((Q.sum / 2) / 2 ^ ((encodeBinaryNat (Q.sum / 2)).length - j)) % m < m :=
        Nat.mod_lt _ hm
      have h1 : (encodeBinaryNat (Q.sum / 2)).length ≤ (encodeBinaryNat Q.sum).length :=
        length_encodeBinaryNat_mono (Nat.div_le_self _ 2)
      have h2 : (encodeBinaryNat Q.sum).length ≤ (encodeBinaryNatList Q).length :=
        length_encodeBinaryNat_le_of_lt_two_pow _ _ (natList_sum_lt_two_pow Q)
      have hj_le : j ≤ (encodeBinaryNatList Q).length := by
        dsimp only [Function.comp_apply] at hj; omega
      have hj_len : j ≤ (enc Q).length := hj_le
      omega
  let get1 : List Bool → List Bool := fun st ↦
    trimTrailingFalse ((List.range (st.length / 2)).flatMap fun p ↦
      if st.getD (2 * p) false && decide (framedDelimCount st p = 1) then
        [st.getD (2 * p + 1) false] else [])
  have hget1 : ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      get1 := by
    let enc1 := encodeProdList (id : List Bool → List Bool) unaryUnit
    have hdel : ComputableInPolyTime enc1 unaryUnit
        (fun r : List Bool × ℕ ↦ framedDelimCount r.1 r.2) :=
      (psnd.count_lt (pgetD (pfst.comp pfst) (pmul (pconst 2) psnd)).not).of_eq fun r ↦ by
        dsimp only [Function.comp_apply]; rw [← framedDelimCount_def]
    have hcond := (pgetD pfst (pmul (pconst 2) psnd)).and (peq hdel (pconst 1))
    have hfl := (pdiv (plen (computableInPolyTime_id id)) (pconst 2)).build_flatMap_bool
      (ComputableInPolyTime.ite hcond
        ((pgetD pfst (padd (pmul (pconst 2) psnd) (pconst 1))).comp
          computableInPolyTime_list_encodeBool_to_list) (pconst []))
    exact hfl.comp computableInPolyTime_trimTrailingFalse_local
  refine of_raw ((hiter.comp hget1).of_eq fun Q ↦ ?_)
  dsimp only [Function.comp_apply]
  obtain ⟨bits, _, hbev, hst⟩ := hinv Q (encodeBinaryNat (Q.sum / 2)).length le_rfl
  rw [hst]
  dsimp only [get1]
  have hg1 := framedGetD_encodeFramedBoolLists
    [List.replicate (((Q.sum / 2) / 2 ^ ((encodeBinaryNat (Q.sum / 2)).length -
      (encodeBinaryNat (Q.sum / 2)).length)) % m) true, bits] 1
  simp only [List.getD_cons_succ, List.getD_cons_zero] at hg1
  rw [hg1, trimTrailingFalse_eq_encodeBinaryNat, hbev, Nat.sub_self, pow_zero, Nat.div_one]

/-- Computing `Q ↦ encodeRawExpSystem (rouPartitionToRawInput α hα0 hα1 Q)` is polynomial-time
computable from `encodeBinaryNatList` to `id : List Bool → List Bool`. -/
theorem computableInPolyTime_rouPartitionToRawInput {α : AlgebraicClosure ℚ}
    (hα0 : α ≠ 0) (hα1 : α ≠ 1) :
    ComputableInPolyTime encodeBinaryNatList (id : List Bool → List Bool)
      (fun Q ↦ encodeRawExpSystem (rouPartitionToRawInput α hα0 hα1 Q)) := by
  let enc := encodeBinaryNatList
  let d : ℕ := (minpoly ℚ α).natDegree
  have hd_pos : 1 ≤ d := minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral α)
  let cPoly : List ℤ :=
    (List.range ((TauCeti.primitiveMinpoly α).natDegree + 1)).map (TauCeti.primitiveMinpoly α).coeff
  have hk : ComputableInPolyTime enc unaryUnit List.length :=
    computableInPolyTime_binaryNatList_length
  have hS : ComputableInPolyTime enc encodeBinaryNat List.sum :=
    computableInPolyTime_binaryNatList_sum
  have hL : ComputableInPolyTime enc encodeBinaryNat (fun Q : List ℕ ↦ Q.sum / 2) :=
    of_raw (((to_raw hS).comp computableInPolyTime_list_tail).of_eq fun Q ↦
      encodeBinaryNat_div_two Q.sum)
  have hkz : ComputableInPolyTime enc encodeBinaryInt (fun Q : List ℕ ↦ (Q.length : ℤ)) :=
    ((hk.comp computableInPolyTime_unaryUnit_to_binaryNat).comp
      computableInPolyTime_int_ofNat).of_eq fun _ ↦ rfl
  have hLz : ComputableInPolyTime enc encodeBinaryInt (fun Q : List ℕ ↦ ((Q.sum / 2 : ℕ) : ℤ)) :=
    (hL.comp computableInPolyTime_int_ofNat).of_eq fun _ ↦ rfl
  have hvalid : ComputableInPolyTime enc encodeBool isValidPosPartitionCand := by
    have hc1 := ple (pconst 2) hk
    have hc2 := hk.forall_lt
      (computableInPolyTime_binaryNatList_getD.comp computableInPolyTime_binaryNat_isZero).not
    have hc3 := peq ((hS.prodMk (pconst 2)).comp computableInPolyTime_binaryNat_mod_unary_pos)
      (pconst 0)
    exact ((hc1.and hc2).and hc3).of_eq fun Q ↦ by simp [isValidPosPartitionCand]
  let lhsTail : List ℤ := (1 : ℤ) :: ((List.range (d - 1)).flatMap fun _ ↦ [(0 : ℤ), 1])
  have hlhsItem : ComputableInPolyTime (encodeProdList enc unaryUnit) (id : List Bool → List Bool)
      (fun p : List ℕ × ℕ ↦
        encodeBinaryIntList (((d : ℤ) :: (p.1.getD p.2 0 : ℤ) :: lhsTail))) := by
    have hq := (computableInPolyTime_binaryNatList_getD.comp computableInPolyTime_int_ofNat).of_eq
      fun _ ↦ rfl
    exact (papp (pconst (encodeBinaryIntList [(d : ℤ)]))
      (papp (pIntSingleton hq) (pconst (encodeBinaryIntList lhsTail)))).of_eq fun p ↦ by
        rw [← encodeBinaryIntList_append_eq, ← encodeBinaryIntList_append_eq]; rfl
  have hlhsAll := hk.build_flatMap_bool hlhsItem
  let q0Coeff : ℚ := 1 - (minpoly ℚ α).coeff 0
  have hrhsEnc : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun Q : List ℕ ↦ encodeBinaryIntList ([(1 : ℤ), (d : ℤ)] ++
        ((List.finRange d).flatMap fun h ↦
          [((rouPartitionToExpEq α hα0 hα1 Q).rhsCoord 0 h).num,
            (((rouPartitionToExpEq α hα0 hα1 Q).rhsCoord 0 h).den : ℤ)]))) := by
    by_cases hd1 : d = 1
    · have hcase_r : ∀ k : ℕ,
          ComputableInPolyTime enc encodeBinaryInt
            (fun Q : List ℕ ↦
              let r := (Q.sum / 2) % q0Coeff.den
              if r < k then
                let g := Nat.gcd r q0Coeff.den
                ((Q.sum / 2 / g : ℕ) : ℤ) * q0Coeff.num
              else 0) ∧
          ComputableInPolyTime enc encodeBinaryInt
            (fun Q : List ℕ ↦
              let r := (Q.sum / 2) % q0Coeff.den
              if r < k then ((q0Coeff.den / Nat.gcd r q0Coeff.den : ℕ) : ℤ) else 0) := by
        intro k
        induction k with
        | zero =>
          exact ⟨(pconst (eb := encodeBinaryInt) 0).of_eq fun _ ↦ by
              simp only [Nat.not_lt_zero, ↓reduceIte],
            (pconst (eb := encodeBinaryInt) 0).of_eq fun _ ↦ by
              simp only [Nat.not_lt_zero, ↓reduceIte]⟩
        | succ k ih =>
          let g_k := Nat.gcd k q0Coeff.den
          have hg_k : 1 ≤ g_k := Nat.gcd_pos_of_pos_right _ q0Coeff.den_pos
          have hrem : ComputableInPolyTime enc unaryUnit
              (fun Q : List ℕ ↦ (Q.sum / 2) % q0Coeff.den) :=
            ((hL.prodMk (pconst q0Coeff.den)).comp
              computableInPolyTime_binaryNat_mod_unary_pos).of_eq fun Q ↦ by
                simp [q0Coeff.den_nz]
          have hdiv_k := computableInPolyTime_div_const_sum_half g_k hg_k
          have hnum_k : ComputableInPolyTime enc encodeBinaryInt
              (fun Q : List ℕ ↦ ((Q.sum / 2 / g_k : ℕ) : ℤ) * q0Coeff.num) :=
            ((hdiv_k.comp computableInPolyTime_int_ofNat).prodMk
              (pconst q0Coeff.num)).comp computableInPolyTime_binaryInt_mul
          have hden_k : ComputableInPolyTime enc encodeBinaryInt
              (fun _ : List ℕ ↦ ((q0Coeff.den / g_k : ℕ) : ℤ)) :=
            pconst ((q0Coeff.den / g_k : ℕ) : ℤ)
          refine ⟨(ComputableInPolyTime.ite (peq hrem (pconst k)) hnum_k ih.1).of_eq fun Q ↦ ?_,
                  (ComputableInPolyTime.ite (peq hrem (pconst k)) hden_k ih.2).of_eq fun Q ↦ ?_⟩
          · by_cases hr : (Q.sum / 2) % q0Coeff.den = k
            · simp [hr, g_k]
            · have hiff : (Q.sum / 2) % q0Coeff.den < k + 1 ↔ (Q.sum / 2) % q0Coeff.den < k := by
                omega
              simp [hr, hiff]
          · by_cases hr : (Q.sum / 2) % q0Coeff.den = k
            · simp [hr, g_k]
            · have hiff : (Q.sum / 2) % q0Coeff.den < k + 1 ↔ (Q.sum / 2) % q0Coeff.den < k := by
                omega
              simp [hr, hiff]
      have hspec := hcase_r q0Coeff.den
      have hq0_num : ComputableInPolyTime enc encodeBinaryInt
          (fun Q : List ℕ ↦ (((Q.sum / 2 : ℕ) : ℚ) * q0Coeff).num) :=
        hspec.1.of_eq fun Q ↦ by
          have hr_lt : (Q.sum / 2) % q0Coeff.den < q0Coeff.den := Nat.mod_lt _ q0Coeff.den_pos
          simp only [hr_lt, ↓reduceIte]
          exact (rat_mul_nat_num_den (Q.sum / 2) q0Coeff).1.symm
      have hq0_den : ComputableInPolyTime enc encodeBinaryInt
          (fun Q : List ℕ ↦ ((((Q.sum / 2 : ℕ) : ℚ) * q0Coeff).den : ℤ)) :=
        hspec.2.of_eq fun Q ↦ by
          have hr_lt : (Q.sum / 2) % q0Coeff.den < q0Coeff.den := Nat.mod_lt _ q0Coeff.den_pos
          simp only [hr_lt, ↓reduceIte]
          exact (rat_mul_nat_num_den (Q.sum / 2) q0Coeff).2.symm
      refine (papp (pconst (encodeBinaryIntList [(1 : ℤ), (1 : ℤ)]))
        (papp (pIntSingleton hq0_num) (pIntSingleton hq0_den))).of_eq fun Q ↦ ?_
      rw [← encodeBinaryIntList_append_eq, ← encodeBinaryIntList_append_eq]
      refine congrArg encodeBinaryIntList ?_
      have hfin_map : (List.finRange d).map Fin.val = List.range d :=
        List.ext_getElem (by simp) fun i hi _ ↦ by simp
      have hfr1 : (List.finRange d).map Fin.val = [0] := by rw [hfin_map, hd1, List.range_one]
      have hrhs_fn : ((List.finRange (minpoly ℚ α).natDegree).flatMap fun h ↦
          [((rouPartitionToExpEq α hα0 hα1 Q).rhsCoord 0 h).num,
            (((rouPartitionToExpEq α hα0 hα1 Q).rhsCoord 0 h).den : ℤ)]) =
          ((List.finRange d).map Fin.val).flatMap (fun h : ℕ ↦
            [(if h = 0 then ((Q.sum / 2 : ℕ) : ℚ) * q0Coeff else 0).num,
              ((if h = 0 then ((Q.sum / 2 : ℕ) : ℚ) * q0Coeff else 0).den : ℤ)]) := by
        rw [List.flatMap_map]
        refine List.flatMap_congr fun h _ ↦ ?_
        simp [rouPartitionToExpEq, show (minpoly ℚ α).natDegree = 1 from hd1, q0Coeff]
      change [(1 : ℤ), (1 : ℤ)] ++
          ([(((Q.sum / 2 : ℕ) : ℚ) * q0Coeff).num] ++
            [((((Q.sum / 2 : ℕ) : ℚ) * q0Coeff).den : ℤ)]) =
          [(1 : ℤ), (d : ℤ)] ++
            ((List.finRange (minpoly ℚ α).natDegree).flatMap fun h ↦
              [((rouPartitionToExpEq α hα0 hα1 Q).rhsCoord 0 h).num,
                (((rouPartitionToExpEq α hα0 hα1 Q).rhsCoord 0 h).den : ℤ)])
      rw [hrhs_fn, hfr1, hd1]
      simp
    · have hd2 : 2 ≤ d := by omega
      let rhsTail : List ℤ := (1 : ℤ) :: ((List.range (d - 2)).flatMap fun _ ↦ [(0 : ℤ), 1])
      refine (papp (pconst (encodeBinaryIntList [(1 : ℤ), (d : ℤ)]))
        (papp (pIntSingleton hLz)
          (papp (pconst (encodeBinaryIntList [(1 : ℤ)]))
            (papp (pIntSingleton hLz) (pconst (encodeBinaryIntList rhsTail)))))).of_eq fun Q ↦ ?_
      rw [← encodeBinaryIntList_append_eq, ← encodeBinaryIntList_append_eq,
        ← encodeBinaryIntList_append_eq, ← encodeBinaryIntList_append_eq]
      refine congrArg encodeBinaryIntList ?_
      have hfin_map : (List.finRange d).map Fin.val =
          0 :: 1 :: (List.range (d - 2)).map (· + 2) := by
        refine List.ext_getElem (by simp; omega) fun i hi _ ↦ ?_
        rcases i with _ | _ | i' <;> simp [List.getElem_cons_succ]
      have hrhs_fn : ((List.finRange (minpoly ℚ α).natDegree).flatMap fun h ↦
          [((rouPartitionToExpEq α hα0 hα1 Q).rhsCoord 0 h).num,
            (((rouPartitionToExpEq α hα0 hα1 Q).rhsCoord 0 h).den : ℤ)]) =
          ((List.finRange d).map Fin.val).flatMap (fun h : ℕ ↦
            [(if h = 0 ∨ h = 1 then ((Q.sum / 2 : ℕ) : ℚ) else 0).num,
              ((if h = 0 ∨ h = 1 then ((Q.sum / 2 : ℕ) : ℚ) else 0).den : ℤ)]) := by
        rw [List.flatMap_map]
        refine List.flatMap_congr fun h _ ↦ ?_
        simp [rouPartitionToExpEq, show (minpoly ℚ α).natDegree ≠ 1 from hd1]
      have hrp : ((List.finRange (minpoly ℚ α).natDegree).flatMap fun h ↦
          [((rouPartitionToExpEq α hα0 hα1 Q).rhsCoord 0 h).num,
            (((rouPartitionToExpEq α hα0 hα1 Q).rhsCoord 0 h).den : ℤ)]) =
          [((Q.sum / 2 : ℕ) : ℤ), 1, ((Q.sum / 2 : ℕ) : ℤ), 1] ++
            ((List.range (d - 2)).flatMap fun _ ↦ [(0 : ℤ), 1]) := by
        rw [hrhs_fn, hfin_map, List.flatMap_cons, List.flatMap_cons, List.flatMap_map]
        simp only [↓reduceIte, true_or, or_true, Rat.num_natCast, Rat.den_natCast,
          Nat.cast_one, List.cons_append, List.nil_append]
        have htail_r : (List.range (d - 2)).flatMap (fun x ↦
            [(if x + 2 = 0 ∨ x + 2 = 1 then ((Q.sum / 2 : ℕ) : ℚ) else 0).num,
              ((if x + 2 = 0 ∨ x + 2 = 1 then ((Q.sum / 2 : ℕ) : ℚ) else 0).den : ℤ)]) =
            (List.range (d - 2)).flatMap fun _ ↦ [(0 : ℤ), 1] :=
          List.flatMap_congr fun k _ ↦ by simp
        rw [htail_r]
      change [(1 : ℤ), (d : ℤ)] ++
          ([((Q.sum / 2 : ℕ) : ℤ)] ++ ([1] ++ ([((Q.sum / 2 : ℕ) : ℤ)] ++ rhsTail))) =
          [(1 : ℤ), (d : ℤ)] ++
            ((List.finRange (minpoly ℚ α).natDegree).flatMap fun h ↦
              [((rouPartitionToExpEq α hα0 hα1 Q).rhsCoord 0 h).num,
                (((rouPartitionToExpEq α hα0 hα1 Q).rhsCoord 0 h).den : ℤ)])
      rw [hrp]
      simp [rhsTail]
  have hvalidBranch : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun Q ↦ encodeRawExpSystem (rouPartitionToExpEq α hα0 hα1 Q).toRawInput) := by
    have h1 := papp (pconst (encodeBinaryIntList [(1 : ℤ)]))
      (papp (pIntSingleton hkz)
        (pconst (encodeBinaryIntList ([(1 : ℤ), (cPoly.length : ℤ)] ++ cPoly))))
    have h2 := papp (pconst (encodeBinaryIntList [(1 : ℤ)]))
      (papp (pIntSingleton hkz) hlhsAll)
    refine (papp h1 (papp h2 hrhsEnc)).of_eq fun Q ↦ ?_
    have hlhs_encode : encodeBinaryIntList ((List.range Q.length).flatMap fun i ↦
        (d : ℤ) :: (Q.getD i 0 : ℤ) :: lhsTail) =
        (List.range Q.length).flatMap fun i ↦
          encodeBinaryIntList ((d : ℤ) :: (Q.getD i 0 : ℤ) :: lhsTail) := by
      induction (List.range Q.length) with
      | nil => simp
      | cons i is ih =>
        simp only [List.flatMap_cons, encodeBinaryIntList_append_eq, ih]
    have h2' : encodeBinaryIntList [(1 : ℤ)] ++
        (encodeBinaryIntList [(Q.length : ℤ)] ++
          (List.range Q.length).flatMap fun i ↦
            encodeBinaryIntList ((d : ℤ) :: (Q.getD i 0 : ℤ) :: lhsTail)) =
        encodeBinaryIntList ([(1 : ℤ), (Q.length : ℤ)] ++
          ((List.range Q.length).flatMap fun i ↦
            (d : ℤ) :: (Q.getD i 0 : ℤ) :: lhsTail)) := by
      rw [← hlhs_encode, ← encodeBinaryIntList_append_eq, ← encodeBinaryIntList_append_eq]
      rfl
    rw [h2', ← encodeBinaryIntList_append_eq, ← encodeBinaryIntList_append_eq,
      ← encodeBinaryIntList_append_eq, ← encodeBinaryIntList_append_eq,
      encodeRawExpSystem_def, toRawInput_toIntList_singleEq]
    refine congrArg encodeBinaryIntList ?_
    have hlhs_eq : ((List.finRange Q.length).flatMap fun j : Fin Q.length ↦
        (d : ℤ) :: ((List.finRange d).flatMap fun h : Fin d ↦
          [(if (h : ℕ) = 0 then (Q[j] : ℚ) else 0).num,
            ((if (h : ℕ) = 0 then (Q[j] : ℚ) else 0).den : ℤ)])) =
        (List.range Q.length).flatMap fun i ↦ (d : ℤ) :: (Q.getD i 0 : ℤ) :: lhsTail := by
      have hfin_Q : (List.finRange Q.length).map Fin.val = List.range Q.length :=
        List.ext_getElem (by simp) fun i hi _ ↦ by simp
      have hfin_d : (List.finRange d).map Fin.val = 0 :: (List.range (d - 1)).map (· + 1) :=
        List.ext_getElem (by simp; omega) fun i hi _ ↦ by
          cases i <;> simp [List.getElem_cons_succ]
      have htail_val (q : ℕ) : ((List.finRange d).flatMap fun h : Fin d ↦
          [(if (h : ℕ) = 0 then (q : ℚ) else 0).num,
            ((if (h : ℕ) = 0 then (q : ℚ) else 0).den : ℤ)]) =
          (q : ℤ) :: lhsTail := by
        have h1 : ((List.finRange d).flatMap fun h : Fin d ↦
            [(if (h : ℕ) = 0 then (q : ℚ) else 0).num,
              ((if (h : ℕ) = 0 then (q : ℚ) else 0).den : ℤ)]) =
            ((List.finRange d).map Fin.val).flatMap fun i : ℕ ↦
              [(if i = 0 then (q : ℚ) else 0).num,
                ((if i = 0 then (q : ℚ) else 0).den : ℤ)] := by
          rw [List.flatMap_map]
        rw [h1, hfin_d, List.flatMap_cons, List.flatMap_map]
        simp only [ite_true, Rat.num_natCast, Rat.den_natCast, Nat.cast_one,
          List.cons_append, List.nil_append, lhsTail]
        have htail_01 : (List.range (d - 1)).flatMap (fun x ↦
            [(if x + 1 = 0 then (q : ℚ) else 0).num,
              ((if x + 1 = 0 then (q : ℚ) else 0).den : ℤ)]) =
            (List.range (d - 1)).flatMap fun _ ↦ [(0 : ℤ), 1] :=
          List.flatMap_congr fun k _ ↦ by simp
        rw [htail_01]
      have hlhs_j : (List.finRange Q.length).flatMap (fun j : Fin Q.length ↦
          (d : ℤ) :: ((List.finRange d).flatMap fun h : Fin d ↦
            [(if (h : ℕ) = 0 then (Q[j] : ℚ) else 0).num,
              ((if (h : ℕ) = 0 then (Q[j] : ℚ) else 0).den : ℤ)])) =
          (List.finRange Q.length).flatMap (fun j : Fin Q.length ↦
            (d : ℤ) :: (Q.getD j.1 0 : ℤ) :: lhsTail) := by
        refine List.flatMap_congr fun j _ ↦ ?_
        rw [htail_val Q[j], List.getD_eq_getElem?_getD, List.getElem?_eq_getElem j.2]
        rfl
      rw [hlhs_j]
      have h2' : ((List.finRange Q.length).flatMap fun j : Fin Q.length ↦
          (d : ℤ) :: (Q.getD j.1 0 : ℤ) :: lhsTail) =
          ((List.finRange Q.length).map Fin.val).flatMap fun i ↦
            (d : ℤ) :: (Q.getD i 0 : ℤ) :: lhsTail := by
        rw [List.flatMap_map]
      rw [h2', hfin_Q]
    change [(1 : ℤ), (Q.length : ℤ), 1, (cPoly.length : ℤ)] ++ cPoly ++
        ([(1 : ℤ), (Q.length : ℤ)] ++
          ((List.range Q.length).flatMap fun i ↦ (d : ℤ) :: (Q.getD i 0 : ℤ) :: lhsTail) ++
          ([(1 : ℤ), (d : ℤ)] ++ (List.finRange d).flatMap fun h ↦
            [((rouPartitionToExpEq α hα0 hα1 Q).rhsCoord 0 h).num,
              (((rouPartitionToExpEq α hα0 hα1 Q).rhsCoord 0 h).den : ℤ)])) = _
    simp only [cPoly, d] at hlhs_eq ⊢
    rw [← hlhs_eq]
    simp only [rouPartitionToExpEq, List.length_map, List.length_range, List.cons_append,
      List.nil_append, List.append_assoc]
    rfl
  exact (ComputableInPolyTime.ite hvalid hvalidBranch
    (pconst (encodeRawExpSystem (unsolvableExpEq α hα0 hα1).toRawInput))).of_eq fun Q ↦ by
      dsimp only [rouPartitionToRawInput]
      split_ifs <;> rfl

/-- **Proposition 2.1 (`PolyTimeManyOneReducible`)**: positive binary `Partition` polynomial-time
many-one reduces to `fixedBaseSingleEqLanguage α` for every root of unity `α ∈ 𝒰 \ {1}`. -/
theorem polyTimeManyOneReducible_posPartition_fixedBaseSingleEq {α : AlgebraicClosure ℚ}
    (hα0 : α ≠ 0) (hα1 : α ≠ 1) (hROU : IsOfFinOrder α) :
    PolyTimeManyOneReducible encodeBinaryNatList (id : List Bool → List Bool)
      posPartitionLanguage (fixedBaseSingleEqLanguage α) := by
  refine polyTimeManyOneReducible_iff.mpr
    ⟨fun Q ↦ encodeRawExpSystem (rouPartitionToRawInput α hα0 hα1 Q),
      computableInPolyTime_rouPartitionToRawInput hα0 hα1, fun Q ↦ ?_⟩
  dsimp only [rouPartitionToRawInput]
  by_cases hvalid : isValidPosPartitionCand Q = true
  · simp only [hvalid, ↓reduceIte]
    have hmem := encodeRawExpSystem_toRawInput_mem_fixedBase_iff
      (E₀ := rouPartitionToExpEq α hα0 hα1 Q) (α := α) rfl
    rw [hmem]
    obtain ⟨hlen, hpos, heven⟩ := (isValidPosPartitionCand_eq_true_iff Q).mp hvalid
    exact rouPartitionToExpEq_hasSolution_iff hα0 hα1 hROU hlen hpos heven
  · simp only [hvalid, Bool.false_eq_true, ↓reduceIte]
    have hmem := encodeRawExpSystem_toRawInput_mem_fixedBase_iff
      (E₀ := unsolvableExpEq α hα0 hα1) (α := α) rfl
    rw [hmem]
    refine ⟨fun hQ ↦ ?_, fun hsol ↦ absurd hsol (unsolvableExpEq_not_hasSolution hα0 hα1)⟩
    exfalso
    apply hvalid
    rw [isValidPosPartitionCand_eq_true_iff]
    rw [mem_posPartitionLanguage_iff, mem_partitionLanguage_iff] at hQ
    rcases hQ with ⟨hlen, hpos, mask, hmlen, hmeq⟩
    refine ⟨hlen, hpos, ?_⟩
    have htot := maskedSum_true_add_false Q mask hmlen
    exact ⟨maskedSum Q mask true, by omega⟩

private lemma computableInPolyTime_embed_binaryNatList :
    ComputableInPolyTime (id : List Bool → List Bool) encodeBinaryNatList
      (fun bs : List Bool ↦ bs.map fun b ↦ if b then 1 else 0) := by
  have hraw := (plen (computableInPolyTime_id (id : List Bool → List Bool))).build_flatMap_bool
    (ComputableInPolyTime.ite (pgetD pfst psnd)
      (pconst [true, true, false, false]) (pconst [false, false]))
  refine of_raw (hraw.of_eq fun bs ↦ ?_)
  rw [encodeBinaryNatList_eq_encodeFramedBoolLists, encodeFramedBoolLists_def, List.flatMap_map]
  have hmap : bs = (List.range bs.length).map fun i ↦ bs.getD i false := by
    refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  have hcongr : (List.range bs.length).flatMap (fun i ↦
      if bs.getD i false then [true, true, false, false] else [false, false]) =
      (((List.range bs.length).map fun i ↦ bs.getD i false).map
        (fun b ↦ if b then 1 else 0)).flatMap (fun a ↦
          (encodeBinaryNat a).flatMap (fun b ↦ [true, b]) ++ [false, false]) := by
    rw [List.flatMap_map, List.flatMap_map]
    refine List.flatMap_congr fun i _ ↦ ?_
    cases bs.getD i false <;> simp [encodeBinaryNat_def, Nat.one_bits]
  conv_lhs => change (List.range bs.length).flatMap (fun i ↦
    if bs.getD i false then [true, true, false, false] else [false, false])
  conv_rhs => rw [hmap]
  exact hcongr

private lemma computableInPolyTime_retract_binaryNatList :
    ComputableInPolyTime encodeBinaryNatList (id : List Bool → List Bool)
      (fun ns : List ℕ ↦ ns.map fun n ↦ decide (n ≠ 0)) := by
  have hbound := computableInPolyTime_binaryNatList_length
  have hf := (computableInPolyTime_binaryNatList_getD.comp
    computableInPolyTime_binaryNat_isZero).not
  refine (hbound.build_bool_list hf).of_eq fun ns ↦ ?_
  refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
  simp only [List.length_map, List.length_range] at hi
  simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD, Function.comp_apply]
  rw [List.getElem?_eq_getElem hi, Option.getD_some]
  by_cases h0 : ns[i] = 0 <;> simp [h0]

private lemma retract_embed_binaryNatList (bs : List Bool) :
    (bs.map fun b ↦ if b then 1 else 0).map (fun n ↦ decide (n ≠ 0)) = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    cases b
    · simpa using ih
    · simpa using ih

/-- **Corollary 2.2 (Part 1, $\mathrm{NP}$-hardness)**: for every root of unity
`α ∈ AlgebraicClosure ℚ` (`α ≠ 0`, `α ≠ 1`), `fixedBaseSingleEqLanguage α` is $\mathrm{NP}$-hard
under binary encoding `id : List Bool → List Bool`. -/
theorem fixedBaseSingleEqLanguage_isNPHard_of_isOfFinOrder {α : AlgebraicClosure ℚ}
    (hα0 : α ≠ 0) (hα1 : α ≠ 1) (hROU : IsOfFinOrder α) :
    IsNPHard (id : List Bool → List Bool) (fixedBaseSingleEqLanguage α) :=
  posPartitionLanguage_isNPHard.of_retract_manyOneReducible
    (polyTimeManyOneReducible_posPartition_fixedBaseSingleEq hα0 hα1 hROU)
    (fun bs ↦ bs.map fun b ↦ if b then 1 else 0) (fun ns ↦ ns.map fun n ↦ decide (n ≠ 0))
    computableInPolyTime_embed_binaryNatList computableInPolyTime_retract_binaryNatList
    retract_embed_binaryNatList

/-- Polynomial-time many-one reduction from positive binary `Partition` to the uniform Diophantine
system problem `uniformExpSystemLanguage` (using `α = -1`). -/
theorem polyTimeManyOneReducible_posPartition_uniformExpSystem :
    PolyTimeManyOneReducible encodeBinaryNatList (id : List Bool → List Bool)
      posPartitionLanguage uniformExpSystemLanguage := by
  have hm1_0 : (-1 : AlgebraicClosure ℚ) ≠ 0 := by norm_num
  have hm1_1 : (-1 : AlgebraicClosure ℚ) ≠ 1 := by norm_num
  have hm1_rou : IsOfFinOrder (-1 : AlgebraicClosure ℚ) :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨2, two_pos, by norm_num⟩
  refine polyTimeManyOneReducible_iff.mpr
    ⟨fun Q ↦ encodeRawExpSystem (rouPartitionToRawInput (-1) hm1_0 hm1_1 Q),
      computableInPolyTime_rouPartitionToRawInput hm1_0 hm1_1, fun Q ↦ ?_⟩
  dsimp only [rouPartitionToRawInput]
  by_cases hvalid : isValidPosPartitionCand Q = true
  · simp only [hvalid, ↓reduceIte]
    have hmem := encodeRawExpSystem_toRawInput_neg_one_mem_uniform_iff
      (E₀ := rouPartitionToExpEq (-1) hm1_0 hm1_1 Q) rfl
    rw [hmem]
    obtain ⟨hlen, hpos, heven⟩ := (isValidPosPartitionCand_eq_true_iff Q).mp hvalid
    exact rouPartitionToExpEq_hasSolution_iff hm1_0 hm1_1 hm1_rou hlen hpos heven
  · simp only [hvalid, Bool.false_eq_true, ↓reduceIte]
    have hmem := encodeRawExpSystem_toRawInput_neg_one_mem_uniform_iff
      (E₀ := unsolvableExpEq (-1) hm1_0 hm1_1) rfl
    rw [hmem]
    refine ⟨fun hQ ↦ ?_, fun hsol ↦ absurd hsol (unsolvableExpEq_not_hasSolution hm1_0 hm1_1)⟩
    exfalso
    apply hvalid
    rw [isValidPosPartitionCand_eq_true_iff]
    rw [mem_posPartitionLanguage_iff, mem_partitionLanguage_iff] at hQ
    rcases hQ with ⟨hlen, hpos, mask, hmlen, hmeq⟩
    refine ⟨hlen, hpos, ?_⟩
    have htot := maskedSum_true_add_false Q mask hmlen
    exact ⟨maskedSum Q mask true, by omega⟩

/-- **Corollary 2.6 (`uniformExpSystemLanguage` $\mathrm{NP}$-hardness)**: the uniform Diophantine
system language `uniformExpSystemLanguage` is unconditionally $\mathrm{NP}$-hard under
`id : List Bool → List Bool`. -/
theorem uniformExpSystemLanguage_isNPHard :
    IsNPHard (id : List Bool → List Bool) uniformExpSystemLanguage :=
  posPartitionLanguage_isNPHard.of_retract_manyOneReducible
    polyTimeManyOneReducible_posPartition_uniformExpSystem
    (fun bs ↦ bs.map fun b ↦ if b then 1 else 0) (fun ns ↦ ns.map fun n ↦ decide (n ≠ 0))
    computableInPolyTime_embed_binaryNatList computableInPolyTime_retract_binaryNatList
    retract_embed_binaryNatList

end Papers.arxiv_2210_00086
