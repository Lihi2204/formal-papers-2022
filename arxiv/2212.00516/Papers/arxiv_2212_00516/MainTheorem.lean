module

public import PaperLib.RingTheory.LaurentSeries.PeriodicContinuedFraction
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2212_00516.Sequence

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.CharP.Two
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Topology.Algebra.InfiniteSum.Constructions

/-!
# Algebraic Equations for Derived Continued Fractions in $\mathbb{F}_2((1/t))$

This module formalizes the main theorem of Alain Lasjaunias's note
(`main.tex`, lines 56–133) under standard Lean axioms:

1. **Coefficient field $\mathbb{F}_2(\boldsymbol{\varepsilon})$**: `coeffField`, membership of
   all terms `ε n`, `derivedSeq ε k`, `uSeq ε n`, `epsPow ε n i`, and continuant transfer
   matrix entries `LaurentSeries.cfMat (derivedSeq ε) n i j` for type-$(l, d)$ sequences.
2. **Case 1 and $d = 1$ quadraticity**: `caseOne_isQuadratic` and `theorem_d_eq_one`, proving
   both the explicit $\beta^2 = A + B_0 \beta$ identity and degree-$2$ algebraicity of $\alpha$
   over $\mathbb{F}_2(\boldsymbol{\varepsilon})$.
3. **Series identities and linear system**: `hasSum_inv_uSeq`, `inv_cfLimit_eq_tsum`,
   `inv_cfLimit_pow_two_pow_eq_tsum`, partial sums `betaPart`, finite-prefix terms `zTerm`,
   and the exact linear equations `eq_system_row` over `Finset.range d`.
4. **Matrix $M(d)$, Cramer's rule, singular left-kernel elimination, and Main Theorem**:
   `coeffMatrix`, `coeffMatrixLift`, `rhsVector`, `cramerDet`, `cramerColDet`, the nonsingular
   formula `theorem_beta_eq_nonsingular`, the full linear-elimination formula `theorem_beta_eq`
   (covering both $\Delta(d) \ne 0$ and $\Delta(d) = 0$ via a nonzero left-kernel vector),
   `mainTheorem`, and the concrete joint witness `mainTheorem_nonvacuous`.
-/

public section

namespace Papers.arxiv_2212_00516

open Filter Topology
open scoped LaurentSeries Matrix Polynomial

private lemma charP_ratFunc_zmodTwo : CharP (RatFunc (ZMod 2)) 2 :=
  (RingHom.charP_iff (algebraMap (ZMod 2) (RatFunc (ZMod 2)))
    (RingHom.injective _) 2).mp inferInstance

private lemma charP_laurentSeries_zmodTwo : CharP (LaurentSeries (ZMod 2)) 2 :=
  (RingHom.charP_iff (HahnSeries.C : ZMod 2 →+* LaurentSeries (ZMod 2))
    (RingHom.injective _) 2).mp inferInstance

private lemma derivedSeq_natDegree_ge_one {ε : ℕ → Polynomial (ZMod 2)}
    (hdeg : ∀ n, 1 ≤ (ε n).natDegree) (n : ℕ) :
    1 ≤ (derivedSeq ε n).natDegree := by
  rw [derivedSeq_apply]
  exact hdeg _

private lemma eps_ne_zero_of_natDegree_ge_one {ε : ℕ → Polynomial (ZMod 2)}
    (hdeg : ∀ n, 1 ≤ (ε n).natDegree) (n : ℕ) :
    ε n ≠ 0 := by
  intro h0
  have h1 := hdeg n
  rw [h0, Polynomial.natDegree_zero] at h1
  omega

private lemma cfLimit_derivedSeq_ne_zero {ε : ℕ → Polynomial (ZMod 2)}
    (hdeg : ∀ n, 1 ≤ (ε n).natDegree) :
    LaurentSeries.cfLimit (derivedSeq ε) ≠ 0 := by
  refine LaurentSeries.cfLimit_ne_zero (fun n _ ↦ derivedSeq_natDegree_ge_one hdeg n) ?_
  rw [derivedSeq_zero]
  exact eps_ne_zero_of_natDegree_ge_one hdeg 0

/-! ### Coefficient Field $\mathbb{F}_2(\boldsymbol{\varepsilon})$ -/

section CoeffField

/-- The subfield $\mathbb{F}_2(\boldsymbol{\varepsilon}) \subseteq \mathbb{F}_2(t)$ generated over
$\mathbb{F}_2$ by the initial $l + d$ terms $\varepsilon_0, \dots, \varepsilon_{l+d-1}$. -/
noncomputable def coeffField (ε : ℕ → Polynomial (ZMod 2)) (l d : ℕ) :
    IntermediateField (ZMod 2) (RatFunc (ZMod 2)) :=
  IntermediateField.adjoin (ZMod 2)
    (Set.range fun i : Fin (l + d) ↦
      algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2)) (ε i))

/-- Definitional unfolding of `coeffField`. -/
theorem coeffField_def (ε : ℕ → Polynomial (ZMod 2)) (l d : ℕ) :
    coeffField ε l d =
      IntermediateField.adjoin (ZMod 2)
        (Set.range fun i : Fin (l + d) ↦
          algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2)) (ε i)) := by
  rfl

private lemma charP_coeffField {ε : ℕ → Polynomial (ZMod 2)} {l d : ℕ} :
    CharP (coeffField ε l d) 2 := by
  let _ : CharP (RatFunc (ZMod 2)) 2 := charP_ratFunc_zmodTwo
  exact (RingHom.charP_iff (coeffField ε l d).subtype Subtype.val_injective 2).mpr inferInstance

/-- Every generator $\varepsilon_i$ with `i < l + d` lies in `coeffField ε l d`. -/
theorem eps_lt_mem_coeffField (ε : ℕ → Polynomial (ZMod 2)) {l d i : ℕ} (hi : i < l + d) :
    algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2)) (ε i) ∈ coeffField ε l d :=
  IntermediateField.subset_adjoin (ZMod 2) _ ⟨⟨i, hi⟩, rfl⟩

/-- Every term $\varepsilon_n$ of a type-$(l, d)$ sequence lies in `coeffField ε l d`. -/
theorem eps_mem_coeffField {ε : ℕ → Polynomial (ZMod 2)} {l d : ℕ}
    (h : IsTypeOf ε l d) (n : ℕ) :
    algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2)) (ε n) ∈ coeffField ε l d := by
  by_cases hn : n < l + d
  · exact eps_lt_mem_coeffField ε hn
  · have hpos : 0 < d := ((isTypeOf_def _ _ _).mp h).1
    set k : ℕ := l + (n - l) % d
    have hk_lt : k < l + d := Nat.add_lt_add_left (Nat.mod_lt _ hpos) l
    have hk_eq : k + ((n - l) / d) * d = n := by
      have hdiv := Nat.div_add_mod (n - l) d
      rw [Nat.mul_comm] at hdiv
      omega
    have hper : ε (k + ((n - l) / d) * d) = ε k :=
      isTypeOf_add_mul h ((n - l) / d) (Nat.le_add_right l _)
    rw [← hk_eq, hper]
    exact eps_lt_mem_coeffField ε hk_lt

/-- Every term of the derived sequence `derivedSeq ε` lies in `coeffField ε l d`. -/
theorem derivedSeq_mem_coeffField {ε : ℕ → Polynomial (ZMod 2)} {l d : ℕ}
    (h : IsTypeOf ε l d) (k : ℕ) :
    algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2)) (derivedSeq ε k) ∈
      coeffField ε l d := by
  rw [derivedSeq_apply]
  exact eps_mem_coeffField h _

/-- Every entry of the continuant transfer matrix `LaurentSeries.cfMat (derivedSeq ε) n` lies
in `coeffField ε l d`. -/
theorem cfMat_entry_mem_coeffField {ε : ℕ → Polynomial (ZMod 2)} {l d : ℕ}
    (h : IsTypeOf ε l d) (n : ℕ) (i j : Fin 2) :
    algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2))
        (LaurentSeries.cfMat (derivedSeq ε) n i j) ∈
      coeffField ε l d := by
  induction n generalizing i j with
  | zero =>
    rw [LaurentSeries.cfMat_zero]
    fin_cases i <;> fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue, LaurentSeries.cfStepMat_00, derivedSeq_zero]
      exact eps_mem_coeffField h 0
    · simp
    · simp
    · simp
  | succ n ih =>
    rw [LaurentSeries.cfMat_succ, Matrix.mul_apply, Fin.sum_univ_two, map_add, map_mul, map_mul]
    refine add_mem (mul_mem (ih i 0) ?_) (mul_mem (ih i 1) ?_)
    · fin_cases j <;> simp [derivedSeq_mem_coeffField h (n + 1)]
    · fin_cases j <;> simp

/-- Every convergent numerator `uSeq ε n` lies in `coeffField ε l d`. -/
theorem uSeq_mem_coeffField {ε : ℕ → Polynomial (ZMod 2)} {l d : ℕ}
    (h : IsTypeOf ε l d) (n : ℕ) :
    algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2)) (uSeq ε n) ∈ coeffField ε l d := by
  cases n with
  | zero => simp [one_mem]
  | succ m =>
    rw [uSeq_of_pos ε (Nat.succ_pos m), LaurentSeries.cfNum_def]
    exact cfMat_entry_mem_coeffField h (2 ^ (m + 1) - 2) 0 0

/-- Every iterated squaring weight `epsPow ε n i` lies in `coeffField ε l d`. -/
theorem epsPow_mem_coeffField {ε : ℕ → Polynomial (ZMod 2)} {l d : ℕ}
    (h : IsTypeOf ε l d) (n i : ℕ) :
    algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2)) (epsPow ε n i) ∈ coeffField ε l d := by
  induction i with
  | zero => simp [one_mem]
  | succ i ih =>
    rw [epsPow_succ, map_mul, map_pow]
    exact mul_mem (pow_mem ih 2) (eps_mem_coeffField h (n + i))

end CoeffField

/-! ### Case 1 Quadraticity and the Case $d = 1$ -/

section QuadraticCases

private theorem natDegree_quadratic_eq_two {R : Type*} [Semiring R] {A B C : R} (hA : A ≠ 0) :
    (Polynomial.C A * Polynomial.X ^ 2 + Polynomial.C B * Polynomial.X + Polynomial.C C).natDegree =
      2 := by
  have hA2 : (Polynomial.C A * Polynomial.X ^ 2).natDegree = 2 :=
    Polynomial.natDegree_C_mul_X_pow 2 A hA
  have hlt : (Polynomial.C B * Polynomial.X + Polynomial.C C).natDegree <
      (Polynomial.C A * Polynomial.X ^ 2).natDegree := by
    rw [hA2]
    have h1 : (Polynomial.C B * Polynomial.X).natDegree ≤ 1 :=
      (Polynomial.natDegree_C_mul_le B Polynomial.X).trans Polynomial.natDegree_X_le
    have h0 : (Polynomial.C C).natDegree ≤ 0 := by rw [Polynomial.natDegree_C]
    exact lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (by omega)
  rw [add_assoc, Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, hA2]

/-- The continued fraction generated by `(a, b, a, c)^∞` satisfies a degree-$2$ polynomial
equation over $\mathbb{F}_2[t]$. -/
theorem caseOne_isQuadratic {a b c : Polynomial (ZMod 2)}
    (ha : 1 ≤ a.natDegree) (hb : 1 ≤ b.natDegree) (hc : 1 ≤ c.natDegree) :
    ∃ P : Polynomial (Polynomial (ZMod 2)),
      P.natDegree = 2 ∧
        Polynomial.eval₂ (LaurentSeries.polyAtInf (K := ZMod 2)).toRingHom
          (LaurentSeries.cfLimit (derivedSeq (caseOneSeq a b c))) P = 0 := by
  refine LaurentSeries.isQuadratic_cfLimit_of_purelyPeriodic (d := 4) ?_ (by omega)
    (derivedSeq_caseOneSeq_periodic a b c)
  intro n _
  rw [derivedSeq_caseOneSeq]
  split_ifs <;> assumption

/-- For type $(l, 1)$, the reciprocal $\beta = \alpha^{-1}$ satisfies an explicit quadratic
equation $\beta^2 = A + B_0 \beta$ over $\mathbb{F}_2(\boldsymbol{\varepsilon})$, and
$\alpha$ is algebraic of exact degree $2$ over $\mathbb{F}_2(\boldsymbol{\varepsilon})$. -/
theorem theorem_d_eq_one {ε : ℕ → Polynomial (ZMod 2)} {l : ℕ}
    (h : IsTypeOf ε l 1) (hdeg : ∀ n, 1 ≤ (ε n).natDegree) :
    let α := LaurentSeries.cfLimit (derivedSeq ε)
    let β := α⁻¹
    (∃ A B₀ : coeffField ε l 1,
      β ^ 2 = LaurentSeries.ratFuncAtInf A.1 + LaurentSeries.ratFuncAtInf B₀.1 * β) ∧
      (∃ P : Polynomial (coeffField ε l 1),
        P.natDegree = 2 ∧
          Polynomial.eval₂ (LaurentSeries.ratFuncAtInf.comp (coeffField ε l 1).subtype)
            α P = 0) := by
  dsimp only
  set s := derivedSeq ε
  set α := LaurentSeries.cfLimit s
  set β := α⁻¹
  have hs : ∀ n ≥ 1, 1 ≤ (s n).natDegree := fun n _ ↦ derivedSeq_natDegree_ge_one hdeg n
  have hD : 1 ≤ 2 ^ l := Nat.one_le_two_pow
  have hper : ∀ n, s (n + 2 ^ l) = s n := derivedSeq_periodic_of_type_one h
  have hquad := LaurentSeries.cfLimit_quadratic_eq_of_purelyPeriodic hs hD hper
  set M := LaurentSeries.cfMat s (2 ^ l - 1)
  set p := M 0 0
  set p' := M 0 1
  set q := M 1 0
  set q' := M 1 1
  change LaurentSeries.polyAtInf q * α ^ 2 + LaurentSeries.polyAtInf (q' - p) * α -
      LaurentSeries.polyAtInf p' = 0 at hquad
  have hα_ne : α ≠ 0 := cfLimit_derivedSeq_ne_zero hdeg
  have hq_ne : q ≠ 0 := by
    change LaurentSeries.cfDen s (2 ^ l - 1) ≠ 0
    exact LaurentSeries.cfDen_ne_zero hs (2 ^ l - 1)
  have hp'_ne : p' ≠ 0 := by
    intro hp'0
    rw [hp'0, map_zero, sub_zero] at hquad
    have hfac : (LaurentSeries.polyAtInf q * α + LaurentSeries.polyAtInf (q' - p)) * α = 0 := by
      linear_combination hquad
    have hlin : LaurentSeries.polyAtInf q * α + LaurentSeries.polyAtInf (q' - p) = 0 :=
      (mul_eq_zero.mp hfac).resolve_right hα_ne
    have hq_inf : LaurentSeries.polyAtInf q ≠ 0 :=
      mt LaurentSeries.polyAtInf_eq_zero_iff.mp hq_ne
    have hα_rat : α =
        LaurentSeries.ratFuncAtInf
          (-(algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2)) (q' - p) /
            algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2)) q)) := by
      rw [map_neg, LaurentSeries.ratFuncAtInf_div]
      apply eq_neg_of_add_eq_zero_left
      have hmul : LaurentSeries.polyAtInf q *
          (α + LaurentSeries.polyAtInf (q' - p) / LaurentSeries.polyAtInf q) = 0 := by
        rw [mul_add, mul_div_cancel₀ _ hq_inf, hlin]
      exact (mul_eq_zero.mp hmul).resolve_left hq_inf
    exact LaurentSeries.cfLimit_not_mem_range_ratFuncAtInf hs ⟨_, hα_rat.symm⟩
  have hq_mem : algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2)) q ∈ coeffField ε l 1 :=
    cfMat_entry_mem_coeffField h (2 ^ l - 1) 1 0
  have hp'_mem : algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2)) p' ∈ coeffField ε l 1 :=
    cfMat_entry_mem_coeffField h (2 ^ l - 1) 0 1
  have hqp_mem :
      algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2)) (q' - p) ∈ coeffField ε l 1 := by
    rw [map_sub]
    exact sub_mem (cfMat_entry_mem_coeffField h (2 ^ l - 1) 1 1)
      (cfMat_entry_mem_coeffField h (2 ^ l - 1) 0 0)
  let _ : CharP (LaurentSeries (ZMod 2)) 2 := charP_laurentSeries_zmodTwo
  constructor
  · refine ⟨⟨algebraMap _ _ q / algebraMap _ _ p', div_mem hq_mem hp'_mem⟩,
      ⟨algebraMap _ _ (q' - p) / algebraMap _ _ p', div_mem hqp_mem hp'_mem⟩, ?_⟩
    rw [LaurentSeries.ratFuncAtInf_div, LaurentSeries.ratFuncAtInf_div]
    have hp'_inf : LaurentSeries.polyAtInf p' ≠ 0 :=
      mt LaurentSeries.polyAtInf_eq_zero_iff.mp hp'_ne
    have hmul_ne : LaurentSeries.polyAtInf p' * α ^ 2 ≠ 0 :=
      mul_ne_zero hp'_inf (pow_ne_zero 2 hα_ne)
    apply mul_right_cancel₀ hmul_ne
    have hdiff : LaurentSeries.polyAtInf p' =
        LaurentSeries.polyAtInf q * α ^ 2 + LaurentSeries.polyAtInf (q' - p) * α := by
      have hneg := CharTwo.neg_eq (LaurentSeries.polyAtInf p')
      rw [sub_eq_add_neg, hneg] at hquad
      exact eq_of_sub_eq_zero (by
        rw [sub_eq_add_neg, CharTwo.neg_eq, add_comm (LaurentSeries.polyAtInf p')]
        exact hquad)
    calc
      β ^ 2 * (LaurentSeries.polyAtInf p' * α ^ 2)
          = LaurentSeries.polyAtInf p' * (α⁻¹ * α) ^ 2 := by dsimp only [β]; ring
      _ = LaurentSeries.polyAtInf p' := by rw [inv_mul_cancel₀ hα_ne, one_pow, mul_one]
      _ = LaurentSeries.polyAtInf q * α ^ 2 + LaurentSeries.polyAtInf (q' - p) * α := hdiff
      _ = (LaurentSeries.polyAtInf q / LaurentSeries.polyAtInf p' +
            LaurentSeries.polyAtInf (q' - p) / LaurentSeries.polyAtInf p' * β) *
            (LaurentSeries.polyAtInf p' * α ^ 2) := by
          dsimp only [β]
          field_simp [hp'_inf, hα_ne]
  · set c₂ : coeffField ε l 1 := ⟨algebraMap _ _ q, hq_mem⟩
    set c₁ : coeffField ε l 1 := ⟨algebraMap _ _ (q' - p), hqp_mem⟩
    set c₀ : coeffField ε l 1 := ⟨-algebraMap _ _ p', neg_mem hp'_mem⟩
    have hc₂_ne : c₂ ≠ 0 := by
      intro h0
      apply hq_ne
      have hval := congrArg Subtype.val h0
      change algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2)) q = 0 at hval
      exact (injective_iff_map_eq_zero _).mp
        (IsFractionRing.injective (Polynomial (ZMod 2)) (RatFunc (ZMod 2))) q hval
    refine ⟨Polynomial.C c₂ * Polynomial.X ^ 2 + Polynomial.C c₁ * Polynomial.X + Polynomial.C c₀,
      natDegree_quadratic_eq_two hc₂_ne, ?_⟩
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      Polynomial.eval₂_X_pow, Polynomial.eval₂_X, RingHom.coe_comp, Function.comp_apply]
    change LaurentSeries.ratFuncAtInf (algebraMap _ _ q) * α ^ 2 +
        LaurentSeries.ratFuncAtInf (algebraMap _ _ (q' - p)) * α +
        LaurentSeries.ratFuncAtInf (-algebraMap _ _ p') = 0
    rw [LaurentSeries.ratFuncAtInf_algebraMap, LaurentSeries.ratFuncAtInf_algebraMap,
      map_neg, LaurentSeries.ratFuncAtInf_algebraMap, ← sub_eq_add_neg]
    exact hquad

end QuadraticCases

/-! ### Series Identities `eq(i)`, Partition $F \cup \bigcup E_j$, and System `Eq(i)` -/

section SeriesAndSystem

private lemma hasSum_pow_two_pow {ι : Type*} {f : ι → LaurentSeries (ZMod 2)}
    {s : LaurentSeries (ZMod 2)} (hf : HasSum f s) (i : ℕ) :
    HasSum (fun m ↦ f m ^ 2 ^ i) (s ^ 2 ^ i) := by
  induction i with
  | zero => simpa using hf
  | succ i ih =>
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    simpa only [← pow_mul, ← pow_succ] using LaurentSeries.hasSum_pow_char 2 ih

/-- Series expansion `eq(0)` for $\beta = \alpha^{-1} = \sum_{m \ge 1} u_m^{-1}$. -/
theorem hasSum_inv_uSeq {ε : ℕ → Polynomial (ZMod 2)}
    (hdeg : ∀ n, 1 ≤ (ε n).natDegree) :
    HasSum (fun m : ℕ ↦ (LaurentSeries.polyAtInf (uSeq ε (m + 1)))⁻¹)
      (LaurentSeries.cfLimit (derivedSeq ε))⁻¹ := by
  have hne : ∀ n, ε n ≠ 0 := eps_ne_zero_of_natDegree_ge_one hdeg
  have hs : ∀ n ≥ 1, 1 ≤ (derivedSeq ε n).natDegree :=
    fun n _ ↦ derivedSeq_natDegree_ge_one hdeg n
  have hs0 : derivedSeq ε 0 ≠ 0 := by
    rw [derivedSeq_zero]
    exact hne 0
  have htend : Tendsto (fun m ↦ (LaurentSeries.cfConv (derivedSeq ε) m)⁻¹) atTop
      (nhds (LaurentSeries.cfLimit (derivedSeq ε))⁻¹) :=
    LaurentSeries.tendsto_inv_cfConv_inv_cfLimit hs hs0
  have hsub : Tendsto (fun n : ℕ ↦ 2 ^ n - 2) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    refine ⟨b + 2, fun n hn ↦ ?_⟩
    have hlt : n < 2 ^ n := Nat.lt_two_pow_self
    omega
  have hcomp : Tendsto (fun n : ℕ ↦ (LaurentSeries.cfConv (derivedSeq ε) (2 ^ n - 2))⁻¹)
      atTop (nhds (LaurentSeries.cfLimit (derivedSeq ε))⁻¹) := htend.comp hsub
  refine LaurentSeries.hasSum_of_tendsto_partialSum ?_
  refine hcomp.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [Nat.succ_eq_add_one]
  exact inv_cfConv_two_pow_sub_two ε hne k

/-- `tsum` form of `eq(0)`: $\beta = \sum_{m \ge 0} u_{m+1}^{-1}$. -/
theorem inv_cfLimit_eq_tsum {ε : ℕ → Polynomial (ZMod 2)}
    (hdeg : ∀ n, 1 ≤ (ε n).natDegree) :
    (LaurentSeries.cfLimit (derivedSeq ε))⁻¹ =
      ∑' m : ℕ, (LaurentSeries.polyAtInf (uSeq ε (m + 1)))⁻¹ :=
  (hasSum_inv_uSeq hdeg).tsum_eq.symm

/-- Frobenius series identity `eq(i)`:
$\beta^{2^i} = \sum_{m \ge 0} \varepsilon(m + 1, i) / u_{m + 1 + i}$. -/
theorem inv_cfLimit_pow_two_pow_eq_tsum {ε : ℕ → Polynomial (ZMod 2)}
    (hdeg : ∀ n, 1 ≤ (ε n).natDegree) (i : ℕ) :
    (LaurentSeries.cfLimit (derivedSeq ε))⁻¹ ^ 2 ^ i =
      ∑' m : ℕ,
        LaurentSeries.polyAtInf (epsPow ε (m + 1) i) /
          LaurentSeries.polyAtInf (uSeq ε (m + 1 + i)) := by
  have hne : ∀ n, ε n ≠ 0 := eps_ne_zero_of_natDegree_ge_one hdeg
  let _ : CharP (LaurentSeries (ZMod 2)) 2 := charP_laurentSeries_zmodTwo
  rw [inv_cfLimit_eq_tsum hdeg,
    LaurentSeries.tsum_pow_two_pow (hasSum_inv_uSeq hdeg).summable i]
  refine tsum_congr fun m ↦ ?_
  exact (polyAtInf_epsPow_div_uSeq hne (Nat.succ_pos m) i).symm

/-- Subseries $\beta_j = \sum_{m \ge 1} u_{md + l + j}^{-1}$ over $E_j$. -/
noncomputable def betaPart (ε : ℕ → Polynomial (ZMod 2)) (l d j : ℕ) :
    LaurentSeries (ZMod 2) :=
  ∑' m : ℕ, (LaurentSeries.polyAtInf (uSeq ε ((m + 1) * d + l + j)))⁻¹

/-- Definitional unfolding of `betaPart`. -/
theorem betaPart_def (ε : ℕ → Polynomial (ZMod 2)) (l d j : ℕ) :
    betaPart ε l d j =
      ∑' m : ℕ, (LaurentSeries.polyAtInf (uSeq ε ((m + 1) * d + l + j)))⁻¹ := by
  rfl

/-- Every subseries defining `betaPart ε l d j` is summable when `1 ≤ d`. -/
theorem summable_betaPart {ε : ℕ → Polynomial (ZMod 2)}
    (hdeg : ∀ n, 1 ≤ (ε n).natDegree) (l : ℕ) {d : ℕ} (hd : 1 ≤ d) (j : ℕ) :
    Summable (fun m : ℕ ↦ (LaurentSeries.polyAtInf (uSeq ε ((m + 1) * d + l + j)))⁻¹) := by
  let φ : ℕ → ℕ := fun m ↦ (m + 1) * d + l + j - 1
  have hφ_inj : Function.Injective φ := by
    intro m₁ m₂ hm
    dsimp only [φ] at hm
    have h1 : 1 ≤ (m₁ + 1) * d + l + j := by nlinarith
    have h2 : 1 ≤ (m₂ + 1) * d + l + j := by nlinarith
    have heq : (m₁ + 1) * d = (m₂ + 1) * d := by omega
    have hm12 := Nat.eq_of_mul_eq_mul_right hd heq
    omega
  have hcomp := (hasSum_inv_uSeq hdeg).summable.comp_injective hφ_inj
  refine hcomp.congr fun m ↦ ?_
  have hm1 : 1 ≤ (m + 1) * d + l + j := by nlinarith
  dsimp only [Function.comp_def, φ]
  rw [Nat.sub_add_cancel hm1]

/-- Finite-prefix rational term $z_i \in \mathbb{F}_2(\boldsymbol{\varepsilon})$ in the linear
system `Eq(i)`. -/
noncomputable def zTerm (ε : ℕ → Polynomial (ZMod 2)) (l d i : ℕ) : RatFunc (ZMod 2) :=
  (∑ k ∈ Finset.Ico (i + 1) (l + d),
    algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2)) (epsPow ε (k - i) i) /
      algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2)) (uSeq ε k)) +
    (if l = 0 ∧ i = d then 1 else 0)

/-- Definitional unfolding of `zTerm`. -/
theorem zTerm_def (ε : ℕ → Polynomial (ZMod 2)) (l d i : ℕ) :
    zTerm ε l d i =
      (∑ k ∈ Finset.Ico (i + 1) (l + d),
        algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2)) (epsPow ε (k - i) i) /
          algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2)) (uSeq ε k)) +
        (if l = 0 ∧ i = d then 1 else 0) := by
  rfl

/-- Every `zTerm ε l d i` lies in `coeffField ε l d`. -/
theorem zTerm_mem_coeffField {ε : ℕ → Polynomial (ZMod 2)} {l d : ℕ}
    (h : IsTypeOf ε l d) (i : ℕ) :
    zTerm ε l d i ∈ coeffField ε l d := by
  rw [zTerm_def]
  refine add_mem (sum_mem fun k _ ↦ ?_) ?_
  · exact div_mem (epsPow_mem_coeffField h (k - i) i) (uSeq_mem_coeffField h k)
  · split_ifs
    · exact one_mem _
    · exact zero_mem _

/-- Explicit formula for `zTerm ε l d 0` when `1 ≤ d`. -/
theorem zTerm_zero (ε : ℕ → Polynomial (ZMod 2)) (l : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    zTerm ε l d 0 =
      ∑ k ∈ Finset.Ico 1 (l + d),
        (algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2)) (uSeq ε k))⁻¹ := by
  rw [zTerm_def, zero_add, ite_eq_right (by omega), add_zero]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [one_div]

/-- Explicit value `zTerm ε 0 d d = 1`. -/
theorem zTerm_of_l_zero_d (ε : ℕ → Polynomial (ZMod 2)) (d : ℕ) :
    zTerm ε 0 d d = 1 := by
  rw [zTerm_def, Finset.Ico_eq_empty (by omega), Finset.sum_empty, zero_add,
    ite_eq_left ⟨rfl, rfl⟩]

private lemma epsPow_add_mul_eq {ε : ℕ → Polynomial (ZMod 2)} {l d : ℕ}
    (h : IsTypeOf ε l d) {n : ℕ} (m : ℕ) (hn : l ≤ n) (i : ℕ) :
    epsPow ε (n + m * d) i = epsPow ε n i := by
  cases i with
  | zero => simp
  | succ i => exact isTypeOf_add_mul (isTypeOf_epsPow h (Nat.succ_pos i)) m hn

private def tailEquiv (l d : ℕ) (hd : 1 ≤ d) :
    Fin d × ℕ ≃ {k : ℕ // l + d ≤ k} where
  toFun p := ⟨(p.2 + 1) * d + l + p.1.1, by nlinarith [p.1.isLt]⟩
  invFun k :=
    (⟨(k.1 - (l + d)) % d, Nat.mod_lt _ hd⟩, (k.1 - (l + d)) / d)
  left_inv p := by
    ext
    · have hsub : (p.2 + 1) * d + l + p.1.1 - (l + d) = p.1.1 + p.2 * d := by
        rw [Nat.add_mul, one_mul]
        omega
      simp only [hsub, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt p.1.isLt]
    · have hsub : (p.2 + 1) * d + l + p.1.1 - (l + d) = p.1.1 + p.2 * d := by
        rw [Nat.add_mul, one_mul]
        omega
      simp only [hsub, Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt p.1.isLt, zero_add]
  right_inv k := by
    apply Subtype.ext
    have hdiv := Nat.div_add_mod (k.1 - (l + d)) d
    have hk := k.2
    rw [Nat.mul_comm] at hdiv
    dsimp only
    rw [Nat.add_mul, one_mul]
    omega

private def splitTailEquiv (a b : ℕ) (hab : a ≤ b) :
    {k : ℕ // k ∈ Finset.Ico a b} ⊕ {k : ℕ // b ≤ k} ≃ {k : ℕ // a ≤ k} where
  toFun
    | .inl k => ⟨k.1, (Finset.mem_Ico.mp k.2).1⟩
    | .inr k => ⟨k.1, hab.trans k.2⟩
  invFun k :=
    if hk : k.1 < b then .inl ⟨k.1, Finset.mem_Ico.mpr ⟨k.2, hk⟩⟩
    else .inr ⟨k.1, Nat.le_of_not_lt hk⟩
  left_inv x := by
    rcases x with k | k
    · have hk := (Finset.mem_Ico.mp k.2).2
      simp [hk]
    · have hk : ¬ k.1 < b := Nat.not_lt.mpr k.2
      simp [hk]
  right_inv k := by
    by_cases hk : k.1 < b
    · simp [hk]
    · simp [hk]

private def succShiftEquiv (a : ℕ) :
    Unit ⊕ {k : ℕ // a + 1 ≤ k} ≃ {k : ℕ // a ≤ k} where
  toFun
    | .inl () => ⟨a, le_rfl⟩
    | .inr k => ⟨k.1, Nat.le_of_succ_le k.2⟩
  invFun k :=
    if hk : k.1 = a then .inl ()
    else .inr ⟨k.1, by have := k.2; omega⟩
  left_inv x := by
    rcases x with ⟨⟩ | k
    · simp
    · have hk : k.1 ≠ a := by have := k.2; omega
      simp [hk]
  right_inv k := by
    by_cases hk : k.1 = a
    · refine Subtype.ext ?_
      dsimp only
      simp [hk]
    · simp [hk]

private lemma sum_betaPart_eq_tsum_tail {ε : ℕ → Polynomial (ZMod 2)} {l d : ℕ}
    (h : IsTypeOf ε l d) (hdeg : ∀ n, 1 ≤ (ε n).natDegree) {i : ℕ} (hi : i ≤ d)
    (htail_sum : Summable (fun k : {k : ℕ // l + d ≤ k} ↦
      LaurentSeries.polyAtInf (epsPow ε (k.1 - i) i) /
        LaurentSeries.polyAtInf (uSeq ε k.1))) :
    ∑ j ∈ Finset.range d,
        LaurentSeries.polyAtInf (epsPow ε (d + l + j - i) i) * betaPart ε l d j =
      ∑' k : {k : ℕ // l + d ≤ k},
        LaurentSeries.polyAtInf (epsPow ε (k.1 - i) i) /
          LaurentSeries.polyAtInf (uSeq ε k.1) := by
  let f : ℕ → LaurentSeries (ZMod 2) := fun k ↦
    LaurentSeries.polyAtInf (epsPow ε (k - i) i) / LaurentSeries.polyAtInf (uSeq ε k)
  have hd : 1 ≤ d := ((isTypeOf_def _ _ _).mp h).1
  let φ := tailEquiv l d hd
  have hsum_prod : Summable (fun p : Fin d × ℕ ↦ f (φ p).1) :=
    (Equiv.summable_iff φ).mpr htail_sum
  have htsum_eq : (∑' k : {k : ℕ // l + d ≤ k}, f k.1) = ∑' p : Fin d × ℕ, f (φ p).1 :=
    (Equiv.tsum_eq φ (fun k ↦ f k.1)).symm
  have hb : ∀ b : Fin d, (∑' m : ℕ, f (φ (b, m)).1) =
      LaurentSeries.polyAtInf (epsPow ε (d + l + b.1 - i) i) * betaPart ε l d b.1 := by
    intro b
    have hrew : ∀ m : ℕ, f (φ (b, m)).1 =
        LaurentSeries.polyAtInf (epsPow ε (d + l + b.1 - i) i) *
          (LaurentSeries.polyAtInf (uSeq ε ((m + 1) * d + l + b.1)))⁻¹ := by
      intro m
      dsimp only [f]
      have hφ : (φ (b, m)).1 = (m + 1) * d + l + b.1 := rfl
      have hidx : (m + 1) * d + l + b.1 - i = (d + l + b.1 - i) + m * d := by
        rw [Nat.add_mul, one_mul]
        omega
      rw [hφ, hidx, epsPow_add_mul_eq h m (by omega) i, div_eq_mul_inv]
    simp_rw [hrew]
    rw [betaPart_def, (summable_betaPart hdeg l hd b.1).tsum_mul_left]
  rw [htsum_eq, hsum_prod.tsum_prod, tsum_fintype]
  simp_rw [hb]
  rw [← Fin.sum_univ_eq_sum_range (fun j ↦
    LaurentSeries.polyAtInf (epsPow ε (d + l + j - i) i) * betaPart ε l d j) d]

/-- Exact linear equation `Eq(i)` for $0 \le i \le d$ relating $\beta^{2^i}$, $z_i$, and the
subseries $\beta_0, \dots, \beta_{d-1}$. -/
theorem eq_system_row {ε : ℕ → Polynomial (ZMod 2)} {l d : ℕ}
    (h : IsTypeOf ε l d) (hdeg : ∀ n, 1 ≤ (ε n).natDegree) {i : ℕ} (hi : i ≤ d) :
    (LaurentSeries.cfLimit (derivedSeq ε))⁻¹ ^ 2 ^ i =
      LaurentSeries.ratFuncAtInf (zTerm ε l d i) +
        ∑ j ∈ Finset.range d,
          LaurentSeries.polyAtInf (epsPow ε (d + l + j - i) i) * betaPart ε l d j := by
  have hne : ∀ n, ε n ≠ 0 := eps_ne_zero_of_natDegree_ge_one hdeg
  let f : ℕ → LaurentSeries (ZMod 2) := fun k ↦
    LaurentSeries.polyAtInf (epsPow ε (k - i) i) / LaurentSeries.polyAtInf (uSeq ε k)
  let ψ : ℕ ≃ {k : ℕ // i + 1 ≤ k} :=
    { toFun := fun m ↦ ⟨m + 1 + i, by omega⟩
      invFun := fun k ↦ k.1 - (i + 1)
      left_inv := fun m ↦ by dsimp only; omega
      right_inv := fun k ↦ by apply Subtype.ext; have := k.2; dsimp only; omega }
  have hhas_m : HasSum (fun m : ℕ ↦ f (ψ m).1)
      ((LaurentSeries.cfLimit (derivedSeq ε))⁻¹ ^ 2 ^ i) := by
    have hpow := hasSum_pow_two_pow (hasSum_inv_uSeq hdeg) i
    refine hpow.congr_fun fun m ↦ ?_
    change LaurentSeries.polyAtInf (epsPow ε (m + 1 + i - i) i) /
        LaurentSeries.polyAtInf (uSeq ε (m + 1 + i)) = _
    rw [show m + 1 + i - i = m + 1 by omega]
    exact polyAtInf_epsPow_div_uSeq hne (Nat.succ_pos m) i
  have hsum_ge : Summable (fun k : {k : ℕ // i + 1 ≤ k} ↦ f k.1) :=
    (Equiv.summable_iff ψ).mp hhas_m.summable
  have htsum_ge : (LaurentSeries.cfLimit (derivedSeq ε))⁻¹ ^ 2 ^ i =
      ∑' k : {k : ℕ // i + 1 ≤ k}, f k.1 := by
    rw [← Equiv.tsum_eq ψ (fun k ↦ f k.1), hhas_m.tsum_eq]
  by_cases hle : i + 1 ≤ l + d
  · let σ := splitTailEquiv (i + 1) (l + d) hle
    have hsum_σ : Summable (fun x ↦ f (σ x).1) := (Equiv.summable_iff σ).mpr hsum_ge
    have hsum_inl : Summable (fun x : {k : ℕ // k ∈ Finset.Ico (i + 1) (l + d)} ↦
        f (σ (.inl x)).1) := hsum_σ.comp_injective Sum.inl_injective
    have hsum_inr : Summable (fun x : {k : ℕ // l + d ≤ k} ↦ f (σ (.inr x)).1) :=
      hsum_σ.comp_injective Sum.inr_injective
    have hsplit : ∑' k : {k : ℕ // i + 1 ≤ k}, f k.1 =
        (∑' k : {k : ℕ // k ∈ Finset.Ico (i + 1) (l + d)}, f k.1) +
          ∑' k : {k : ℕ // l + d ≤ k}, f k.1 := by
      rw [← Equiv.tsum_eq σ (fun k ↦ f k.1)]
      exact hsum_inl.tsum_sum hsum_inr
    have hfin : (∑' k : {k : ℕ // k ∈ Finset.Ico (i + 1) (l + d)}, f k.1) =
        LaurentSeries.ratFuncAtInf (zTerm ε l d i) := by
      rw [tsum_fintype, zTerm_def, ite_eq_right (by omega), add_zero, map_sum,
        ← Finset.sum_coe_sort (Finset.Ico (i + 1) (l + d))]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      exact (LaurentSeries.ratFuncAtInf_div _ _).symm
    rw [htsum_ge, hsplit, hfin, sum_betaPart_eq_tsum_tail h hdeg hi hsum_inr]
  · have hl0 : l = 0 := by omega
    have hid : i = d := by omega
    subst hl0
    subst hid
    have hd : 1 ≤ i := ((isTypeOf_def _ _ _).mp h).1
    let τ := succShiftEquiv i
    have hzero_unit : HasSum (fun _ : Unit ↦ f (τ (.inl ())).1) 1 := by
      have hterm : f (τ (.inl ())).1 = 1 := by
        dsimp only [f]
        have htau : (τ (.inl ())).1 = i := rfl
        rw [htau, Nat.sub_self, epsPow_zero_eq_uSeq ε hd]
        have hu : LaurentSeries.polyAtInf (uSeq ε i) ≠ 0 :=
          mt LaurentSeries.polyAtInf_eq_zero_iff.mp (uSeq_ne_zero hne hd)
        exact div_self hu
      rw [hterm]
      simp
    have hsum_τ : HasSum (fun x ↦ f (τ x).1)
        (1 + ∑' k : {k : ℕ // i + 1 ≤ k}, f k.1) :=
      hzero_unit.sum hsum_ge.hasSum
    have hsum_tail : Summable (fun k : {k : ℕ // 0 + i ≤ k} ↦ f k.1) := by
      rw [zero_add]
      exact (Equiv.summable_iff τ).mp hsum_τ.summable
    have htail_val : (∑' k : {k : ℕ // 0 + i ≤ k}, f k.1) =
        1 + (LaurentSeries.cfLimit (derivedSeq ε))⁻¹ ^ 2 ^ i := by
      rw [zero_add, ← Equiv.tsum_eq τ (fun k ↦ f k.1), hsum_τ.tsum_eq, htsum_ge]
    have hz : LaurentSeries.ratFuncAtInf (zTerm ε 0 i i) = 1 := by
      rw [zTerm_of_l_zero_d, map_one]
    let _ : CharP (LaurentSeries (ZMod 2)) 2 := charP_laurentSeries_zmodTwo
    rw [sum_betaPart_eq_tsum_tail h hdeg le_rfl hsum_tail, htail_val, hz]
    have h11 : (1 : LaurentSeries (ZMod 2)) + 1 = 0 := CharTwo.add_self_eq_zero 1
    calc
      (LaurentSeries.cfLimit (derivedSeq ε))⁻¹ ^ 2 ^ i
          = (1 + 1) + (LaurentSeries.cfLimit (derivedSeq ε))⁻¹ ^ 2 ^ i := by
          rw [h11, zero_add]
      _ = 1 + (1 + (LaurentSeries.cfLimit (derivedSeq ε))⁻¹ ^ 2 ^ i) := by ring

end SeriesAndSystem

/-! ### Matrix $M(d)$, Cramer Case, Singular Left-Kernel Elimination, and Main Theorem -/

section MainTheorem

/-- The $d \times d$ coefficient matrix $M(d)$ with $(i, j)$-entry $\varepsilon(d + l + j - i, i)$
in $\mathbb{F}_2(t)$. -/
noncomputable def coeffMatrix (ε : ℕ → Polynomial (ZMod 2)) (l d : ℕ) :
    Matrix (Fin d) (Fin d) (RatFunc (ZMod 2)) :=
  Matrix.of fun i j ↦
    algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2)) (epsPow ε (d + l + j.1 - i.1) i.1)

/-- Definitional unfolding of `coeffMatrix`. -/
theorem coeffMatrix_def (ε : ℕ → Polynomial (ZMod 2)) (l d : ℕ) :
    coeffMatrix ε l d =
      Matrix.of fun i j ↦
        algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2))
          (epsPow ε (d + l + j.1 - i.1) i.1) := by
  rfl

/-- Entrywise evaluation of `coeffMatrix`. -/
@[simp]
theorem coeffMatrix_apply (ε : ℕ → Polynomial (ZMod 2)) (l d : ℕ) (i j : Fin d) :
    coeffMatrix ε l d i j =
      algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2)) (epsPow ε (d + l + j.1 - i.1) i.1) := by
  rfl

/-- Every entry of `coeffMatrix ε l d` belongs to `coeffField ε l d`. -/
theorem coeffMatrix_entry_mem_coeffField {ε : ℕ → Polynomial (ZMod 2)} {l d : ℕ}
    (h : IsTypeOf ε l d) (i j : Fin d) :
    coeffMatrix ε l d i j ∈ coeffField ε l d :=
  epsPow_mem_coeffField h (d + l + j.1 - i.1) i.1

/-- Lift of `coeffMatrix ε l d` to a matrix with entries in the subfield `coeffField ε l d`. -/
noncomputable def coeffMatrixLift {ε : ℕ → Polynomial (ZMod 2)} {l d : ℕ}
    (h : IsTypeOf ε l d) : Matrix (Fin d) (Fin d) (coeffField ε l d) :=
  Matrix.of fun i j ↦ ⟨coeffMatrix ε l d i j, coeffMatrix_entry_mem_coeffField h i j⟩

/-- Definitional unfolding of `coeffMatrixLift`. -/
theorem coeffMatrixLift_def {ε : ℕ → Polynomial (ZMod 2)} {l d : ℕ}
    (h : IsTypeOf ε l d) :
    coeffMatrixLift h =
      Matrix.of fun i j ↦ ⟨coeffMatrix ε l d i j, coeffMatrix_entry_mem_coeffField h i j⟩ := by
  rfl

/-- Right-hand side vector $C_i = \beta^{2^i} + z_i$ for the linear system $(S)$. -/
noncomputable def rhsVector (ε : ℕ → Polynomial (ZMod 2)) (l d : ℕ)
    (β : LaurentSeries (ZMod 2)) : Fin d → LaurentSeries (ZMod 2) :=
  fun i ↦ β ^ 2 ^ i.1 + LaurentSeries.ratFuncAtInf (zTerm ε l d i.1)

/-- Definitional unfolding of `rhsVector`. -/
theorem rhsVector_def (ε : ℕ → Polynomial (ZMod 2)) (l d : ℕ)
    (β : LaurentSeries (ZMod 2)) :
    rhsVector ε l d β =
      fun i ↦ β ^ 2 ^ i.1 + LaurentSeries.ratFuncAtInf (zTerm ε l d i.1) := by
  rfl

/-- Pointwise evaluation of `rhsVector`. -/
@[simp]
theorem rhsVector_apply (ε : ℕ → Polynomial (ZMod 2)) (l d : ℕ)
    (β : LaurentSeries (ZMod 2)) (i : Fin d) :
    rhsVector ε l d β i = β ^ 2 ^ i.1 + LaurentSeries.ratFuncAtInf (zTerm ε l d i.1) := by
  rfl

/-- Determinant $\Delta(d) = \det M(d) \in \mathbb{F}_2(t)$. -/
noncomputable def cramerDet (ε : ℕ → Polynomial (ZMod 2)) (l d : ℕ) : RatFunc (ZMod 2) :=
  (coeffMatrix ε l d).det

/-- Definitional unfolding of `cramerDet`. -/
theorem cramerDet_def (ε : ℕ → Polynomial (ZMod 2)) (l d : ℕ) :
    cramerDet ε l d = (coeffMatrix ε l d).det := by
  rfl

/-- Cramer numerator determinant $\Delta(j, d)$ obtained by replacing column $j$ of $M(d)$
with `rhsVector ε l d β`. -/
noncomputable def cramerColDet (ε : ℕ → Polynomial (ZMod 2)) (l d j : ℕ)
    (β : LaurentSeries (ZMod 2)) : LaurentSeries (ZMod 2) :=
  if hj : j < d then
    (((coeffMatrix ε l d).map LaurentSeries.ratFuncAtInf).updateCol ⟨j, hj⟩
      (rhsVector ε l d β)).det
  else 0

/-- Definitional unfolding of `cramerColDet`. -/
theorem cramerColDet_def (ε : ℕ → Polynomial (ZMod 2)) (l d j : ℕ)
    (β : LaurentSeries (ZMod 2)) :
    cramerColDet ε l d j β =
      if hj : j < d then
        (((coeffMatrix ε l d).map LaurentSeries.ratFuncAtInf).updateCol ⟨j, hj⟩
          (rhsVector ε l d β)).det
      else 0 := by
  rfl

/-- Simplification of `cramerColDet` for `j < d`. -/
theorem cramerColDet_of_lt (ε : ℕ → Polynomial (ZMod 2)) (l d : ℕ) {j : ℕ} (hj : j < d)
    (β : LaurentSeries (ZMod 2)) :
    cramerColDet ε l d j β =
      (((coeffMatrix ε l d).map LaurentSeries.ratFuncAtInf).updateCol ⟨j, hj⟩
        (rhsVector ε l d β)).det := by
  rw [cramerColDet_def, dite_eq_left hj]

/-- Matrix equation $M(d) \cdot B = C$ for the subseries vector `betaPart`. -/
theorem coeffMatrix_mulVec_betaPart {ε : ℕ → Polynomial (ZMod 2)} {l d : ℕ}
    (h : IsTypeOf ε l d) (hdeg : ∀ n, 1 ≤ (ε n).natDegree) :
    ((coeffMatrix ε l d).map LaurentSeries.ratFuncAtInf) *ᵥ
        (fun j : Fin d ↦ betaPart ε l d j.1) =
      rhsVector ε l d (LaurentSeries.cfLimit (derivedSeq ε))⁻¹ := by
  let _ : CharP (LaurentSeries (ZMod 2)) 2 := charP_laurentSeries_zmodTwo
  funext i
  have hrow := eq_system_row h hdeg (Nat.le_of_lt i.isLt)
  have hsum_eq :
      ∑ j : Fin d,
          ((coeffMatrix ε l d).map LaurentSeries.ratFuncAtInf) i j *
            betaPart ε l d j.1 =
        ∑ j ∈ Finset.range d,
          LaurentSeries.polyAtInf (epsPow ε (d + l + j - i.1) i.1) * betaPart ε l d j := by
    have hcongr :
        ∑ j : Fin d,
            ((coeffMatrix ε l d).map LaurentSeries.ratFuncAtInf) i j *
              betaPart ε l d j.1 =
          ∑ j : Fin d,
            LaurentSeries.polyAtInf (epsPow ε (d + l + j.1 - i.1) i.1) *
              betaPart ε l d j.1 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.map_apply, coeffMatrix_apply, LaurentSeries.ratFuncAtInf_algebraMap]
    rw [hcongr, Fin.sum_univ_eq_sum_range (fun j ↦
      LaurentSeries.polyAtInf (epsPow ε (d + l + j - i.1) i.1) * betaPart ε l d j) d]
  have heq_row :
      (LaurentSeries.cfLimit (derivedSeq ε))⁻¹ ^ 2 ^ i.1 +
          LaurentSeries.ratFuncAtInf (zTerm ε l d i.1) =
        ∑ j ∈ Finset.range d,
          LaurentSeries.polyAtInf (epsPow ε (d + l + j - i.1) i.1) * betaPart ε l d j := by
    rw [hrow, add_right_comm, CharTwo.add_self_eq_zero, zero_add]
  rw [Matrix.mulVec, dotProduct, rhsVector_apply, hsum_eq, ← heq_row]

/-- Cramer's rule solution $\beta_j = \Delta(j, d) / \Delta(d)$ when $\Delta(d) \ne 0$. -/
theorem betaPart_eq_cramer_div {ε : ℕ → Polynomial (ZMod 2)} {l d : ℕ}
    (h : IsTypeOf ε l d) (hdeg : ∀ n, 1 ≤ (ε n).natDegree)
    (hdet : cramerDet ε l d ≠ 0) {j : ℕ} (hj : j < d) :
    betaPart ε l d j =
      cramerColDet ε l d j (LaurentSeries.cfLimit (derivedSeq ε))⁻¹ /
        LaurentSeries.ratFuncAtInf (cramerDet ε l d) := by
  set β := (LaurentSeries.cfLimit (derivedSeq ε))⁻¹
  set A := (coeffMatrix ε l d).map LaurentSeries.ratFuncAtInf
  set x : Fin d → LaurentSeries (ZMod 2) := fun k ↦ betaPart ε l d k.1
  have hmul : A *ᵥ x = rhsVector ε l d β := coeffMatrix_mulVec_betaPart h hdeg
  have hAdet : A.det = LaurentSeries.ratFuncAtInf (cramerDet ε l d) := by
    rw [cramerDet_def]
    exact (LaurentSeries.ratFuncAtInf.map_det (coeffMatrix ε l d)).symm
  have hdet_inf : A.det ≠ 0 := by
    rw [hAdet]
    exact mt ((injective_iff_map_eq_zero _).mp
      LaurentSeries.ratFuncAtInf_injective (cramerDet ε l d)) hdet
  have hcramer : Matrix.cramer A (rhsVector ε l d β) = A.det • x := by
    rw [← hmul, Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
      Matrix.smul_mulVec, Matrix.one_mulVec]
  have hj_eq := congrFun hcramer ⟨j, hj⟩
  rw [Matrix.cramer_apply, Pi.smul_apply, smul_eq_mul] at hj_eq
  rw [cramerColDet_of_lt ε l d hj, ← hAdet]
  change x ⟨j, hj⟩ = (A.updateCol ⟨j, hj⟩ (rhsVector ε l d β)).det / A.det
  rw [hj_eq, mul_div_cancel_left₀ _ hdet_inf]

/-- Explicit nonsingular algebraic equation `Eq(*)` for $\beta^{2^d}$ when $\Delta(d) \ne 0$. -/
theorem theorem_beta_eq_nonsingular {ε : ℕ → Polynomial (ZMod 2)} {l d : ℕ}
    (h : IsTypeOf ε l d) (hdeg : ∀ n, 1 ≤ (ε n).natDegree)
    (hdet : cramerDet ε l d ≠ 0) :
    let β := (LaurentSeries.cfLimit (derivedSeq ε))⁻¹
    β ^ 2 ^ d =
      LaurentSeries.ratFuncAtInf (zTerm ε l d d) +
        (∑ j : Fin d,
          LaurentSeries.polyAtInf (epsPow ε (l + j.1) d) * cramerColDet ε l d j.1 β) /
          LaurentSeries.ratFuncAtInf (cramerDet ε l d) := by
  dsimp only
  set β := (LaurentSeries.cfLimit (derivedSeq ε))⁻¹
  have hrow := eq_system_row h hdeg le_rfl
  rw [hrow, ← Fin.sum_univ_eq_sum_range, div_eq_mul_inv, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show d + l + j.1 - d = l + j.1 by omega,
    betaPart_eq_cramer_div h hdeg hdet j.isLt, div_eq_mul_inv, mul_assoc]

private lemma theorem_beta_eq_of_nonsingular {ε : ℕ → Polynomial (ZMod 2)} {l d : ℕ}
    (h : IsTypeOf ε l d) (hdeg : ∀ n, 1 ≤ (ε n).natDegree)
    (hdet : cramerDet ε l d ≠ 0) :
    ∃ (A : coeffField ε l d) (B : Fin d → coeffField ε l d),
      (LaurentSeries.cfLimit (derivedSeq ε))⁻¹ ^ 2 ^ d =
        LaurentSeries.ratFuncAtInf A.1 +
          ∑ k : Fin d,
            LaurentSeries.ratFuncAtInf (B k).1 *
              (LaurentSeries.cfLimit (derivedSeq ε))⁻¹ ^ 2 ^ k.1 := by
  set β := (LaurentSeries.cfLimit (derivedSeq ε))⁻¹
  set f : coeffField ε l d →+* LaurentSeries (ZMod 2) :=
    LaurentSeries.ratFuncAtInf.comp (coeffField ε l d).subtype
  set M₀ := coeffMatrixLift h
  set M_L := (coeffMatrix ε l d).map LaurentSeries.ratFuncAtInf
  have hmap_M : f.mapMatrix M₀ = M_L := by
    rw [RingHom.mapMatrix_apply]
    rfl
  have hmap_adj : M_L.adjugate = M₀.adjugate.map f := by
    rw [← hmap_M, ← f.map_adjugate, RingHom.mapMatrix_apply]
  let z₀ : ℕ → coeffField ε l d := fun i ↦ ⟨zTerm ε l d i, zTerm_mem_coeffField h i⟩
  let w : Fin d → coeffField ε l d := fun j ↦
    ⟨algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2)) (epsPow ε (l + j.1) d),
      epsPow_mem_coeffField h (l + j.1) d⟩
  let Δ₀ : coeffField ε l d := M₀.det
  have hΔ₀_val : Δ₀.1 = cramerDet ε l d := by
    rw [cramerDet_def]
    exact (coeffField ε l d).subtype.map_det M₀
  have hΔ₀_inf : f Δ₀ = LaurentSeries.ratFuncAtInf (cramerDet ε l d) := by
    change LaurentSeries.ratFuncAtInf Δ₀.1 = _
    rw [hΔ₀_val]
  have hcol_exp (j : Fin d) :
      cramerColDet ε l d j.1 β =
        ∑ k : Fin d,
          f (M₀.adjugate j k) * β ^ 2 ^ k.1 +
            ∑ k : Fin d, f (M₀.adjugate j k * z₀ k.1) := by
    rw [cramerColDet_of_lt ε l d j.isLt, ← Matrix.cramer_apply M_L (rhsVector ε l d β) j,
      Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec, dotProduct, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hmap_adj, Matrix.map_apply, rhsVector_apply, mul_add, map_mul]
    rfl
  let A : coeffField ε l d :=
    z₀ d + (∑ j : Fin d, w j * ∑ k : Fin d, M₀.adjugate j k * z₀ k.1) / Δ₀
  let B : Fin d → coeffField ε l d :=
    fun k ↦ (∑ j : Fin d, w j * M₀.adjugate j k) / Δ₀
  refine ⟨A, B, ?_⟩
  rw [theorem_beta_eq_nonsingular h hdeg hdet]
  have hwj (j : Fin d) : f (w j) = LaurentSeries.polyAtInf (epsPow ε (l + j.1) d) :=
    LaurentSeries.ratFuncAtInf_algebraMap _
  have hz_d : f (z₀ d) = LaurentSeries.ratFuncAtInf (zTerm ε l d d) := rfl
  have hf_A : LaurentSeries.ratFuncAtInf A.1 =
      LaurentSeries.ratFuncAtInf (zTerm ε l d d) +
        (∑ j : Fin d, LaurentSeries.polyAtInf (epsPow ε (l + j.1) d) *
          ∑ k : Fin d, f (M₀.adjugate j k * z₀ k.1)) /
          LaurentSeries.ratFuncAtInf (cramerDet ε l d) := by
    change f A = _
    dsimp only [A]
    simp only [map_add, map_div₀, map_sum, map_mul, hΔ₀_inf, hwj, hz_d]
  have hf_B :
      ∑ k : Fin d, LaurentSeries.ratFuncAtInf (B k).1 * β ^ 2 ^ k.1 =
        (∑ j : Fin d, LaurentSeries.polyAtInf (epsPow ε (l + j.1) d) *
          ∑ k : Fin d, f (M₀.adjugate j k) * β ^ 2 ^ k.1) /
          LaurentSeries.ratFuncAtInf (cramerDet ε l d) := by
    have hterm : ∀ k : Fin d,
        LaurentSeries.ratFuncAtInf (B k).1 * β ^ 2 ^ k.1 =
          (∑ j : Fin d,
            LaurentSeries.polyAtInf (epsPow ε (l + j.1) d) *
              (f (M₀.adjugate j k) * β ^ 2 ^ k.1)) *
            (LaurentSeries.ratFuncAtInf (cramerDet ε l d))⁻¹ := by
      intro k
      change f (B k) * β ^ 2 ^ k.1 = _
      dsimp only [B]
      rw [map_div₀, map_sum, hΔ₀_inf, div_eq_mul_inv, mul_right_comm, Finset.sum_mul]
      refine congrArg (· * (LaurentSeries.ratFuncAtInf (cramerDet ε l d))⁻¹) ?_
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_mul, hwj j, mul_assoc]
    simp_rw [hterm]
    rw [← Finset.sum_mul, ← div_eq_mul_inv]
    refine congrArg (· / LaurentSeries.ratFuncAtInf (cramerDet ε l d)) ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
  rw [hf_A, hf_B, add_assoc, ← add_div]
  refine congrArg (LaurentSeries.ratFuncAtInf (zTerm ε l d d) + ·) ?_
  refine congrArg (· / LaurentSeries.ratFuncAtInf (cramerDet ε l d)) ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hcol_exp j, mul_add, add_comm]

private lemma pow_two_pow_add_charTwo {R : Type*} [CommRing R] [CharP R 2]
    (x y : R) (m : ℕ) : (x + y) ^ 2 ^ m = x ^ 2 ^ m + y ^ 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    rw [pow_succ, pow_mul, ih, add_pow_char, ← pow_mul, ← pow_mul, ← pow_succ]

private lemma pow_two_pow_sum_charTwo {ι R : Type*} [CommRing R] [CharP R 2]
    (s : Finset ι) (g : ι → R) (m : ℕ) :
    (∑ i ∈ s, g i) ^ 2 ^ m = ∑ i ∈ s, g i ^ 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    rw [pow_succ, pow_mul, ih, sum_pow_char]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← pow_mul, ← pow_succ]

private lemma theorem_beta_eq_of_singular {ε : ℕ → Polynomial (ZMod 2)} {l d : ℕ}
    (h : IsTypeOf ε l d) (hdeg : ∀ n, 1 ≤ (ε n).natDegree)
    (hdet : cramerDet ε l d = 0) :
    ∃ (A : coeffField ε l d) (B : Fin d → coeffField ε l d),
      (LaurentSeries.cfLimit (derivedSeq ε))⁻¹ ^ 2 ^ d =
        LaurentSeries.ratFuncAtInf A.1 +
          ∑ k : Fin d,
            LaurentSeries.ratFuncAtInf (B k).1 *
              (LaurentSeries.cfLimit (derivedSeq ε))⁻¹ ^ 2 ^ k.1 := by
  classical
  let _ : CharP (LaurentSeries (ZMod 2)) 2 := charP_laurentSeries_zmodTwo
  let _ : CharP (coeffField ε l d) 2 := charP_coeffField
  set β := (LaurentSeries.cfLimit (derivedSeq ε))⁻¹
  set f : coeffField ε l d →+* LaurentSeries (ZMod 2) :=
    LaurentSeries.ratFuncAtInf.comp (coeffField ε l d).subtype
  set M₀ := coeffMatrixLift h
  set M_L := (coeffMatrix ε l d).map LaurentSeries.ratFuncAtInf
  have hM₀_det : M₀.det = 0 := by
    apply Subtype.ext
    change (coeffField ε l d).subtype M₀.det = 0
    rw [(coeffField ε l d).subtype.map_det M₀]
    exact hdet
  obtain ⟨v, hv_ne, hv_ker⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hM₀_det
  have hv_L_ker : (fun i ↦ f (v i)) ᵥ* M_L = 0 := by
    funext j
    have hvj := congrFun hv_ker j
    rw [Matrix.vecMul, dotProduct, Pi.zero_apply] at hvj
    have hsum := congrArg f hvj
    rw [map_sum, map_zero] at hsum
    rw [Matrix.vecMul, dotProduct, Pi.zero_apply, ← hsum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul]
    rfl
  have hdot : (fun i ↦ f (v i)) ⬝ᵥ rhsVector ε l d β = 0 := by
    rw [← coeffMatrix_mulVec_betaPart h hdeg, Matrix.dotProduct_mulVec, hv_L_ker, zero_dotProduct]
  let z₀ : ℕ → coeffField ε l d := fun i ↦ ⟨zTerm ε l d i, zTerm_mem_coeffField h i⟩
  have hlin : ∑ i : Fin d, f (v i) * β ^ 2 ^ i.1 =
      ∑ i : Fin d, f (v i * z₀ i.1) := by
    have hdot' : ∑ i : Fin d, f (v i) * β ^ 2 ^ i.1 +
        ∑ i : Fin d, f (v i * z₀ i.1) = 0 := by
      rw [dotProduct] at hdot
      rw [← Finset.sum_add_distrib]
      refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) hdot
      rw [rhsVector_apply, mul_add, map_mul]
      rfl
    exact eq_of_sub_eq_zero (by
      rw [sub_eq_add_neg, CharTwo.neg_eq]
      exact hdot')
  have hsupp_ne : (Finset.univ.filter fun i : Fin d ↦ v i ≠ 0).Nonempty := by
    by_contra hnone
    apply hv_ne
    funext i
    by_contra hvi
    exact hnone ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hvi⟩⟩
  set S : Finset (Fin d) := Finset.univ.filter fun i : Fin d ↦ v i ≠ 0
  set r : Fin d := S.max' hsupp_ne
  have hr_ne : v r ≠ 0 := (Finset.mem_filter.mp (S.max'_mem hsupp_ne)).2
  have hgt_zero : ∀ i : Fin d, r < i → v i = 0 := by
    intro i hi
    by_contra hvi
    have hle := Finset.le_max' S i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hvi⟩)
    exact (not_le.mpr hi) hle
  have hsplit : ∑ i : Fin d, f (v i) * β ^ 2 ^ i.1 =
      f (v r) * β ^ 2 ^ r.1 + ∑ i ∈ Finset.Iio r, f (v i) * β ^ 2 ^ i.1 := by
    have hpart : ∑ i : Fin d, f (v i) * β ^ 2 ^ i.1 =
        ∑ i ∈ Finset.Iic r, f (v i) * β ^ 2 ^ i.1 := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi_nmem ↦ ?_
      have hgt : r < i := not_le.mp (fun hle ↦ hi_nmem (Finset.mem_Iic.mpr hle))
      rw [hgt_zero i hgt, map_zero, zero_mul]
    have hIic : Finset.Iic r = insert r (Finset.Iio r) :=
      Finset.ext fun x ↦ by simp [le_iff_eq_or_lt]
    rw [hpart, hIic,
      Finset.sum_insert (fun hr_mem ↦ (lt_irrefl r (Finset.mem_Iio.mp hr_mem)))]
  have hvr_inf : f (v r) ≠ 0 := by
    intro h0
    apply hr_ne
    exact (injective_iff_map_eq_zero f).mp
      (LaurentSeries.ratFuncAtInf_injective.comp Subtype.val_injective) (v r) h0
  let a₀ : coeffField ε l d := (∑ i : Fin d, v i * z₀ i.1) / v r
  let b₀ : Fin d → coeffField ε l d := fun i ↦ v i / v r
  have hpow_r : β ^ 2 ^ r.1 =
      f a₀ + ∑ i ∈ Finset.Iio r, f (b₀ i) * β ^ 2 ^ i.1 := by
    apply mul_left_cancel₀ hvr_inf
    rw [mul_add, Finset.mul_sum]
    have ha₀ : f (v r) * f a₀ = ∑ i : Fin d, f (v i * z₀ i.1) := by
      dsimp only [a₀]
      rw [map_div₀, map_sum, mul_div_cancel₀ _ hvr_inf]
    have hb₀ : ∑ i ∈ Finset.Iio r, f (v r) * (f (b₀ i) * β ^ 2 ^ i.1) =
        ∑ i ∈ Finset.Iio r, f (v i) * β ^ 2 ^ i.1 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [b₀]
      rw [← mul_assoc, map_div₀, mul_div_cancel₀ _ hvr_inf]
    rw [ha₀, hb₀, ← hlin, hsplit]
    have hcancel := CharTwo.add_self_eq_zero (∑ i ∈ Finset.Iio r, f (v i) * β ^ 2 ^ i.1)
    linear_combination -hcancel
  set m : ℕ := d - r.1
  have hrm : r.1 + m = d := by omega
  have hpow_m := congrArg (· ^ 2 ^ m) hpow_r
  rw [← pow_mul, ← pow_add, hrm, pow_two_pow_add_charTwo, pow_two_pow_sum_charTwo] at hpow_m
  let A : coeffField ε l d := a₀ ^ 2 ^ m
  let B : Fin d → coeffField ε l d := fun k ↦
    if hk : m ≤ k.1 then (b₀ ⟨k.1 - m, by omega⟩) ^ 2 ^ m else 0
  refine ⟨A, B, ?_⟩
  rw [hpow_m]
  congr 1
  · dsimp only [A]
    exact (map_pow f a₀ (2 ^ m)).symm
  · have hRHS : ∑ k : Fin d, f (B k) * β ^ 2 ^ k.1 =
        ∑ k ∈ Finset.univ.filter (fun k : Fin d ↦ m ≤ k.1),
          f (b₀ ⟨k.1 - m, by omega⟩ ^ 2 ^ m) * β ^ 2 ^ k.1 := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin d ↦ m ≤ k.1)]
      have hzero_part : ∑ k ∈ Finset.univ.filter (fun k : Fin d ↦ ¬ m ≤ k.1),
          f (B k) * β ^ 2 ^ k.1 = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hnle : ¬ m ≤ k.1 := (Finset.mem_filter.mp hk).2
        dsimp only [B]
        rw [dite_eq_right hnle, map_zero, zero_mul]
      rw [hzero_part, add_zero]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hle : m ≤ k.1 := (Finset.mem_filter.mp hk).2
      dsimp only [B]
      rw [dite_eq_left hle]
    change _ = ∑ k : Fin d, f (B k) * β ^ 2 ^ k.1
    rw [hRHS]
    refine Finset.sum_bij (fun (i : Fin d) (hi : i ∈ Finset.Iio r) ↦
        ⟨i.1 + m, by have := Finset.mem_Iio.mp hi; change i.1 < r.1 at this; omega⟩)
      ?_ ?_ ?_ ?_
    · intro i _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_add_left m i.1⟩
    · intro i₁ _ i₂ _ hfeq
      ext
      have := congrArg Fin.val hfeq
      dsimp only at this
      omega
    · intro k hk
      have hle : m ≤ k.1 := (Finset.mem_filter.mp hk).2
      refine ⟨⟨k.1 - m, by omega⟩, Finset.mem_Iio.mpr ?_, ?_⟩
      · change k.1 - m < r.1; omega
      · ext; dsimp only; omega
    · intro i _
      have hidx : (⟨i.1 + m - m, by omega⟩ : Fin d) = i := Fin.ext (by dsimp only; omega)
      rw [hidx, mul_pow, ← map_pow, ← pow_mul, ← pow_add]

/-- Representation of $\beta^{2^d}$ as a linear combination of $1$ and $\beta^{2^k}$ ($k < d$)
with coefficients in $\mathbb{F}_2(\boldsymbol{\varepsilon})$, valid for all $l \ge 0$ and
$d \ge 1$. -/
theorem theorem_beta_eq {ε : ℕ → Polynomial (ZMod 2)} {l d : ℕ}
    (h : IsTypeOf ε l d) (hdeg : ∀ n, 1 ≤ (ε n).natDegree) :
    ∃ (A : coeffField ε l d) (B : Fin d → coeffField ε l d),
      (LaurentSeries.cfLimit (derivedSeq ε))⁻¹ ^ 2 ^ d =
        LaurentSeries.ratFuncAtInf A.1 +
          ∑ k : Fin d,
            LaurentSeries.ratFuncAtInf (B k).1 *
              (LaurentSeries.cfLimit (derivedSeq ε))⁻¹ ^ 2 ^ k.1 := by
  by_cases hd1 : d = 1
  · subst hd1
    obtain ⟨⟨A, B₀, hquad⟩, _⟩ := theorem_d_eq_one h hdeg
    refine ⟨A, fun _ ↦ B₀, ?_⟩
    simpa using hquad
  · by_cases hdet : cramerDet ε l d = 0
    · exact theorem_beta_eq_of_singular h hdeg hdet
    · exact theorem_beta_eq_of_nonsingular h hdeg hdet

/-- **Main Theorem**: for every ultimately periodic sequence $\boldsymbol{\varepsilon}$ of
type $(l, d)$ ($l \ge 0$, $d \ge 1$) of non-constant polynomials in $\mathbb{F}_2[t]$, the
continued fraction $\alpha = CF(\mathbf{s}(\boldsymbol{\varepsilon})) \in \mathbb{F}_2((1/t))$
satisfies a polynomial $P \in \mathbb{F}_2(\boldsymbol{\varepsilon})[x]$ of exact degree $2^d$. -/
theorem mainTheorem {ε : ℕ → Polynomial (ZMod 2)} {l d : ℕ}
    (h : IsTypeOf ε l d) (hdeg : ∀ n, 1 ≤ (ε n).natDegree) :
    ∃ P : Polynomial (coeffField ε l d),
      P.natDegree = 2 ^ d ∧
        Polynomial.eval₂ (LaurentSeries.ratFuncAtInf.comp (coeffField ε l d).subtype)
          (LaurentSeries.cfLimit (derivedSeq ε)) P = 0 := by
  let _ : CharP (LaurentSeries (ZMod 2)) 2 := charP_laurentSeries_zmodTwo
  obtain ⟨A, B, hβ_eq⟩ := theorem_beta_eq h hdeg
  set α := LaurentSeries.cfLimit (derivedSeq ε)
  set β := α⁻¹
  set f : coeffField ε l d →+* LaurentSeries (ZMod 2) :=
    LaurentSeries.ratFuncAtInf.comp (coeffField ε l d).subtype
  have hα_ne : α ≠ 0 := cfLimit_derivedSeq_ne_zero hdeg
  let Q : Polynomial (coeffField ε l d) :=
    Polynomial.C A * Polynomial.X ^ 2 ^ d +
      (∑ k : Fin d, Polynomial.C (B k) * Polynomial.X ^ (2 ^ d - 2 ^ k.1)) + 1
  have hpow_pos : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  have hpow_ne : 2 ^ d ≠ 0 := Nat.ne_of_gt hpow_pos
  have hk_lt (k : Fin d) : 2 ^ k.1 < 2 ^ d := Nat.pow_lt_pow_right one_lt_two k.isLt
  have hQ_coeff0 : Q.coeff 0 = 1 := by
    dsimp only [Q]
    rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
      ite_eq_right hpow_ne.symm, zero_add]
    rw [← Polynomial.lcoeff_apply (R := coeffField ε l d) 0
      (∑ k : Fin d, Polynomial.C (B k) * Polynomial.X ^ (2 ^ d - 2 ^ k.1)),
      map_sum, Finset.sum_eq_zero, zero_add, AddMonoidAlgebra.coeff_one_zero]
    intro k _
    have hsub_ne : 2 ^ d - 2 ^ k.1 ≠ 0 := Nat.sub_ne_zero_of_lt (hk_lt k)
    rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow, ite_eq_right hsub_ne.symm]
  have hQ_ne : Q ≠ 0 := fun h0 ↦ by
    rw [h0, Polynomial.coeff_zero] at hQ_coeff0
    exact zero_ne_one hQ_coeff0
  have hQ_deg : Q.natDegree ≤ 2 ^ d := by
    dsimp only [Q]
    refine (Polynomial.natDegree_add_le _ _).trans ?_
    rw [Polynomial.natDegree_one, max_eq_left (Nat.zero_le _)]
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact Polynomial.natDegree_C_mul_X_pow_le A (2 ^ d)
    · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ ↦ ?_
      exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.sub_le _ _)
  have hQ_eval : Polynomial.eval₂ f α Q = 0 := by
    dsimp only [Q]
    rw [← Polynomial.coe_eval₂RingHom f α, map_add, map_add, map_one, map_sum]
    simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      Polynomial.eval₂_X_pow]
    have h1_eq : (1 : LaurentSeries (ZMod 2)) = α ^ 2 ^ d * β ^ 2 ^ d := by
      rw [← mul_pow, mul_inv_cancel₀ hα_ne, one_pow]
    have hk_eq (k : Fin d) : α ^ (2 ^ d - 2 ^ k.1) = α ^ 2 ^ d * β ^ 2 ^ k.1 := by
      have hle : 2 ^ k.1 ≤ 2 ^ d := (hk_lt k).le
      calc
        α ^ (2 ^ d - 2 ^ k.1)
            = α ^ (2 ^ d - 2 ^ k.1) * (α ^ 2 ^ k.1 * β ^ 2 ^ k.1) := by
            rw [← mul_pow, mul_inv_cancel₀ hα_ne, one_pow, mul_one]
        _ = (α ^ (2 ^ d - 2 ^ k.1) * α ^ 2 ^ k.1) * β ^ 2 ^ k.1 := by ring
        _ = α ^ 2 ^ d * β ^ 2 ^ k.1 := by rw [← pow_add, Nat.sub_add_cancel hle]
    simp_rw [hk_eq]
    have hβ_eq' : f A + ∑ k : Fin d, f (B k) * β ^ 2 ^ k.1 = β ^ 2 ^ d := hβ_eq.symm
    calc
      f A * α ^ 2 ^ d + (∑ k : Fin d, f (B k) * (α ^ 2 ^ d * β ^ 2 ^ k.1)) + 1
          = α ^ 2 ^ d * (f A + ∑ k : Fin d, f (B k) * β ^ 2 ^ k.1) +
            α ^ 2 ^ d * β ^ 2 ^ d := by
          rw [h1_eq, mul_add, Finset.mul_sum]
          congr 1
          · rw [mul_comm (f A)]
            congr 1
            refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ = α ^ 2 ^ d * (β ^ 2 ^ d + β ^ 2 ^ d) := by
          rw [← mul_add, hβ_eq']
      _ = 0 := by rw [CharTwo.add_self_eq_zero, mul_zero]
  set P : Polynomial (coeffField ε l d) := Polynomial.X ^ (2 ^ d - Q.natDegree) * Q
  have hX_ne : (Polynomial.X : Polynomial (coeffField ε l d)) ^ (2 ^ d - Q.natDegree) ≠ 0 :=
    pow_ne_zero _ Polynomial.X_ne_zero
  refine ⟨P, ?_, ?_⟩
  · dsimp only [P]
    rw [Polynomial.natDegree_mul hX_ne hQ_ne, Polynomial.natDegree_X_pow]
    omega
  · dsimp only [P]
    rw [Polynomial.eval₂_mul, hQ_eval, mul_zero]

/-- Concrete non-vacuity witness for `mainTheorem`: the period-doubling parameter sequence
`(X, X + 1)^∞` of type `(0, 2)` yields a degree-$4$ algebraic continued fraction. -/
theorem mainTheorem_nonvacuous :
    let ε : ℕ → Polynomial (ZMod 2) := caseTwoSeq Polynomial.X (Polynomial.X + 1)
    IsTypeOf ε 0 2 ∧ (∀ n, 1 ≤ (ε n).natDegree) ∧
      ∃ P : Polynomial (coeffField ε 0 2),
        P.natDegree = 2 ^ 2 ∧
          Polynomial.eval₂ (LaurentSeries.ratFuncAtInf.comp (coeffField ε 0 2).subtype)
            (LaurentSeries.cfLimit (derivedSeq ε)) P = 0 := by
  dsimp only
  have htype : IsTypeOf (caseTwoSeq (Polynomial.X : Polynomial (ZMod 2))
      (Polynomial.X + 1)) 0 2 :=
    isTypeOf_caseTwoSeq Polynomial.X (Polynomial.X + 1)
  have hdeg : ∀ n, 1 ≤ (caseTwoSeq (Polynomial.X : Polynomial (ZMod 2))
      (Polynomial.X + 1) n).natDegree := by
    intro n
    rw [caseTwoSeq_apply]
    split_ifs
    · simp
    · simp
  exact ⟨htype, hdeg, mainTheorem htype hdeg⟩

end MainTheorem

end Papers.arxiv_2212_00516
