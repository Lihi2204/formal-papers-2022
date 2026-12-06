module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmet Batal, "Bounding the multiplicities
   of eigenvalues of graph matrices in terms of circuit rank using a new approach",
   arXiv:2212.11643v1, https://arxiv.org/abs/2212.11643. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.ConvexLaplacian
public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.RingTheory.Coprime.Basic
public import Papers.arxiv_2212_11643.MainBounds

import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Rat.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linter.Lint
import Mathlib.Tactic.Ring

/-!
# Eigenvalue Multiplicities of the Generalized Adjacency Matrix

This module formalizes Section 2 of Ahmet Batal, *Bounding the multiplicities of eigenvalues of
graph matrices in terms of circuit rank using a new approach* (`arXiv:2212.11643v1`), in Lean with
standard axioms.

Given a finite simple graph $G$ and rational parameters $\alpha = a / b$ and $\mu = p / q$, we
relate the eigenvalue multiplicity $m_{A_\alpha}(G, \mu)$ of Nikiforov's generalized adjacency
matrix $A_\alpha(G) = \alpha D(G) + (1 - \alpha) A(G)$ to the real nullity of the integer-scaled
matrix $M = q a D(G) + q (b - a) A(G) - b p I$ and hence to the binary $2$-nullity of its
modulo-$2$ reduction $\overbar{M} = \overbar{q}\overbar{a}\overbar{D}(G) +
\overbar{q}(\overbar{b} + \overbar{a}) A(G) + \overbar{b}\overbar{p} I$ over $\mathbb{F}_2$.
Evaluating $\overbar{M}$ across all six parity regimes yields the rational eigenvalue multiplicity
bounds in terms of the degree-parity counts $\mathrm{v}_\mathrm{o}(G)$ and
$\mathrm{v}_\mathrm{e}(G)$, the circuit rank $\theta(G)$, the disjoint-odd-cycle packing invariant
$\tau(G)$, and the connected-component invariants $\mathrm{c}(G)$, $\mathrm{c}_\mathrm{e}(G)$, and
$i(G)$, together with the lowest-terms parity classification showing that the single remaining
lowest-terms case reduces modulo $2$ to the zero matrix.

## Main declarations

- **Spectrum bridge and integer-scaled convex adjacency matrix**:
  `eigMultiplicity_convexAdjMatrix_eq_count_convexAdjSpectrum`,
  `eigMultiplicity_convexAdjMatrix_zero`, `eigMultiplicity_convexAdjMatrix_half`,
  `scaledConvexMatrix`, `scaledConvexMatrix_def`, `scaledConvexMatrix_apply`,
  `isSymm_scaledConvexMatrix`, `realCastMatrix_scaledConvexMatrix`,
  `ker_convexAdjMatrix_sub_eq_ker_scaledConvexMatrix`,
  `eigMultiplicity_convexAdjMatrix_rat_eq_realNullity`,
  `eigMultiplicity_convexAdjMatrix_rat_le_twoNullity`, `modTwoMatrix_scaledConvexMatrix`.
- **Diagonal and identity $2$-nullity formulas**:
  `twoNullity_degMatrix_add_one`, `twoNullity_degMatrix`, `twoNullity_one`, `twoNullity_zero`.
- **Parity-regime modulo-$2$ reductions and eigenvalue multiplicity bounds**:
  `modTwoMatrix_scaledConvexMatrix_of_odd_odd_odd_odd`,
  `eigMultiplicity_convexAdjMatrix_le_twoNullity_of_odd_odd_odd_odd`,
  `eigMultiplicity_convexAdjMatrix_le_of_odd_odd_odd_odd`,
  `modTwoMatrix_scaledConvexMatrix_of_even_odd_odd_odd`,
  `eigMultiplicity_convexAdjMatrix_le_twoNullity_of_even_odd_odd_odd`,
  `eigMultiplicity_convexAdjMatrix_le_of_even_odd_odd_odd`,
  `eigMultiplicity_convexAdjMatrix_le_of_even_odd_odd_odd_int`,
  `modTwoMatrix_scaledConvexMatrix_of_odd_odd_even_odd`,
  `eigMultiplicity_convexAdjMatrix_le_twoNullity_of_odd_odd_even_odd`,
  `eigMultiplicity_convexAdjMatrix_le_of_odd_odd_even_odd`,
  `modTwoMatrix_scaledConvexMatrix_of_even_odd_even_odd`,
  `eigMultiplicity_convexAdjMatrix_le_twoNullity_of_even_odd_even_odd`,
  `eigMultiplicity_convexAdjMatrix_le_of_even_odd_even_odd`,
  `eigMultiplicity_convexAdjMatrix_le_of_even_odd_even_odd_int`,
  `modTwoMatrix_scaledConvexMatrix_of_odd_even_odd`,
  `eigMultiplicity_convexAdjMatrix_le_twoNullity_of_odd_even_odd`,
  `eigMultiplicity_convexAdjMatrix_le_of_odd_even_odd`,
  `eigMultiplicity_convexAdjMatrix_le_of_odd_even_odd_int`,
  `modTwoMatrix_scaledConvexMatrix_of_odd_odd_even`,
  `eigMultiplicity_convexAdjMatrix_le_twoNullity_of_odd_odd_even`,
  `eigMultiplicity_convexAdjMatrix_eq_zero_of_odd_odd_even`,
  `notMem_convexAdjSpectrum_of_odd_odd_even`, plus reduced-rational `ℚ` specializations.
- **Lowest-terms parity dichotomy and omitted-case triviality**:
  `not_even_and_even_of_isCoprime`, `lowestTerms_parity_cases`,
  `odd_even_odd_even_of_isCoprime_of_not_table_cases`, `rat_lowestTerms_parity_cases`,
  `modTwoMatrix_scaledConvexMatrix_of_odd_even_odd_even`,
  `twoNullity_scaledConvexMatrix_of_even_even`.

## Source correspondence

- Section 2 introductory specializations (`main.tex` line 300):
  `eigMultiplicity_convexAdjMatrix_eq_count_convexAdjSpectrum`,
  `eigMultiplicity_convexAdjMatrix_zero`, `eigMultiplicity_convexAdjMatrix_half`.
- Section 2, Theorem 2.1 and Table 1 (`main.tex` lines 302–337):
  `scaledConvexMatrix`, `realCastMatrix_scaledConvexMatrix`,
  `ker_convexAdjMatrix_sub_eq_ker_scaledConvexMatrix`,
  `eigMultiplicity_convexAdjMatrix_rat_eq_realNullity`,
  `eigMultiplicity_convexAdjMatrix_rat_le_twoNullity`, `modTwoMatrix_scaledConvexMatrix`,
  `twoNullity_degMatrix_add_one`, `twoNullity_degMatrix`, `twoNullity_one`, and all six row
  theorems over `ℤ` and `ℚ`.
- Section 2, Remark 2.2 (`main.tex` lines 339–341):
  `not_even_and_even_of_isCoprime`, `lowestTerms_parity_cases`,
  `odd_even_odd_even_of_isCoprime_of_not_table_cases`, `rat_lowestTerms_parity_cases`,
  `modTwoMatrix_scaledConvexMatrix_of_odd_even_odd_even`,
  `twoNullity_scaledConvexMatrix_of_even_even`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2212_11643

/-! ### 1. Spectrum Bridge and Integer-Scaled Generalized Adjacency Matrix -/

section ScalingBridge

variable {V : Type*}

private lemma ker_smul_mulVecLin_of_ne_zero [Fintype V] {c : ℝ} (hc : c ≠ 0)
    (M : Matrix V V ℝ) :
    LinearMap.ker (c • M).mulVecLin = LinearMap.ker M.mulVecLin := by
  ext x
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.smul_mulVec,
    smul_eq_zero_iff_right hc]

/-- The algebraic eigenvalue multiplicity `eigMultiplicity (G.convexAdjMatrix α) μ` coincides with
the root multiplicity `(G.convexAdjSpectrum α).count μ` in the real $A_\alpha$-spectrum multiset. -/
theorem eigMultiplicity_convexAdjMatrix_eq_count_convexAdjSpectrum
    (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (α μ : ℝ) :
    eigMultiplicity (G.convexAdjMatrix α) μ = (G.convexAdjSpectrum α).count μ := by
  rw [eigMultiplicity_def, G.convexAdjSpectrum_def, G.convexAdjCharpoly_def,
    Polynomial.count_roots]

/-- At $\alpha = 0$, the eigenvalue multiplicity of $A_0(G)$ coincides with that of $A(G)$. -/
theorem eigMultiplicity_convexAdjMatrix_zero
    (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (μ : ℝ) :
    eigMultiplicity (G.convexAdjMatrix 0) μ = eigMultiplicity (G.adjMatrix ℝ) μ := by
  rw [G.convexAdjMatrix_zero]

/-- At $\alpha = 1 / 2$, since $2 A_{1/2}(G) = Q(G)$, the multiplicity of $\mu$ as an eigenvalue of
$A_{1/2}(G)$ equals the multiplicity of $2 \mu$ as an eigenvalue of $Q(G)$. -/
theorem eigMultiplicity_convexAdjMatrix_half
    (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (μ : ℝ) :
    eigMultiplicity (G.convexAdjMatrix (1 / 2)) μ =
      eigMultiplicity (G.signlessLapMatrix ℝ) (2 * μ) := by
  rw [(isGraphMatrix_convexAdjMatrix G (1 / 2)).eigMultiplicity_eq_realNullity μ,
    (isGraphMatrix_signlessLapMatrix G).eigMultiplicity_eq_realNullity (2 * μ),
    realNullity_def, realNullity_def]
  have hscale : G.signlessLapMatrix ℝ - (2 * μ) • (1 : Matrix V V ℝ) =
      (2 : ℝ) • (G.convexAdjMatrix (1 / 2) - μ • 1) := by
    rw [smul_sub, G.two_smul_convexAdjMatrix_half, smul_smul]
  rw [hscale, ker_smul_mulVecLin_of_ne_zero two_ne_zero]

/-- Integer-scaled matrix $M = q a D(G) + q (b - a) A(G) - b p I$ clearing the denominators of
$A_{a/b}(G) - (p/q) I$ for integers $a, b, p, q \in \mathbb{Z}$. -/
@[expose, nolint defsWithUnderscore]
def scaledConvexMatrix (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (a b p q : ℤ) : Matrix V V ℤ :=
  (q * a) • G.degMatrix ℤ + (q * (b - a)) • G.adjMatrix ℤ - (b * p) • 1

theorem scaledConvexMatrix_def (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (a b p q : ℤ) :
    scaledConvexMatrix G a b p q =
      (q * a) • G.degMatrix ℤ + (q * (b - a)) • G.adjMatrix ℤ - (b * p) • 1 := rfl

@[simp, grind =]
theorem scaledConvexMatrix_apply (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (a b p q : ℤ) (u v : V) :
    scaledConvexMatrix G a b p q u v =
      q * a * G.degMatrix ℤ u v + q * (b - a) * G.adjMatrix ℤ u v -
        b * p * (1 : Matrix V V ℤ) u v := rfl

/-- For every finite simple graph `G` and integers `a, b, p, q`, `scaledConvexMatrix G a b p q` is
symmetric. -/
theorem isSymm_scaledConvexMatrix (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (a b p q : ℤ) :
    (scaledConvexMatrix G a b p q).IsSymm := by
  have hdeg : (G.degMatrix ℤ).IsSymm :=
    G.convexAdjMatrix_one (R := ℤ) ▸ G.isSymm_convexAdjMatrix (1 : ℤ)
  rw [scaledConvexMatrix_def]
  exact ((hdeg.smul (q * a)).add (G.isSymm_adjMatrix.smul (q * (b - a)))).sub
    (Matrix.isSymm_one.smul (b * p))

/-- For nonzero denominators $b \ne 0$ and $q \ne 0$, casting `scaledConvexMatrix G a b p q` to `ℝ`
scales $A_{a/b}(G) - (p/q) I$ by $b q$. -/
theorem realCastMatrix_scaledConvexMatrix
    (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {a b p q : ℤ} (hb : b ≠ 0) (hq : q ≠ 0) :
    realCastMatrix (scaledConvexMatrix G a b p q) =
      ((b : ℝ) * (q : ℝ)) •
        (G.convexAdjMatrix ((a : ℝ) / (b : ℝ)) - ((p : ℝ) / (q : ℝ)) • 1) := by
  have hbR : (b : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hb
  have hqR : (q : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hq
  rw [scaledConvexMatrix_def, realCastMatrix_sub, realCastMatrix_add, realCastMatrix_smul,
    realCastMatrix_smul, realCastMatrix_smul, realCastMatrix_degMatrix, realCastMatrix_adjMatrix,
    realCastMatrix_one, G.convexAdjMatrix_def, smul_sub, smul_add, smul_smul, smul_smul, smul_smul]
  have h1 : ((q * a : ℤ) : ℝ) = (b : ℝ) * (q : ℝ) * ((a : ℝ) / (b : ℝ)) := by
    push_cast; field_simp
  have h2 : ((q * (b - a) : ℤ) : ℝ) = (b : ℝ) * (q : ℝ) * (1 - (a : ℝ) / (b : ℝ)) := by
    push_cast; field_simp
  have h3 : ((b * p : ℤ) : ℝ) = (b : ℝ) * (q : ℝ) * ((p : ℝ) / (q : ℝ)) := by
    push_cast; field_simp
  rw [h1, h2, h3]

/-- For $b \ne 0$ and $q \ne 0$, the real kernel of $A_{a/b}(G) - (p/q) I$ coincides with the real
kernel of the integer matrix `scaledConvexMatrix G a b p q`. -/
theorem ker_convexAdjMatrix_sub_eq_ker_scaledConvexMatrix
    (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {a b p q : ℤ} (hb : b ≠ 0) (hq : q ≠ 0) :
    LinearMap.ker (G.convexAdjMatrix ((a : ℝ) / (b : ℝ)) - ((p : ℝ) / (q : ℝ)) • 1).mulVecLin =
      LinearMap.ker (realCastMatrix (scaledConvexMatrix G a b p q)).mulVecLin := by
  have hbq : (b : ℝ) * (q : ℝ) ≠ 0 :=
    mul_ne_zero (Int.cast_ne_zero.mpr hb) (Int.cast_ne_zero.mpr hq)
  rw [realCastMatrix_scaledConvexMatrix G hb hq, ker_smul_mulVecLin_of_ne_zero hbq]

/-- For $b \ne 0$ and $q \ne 0$, the multiplicity $m_{A_{a/b}}(G, p/q)$ equals the real nullity of
`scaledConvexMatrix G a b p q`. -/
theorem eigMultiplicity_convexAdjMatrix_rat_eq_realNullity
    (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {a b p q : ℤ} (hb : b ≠ 0) (hq : q ≠ 0) :
    eigMultiplicity (G.convexAdjMatrix ((a : ℝ) / (b : ℝ))) ((p : ℝ) / (q : ℝ)) =
      realNullity (realCastMatrix (scaledConvexMatrix G a b p q)) := by
  rw [(isGraphMatrix_convexAdjMatrix G _).eigMultiplicity_eq_realNullity,
    realNullity_def, realNullity_def, ker_convexAdjMatrix_sub_eq_ker_scaledConvexMatrix G hb hq]

/-- For $b \ne 0$ and $q \ne 0$, the multiplicity $m_{A_{a/b}}(G, p/q)$ is bounded above by the
$2$-nullity of the modulo-$2$ reduction of `scaledConvexMatrix G a b p q`. -/
theorem eigMultiplicity_convexAdjMatrix_rat_le_twoNullity
    (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {a b p q : ℤ} (hb : b ≠ 0) (hq : q ≠ 0) :
    eigMultiplicity (G.convexAdjMatrix ((a : ℝ) / (b : ℝ))) ((p : ℝ) / (q : ℝ)) ≤
      twoNullity (modTwoMatrix (scaledConvexMatrix G a b p q)) := by
  rw [eigMultiplicity_convexAdjMatrix_rat_eq_realNullity G hb hq]
  exact realNullity_le_twoNullity_modTwoMatrix (scaledConvexMatrix G a b p q)

/-- Modulo-$2$ expansion of `scaledConvexMatrix G a b p q`:
$\overbar{M} = \overbar{q}\overbar{a}\overbar{D}(G) + \overbar{q}(\overbar{b} + \overbar{a}) A(G) +
\overbar{b}\overbar{p} I$. -/
theorem modTwoMatrix_scaledConvexMatrix
    (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (a b p q : ℤ) :
    modTwoMatrix (scaledConvexMatrix G a b p q) =
      ((q : ZMod 2) * (a : ZMod 2)) • G.degMatrix (ZMod 2) +
        ((q : ZMod 2) * ((b : ZMod 2) + (a : ZMod 2))) • G.adjMatrix (ZMod 2) +
        ((b : ZMod 2) * (p : ZMod 2)) • 1 := by
  rw [scaledConvexMatrix_def, modTwoMatrix_sub, modTwoMatrix_add, modTwoMatrix_smul,
    modTwoMatrix_smul, modTwoMatrix_smul, modTwoMatrix_degMatrix, modTwoMatrix_adjMatrix,
    modTwoMatrix_one]
  have hba : ((b - a : ℤ) : ZMod 2) = (b : ZMod 2) + (a : ZMod 2) := by
    rw [Int.cast_sub, sub_eq_add_neg, CharTwo.neg_eq]
  simp only [Int.cast_mul, hba]

end ScalingBridge

/-! ### 2. Diagonal and Identity $2$-Nullity Formulas -/

section DiagonalTwoNullity

variable {V : Type*}

private lemma twoNullity_eq_card_filter_of_ker_iff [Fintype V] {B : Matrix V V (ZMod 2)}
    (P : V → Prop) [DecidablePred P]
    (hker : ∀ x : V → ZMod 2, x ∈ LinearMap.ker B.mulVecLin ↔ ∀ v : V, ¬P v → x v = 0) :
    twoNullity B = (Finset.univ.filter P).card := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let e : LinearMap.ker B.mulVecLin ≃ₗ[ZMod 2] ({ v : V // P v } → ZMod 2) :=
    { toFun := fun x v ↦ x.1 v.1
      invFun := fun f ↦ ⟨fun v ↦ if hv : P v then f ⟨v, hv⟩ else 0,
        (hker _).mpr fun v hv ↦ dite_eq_right_iff.mpr fun h ↦ (hv h).elim⟩
      left_inv := fun x ↦ Subtype.ext <| funext fun v ↦ by
        dsimp only
        split_ifs with hv
        · rfl
        · exact ((hker x.1).mp x.2 v hv).symm
      right_inv := fun f ↦ funext fun ⟨v, hv⟩ ↦ by simp [hv]
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  rw [twoNullity_def, LinearEquiv.finrank_eq e, Module.finrank_fintype_fun_eq_card,
    Fintype.card_subtype]

/-- The $2$-nullity of $\overbar{D}(G) + I$ over $\mathbb{F}_2$ equals the number
$\mathrm{v}_\mathrm{o}(G)$ of odd-degree vertices of `G`. -/
theorem twoNullity_degMatrix_add_one
    (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj] :
    twoNullity (G.degMatrix (ZMod 2) + 1) = oddDegCount G := by
  rw [oddDegCount_def]
  refine twoNullity_eq_card_filter_of_ker_iff (fun v ↦ Odd (G.degree v)) fun x ↦ ?_
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, funext_iff]
  simp only [Matrix.add_mulVec, Matrix.one_mulVec, SimpleGraph.degMatrix_mulVec_apply,
    Pi.add_apply, Pi.zero_apply]
  constructor
  · intro hx v hnot
    have hev : Even (G.degree v) := Nat.not_odd_iff_even.mp hnot
    have hv := hx v
    rwa [ZMod.natCast_eq_zero_iff_even.mpr hev, zero_mul, zero_add] at hv
  · intro hx v
    by_cases hv : Odd (G.degree v)
    · rw [ZMod.natCast_eq_one_iff_odd.mpr hv, one_mul, CharTwo.add_self_eq_zero]
    · rw [hx v hv, mul_zero, add_zero]

/-- The $2$-nullity of $\overbar{D}(G)$ over $\mathbb{F}_2$ equals the number
$\mathrm{v}_\mathrm{e}(G)$ of even-degree vertices of `G`. -/
theorem twoNullity_degMatrix
    (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj] :
    twoNullity (G.degMatrix (ZMod 2)) = evenDegCount G := by
  rw [evenDegCount_def]
  refine twoNullity_eq_card_filter_of_ker_iff (fun v ↦ Even (G.degree v)) fun x ↦ ?_
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, funext_iff]
  simp only [SimpleGraph.degMatrix_mulVec_apply, Pi.zero_apply]
  constructor
  · intro hx v hnot
    have hodd : Odd (G.degree v) := Nat.not_even_iff_odd.mp hnot
    have hv := hx v
    rwa [ZMod.natCast_eq_one_iff_odd.mpr hodd, one_mul] at hv
  · intro hx v
    by_cases hv : Even (G.degree v)
    · rw [ZMod.natCast_eq_zero_iff_even.mpr hv, zero_mul]
    · rw [hx v hv, mul_zero]

/-- The $2$-nullity of the identity matrix $I$ over $\mathbb{F}_2$ is `0`. -/
@[simp]
theorem twoNullity_one [Fintype V] [DecidableEq V] :
    twoNullity (1 : Matrix V V (ZMod 2)) = 0 := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hbot : LinearMap.ker (1 : Matrix V V (ZMod 2)).mulVecLin = ⊥ := by
    rw [Matrix.mulVecLin_one, LinearMap.ker_id]
  rw [twoNullity_def, hbot, finrank_bot]

/-- The $2$-nullity of the zero matrix over $\mathbb{F}_2$ equals the vertex count `|V|`. -/
@[simp]
theorem twoNullity_zero [Fintype V] :
    twoNullity (0 : Matrix V V (ZMod 2)) = Fintype.card V := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have htop : LinearMap.ker (0 : Matrix V V (ZMod 2)).mulVecLin = ⊤ := by
    rw [Matrix.mulVecLin_zero, LinearMap.ker_zero]
  rw [twoNullity_def, htop, finrank_top, Module.finrank_fintype_fun_eq_card]

end DiagonalTwoNullity

/-! ### 3. Rational Multiplicity Bounds Across All Six Parity Regimes -/

section ParityRegimes

variable {V : Type*}

private lemma intCast_zmodTwo_eq_zero_of_even {k : ℤ} (hk : Even k) : (k : ZMod 2) = 0 := by
  rcases hk with ⟨m, rfl⟩
  rw [Int.cast_add, CharTwo.add_self_eq_zero]

private lemma intCast_zmodTwo_eq_one_of_odd {k : ℤ} (hk : Odd k) : (k : ZMod 2) = 1 := by
  rcases hk with ⟨m, rfl⟩
  have h2 : (2 * m : ℤ) = m + m := two_mul m
  rw [Int.cast_add, h2, Int.cast_add, CharTwo.add_self_eq_zero, zero_add, Int.cast_one]

private lemma int_ne_zero_of_odd {k : ℤ} (hk : Odd k) : k ≠ 0 := by
  rcases hk with ⟨m, hm⟩
  omega

section IntegerFractions

variable (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

/-! #### Row 1: `Odd a`, `Odd b`, `Odd p`, `Odd q` -/

/-- When $a, b, p, q$ are all odd, $\overbar{M} = \overbar{D}(G) + I$. -/
theorem modTwoMatrix_scaledConvexMatrix_of_odd_odd_odd_odd
    {a b p q : ℤ} (ha : Odd a) (hb : Odd b) (hp : Odd p) (hq : Odd q) :
    modTwoMatrix (scaledConvexMatrix G a b p q) = G.degMatrix (ZMod 2) + 1 := by
  rw [modTwoMatrix_scaledConvexMatrix, intCast_zmodTwo_eq_one_of_odd ha,
    intCast_zmodTwo_eq_one_of_odd hb, intCast_zmodTwo_eq_one_of_odd hp,
    intCast_zmodTwo_eq_one_of_odd hq, CharTwo.add_self_eq_zero]
  simp

/-- When $a, b, p, q$ are all odd, $m_{A_{a/b}}(G, p/q) \le \text{2-}\eta_{\overbar{D} + I}(G)$. -/
theorem eigMultiplicity_convexAdjMatrix_le_twoNullity_of_odd_odd_odd_odd
    {a b p q : ℤ} (ha : Odd a) (hb : Odd b) (hp : Odd p) (hq : Odd q) :
    eigMultiplicity (G.convexAdjMatrix ((a : ℝ) / (b : ℝ))) ((p : ℝ) / (q : ℝ)) ≤
      twoNullity (G.degMatrix (ZMod 2) + 1) := by
  rw [← modTwoMatrix_scaledConvexMatrix_of_odd_odd_odd_odd G ha hb hp hq]
  exact eigMultiplicity_convexAdjMatrix_rat_le_twoNullity G
    (int_ne_zero_of_odd hb) (int_ne_zero_of_odd hq)

/-- When $a, b, p, q$ are all odd, $m_{A_{a/b}}(G, p/q) \le \mathrm{v}_\mathrm{o}(G)$. -/
theorem eigMultiplicity_convexAdjMatrix_le_of_odd_odd_odd_odd
    {a b p q : ℤ} (ha : Odd a) (hb : Odd b) (hp : Odd p) (hq : Odd q) :
    eigMultiplicity (G.convexAdjMatrix ((a : ℝ) / (b : ℝ))) ((p : ℝ) / (q : ℝ)) ≤
      oddDegCount G := by
  rw [← twoNullity_degMatrix_add_one G]
  exact eigMultiplicity_convexAdjMatrix_le_twoNullity_of_odd_odd_odd_odd G ha hb hp hq

/-! #### Row 2: `Even a`, `Odd b`, `Odd p`, `Odd q` -/

/-- When $a$ is even and $b, p, q$ are odd, $\overbar{M} = A(G) + I$. -/
theorem modTwoMatrix_scaledConvexMatrix_of_even_odd_odd_odd
    {a b p q : ℤ} (ha : Even a) (hb : Odd b) (hp : Odd p) (hq : Odd q) :
    modTwoMatrix (scaledConvexMatrix G a b p q) = G.adjMatrix (ZMod 2) + 1 := by
  rw [modTwoMatrix_scaledConvexMatrix, intCast_zmodTwo_eq_zero_of_even ha,
    intCast_zmodTwo_eq_one_of_odd hb, intCast_zmodTwo_eq_one_of_odd hp,
    intCast_zmodTwo_eq_one_of_odd hq]
  simp

/-- When $a$ is even and $b, p, q$ are odd, $m_{A_{a/b}}(G, p/q) \le \text{2-}\eta_{A + I}(G)$. -/
theorem eigMultiplicity_convexAdjMatrix_le_twoNullity_of_even_odd_odd_odd
    {a b p q : ℤ} (ha : Even a) (hb : Odd b) (hp : Odd p) (hq : Odd q) :
    eigMultiplicity (G.convexAdjMatrix ((a : ℝ) / (b : ℝ))) ((p : ℝ) / (q : ℝ)) ≤
      twoNullity (G.adjMatrix (ZMod 2) + 1) := by
  rw [← modTwoMatrix_scaledConvexMatrix_of_even_odd_odd_odd G ha hb hp hq]
  exact eigMultiplicity_convexAdjMatrix_rat_le_twoNullity G
    (int_ne_zero_of_odd hb) (int_ne_zero_of_odd hq)

/-- When $a$ is even and $b, p, q$ are odd,
$m_{A_{a/b}}(G, p/q) \le \theta(G) - \tau(G) + \mathrm{v}_\mathrm{e}(G) + \mathrm{c}(G)$. -/
theorem eigMultiplicity_convexAdjMatrix_le_of_even_odd_odd_odd
    {a b p q : ℤ} (ha : Even a) (hb : Odd b) (hp : Odd p) (hq : Odd q) :
    eigMultiplicity (G.convexAdjMatrix ((a : ℝ) / (b : ℝ))) ((p : ℝ) / (q : ℝ)) ≤
      G.cyclomaticNumber - maxDisjointOddCycles G + evenDegCount G +
        Nat.card G.ConnectedComponent :=
  (eigMultiplicity_convexAdjMatrix_le_twoNullity_of_even_odd_odd_odd G ha hb hp hq).trans
    (twoNullity_adjMatrix_add_one_le G)

/-- Non-truncating integer form of `eigMultiplicity_convexAdjMatrix_le_of_even_odd_odd_odd`. -/
theorem eigMultiplicity_convexAdjMatrix_le_of_even_odd_odd_odd_int
    {a b p q : ℤ} (ha : Even a) (hb : Odd b) (hp : Odd p) (hq : Odd q) :
    (eigMultiplicity (G.convexAdjMatrix ((a : ℝ) / (b : ℝ))) ((p : ℝ) / (q : ℝ)) : ℤ) ≤
      (G.cyclomaticNumber : ℤ) - maxDisjointOddCycles G + evenDegCount G +
        Nat.card G.ConnectedComponent := by
  have h := eigMultiplicity_convexAdjMatrix_le_of_even_odd_odd_odd G ha hb hp hq
  have hτ_le := maxDisjointOddCycles_le_cyclomaticNumber G
  omega

/-! #### Row 3: `Odd a`, `Odd b`, `Even p`, `Odd q` -/

/-- When $a, b$ are odd, $p$ is even, and $q$ is odd, $\overbar{M} = \overbar{D}(G)$. -/
theorem modTwoMatrix_scaledConvexMatrix_of_odd_odd_even_odd
    {a b p q : ℤ} (ha : Odd a) (hb : Odd b) (hp : Even p) (hq : Odd q) :
    modTwoMatrix (scaledConvexMatrix G a b p q) = G.degMatrix (ZMod 2) := by
  rw [modTwoMatrix_scaledConvexMatrix, intCast_zmodTwo_eq_one_of_odd ha,
    intCast_zmodTwo_eq_one_of_odd hb, intCast_zmodTwo_eq_zero_of_even hp,
    intCast_zmodTwo_eq_one_of_odd hq, CharTwo.add_self_eq_zero]
  simp

/-- When $a, b$ are odd, $p$ is even, and $q$ is odd,
$m_{A_{a/b}}(G, p/q) \le \text{2-}\eta_{\overbar{D}}(G)$. -/
theorem eigMultiplicity_convexAdjMatrix_le_twoNullity_of_odd_odd_even_odd
    {a b p q : ℤ} (ha : Odd a) (hb : Odd b) (hp : Even p) (hq : Odd q) :
    eigMultiplicity (G.convexAdjMatrix ((a : ℝ) / (b : ℝ))) ((p : ℝ) / (q : ℝ)) ≤
      twoNullity (G.degMatrix (ZMod 2)) := by
  rw [← modTwoMatrix_scaledConvexMatrix_of_odd_odd_even_odd G ha hb hp hq]
  exact eigMultiplicity_convexAdjMatrix_rat_le_twoNullity G
    (int_ne_zero_of_odd hb) (int_ne_zero_of_odd hq)

/-- When $a, b$ are odd, $p$ is even, and $q$ is odd,
$m_{A_{a/b}}(G, p/q) \le \mathrm{v}_\mathrm{e}(G)$. -/
theorem eigMultiplicity_convexAdjMatrix_le_of_odd_odd_even_odd
    {a b p q : ℤ} (ha : Odd a) (hb : Odd b) (hp : Even p) (hq : Odd q) :
    eigMultiplicity (G.convexAdjMatrix ((a : ℝ) / (b : ℝ))) ((p : ℝ) / (q : ℝ)) ≤
      evenDegCount G := by
  rw [← twoNullity_degMatrix G]
  exact eigMultiplicity_convexAdjMatrix_le_twoNullity_of_odd_odd_even_odd G ha hb hp hq

/-! #### Row 4: `Even a`, `Odd b`, `Even p`, `Odd q` -/

/-- When $a, p$ are even and $b, q$ are odd, $\overbar{M} = A(G)$. -/
theorem modTwoMatrix_scaledConvexMatrix_of_even_odd_even_odd
    {a b p q : ℤ} (ha : Even a) (hb : Odd b) (hp : Even p) (hq : Odd q) :
    modTwoMatrix (scaledConvexMatrix G a b p q) = G.adjMatrix (ZMod 2) := by
  rw [modTwoMatrix_scaledConvexMatrix, intCast_zmodTwo_eq_zero_of_even ha,
    intCast_zmodTwo_eq_one_of_odd hb, intCast_zmodTwo_eq_zero_of_even hp,
    intCast_zmodTwo_eq_one_of_odd hq]
  simp

/-- When $a, p$ are even and $b, q$ are odd, $m_{A_{a/b}}(G, p/q) \le \text{2-}\eta_A(G)$. -/
theorem eigMultiplicity_convexAdjMatrix_le_twoNullity_of_even_odd_even_odd
    {a b p q : ℤ} (ha : Even a) (hb : Odd b) (hp : Even p) (hq : Odd q) :
    eigMultiplicity (G.convexAdjMatrix ((a : ℝ) / (b : ℝ))) ((p : ℝ) / (q : ℝ)) ≤
      twoNullity (G.adjMatrix (ZMod 2)) := by
  rw [← modTwoMatrix_scaledConvexMatrix_of_even_odd_even_odd G ha hb hp hq]
  exact eigMultiplicity_convexAdjMatrix_rat_le_twoNullity G
    (int_ne_zero_of_odd hb) (int_ne_zero_of_odd hq)

/-- When $a, p$ are even and $b, q$ are odd,
$m_{A_{a/b}}(G, p/q) \le \theta(G) - \tau(G) + \mathrm{v}_\mathrm{o}(G) + 2\mathrm{c}_\mathrm{e}(G)
- \mathrm{c}(G) + 2 i(G)$. -/
theorem eigMultiplicity_convexAdjMatrix_le_of_even_odd_even_odd
    {a b p q : ℤ} (ha : Even a) (hb : Odd b) (hp : Even p) (hq : Odd q) :
    eigMultiplicity (G.convexAdjMatrix ((a : ℝ) / (b : ℝ))) ((p : ℝ) / (q : ℝ)) ≤
      G.cyclomaticNumber - maxDisjointOddCycles G + oddDegCount G + 2 * evenCompCount G -
        Nat.card G.ConnectedComponent + 2 * notEvenIndicator G :=
  (eigMultiplicity_convexAdjMatrix_le_twoNullity_of_even_odd_even_odd G ha hb hp hq).trans
    (twoNullity_adjMatrix_le G)

/-- Non-truncating integer form of `eigMultiplicity_convexAdjMatrix_le_of_even_odd_even_odd`. -/
theorem eigMultiplicity_convexAdjMatrix_le_of_even_odd_even_odd_int
    {a b p q : ℤ} (ha : Even a) (hb : Odd b) (hp : Even p) (hq : Odd q) :
    (eigMultiplicity (G.convexAdjMatrix ((a : ℝ) / (b : ℝ))) ((p : ℝ) / (q : ℝ)) : ℤ) ≤
      (G.cyclomaticNumber : ℤ) - maxDisjointOddCycles G + oddDegCount G + 2 * evenCompCount G -
        Nat.card G.ConnectedComponent + 2 * notEvenIndicator G := by
  rw [← adjMatrix_bound_rhs_intCast_eq]
  exact Int.ofNat_le.mpr (eigMultiplicity_convexAdjMatrix_le_of_even_odd_even_odd G ha hb hp hq)

/-! #### Row 5: `Odd a`, `Even b` (`b ≠ 0`), arbitrary `p`, `Odd q` -/

/-- When $a$ is odd, $b$ is even, $p \in \mathbb{Z}$ is arbitrary, and $q$ is odd,
$\overbar{M} = P(G)$. -/
theorem modTwoMatrix_scaledConvexMatrix_of_odd_even_odd
    {a b : ℤ} (p : ℤ) {q : ℤ} (ha : Odd a) (hb : Even b) (hq : Odd q) :
    modTwoMatrix (scaledConvexMatrix G a b p q) = parityLapMatrix G := by
  rw [modTwoMatrix_scaledConvexMatrix, intCast_zmodTwo_eq_one_of_odd ha,
    intCast_zmodTwo_eq_zero_of_even hb, intCast_zmodTwo_eq_one_of_odd hq,
    parityLapMatrix_eq_degMatrix_add_adjMatrix]
  simp

/-- When $a$ is odd, $b \ne 0$ is even, $p \in \mathbb{Z}$ is arbitrary, and $q$ is odd,
$m_{A_{a/b}}(G, p/q) \le \text{2-}\eta_P(G)$. -/
theorem eigMultiplicity_convexAdjMatrix_le_twoNullity_of_odd_even_odd
    {a b : ℤ} (p : ℤ) {q : ℤ} (ha : Odd a) (hb : Even b) (hb0 : b ≠ 0) (hq : Odd q) :
    eigMultiplicity (G.convexAdjMatrix ((a : ℝ) / (b : ℝ))) ((p : ℝ) / (q : ℝ)) ≤
      twoNullity (parityLapMatrix G) := by
  rw [← modTwoMatrix_scaledConvexMatrix_of_odd_even_odd G p ha hb hq]
  exact eigMultiplicity_convexAdjMatrix_rat_le_twoNullity G hb0 (int_ne_zero_of_odd hq)

/-- When $a$ is odd, $b \ne 0$ is even, $p \in \mathbb{Z}$ is arbitrary, and $q$ is odd,
$m_{A_{a/b}}(G, p/q) \le \theta(G) - \tau(G) + \mathrm{c}(G)$. -/
theorem eigMultiplicity_convexAdjMatrix_le_of_odd_even_odd
    {a b : ℤ} (p : ℤ) {q : ℤ} (ha : Odd a) (hb : Even b) (hb0 : b ≠ 0) (hq : Odd q) :
    eigMultiplicity (G.convexAdjMatrix ((a : ℝ) / (b : ℝ))) ((p : ℝ) / (q : ℝ)) ≤
      G.cyclomaticNumber - maxDisjointOddCycles G + Nat.card G.ConnectedComponent :=
  (eigMultiplicity_convexAdjMatrix_le_twoNullity_of_odd_even_odd G p ha hb hb0 hq).trans
    (twoNullity_parityLapMatrix_le G)

/-- Non-truncating integer form of `eigMultiplicity_convexAdjMatrix_le_of_odd_even_odd`. -/
theorem eigMultiplicity_convexAdjMatrix_le_of_odd_even_odd_int
    {a b : ℤ} (p : ℤ) {q : ℤ} (ha : Odd a) (hb : Even b) (hb0 : b ≠ 0) (hq : Odd q) :
    (eigMultiplicity (G.convexAdjMatrix ((a : ℝ) / (b : ℝ))) ((p : ℝ) / (q : ℝ)) : ℤ) ≤
      (G.cyclomaticNumber : ℤ) - maxDisjointOddCycles G + Nat.card G.ConnectedComponent := by
  have h := eigMultiplicity_convexAdjMatrix_le_of_odd_even_odd G p ha hb hb0 hq
  have hτ_le := maxDisjointOddCycles_le_cyclomaticNumber G
  omega

/-! #### Row 6: arbitrary `a`, `Odd b`, `Odd p`, `Even q` (`q ≠ 0`) -/

/-- When $a \in \mathbb{Z}$ is arbitrary, $b, p$ are odd, and $q$ is even, $\overbar{M} = I$. -/
theorem modTwoMatrix_scaledConvexMatrix_of_odd_odd_even
    (a : ℤ) {b p q : ℤ} (hb : Odd b) (hp : Odd p) (hq : Even q) :
    modTwoMatrix (scaledConvexMatrix G a b p q) = 1 := by
  rw [modTwoMatrix_scaledConvexMatrix, intCast_zmodTwo_eq_one_of_odd hb,
    intCast_zmodTwo_eq_one_of_odd hp, intCast_zmodTwo_eq_zero_of_even hq]
  simp

/-- When $a \in \mathbb{Z}$ is arbitrary, $b, p$ are odd, and $q \ne 0$ is even,
$m_{A_{a/b}}(G, p/q) \le \text{2-}\eta_I$. -/
theorem eigMultiplicity_convexAdjMatrix_le_twoNullity_of_odd_odd_even
    (a : ℤ) {b p q : ℤ} (hb : Odd b) (hp : Odd p) (hq : Even q) (hq0 : q ≠ 0) :
    eigMultiplicity (G.convexAdjMatrix ((a : ℝ) / (b : ℝ))) ((p : ℝ) / (q : ℝ)) ≤
      twoNullity (1 : Matrix V V (ZMod 2)) := by
  rw [← modTwoMatrix_scaledConvexMatrix_of_odd_odd_even G a hb hp hq]
  exact eigMultiplicity_convexAdjMatrix_rat_le_twoNullity G (int_ne_zero_of_odd hb) hq0

/-- When $a \in \mathbb{Z}$ is arbitrary, $b, p$ are odd, and $q \ne 0$ is even, $p / q$ cannot be
an eigenvalue of $A_{a/b}(G)$: $m_{A_{a/b}}(G, p/q) = 0$. -/
theorem eigMultiplicity_convexAdjMatrix_eq_zero_of_odd_odd_even
    (a : ℤ) {b p q : ℤ} (hb : Odd b) (hp : Odd p) (hq : Even q) (hq0 : q ≠ 0) :
    eigMultiplicity (G.convexAdjMatrix ((a : ℝ) / (b : ℝ))) ((p : ℝ) / (q : ℝ)) = 0 := by
  have h := eigMultiplicity_convexAdjMatrix_le_twoNullity_of_odd_odd_even G a hb hp hq hq0
  rw [twoNullity_one] at h
  exact Nat.eq_zero_of_le_zero h

/-- Under the hypotheses of `eigMultiplicity_convexAdjMatrix_eq_zero_of_odd_odd_even`, the ratio
$p / q$ does not belong to the real $A_{a/b}$-spectrum multiset of `G`. -/
theorem notMem_convexAdjSpectrum_of_odd_odd_even
    (a : ℤ) {b p q : ℤ} (hb : Odd b) (hp : Odd p) (hq : Even q) (hq0 : q ≠ 0) :
    ((p : ℝ) / (q : ℝ)) ∉ G.convexAdjSpectrum ((a : ℝ) / (b : ℝ)) := by
  rw [← Multiset.count_eq_zero, ← eigMultiplicity_convexAdjMatrix_eq_count_convexAdjSpectrum]
  exact eigMultiplicity_convexAdjMatrix_eq_zero_of_odd_odd_even G a hb hp hq hq0

end IntegerFractions

/-! ### 4. Lowest-Terms Parity Dichotomy and Rational `ℚ` Specializations -/

/-- Coprime integers cannot both be even. -/
theorem not_even_and_even_of_isCoprime {a b : ℤ} (hab : IsCoprime a b) :
    ¬(Even a ∧ Even b) := by
  rintro ⟨⟨k, rfl⟩, ⟨l, rfl⟩⟩
  rcases hab with ⟨u, v, huv⟩
  have h2 : 2 * (u * k + v * l) = u * (k + k) + v * (l + l) := by ring
  rw [huv] at h2
  omega

/-- Exhaustive lowest-terms parity classification: for coprime integer pairs `(a, b)` and `(p, q)`,
either one of the six parity regimes holds or `(a, b, p, q)` has parity `(odd, even, odd, even)`. -/
theorem lowestTerms_parity_cases {a b p q : ℤ} (hab : IsCoprime a b) (hpq : IsCoprime p q) :
    (Odd a ∧ Odd b ∧ Odd p ∧ Odd q) ∨
      (Even a ∧ Odd b ∧ Odd p ∧ Odd q) ∨
      (Odd a ∧ Odd b ∧ Even p ∧ Odd q) ∨
      (Even a ∧ Odd b ∧ Even p ∧ Odd q) ∨
      (Odd a ∧ Even b ∧ Odd q) ∨
      (Odd b ∧ Odd p ∧ Even q) ∨
      (Odd a ∧ Even b ∧ Odd p ∧ Even q) := by
  have hne_ab := not_even_and_even_of_isCoprime hab
  have hne_pq := not_even_and_even_of_isCoprime hpq
  rcases Int.even_or_odd a with ha | ha <;>
    rcases Int.even_or_odd b with hb | hb <;>
    rcases Int.even_or_odd p with hp | hp <;>
    rcases Int.even_or_odd q with hq | hq
  · exact (hne_ab ⟨ha, hb⟩).elim
  · exact (hne_ab ⟨ha, hb⟩).elim
  · exact (hne_ab ⟨ha, hb⟩).elim
  · exact (hne_ab ⟨ha, hb⟩).elim
  · exact (hne_pq ⟨hp, hq⟩).elim
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨ha, hb, hp, hq⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hb, hp, hq⟩)))))
  · exact Or.inr (Or.inl ⟨ha, hb, hp, hq⟩)
  · exact (hne_pq ⟨hp, hq⟩).elim
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ha, hb, hq⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨ha, hb, hp, hq⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ha, hb, hq⟩))))
  · exact (hne_pq ⟨hp, hq⟩).elim
  · exact Or.inr (Or.inr (Or.inl ⟨ha, hb, hp, hq⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hb, hp, hq⟩)))))
  · exact Or.inl ⟨ha, hb, hp, hq⟩

/-- If `a / b` and `p / q` are in lowest terms (`IsCoprime a b` and `IsCoprime p q`) and none of the
six parity cases holds, then necessarily `Odd a ∧ Even b ∧ Odd p ∧ Even q`. -/
theorem odd_even_odd_even_of_isCoprime_of_not_table_cases {a b p q : ℤ}
    (hab : IsCoprime a b) (hpq : IsCoprime p q)
    (h1 : ¬(Odd a ∧ Odd b ∧ Odd p ∧ Odd q))
    (h2 : ¬(Even a ∧ Odd b ∧ Odd p ∧ Odd q))
    (h3 : ¬(Odd a ∧ Odd b ∧ Even p ∧ Odd q))
    (h4 : ¬(Even a ∧ Odd b ∧ Even p ∧ Odd q))
    (h5 : ¬(Odd a ∧ Even b ∧ Odd q))
    (h6 : ¬(Odd b ∧ Odd p ∧ Even q)) :
    Odd a ∧ Even b ∧ Odd p ∧ Even q := by
  rcases lowestTerms_parity_cases hab hpq with c1 | c2 | c3 | c4 | c5 | c6 | c7
  · exact (h1 c1).elim
  · exact (h2 c2).elim
  · exact (h3 c3).elim
  · exact (h4 c4).elim
  · exact (h5 c5).elim
  · exact (h6 c6).elim
  · exact c7

/-- In the omitted lowest-terms parity regime where both $b$ and $q$ are even, the modulo-$2$
reduction of `scaledConvexMatrix G a b p q` vanishes identically. -/
theorem modTwoMatrix_scaledConvexMatrix_of_odd_even_odd_even
    (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (a : ℤ) {b : ℤ} (p : ℤ) {q : ℤ} (hb : Even b) (hq : Even q) :
    modTwoMatrix (scaledConvexMatrix G a b p q) = 0 := by
  rw [modTwoMatrix_scaledConvexMatrix, intCast_zmodTwo_eq_zero_of_even hb,
    intCast_zmodTwo_eq_zero_of_even hq]
  simp

/-- When both denominators $b$ and $q$ are even, the $2$-nullity of the modulo-$2$ reduction of
`scaledConvexMatrix G a b p q` equals the trivial vertex-count bound `Fintype.card V`. -/
theorem twoNullity_scaledConvexMatrix_of_even_even
    (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (a : ℤ) {b : ℤ} (p : ℤ) {q : ℤ} (hb : Even b) (hq : Even q) :
    twoNullity (modTwoMatrix (scaledConvexMatrix G a b p q)) = Fintype.card V := by
  rw [modTwoMatrix_scaledConvexMatrix_of_odd_even_odd_even G a p hb hq, twoNullity_zero]

/-! #### Reduced-Rational `ℚ` Specializations -/

private lemma ratCast_eq_num_div_intDen (r : ℚ) :
    (r : ℝ) = (r.num : ℝ) / ((r.den : ℤ) : ℝ) := by
  rw [Int.cast_natCast, Rat.cast_def]

private lemma intDen_ne_zero (r : ℚ) : (r.den : ℤ) ≠ 0 :=
  Nat.cast_ne_zero.mpr r.den_nz

/-- For any rational number `r : ℚ`, its reduced numerator `r.num` and denominator `(r.den : ℤ)`
are coprime over `ℤ`. -/
theorem rat_isCoprime_num_den (r : ℚ) : IsCoprime r.num (r.den : ℤ) := by
  have hc : IsCoprime (r.num.natAbs : ℤ) (r.den : ℤ) := r.reduced.isCoprime
  rcases Int.natAbs_eq r.num with h | h
  · rwa [← h] at hc
  · rw [h]
    exact hc.neg_left

private lemma even_intCast_of_even {n : ℕ} (hn : Even n) : Even (n : ℤ) := by
  rcases hn with ⟨k, rfl⟩
  exact ⟨k, by push_cast; rfl⟩

private lemma odd_intCast_of_odd {n : ℕ} (hn : Odd n) : Odd (n : ℤ) := by
  rcases hn with ⟨k, rfl⟩
  exact ⟨k, by push_cast; rfl⟩

/-- If the reduced denominator `r.den` of `r : ℚ` is even, then its numerator `r.num` is odd. -/
theorem rat_odd_num_of_even_den {r : ℚ} (hr : Even r.den) : Odd r.num := by
  rcases Int.even_or_odd r.num with hev | hodd
  · exact (not_even_and_even_of_isCoprime (rat_isCoprime_num_den r)
      ⟨hev, even_intCast_of_even hr⟩).elim
  · exact hodd

/-- If the reduced numerator `r.num` of `r : ℚ` is even, then its denominator `r.den` is odd. -/
theorem rat_odd_den_of_even_num {r : ℚ} (hr : Even r.num) : Odd r.den := by
  rcases Nat.even_or_odd r.den with hev | hodd
  · exact (not_even_and_even_of_isCoprime (rat_isCoprime_num_den r)
      ⟨hr, even_intCast_of_even hev⟩).elim
  · exact hodd

/-- Exhaustive parity classification for reduced rationals `α μ : ℚ`: either one of the six minimal
parity regimes holds, or both `α.den` and `μ.den` are even (forcing `Odd α.num ∧ Odd μ.num`). -/
theorem rat_lowestTerms_parity_cases (α μ : ℚ) :
    (Odd α.num ∧ Odd α.den ∧ Odd μ.num ∧ Odd μ.den) ∨
      (Even α.num ∧ Odd μ.num ∧ Odd μ.den) ∨
      (Odd α.num ∧ Odd α.den ∧ Even μ.num) ∨
      (Even α.num ∧ Even μ.num) ∨
      (Even α.den ∧ Odd μ.den) ∨
      (Odd α.den ∧ Even μ.den) ∨
      (Odd α.num ∧ Even α.den ∧ Odd μ.num ∧ Even μ.den) := by
  rcases Nat.even_or_odd α.den with hαd | hαd <;>
    rcases Nat.even_or_odd μ.den with hμd | hμd
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨rat_odd_num_of_even_den hαd, hαd, rat_odd_num_of_even_den hμd, hμd⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hαd, hμd⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hαd, hμd⟩)))))
  · rcases Int.even_or_odd α.num with hαn | hαn <;>
      rcases Int.even_or_odd μ.num with hμn | hμn
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hαn, hμn⟩)))
    · exact Or.inr (Or.inl ⟨hαn, hμn, hμd⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨hαn, hαd, hμn⟩))
    · exact Or.inl ⟨hαn, hαd, hμn, hμd⟩

section RatCorollaries

variable (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

/-- Rational `ℚ` specialization (odd/odd, odd/odd):
$m_{A_\alpha}(G, \mu) \le \mathrm{v}_\mathrm{o}(G)$. -/
theorem eigMultiplicity_convexAdjMatrix_ratCast_le_of_odd_odd_odd_odd
    {α μ : ℚ} (hα_num : Odd α.num) (hα_den : Odd α.den)
    (hμ_num : Odd μ.num) (hμ_den : Odd μ.den) :
    eigMultiplicity (G.convexAdjMatrix (α : ℝ)) (μ : ℝ) ≤ oddDegCount G := by
  rw [ratCast_eq_num_div_intDen α, ratCast_eq_num_div_intDen μ]
  exact eigMultiplicity_convexAdjMatrix_le_of_odd_odd_odd_odd G hα_num
    (odd_intCast_of_odd hα_den) hμ_num (odd_intCast_of_odd hμ_den)

/-- Rational `ℚ` specialization (even numerator of `α`, odd/odd `μ`):
$m_{A_\alpha}(G, \mu) \le \theta(G) - \tau(G) + \mathrm{v}_\mathrm{e}(G) + \mathrm{c}(G)$. -/
theorem eigMultiplicity_convexAdjMatrix_ratCast_le_of_even_odd_odd_odd
    {α μ : ℚ} (hα_num : Even α.num) (hμ_num : Odd μ.num) (hμ_den : Odd μ.den) :
    eigMultiplicity (G.convexAdjMatrix (α : ℝ)) (μ : ℝ) ≤
      G.cyclomaticNumber - maxDisjointOddCycles G + evenDegCount G +
        Nat.card G.ConnectedComponent := by
  rw [ratCast_eq_num_div_intDen α, ratCast_eq_num_div_intDen μ]
  exact eigMultiplicity_convexAdjMatrix_le_of_even_odd_odd_odd G hα_num
    (odd_intCast_of_odd (rat_odd_den_of_even_num hα_num)) hμ_num (odd_intCast_of_odd hμ_den)

/-- Rational `ℚ` specialization (odd/odd `α`, even numerator of `μ`):
$m_{A_\alpha}(G, \mu) \le \mathrm{v}_\mathrm{e}(G)$. -/
theorem eigMultiplicity_convexAdjMatrix_ratCast_le_of_odd_odd_even_odd
    {α μ : ℚ} (hα_num : Odd α.num) (hα_den : Odd α.den) (hμ_num : Even μ.num) :
    eigMultiplicity (G.convexAdjMatrix (α : ℝ)) (μ : ℝ) ≤ evenDegCount G := by
  rw [ratCast_eq_num_div_intDen α, ratCast_eq_num_div_intDen μ]
  exact eigMultiplicity_convexAdjMatrix_le_of_odd_odd_even_odd G hα_num
    (odd_intCast_of_odd hα_den) hμ_num (odd_intCast_of_odd (rat_odd_den_of_even_num hμ_num))

/-- Rational `ℚ` specialization (even numerators of `α` and `μ`):
$m_{A_\alpha}(G, \mu) \le \theta(G) - \tau(G) + \mathrm{v}_\mathrm{o}(G) + 2\mathrm{c}_\mathrm{e}(G)
- \mathrm{c}(G) + 2 i(G)$. -/
theorem eigMultiplicity_convexAdjMatrix_ratCast_le_of_even_odd_even_odd
    {α μ : ℚ} (hα_num : Even α.num) (hμ_num : Even μ.num) :
    eigMultiplicity (G.convexAdjMatrix (α : ℝ)) (μ : ℝ) ≤
      G.cyclomaticNumber - maxDisjointOddCycles G + oddDegCount G + 2 * evenCompCount G -
        Nat.card G.ConnectedComponent + 2 * notEvenIndicator G := by
  rw [ratCast_eq_num_div_intDen α, ratCast_eq_num_div_intDen μ]
  exact eigMultiplicity_convexAdjMatrix_le_of_even_odd_even_odd G hα_num
    (odd_intCast_of_odd (rat_odd_den_of_even_num hα_num)) hμ_num
    (odd_intCast_of_odd (rat_odd_den_of_even_num hμ_num))

/-- Rational `ℚ` specialization (even denominator of `α`, odd denominator of `μ`):
$m_{A_\alpha}(G, \mu) \le \theta(G) - \tau(G) + \mathrm{c}(G)$. -/
theorem eigMultiplicity_convexAdjMatrix_ratCast_le_of_odd_even_odd
    {α μ : ℚ} (hα_den : Even α.den) (hμ_den : Odd μ.den) :
    eigMultiplicity (G.convexAdjMatrix (α : ℝ)) (μ : ℝ) ≤
      G.cyclomaticNumber - maxDisjointOddCycles G + Nat.card G.ConnectedComponent := by
  rw [ratCast_eq_num_div_intDen α, ratCast_eq_num_div_intDen μ]
  exact eigMultiplicity_convexAdjMatrix_le_of_odd_even_odd G μ.num
    (rat_odd_num_of_even_den hα_den) (even_intCast_of_even hα_den) (intDen_ne_zero α)
    (odd_intCast_of_odd hμ_den)

/-- Rational `ℚ` specialization (odd denominator of `α`, even denominator of `μ`):
$m_{A_\alpha}(G, \mu) = 0$. -/
theorem eigMultiplicity_convexAdjMatrix_ratCast_eq_zero_of_odd_odd_even
    {α μ : ℚ} (hα_den : Odd α.den) (hμ_den : Even μ.den) :
    eigMultiplicity (G.convexAdjMatrix (α : ℝ)) (μ : ℝ) = 0 := by
  rw [ratCast_eq_num_div_intDen α, ratCast_eq_num_div_intDen μ]
  exact eigMultiplicity_convexAdjMatrix_eq_zero_of_odd_odd_even G α.num
    (odd_intCast_of_odd hα_den) (rat_odd_num_of_even_den hμ_den)
    (even_intCast_of_even hμ_den) (intDen_ne_zero μ)

/-- If `α : ℚ` has odd reduced denominator and `μ : ℚ` has even reduced denominator, then `(μ : ℝ)`
is not an eigenvalue in `G.convexAdjSpectrum (α : ℝ)`. -/
theorem notMem_convexAdjSpectrum_ratCast_of_odd_odd_even
    {α μ : ℚ} (hα_den : Odd α.den) (hμ_den : Even μ.den) :
    (μ : ℝ) ∉ G.convexAdjSpectrum (α : ℝ) := by
  rw [← Multiset.count_eq_zero, ← eigMultiplicity_convexAdjMatrix_eq_count_convexAdjSpectrum]
  exact eigMultiplicity_convexAdjMatrix_ratCast_eq_zero_of_odd_odd_even G hα_den hμ_den

end RatCorollaries

end ParityRegimes

end Papers.arxiv_2212_11643
