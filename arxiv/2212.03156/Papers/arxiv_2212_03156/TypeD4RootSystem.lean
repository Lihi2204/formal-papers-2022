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

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import PaperLib.Combinatorics.SignedPermutation.TypeD
public import TauCeti.LinearAlgebra.Matrix.Cartan.Coxeter.Basic
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.D.Basic

import PaperLib.Combinatorics.SignedPermutation.Coxeter
import TauCeti.LinearAlgebra.RootSystem.BraidRelation
import TauCeti.LinearAlgebra.RootSystem.SimpleReflections
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Reduced
import TauCeti.LinearAlgebra.RootSystem.Weyl.Group

/-!
# The Type $D_4$ Root System, Faithful Reflection Matrices, and Carter Factorizations

This module formalizes the concrete root-datum, matrix-representation, weight-reflection, and
Carter-diagram factorization results for the finite Weyl group $W(D_4)$ and classical Weyl group
orders studied by Rafael Stekolshchik (arXiv:2212.03156v1), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2212_03156.d4RootDatum`, `Papers.arxiv_2212_03156.d4Base`,
  `Papers.arxiv_2212_03156.d4SimpleIndex`, `Papers.arxiv_2212_03156.d4SimpleRefl`,
  `Papers.arxiv_2212_03156.d4WordProd`: the canonical simply connected integral root datum of
  type $D_4$, its Bourbaki-numbered base, its $24$ roots ($12$ positive roots), simple reflections,
  and simple-reflection words.
- `Papers.arxiv_2212_03156.d4StdBasis`, `Papers.arxiv_2212_03156.d4SimpleRootEuclid`,
  `Papers.arxiv_2212_03156.d4FundWeightEuclid`, `Papers.arxiv_2212_03156.d4CartanMatrix`,
  `Papers.arxiv_2212_03156.d4CartanInv`, `Papers.arxiv_2212_03156.d4PrintedMatrixEqA20`:
  Euclidean $\mathbb{Q}^4$ realization of $\{e_1, e_2, e_3, e_4\}$, Bourbaki simple roots,
  fundamental weights, Cartan matrix $B$ and its inverse $B^{-1}$, Kronecker duality, and
  coordinate inversion formulas.
- `Papers.arxiv_2212_03156.d4ReflMatrix`, `Papers.arxiv_2212_03156.d4WordMatrix`,
  `Papers.arxiv_2212_03156.d4WeylToMatrixHom`, `Papers.arxiv_2212_03156.d4WeylEquivTypeD`:
  the $4 \times 4$ integral simple-reflection matrices `s1..s4`, column/row duality with weight
  reflections, faithful homomorphism into $\mathrm{GL}_4(\mathbb{Z})$, explicit group isomorphism
  $W(D_4) \simeq D_4 \le B_4$ (`SignedPerm.typeDSubgroup 4`) of order $192$, and classical Weyl
  group orders for $B_7$, $B_8$, and $D_8$.
- `Papers.arxiv_2212_03156.d4RepetitionLambda0`, `Papers.arxiv_2212_03156.d4RepetitionLambda1`,
  `Papers.arxiv_2212_03156.d4RepetitionLambda2`, `Papers.arxiv_2212_03156.d4RepetitionXi`:
  the level-$2$/level-$3$ repetition example in $W(D_4)$ and Snow's tie-breaking condition.
- `Papers.arxiv_2212_03156.euclidRootRefl`, `Papers.arxiv_2212_03156.d4RootIdx`,
  `Papers.arxiv_2212_03156.d4RootRefl`, `Papers.arxiv_2212_03156.d4Class11Word`,
  `Papers.arxiv_2212_03156.d4Class12Word`, `Papers.arxiv_2212_03156.d4TildeAlpha3`,
  `Papers.arxiv_2212_03156.d4CarterD4a1Roots`, `Papers.arxiv_2212_03156.d4FourOrthogRoots`:
  non-orthogonal root reflection identities and the Carter diagram factorizations of conjugacy
  classes $D_4(a_1)$ ($s_{\tilde\alpha_3} s_{\alpha_1} s_{\alpha_4} s_{\alpha_2}$ with
  $\tilde\alpha_3 = -(\alpha_1 + \alpha_2 + \alpha_3)$ and $(\tilde\alpha_3, \alpha_4) = 1$) and
  $4A_1$ ($s_{\alpha_2} s_{\alpha_1 + \alpha_2 + \alpha_3} s_{\alpha_1 + \alpha_2 + \alpha_4}
  s_{\alpha_2 + \alpha_3 + \alpha_4}$).

## Source correspondence

- §1.2 and Table 2.1: `natCard_d4WeylGroup`, `card_d4WeylGroup`,
  `card_signedPerm_b7`, `card_signedPerm_b8`, `natCard_typeDSubgroup_d8`,
  `natCard_typeDSubgroup_d8_ne_printed`.
- §2.4.1–§2.4.2: `d4_repetition_w1_lambda0`,
  `d4_repetition_w2_lambda0`, `d4_repetition_s3_lambda1`, `d4_repetition_s2_lambda2`,
  `d4_braid_s3_s2_s3`, `d4_snow_tiebreak_accept_s3`, `d4_snow_tiebreak_reject_s2`.
- §4.1:
  `euclidRootRefl_conj_eq_add`, `euclidRootRefl_mul_eq_add_mul`,
  `euclidRootRefl_mul_eq_mul_add`, `euclidRootRefl_mul_pow_three`,
  `d4RootRefl_conj_eq_add`, `d4RootRefl_mul_eq_add_mul`, `d4RootRefl_mul_eq_mul_add`,
  `d4RootRefl_mul_pow_three`, `d4Class11_eq_four_refls`, `d4Class11_conj_s1_eq_carter`,
  `d4TildeAlpha3_dot_alpha4`, `linearIndependent_d4CarterD4a1Roots`,
  `d4Class12_eq_four_orthog_refls`, `d4FourOrthogRoots_pairwise_orthog`,
  `linearIndependent_d4FourOrthogRoots`, `d4Class12_smul_eq_neg`, `d4Class12_matrix_eq_neg_one`,
  `d4Class12_eq_level12_word`.
- Appendix A.6 (, Eqs. (A.17)–(A.20)): `d4StdBasis_zero_eq`,
  `d4StdBasis_one_eq`, `d4StdBasis_two_eq`, `d4StdBasis_three_eq`, `d4StdBasis_three_ne_printed`,
  `d4FundWeightEuclid_eq_alpha`, `d4FundWeightEuclid_dotProduct_simpleRoot`,
  `d4CartanMatrix_mul_inv`, `d4CartanInv_mul_cartanMatrix`, `d4FundWeightEuclid_eq_cartanInv_smul`,
  `d4PrintedMatrixEqA20_apply_one_one`, `d4PrintedMatrixEqA20_mul_inv_ne_one`.
- Appendix B.1: `d4ReflMatrix_eq_reflMatrix`,
  `vecMul_d4ReflMatrix_eq_weightRefl`, `vecMul_d4ReflMatrix_eq_smul`,
  `vecMul_d4WordMatrix_reverse_eq_smul`, `d4WeylToMatrixHom_injective`, `d4WeylEquivTypeD`.

## Formalization Notes

- Appendix A.6, first display (Eq. (A.17)): the fourth coordinate inversion formula is printed as
  $e_4 = (\alpha_4 - \alpha_4)/2$ (which vanishes), whereas $e_4 = (\alpha_4 - \alpha_3)/2$; see
  `d4StdBasis_three_eq` and `d4StdBasis_three_ne_printed`.
- Appendix A.6, last display (Eq. (A.20)): the $(2, 2)$ entry of the $D_4$ Cartan matrix $B$ is
  printed as $-2$ rather than $2$, so the printed matrix fails to invert $B^{-1}$ and violates the
  Cartan diagonal condition (`Cmatr` in Appendix B.1 has the standard $+2$ entry); see
  `d4PrintedMatrixEqA20_apply_one_one` and `d4PrintedMatrixEqA20_mul_inv_ne_one`.
- §1.2 and Table 2.1: the total element count of $W(D_8)$ is printed as
  $5169960$, whereas $|W(D_8)| = 2^7 \cdot 8! = 5160960$ (matching the sum of the level sizes in
  the $D_8$ column of Table 2.1); see `natCard_typeDSubgroup_d8` and
  `natCard_typeDSubgroup_d8_ne_printed`.
-/

public section

namespace Papers.arxiv_2212_03156

open Function Set

/-! ## Section 1: $D_4$ Root Datum, Euclidean Basis, Fundamental Weights, and Cartan Matrix -/

/-- The canonical simply connected integral root datum of type $D_4$ on `Fin 4 → ℤ`, with $24$
roots indexed by `Fin 24` (`2 * 4 * (4 - 1) = 24`). -/
noncomputable abbrev d4RootDatum : RootDatum (Fin 24) (Fin 4 → ℤ) (Fin 4 → ℤ) :=
  TauCeti.DynkinType.typeDSimplyConnectedRootDatum 4 (by decide)

/-- The Bourbaki-numbered pinned base of `d4RootDatum`, supported on the first four root indices. -/
noncomputable abbrev d4Base : d4RootDatum.Base :=
  TauCeti.DynkinType.typeDSimplyConnectedBase 4 (by decide)

/-- The root index `Fin 24` of the `i`-th Bourbaki simple root of `d4RootDatum` (`i : Fin 4`). -/
def d4SimpleIndex (i : Fin 4) : Fin 24 :=
  TauCeti.DynkinType.typeDSimpleIndex 4 (by decide) i

lemma d4SimpleIndex_def (i : Fin 4) :
    d4SimpleIndex i = TauCeti.DynkinType.typeDSimpleIndex 4 (by decide) i := by
  unfold d4SimpleIndex; rfl

@[simp] lemma d4SimpleIndex_val (i : Fin 4) : (d4SimpleIndex i : ℕ) = i := by
  rw [d4SimpleIndex_def, TauCeti.DynkinType.typeDSimpleIndex_val]

lemma d4SimpleIndex_mem_support (i : Fin 4) : d4SimpleIndex i ∈ d4Base.support := by
  rw [TauCeti.DynkinType.mem_typeDSimplyConnectedBase_support (by decide), d4SimpleIndex_val]
  exact i.isLt

/-- Equivalence between `Fin 4` and `d4Base.support` preserving Bourbaki node order. -/
def d4SupportEquiv : Fin 4 ≃ d4Base.support where
  toFun i := ⟨d4SimpleIndex i, d4SimpleIndex_mem_support i⟩
  invFun s := ⟨(s : Fin 24).val,
    (TauCeti.DynkinType.mem_typeDSimplyConnectedBase_support (by decide)).mp s.2⟩
  left_inv i := Fin.ext (d4SimpleIndex_val i)
  right_inv s := Subtype.ext (Fin.ext (d4SimpleIndex_val _))

@[simp] lemma coe_d4SupportEquiv (i : Fin 4) :
    ((d4SupportEquiv i : d4Base.support) : Fin 24) = d4SimpleIndex i := by
  unfold d4SupportEquiv; rfl

/-- The `i`-th simple reflection $s_{i+1} \in W(D_4)$ (`i : Fin 4` in $0$-based Bourbaki
indexing). -/
noncomputable def d4SimpleRefl (i : Fin 4) : d4RootDatum.weylGroup :=
  RootPairing.weylGroup.ofIdx d4RootDatum (d4SimpleIndex i)

lemma d4SimpleRefl_def (i : Fin 4) :
    d4SimpleRefl i = RootPairing.weylGroup.ofIdx d4RootDatum (d4SimpleIndex i) := by
  unfold d4SimpleRefl; rfl

@[simp] theorem d4SimpleRefl_mul_self (i : Fin 4) : d4SimpleRefl i * d4SimpleRefl i = 1 := by
  rw [d4SimpleRefl_def, RootPairing.weylGroup.ofIdx_mul_self]

@[simp] theorem d4SimpleRefl_inv (i : Fin 4) : (d4SimpleRefl i)⁻¹ = d4SimpleRefl i := by
  rw [d4SimpleRefl_def, RootPairing.weylGroup.ofIdx_inv_eq]

/-- The Weyl group element of $W(D_4)$ spelled by a list of $0$-based simple-reflection indices
`l : List (Fin 4)`. -/
noncomputable def d4WordProd (l : List (Fin 4)) : d4RootDatum.weylGroup :=
  (l.map d4SimpleRefl).prod

lemma d4WordProd_def (l : List (Fin 4)) : d4WordProd l = (l.map d4SimpleRefl).prod := by
  unfold d4WordProd; rfl

@[simp] lemma d4WordProd_nil : d4WordProd [] = 1 := by rw [d4WordProd_def]; rfl
@[simp] lemma d4WordProd_cons (i : Fin 4) (l : List (Fin 4)) :
    d4WordProd (i :: l) = d4SimpleRefl i * d4WordProd l := by
  rw [d4WordProd_def, d4WordProd_def, List.map_cons, List.prod_cons]
lemma d4WordProd_singleton (i : Fin 4) : d4WordProd [i] = d4SimpleRefl i := by
  rw [d4WordProd_cons, d4WordProd_nil, mul_one]
@[simp] lemma d4WordProd_append (l₁ l₂ : List (Fin 4)) :
    d4WordProd (l₁ ++ l₂) = d4WordProd l₁ * d4WordProd l₂ := by
  rw [d4WordProd_def, d4WordProd_def, d4WordProd_def, List.map_append, List.prod_append]

/-- Reversing a word inverts the Weyl group element it spells in `d4RootDatum.weylGroup`. -/
@[simp] theorem d4WordProd_reverse (l : List (Fin 4)) :
    d4WordProd l.reverse = (d4WordProd l)⁻¹ := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.reverse_cons, d4WordProd_append, ih, d4WordProd_singleton, d4WordProd_cons,
      _root_.mul_inv_rev, d4SimpleRefl_inv]

/-- The root index type of `d4RootDatum` has cardinality $24$. -/
private lemma natCard_d4Roots : Nat.card (Fin 24) = 24 := by simp

/-- The $D_4$ root system has exactly $12$ positive roots (`Nlevels - 1 = 12`). -/
theorem ncard_posRoots_d4 : (TauCeti.posRoots d4RootDatum d4Base).ncard = 12 := by
  rw [TauCeti.ncard_posRoots_eq_natCard_div_two]; simp

/-- The pinned $D_4$ root datum realizes Cartan type `DynkinType.D 4`. -/
theorem hasCartanType_d4RootDatum :
    TauCeti.HasCartanType d4RootDatum d4Base (.D 4) :=
  TauCeti.DynkinType.hasCartanType_typeDSimplyConnectedRootDatum 4 (by decide)

/-- Standard orthonormal basis vector $e_{i+1} \in \mathbb{Q}^4$ (`i : Fin 4`). -/
def d4StdBasis (i : Fin 4) : Fin 4 → ℚ := Pi.single i 1
lemma d4StdBasis_def (i : Fin 4) : d4StdBasis i = Pi.single i 1 := by unfold d4StdBasis; rfl
@[simp, grind =] lemma d4StdBasis_apply (i j : Fin 4) :
    d4StdBasis i j = if j = i then 1 else 0 := by rw [d4StdBasis_def, Pi.single_apply]

/-- Orthonormality of the standard Euclidean basis `{e₀, e₁, e₂, e₃}` under `dotProduct`. -/
@[simp] theorem d4StdBasis_dotProduct (i j : Fin 4) :
    d4StdBasis i ⬝ᵥ d4StdBasis j = if i = j then 1 else 0 := by
  rw [d4StdBasis_def, d4StdBasis_def, single_dotProduct, one_mul, Pi.single_apply]

/-- The Bourbaki-numbered simple roots of $D_4$ in Euclidean coordinates $\mathbb{Q}^4$:
$\alpha_0 = e_0 - e_1$, $\alpha_1 = e_1 - e_2$, $\alpha_2 = e_2 - e_3$, $\alpha_3 = e_2 + e_3$. -/
def d4SimpleRootEuclid (i : Fin 4) : Fin 4 → ℚ :=
  fun j ↦ (TauCeti.DynkinType.typeDSimpleRoot 4 (by decide) i j : ℚ)

lemma d4SimpleRootEuclid_def (i j : Fin 4) :
    d4SimpleRootEuclid i j = (TauCeti.DynkinType.typeDSimpleRoot 4 (by decide) i j : ℚ) := by
  unfold d4SimpleRootEuclid; rfl

private lemma typeDSimpleRoot_four_zero :
    TauCeti.DynkinType.typeDSimpleRoot 4 (by decide) 0 = Pi.single 0 1 - Pi.single 1 1 :=
  TauCeti.DynkinType.typeDSimpleRoot_of_add_one_lt (by decide) (by decide)
private lemma typeDSimpleRoot_four_one :
    TauCeti.DynkinType.typeDSimpleRoot 4 (by decide) 1 = Pi.single 1 1 - Pi.single 2 1 :=
  TauCeti.DynkinType.typeDSimpleRoot_of_add_one_lt (by decide) (by decide)
private lemma typeDSimpleRoot_four_two :
    TauCeti.DynkinType.typeDSimpleRoot 4 (by decide) 2 = Pi.single 2 1 - Pi.single 3 1 :=
  TauCeti.DynkinType.typeDSimpleRoot_of_add_one_lt (by decide) (by decide)
private lemma typeDSimpleRoot_four_three :
    TauCeti.DynkinType.typeDSimpleRoot 4 (by decide) 3 = Pi.single 2 1 + Pi.single 3 1 :=
  TauCeti.DynkinType.typeDSimpleRoot_of_not_add_one_lt (by decide) (by decide)

/-- First Bourbaki simple root $\alpha_1 = e_1 - e_2$ ($0$-based `d4SimpleRootEuclid 0`). -/
theorem d4SimpleRootEuclid_zero : d4SimpleRootEuclid 0 = d4StdBasis 0 - d4StdBasis 1 := by
  ext j; rw [d4SimpleRootEuclid_def, typeDSimpleRoot_four_zero, Pi.sub_apply, Pi.sub_apply,
    d4StdBasis_apply, d4StdBasis_apply]; fin_cases j <;> simp
/-- Second Bourbaki simple root $\alpha_2 = e_2 - e_3$ ($0$-based `d4SimpleRootEuclid 1`). -/
theorem d4SimpleRootEuclid_one : d4SimpleRootEuclid 1 = d4StdBasis 1 - d4StdBasis 2 := by
  ext j; rw [d4SimpleRootEuclid_def, typeDSimpleRoot_four_one, Pi.sub_apply, Pi.sub_apply,
    d4StdBasis_apply, d4StdBasis_apply]; fin_cases j <;> simp
/-- Third Bourbaki simple root $\alpha_3 = e_3 - e_4$ ($0$-based `d4SimpleRootEuclid 2`). -/
theorem d4SimpleRootEuclid_two : d4SimpleRootEuclid 2 = d4StdBasis 2 - d4StdBasis 3 := by
  ext j; rw [d4SimpleRootEuclid_def, typeDSimpleRoot_four_two, Pi.sub_apply, Pi.sub_apply,
    d4StdBasis_apply, d4StdBasis_apply]; fin_cases j <;> simp
/-- Fourth Bourbaki simple root $\alpha_4 = e_3 + e_4$ ($0$-based `d4SimpleRootEuclid 3`). -/
theorem d4SimpleRootEuclid_three : d4SimpleRootEuclid 3 = d4StdBasis 2 + d4StdBasis 3 := by
  ext j; rw [d4SimpleRootEuclid_def, typeDSimpleRoot_four_three, Pi.add_apply, Pi.add_apply,
    d4StdBasis_apply, d4StdBasis_apply]; fin_cases j <;> simp

private lemma d4SimpleRootEuclid_eval (i j : Fin 4) :
    d4SimpleRootEuclid i j =
      match i, j with
      | 0, 0 => 1 | 0, 1 => -1 | 0, _ => 0
      | 1, 1 => 1 | 1, 2 => -1 | 1, _ => 0
      | 2, 2 => 1 | 2, 3 => -1 | 2, _ => 0
      | 3, 2 => 1 | 3, 3 => 1  | 3, _ => 0 := by
  fin_cases i
  · change d4SimpleRootEuclid 0 j = _
    rw [d4SimpleRootEuclid_zero]; fin_cases j <;> norm_num [d4StdBasis_apply]
  · change d4SimpleRootEuclid 1 j = _
    rw [d4SimpleRootEuclid_one]; fin_cases j <;> norm_num [d4StdBasis_apply]
  · change d4SimpleRootEuclid 2 j = _
    rw [d4SimpleRootEuclid_two]; fin_cases j <;> norm_num [d4StdBasis_apply]
  · change d4SimpleRootEuclid 3 j = _
    rw [d4SimpleRootEuclid_three]; fin_cases j <;> norm_num [d4StdBasis_apply]

/-- First Euclidean basis vector: $e_1 = \alpha_1 + \alpha_2 + (\alpha_3 + \alpha_4)/2$. -/
theorem d4StdBasis_zero_eq :
    d4StdBasis 0 = d4SimpleRootEuclid 0 + d4SimpleRootEuclid 1 +
      (1 / 2 : ℚ) • (d4SimpleRootEuclid 2 + d4SimpleRootEuclid 3) := by
  rw [d4SimpleRootEuclid_zero, d4SimpleRootEuclid_one, d4SimpleRootEuclid_two,
    d4SimpleRootEuclid_three]; ext j; fin_cases j <;> norm_num [d4StdBasis_apply]
/-- Second Euclidean basis vector: $e_2 = \alpha_2 + (\alpha_3 + \alpha_4)/2$. -/
theorem d4StdBasis_one_eq :
    d4StdBasis 1 = d4SimpleRootEuclid 1 +
      (1 / 2 : ℚ) • (d4SimpleRootEuclid 2 + d4SimpleRootEuclid 3) := by
  rw [d4SimpleRootEuclid_one, d4SimpleRootEuclid_two, d4SimpleRootEuclid_three]
  ext j; fin_cases j <;> norm_num [d4StdBasis_apply]
/-- Third Euclidean basis vector: $e_3 = (\alpha_3 + \alpha_4)/2$. -/
theorem d4StdBasis_two_eq :
    d4StdBasis 2 = (1 / 2 : ℚ) • (d4SimpleRootEuclid 2 + d4SimpleRootEuclid 3) := by
  rw [d4SimpleRootEuclid_two, d4SimpleRootEuclid_three]
  ext j; fin_cases j <;> norm_num [d4StdBasis_apply]
/-- Repaired fourth Euclidean basis vector: $e_4 = (\alpha_4 - \alpha_3)/2$. -/
theorem d4StdBasis_three_eq :
    d4StdBasis 3 = (1 / 2 : ℚ) • (d4SimpleRootEuclid 3 - d4SimpleRootEuclid 2) := by
  rw [d4SimpleRootEuclid_two, d4SimpleRootEuclid_three]
  ext j; fin_cases j <;> norm_num [d4StdBasis_apply]

/-- Formal erratum counterexample for the printed fourth coordinate formula
$e_4 = (\alpha_4 - \alpha_4)/2$: the right-hand side is $0$, whereas $e_4 \ne 0$. -/
theorem d4StdBasis_three_ne_printed :
    d4StdBasis 3 ≠ (1 / 2 : ℚ) • (d4SimpleRootEuclid 3 - d4SimpleRootEuclid 3) := by
  intro h; have h3 := congrFun h 3; norm_num [d4StdBasis_apply] at h3

/-- The four fundamental dominant weights $\{\bar\omega_1, \bar\omega_2, \bar\omega_3,
\bar\omega_4\}$ of $D_4$ in Euclidean coordinates $\mathbb{Q}^4$:
$\bar\omega_1 = e_1$, $\bar\omega_2 = e_1 + e_2$,
$\bar\omega_3 = \frac{1}{2}(e_1 + e_2 + e_3 - e_4)$, and
$\bar\omega_4 = \frac{1}{2}(e_1 + e_2 + e_3 + e_4)$. -/
def d4FundWeightEuclid : Fin 4 → Fin 4 → ℚ
  | 0 => d4StdBasis 0
  | 1 => d4StdBasis 0 + d4StdBasis 1
  | 2 => (1 / 2 : ℚ) • (d4StdBasis 0 + d4StdBasis 1 + d4StdBasis 2 - d4StdBasis 3)
  | 3 => (1 / 2 : ℚ) • (d4StdBasis 0 + d4StdBasis 1 + d4StdBasis 2 + d4StdBasis 3)

@[simp] lemma d4FundWeightEuclid_zero : d4FundWeightEuclid 0 = d4StdBasis 0 := by
  unfold d4FundWeightEuclid; rfl
@[simp] lemma d4FundWeightEuclid_one :
    d4FundWeightEuclid 1 = d4StdBasis 0 + d4StdBasis 1 := by unfold d4FundWeightEuclid; rfl
@[simp] lemma d4FundWeightEuclid_two :
    d4FundWeightEuclid 2 =
      (1 / 2 : ℚ) • (d4StdBasis 0 + d4StdBasis 1 + d4StdBasis 2 - d4StdBasis 3) := by
  unfold d4FundWeightEuclid; rfl
@[simp] lemma d4FundWeightEuclid_three :
    d4FundWeightEuclid 3 =
      (1 / 2 : ℚ) • (d4StdBasis 0 + d4StdBasis 1 + d4StdBasis 2 + d4StdBasis 3) := by
  unfold d4FundWeightEuclid; rfl

private lemma d4FundWeightEuclid_eval (i j : Fin 4) :
    d4FundWeightEuclid i j =
      match i, j with
      | 0, 0 => 1 | 0, _ => 0
      | 1, 0 => 1 | 1, 1 => 1 | 1, _ => 0
      | 2, 3 => -1 / 2 | 2, _ => 1 / 2
      | 3, _ => 1 / 2 := by
  fin_cases i <;> fin_cases j <;> norm_num [d4FundWeightEuclid, d4StdBasis_apply]

/-- Simple-root expansions of the four fundamental weights of $D_4$:
$\bar\omega_1 = \alpha_1 + \alpha_2 + (\alpha_3 + \alpha_4)/2$,
$\bar\omega_2 = \alpha_1 + 2\alpha_2 + \alpha_3 + \alpha_4$,
$\bar\omega_3 = (\alpha_1 + 2\alpha_2 + 2\alpha_3 + \alpha_4)/2$, and
$\bar\omega_4 = (\alpha_1 + 2\alpha_2 + \alpha_3 + 2\alpha_4)/2$. -/
theorem d4FundWeightEuclid_eq_alpha :
    d4FundWeightEuclid 0 = d4SimpleRootEuclid 0 + d4SimpleRootEuclid 1 +
        (1 / 2 : ℚ) • (d4SimpleRootEuclid 2 + d4SimpleRootEuclid 3) ∧
      d4FundWeightEuclid 1 = d4SimpleRootEuclid 0 + (2 : ℚ) • d4SimpleRootEuclid 1 +
        d4SimpleRootEuclid 2 + d4SimpleRootEuclid 3 ∧
      d4FundWeightEuclid 2 = (1 / 2 : ℚ) • (d4SimpleRootEuclid 0 +
        (2 : ℚ) • d4SimpleRootEuclid 1 + (2 : ℚ) • d4SimpleRootEuclid 2 +
        d4SimpleRootEuclid 3) ∧
      d4FundWeightEuclid 3 = (1 / 2 : ℚ) • (d4SimpleRootEuclid 0 +
        (2 : ℚ) • d4SimpleRootEuclid 1 + d4SimpleRootEuclid 2 +
        (2 : ℚ) • d4SimpleRootEuclid 3) := by
  refine ⟨by rw [d4FundWeightEuclid_zero, d4StdBasis_zero_eq], ?_, ?_, ?_⟩ <;>
    (ext j; fin_cases j <;> norm_num [d4FundWeightEuclid_eval, d4SimpleRootEuclid_eval])

/-- Kronecker duality $\langle \bar\omega_i, \alpha_j \rangle = (\bar\omega_i, \alpha_j) =
\delta_{ij}$ between the Euclidean fundamental weights and simple roots of $D_4$. -/
@[simp] theorem d4FundWeightEuclid_dotProduct_simpleRoot (i j : Fin 4) :
    d4FundWeightEuclid i ⬝ᵥ d4SimpleRootEuclid j = if i = j then 1 else 0 := by
  rw [dotProduct, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> norm_num [d4FundWeightEuclid_eval, d4SimpleRootEuclid_eval]

/-- The Cartan matrix $B$ of type $D_4$ (`CartanMatrix.D 4`, matching `Cmatr` in
`reflections_D4.py`). -/
def d4CartanMatrix : Matrix (Fin 4) (Fin 4) ℤ := CartanMatrix.D 4
lemma d4CartanMatrix_def : d4CartanMatrix = CartanMatrix.D 4 := by unfold d4CartanMatrix; rfl

/-- Explicit entry formula for the $D_4$ Cartan matrix $B$: $2$ on the diagonal, $-1$ between the
central node $1$ and outer nodes $\{0, 2, 3\}$, and $0$ elsewhere. -/
theorem d4CartanMatrix_eq_of :
    d4CartanMatrix = Matrix.of fun i j : Fin 4 ↦
      if i = j then 2 else if (i = 1 ∧ j ≠ 1) ∨ (j = 1 ∧ i ≠ 1) then -1 else 0 := by
  rw [d4CartanMatrix_def]; ext i j; fin_cases i <;> fin_cases j <;> decide

@[simp] theorem d4CartanMatrix_transpose : d4CartanMatrix.transpose = d4CartanMatrix := by
  rw [d4CartanMatrix_def, CartanMatrix.D_transpose]

/-- The Gram matrix of the Euclidean simple roots of $D_4$ is the Cartan matrix `d4CartanMatrix`. -/
@[simp] theorem d4SimpleRootEuclid_dotProduct (i j : Fin 4) :
    d4SimpleRootEuclid i ⬝ᵥ d4SimpleRootEuclid j = (d4CartanMatrix i j : ℚ) := by
  have h := TauCeti.DynkinType.typeDSimpleRoot_dotProduct_typeDSimpleRoot (n := 4) (by decide) i j
  calc d4SimpleRootEuclid i ⬝ᵥ d4SimpleRootEuclid j
      = ((TauCeti.DynkinType.typeDSimpleRoot 4 (by decide) i ⬝ᵥ
          TauCeti.DynkinType.typeDSimpleRoot 4 (by decide) j : ℤ) : ℚ) := by
        simp [d4SimpleRootEuclid_def, dotProduct]
    _ = (d4CartanMatrix i j : ℚ) := by rw [h, d4CartanMatrix_def]

/-- The explicit rational inverse $B^{-1}$ of the $D_4$ Cartan matrix. -/
def d4CartanInv : Matrix (Fin 4) (Fin 4) ℚ :=
  Matrix.of fun i j : Fin 4 ↦
    match i, j with
    | 0, 0 => 1     | 0, 1 => 1 | 0, 2 => 1 / 2 | 0, 3 => 1 / 2
    | 1, 0 => 1     | 1, 1 => 2 | 1, 2 => 1     | 1, 3 => 1
    | 2, 0 => 1 / 2 | 2, 1 => 1 | 2, 2 => 1     | 2, 3 => 1 / 2
    | 3, 0 => 1 / 2 | 3, 1 => 1 | 3, 2 => 1 / 2 | 3, 3 => 1

/-- Right inverse identity $B \cdot B^{-1} = I_4$ over $\mathbb{Q}$. -/
@[simp] theorem d4CartanMatrix_mul_inv :
    d4CartanMatrix.map (Int.cast : ℤ → ℚ) * d4CartanInv = 1 := by
  rw [d4CartanMatrix_def]; ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_four, CartanMatrix.D, d4CartanInv, Matrix.one_apply]

/-- Left inverse identity $B^{-1} \cdot B = I_4$ over $\mathbb{Q}$. -/
@[simp] theorem d4CartanInv_mul_cartanMatrix :
    d4CartanInv * d4CartanMatrix.map (Int.cast : ℤ → ℚ) = 1 := by
  rw [d4CartanMatrix_def]; ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_four, CartanMatrix.D, d4CartanInv, Matrix.one_apply]

/-- Expression of each fundamental weight via the inverse Cartan matrix:
$\bar\omega_i = \sum_j (B^{-1})_{ij} \alpha_j$. -/
theorem d4FundWeightEuclid_eq_cartanInv_smul (i : Fin 4) :
    d4FundWeightEuclid i = ∑ j : Fin 4, d4CartanInv i j • d4SimpleRootEuclid j := by
  ext k; rw [Finset.sum_apply, Fin.sum_univ_four]; fin_cases i <;> fin_cases k <;>
    norm_num [d4FundWeightEuclid_eval, d4SimpleRootEuclid_eval, d4CartanInv]

/-- The $4 \times 4$ rational matrix differing from `d4CartanMatrix` by having $-2$ rather than
$2$ in the $(1, 1)$ ($0$-based, i.e., $(2, 2)$ $1$-based) entry. -/
def d4PrintedMatrixEqA20 : Matrix (Fin 4) (Fin 4) ℚ :=
  Matrix.of fun i j : Fin 4 ↦
    match i, j with
    | 0, 0 => 2  | 0, 1 => -1 | 0, 2 => 0  | 0, 3 => 0
    | 1, 0 => -1 | 1, 1 => -2 | 1, 2 => -1 | 1, 3 => -1
    | 2, 0 => 0  | 2, 1 => -1 | 2, 2 => 2  | 2, 3 => 0
    | 3, 0 => 0  | 3, 1 => -1 | 3, 2 => 0  | 3, 3 => 2

/-- `d4PrintedMatrixEqA20` has diagonal entry $(1, 1)$ equal to $-2 \ne 2$, violating the Cartan
matrix diagonal condition. -/
theorem d4PrintedMatrixEqA20_apply_one_one :
    d4PrintedMatrixEqA20 1 1 = -2 ∧ d4PrintedMatrixEqA20 1 1 ≠ 2 := by
  norm_num [d4PrintedMatrixEqA20]

/-- Multiplying `d4PrintedMatrixEqA20` by `d4CartanInv` does not yield the identity matrix. -/
theorem d4PrintedMatrixEqA20_mul_inv_ne_one : d4PrintedMatrixEqA20 * d4CartanInv ≠ 1 := by
  intro h; have h11 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℚ ↦ M 1 1) h
  norm_num [Matrix.mul_apply, Fin.sum_univ_four, d4PrintedMatrixEqA20, d4CartanInv,
    Matrix.one_apply] at h11

/-! ## Section 2: Faithful $4 \times 4$ Matrix Representation and Isomorphism with $D_4$ -/

/-- The four $4 \times 4$ integral reflection matrices `s1, s2, s3, s4` from `reflections_D4.py`
(`i : Fin 4`). -/
def d4ReflMatrix : Fin 4 → Matrix (Fin 4) (Fin 4) ℤ
  | 0 => Matrix.of fun r c : Fin 4 ↦
      match r, c with
      | 0, 0 => -1 | 0, 1 => 1 | 0, _ => 0
      | 1, 1 => 1  | 1, _ => 0
      | 2, 2 => 1  | 2, _ => 0
      | 3, 3 => 1  | 3, _ => 0
  | 1 => Matrix.of fun r c : Fin 4 ↦
      match r, c with
      | 0, 0 => 1  | 0, _ => 0
      | 1, 0 => 1  | 1, 1 => -1 | 1, 2 => 1 | 1, 3 => 1
      | 2, 2 => 1  | 2, _ => 0
      | 3, 3 => 1  | 3, _ => 0
  | 2 => Matrix.of fun r c : Fin 4 ↦
      match r, c with
      | 0, 0 => 1  | 0, _ => 0
      | 1, 1 => 1  | 1, _ => 0
      | 2, 1 => 1  | 2, 2 => -1 | 2, _ => 0
      | 3, 3 => 1  | 3, _ => 0
  | 3 => Matrix.of fun r c : Fin 4 ↦
      match r, c with
      | 0, 0 => 1  | 0, _ => 0
      | 1, 1 => 1  | 1, _ => 0
      | 2, 2 => 1  | 2, _ => 0
      | 3, 1 => 1  | 3, 3 => -1 | 3, _ => 0

/-- `d4ReflMatrix i` coincides with `Matrix.reflMatrix d4CartanMatrix i`, the matrix of the simple
reflection $s_{i+1}$ in the Bourbaki simple-root basis acting on column vectors. -/
theorem d4ReflMatrix_eq_reflMatrix (i : Fin 4) :
    d4ReflMatrix i = Matrix.reflMatrix d4CartanMatrix i := by
  rw [d4CartanMatrix_def]; ext r c; fin_cases i <;> fin_cases r <;> fin_cases c <;> decide

/-- Each generator matrix `d4ReflMatrix i` is an integral involution: `s_i * s_i = 1`. -/
@[simp] theorem d4ReflMatrix_mul_self (i : Fin 4) : d4ReflMatrix i * d4ReflMatrix i = 1 := by
  ext r c; fin_cases i <;> fin_cases r <;> fin_cases c <;> decide

/-- Column action of `d4ReflMatrix i` on the Euclidean simple-root basis:
$s_i(\alpha_j) = \sum_k (\text{d4ReflMatrix } i)_{kj} \alpha_k$. -/
theorem d4SimpleRootEuclid_refl_eq_sum_d4ReflMatrix (i j : Fin 4) :
    d4SimpleRootEuclid j - (d4SimpleRootEuclid j ⬝ᵥ d4SimpleRootEuclid i) • d4SimpleRootEuclid i =
      ∑ k : Fin 4, (d4ReflMatrix i k j : ℚ) • d4SimpleRootEuclid k := by
  rw [d4SimpleRootEuclid_dotProduct, d4ReflMatrix_eq_reflMatrix]; ext m
  rw [Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> fin_cases m <;>
    norm_num [Matrix.reflMatrix_apply, d4CartanMatrix_def, CartanMatrix.D, d4SimpleRootEuclid_eval]

/-- Row-vector duality: multiplying a fundamental-weight coordinate row vector `w : Fin 4 → ℤ` on
the right by `d4ReflMatrix i` computes the weight reflection
$(w \cdot s_i)_j = w_j - w_i B_{ij}$. -/
theorem vecMul_d4ReflMatrix_eq_weightRefl (w : Fin 4 → ℤ) (i : Fin 4) :
    Matrix.vecMul w (d4ReflMatrix i) = fun j ↦ w j - w i * d4CartanMatrix i j := by
  rw [d4ReflMatrix_eq_reflMatrix]; funext j
  simp only [Matrix.vecMul, dotProduct, Matrix.reflMatrix_apply, mul_sub, mul_ite, mul_one,
    mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hsymm : d4CartanMatrix j i = d4CartanMatrix i j :=
    congrArg (fun M : Matrix (Fin 4) (Fin 4) ℤ ↦ M j i) d4CartanMatrix_transpose.symm
  rw [hsymm]

/-- Action of the simple reflection `d4SimpleRefl i` on a weight vector `w : Fin 4 → ℤ` in the
pinned character lattice of `d4RootDatum`. -/
theorem d4SimpleRefl_smul (i : Fin 4) (w : Fin 4 → ℤ) :
    d4SimpleRefl i • w = fun j ↦ w j - w i * d4CartanMatrix i j := by
  rw [d4SimpleRefl_def, RootPairing.weylGroup.ofIdx_smul, RootPairing.Equiv.reflection_smul,
    RootPairing.reflection_apply]
  have hcor : d4RootDatum.coroot' (d4SimpleIndex i) w = w i := by
    change d4RootDatum.toLinearMap w (d4RootDatum.coroot (d4SimpleIndex i)) = w i
    rw [TauCeti.DynkinType.toLinearMap_typeDSimplyConnectedRootDatum, d4SimpleIndex_def,
      TauCeti.DynkinType.coroot_typeDSimpleIndex (n := 4) (by decide), dotProduct_single, mul_one]
  rw [hcor, d4SimpleIndex_def, TauCeti.DynkinType.root_typeDSimpleIndex (n := 4) (by decide),
    ← d4CartanMatrix_def]; rfl

/-- Right multiplication of `w : Fin 4 → ℤ` by `d4ReflMatrix i` agrees with the Weyl group action
`d4SimpleRefl i • w`. -/
theorem vecMul_d4ReflMatrix_eq_smul (w : Fin 4 → ℤ) (i : Fin 4) :
    Matrix.vecMul w (d4ReflMatrix i) = d4SimpleRefl i • w := by
  rw [vecMul_d4ReflMatrix_eq_weightRefl, d4SimpleRefl_smul]

/-- The $4 \times 4$ integral matrix product of a word `l : List (Fin 4)` in the generators
`d4ReflMatrix`. -/
def d4WordMatrix (l : List (Fin 4)) : Matrix (Fin 4) (Fin 4) ℤ := (l.map d4ReflMatrix).prod
lemma d4WordMatrix_def (l : List (Fin 4)) : d4WordMatrix l = (l.map d4ReflMatrix).prod := by
  unfold d4WordMatrix; rfl
@[simp] lemma d4WordMatrix_nil : d4WordMatrix [] = 1 := by rw [d4WordMatrix_def]; rfl
@[simp] lemma d4WordMatrix_cons (i : Fin 4) (l : List (Fin 4)) :
    d4WordMatrix (i :: l) = d4ReflMatrix i * d4WordMatrix l := by
  rw [d4WordMatrix_def, d4WordMatrix_def, List.map_cons, List.prod_cons]
@[simp] lemma d4WordMatrix_append (l₁ l₂ : List (Fin 4)) :
    d4WordMatrix (l₁ ++ l₂) = d4WordMatrix l₁ * d4WordMatrix l₂ := by
  rw [d4WordMatrix_def, d4WordMatrix_def, d4WordMatrix_def, List.map_append, List.prod_append]

/-- Word-action duality: for any word `l : List (Fin 4)` and starting weight `w₀ : Fin 4 → ℤ`,
iterated left reflection `(d4WordProd l) • w₀` equals right multiplication by the reversed word
matrix `Matrix.vecMul w₀ (d4WordMatrix l.reverse)`. -/
theorem vecMul_d4WordMatrix_reverse_eq_smul (w₀ : Fin 4 → ℤ) (l : List (Fin 4)) :
    Matrix.vecMul w₀ (d4WordMatrix l.reverse) = d4WordProd l • w₀ := by
  induction l with
  | nil => simp [Matrix.vecMul_one]
  | cons i l ih =>
    rw [List.reverse_cons, d4WordMatrix_append, d4WordMatrix_cons, d4WordMatrix_nil, mul_one,
      ← Matrix.vecMul_vecMul, ih, vecMul_d4ReflMatrix_eq_smul, d4WordProd_cons, mul_smul]

/-- Right multiplication of `w₀` by `d4WordMatrix l` equals `(d4WordProd l)⁻¹ • w₀`. -/
theorem vecMul_d4WordMatrix_eq_inv_smul (w₀ : Fin 4 → ℤ) (l : List (Fin 4)) :
    Matrix.vecMul w₀ (d4WordMatrix l) = (d4WordProd l)⁻¹ • w₀ := by
  rw [← d4WordProd_reverse, ← vecMul_d4WordMatrix_reverse_eq_smul, List.reverse_reverse]

/-- Each `d4ReflMatrix i` as an element of `Matrix.GeneralLinearGroup (Fin 4) ℤ`. -/
def d4ReflGL (i : Fin 4) : Matrix.GeneralLinearGroup (Fin 4) ℤ where
  val := d4ReflMatrix i
  inv := d4ReflMatrix i
  val_inv := d4ReflMatrix_mul_self i
  inv_val := d4ReflMatrix_mul_self i

@[simp] lemma coe_d4ReflGL (i : Fin 4) :
    (d4ReflGL i : Matrix (Fin 4) (Fin 4) ℤ) = d4ReflMatrix i := by unfold d4ReflGL; rfl
@[simp] lemma d4ReflGL_mul_self (i : Fin 4) : d4ReflGL i * d4ReflGL i = 1 := by
  ext r c; simp [Units.val_mul, d4ReflMatrix_mul_self]

/-- Every element of `d4RootDatum.weylGroup` restricts to a `ℤ`-linear automorphism of the root
lattice `d4RootDatum.rootSpan ℤ`, represented in the simple-root basis `d4Base.toWeightBasisInt`
reindexed by `d4SupportEquiv`. -/
private noncomputable def d4SimpleRootBasisInt :
    Module.Basis (Fin 4) ℤ (d4RootDatum.rootSpan ℤ) :=
  d4Base.toWeightBasisInt.reindex d4SupportEquiv.symm

private lemma d4SimpleRootBasisInt_apply (i : Fin 4) :
    ((d4SimpleRootBasisInt i : d4RootDatum.rootSpan ℤ) : Fin 4 → ℤ) =
      d4RootDatum.root (d4SimpleIndex i) := by
  simp [d4SimpleRootBasisInt, Module.Basis.reindex_apply]

private lemma weylGroup_smul_mem_rootSpan (w : d4RootDatum.weylGroup)
    {v : Fin 4 → ℤ} (hv : v ∈ d4RootDatum.rootSpan ℤ) :
    w • v ∈ d4RootDatum.rootSpan ℤ := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨k, rfl⟩
    rw [d4RootDatum.weylGroup_apply_root w k]; exact (d4RootDatum.rootSpanMem ℤ _).2
  · simp
  · intro x y _ _ hx hy; rw [smul_add]; exact add_mem hx hy
  · intro a x _ hx; rw [smul_comm]; exact Submodule.smul_mem _ a hx

private noncomputable def d4WeylRootSpanHom :
    d4RootDatum.weylGroup →* LinearMap.GeneralLinearGroup ℤ (d4RootDatum.rootSpan ℤ) where
  toFun w := LinearMap.GeneralLinearGroup.ofLinearEquiv
    { toFun x := ⟨w • x.1, weylGroup_smul_mem_rootSpan w x.2⟩
      map_add' x y := Subtype.ext (smul_add w x.1 y.1)
      map_smul' r x := Subtype.ext (smul_comm w r x.1)
      invFun x := ⟨w⁻¹ • x.1, weylGroup_smul_mem_rootSpan w⁻¹ x.2⟩
      left_inv x := Subtype.ext (inv_smul_smul w x.1)
      right_inv x := Subtype.ext (smul_inv_smul w x.1) }
  map_one' := by ext x; simp
  map_mul' w₁ w₂ := by ext x; simp [mul_smul]

/-- The $4 \times 4$ integral matrix representation
`d4WeylToMatrixHom : d4RootDatum.weylGroup →* Matrix.GeneralLinearGroup (Fin 4) ℤ` in the Bourbaki
simple-root basis `{α₁, α₂, α₃, α₄}` (acting on column vectors). -/
noncomputable def d4WeylToMatrixHom :
    d4RootDatum.weylGroup →* Matrix.GeneralLinearGroup (Fin 4) ℤ :=
  (Matrix.GeneralLinearGroup.toLin' d4SimpleRootBasisInt).symm.toMonoidHom.comp d4WeylRootSpanHom

/-- Applying `(d4WeylToMatrixHom w)` to a column of simple-root coordinates computes the
coordinates of `w • ∑ j, c j • α_j`. -/
theorem sum_d4WeylToMatrixHom_mulVec_smul_root (w : d4RootDatum.weylGroup) (c : Fin 4 → ℤ) :
    ∑ k : Fin 4,
        (Matrix.mulVec (d4WeylToMatrixHom w : Matrix (Fin 4) (Fin 4) ℤ) c) k •
          d4RootDatum.root (d4SimpleIndex k) =
      w • ∑ j : Fin 4, c j • d4RootDatum.root (d4SimpleIndex j) := by
  let x : d4RootDatum.rootSpan ℤ := d4SimpleRootBasisInt.equivFun.symm c
  have hx : (x : Fin 4 → ℤ) = ∑ j : Fin 4, c j • d4RootDatum.root (d4SimpleIndex j) := by
    simp [x, Module.Basis.equivFun_symm_apply, d4SimpleRootBasisInt_apply]
  have hlin := Matrix.GeneralLinearGroup.toLin'_apply d4SimpleRootBasisInt
    (d4WeylToMatrixHom w) x
  have hcancel : Matrix.GeneralLinearGroup.toLin' d4SimpleRootBasisInt (d4WeylToMatrixHom w) =
      d4WeylRootSpanHom w :=
    (Matrix.GeneralLinearGroup.toLin' d4SimpleRootBasisInt).apply_symm_apply (d4WeylRootSpanHom w)
  rw [hcancel] at hlin
  have hrepr : ⇑(d4SimpleRootBasisInt.repr x) = c := by
    change d4SimpleRootBasisInt.equivFun (d4SimpleRootBasisInt.equivFun.symm c) = c
    exact d4SimpleRootBasisInt.equivFun.apply_symm_apply c
  have hval := congrArg Subtype.val hlin
  simpa [d4WeylRootSpanHom, hx, hrepr, Fintype.linearCombination_apply,
    d4SimpleRootBasisInt_apply] using hval.symm

/-- `d4WeylToMatrixHom` sends the `i`-th simple reflection `d4SimpleRefl i` to `d4ReflGL i`
(with underlying matrix `d4ReflMatrix i`). -/
@[simp] theorem d4WeylToMatrixHom_simpleRefl (i : Fin 4) :
    d4WeylToMatrixHom (d4SimpleRefl i) = d4ReflGL i := by
  apply Matrix.GeneralLinearGroup.ext; intro r c
  have hcol := sum_d4WeylToMatrixHom_mulVec_smul_root (d4SimpleRefl i) (Pi.single c 1)
  simp only [Matrix.mulVec_single_one, Pi.single_apply, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hcol
  have hrefl : d4SimpleRefl i • d4RootDatum.root (d4SimpleIndex c) =
      ∑ k : Fin 4, d4ReflMatrix i k c • d4RootDatum.root (d4SimpleIndex k) := by
    rw [d4SimpleRefl_smul, d4ReflMatrix_eq_reflMatrix]; funext m; rw [Finset.sum_apply]
    simp only [d4SimpleIndex_def, TauCeti.DynkinType.root_typeDSimpleIndex (n := 4) (by decide),
      ← d4CartanMatrix_def, Pi.smul_apply, smul_eq_mul, Matrix.reflMatrix_apply, sub_mul,
      ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
  rw [hrefl] at hcol
  have hli : LinearIndependent ℤ (fun k : Fin 4 ↦ d4RootDatum.root (d4SimpleIndex k)) := by
    have hb : (fun k : Fin 4 ↦ d4RootDatum.root (d4SimpleIndex k)) =
        fun k : Fin 4 ↦ ((d4SimpleRootBasisInt k : d4RootDatum.rootSpan ℤ) : Fin 4 → ℤ) := by
      ext k m; rw [d4SimpleRootBasisInt_apply]
    rw [hb]
    exact d4SimpleRootBasisInt.linearIndependent.map' (d4RootDatum.rootSpan ℤ).subtype
      (Submodule.ker_subtype _)
  exact Fintype.linearIndependent_iffₛ.mp hli _ _ hcol r

/-- Evaluating `d4WeylToMatrixHom` on a word `l : List (Fin 4)` yields `d4WordMatrix l`. -/
@[simp] theorem coe_d4WeylToMatrixHom_wordProd (l : List (Fin 4)) :
    (d4WeylToMatrixHom (d4WordProd l) : Matrix (Fin 4) (Fin 4) ℤ) = d4WordMatrix l := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [d4WordProd_cons, map_mul, Units.val_mul, d4WeylToMatrixHom_simpleRefl, coe_d4ReflGL, ih,
      d4WordMatrix_cons]

/-- Faithfulness of `d4WeylToMatrixHom`: the $4 \times 4$ integral matrix representation of
`d4RootDatum.weylGroup` is injective. -/
theorem d4WeylToMatrixHom_injective : Function.Injective d4WeylToMatrixHom := by
  rw [injective_iff_map_eq_one]; intro w hw
  apply RootPairing.weylGroup.eq_one_of_forall_smul_root_eq; intro k
  obtain ⟨f, -, -, hf⟩ := d4Base.exists_root_eq_sum_int k
  have hexp : d4RootDatum.root k =
      ∑ j : Fin 4, f (d4SimpleIndex j) • d4RootDatum.root (d4SimpleIndex j) := by
    rw [hf, ← Finset.sum_coe_sort d4Base.support (fun x ↦ f x • d4RootDatum.root x)]
    exact (d4SupportEquiv.sum_comp (fun x : d4Base.support ↦ f x • d4RootDatum.root x)).symm
  rw [hexp, ← sum_d4WeylToMatrixHom_mulVec_smul_root, hw, Units.val_one, Matrix.one_mulVec]

/-- Bourbaki simple-reflection generators of `SignedPerm.typeDSubgroup 4`. -/
def d4SignedPermGen : Fin 4 → SignedPerm 4
  | 0 => SignedPerm.swapGen 0
  | 1 => SignedPerm.swapGen 1
  | 2 => SignedPerm.swapGen 2
  | 3 => SignedPerm.signedRevRange 2 3

lemma d4SignedPermGen_mem_typeDSubgroup (i : Fin 4) :
    d4SignedPermGen i ∈ SignedPerm.typeDSubgroup 4 := by fin_cases i <;> decide

/-- The four Bourbaki simple reflections as elements of `SignedPerm.typeDSubgroup 4`. -/
def d4TypeDGen (i : Fin 4) : SignedPerm.typeDSubgroup 4 :=
  ⟨d4SignedPermGen i, d4SignedPermGen_mem_typeDSubgroup i⟩

@[simp] lemma coe_d4TypeDGen (i : Fin 4) :
    (d4TypeDGen i : SignedPerm 4) = d4SignedPermGen i := by unfold d4TypeDGen; rfl

/-- Signed action of `a : SignedPerm 4` on a classical vector `v : Fin 4 → ℤ`:
`a(e_j) = ± e_{a.perm j}`, so `(a • v)_k = sign(a⁻¹ k) * v(a.perm⁻¹ k)`. -/
def d4SignedPermAct (a : SignedPerm 4) (v : Fin 4 → ℤ) : Fin 4 → ℤ :=
  fun k ↦ (if a.sign (a.perm.symm k) then (-1 : ℤ) else 1) * v (a.perm.symm k)

private lemma d4SignedPermAct_one (v : Fin 4 → ℤ) : d4SignedPermAct 1 v = v := by
  ext k; exact one_mul _

private lemma d4SignedPermAct_mul (a b : SignedPerm 4) (v : Fin 4 → ℤ) :
    d4SignedPermAct (a * b) v = d4SignedPermAct a (d4SignedPermAct b v) := by
  ext k
  let x := b.perm.symm (a.perm.symm k)
  have hsymm : (a * b).perm.symm k = x := rfl
  have hsign : (a * b).sign ((a * b).perm.symm k) = xor (a.sign (a.perm.symm k)) (b.sign x) := by
    rw [hsymm, SignedPerm.mul_sign]
    change xor (a.sign (b.perm (b.perm.symm (a.perm.symm k)))) (b.sign x) = _
    rw [Equiv.apply_symm_apply]
  change (if (a * b).sign ((a * b).perm.symm k) then (-1 : ℤ) else 1) *
      v ((a * b).perm.symm k) =
    (if a.sign (a.perm.symm k) then (-1 : ℤ) else 1) *
      ((if b.sign x then (-1 : ℤ) else 1) * v x)
  rw [hsign, hsymm]
  cases a.sign (a.perm.symm k) <;> cases b.sign x <;> simp

private lemma d4SignedPermAct_dotProduct (a : SignedPerm 4) (u v : Fin 4 → ℤ) :
    d4SignedPermAct a u ⬝ᵥ d4SignedPermAct a v = u ⬝ᵥ v := by
  simp only [dotProduct, d4SignedPermAct]
  have hterm (k : Fin 4) :
      ((if a.sign (a.perm.symm k) = true then (-1 : ℤ) else 1) * u (a.perm.symm k)) *
        ((if a.sign (a.perm.symm k) = true then (-1 : ℤ) else 1) * v (a.perm.symm k)) =
      u (a.perm.symm k) * v (a.perm.symm k) := by split_ifs <;> ring
  simp_rw [hterm]
  exact a.perm.symm.sum_comp (fun j ↦ u j * v j)

private def d4SignedPermTypeDRootHom :
    SignedPerm 4 →* Equiv.Perm (TauCeti.DynkinType.TypeDRoot 4) where
  toFun a :=
    { toFun x := ⟨d4SignedPermAct a x.1, by rw [d4SignedPermAct_dotProduct, x.2]⟩
      invFun x := ⟨d4SignedPermAct a⁻¹ x.1, by rw [d4SignedPermAct_dotProduct, x.2]⟩
      left_inv x := Subtype.ext (by
        dsimp only; rw [← d4SignedPermAct_mul, inv_mul_cancel, d4SignedPermAct_one])
      right_inv x := Subtype.ext (by
        dsimp only; rw [← d4SignedPermAct_mul, mul_inv_cancel, d4SignedPermAct_one]) }
  map_one' := Equiv.ext fun x ↦ Subtype.ext (d4SignedPermAct_one x.1)
  map_mul' a b := Equiv.ext fun x ↦ Subtype.ext (d4SignedPermAct_mul a b x.1)

/-- Action of `SignedPerm 4` on `TauCeti.DynkinType.TypeDRoot 4`, transported to `Equiv.Perm
(Fin 24)` via `typeDRootEquiv 4`. -/
noncomputable def d4SignedPermToRootPermHom : SignedPerm 4 →* Equiv.Perm (Fin 24) :=
  (TauCeti.DynkinType.typeDRootEquiv 4 (by decide)).symm.permCongrHom.toMonoidHom.comp
    d4SignedPermTypeDRootHom

private lemma typeDRootEquiv_d4SignedPermToRootPermHom (a : SignedPerm 4) (k : Fin 24) :
    (TauCeti.DynkinType.typeDRootEquiv 4 (by decide) (d4SignedPermToRootPermHom a k)).1 =
      d4SignedPermAct a (TauCeti.DynkinType.typeDRootEquiv 4 (by decide) k).1 := by
  simp [d4SignedPermToRootPermHom, d4SignedPermTypeDRootHom]

private lemma d4SignedPermToRootPermHom_injective :
    Function.Injective d4SignedPermToRootPermHom := by
  rw [injective_iff_map_eq_one]
  intro a ha
  have hact (x : TauCeti.DynkinType.TypeDRoot 4) : d4SignedPermAct a x.1 = x.1 := by
    let k := (TauCeti.DynkinType.typeDRootEquiv 4 (by decide)).symm x
    have hk : d4SignedPermToRootPermHom a k = k := by rw [ha]; rfl
    have hk' := congrArg (fun m ↦ (TauCeti.DynkinType.typeDRootEquiv 4 (by decide) m).1) hk
    rw [typeDRootEquiv_d4SignedPermToRootPermHom] at hk'
    simpa [k] using hk'
  have he (i : Fin 4) : d4SignedPermAct a (Pi.single i (2 : ℤ)) = Pi.single i (2 : ℤ) := by
    let j : Fin 4 := if i = 0 then 1 else 0
    let r₁ : TauCeti.DynkinType.TypeDRoot 4 :=
      ⟨Pi.single i 1 + Pi.single j 1, by
        fin_cases i <;> simp [j, dotProduct, Fin.sum_univ_four, Pi.single_apply]⟩
    let r₂ : TauCeti.DynkinType.TypeDRoot 4 :=
      ⟨Pi.single i 1 - Pi.single j 1, by
        fin_cases i <;> simp [j, dotProduct, Fin.sum_univ_four, Pi.single_apply]⟩
    have h1 := hact r₁; have h2 := hact r₂; ext k
    have hk1 := congrFun h1 k; have hk2 := congrFun h2 k
    have hadd : d4SignedPermAct a r₁.1 k + d4SignedPermAct a r₂.1 k =
        d4SignedPermAct a (Pi.single i (2 : ℤ)) k := by
      simp only [d4SignedPermAct, r₁, r₂, Pi.add_apply, Pi.sub_apply, Pi.single_apply]
      split_ifs <;> ring
    have hrhs : r₁.1 k + r₂.1 k = (Pi.single i (2 : ℤ) : Fin 4 → ℤ) k := by
      simp only [r₁, r₂, Pi.add_apply, Pi.sub_apply, Pi.single_apply]; split_ifs <;> ring
    linarith
  apply SignedPerm.eq_one_of_forall_signedVal
  intro i
  have hi := congrFun (he i) (a.perm i)
  simp only [d4SignedPermAct, Equiv.symm_apply_apply, Pi.single_apply] at hi
  have hperm : a.perm i = i := by
    by_contra hne; rw [ite_eq_right hne] at hi; split_ifs at hi <;> omega
  have hsymm : a.perm.symm i = i := by
    have h := congrArg a.perm.symm hperm; rw [Equiv.symm_apply_apply] at h; exact h.symm
  have hi' := congrFun (he i) i
  simp only [d4SignedPermAct, hsymm, Pi.single_apply, ↓reduceIte] at hi'
  have hsign : a.sign i = false := by
    cases hs : a.sign i <;> [rfl; (rw [hs] at hi'; norm_num at hi')]
  simp [SignedPerm.signedVal_def, hperm, hsign]

/-- Each Bourbaki generator `d4SignedPermGen i` acts on classical vectors as the Euclidean root
reflection across `typeDSimpleRoot 4 i`. -/
private lemma d4SignedPermAct_gen_eq_reflection (i : Fin 4) (v : Fin 4 → ℤ) :
    d4SignedPermAct (d4SignedPermGen i) v =
      v - (v ⬝ᵥ TauCeti.DynkinType.typeDSimpleRoot 4 (by decide) i) •
        TauCeti.DynkinType.typeDSimpleRoot 4 (by decide) i := by
  fin_cases i
  · change d4SignedPermAct (d4SignedPermGen 0) v =
      v - (v ⬝ᵥ TauCeti.DynkinType.typeDSimpleRoot 4 (by decide) 0) •
        TauCeti.DynkinType.typeDSimpleRoot 4 (by decide) 0
    rw [typeDSimpleRoot_four_zero]; ext k
    simp only [d4SignedPermAct, d4SignedPermGen, SignedPerm.swapGen_perm,
      SignedPerm.swapGen_sign, dotProduct, Fin.sum_univ_four, Pi.sub_apply, Pi.smul_apply,
      Pi.single_apply, smul_eq_mul]
    fin_cases k <;>
      (change (if false = true then (-1 : ℤ) else 1) * v ((Equiv.swap (0 : Fin 4) 1).symm _) = _;
       simp [Equiv.swap_apply_def])
  · change d4SignedPermAct (d4SignedPermGen 1) v =
      v - (v ⬝ᵥ TauCeti.DynkinType.typeDSimpleRoot 4 (by decide) 1) •
        TauCeti.DynkinType.typeDSimpleRoot 4 (by decide) 1
    rw [typeDSimpleRoot_four_one]; ext k
    simp only [d4SignedPermAct, d4SignedPermGen, SignedPerm.swapGen_perm,
      SignedPerm.swapGen_sign, dotProduct, Fin.sum_univ_four, Pi.sub_apply, Pi.smul_apply,
      Pi.single_apply, smul_eq_mul]
    fin_cases k <;>
      (change (if false = true then (-1 : ℤ) else 1) * v ((Equiv.swap (1 : Fin 4) 2).symm _) = _;
       simp [Equiv.swap_apply_def])
  · change d4SignedPermAct (d4SignedPermGen 2) v =
      v - (v ⬝ᵥ TauCeti.DynkinType.typeDSimpleRoot 4 (by decide) 2) •
        TauCeti.DynkinType.typeDSimpleRoot 4 (by decide) 2
    rw [typeDSimpleRoot_four_two]; ext k
    simp only [d4SignedPermAct, d4SignedPermGen, SignedPerm.swapGen_perm,
      SignedPerm.swapGen_sign, dotProduct, Fin.sum_univ_four, Pi.sub_apply, Pi.smul_apply,
      Pi.single_apply, smul_eq_mul]
    fin_cases k <;>
      (change (if false = true then (-1 : ℤ) else 1) * v ((Equiv.swap (2 : Fin 4) 3).symm _) = _;
       simp [Equiv.swap_apply_def])
  · change d4SignedPermAct (d4SignedPermGen 3) v =
      v - (v ⬝ᵥ TauCeti.DynkinType.typeDSimpleRoot 4 (by decide) 3) •
        TauCeti.DynkinType.typeDSimpleRoot 4 (by decide) 3
    rw [typeDSimpleRoot_four_three]; ext k
    simp only [d4SignedPermAct, d4SignedPermGen, SignedPerm.signedRevRange_perm,
      SignedPerm.signedRevRange_sign, SignedPerm.revRangePerm_symm, dotProduct,
      Fin.sum_univ_four, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    have hr0 : SignedPerm.revRangePerm (2 : Fin 4) 3 0 = 0 := by decide
    have hr1 : SignedPerm.revRangePerm (2 : Fin 4) 3 1 = 1 := by decide
    have hr2 : SignedPerm.revRangePerm (2 : Fin 4) 3 2 = 3 := by decide
    have hr3 : SignedPerm.revRangePerm (2 : Fin 4) 3 3 = 2 := by decide
    fin_cases k
    · change (if decide ((2 : Fin 4) ≤ SignedPerm.revRangePerm 2 3 0 ∧
          SignedPerm.revRangePerm 2 3 0 ≤ 3) = true then (-1 : ℤ) else 1) *
        v (SignedPerm.revRangePerm 2 3 0) = _; rw [hr0]; norm_num
    · change (if decide ((2 : Fin 4) ≤ SignedPerm.revRangePerm 2 3 1 ∧
          SignedPerm.revRangePerm 2 3 1 ≤ 3) = true then (-1 : ℤ) else 1) *
        v (SignedPerm.revRangePerm 2 3 1) = _; rw [hr1]; norm_num
    · change (if decide ((2 : Fin 4) ≤ SignedPerm.revRangePerm 2 3 2 ∧
          SignedPerm.revRangePerm 2 3 2 ≤ 3) = true then (-1 : ℤ) else 1) *
        v (SignedPerm.revRangePerm 2 3 2) = _; rw [hr2]; norm_num
    · change (if decide ((2 : Fin 4) ≤ SignedPerm.revRangePerm 2 3 3 ∧
          SignedPerm.revRangePerm 2 3 3 ≤ 3) = true then (-1 : ℤ) else 1) *
        v (SignedPerm.revRangePerm 2 3 3) = _; rw [hr3]; norm_num

private lemma d4SignedPermToRootPermHom_gen (i : Fin 4) :
    d4SignedPermToRootPermHom (d4SignedPermGen i) =
      d4RootDatum.weylGroupToPerm (d4SimpleRefl i) := by
  apply Equiv.ext; intro k; rw [d4SimpleRefl_def, RootPairing.weylGroupToPerm_ofIdx_apply]
  apply d4RootDatum.root.injective; ext j
  rw [TauCeti.DynkinType.root_typeDSimplyConnectedRootDatum,
    ← d4RootDatum.reflectionPerm_root, d4SimpleIndex_def,
    TauCeti.DynkinType.root_typeDSimpleIndex (by decide),
    TauCeti.DynkinType.coroot_typeDSimpleIndex (by decide),
    TauCeti.DynkinType.toLinearMap_typeDSimplyConnectedRootDatum,
    dotProduct_single, mul_one, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    TauCeti.DynkinType.root_typeDSimplyConnectedRootDatum,
    TauCeti.DynkinType.root_typeDSimplyConnectedRootDatum,
    ← TauCeti.DynkinType.typeDSimpleRoot_dotProduct_typeDSimpleRoot (by decide) i j,
    typeDRootEquiv_d4SignedPermToRootPermHom, d4SignedPermAct_gen_eq_reflection,
    sub_dotProduct, smul_dotProduct, smul_eq_mul]

private lemma typeDSubgroup_four_le_closure_gens :
    SignedPerm.typeDSubgroup 4 ≤ Subgroup.closure (range d4SignedPermGen) := by
  let H := Subgroup.closure (range d4SignedPermGen)
  have hmem (i : Fin 4) : d4SignedPermGen i ∈ H := Subgroup.subset_closure ⟨i, rfl⟩
  have hs0 : SignedPerm.swapGen (n := 4) 0 ∈ H := hmem 0
  have hs1 : SignedPerm.swapGen (n := 4) 1 ∈ H := hmem 1
  have hs2 : SignedPerm.swapGen (n := 4) 2 ∈ H := hmem 2
  have hs3 : SignedPerm.signedRevRange (n := 4) 2 3 ∈ H := hmem 3
  have hf23 : SignedPerm.flipGen (2 : Fin 4) * SignedPerm.flipGen 3 ∈ H := by
    rw [show SignedPerm.flipGen (2 : Fin 4) * SignedPerm.flipGen 3 =
      SignedPerm.swapGen 2 * SignedPerm.signedRevRange 2 3 by decide]; exact H.mul_mem hs2 hs3
  have hf13 : SignedPerm.flipGen (1 : Fin 4) * SignedPerm.flipGen 3 ∈ H := by
    rw [show SignedPerm.flipGen (1 : Fin 4) * SignedPerm.flipGen 3 =
      SignedPerm.swapGen 1 * (SignedPerm.flipGen 2 * SignedPerm.flipGen 3) *
        SignedPerm.swapGen 1 by decide]; exact H.mul_mem (H.mul_mem hs1 hf23) hs1
  have hf03 : SignedPerm.flipGen (0 : Fin 4) * SignedPerm.flipGen 3 ∈ H := by
    rw [show SignedPerm.flipGen (0 : Fin 4) * SignedPerm.flipGen 3 =
      SignedPerm.swapGen 0 * (SignedPerm.flipGen 1 * SignedPerm.flipGen 3) *
        SignedPerm.swapGen 0 by decide]; exact H.mul_mem (H.mul_mem hs0 hf13) hs0
  have hswap (a b : Fin 4) (hab : a ≠ b) : SignedPerm.permEmbedHom 4 (Equiv.swap a b) ∈ H := by
    have h02 : SignedPerm.permEmbedHom 4 (Equiv.swap 0 2) ∈ H := by
      rw [show SignedPerm.permEmbedHom 4 (Equiv.swap 0 2) =
        SignedPerm.swapGen 0 * SignedPerm.swapGen 1 * SignedPerm.swapGen 0 by decide]
      exact H.mul_mem (H.mul_mem hs0 hs1) hs0
    have h13 : SignedPerm.permEmbedHom 4 (Equiv.swap 1 3) ∈ H := by
      rw [show SignedPerm.permEmbedHom 4 (Equiv.swap 1 3) =
        SignedPerm.swapGen 1 * SignedPerm.swapGen 2 * SignedPerm.swapGen 1 by decide]
      exact H.mul_mem (H.mul_mem hs1 hs2) hs1
    have h03 : SignedPerm.permEmbedHom 4 (Equiv.swap 0 3) ∈ H := by
      rw [show SignedPerm.permEmbedHom 4 (Equiv.swap 0 3) =
        SignedPerm.swapGen 2 * (SignedPerm.swapGen 0 * SignedPerm.swapGen 1 *
          SignedPerm.swapGen 0) * SignedPerm.swapGen 2 by decide]
      exact H.mul_mem (H.mul_mem hs2 (H.mul_mem (H.mul_mem hs0 hs1) hs0)) hs2
    rcases a with ⟨va, ha⟩; rcases b with ⟨vb, hb⟩
    interval_cases va <;> interval_cases vb
    all_goals try exact (hab rfl).elim
    · exact hs0
    · exact h02
    · exact h03
    · rw [Equiv.swap_comm]; exact hs0
    · exact hs1
    · exact h13
    · rw [Equiv.swap_comm]; exact h02
    · rw [Equiv.swap_comm]; exact hs1
    · exact hs2
    · rw [Equiv.swap_comm]; exact h03
    · rw [Equiv.swap_comm]; exact h13
    · rw [Equiv.swap_comm]; exact hs2
  have hperm (σ : Equiv.Perm (Fin 4)) : SignedPerm.permEmbedHom 4 σ ∈ H := by
    induction σ using Equiv.Perm.swap_induction_on with
    | one => rw [map_one]; exact H.one_mem
    | swap_mul σ a b hab ih => rw [map_mul]; exact H.mul_mem (hswap a b hab) ih
  have hsigns (b0 b1 b2 b3 : Bool)
      (hm : (⟨1, fun k : Fin 4 ↦ match k with | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3⟩ :
        SignedPerm 4) ∈ SignedPerm.typeDSubgroup 4) :
      (⟨1, fun k : Fin 4 ↦ match k with | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3⟩ :
        SignedPerm 4) ∈ H := by
    have heq : (⟨1, fun k : Fin 4 ↦ match k with | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3⟩ :
        SignedPerm 4) =
        ((if b0 then SignedPerm.flipGen (0 : Fin 4) * SignedPerm.flipGen 3 else 1) *
          (if b1 then SignedPerm.flipGen 1 * SignedPerm.flipGen 3 else 1)) *
          (if b2 then SignedPerm.flipGen 2 * SignedPerm.flipGen 3 else 1) := by
      revert hm; cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide
    rw [heq]; refine H.mul_mem (H.mul_mem ?_ ?_) ?_
    · split_ifs <;> [exact hf03; exact H.one_mem]
    · split_ifs <;> [exact hf13; exact H.one_mem]
    · split_ifs <;> [exact hf23; exact H.one_mem]
  intro a ha
  let s : SignedPerm 4 := (SignedPerm.permEmbedHom 4 a.perm)⁻¹ * a
  rw [show a = SignedPerm.permEmbedHom 4 a.perm * s by simp [s]]
  refine H.mul_mem (hperm a.perm) ?_
  have hs_mem : s ∈ SignedPerm.typeDSubgroup 4 :=
    (SignedPerm.typeDSubgroup 4).mul_mem
      ((SignedPerm.typeDSubgroup 4).inv_mem (SignedPerm.permEmbedHom_mem_typeDSubgroup a.perm)) ha
  have hs_eta : s = ⟨1, fun k ↦ match k with
      | 0 => s.sign 0 | 1 => s.sign 1 | 2 => s.sign 2 | 3 => s.sign 3⟩ :=
    SignedPerm.ext (by simp [s]) (funext fun k ↦ by fin_cases k <;> rfl)
  rw [hs_eta] at hs_mem ⊢; exact hsigns (s.sign 0) (s.sign 1) (s.sign 2) (s.sign 3) hs_mem

private lemma closure_d4SignedPermGen_eq_typeDSubgroup :
    Subgroup.closure (range d4SignedPermGen) = SignedPerm.typeDSubgroup 4 := by
  apply le_antisymm
  · rw [Subgroup.closure_le]; rintro _ ⟨i, rfl⟩; exact d4SignedPermGen_mem_typeDSubgroup i
  · exact typeDSubgroup_four_le_closure_gens

private lemma weylGroupToPerm_d4_injective :
    Function.Injective d4RootDatum.weylGroupToPerm :=
  (RootPairing.Equiv.indexHom_injective_of_corootSpan_eq_top d4RootDatum
    (TauCeti.DynkinType.corootSpan_typeDSimplyConnectedRootDatum_eq_top 4 (by decide))).comp
    Subtype.val_injective

private lemma range_weylGroupToPerm_d4_eq :
    d4RootDatum.weylGroupToPerm.range =
      (d4SignedPermToRootPermHom.domRestrict (SignedPerm.typeDSubgroup 4)).range := by
  let _ : d4RootDatum.IsReduced :=
    TauCeti.DynkinType.isReduced_typeDSimplyConnectedRootDatum 4 (by decide)
  have hweyl : d4RootDatum.weylGroupToPerm.range =
      Subgroup.closure (range fun i : Fin 4 ↦ d4RootDatum.weylGroupToPerm (d4SimpleRefl i)) := by
    rw [← Subgroup.map_top, TauCeti.weylGroup_eq_closure_simple d4RootDatum d4Base,
      MonoidHom.map_closure]
    congr 1; ext p; constructor
    · rintro ⟨_, ⟨⟨k, hk⟩, rfl⟩, rfl⟩
      let i : Fin 4 := d4SupportEquiv.symm ⟨k, hk⟩
      have hi : d4SimpleIndex i = k := by
        rw [← coe_d4SupportEquiv i, d4SupportEquiv.apply_symm_apply ⟨k, hk⟩]
      refine ⟨i, ?_⟩
      change d4RootDatum.weylGroupToPerm (d4SimpleRefl i) =
        d4RootDatum.weylGroupToPerm (RootPairing.weylGroup.ofIdx d4RootDatum k)
      rw [d4SimpleRefl_def, hi]
    · rintro ⟨i, rfl⟩; exact ⟨d4SimpleRefl i, ⟨d4SupportEquiv i, rfl⟩, rfl⟩
  have htypeD : (d4SignedPermToRootPermHom.domRestrict (SignedPerm.typeDSubgroup 4)).range =
      Subgroup.closure (range fun i : Fin 4 ↦ d4SignedPermToRootPermHom (d4SignedPermGen i)) := by
    rw [MonoidHom.domRestrict_range, ← closure_d4SignedPermGen_eq_typeDSubgroup,
      MonoidHom.map_closure, ← range_comp']
  rw [hweyl, htypeD]; simp_rw [d4SignedPermToRootPermHom_gen]

private lemma d4SignedPermDomRestrict_injective :
    Function.Injective (d4SignedPermToRootPermHom.domRestrict (SignedPerm.typeDSubgroup 4)) :=
  fun _ _ hxy ↦ Subtype.ext (d4SignedPermToRootPermHom_injective hxy)

/-- Explicit group isomorphism `d4RootDatum.weylGroup ≃* SignedPerm.typeDSubgroup 4` sending the
four Bourbaki simple reflections `d4SimpleRefl 0..3` to `d4TypeDGen 0..3`. -/
noncomputable def d4WeylEquivTypeD : d4RootDatum.weylGroup ≃* SignedPerm.typeDSubgroup 4 :=
  (MonoidHom.ofInjective weylGroupToPerm_d4_injective).trans <|
    (MulEquiv.subgroupCongr range_weylGroupToPerm_d4_eq).trans
      (MonoidHom.ofInjective d4SignedPermDomRestrict_injective).symm

/-- Intertwining property of `d4WeylEquivTypeD` on root-index permutations. -/
theorem d4SignedPermToRootPerm_d4WeylEquivTypeD (w : d4RootDatum.weylGroup) :
    d4SignedPermToRootPermHom (d4WeylEquivTypeD w : SignedPerm 4) =
      d4RootDatum.weylGroupToPerm w := by
  change (d4SignedPermToRootPermHom.domRestrict (SignedPerm.typeDSubgroup 4))
    (d4WeylEquivTypeD w) = d4RootDatum.weylGroupToPerm w
  rw [d4WeylEquivTypeD, MulEquiv.trans_apply, MulEquiv.trans_apply,
    MonoidHom.apply_ofInjective_symm, MulEquiv.subgroupCongr_apply, MonoidHom.ofInjective_apply]

/-- `d4WeylEquivTypeD` maps `d4SimpleRefl i` to `d4TypeDGen i`. -/
@[simp] theorem d4WeylEquivTypeD_simpleRefl (i : Fin 4) :
    d4WeylEquivTypeD (d4SimpleRefl i) = d4TypeDGen i :=
  Subtype.ext <| d4SignedPermToRootPermHom_injective <| by
    rw [d4SignedPermToRootPerm_d4WeylEquivTypeD, coe_d4TypeDGen, d4SignedPermToRootPermHom_gen]

/-- Finite type instance on `d4RootDatum.weylGroup` induced by `d4WeylEquivTypeD`. -/
noncomputable scoped instance instFintypeD4WeylGroup : Fintype d4RootDatum.weylGroup :=
  Fintype.ofEquiv (SignedPerm.typeDSubgroup 4) d4WeylEquivTypeD.symm.toEquiv

/-- The Weyl group $W(D_4)$ has order $2^3 \cdot 4! = 192$ (`Nat.card`). -/
theorem natCard_d4WeylGroup : Nat.card d4RootDatum.weylGroup = 192 := by
  rw [Nat.card_congr d4WeylEquivTypeD.toEquiv, SignedPerm.natCard_typeDSubgroup (by decide)]; decide
/-- The Weyl group $W(D_4)$ has cardinality $192$ (`Fintype.card`). -/
theorem card_d4WeylGroup : Fintype.card d4RootDatum.weylGroup = 192 := by
  rw [← Nat.card_eq_fintype_card, natCard_d4WeylGroup]
/-- The hyperoctahedral Weyl group $W(B_7)$ (`SignedPerm 7`) has order $2^7 \cdot 7! = 645120$. -/
theorem card_signedPerm_b7 : Fintype.card (SignedPerm 7) = 645120 := by
  rw [SignedPerm.card_eq]; decide
/-- The hyperoctahedral Weyl group $W(B_8)$ (`SignedPerm 8`) has order
$2^8 \cdot 8! = 10321920$. -/
theorem card_signedPerm_b8 : Fintype.card (SignedPerm 8) = 10321920 := by
  rw [SignedPerm.card_eq]; decide
/-- The even-signed Weyl group $W(D_8)$ (`SignedPerm.typeDSubgroup 8`) has order
$2^7 \cdot 8! = 5160960$. -/
theorem natCard_typeDSubgroup_d8 : Nat.card (SignedPerm.typeDSubgroup 8) = 5160960 := by
  rw [SignedPerm.natCard_typeDSubgroup (by decide)]; decide
/-- Formal erratum witness for the printed $D_8$ order $5169960$:
$|W(D_8)| = 5160960 \ne 5169960$. -/
theorem natCard_typeDSubgroup_d8_ne_printed :
    Nat.card (SignedPerm.typeDSubgroup 8) ≠ 5169960 := by
  rw [natCard_typeDSubgroup_d8]; decide

/-! ## Section 3: Concrete $D_4$ Repetition Example and Snow's Tie-Breaking Condition -/

/-- Starting regular dominant weight $\lambda_0 = (1, 1, 1, 1)$ on `d4RootDatum`. -/
def d4RepetitionLambda0 : Fin 4 → ℤ := fun _ ↦ 1
/-- Level-$2$ weight $\lambda_1 = s_2 s_3(\lambda_0) = (3, -2, 1, 3)$ ($0$-based `[1, 2]`). -/
def d4RepetitionLambda1 : Fin 4 → ℤ := fun i ↦ match i with | 0 => 3 | 1 => -2 | 2 => 1 | 3 => 3
/-- Level-$2$ weight $\lambda_2 = s_3 s_2(\lambda_0) = (2, 1, -2, 2)$ ($0$-based `[2, 1]`). -/
def d4RepetitionLambda2 : Fin 4 → ℤ := fun i ↦ match i with | 0 => 2 | 1 => 1 | 2 => -2 | 3 => 2
/-- Common level-$3$ weight $\xi = s_3(\lambda_1) = s_2(\lambda_2) = (3, -1, -1, 3)$. -/
def d4RepetitionXi : Fin 4 → ℤ := fun i ↦ match i with | 0 => 3 | 1 => -1 | 2 => -1 | 3 => 3

private lemma d4WordProd_smul_eq_vecMul (l : List (Fin 4)) (v : Fin 4 → ℤ) :
    d4WordProd l • v = Matrix.vecMul v (d4WordMatrix l.reverse) :=
  (vecMul_d4WordMatrix_reverse_eq_smul v l).symm

/-- For $w_1 = s_2 s_3$ (`[1, 2]`), $w_1(\lambda_0) = \lambda_1 = (3, -2, 1, 3)$. -/
theorem d4_repetition_w1_lambda0 :
    d4WordProd [1, 2] • d4RepetitionLambda0 = d4RepetitionLambda1 := by
  rw [d4WordProd_smul_eq_vecMul]; ext j; fin_cases j <;> decide
/-- For $w_2 = s_3 s_2$ (`[2, 1]`), $w_2(\lambda_0) = \lambda_2 = (2, 1, -2, 2)$. -/
theorem d4_repetition_w2_lambda0 :
    d4WordProd [2, 1] • d4RepetitionLambda0 = d4RepetitionLambda2 := by
  rw [d4WordProd_smul_eq_vecMul]; ext j; fin_cases j <;> decide
/-- Applying $s_3$ (`d4SimpleRefl 2`) to $\lambda_1$ produces $\xi = (3, -1, -1, 3)$. -/
theorem d4_repetition_s3_lambda1 : d4SimpleRefl 2 • d4RepetitionLambda1 = d4RepetitionXi := by
  rw [← vecMul_d4ReflMatrix_eq_smul]; ext j; fin_cases j <;> decide
/-- Applying $s_2$ (`d4SimpleRefl 1`) to $\lambda_2$ produces $\xi = (3, -1, -1, 3)$. -/
theorem d4_repetition_s2_lambda2 : d4SimpleRefl 1 • d4RepetitionLambda2 = d4RepetitionXi := by
  rw [← vecMul_d4ReflMatrix_eq_smul]; ext j; fin_cases j <;> decide

/-- Braid relation $s_3 s_2 s_3 = s_2 s_3 s_2$ in `d4RootDatum.weylGroup`. -/
theorem d4_braid_s3_s2_s3 : d4WordProd [2, 1, 2] = d4WordProd [1, 2, 1] := by
  apply d4WeylToMatrixHom_injective; apply Matrix.GeneralLinearGroup.ext; intro r c
  rw [coe_d4WeylToMatrixHom_wordProd, coe_d4WeylToMatrixHom_wordProd]
  fin_cases r <;> fin_cases c <;> decide

/-- Snow's tie-breaking rule on $\xi = (3, -1, -1, 3)$ accepts $s_3$ (`k = 2`). -/
theorem d4_snow_tiebreak_accept_s3 :
    d4RepetitionXi 2 < 0 ∧ ∀ j : Fin 4, (2 : Fin 4) < j → 0 ≤ d4RepetitionXi j := by
  refine ⟨by decide, fun j hj ↦ ?_⟩; fin_cases j <;> simp_all [d4RepetitionXi]
/-- Snow's tie-breaking rule on $\xi = (3, -1, -1, 3)$ rejects $s_2$ (`k = 1`). -/
theorem d4_snow_tiebreak_reject_s2 :
    ¬ ∀ j : Fin 4, (1 : Fin 4) < j → 0 ≤ d4RepetitionXi j := by
  intro h; have h2 := h 2 (by decide); revert h2; decide

/-! ## Section 4: Carter Diagram Factorizations of $D_4(a_1)$ and $4A_1$ -/

/-- Orthogonal Euclidean reflection across $\gamma \in \mathbb{Q}^4$ ($\gamma \cdot \gamma = 2$):
$s_\gamma(v) = v - (v \cdot \gamma)\gamma$. -/
def euclidRootRefl (γ : Fin 4 → ℚ) : (Fin 4 → ℚ) →ₗ[ℚ] (Fin 4 → ℚ) where
  toFun v := v - (v ⬝ᵥ γ) • γ
  map_add' u v := by
    ext k; simp only [add_dotProduct, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  map_smul' r v := by
    ext k
    simp only [smul_dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

@[simp] lemma euclidRootRefl_apply (γ v : Fin 4 → ℚ) :
    euclidRootRefl γ v = v - (v ⬝ᵥ γ) • γ := by unfold euclidRootRefl; rfl

/-- When $\gamma \cdot \gamma = 2$, `euclidRootRefl γ` is an involution. -/
theorem euclidRootRefl_comp_self {γ : Fin 4 → ℚ} (hγ : γ ⬝ᵥ γ = 2) :
    (euclidRootRefl γ).comp (euclidRootRefl γ) = LinearMap.id := by
  ext v k; simp only [LinearMap.comp_apply, LinearMap.id_apply, euclidRootRefl_apply,
    sub_dotProduct, smul_dotProduct, hγ, smul_eq_mul, Pi.sub_apply, Pi.smul_apply]; ring

/-- Non-orthogonal simply-laced reflection conjugation identity in $\mathbb{Q}^4$:
if $\alpha \cdot \alpha = 2$, $\beta \cdot \beta = 2$, and $\alpha \cdot \beta = -1$, then
$s_\alpha \circ s_\beta \circ s_\alpha = s_{\alpha + \beta}$. -/
theorem euclidRootRefl_conj_eq_add {α β : Fin 4 → ℚ}
    (hα : α ⬝ᵥ α = 2) (hβ : β ⬝ᵥ β = 2) (hαβ : α ⬝ᵥ β = -1) :
    (euclidRootRefl α).comp ((euclidRootRefl β).comp (euclidRootRefl α)) =
      euclidRootRefl (α + β) := by
  have hβα : β ⬝ᵥ α = -1 := by rw [dotProduct_comm, hαβ]
  have _ : (α + β) ⬝ᵥ (α + β) = 2 := by
    rw [add_dotProduct, dotProduct_add, dotProduct_add, hα, hβ, hαβ, hβα]; norm_num
  ext v k; simp only [LinearMap.comp_apply, euclidRootRefl_apply, sub_dotProduct, dotProduct_add,
    smul_dotProduct, hα, hαβ, hβα, smul_eq_mul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply]; ring

/-- First consequence for non-orthogonal roots ($\alpha \cdot \beta = -1$):
$s_\alpha \circ s_\beta = s_{\alpha + \beta} \circ s_\alpha$. -/
theorem euclidRootRefl_mul_eq_add_mul {α β : Fin 4 → ℚ}
    (hα : α ⬝ᵥ α = 2) (hβ : β ⬝ᵥ β = 2) (hαβ : α ⬝ᵥ β = -1) :
    (euclidRootRefl α).comp (euclidRootRefl β) =
      (euclidRootRefl (α + β)).comp (euclidRootRefl α) := by
  rw [← euclidRootRefl_conj_eq_add hα hβ hαβ, LinearMap.comp_assoc, LinearMap.comp_assoc,
    euclidRootRefl_comp_self hα, LinearMap.comp_id]

/-- Symmetric consequence for non-orthogonal roots ($\alpha \cdot \beta = -1$):
$s_\alpha \circ s_\beta = s_\beta \circ s_{\alpha + \beta}$. -/
theorem euclidRootRefl_mul_eq_mul_add {α β : Fin 4 → ℚ}
    (hα : α ⬝ᵥ α = 2) (hβ : β ⬝ᵥ β = 2) (hαβ : α ⬝ᵥ β = -1) :
    (euclidRootRefl α).comp (euclidRootRefl β) =
      (euclidRootRefl β).comp (euclidRootRefl (α + β)) := by
  have hβα : β ⬝ᵥ α = -1 := by rw [dotProduct_comm, hαβ]
  have hconj := euclidRootRefl_conj_eq_add hβ hα hβα; rw [add_comm] at hconj
  rw [← hconj, ← LinearMap.comp_assoc, euclidRootRefl_comp_self hβ, LinearMap.id_comp]

/-- Order-$3$ relation $(s_\alpha \circ s_\beta)^3 = \mathrm{id}$ for non-orthogonal roots
($\alpha \cdot \beta = -1$). -/
theorem euclidRootRefl_mul_pow_three {α β : Fin 4 → ℚ}
    (hα : α ⬝ᵥ α = 2) (hβ : β ⬝ᵥ β = 2) (hαβ : α ⬝ᵥ β = -1) :
    ((euclidRootRefl α).comp (euclidRootRefl β)) ^ 3 = 1 := by
  have hbraid : (euclidRootRefl α).comp ((euclidRootRefl β).comp (euclidRootRefl α)) =
      (euclidRootRefl β).comp ((euclidRootRefl α).comp (euclidRootRefl β)) := by
    have hβα : β ⬝ᵥ α = -1 := by rw [dotProduct_comm, hαβ]
    rw [euclidRootRefl_conj_eq_add hα hβ hαβ, euclidRootRefl_conj_eq_add hβ hα hβα, add_comm]
  change ((euclidRootRefl α).comp (euclidRootRefl β)).comp
    (((euclidRootRefl α).comp (euclidRootRefl β)).comp
      ((euclidRootRefl α).comp (euclidRootRefl β))) = LinearMap.id
  calc ((euclidRootRefl α).comp (euclidRootRefl β)).comp
        (((euclidRootRefl α).comp (euclidRootRefl β)).comp
          ((euclidRootRefl α).comp (euclidRootRefl β)))
      = (euclidRootRefl α).comp ((euclidRootRefl β).comp
          (((euclidRootRefl α).comp ((euclidRootRefl β).comp (euclidRootRefl α))).comp
            (euclidRootRefl β))) := by simp only [LinearMap.comp_assoc]
    _ = (euclidRootRefl α).comp (((euclidRootRefl β).comp (euclidRootRefl β)).comp
          ((euclidRootRefl α).comp ((euclidRootRefl β).comp (euclidRootRefl β)))) := by
          rw [hbraid]; simp only [LinearMap.comp_assoc]
    _ = LinearMap.id := by
          rw [euclidRootRefl_comp_self hβ, LinearMap.id_comp, LinearMap.comp_id,
            euclidRootRefl_comp_self hα]

/-- General root-reflection conjugation identity inside `d4RootDatum.weylGroup`. -/
theorem d4RootRefl_conj_eq_add {i j k : Fin 24} (hp : d4RootDatum.pairing j i = -1)
    (hk : d4RootDatum.root k = d4RootDatum.root i + d4RootDatum.root j) :
    RootPairing.weylGroup.ofIdx d4RootDatum i * RootPairing.weylGroup.ofIdx d4RootDatum j *
        RootPairing.weylGroup.ofIdx d4RootDatum i =
      RootPairing.weylGroup.ofIdx d4RootDatum k := by
  have hperm : d4RootDatum.reflectionPerm i j = k := by
    apply d4RootDatum.root.injective; rw [← d4RootDatum.reflectionPerm_root]
    change d4RootDatum.root j - d4RootDatum.pairing j i • d4RootDatum.root i = d4RootDatum.root k
    rw [hp, neg_smul, one_smul, sub_neg_eq_add, hk, add_comm]
  rw [← hperm, ← RootPairing.weylGroupToPerm_ofIdx_apply,
    RootPairing.weylGroup.ofIdx_weylGroupToPerm_eq_conj, RootPairing.weylGroup.ofIdx_inv_eq]

/-- Product identity $s_{\alpha_i} s_{\alpha_j} = s_{\alpha_k} s_{\alpha_i}$. -/
theorem d4RootRefl_mul_eq_add_mul {i j k : Fin 24} (hp : d4RootDatum.pairing j i = -1)
    (hk : d4RootDatum.root k = d4RootDatum.root i + d4RootDatum.root j) :
    RootPairing.weylGroup.ofIdx d4RootDatum i * RootPairing.weylGroup.ofIdx d4RootDatum j =
      RootPairing.weylGroup.ofIdx d4RootDatum k * RootPairing.weylGroup.ofIdx d4RootDatum i := by
  rw [← d4RootRefl_conj_eq_add hp hk, mul_assoc, RootPairing.weylGroup.ofIdx_mul_self, mul_one]

/-- Symmetric product identity $s_{\alpha_i} s_{\alpha_j} = s_{\alpha_j} s_{\alpha_k}$. -/
theorem d4RootRefl_mul_eq_mul_add {i j k : Fin 24} (hp : d4RootDatum.pairing i j = -1)
    (hk : d4RootDatum.root k = d4RootDatum.root i + d4RootDatum.root j) :
    RootPairing.weylGroup.ofIdx d4RootDatum i * RootPairing.weylGroup.ofIdx d4RootDatum j =
      RootPairing.weylGroup.ofIdx d4RootDatum j * RootPairing.weylGroup.ofIdx d4RootDatum k := by
  have hk' : d4RootDatum.root k = d4RootDatum.root j + d4RootDatum.root i := by rw [hk, add_comm]
  rw [← d4RootRefl_conj_eq_add hp hk', ← mul_assoc, ← mul_assoc,
    RootPairing.weylGroup.ofIdx_mul_self, one_mul]

/-- Order-$3$ identity $(s_{\alpha_i} s_{\alpha_j})^3 = 1$. -/
theorem d4RootRefl_mul_pow_three {i j : Fin 24}
    (hp : d4RootDatum.pairing i j * d4RootDatum.pairing j i = 1) :
    (RootPairing.weylGroup.ofIdx d4RootDatum i * RootPairing.weylGroup.ofIdx d4RootDatum j) ^ 3 =
      1 :=
  RootPairing.weylGroup.pow_three_ofIdx_mul_ofIdx_eq_one d4RootDatum i j hp

/-- Lookup of the root index in `Fin 24` of a classical root `v : TypeDRoot 4`. -/
noncomputable def d4RootIdx (v : TauCeti.DynkinType.TypeDRoot 4) : Fin 24 :=
  (TauCeti.DynkinType.typeDRootEquiv 4 (by decide)).symm v
/-- Reflection in `d4RootDatum.weylGroup` across a classical root `v : TypeDRoot 4`. -/
noncomputable def d4RootRefl (v : TauCeti.DynkinType.TypeDRoot 4) : d4RootDatum.weylGroup :=
  RootPairing.weylGroup.ofIdx d4RootDatum (d4RootIdx v)

private lemma d4SignedPermAct_d4RootRefl_root (v r : TauCeti.DynkinType.TypeDRoot 4) :
    d4SignedPermAct (d4WeylEquivTypeD (d4RootRefl v) : SignedPerm 4) r.1 =
      r.1 - (r.1 ⬝ᵥ v.1) • v.1 := by
  let k := (TauCeti.DynkinType.typeDRootEquiv 4 (by decide)).symm r
  have hr : (TauCeti.DynkinType.typeDRootEquiv 4 (by decide) k).1 = r.1 := by simp [k]
  rw [← hr, ← typeDRootEquiv_d4SignedPermToRootPermHom,
    d4SignedPermToRootPerm_d4WeylEquivTypeD, d4RootRefl, RootPairing.weylGroupToPerm_ofIdx_apply]
  let u₁ := (TauCeti.DynkinType.typeDRootEquiv 4 (by decide)
    (d4RootDatum.reflectionPerm (d4RootIdx v) k)).1
  let u₂ := (TauCeti.DynkinType.typeDRootEquiv 4 (by decide) k).1 -
    ((TauCeti.DynkinType.typeDRootEquiv 4 (by decide) k).1 ⬝ᵥ v.1) • v.1
  have hpair (j : Fin 4) :
      u₁ ⬝ᵥ TauCeti.DynkinType.typeDSimpleRoot 4 (by decide) j =
        u₂ ⬝ᵥ TauCeti.DynkinType.typeDSimpleRoot 4 (by decide) j := by
    have h1 := congrFun (d4RootDatum.reflectionPerm_root (d4RootIdx v) k).symm j
    rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      TauCeti.DynkinType.root_typeDSimplyConnectedRootDatum,
      TauCeti.DynkinType.root_typeDSimplyConnectedRootDatum,
      TauCeti.DynkinType.root_typeDSimplyConnectedRootDatum] at h1
    have hp : d4RootDatum.toLinearMap (d4RootDatum.root k) (d4RootDatum.coroot (d4RootIdx v)) =
        (TauCeti.DynkinType.typeDRootEquiv 4 (by decide) k).1 ⬝ᵥ v.1 := by
      rw [TauCeti.DynkinType.toLinearMap_typeDSimplyConnectedRootDatum,
        TauCeti.DynkinType.coroot_typeDSimplyConnectedRootDatum]
      have hroot : d4RootDatum.root k =
          fun m ↦ (TauCeti.DynkinType.typeDRootEquiv 4 (by decide) k).1 ⬝ᵥ
            TauCeti.DynkinType.typeDSimpleRoot 4 (by decide) m := by
        ext m; exact TauCeti.DynkinType.root_typeDSimplyConnectedRootDatum (by decide) k m
      rw [hroot]
      let c := TauCeti.DynkinType.typeDSimpleRootCoordinates 4 (by decide)
        (TauCeti.DynkinType.typeDRootEquiv 4 (by decide) (d4RootIdx v))
      have hsum := TauCeti.DynkinType.sum_smul_typeDSimpleRootCoordinates (n := 4) (by decide)
        (TauCeti.DynkinType.even_sum_typeDRoot
          (TauCeti.DynkinType.typeDRootEquiv 4 (by decide) (d4RootIdx v)))
      have hhv : (TauCeti.DynkinType.typeDRootEquiv 4 (by decide) (d4RootIdx v)).1 =
          ∑ m : Fin 4, c m • TauCeti.DynkinType.typeDSimpleRoot 4 (by decide) m := hsum.symm
      change (fun m ↦ (TauCeti.DynkinType.typeDRootEquiv 4 (by decide) k).1 ⬝ᵥ
            TauCeti.DynkinType.typeDSimpleRoot 4 (by decide) m) ⬝ᵥ c =
          (TauCeti.DynkinType.typeDRootEquiv 4 (by decide) k).1 ⬝ᵥ v.1
      have hv_sum :
          v.1 = ∑ m : Fin 4, c m • TauCeti.DynkinType.typeDSimpleRoot 4 (by decide) m := by
        simpa [d4RootIdx] using hhv
      calc (fun m ↦ (TauCeti.DynkinType.typeDRootEquiv 4 (by decide) k).1 ⬝ᵥ
              TauCeti.DynkinType.typeDSimpleRoot 4 (by decide) m) ⬝ᵥ c
          = ∑ m : Fin 4, c m * ((TauCeti.DynkinType.typeDRootEquiv 4 (by decide) k).1 ⬝ᵥ
              TauCeti.DynkinType.typeDSimpleRoot 4 (by decide) m) := by
            simp only [dotProduct]; exact Finset.sum_congr rfl fun m _ ↦ mul_comm _ _
        _ = (TauCeti.DynkinType.typeDRootEquiv 4 (by decide) k).1 ⬝ᵥ
              ∑ m : Fin 4, c m • TauCeti.DynkinType.typeDSimpleRoot 4 (by decide) m := by
            rw [dotProduct_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [dotProduct_smul, smul_eq_mul]
        _ = (TauCeti.DynkinType.typeDRootEquiv 4 (by decide) k).1 ⬝ᵥ v.1 := by rw [← hv_sum]
    have hv : (TauCeti.DynkinType.typeDRootEquiv 4 (by decide) (d4RootIdx v)).1 = v.1 := by
      simp [d4RootIdx]
    rw [hp, hv] at h1
    simpa only [u₁, u₂, sub_dotProduct, smul_dotProduct, smul_eq_mul] using h1
  have hd0 : u₁ 0 - u₁ 1 = u₂ 0 - u₂ 1 := by
    have h := hpair 0
    simp only [typeDSimpleRoot_four_zero, dotProduct_sub, dotProduct_single, mul_one] at h; exact h
  have hd1 : u₁ 1 - u₁ 2 = u₂ 1 - u₂ 2 := by
    have h := hpair 1
    simp only [typeDSimpleRoot_four_one, dotProduct_sub, dotProduct_single, mul_one] at h; exact h
  have hd2 : u₁ 2 - u₁ 3 = u₂ 2 - u₂ 3 := by
    have h := hpair 2
    simp only [typeDSimpleRoot_four_two, dotProduct_sub, dotProduct_single, mul_one] at h; exact h
  have hd3 : u₁ 2 + u₁ 3 = u₂ 2 + u₂ 3 := by
    have h := hpair 3
    simp only [typeDSimpleRoot_four_three, dotProduct_add, dotProduct_single, mul_one] at h; exact h
  have hq3 : u₁ 3 = u₂ 3 := by
    have h2 : (2 : ℤ) * u₁ 3 = 2 * u₂ 3 := by linarith
    exact mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) h2
  have hq2 : u₁ 2 = u₂ 2 := by linarith
  have hq1 : u₁ 1 = u₂ 1 := by linarith
  have hq0 : u₁ 0 = u₂ 0 := by linarith
  ext m; rcases m with ⟨vm, hm⟩
  interval_cases vm <;> first | exact hq0 | exact hq1 | exact hq2 | exact hq3

private lemma d4WeylEquivTypeD_d4RootRefl_eq (v : TauCeti.DynkinType.TypeDRoot 4) (a : SignedPerm 4)
    (ha : ∀ i : Fin 4, d4SignedPermAct a (Pi.single i 1) =
      Pi.single i 1 - v.1 i • v.1) :
    (d4WeylEquivTypeD (d4RootRefl v) : SignedPerm 4) = a := by
  apply d4SignedPermToRootPermHom_injective; apply Equiv.ext; intro k
  apply (TauCeti.DynkinType.typeDRootEquiv 4 (by decide)).injective; apply Subtype.ext
  let r := TauCeti.DynkinType.typeDRootEquiv 4 (by decide) k
  change (TauCeti.DynkinType.typeDRootEquiv 4 (by decide)
    (d4SignedPermToRootPermHom (d4WeylEquivTypeD (d4RootRefl v) : SignedPerm 4) k)).1 =
    (TauCeti.DynkinType.typeDRootEquiv 4 (by decide) (d4SignedPermToRootPermHom a k)).1
  rw [typeDRootEquiv_d4SignedPermToRootPermHom, typeDRootEquiv_d4SignedPermToRootPermHom,
    d4SignedPermAct_d4RootRefl_root v r]
  have hlin (y z : Fin 4 → ℤ) :
      d4SignedPermAct a (y + z) = d4SignedPermAct a y + d4SignedPermAct a z := by
    ext m; simp [d4SignedPermAct, mul_add]
  have hsmul (c : ℤ) (y : Fin 4 → ℤ) :
      d4SignedPermAct a (c • y) = c • d4SignedPermAct a y := by
    ext m; simp [d4SignedPermAct, mul_comm]
  have hr_sum : r.1 = r.1 0 • Pi.single 0 (1 : ℤ) + r.1 1 • Pi.single 1 1 +
      r.1 2 • Pi.single 2 1 + r.1 3 • Pi.single 3 1 := by
    ext m; fin_cases m <;> simp
  conv_rhs => rw [hr_sum]
  rw [hlin, hlin, hlin, hsmul, hsmul, hsmul, hsmul, ha 0, ha 1, ha 2, ha 3]
  ext m; fin_cases m <;>
    (simp only [dotProduct, Fin.sum_univ_four, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      Pi.single_apply, smul_eq_mul]; norm_num; ring)

/-- Classical root $\alpha_1 = e_1 - e_2$ in `TypeDRoot 4`. -/
def d4ClassicalAlpha1 : TauCeti.DynkinType.TypeDRoot 4 := ⟨![1, -1, 0, 0], by decide⟩
/-- Classical root $\alpha_2 = e_2 - e_3$. -/
def d4ClassicalAlpha2 : TauCeti.DynkinType.TypeDRoot 4 := ⟨![0, 1, -1, 0], by decide⟩
/-- Classical root $\alpha_3 = e_3 - e_4$. -/
def d4ClassicalAlpha3 : TauCeti.DynkinType.TypeDRoot 4 := ⟨![0, 0, 1, -1], by decide⟩
/-- Classical root $\alpha_4 = e_3 + e_4$. -/
def d4ClassicalAlpha4 : TauCeti.DynkinType.TypeDRoot 4 := ⟨![0, 0, 1, 1], by decide⟩
/-- Classical root $\alpha_1 + \alpha_2 = e_1 - e_3$. -/
def d4ClassicalAlpha12 : TauCeti.DynkinType.TypeDRoot 4 := ⟨![1, 0, -1, 0], by decide⟩
/-- Classical root $\alpha_2 + \alpha_3 = e_2 - e_4$. -/
def d4ClassicalAlpha23 : TauCeti.DynkinType.TypeDRoot 4 := ⟨![0, 1, 0, -1], by decide⟩
/-- Classical root $\alpha_1 + \alpha_2 + \alpha_3 = e_1 - e_4$. -/
def d4ClassicalAlpha123 : TauCeti.DynkinType.TypeDRoot 4 := ⟨![1, 0, 0, -1], by decide⟩
/-- Classical root $\alpha_1 + \alpha_2 + \alpha_4 = e_1 + e_4$. -/
def d4ClassicalAlpha124 : TauCeti.DynkinType.TypeDRoot 4 := ⟨![1, 0, 0, 1], by decide⟩
/-- Classical root $\alpha_2 + \alpha_3 + \alpha_4 = e_2 + e_3$. -/
def d4ClassicalAlpha234 : TauCeti.DynkinType.TypeDRoot 4 := ⟨![0, 1, 1, 0], by decide⟩
/-- Classical root $\tilde\alpha_3 = -(\alpha_1 + \alpha_2 + \alpha_3) = e_4 - e_1$ for the
Carter diagram $D_4(a_1)$. -/
def d4TildeAlpha3 : TauCeti.DynkinType.TypeDRoot 4 := ⟨![-1, 0, 0, 1], by decide⟩

private lemma coe_d4WeylEquivTypeD_alpha1 :
    (d4WeylEquivTypeD (d4RootRefl d4ClassicalAlpha1) : SignedPerm 4) = d4SignedPermGen 0 :=
  d4WeylEquivTypeD_d4RootRefl_eq _ _ fun i ↦ by fin_cases i <;> (ext m; fin_cases m <;> decide)
private lemma coe_d4WeylEquivTypeD_alpha2 :
    (d4WeylEquivTypeD (d4RootRefl d4ClassicalAlpha2) : SignedPerm 4) = d4SignedPermGen 1 :=
  d4WeylEquivTypeD_d4RootRefl_eq _ _ fun i ↦ by fin_cases i <;> (ext m; fin_cases m <;> decide)
private lemma coe_d4WeylEquivTypeD_alpha4 :
    (d4WeylEquivTypeD (d4RootRefl d4ClassicalAlpha4) : SignedPerm 4) = d4SignedPermGen 3 :=
  d4WeylEquivTypeD_d4RootRefl_eq _ _ fun i ↦ by fin_cases i <;> (ext m; fin_cases m <;> decide)
private lemma coe_d4WeylEquivTypeD_alpha23 :
    (d4WeylEquivTypeD (d4RootRefl d4ClassicalAlpha23) : SignedPerm 4) =
      SignedPerm.permEmbedHom 4 (Equiv.swap 1 3) :=
  d4WeylEquivTypeD_d4RootRefl_eq _ _ fun i ↦ by fin_cases i <;> (ext m; fin_cases m <;> decide)
private lemma coe_d4WeylEquivTypeD_alpha123 :
    (d4WeylEquivTypeD (d4RootRefl d4ClassicalAlpha123) : SignedPerm 4) =
      SignedPerm.permEmbedHom 4 (Equiv.swap 0 3) :=
  d4WeylEquivTypeD_d4RootRefl_eq _ _ fun i ↦ by fin_cases i <;> (ext m; fin_cases m <;> decide)
private lemma coe_d4WeylEquivTypeD_alpha124 :
    (d4WeylEquivTypeD (d4RootRefl d4ClassicalAlpha124) : SignedPerm 4) =
      SignedPerm.swapGen 0 * SignedPerm.swapGen 1 * d4SignedPermGen 3 *
        SignedPerm.swapGen 1 * SignedPerm.swapGen 0 :=
  d4WeylEquivTypeD_d4RootRefl_eq _ _ fun i ↦ by fin_cases i <;> (ext m; fin_cases m <;> decide)
private lemma coe_d4WeylEquivTypeD_alpha234 :
    (d4WeylEquivTypeD (d4RootRefl d4ClassicalAlpha234) : SignedPerm 4) =
      SignedPerm.signedRevRange 1 2 :=
  d4WeylEquivTypeD_d4RootRefl_eq _ _ fun i ↦ by fin_cases i <;> (ext m; fin_cases m <;> decide)
private lemma coe_d4WeylEquivTypeD_tildeAlpha3 :
    (d4WeylEquivTypeD (d4RootRefl d4TildeAlpha3) : SignedPerm 4) =
      SignedPerm.permEmbedHom 4 (Equiv.swap 0 3) :=
  d4WeylEquivTypeD_d4RootRefl_eq _ _ fun i ↦ by fin_cases i <;> (ext m; fin_cases m <;> decide)

/-- Representative word $w = s_3 s_2 s_4 s_3 s_2 s_1$ (`[2, 1, 3, 2, 1, 0]` in $0$-based indexing)
of the $D_4(a_1)$ conjugacy class in $W(D_4)$. -/
def d4Class11Word : List (Fin 4) := [2, 1, 3, 2, 1, 0]

/-- Factorization of $w = s_3 s_2 s_4 s_3 s_2 s_1$ into four root reflections
$s_{\alpha_2 + \alpha_3} s_{\alpha_4} s_{\alpha_2} s_{\alpha_1}$. -/
theorem d4Class11_eq_four_refls :
    d4WordProd d4Class11Word =
      d4RootRefl d4ClassicalAlpha23 * d4RootRefl d4ClassicalAlpha4 *
        d4RootRefl d4ClassicalAlpha2 * d4RootRefl d4ClassicalAlpha1 := by
  apply d4WeylEquivTypeD.injective; apply Subtype.ext
  simp only [d4Class11Word, d4WordProd_cons, d4WordProd_nil, mul_one, map_mul, Subgroup.coe_mul,
    d4WeylEquivTypeD_simpleRefl, coe_d4TypeDGen, coe_d4WeylEquivTypeD_alpha23,
    coe_d4WeylEquivTypeD_alpha4, coe_d4WeylEquivTypeD_alpha2, coe_d4WeylEquivTypeD_alpha1]
  decide

/-- Conjugating $w = s_3 s_2 s_4 s_3 s_2 s_1$ by $s_1$ (`d4SimpleRefl 0`) yields the Carter
factorization $s_1 w s_1 = s_{\tilde\alpha_3} s_{\alpha_1} s_{\alpha_4} s_{\alpha_2}$ for
$D_4(a_1)$, where $\tilde\alpha_3 = -(\alpha_1 + \alpha_2 + \alpha_3)$. -/
theorem d4Class11_conj_s1_eq_carter :
    d4SimpleRefl 0 * d4WordProd d4Class11Word * d4SimpleRefl 0 =
      d4RootRefl d4TildeAlpha3 * d4RootRefl d4ClassicalAlpha1 *
        d4RootRefl d4ClassicalAlpha4 * d4RootRefl d4ClassicalAlpha2 := by
  apply d4WeylEquivTypeD.injective; apply Subtype.ext
  simp only [d4Class11Word, d4WordProd_cons, d4WordProd_nil, mul_one, map_mul, Subgroup.coe_mul,
    d4WeylEquivTypeD_simpleRefl, coe_d4TypeDGen, coe_d4WeylEquivTypeD_tildeAlpha3,
    coe_d4WeylEquivTypeD_alpha1, coe_d4WeylEquivTypeD_alpha4, coe_d4WeylEquivTypeD_alpha2]
  decide

/-- Inner product $(\tilde\alpha_3, \alpha_4) = (e_4 - e_1, e_3 + e_4) = 1$ giving the dotted edge
of the Carter diagram $D_4(a_1)$. -/
theorem d4TildeAlpha3_dot_alpha4 : d4TildeAlpha3.1 ⬝ᵥ d4ClassicalAlpha4.1 = 1 := by decide

/-- The four roots $\{\tilde\alpha_3, \alpha_1, \alpha_4, \alpha_2\}$ of the Carter diagram
$D_4(a_1)$ in $D_4$. -/
def d4CarterD4a1Roots : Fin 4 → TauCeti.DynkinType.TypeDRoot 4
  | 0 => d4TildeAlpha3
  | 1 => d4ClassicalAlpha1
  | 2 => d4ClassicalAlpha4
  | 3 => d4ClassicalAlpha2

/-- Linear independence and $4$-cycle / dotted-edge inner products of the four $D_4(a_1)$ Carter
roots $\{\tilde\alpha_3, \alpha_1, \alpha_4, \alpha_2\}$. -/
theorem linearIndependent_d4CarterD4a1Roots :
    LinearIndependent ℤ (fun i : Fin 4 ↦ (d4CarterD4a1Roots i).1) ∧
      (d4CarterD4a1Roots 0).1 ⬝ᵥ (d4CarterD4a1Roots 1).1 = -1 ∧
      (d4CarterD4a1Roots 1).1 ⬝ᵥ (d4CarterD4a1Roots 3).1 = -1 ∧
      (d4CarterD4a1Roots 2).1 ⬝ᵥ (d4CarterD4a1Roots 3).1 = -1 ∧
      (d4CarterD4a1Roots 0).1 ⬝ᵥ (d4CarterD4a1Roots 2).1 = 1 := by
  refine ⟨Fintype.linearIndependent_iff.mpr fun g hg i ↦ ?_,
    by decide, by decide, by decide, by decide⟩
  have h0 : -g 0 + g 1 = 0 := by
    simpa [Fin.sum_univ_four, d4CarterD4a1Roots, d4TildeAlpha3, d4ClassicalAlpha1,
      d4ClassicalAlpha4, d4ClassicalAlpha2] using congrFun hg 0
  have h1 : -g 1 + g 3 = 0 := by
    simpa [Fin.sum_univ_four, d4CarterD4a1Roots, d4TildeAlpha3, d4ClassicalAlpha1,
      d4ClassicalAlpha4, d4ClassicalAlpha2] using congrFun hg 1
  have h2 : g 2 - g 3 = 0 := by
    have h := congrFun hg 2
    simp only [Finset.sum_apply, Fin.sum_univ_four, Pi.smul_apply, smul_eq_mul,
      d4CarterD4a1Roots, d4TildeAlpha3, d4ClassicalAlpha1, d4ClassicalAlpha4,
      d4ClassicalAlpha2, Pi.zero_apply] at h; norm_num at h; exact h
  have h3 : g 0 + g 2 = 0 := by
    simpa [Fin.sum_univ_four, d4CarterD4a1Roots, d4TildeAlpha3, d4ClassicalAlpha1,
      d4ClassicalAlpha4, d4ClassicalAlpha2] using congrFun hg 3
  have hg0 : g 0 = 0 := by omega
  have hg1 : g 1 = 0 := by omega
  have hg2 : g 2 = 0 := by omega
  have hg3 : g 3 = 0 := by omega
  rcases i with ⟨vi, hi⟩
  interval_cases vi <;> first | exact hg0 | exact hg1 | exact hg2 | exact hg3

/-- Representative word $w = s_1 s_2 s_3 s_4 s_2 s_1 s_2 s_3 s_4 s_2 s_3 s_4$ of the $4A_1$
longest-element conjugacy class in $W(D_4)$. -/
def d4Class12Word : List (Fin 4) := [0, 1, 2, 3, 1, 0, 1, 2, 3, 1, 2, 3]

/-- The four pairwise orthogonal roots $\{\alpha_2, \alpha_1 + \alpha_2 + \alpha_3,
\alpha_1 + \alpha_2 + \alpha_4, \alpha_2 + \alpha_3 + \alpha_4\}$ realizing the Carter diagram
$4A_1$ in $D_4$. -/
def d4FourOrthogRoots : Fin 4 → TauCeti.DynkinType.TypeDRoot 4
  | 0 => d4ClassicalAlpha2
  | 1 => d4ClassicalAlpha123
  | 2 => d4ClassicalAlpha124
  | 3 => d4ClassicalAlpha234

/-- Pairwise orthogonality and norm $2$ of the four $4A_1$ roots:
$(\beta_i, \beta_j) = 2 \delta_{ij}$. -/
theorem d4FourOrthogRoots_pairwise_orthog (i j : Fin 4) :
    (d4FourOrthogRoots i).1 ⬝ᵥ (d4FourOrthogRoots j).1 = if i = j then 2 else 0 := by
  fin_cases i <;> fin_cases j <;> decide

/-- Linear independence of the four orthogonal roots over $\mathbb{Z}$. -/
theorem linearIndependent_d4FourOrthogRoots :
    LinearIndependent ℤ (fun i : Fin 4 ↦ (d4FourOrthogRoots i).1) := by
  rw [Fintype.linearIndependent_iff]; intro g hg i
  have hdot : (∑ k : Fin 4, g k • (d4FourOrthogRoots k).1) ⬝ᵥ (d4FourOrthogRoots i).1 = 0 := by
    rw [hg, zero_dotProduct]
  simp only [sum_dotProduct, smul_dotProduct, d4FourOrthogRoots_pairwise_orthog, smul_eq_mul,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hdot; omega

/-- Factorization of $w = s_1 s_2 s_3 s_4 s_2 s_1 s_2 s_3 s_4 s_2 s_3 s_4$ into the product of the
four commuting reflections $s_{\alpha_2} s_{\alpha_1 + \alpha_2 + \alpha_3}
s_{\alpha_1 + \alpha_2 + \alpha_4} s_{\alpha_2 + \alpha_3 + \alpha_4}$. -/
theorem d4Class12_eq_four_orthog_refls :
    d4WordProd d4Class12Word =
      d4RootRefl (d4FourOrthogRoots 0) * d4RootRefl (d4FourOrthogRoots 1) *
        d4RootRefl (d4FourOrthogRoots 2) * d4RootRefl (d4FourOrthogRoots 3) := by
  apply d4WeylEquivTypeD.injective; apply Subtype.ext
  simp only [d4Class12Word, d4WordProd_cons, d4WordProd_nil, mul_one, map_mul, Subgroup.coe_mul,
    d4WeylEquivTypeD_simpleRefl, coe_d4TypeDGen, d4FourOrthogRoots,
    coe_d4WeylEquivTypeD_alpha2, coe_d4WeylEquivTypeD_alpha123, coe_d4WeylEquivTypeD_alpha124,
    coe_d4WeylEquivTypeD_alpha234]; decide

/-- Equality in $W(D_4)$ between `d4Class12Word` and Snow's canonical level-$12$ reduced word
$s_4 s_3 s_2 s_4 s_3 s_2 s_1 s_2 s_4 s_3 s_2 s_1$. -/
theorem d4Class12_eq_level12_word :
    d4WordProd d4Class12Word = d4WordProd [3, 2, 1, 3, 2, 1, 0, 1, 3, 2, 1, 0] := by
  apply d4WeylEquivTypeD.injective; apply Subtype.ext
  simp only [d4Class12Word, d4WordProd_cons, d4WordProd_nil, mul_one, map_mul, Subgroup.coe_mul,
    d4WeylEquivTypeD_simpleRefl, coe_d4TypeDGen]; decide

/-- The $4 \times 4$ matrix of the class-$12$ element is $-I_4$. -/
theorem d4Class12_matrix_eq_neg_one :
    (d4WeylToMatrixHom (d4WordProd d4Class12Word) : Matrix (Fin 4) (Fin 4) ℤ) = -1 := by
  rw [coe_d4WeylToMatrixHom_wordProd]; ext r c; fin_cases r <;> fin_cases c <;> decide

/-- The class-$12$ element acts as $-1$ on the entire weight lattice `Fin 4 → ℤ`. -/
theorem d4Class12_smul_eq_neg (x : Fin 4 → ℤ) : d4WordProd d4Class12Word • x = -x := by
  rw [← vecMul_d4WordMatrix_reverse_eq_smul]
  have hrev : d4WordMatrix d4Class12Word.reverse = -1 := by
    ext r c; fin_cases r <;> fin_cases c <;> decide
  rw [hrev, Matrix.vecMul_neg, Matrix.vecMul_one]

end Papers.arxiv_2212_03156
