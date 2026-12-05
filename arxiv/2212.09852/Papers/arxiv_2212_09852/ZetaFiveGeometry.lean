module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sébastien Labbé, Mélodie Lapointe, Wolfgang
   Steiner, "A $q$-analog of the Markoff injectivity conjecture holds", arXiv:2212.09852v4,
   https://arxiv.org/abs/2212.09852, DOI: https://doi.org/10.5802/alco.322. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_09852.ModularCubic
public import Papers.arxiv_2212_09852.ModularSpecialLinear
public import Papers.arxiv_2212_09852.ZetaFiveGroup

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Case $k = 5$ Geometry (Figure 2) and Full Remark 2.4 Dichotomy

This module completes the formalization under standard Lean axioms of Remark 2.4 and Figure 2
(`qmarkoff.tex`, lines 531–572, and
`SAGEOUTPUTS/values_mod_5.pdf`) from Sébastien Labbé, Mélodie
Lapointe, and Wolfgang Steiner, *A $q$-analog of the Markoff injectivity conjecture holds*
(`arXiv:2212.09852v4`).

## Main declarations

- **Figure 2 value sets and geometry**:
  - `zetaFiveAllValues`: the set of all complex values $\mu_{\zeta_5}(w)_{12}$ for
    $w \in \{\mathtt{0}, \mathtt{1}\}^*$.
  - `zetaFiveValSet`: the residue-class subsets
    $A_r = \{\mu_{\zeta_5}(w)_{12} \mid \mu_1(w)_{12} \equiv r \pmod 5,\;
    w \in \{\mathtt{0}, \mathtt{1}\}^*\}$ for $r \in \mathbb{Z}/5\mathbb{Z}$.
  - `regularPolygonVertices`: the $n$ vertices of a regular $n$-gon centered at the origin with
    radius $R$ and initial angle $\theta_0$.
  - `ncard_zetaFiveAllValues`: $\mu_{\zeta_5}(w)_{12}$ takes exactly $31$ distinct complex values.
  - `pairwise_disjoint_zetaFiveValSet`, `mu_mod_five_iff_mem_zetaFiveValSet`: the sets
    $A_0, \dots, A_4$ are pairwise disjoint and determine $\mu_1(w)_{ij} \bmod 5$ for every entry
    $(i, j)$.
  - `zetaFiveValSet_one_eq_pentagon`, `zetaFiveValSet_two_eq_pentagon`,
    `zetaFiveValSet_three_eq_pentagon`, `zetaFiveValSet_four_eq_pentagon`,
    `zetaFiveValSet_zero_eq_decagon`: $A_1, A_2, A_3, A_4$ are the vertices of regular pentagons
    (radii $1, \varphi, \varphi, 1$) and $A_0$ consists of the origin together with the vertices
    of a regular decagon of radius $2\sin(2\pi/5)$, with cardinalities $11, 5, 5, 5, 5$.
- **Full Remark 2.4 finite-group dichotomy ($k \ge 1$)**:
  - `isFiniteGroupSubmonoid_qMuMonoid_iff`: for $k \ge 1$, `qMuMonoid k` is a finite group if and
    only if $k \in \{2, 3, 4, 5\}$.
  - `isFiniteGroupSubmonoid_qMuNormalizedMonoid_iff`: for $k \ge 1$, `qMuNormalizedMonoid k` is
    a finite group if and only if $k \in \{2, 3, 4, 5\}$.

## Source correspondence

- `qmarkoff.tex`, Section 2 (Remark 2.4 and Figure 2, lines 531–572, and
  `SAGEOUTPUTS/values_mod_5.pdf`): exact $31$-value
  classification of $\mu_{\zeta_5}(w)_{12}$, regular pentagon and decagon geometry of the five
  residue sets $A_0, \dots, A_4$, entrywise characterization modulo $5$, and the complete
  $k \in \{2, 3, 4, 5\}$ finite-group dichotomy for $k \ge 1$.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2212_09852

/-! ### 1. Exact Computable Arithmetic on $\mathbb{Z}[\zeta_5]$ and 31-Element Classification -/

private abbrev Z4 := ℤ × ℤ × ℤ × ℤ

private def z4Zero : Z4 := (0, 0, 0, 0)
private def z4One : Z4 := (1, 0, 0, 0)
private def z4Z5 : Z4 := (0, 1, 0, 0)

private def z4Add (p q : Z4) : Z4 :=
  (p.1 + q.1, p.2.1 + q.2.1, p.2.2.1 + q.2.2.1, p.2.2.2 + q.2.2.2)

private def z4Neg (p : Z4) : Z4 := (-p.1, -p.2.1, -p.2.2.1, -p.2.2.2)

private def z4Sub (p q : Z4) : Z4 := z4Add p (z4Neg q)

private def z4Mul (p q : Z4) : Z4 :=
  let r4 := p.2.1 * q.2.2.2 + p.2.2.1 * q.2.2.1 + p.2.2.2 * q.2.1
  (p.1 * q.1 - r4 + (p.2.2.1 * q.2.2.2 + p.2.2.2 * q.2.2.1),
   (p.1 * q.2.1 + p.2.1 * q.1) - r4 + p.2.2.2 * q.2.2.2,
   (p.1 * q.2.2.1 + p.2.1 * q.2.1 + p.2.2.1 * q.1) - r4,
   (p.1 * q.2.2.2 + p.2.1 * q.2.2.1 + p.2.2.1 * q.2.1 + p.2.2.2 * q.1) - r4)

private def z4Pow (p : Z4) : ℕ → Z4
  | 0 => z4One
  | n + 1 => z4Mul (z4Pow p n) p

private def z4Mod5 (p : Z4) : ZMod 5 := ((p.1 + p.2.1 + p.2.2.1 + p.2.2.2 : ℤ) : ZMod 5)

private def toZF (p : Z4) : ZetaFiveRing := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩

private lemma toZF_injective : Function.Injective toZF := by
  rintro ⟨a, b, c, d⟩ ⟨a', b', c', d'⟩ h
  cases h; rfl

private lemma toZF_zero : toZF z4Zero = 0 :=
  zetaFiveToComplex_injective (by rw [map_zero, zetaFiveToComplex_apply]; simp [toZF, z4Zero])

private lemma toZF_one : toZF z4One = 1 :=
  zetaFiveToComplex_injective (by rw [map_one, zetaFiveToComplex_apply]; simp [toZF, z4One])

private lemma toZF_z5 : toZF z4Z5 = z5 := rfl

private lemma toZF_add (p q : Z4) : toZF (z4Add p q) = toZF p + toZF q :=
  zetaFiveToComplex_injective (by
    rw [map_add, zetaFiveToComplex_apply, zetaFiveToComplex_apply, zetaFiveToComplex_apply]
    simp only [toZF, z4Add, Int.cast_add]; ring)

private lemma toZF_neg (p : Z4) : toZF (z4Neg p) = -toZF p :=
  zetaFiveToComplex_injective (by
    rw [map_neg, zetaFiveToComplex_apply, zetaFiveToComplex_apply]
    simp only [toZF, z4Neg, Int.cast_neg]; ring)

private lemma toZF_sub (p q : Z4) : toZF (z4Sub p q) = toZF p - toZF q := by
  rw [z4Sub, toZF_add, toZF_neg, sub_eq_add_neg]

private lemma toZF_mul (p q : Z4) : toZF (z4Mul p q) = toZF p * toZF q :=
  zetaFiveToComplex_injective (by
    rw [map_mul, zetaFiveToComplex_apply, zetaFiveToComplex_apply, zetaFiveToComplex_apply]
    simp only [toZF, z4Mul, Int.cast_add, Int.cast_sub, Int.cast_mul]
    set z := zeta 5
    have hcyc : 1 + z + z ^ 2 + z ^ 3 + z ^ 4 = 0 := zeta_five_cyclotomic
    linear_combination
      (-(((p.2.1 : ℂ) * q.2.2.2 + p.2.2.1 * q.2.2.1 + p.2.2.2 * q.2.1) +
        ((p.2.2.1 : ℂ) * q.2.2.2 + p.2.2.2 * q.2.2.1) * (z - 1) +
        ((p.2.2.2 : ℂ) * q.2.2.2) * z * (z - 1))) * hcyc)

private lemma toZF_pow (p : Z4) (n : ℕ) : toZF (z4Pow p n) = toZF p ^ n := by
  induction n with
  | zero => exact toZF_one
  | succ n ih => rw [z4Pow, toZF_mul, ih, pow_succ]

private lemma zetaFiveToZMod5_toZF (p : Z4) : zetaFiveToZMod5 (toZF p) = z4Mod5 p := rfl

private abbrev M2 := Z4 × Z4 × Z4 × Z4

private def m2One : M2 := (z4One, z4Zero, z4Zero, z4One)
private def m2Neg (X : M2) : M2 := (z4Neg X.1, z4Neg X.2.1, z4Neg X.2.2.1, z4Neg X.2.2.2)

private def m2Mul (X Y : M2) : M2 :=
  (z4Add (z4Mul X.1 Y.1) (z4Mul X.2.1 Y.2.2.1),
   z4Add (z4Mul X.1 Y.2.1) (z4Mul X.2.1 Y.2.2.2),
   z4Add (z4Mul X.2.2.1 Y.1) (z4Mul X.2.2.2 Y.2.2.1),
   z4Add (z4Mul X.2.2.1 Y.2.1) (z4Mul X.2.2.2 Y.2.2.2))

private def m2Pow (X : M2) : ℕ → M2
  | 0 => m2One
  | n + 1 => m2Mul (m2Pow X n) X

private def m2ToMat (X : M2) : Matrix (Fin 2) (Fin 2) ZetaFiveRing :=
  Matrix.of ![![toZF X.1, toZF X.2.1], ![toZF X.2.2.1, toZF X.2.2.2]]

private lemma m2ToMat_one : m2ToMat m2One = 1 :=
  Matrix.ext fun i j ↦ by
    fin_cases i <;> fin_cases j <;>
      simp [m2ToMat, m2One, toZF_one, toZF_zero]

private lemma m2ToMat_neg (X : M2) : m2ToMat (m2Neg X) = -m2ToMat X :=
  Matrix.ext fun i j ↦ by
    fin_cases i <;> fin_cases j <;>
      simp [m2ToMat, m2Neg, toZF_neg]

private lemma m2ToMat_mul (X Y : M2) : m2ToMat (m2Mul X Y) = m2ToMat X * m2ToMat Y := by
  rw [m2ToMat, m2ToMat, m2ToMat, m2Mul, Matrix.mul_fin_two]
  exact Matrix.ext fun i j ↦ by
    fin_cases i <;> fin_cases j <;>
      simp [toZF_add, toZF_mul]

private lemma m2ToMat_pow (X : M2) (n : ℕ) : m2ToMat (m2Pow X n) = m2ToMat X ^ n := by
  induction n with
  | zero => exact m2ToMat_one
  | succ n ih => rw [m2Pow, m2ToMat_mul, ih, pow_succ]

private def m2S5 : M2 := ((0, 1, 0, -1), (0, -1, -1, 0), (0, 0, -1, -1), (-1, -1, -1, 0))
private def m2C5 : M2 := ((0, 0, 0, -1), (-1, -1, -1, 0), (0, -1, -1, -1), (-1, 0, 0, 1))
private def m2J1 : M2 := ((-1, -1, -1, 0), (1, 1, 1, 1), (-1, 0, 0, 1), (1, 1, 1, 0))
private def m2J2 : M2 := ((0, 0, 0, 1), (0, 1, 1, 0), (1, 1, 1, 1), (0, 0, 0, -1))
private def m2J3 : M2 := ((0, 1, 1, 1), (1, 0, 0, -1), (0, 1, 1, 0), (0, -1, -1, -1))

private def m2MatQ : Fin 8 → M2
  | 0 => m2One | 1 => m2Neg m2One | 2 => m2J1 | 3 => m2Neg m2J1
  | 4 => m2J2 | 5 => m2Neg m2J2 | 6 => m2J3 | 7 => m2Neg m2J3

private def m2Norm5 (q : Fin 8) (s : Fin 3) (r : Fin 5) : M2 :=
  m2Mul (m2Mul (m2MatQ q) (m2Pow m2C5 s.val)) (m2Pow m2S5 r.val)

private lemma m2ToMat_matQ (q : Fin 8) : m2ToMat (m2MatQ q) = matQ5 q := by
  fin_cases q
  · exact m2ToMat_one
  · change m2ToMat (m2Neg m2One) = -1; rw [m2ToMat_neg, m2ToMat_one]
  · rfl
  · change m2ToMat (m2Neg m2J1) = -J1_5; rw [m2ToMat_neg]; rfl
  · rfl
  · change m2ToMat (m2Neg m2J2) = -J2_5; rw [m2ToMat_neg]; rfl
  · rfl
  · change m2ToMat (m2Neg m2J3) = -J3_5; rw [m2ToMat_neg]; rfl

private lemma m2ToMat_norm5 (q : Fin 8) (s : Fin 3) (r : Fin 5) :
    m2ToMat (m2Norm5 q s r) = norm5Elem q s r := by
  rw [m2Norm5, m2ToMat_mul, m2ToMat_mul, m2ToMat_matQ, m2ToMat_pow, m2ToMat_pow, norm5Elem_def]
  rfl

private def z4Gen0 : Z4 := z4Sub z4Z5 (z4Pow z4Z5 4)
private def z4Gen2 : Z4 := z4Add (z4Pow z4Z5 2) (z4Pow z4Z5 3)

private def z4OrbitList (g : Z4) : List Z4 :=
  [0, 1, 2, 3, 4].map (fun j ↦ z4Mul (z4Pow z4Z5 j) g)

private def A0List : List Z4 := z4Zero :: (z4OrbitList z4Gen0 ++ z4OrbitList (z4Neg z4Gen0))
private def A1List : List Z4 := z4OrbitList z4One
private def A2List : List Z4 := z4OrbitList z4Gen2
private def A3List : List Z4 := z4OrbitList (z4Neg z4Gen2)
private def A4List : List Z4 := z4OrbitList (z4Neg z4One)

private def all31List : List Z4 :=
  A0List ++ A1List ++ A2List ++ A3List ++ A4List

private def m2InAll31 (X : M2) : Bool :=
  X.1 ∈ all31List && X.2.1 ∈ all31List && X.2.2.1 ∈ all31List && X.2.2.2 ∈ all31List

private lemma m2Norm5_in_all31 :
    ∀ (q : Fin 8) (s : Fin 3) (r : Fin 5), m2InAll31 (m2Norm5 q s r) = true := by
  decide

private lemma all31List_mul_z5 :
    ∀ (k : Fin 5) (x : Z4), x ∈ all31List → z4Mul (z4Pow z4Z5 k.val) x ∈ all31List := by
  decide

private lemma all31List_nodup : all31List.Nodup := by decide
private lemma all31List_length : all31List.length = 31 := by decide
private lemma A0List_nodup : A0List.Nodup := by decide
private lemma A1List_nodup : A1List.Nodup := by decide
private lemma A2List_nodup : A2List.Nodup := by decide
private lemma A3List_nodup : A3List.Nodup := by decide
private lemma A4List_nodup : A4List.Nodup := by decide
private lemma A0List_length : A0List.length = 11 := by decide
private lemma A1List_length : A1List.length = 5 := by decide
private lemma A2List_length : A2List.length = 5 := by decide
private lemma A3List_length : A3List.length = 5 := by decide
private lemma A4List_length : A4List.length = 5 := by decide

private lemma A0List_mod5 : ∀ x ∈ A0List, z4Mod5 x = 0 := by decide
private lemma A1List_mod5 : ∀ x ∈ A1List, z4Mod5 x = 1 := by decide
private lemma A2List_mod5 : ∀ x ∈ A2List, z4Mod5 x = 2 := by decide
private lemma A3List_mod5 : ∀ x ∈ A3List, z4Mod5 x = 3 := by decide
private lemma A4List_mod5 : ∀ x ∈ A4List, z4Mod5 x = 4 := by decide

private lemma norm5Elem_entry_mem_all31List (q : Fin 8) (s : Fin 3) (r : Fin 5) (i j : Fin 2) :
    ∃ x ∈ all31List, norm5Elem q s r i j = toZF x := by
  have h := m2Norm5_in_all31 q s r
  simp only [m2InAll31, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨h00, h01⟩, h10⟩, h11⟩
  rw [← m2ToMat_norm5]
  fin_cases i <;> fin_cases j
  · exact ⟨(m2Norm5 q s r).1, h00, rfl⟩
  · exact ⟨(m2Norm5 q s r).2.1, h01, rfl⟩
  · exact ⟨(m2Norm5 q s r).2.2.1, h10, rfl⟩
  · exact ⟨(m2Norm5 q s r).2.2.2, h11, rfl⟩

private lemma qMu_z5_entry_mem_all31List (w : List Bool) (i j : Fin 2) :
    ∃ x ∈ all31List, qMu z5 w i j = toZF x := by
  obtain ⟨k, q, s, r, hw⟩ := exists_norm5_of_qMu_z5 w
  obtain ⟨x, hx, hxe⟩ := norm5Elem_entry_mem_all31List q s r i j
  refine ⟨z4Mul (z4Pow z4Z5 k.val) x, all31List_mul_z5 k x hx, ?_⟩
  rw [hw, Matrix.smul_apply, smul_eq_mul, hxe, toZF_mul, toZF_pow, toZF_z5]

private lemma exists_word_qMu_z5_01_of_mem_z4Orbit {g : Z4} {q : Fin 8}
    (hq : (m2Norm5 q 0 0).2.1 = z4Mul (z4Pow z4Z5 4) g) {x : Z4} (hx : x ∈ z4OrbitList g) :
    ∃ w : List Bool, qMu z5 w 0 1 = toZF x := by
  simp only [z4OrbitList, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hx
  obtain ⟨j, hj, rfl⟩ := hx
  let k : Fin 5 := ⟨(j + 1) % 5, Nat.mod_lt _ (by decide)⟩
  obtain ⟨w, hw⟩ := exists_word_qMu_z5_eq k q 0 0
  refine ⟨w, ?_⟩
  have hq' : norm5Elem q 0 0 0 1 = z5 ^ 4 * toZF g := by
    rw [← m2ToMat_norm5]
    change toZF (m2Norm5 q 0 0).2.1 = _
    rw [hq, toZF_mul, toZF_pow, toZF_z5]
  rw [hw, Matrix.smul_apply, smul_eq_mul, hq', ← mul_assoc, ← pow_add, z5_pow_mod,
    toZF_mul, toZF_pow, toZF_z5]
  have hmod : (k.val + 4) % 5 = j := by
    dsimp only [k]; rcases hj with rfl | rfl | rfl | rfl | rfl <;> decide
  rw [hmod]

private lemma exists_word_qMu_z5_01_of_mem_all31List {x : Z4} (hx : x ∈ all31List) :
    ∃ w : List Bool, qMu z5 w 0 1 = toZF x := by
  simp only [all31List, A0List, A1List, A2List, A3List, A4List, List.mem_append,
    List.mem_cons] at hx
  rcases hx with ((((rfl | h0p | h0n) | h1) | h2) | h3) | h4
  · exact ⟨[], by simp [toZF_zero]⟩
  · exact exists_word_qMu_z5_01_of_mem_z4Orbit (q := 6) (by decide) h0p
  · exact exists_word_qMu_z5_01_of_mem_z4Orbit (q := 7) (by decide) h0n
  · exact exists_word_qMu_z5_01_of_mem_z4Orbit (q := 3) (by decide) h1
  · exact exists_word_qMu_z5_01_of_mem_z4Orbit (q := 4) (by decide) h2
  · exact exists_word_qMu_z5_01_of_mem_z4Orbit (q := 5) (by decide) h3
  · exact exists_word_qMu_z5_01_of_mem_z4Orbit (q := 2) (by decide) h4

/-! ### 2. Complex Value Sets $A_r$, Disjointness, and Exact Cardinality $31$ -/

/-- The set of all complex values attained by $\mu_{\zeta_5}(w)_{12}$ over
$w \in \{\mathtt{0}, \mathtt{1}\}^*$. -/
def zetaFiveAllValues : Set ℂ :=
  {z : ℂ | ∃ w : List Bool, qMu (zeta 5) w 0 1 = z}

theorem zetaFiveAllValues_def :
    zetaFiveAllValues = {z : ℂ | ∃ w : List Bool, qMu (zeta 5) w 0 1 = z} := by rfl

/-- The residue-class subset
$A_r = \{\mu_{\zeta_5}(w)_{12} \mid \mu_1(w)_{12} \equiv r \pmod 5,\;
w \in \{\mathtt{0}, \mathtt{1}\}^*\}$ for $r \in \mathbb{Z}/5\mathbb{Z}$. -/
def zetaFiveValSet (r : ZMod 5) : Set ℂ :=
  {z : ℂ | ∃ w : List Bool, (mu w 0 1 : ZMod 5) = r ∧ qMu (zeta 5) w 0 1 = z}

theorem zetaFiveValSet_def (r : ZMod 5) :
    zetaFiveValSet r =
      {z : ℂ | ∃ w : List Bool, (mu w 0 1 : ZMod 5) = r ∧ qMu (zeta 5) w 0 1 = z} := by rfl

private noncomputable def z4ToComplex (x : Z4) : ℂ := zetaFiveToComplex (toZF x)

private lemma z4ToComplex_injective : Function.Injective z4ToComplex :=
  zetaFiveToComplex_injective.comp toZF_injective

private lemma zetaFiveAllValues_eq_image :
    zetaFiveAllValues = z4ToComplex '' {x : Z4 | x ∈ all31List} := by
  ext z
  simp only [zetaFiveAllValues, Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨w, rfl⟩
    obtain ⟨x, hx, hxe⟩ := qMu_z5_entry_mem_all31List w 0 1
    exact ⟨x, hx, by
      rw [z4ToComplex, ← hxe, qMu_zeta_five_eq_map, RingHom.mapMatrix_apply, Matrix.map_apply]⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨w, hw⟩ := exists_word_qMu_z5_01_of_mem_all31List hx
    exact ⟨w, by
      rw [qMu_zeta_five_eq_map, RingHom.mapMatrix_apply, Matrix.map_apply, hw, z4ToComplex]⟩

private lemma list_to_residue_eq (r : ZMod 5) (L : List Z4)
    (hsub : ∀ x ∈ L, x ∈ all31List) (hmod : ∀ x ∈ L, z4Mod5 x = r)
    (hother : ∀ x ∈ all31List, z4Mod5 x = r → x ∈ L) :
    zetaFiveValSet r = z4ToComplex '' {x : Z4 | x ∈ L} := by
  ext z
  simp only [zetaFiveValSet, Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨w, hmu, rfl⟩
    obtain ⟨x, hx, hxe⟩ := qMu_z5_entry_mem_all31List w 0 1
    refine ⟨x, hother x hx ?_, ?_⟩
    · rw [← zetaFiveToZMod5_toZF, ← hxe, zetaFiveToZMod5_qMu, hmu]
    · rw [z4ToComplex, ← hxe, qMu_zeta_five_eq_map, RingHom.mapMatrix_apply, Matrix.map_apply]
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨w, hw⟩ := exists_word_qMu_z5_01_of_mem_all31List (hsub x hx)
    refine ⟨w, ?_, ?_⟩
    · rw [← zetaFiveToZMod5_qMu, hw, zetaFiveToZMod5_toZF, hmod x hx]
    · rw [qMu_zeta_five_eq_map, RingHom.mapMatrix_apply, Matrix.map_apply, hw, z4ToComplex]

private lemma zetaFiveValSet_zero_eq_image :
    zetaFiveValSet 0 = z4ToComplex '' {x : Z4 | x ∈ A0List} :=
  list_to_residue_eq 0 A0List (by decide) A0List_mod5 (by decide)

private lemma zetaFiveValSet_one_eq_image :
    zetaFiveValSet 1 = z4ToComplex '' {x : Z4 | x ∈ A1List} :=
  list_to_residue_eq 1 A1List (by decide) A1List_mod5 (by decide)

private lemma zetaFiveValSet_two_eq_image :
    zetaFiveValSet 2 = z4ToComplex '' {x : Z4 | x ∈ A2List} :=
  list_to_residue_eq 2 A2List (by decide) A2List_mod5 (by decide)

private lemma zetaFiveValSet_three_eq_image :
    zetaFiveValSet 3 = z4ToComplex '' {x : Z4 | x ∈ A3List} :=
  list_to_residue_eq 3 A3List (by decide) A3List_mod5 (by decide)

private lemma zetaFiveValSet_four_eq_image :
    zetaFiveValSet 4 = z4ToComplex '' {x : Z4 | x ∈ A4List} :=
  list_to_residue_eq 4 A4List (by decide) A4List_mod5 (by decide)

private lemma ncard_image_of_nodup_list (L : List Z4) (hn : L.Nodup) :
    (z4ToComplex '' {x : Z4 | x ∈ L}).ncard = L.length := by
  have hset : {x : Z4 | x ∈ L} = (L.toFinset : Set Z4) := by ext x; simp
  rw [hset, Set.ncard_image_of_injective _ z4ToComplex_injective, Set.ncard_coe_finset,
    List.toFinset_card_of_nodup hn]

/-- Over all binary words $w \in \{\mathtt{0}, \mathtt{1}\}^*$, $\mu_{\zeta_5}(w)_{12}$ attains
exactly $31$ distinct complex values. -/
theorem ncard_zetaFiveAllValues : zetaFiveAllValues.ncard = 31 := by
  rw [zetaFiveAllValues_eq_image, ncard_image_of_nodup_list all31List all31List_nodup,
    all31List_length]

/-- Exact cardinality $|A_0| = 11$ (origin plus $10$ decagon vertices). -/
theorem ncard_zetaFiveValSet_zero : (zetaFiveValSet 0).ncard = 11 := by
  rw [zetaFiveValSet_zero_eq_image, ncard_image_of_nodup_list A0List A0List_nodup, A0List_length]

/-- Exact cardinality $|A_1| = 5$. -/
theorem ncard_zetaFiveValSet_one : (zetaFiveValSet 1).ncard = 5 := by
  rw [zetaFiveValSet_one_eq_image, ncard_image_of_nodup_list A1List A1List_nodup, A1List_length]

/-- Exact cardinality $|A_2| = 5$. -/
theorem ncard_zetaFiveValSet_two : (zetaFiveValSet 2).ncard = 5 := by
  rw [zetaFiveValSet_two_eq_image, ncard_image_of_nodup_list A2List A2List_nodup, A2List_length]

/-- Exact cardinality $|A_3| = 5$. -/
theorem ncard_zetaFiveValSet_three : (zetaFiveValSet 3).ncard = 5 := by
  rw [zetaFiveValSet_three_eq_image, ncard_image_of_nodup_list A3List A3List_nodup, A3List_length]

/-- Exact cardinality $|A_4| = 5$. -/
theorem ncard_zetaFiveValSet_four : (zetaFiveValSet 4).ncard = 5 := by
  rw [zetaFiveValSet_four_eq_image, ncard_image_of_nodup_list A4List A4List_nodup, A4List_length]

/-- The full value set is the union of the five residue-class sets $A_0, \dots, A_4$. -/
theorem zetaFiveAllValues_eq_iUnion :
    zetaFiveAllValues = ⋃ r : ZMod 5, zetaFiveValSet r := by
  ext z
  simp only [zetaFiveAllValues, zetaFiveValSet, Set.mem_ofPred_eq, Set.mem_iUnion]
  exact ⟨fun ⟨w, hw⟩ ↦ ⟨(mu w 0 1 : ZMod 5), w, rfl, hw⟩, fun ⟨_, w, _, hw⟩ ↦ ⟨w, hw⟩⟩

/-- The five residue-class sets $A_0, A_1, A_2, A_3, A_4$ are pairwise disjoint. -/
theorem pairwise_disjoint_zetaFiveValSet :
    Pairwise (fun r s : ZMod 5 ↦ Disjoint (zetaFiveValSet r) (zetaFiveValSet s)) := by
  intro r s hrs
  rw [Set.disjoint_left]
  rintro z ⟨w₁, hmu₁, hz₁⟩ ⟨w₂, hmu₂, hz₂⟩
  apply hrs
  rw [← hmu₁, ← hmu₂, ← zetaFiveToZMod5_qMu, ← zetaFiveToZMod5_qMu]
  have h1 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) (qMu_zeta_five_eq_map w₁)
  have h2 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) (qMu_zeta_five_eq_map w₂)
  rw [hz₁, RingHom.mapMatrix_apply, Matrix.map_apply] at h1
  rw [hz₂, RingHom.mapMatrix_apply, Matrix.map_apply] at h2
  rw [zetaFiveToComplex_injective (h1.symm.trans h2)]

/-- Entrywise characterization modulo $5$: for every word $w$, coordinate $(i, j)$, and residue
$r \in \mathbb{Z}/5\mathbb{Z}$, $\mu_1(w)_{ij} \equiv r \pmod 5$ if and only if
$\mu_{\zeta_5}(w)_{ij} \in A_r$. -/
theorem mu_mod_five_iff_mem_zetaFiveValSet (w : List Bool) (i j : Fin 2) (r : ZMod 5) :
    (mu w i j : ZMod 5) = r ↔ qMu (zeta 5) w i j ∈ zetaFiveValSet r := by
  obtain ⟨x, hx, hxe⟩ := qMu_z5_entry_mem_all31List w i j
  have hval : qMu (zeta 5) w i j = zetaFiveToComplex (qMu z5 w i j) := by
    rw [qMu_zeta_five_eq_map, RingHom.mapMatrix_apply, Matrix.map_apply]
  constructor
  · intro hmu
    obtain ⟨u, hu⟩ := exists_word_qMu_z5_01_of_mem_all31List hx
    refine ⟨u, ?_, ?_⟩
    · rw [← zetaFiveToZMod5_qMu, hu, ← hxe, zetaFiveToZMod5_qMu, hmu]
    · rw [qMu_zeta_five_eq_map, RingHom.mapMatrix_apply, Matrix.map_apply, hu, ← hxe, ← hval]
  · rintro ⟨u, hmu_u, hu⟩
    have hEq : qMu z5 u 0 1 = qMu z5 w i j := zetaFiveToComplex_injective (by
      rw [← hval, ← hu, qMu_zeta_five_eq_map, RingHom.mapMatrix_apply, Matrix.map_apply])
    rw [← zetaFiveToZMod5_qMu, ← hEq, zetaFiveToZMod5_qMu, hmu_u]

/-! ### 3. Regular Pentagons and Regular Decagon Geometry (Figure 2) -/

/-- The set of $n$ vertices of a regular $n$-gon centered at the origin of radius $R$ with
initial angle $\theta_0$: $\{R \cdot e^{i(\theta_0 + 2\pi m / n)} \mid m \in \mathrm{Fin}\, n\}$. -/
noncomputable def regularPolygonVertices (n : ℕ) (R θ₀ : ℝ) : Set ℂ :=
  {z : ℂ | ∃ m : Fin n,
    z = (R : ℂ) * Complex.exp (((θ₀ + 2 * Real.pi * (m.val : ℝ) / (n : ℝ)) : ℝ) * Complex.I)}

theorem regularPolygonVertices_def (n : ℕ) (R θ₀ : ℝ) :
    regularPolygonVertices n R θ₀ =
      {z : ℂ | ∃ m : Fin n,
        z = (R : ℂ) *
          Complex.exp (((θ₀ + 2 * Real.pi * (m.val : ℝ) / (n : ℝ)) : ℝ) * Complex.I)} := by
  rfl

/-- If $R > 0$, the origin $0$ is not a vertex of `regularPolygonVertices n R θ₀`. -/
theorem zero_not_mem_regularPolygonVertices {n : ℕ} {R θ₀ : ℝ} (hR : 0 < R) :
    (0 : ℂ) ∉ regularPolygonVertices n R θ₀ := by
  rintro ⟨m, hm⟩
  have hR' : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  exact mul_ne_zero hR' (Complex.exp_ne_zero _) hm.symm

private lemma exp_two_pi_mul_div_five (j : ℕ) :
    Complex.exp (((2 * Real.pi * (j : ℝ) / (5 : ℝ)) : ℝ) * Complex.I) = zeta 5 ^ j := by
  rw [zeta_def, ← Complex.exp_nat_mul]
  congr 1; push_cast; ring

private lemma zeta_five_pow_eq_exp (n : ℕ) :
    zeta 5 ^ n = Complex.exp (((2 * Real.pi * (n : ℝ) / 5 : ℝ)) * Complex.I) :=
  (exp_two_pi_mul_div_five n).symm

private lemma exp_add_real_mul_I (a b : ℝ) :
    Complex.exp (((a + b : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((a : ℂ) * Complex.I) * Complex.exp ((b : ℂ) * Complex.I) := by
  rw [← Complex.exp_add]; congr 1; push_cast; ring

private lemma zeta_five_sq_add_cube :
    zeta 5 ^ 2 + zeta 5 ^ 3 = -(((1 + Real.sqrt 5) / 2 : ℝ) : ℂ) := by
  have h2 : zeta 5 ^ 2 = Complex.exp (((4 * Real.pi / 5 : ℝ) : ℂ) * Complex.I) := by
    rw [zeta_five_pow_eq_exp 2]; congr 1; push_cast; ring
  have h3 : zeta 5 ^ 3 = Complex.exp (((-(4 * Real.pi / 5) : ℝ) : ℂ) * Complex.I) := by
    rw [zeta_five_pow_eq_exp 3]
    have hper : ((2 * Real.pi * ((3 : ℕ) : ℝ) / 5 : ℝ) : ℂ) * Complex.I =
        ((-(4 * Real.pi / 5) : ℝ) : ℂ) * Complex.I + 2 * Real.pi * Complex.I := by
      push_cast; ring
    rw [hper, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hcos : Real.cos (4 * Real.pi / 5) = -((1 + Real.sqrt 5) / 4) := by
    have h45 : 4 * Real.pi / 5 = Real.pi - Real.pi / 5 := by ring
    rw [h45, Real.cos_pi_sub, Real.cos_pi_div_five]
  rw [h2, h3, Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg, hcos]
  push_cast; ring

private lemma zeta_five_sub_pow_four :
    zeta 5 - zeta 5 ^ 4 =
      ((2 * Real.sin (2 * Real.pi / 5) : ℝ) : ℂ) *
        Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by
  have h1 : zeta 5 = Complex.exp (((2 * Real.pi / 5 : ℝ) : ℂ) * Complex.I) := by
    simpa using zeta_five_pow_eq_exp 1
  have h4 : zeta 5 ^ 4 = Complex.exp (((-(2 * Real.pi / 5) : ℝ) : ℂ) * Complex.I) := by
    rw [zeta_five_pow_eq_exp 4]
    have hper : ((2 * Real.pi * ((4 : ℕ) : ℝ) / 5 : ℝ) : ℂ) * Complex.I =
        ((-(2 * Real.pi / 5) : ℝ) : ℂ) * Complex.I + 2 * Real.pi * Complex.I := by
      push_cast; ring
    rw [hper, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hpi2 : Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two,
      Real.sin_pi_div_two]
    simp
  rw [h4, h1, hpi2, Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
  push_cast; ring

private lemma image_z4OrbitList (g : Z4) :
    z4ToComplex '' {x : Z4 | x ∈ z4OrbitList g} =
      {z : ℂ | ∃ m : Fin 5, z = zeta 5 ^ m.val * z4ToComplex g} := by
  ext z
  simp only [Set.mem_image, Set.mem_ofPred_eq, z4OrbitList, List.mem_map, List.mem_cons,
    List.not_mem_nil, or_false]
  constructor
  · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩
    have hj5 : j < 5 := by rcases hj with rfl | rfl | rfl | rfl | rfl <;> decide
    refine ⟨⟨j, hj5⟩, ?_⟩
    rw [z4ToComplex, toZF_mul, toZF_pow, toZF_z5, map_mul, map_pow, zetaFiveToComplex_z5,
      z4ToComplex]
  · rintro ⟨m, rfl⟩
    refine ⟨z4Mul (z4Pow z4Z5 m.val) g, ⟨m.val, ?_, rfl⟩, ?_⟩
    · have := m.isLt; omega
    · rw [z4ToComplex, toZF_mul, toZF_pow, toZF_z5, map_mul, map_pow, zetaFiveToComplex_z5,
        z4ToComplex]

/-- The set $A_1$ (`zetaFiveValSet 1`) consists of the $5$ vertices of a regular pentagon of
radius $1$ (with initial angle $0$). -/
theorem zetaFiveValSet_one_eq_pentagon :
    zetaFiveValSet 1 = regularPolygonVertices 5 1 0 := by
  rw [zetaFiveValSet_one_eq_image, A1List, image_z4OrbitList, regularPolygonVertices_def]
  have hg : z4ToComplex z4One = 1 := by rw [z4ToComplex, toZF_one, map_one]
  ext z
  simp only [Set.mem_ofPred_eq, hg, mul_one, zero_add, Complex.ofReal_one, one_mul,
    Nat.cast_ofNat]
  exact exists_congr fun m ↦ by rw [exp_two_pi_mul_div_five]

/-- The set $A_4$ (`zetaFiveValSet 4`) consists of the $5$ vertices of a regular pentagon of
radius $1$ (with initial angle $\pi$). -/
theorem zetaFiveValSet_four_eq_pentagon :
    zetaFiveValSet 4 = regularPolygonVertices 5 1 Real.pi := by
  rw [zetaFiveValSet_four_eq_image, A4List, image_z4OrbitList, regularPolygonVertices_def]
  have hg : z4ToComplex (z4Neg z4One) = -1 := by
    rw [z4ToComplex, toZF_neg, toZF_one, map_neg, map_one]
  ext z
  simp only [Set.mem_ofPred_eq, hg, mul_neg, mul_one, Complex.ofReal_one, one_mul, Nat.cast_ofNat]
  refine exists_congr fun m ↦ ?_
  rw [exp_add_real_mul_I, Complex.exp_pi_mul_I, exp_two_pi_mul_div_five]
  constructor <;> rintro rfl <;> ring

/-- The set $A_2$ (`zetaFiveValSet 2`) consists of the $5$ vertices of a regular pentagon of
radius $\varphi = (1 + \sqrt{5}) / 2$ (with initial angle $\pi$). -/
theorem zetaFiveValSet_two_eq_pentagon :
    zetaFiveValSet 2 = regularPolygonVertices 5 ((1 + Real.sqrt 5) / 2) Real.pi := by
  rw [zetaFiveValSet_two_eq_image, A2List, image_z4OrbitList, regularPolygonVertices_def]
  have hg : z4ToComplex z4Gen2 = -(((1 + Real.sqrt 5) / 2 : ℝ) : ℂ) := by
    rw [z4ToComplex, z4Gen2, toZF_add, toZF_pow, toZF_pow, toZF_z5, map_add, map_pow, map_pow,
      zetaFiveToComplex_z5, zeta_five_sq_add_cube]
  ext z
  simp only [Set.mem_ofPred_eq, hg, Nat.cast_ofNat]
  refine exists_congr fun m ↦ ?_
  rw [exp_add_real_mul_I, Complex.exp_pi_mul_I, exp_two_pi_mul_div_five]
  constructor <;> rintro rfl <;> ring

/-- The set $A_3$ (`zetaFiveValSet 3`) consists of the $5$ vertices of a regular pentagon of
radius $\varphi = (1 + \sqrt{5}) / 2$ (with initial angle $0$). -/
theorem zetaFiveValSet_three_eq_pentagon :
    zetaFiveValSet 3 = regularPolygonVertices 5 ((1 + Real.sqrt 5) / 2) 0 := by
  rw [zetaFiveValSet_three_eq_image, A3List, image_z4OrbitList, regularPolygonVertices_def]
  have hg : z4ToComplex (z4Neg z4Gen2) = (((1 + Real.sqrt 5) / 2 : ℝ) : ℂ) := by
    rw [z4ToComplex, toZF_neg, map_neg, z4Gen2, toZF_add, toZF_pow, toZF_pow, toZF_z5, map_add,
      map_pow, map_pow, zetaFiveToComplex_z5, zeta_five_sq_add_cube, neg_neg]
  ext z
  simp only [Set.mem_ofPred_eq, hg, zero_add, Nat.cast_ofNat]
  refine exists_congr fun m ↦ ?_
  rw [exp_two_pi_mul_div_five]
  constructor <;> rintro rfl <;> ring

/-- The regular decagon radius $2\sin(2\pi/5)$ is strictly positive. -/
theorem decagonRadius_pos : 0 < 2 * Real.sin (2 * Real.pi / 5) := by
  have hsin : 0 < Real.sin (2 * Real.pi / 5) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  linarith

/-- The set $A_0$ (`zetaFiveValSet 0`) consists of the origin $0$ together with the $10$ vertices
of a regular decagon of radius $2\sin(2\pi/5)$ (with initial angle $\pi/2$). -/
theorem zetaFiveValSet_zero_eq_decagon :
    zetaFiveValSet 0 =
      insert 0 (regularPolygonVertices 10 (2 * Real.sin (2 * Real.pi / 5)) (Real.pi / 2)) := by
  rw [zetaFiveValSet_zero_eq_image, A0List, regularPolygonVertices_def]
  have h0 : z4ToComplex z4Zero = 0 := by rw [z4ToComplex, toZF_zero, map_zero]
  have hg : z4ToComplex z4Gen0 =
      ((2 * Real.sin (2 * Real.pi / 5) : ℝ) : ℂ) *
        Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by
    rw [z4ToComplex, z4Gen0, toZF_sub, toZF_pow, toZF_z5, map_sub, map_pow,
      zetaFiveToComplex_z5, zeta_five_sub_pow_four]
  have hgn : z4ToComplex (z4Neg z4Gen0) = -z4ToComplex z4Gen0 := by
    rw [z4ToComplex, toZF_neg, map_neg, z4ToComplex]
  have hsplit : z4ToComplex '' {x : Z4 |
      x ∈ (z4Zero :: (z4OrbitList z4Gen0 ++ z4OrbitList (z4Neg z4Gen0)))} =
      insert 0 ((z4ToComplex '' {x | x ∈ z4OrbitList z4Gen0}) ∪
        (z4ToComplex '' {x | x ∈ z4OrbitList (z4Neg z4Gen0)})) := by
    ext z
    simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_union, Set.mem_ofPred_eq,
      List.mem_cons, List.mem_append]
    constructor
    · rintro ⟨x, rfl | hx | hx, rfl⟩
      · exact Or.inl h0
      · exact Or.inr (Or.inl ⟨x, hx, rfl⟩)
      · exact Or.inr (Or.inr ⟨x, hx, rfl⟩)
    · rintro (rfl | ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
      · exact ⟨z4Zero, Or.inl rfl, h0⟩
      · exact ⟨x, Or.inr (Or.inl hx), rfl⟩
      · exact ⟨x, Or.inr (Or.inr hx), rfl⟩
  rw [hsplit, image_z4OrbitList, image_z4OrbitList]
  congr 1
  ext z
  simp only [Set.mem_union, Set.mem_ofPred_eq, hgn, hg, Nat.cast_ofNat]
  constructor
  · rintro (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · refine ⟨⟨2 * j.val, by omega⟩, ?_⟩
      rw [exp_add_real_mul_I]
      have harg : ((2 * Real.pi * ((2 * j.val : ℕ) : ℝ) / (10 : ℝ) : ℝ) : ℂ) * Complex.I =
          ((2 * Real.pi * (j.val : ℝ) / (5 : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      change _ = _ * (_ * Complex.exp (((2 * Real.pi * ((2 * j.val : ℕ) : ℝ) / (10 : ℝ) :
        ℝ) : ℂ) * Complex.I))
      rw [harg, exp_two_pi_mul_div_five]; ring
    · let m : Fin 10 := ⟨(2 * j.val + 5) % 10, Nat.mod_lt _ (by decide)⟩
      refine ⟨m, ?_⟩
      have hm_eq : (m.val : ℝ) = (2 * (j.val : ℝ) + 5) - (if j.val < 3 then 0 else 10) := by
        dsimp only [m]; split_ifs with hlt
        · have : (2 * j.val + 5) % 10 = 2 * j.val + 5 := Nat.mod_eq_of_lt (by omega)
          rw [this]; push_cast; ring
        · have hj := j.isLt
          have : (2 * j.val + 5) % 10 = 2 * j.val + 5 - 10 := by omega
          rw [this, Nat.cast_sub (by omega)]; push_cast; ring
      have hexp :
          Complex.exp (((Real.pi / 2 + 2 * Real.pi * (m.val : ℝ) / (10 : ℝ) : ℝ) : ℂ) *
            Complex.I) =
            -Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) * zeta 5 ^ j.val := by
        rw [hm_eq]
        split_ifs
        · have ha : (((Real.pi / 2 + 2 * Real.pi * (2 * (j.val : ℝ) + 5 - 0) / (10 : ℝ) :
              ℝ) : ℂ) * Complex.I) =
              ((Real.pi / 2 : ℝ) : ℂ) * Complex.I + Real.pi * Complex.I +
                ((2 * Real.pi * (j.val : ℝ) / (5 : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
          rw [ha, Complex.exp_add, Complex.exp_add, Complex.exp_pi_mul_I,
            exp_two_pi_mul_div_five]; ring
        · have ha : (((Real.pi / 2 + 2 * Real.pi * (2 * (j.val : ℝ) + 5 - 10) / (10 : ℝ) :
              ℝ) : ℂ) * Complex.I) + 2 * Real.pi * Complex.I =
              ((Real.pi / 2 : ℝ) : ℂ) * Complex.I + Real.pi * Complex.I +
                ((2 * Real.pi * (j.val : ℝ) / (5 : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
          have hstep := congrArg Complex.exp ha
          rw [Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one, Complex.exp_add, Complex.exp_add,
            Complex.exp_pi_mul_I, exp_two_pi_mul_div_five] at hstep
          rw [hstep]; ring
      rw [hexp]; ring
  · rintro ⟨m, rfl⟩
    by_cases hev : m.val % 2 = 0
    · left
      refine ⟨⟨m.val / 2, by omega⟩, ?_⟩
      have hm2 : (m.val : ℝ) = 2 * ((m.val / 2 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : m.val = 2 * (m.val / 2))
      rw [exp_add_real_mul_I, hm2]
      have harg : ((2 * Real.pi * (2 * ((m.val / 2 : ℕ) : ℝ)) / (10 : ℝ) : ℝ) : ℂ) * Complex.I =
          ((2 * Real.pi * ((m.val / 2 : ℕ) : ℝ) / (5 : ℝ) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, exp_two_pi_mul_div_five]; ring
    · right
      let j : Fin 5 := ⟨((m.val + 5) % 10) / 2, by omega⟩
      refine ⟨j, ?_⟩
      have hrel : (m.val : ℝ) = 2 * (j.val : ℝ) + 5 - (if m.val < 5 then 10 else 0) := by
        dsimp only [j]; split_ifs with hlt
        · have : 2 * (((m.val + 5) % 10) / 2) = m.val + 5 := by omega
          have hcast : (2 : ℝ) * (((m.val + 5) % 10 / 2 : ℕ) : ℝ) = (m.val : ℝ) + 5 := by
            exact_mod_cast this
          linarith
        · have hm := m.isLt
          have : 2 * (((m.val + 5) % 10) / 2) + 5 = m.val := by omega
          have hcast : (2 : ℝ) * (((m.val + 5) % 10 / 2 : ℕ) : ℝ) + 5 = (m.val : ℝ) := by
            exact_mod_cast this
          linarith
      rw [hrel]
      split_ifs
      · have ha : (((Real.pi / 2 + 2 * Real.pi * (2 * (j.val : ℝ) + 5 - 10) / (10 : ℝ) :
            ℝ) : ℂ) * Complex.I) + 2 * Real.pi * Complex.I =
            ((Real.pi / 2 : ℝ) : ℂ) * Complex.I + Real.pi * Complex.I +
              ((2 * Real.pi * (j.val : ℝ) / (5 : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        have hstep := congrArg Complex.exp ha
        rw [Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one, Complex.exp_add, Complex.exp_add,
          Complex.exp_pi_mul_I, exp_two_pi_mul_div_five] at hstep
        rw [hstep]; ring
      · have ha : (((Real.pi / 2 + 2 * Real.pi * (2 * (j.val : ℝ) + 5 - 0) / (10 : ℝ) :
            ℝ) : ℂ) * Complex.I) =
            ((Real.pi / 2 : ℝ) : ℂ) * Complex.I + Real.pi * Complex.I +
              ((2 * Real.pi * (j.val : ℝ) / (5 : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [ha, Complex.exp_add, Complex.exp_add, Complex.exp_pi_mul_I,
          exp_two_pi_mul_div_five]; ring

/-! ### 4. Complete Remark 2.4 Finite-Group Dichotomy -/

private lemma infinite_qMuNormalizedMonoid_six : Infinite (qMuNormalizedMonoid 6) := by
  refine Infinite.of_injective (fun n : ℕ ↦
    (⟨qMuNormalized 6 (List.replicate n false),
      qMuNormalized_mem_qMuNormalizedMonoid 6 (List.replicate n false)⟩ :
      qMuNormalizedMonoid 6)) ?_
  intro m n hmn
  have hmat : qMuNormalized 6 (List.replicate m false) =
      qMuNormalized 6 (List.replicate n false) := congrArg Subtype.val hmn
  have h10 (r : ℕ) : qMuNormalized 6 (List.replicate r false) 1 0 = (r : ℂ) := by
    have hq := qMu_eq_zeta_smul_qMuNormalized 6 (List.replicate r false)
    have h6 := qMu_zeta_six (List.replicate r false)
    have hcnt : countOne (List.replicate r false) = 0 := by
      rw [countOne_eq_count_true, List.count_replicate]; simp
    have hne : zeta 6 ^ (r + 0) ≠ 0 := pow_ne_zero _ (zeta_ne_zero 6)
    have hmul : zeta 6 ^ (r + 0) * qMuNormalized 6 (List.replicate r false) 1 0 =
        zeta 6 ^ (r + 0) * (r : ℂ) := by
      have hq10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 1 0) (hq.symm.trans h6)
      simpa [hcnt, List.length_replicate] using hq10
    exact mul_left_cancel₀ hne hmul
  have hcast : (m : ℂ) = (n : ℂ) := by rw [← h10 m, ← h10 n, hmat]
  exact_mod_cast hcast

/-- For $k \ge 1$, the monoid `qMuMonoid k` generated by $\mu_{\zeta_k}(\mathtt{0})$ and
$\mu_{\zeta_k}(\mathtt{1})$ is a finite group if and only if $k \in \{2, 3, 4, 5\}$. -/
theorem isFiniteGroupSubmonoid_qMuMonoid_iff {k : ℕ} (hk : 1 ≤ k) :
    IsFiniteGroupSubmonoid (qMuMonoid k) ↔ k ∈ ({2, 3, 4, 5} : Set ℕ) := by
  constructor
  · intro hfin
    by_cases h1 : k = 1
    · subst h1; exact absurd hfin not_isFiniteGroupSubmonoid_qMuMonoid_one
    · by_cases h6 : k = 6
      · subst h6; exact absurd hfin not_isFiniteGroupSubmonoid_qMuMonoid_six
      · by_cases h7 : 7 ≤ k
        · exact absurd hfin (not_isFiniteGroupSubmonoid_qMuMonoid_of_ge_seven h7)
        · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; omega
  · intro hmem
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · exact isFiniteGroupSubmonoid_qMuMonoid_two.2
    · exact isFiniteGroupSubmonoid_qMuMonoid_three.2
    · exact isFiniteGroupSubmonoid_qMuMonoid_four.2
    · exact isFiniteGroupSubmonoid_qMuMonoid_five.2

/-- For $k \ge 1$, the normalized monoid `qMuNormalizedMonoid k` generated by
$\zeta_k^{-1}\mu_{\zeta_k}(\mathtt{0})$ and $\zeta_k^{-2}\mu_{\zeta_k}(\mathtt{1})$ is a finite
group if and only if $k \in \{2, 3, 4, 5\}$. -/
theorem isFiniteGroupSubmonoid_qMuNormalizedMonoid_iff {k : ℕ} (hk : 1 ≤ k) :
    IsFiniteGroupSubmonoid (qMuNormalizedMonoid k) ↔ k ∈ ({2, 3, 4, 5} : Set ℕ) := by
  constructor
  · intro hfin
    by_cases h1 : k = 1
    · subst h1
      exact absurd hfin (isFiniteGroupSubmonoid_of_infinite infinite_qMuMonoid_one.1)
    · by_cases h6 : k = 6
      · subst h6
        exact absurd hfin (isFiniteGroupSubmonoid_of_infinite infinite_qMuNormalizedMonoid_six)
      · by_cases h7 : 7 ≤ k
        · exact absurd hfin (isFiniteGroupSubmonoid_of_infinite
            (infinite_qMuMonoid_of_ge_seven h7).1)
        · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; omega
  · intro hmem
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · exact isFiniteGroupSubmonoid_qMuMonoid_two.1
    · exact isFiniteGroupSubmonoid_qMuMonoid_three.1
    · exact isFiniteGroupSubmonoid_qMuMonoid_four.1
    · exact isFiniteGroupSubmonoid_qMuMonoid_five.1

end Papers.arxiv_2212_09852
