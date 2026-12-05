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

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Papers.arxiv_2212_09852.ModularMonoids

import Mathlib.Tactic.FinCases

/-!
# Case $k = 4$: Special Linear Group $\mathrm{SL}_2(\mathbb{F}_3)$ and Entrywise Congruences mod $4$

This module formalizes in Lean under standard Lean axioms the $k = 4$ case of Remark 2.4
(`qmarkoff.tex`, lines 531–534, 538, 551–558) from Sébastien Labbé,
Mélodie Lapointe, and Wolfgang Steiner, *A $q$-analog of the Markoff injectivity conjecture holds*
(`arXiv:2212.09852v4`).

Using a unified semidirect normal form $Q_8 \rtimes C_3$ realized simultaneously on
`qMuNormalizedMonoid 4` (over $\mathbb{C}$ at $\zeta_4 = i$), on $\mathrm{SL}_2(\mathbb{F}_3)$
(over `ZMod 3`), and on the classical Markoff reduction modulo $4$ (over `ZMod 4`), we establish
the monoid isomorphism `qMuNormalizedMonoid 4 ≃* Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)`,
deduce that both `qMuNormalizedMonoid 4` and `qMuMonoid 4` are finite groups, and prove all three
entrywise equivalences characterizing $\mu_1(w)_{ij} \bmod 4$ via $\mu_i(w)_{ij}$.

## Main declarations

- **Special linear group isomorphism and finiteness**:
  `qMuNormalizedMonoid_four_equiv`, `isFiniteGroupSubmonoid_qMuMonoid_four`.
- **Entrywise characterization modulo $4$**:
  `mu_mod_four_eq_zero_iff_qMu_zeta_four`, `mu_mod_four_odd_iff_qMu_zeta_four`,
  `mu_mod_four_eq_two_iff_qMu_zeta_four`.

## Source correspondence

- `qmarkoff.tex`, Section 2 (Remark 2.4, lines 531–534, 538,
  551–558).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2212_09852

/-! ### 1. Unified Semidirect Normal Form $Q_8 \rtimes C_3$ -/

private abbrev Idx24 := Bool × Fin 4 × Fin 3

private def one24 : Idx24 := (false, 0, 0)

private def epsSign {R : Type*} [CommRing R] (eps : R) (b : Bool) : R :=
  cond b eps 1

private lemma epsSign_xor {R : Type*} [CommRing R] {eps : R} (heps : eps * eps = 1)
    (a b : Bool) : epsSign eps (xor a b) = epsSign eps a * epsSign eps b := by
  cases a <;> cases b <;> simp [epsSign, heps]

private def basisMat {R : Type*} [CommRing R] (J1 J2 J3 : Matrix (Fin 2) (Fin 2) R) :
    Fin 4 → Matrix (Fin 2) (Fin 2) R
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => J1
  | ⟨2, _⟩ => J2
  | ⟨3, _⟩ => J3

private def cPow {R : Type*} [CommRing R] (C : Matrix (Fin 2) (Fin 2) R) :
    Fin 3 → Matrix (Fin 2) (Fin 2) R
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => C
  | ⟨2, _⟩ => C * C

private def qMul (q1 q2 : Fin 4) : Bool × Fin 4 :=
  match q1.val, q2.val with
  | 0, _ => (false, q2)
  | _, 0 => (false, q1)
  | 1, 1 => (true, 0)
  | 2, 2 => (true, 0)
  | 3, 3 => (true, 0)
  | 1, 2 => (false, 3)
  | 2, 1 => (true, 3)
  | 2, 3 => (false, 1)
  | 3, 2 => (true, 1)
  | 3, 1 => (false, 2)
  | 1, 3 => (true, 2)
  | _, _ => (false, 0)

private def conj1 : Fin 4 → Bool × Fin 4
  | ⟨0, _⟩ => (false, 0)
  | ⟨1, _⟩ => (false, 2)
  | ⟨2, _⟩ => (true, 3)
  | ⟨3, _⟩ => (true, 1)

private def conjPow : Fin 3 → Fin 4 → Bool × Fin 4
  | ⟨0, _⟩, q => (false, q)
  | ⟨1, _⟩, q => conj1 q
  | ⟨2, _⟩, q =>
    let p := conj1 q
    let p' := conj1 p.2
    (xor p.1 p'.1, p'.2)

private def mul24 (x y : Idx24) : Idx24 :=
  let (s1, q1, c1) := x
  let (s2, q2, c2) := y
  let (t1, q2') := conjPow c1 q2
  let (t2, q3) := qMul q1 q2'
  (xor (xor (xor s1 s2) t1) t2, q3, c1 + c2)

private def eval24 {R : Type*} [CommRing R] (eps : R)
    (C J1 J2 J3 : Matrix (Fin 2) (Fin 2) R) (x : Idx24) : Matrix (Fin 2) (Fin 2) R :=
  epsSign eps x.1 • (basisMat J1 J2 J3 x.2.1 * cPow C x.2.2)

private lemma eval24_one {R : Type*} [CommRing R] (eps : R)
    (C J1 J2 J3 : Matrix (Fin 2) (Fin 2) R) :
    eval24 eps C J1 J2 J3 one24 = 1 := by
  simp [eval24, one24, epsSign, basisMat, cPow]

private lemma basisMat_mul {R : Type*} [CommRing R] {eps : R}
    {J1 J2 J3 : Matrix (Fin 2) (Fin 2) R}
    (heps : eps * eps = 1)
    (hJ1 : J1 * J1 = eps • 1) (hJ2 : J2 * J2 = eps • 1) (hJ3 : J3 * J3 = eps • 1)
    (h12 : J1 * J2 = J3) (h21 : J2 * J1 = eps • J3) (q1 q2 : Fin 4) :
    basisMat J1 J2 J3 q1 * basisMat J1 J2 J3 q2 =
      epsSign eps (qMul q1 q2).1 • basisMat J1 J2 J3 (qMul q1 q2).2 := by
  have h13 : J1 * J3 = eps • J2 := by
    rw [← h12, ← Matrix.mul_assoc, hJ1, smul_mul_assoc, one_mul]
  have h31 : J3 * J1 = J2 := by
    have h : eps • (J3 * J1) = eps • J2 := by
      rw [← smul_mul_assoc, ← h21, Matrix.mul_assoc, hJ1, mul_smul_comm, mul_one]
    simpa [smul_smul, heps] using congrArg (eps • ·) h
  have h23 : J2 * J3 = J1 := by
    have h : eps • (J2 * J3) = eps • J1 := by
      rw [← mul_smul_comm, ← h21, ← Matrix.mul_assoc, hJ2, smul_mul_assoc, one_mul]
    simpa [smul_smul, heps] using congrArg (eps • ·) h
  have h32 : J3 * J2 = eps • J1 := by
    rw [← h12, Matrix.mul_assoc, hJ2, mul_smul_comm, mul_one]
  fin_cases q1 <;> fin_cases q2 <;>
    simp [basisMat, qMul, epsSign, hJ1, hJ2, hJ3, h12, h21, h13, h31, h23, h32]

private lemma c_mul_basisMat {R : Type*} [CommRing R] {eps : R}
    {C J1 J2 J3 : Matrix (Fin 2) (Fin 2) R}
    (hCJ1 : C * J1 = J2 * C) (hCJ2 : C * J2 = (eps • J3) * C)
    (hCJ3 : C * J3 = (eps • J1) * C) (q : Fin 4) :
    C * basisMat J1 J2 J3 q =
      (epsSign eps (conj1 q).1 • basisMat J1 J2 J3 (conj1 q).2) * C := by
  fin_cases q <;> simp [basisMat, conj1, epsSign, hCJ1, hCJ2, hCJ3]

private lemma cPow_mul_basisMat {R : Type*} [CommRing R] {eps : R}
    {C J1 J2 J3 : Matrix (Fin 2) (Fin 2) R}
    (heps : eps * eps = 1)
    (hCJ1 : C * J1 = J2 * C) (hCJ2 : C * J2 = (eps • J3) * C)
    (hCJ3 : C * J3 = (eps • J1) * C) (c : Fin 3) (q : Fin 4) :
    cPow C c * basisMat J1 J2 J3 q =
      (epsSign eps (conjPow c q).1 • basisMat J1 J2 J3 (conjPow c q).2) * cPow C c := by
  fin_cases c
  · simp [cPow, conjPow, epsSign]
  · simpa [cPow, conjPow] using c_mul_basisMat hCJ1 hCJ2 hCJ3 q
  · change C * C * basisMat J1 J2 J3 q = _
    rw [Matrix.mul_assoc, c_mul_basisMat hCJ1 hCJ2 hCJ3 q, ← Matrix.mul_assoc,
      mul_smul_comm, smul_mul_assoc, c_mul_basisMat hCJ1 hCJ2 hCJ3 (conj1 q).2,
      Matrix.mul_assoc, ← smul_mul_assoc, smul_smul, ← epsSign_xor heps]
    rfl

private lemma cPow_mul {R : Type*} [CommRing R] {C : Matrix (Fin 2) (Fin 2) R}
    (hC3 : C * C * C = 1) (c1 c2 : Fin 3) :
    cPow C c1 * cPow C c2 = cPow C (c1 + c2) := by
  have hC3' : C * (C * C) = 1 := by rw [← Matrix.mul_assoc, hC3]
  have hC4 : C * C * (C * C) = C := by rw [← Matrix.mul_assoc, hC3, one_mul]
  fin_cases c1 <;> fin_cases c2 <;> simp [cPow, hC3, hC3', hC4]

private lemma eval24_mul {R : Type*} [CommRing R] {eps : R}
    {C J1 J2 J3 : Matrix (Fin 2) (Fin 2) R}
    (heps : eps * eps = 1) (hC3 : C * C * C = 1)
    (hJ1 : J1 * J1 = eps • 1) (hJ2 : J2 * J2 = eps • 1) (hJ3 : J3 * J3 = eps • 1)
    (h12 : J1 * J2 = J3) (h21 : J2 * J1 = eps • J3)
    (hCJ1 : C * J1 = J2 * C) (hCJ2 : C * J2 = (eps • J3) * C)
    (hCJ3 : C * J3 = (eps • J1) * C) (x y : Idx24) :
    eval24 eps C J1 J2 J3 (mul24 x y) =
      eval24 eps C J1 J2 J3 x * eval24 eps C J1 J2 J3 y := by
  rcases x with ⟨s1, q1, c1⟩
  rcases y with ⟨s2, q2, c2⟩
  dsimp only [mul24, eval24]
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, Matrix.mul_assoc,
    ← Matrix.mul_assoc (cPow C c1), cPow_mul_basisMat heps hCJ1 hCJ2 hCJ3 c1 q2,
    Matrix.mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul,
    ← Matrix.mul_assoc (basisMat J1 J2 J3 q1),
    basisMat_mul heps hJ1 hJ2 hJ3 h12 h21 q1 (conjPow c1 q2).2,
    smul_mul_assoc, smul_smul, cPow_mul hC3 c1 c2,
    epsSign_xor heps, epsSign_xor heps, epsSign_xor heps]

/-! ### 2. Bijective Representation on $\mathrm{SL}_2(\mathbb{F}_3)$ -/

private def c3 : Matrix (Fin 2) (Fin 2) (ZMod 3) := Matrix.of ![![1, 2], ![0, 1]]
private def j1_3 : Matrix (Fin 2) (Fin 2) (ZMod 3) := Matrix.of ![![0, 2], ![1, 0]]
private def j2_3 : Matrix (Fin 2) (Fin 2) (ZMod 3) := Matrix.of ![![2, 1], ![1, 1]]
private def j3_3 : Matrix (Fin 2) (Fin 2) (ZMod 3) := Matrix.of ![![2, 2], ![2, 1]]

private def toSL3Mat (x : Idx24) : Matrix (Fin 2) (Fin 2) (ZMod 3) :=
  eval24 (-1 : ZMod 3) c3 j1_3 j2_3 j3_3 x

private lemma toSL3Mat_one : toSL3Mat one24 = 1 :=
  eval24_one (-1 : ZMod 3) c3 j1_3 j2_3 j3_3

private lemma toSL3Mat_mul (x y : Idx24) :
    toSL3Mat (mul24 x y) = toSL3Mat x * toSL3Mat y :=
  eval24_mul (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) x y

private lemma det_toSL3Mat (x : Idx24) : (toSL3Mat x).det = 1 := by
  rcases x with ⟨s, q, c⟩
  dsimp only [toSL3Mat, eval24]
  rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_mul]
  have hs : epsSign (-1 : ZMod 3) s ^ 2 = 1 := by cases s <;> decide
  have hq : (basisMat j1_3 j2_3 j3_3 q).det = 1 := by fin_cases q <;> decide
  have hc : (cPow c3 c).det = 1 := by fin_cases c <;> decide
  rw [hs, hq, hc, one_mul, one_mul]

private def toSL3 (x : Idx24) : Matrix.SpecialLinearGroup (Fin 2) (ZMod 3) :=
  ⟨toSL3Mat x, det_toSL3Mat x⟩

private lemma toSL3_one : toSL3 one24 = 1 := Subtype.ext toSL3Mat_one

private lemma toSL3_mul (x y : Idx24) : toSL3 (mul24 x y) = toSL3 x * toSL3 y :=
  Subtype.ext (toSL3Mat_mul x y)

private def ofSL3 (M : Matrix (Fin 2) (Fin 2) (ZMod 3)) : Idx24 :=
  match (M 0 0).val, (M 1 0).val with
  | 1, 0 => (false, 0, ⟨(-M 0 1).val, ZMod.val_lt _⟩)
  | 2, 0 => (true, 0, ⟨(M 0 1).val, ZMod.val_lt _⟩)
  | 0, 1 => (false, 1, ⟨(-M 1 1).val, ZMod.val_lt _⟩)
  | 0, 2 => (true, 1, ⟨(M 1 1).val, ZMod.val_lt _⟩)
  | 2, 1 => (false, 2, ⟨(1 - M 1 1).val, ZMod.val_lt _⟩)
  | 1, 2 => (true, 2, ⟨(M 1 1 + 1).val, ZMod.val_lt _⟩)
  | 2, 2 => (false, 3, ⟨(M 0 1 + 1).val, ZMod.val_lt _⟩)
  | 1, 1 => (true, 3, ⟨(1 - M 0 1).val, ZMod.val_lt _⟩)
  | _, _ => one24

private lemma ofSL3_toSL3Mat (x : Idx24) : ofSL3 (toSL3Mat x) = x := by
  rcases x with ⟨s, q, c⟩
  cases s <;> fin_cases q <;> fin_cases c <;> decide

private lemma toSL3Mat_ofSL3_entries (a b c d : ZMod 3) (hdet : a * d - b * c = 1) :
    toSL3Mat (ofSL3 (Matrix.of ![![a, b], ![c, d]])) = Matrix.of ![![a, b], ![c, d]] := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d
  all_goals
    first
    | (exfalso; revert hdet; decide)
    | (ext i j; fin_cases i <;> fin_cases j <;> decide)

private lemma toSL3_injective : Function.Injective toSL3 := by
  intro x y h
  have hm : toSL3Mat x = toSL3Mat y := congrArg Subtype.val h
  simpa [ofSL3_toSL3Mat] using congrArg ofSL3 hm

private lemma toSL3_surjective : Function.Surjective toSL3 := by
  intro A
  refine ⟨ofSL3 A.1, Subtype.ext ?_⟩
  have hA : A.1 = Matrix.of ![![A.1 0 0, A.1 0 1], ![A.1 1 0, A.1 1 1]] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hdet : A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0 = 1 := by
    rw [← Matrix.det_fin_two]
    exact A.2
  change toSL3Mat (ofSL3 A.1) = A.1
  conv_lhs => rw [hA]
  conv_rhs => rw [hA]
  exact toSL3Mat_ofSL3_entries _ _ _ _ hdet

private lemma toSL3_bijective : Function.Bijective toSL3 :=
  ⟨toSL3_injective, toSL3_surjective⟩

/-! ### 3. Representation on `qMuNormalizedMonoid 4` and Isomorphism -/

private noncomputable def a4 : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![1 + Complex.I, -Complex.I], ![1, -Complex.I]]

private noncomputable def b4 : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![1, -1 - Complex.I], ![1 - Complex.I, -1]]

private noncomputable def c4 : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![Complex.I, -Complex.I], ![1, -1 - Complex.I]]

private noncomputable def j1_4 : Matrix (Fin 2) (Fin 2) ℂ := b4

private noncomputable def j2_4 : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![Complex.I, 0], ![1 + Complex.I, -Complex.I]]

private noncomputable def j3_4 : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![-Complex.I, -1 + Complex.I], ![0, Complex.I]]

private lemma zeta_four_inv : (zeta 4)⁻¹ = -Complex.I := by
  rw [zeta_four, Complex.inv_I]

private lemma qMuNormalized_four_false : qMuNormalized 4 [false] = a4 := by
  rw [qMuNormalized_singleton_false, qMuGen_false, zeta_four_inv, zeta_four]
  ext i j; fin_cases i <;> fin_cases j <;>
    (apply Complex.ext <;> simp [a4, sq])

private lemma qMuNormalized_four_true : qMuNormalized 4 [true] = b4 := by
  rw [qMuNormalized_singleton_true, qMuGen_true, zeta_four_inv, zeta_four]
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [b4, pow_succ]; norm_num

private lemma c4_eq_a4_sq : c4 = a4 * a4 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (apply Complex.ext <;> simp [a4, c4, Matrix.mul_apply, Fin.sum_univ_two])

private lemma c4_sq_eq_neg_a4 : c4 * c4 = -a4 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (apply Complex.ext <;> simp [a4, c4, Matrix.mul_apply, Fin.sum_univ_two])

private lemma c4_cube : c4 * c4 * c4 = 1 := by
  rw [c4_sq_eq_neg_a4]
  ext i j; fin_cases i <;> fin_cases j <;>
    (apply Complex.ext <;> simp [a4, c4, Matrix.mul_apply, Fin.sum_univ_two])

private lemma j2_4_eq : j2_4 = c4 * j1_4 * (c4 * c4) := by
  rw [c4_sq_eq_neg_a4]
  ext i j; fin_cases i <;> fin_cases j <;>
    (apply Complex.ext <;> simp [a4, b4, c4, j1_4, j2_4, Matrix.mul_apply, Fin.sum_univ_two])

private lemma j3_4_eq : j3_4 = j1_4 * j2_4 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (apply Complex.ext <;> simp [b4, j1_4, j2_4, j3_4, Matrix.mul_apply, Fin.sum_univ_two])

private lemma j1_4_sq : j1_4 * j1_4 = (-1 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (apply Complex.ext <;> simp [b4, j1_4, Matrix.mul_apply, Fin.sum_univ_two])

private lemma j2_4_sq : j2_4 * j2_4 = (-1 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (apply Complex.ext <;> simp [j2_4, Matrix.mul_apply, Fin.sum_univ_two])

private lemma j3_4_sq : j3_4 * j3_4 = (-1 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (apply Complex.ext <;> simp [j3_4, Matrix.mul_apply, Fin.sum_univ_two])

private lemma j2_4_mul_j1_4 : j2_4 * j1_4 = (-1 : ℂ) • j3_4 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (apply Complex.ext <;> simp [b4, j1_4, j2_4, j3_4, Matrix.mul_apply, Fin.sum_univ_two])

private lemma c4_mul_j1_4 : c4 * j1_4 = j2_4 * c4 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (apply Complex.ext <;> simp [b4, c4, j1_4, j2_4, Matrix.mul_apply, Fin.sum_univ_two])

private lemma c4_mul_j2_4 : c4 * j2_4 = ((-1 : ℂ) • j3_4) * c4 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (apply Complex.ext <;> simp [c4, j2_4, j3_4, Matrix.mul_apply, Fin.sum_univ_two])

private lemma c4_mul_j3_4 : c4 * j3_4 = ((-1 : ℂ) • j1_4) * c4 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (apply Complex.ext <;> simp [b4, c4, j1_4, j3_4, Matrix.mul_apply, Fin.sum_univ_two])

private noncomputable def toQMu4 (x : Idx24) : Matrix (Fin 2) (Fin 2) ℂ :=
  eval24 (-1 : ℂ) c4 j1_4 j2_4 j3_4 x

private lemma toQMu4_one : toQMu4 one24 = 1 :=
  eval24_one (-1 : ℂ) c4 j1_4 j2_4 j3_4

private lemma toQMu4_mul (x y : Idx24) :
    toQMu4 (mul24 x y) = toQMu4 x * toQMu4 y :=
  eval24_mul (by norm_num) c4_cube j1_4_sq j2_4_sq j3_4_sq
    j3_4_eq.symm j2_4_mul_j1_4 c4_mul_j1_4 c4_mul_j2_4 c4_mul_j3_4 x y

private lemma toQMu4_mem (x : Idx24) : toQMu4 x ∈ qMuNormalizedMonoid 4 := by
  have ha : a4 ∈ qMuNormalizedMonoid 4 :=
    qMuNormalized_four_false ▸ qMuNormalized_mem_qMuNormalizedMonoid 4 [false]
  have hb : b4 ∈ qMuNormalizedMonoid 4 :=
    qMuNormalized_four_true ▸ qMuNormalized_mem_qMuNormalizedMonoid 4 [true]
  have hc : c4 ∈ qMuNormalizedMonoid 4 := c4_eq_a4_sq ▸ (qMuNormalizedMonoid 4).mul_mem ha ha
  have hj1 : j1_4 ∈ qMuNormalizedMonoid 4 := hb
  have hj2 : j2_4 ∈ qMuNormalizedMonoid 4 :=
    j2_4_eq ▸ (qMuNormalizedMonoid 4).mul_mem ((qMuNormalizedMonoid 4).mul_mem hc hj1)
      ((qMuNormalizedMonoid 4).mul_mem hc hc)
  have hj3 : j3_4 ∈ qMuNormalizedMonoid 4 := j3_4_eq ▸ (qMuNormalizedMonoid 4).mul_mem hj1 hj2
  have hneg1 : (-1 : Matrix (Fin 2) (Fin 2) ℂ) ∈ qMuNormalizedMonoid 4 := by
    have h := (qMuNormalizedMonoid 4).mul_mem hj1 hj1
    rwa [j1_4_sq, neg_one_smul] at h
  rcases x with ⟨s, q, c⟩
  have hbase : basisMat j1_4 j2_4 j3_4 q ∈ qMuNormalizedMonoid 4 := by
    fin_cases q
    · exact (qMuNormalizedMonoid 4).one_mem
    · exact hj1
    · exact hj2
    · exact hj3
  have hcpow : cPow c4 c ∈ qMuNormalizedMonoid 4 := by
    fin_cases c
    · exact (qMuNormalizedMonoid 4).one_mem
    · exact hc
    · exact (qMuNormalizedMonoid 4).mul_mem hc hc
  have hprod := (qMuNormalizedMonoid 4).mul_mem hbase hcpow
  cases s
  · simpa [toQMu4, eval24, epsSign] using hprod
  · have hmul := (qMuNormalizedMonoid 4).mul_mem hneg1 hprod
    simpa [toQMu4, eval24, epsSign] using hmul

private noncomputable def toQMu4Sub (x : Idx24) : qMuNormalizedMonoid 4 :=
  ⟨toQMu4 x, toQMu4_mem x⟩

private lemma toQMu4Sub_mul (x y : Idx24) :
    toQMu4Sub (mul24 x y) = toQMu4Sub x * toQMu4Sub y :=
  Subtype.ext (toQMu4_mul x y)

private lemma toQMu4_eq_one_imp (x : Idx24) (hx : toQMu4 x = 1) : x = one24 := by
  rcases x with ⟨s, q, c⟩
  have h00 : toQMu4 (s, q, c) 0 0 = 1 := by rw [hx]; rfl
  have h01 : toQMu4 (s, q, c) 0 1 = 0 := by rw [hx]; rfl
  have h00r := congrArg Complex.re h00
  have h00i := congrArg Complex.im h00
  have h01r := congrArg Complex.re h01
  have h01i := congrArg Complex.im h01
  cases s <;> fin_cases q <;> fin_cases c
  all_goals
    first
    | rfl
    | (simp only [toQMu4, eval24, epsSign, basisMat, cPow, Bool.cond_false,
          Bool.cond_true] at h00r h00i h01r h01i
       try rw [c4_sq_eq_neg_a4] at h00r h00i h01r h01i
       simp only [a4, b4, c4, j1_4, j2_4, j3_4, Matrix.mul_apply, Fin.sum_univ_two,
          Matrix.smul_apply, Matrix.neg_apply, Matrix.of_apply, Matrix.one_apply, Matrix.mul_one,
          Matrix.one_mul, Matrix.mul_neg, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue,
          smul_eq_mul, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
          Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.one_re,
          Complex.one_im, Complex.zero_re, Complex.zero_im, Complex.I_re, Complex.I_im, ↓reduceIte,
          zero_ne_one] at h00r h00i h01r h01i
       first
       | (norm_num at h00r; done)
       | (norm_num at h00i; done)
       | (norm_num at h01r; done)
       | norm_num at h01i)

private lemma toQMu4_injective : Function.Injective toQMu4 := by
  intro x y hxy
  obtain ⟨y', hy'⟩ := toSL3_surjective (toSL3 y)⁻¹
  have hmul_y : mul24 y' y = one24 := toSL3_injective <| by
    rw [toSL3_mul, hy', inv_mul_cancel, toSL3_one]
  have hmul_x : mul24 y' x = one24 := toQMu4_eq_one_imp _ <| by
    rw [toQMu4_mul, hxy, ← toQMu4_mul, hmul_y, toQMu4_one]
  apply toSL3_injective
  have h1 : (toSL3 y)⁻¹ * toSL3 x = 1 := by
    rw [← hy', ← toSL3_mul, hmul_x, toSL3_one]
  exact (inv_mul_eq_one.mp h1).symm

private lemma toQMu4Sub_injective : Function.Injective toQMu4Sub := fun _ _ h ↦
  toQMu4_injective (congrArg Subtype.val h)

private lemma toQMu4_gen_false : toQMu4 (true, 0, 2) = a4 := by
  change (-1 : ℂ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) * (c4 * c4)) = a4
  rw [one_mul, neg_one_smul, c4_sq_eq_neg_a4, neg_neg]

private lemma toQMu4_gen_true : toQMu4 (false, 1, 0) = b4 := by
  change (1 : ℂ) • (b4 * (1 : Matrix (Fin 2) (Fin 2) ℂ)) = b4
  rw [mul_one, one_smul]

private lemma toQMu4Sub_surjective : Function.Surjective toQMu4Sub := by
  rintro ⟨M, hM⟩
  have hex : ∃ x : Idx24, toQMu4 x = M := by
    rw [qMuNormalizedMonoid_def] at hM
    induction hM using Submonoid.closure_induction with
    | mem x hx =>
      rcases hx with rfl | rfl
      · exact ⟨(true, 0, 2), by
          rw [toQMu4_gen_false, ← qMuNormalized_four_false, qMuNormalized_singleton_false]⟩
      · exact ⟨(false, 1, 0), by
          rw [toQMu4_gen_true, ← qMuNormalized_four_true, qMuNormalized_singleton_true]⟩
    | one => exact ⟨one24, toQMu4_one⟩
    | mul _ _ _ _ ih₁ ih₂ =>
      obtain ⟨x, rfl⟩ := ih₁
      obtain ⟨y, rfl⟩ := ih₂
      exact ⟨mul24 x y, toQMu4_mul x y⟩
  obtain ⟨x, rfl⟩ := hex
  exact ⟨x, rfl⟩

private lemma toQMu4Sub_bijective : Function.Bijective toQMu4Sub :=
  ⟨toQMu4Sub_injective, toQMu4Sub_surjective⟩

/-- The normalized monoid at $k = 4$ is isomorphic as a monoid to the special linear group
$\mathrm{SL}_2(\mathbb{F}_3)$ (`Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)`). -/
noncomputable def qMuNormalizedMonoid_four_equiv :
    qMuNormalizedMonoid 4 ≃* Matrix.SpecialLinearGroup (Fin 2) (ZMod 3) :=
  let eQ := Equiv.ofBijective toQMu4Sub toQMu4Sub_bijective
  let eS := Equiv.ofBijective toSL3 toSL3_bijective
  { toEquiv := eQ.symm.trans eS
    map_mul' := fun a b ↦ by
      have ha : toQMu4Sub (eQ.symm a) = a := eQ.apply_symm_apply a
      have hb : toQMu4Sub (eQ.symm b) = b := eQ.apply_symm_apply b
      have hab : eQ (mul24 (eQ.symm a) (eQ.symm b)) = a * b := by
        change toQMu4Sub (mul24 (eQ.symm a) (eQ.symm b)) = a * b
        rw [toQMu4Sub_mul, ha, hb]
      have hsymm : eQ.symm (a * b) = mul24 (eQ.symm a) (eQ.symm b) := by
        rw [← hab, eQ.symm_apply_apply]
      change toSL3 (eQ.symm (a * b)) = toSL3 (eQ.symm a) * toSL3 (eQ.symm b)
      rw [hsymm, toSL3_mul] }

/-- For $k = 4$, both `qMuNormalizedMonoid 4` and `qMuMonoid 4` are finite groups. -/
theorem isFiniteGroupSubmonoid_qMuMonoid_four :
    IsFiniteGroupSubmonoid (qMuNormalizedMonoid 4) ∧ IsFiniteGroupSubmonoid (qMuMonoid 4) :=
  isFiniteGroupSubmonoid_qMuMonoid_of_norm_equiv (by decide) qMuNormalizedMonoid_four_equiv

/-! ### 4. Entrywise Characterization Modulo $4$ -/

private def cM4 : Matrix (Fin 2) (Fin 2) (ZMod 4) := Matrix.of ![![1, 3], ![3, 2]]
private def j1M4 : Matrix (Fin 2) (Fin 2) (ZMod 4) := Matrix.of ![![1, 2], ![2, 1]]
private def j2M4 : Matrix (Fin 2) (Fin 2) (ZMod 4) := Matrix.of ![![3, 0], ![2, 3]]
private def j3M4 : Matrix (Fin 2) (Fin 2) (ZMod 4) := Matrix.of ![![3, 2], ![0, 3]]

private def toMod4 (x : Idx24) : Matrix (Fin 2) (Fin 2) (ZMod 4) :=
  eval24 (1 : ZMod 4) cM4 j1M4 j2M4 j3M4 x

private lemma toMod4_one : toMod4 one24 = 1 :=
  eval24_one (1 : ZMod 4) cM4 j1M4 j2M4 j3M4

private lemma toMod4_mul (x y : Idx24) :
    toMod4 (mul24 x y) = toMod4 x * toMod4 y :=
  eval24_mul (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) x y

private def genIdx (b : Bool) : Idx24 :=
  cond b (false, 1, 0) (true, 0, 2)

private def wordIdx : List Bool → Idx24
  | [] => one24
  | b :: w => mul24 (genIdx b) (wordIdx w)

private lemma qMuNormalized_four_eq_toQMu4 (w : List Bool) :
    qMuNormalized 4 w = toQMu4 (wordIdx w) := by
  induction w with
  | nil => rw [qMuNormalized_nil]; exact toQMu4_one.symm
  | cons b w ih =>
    dsimp only [wordIdx]
    rw [show b :: w = [b] ++ w from rfl, qMuNormalized_append, ih, toQMu4_mul]
    congr 1
    cases b
    · rw [qMuNormalized_four_false, genIdx, Bool.cond_false, toQMu4_gen_false]
    · rw [qMuNormalized_four_true, genIdx, Bool.cond_true, toQMu4_gen_true]

private lemma toMod4_genIdx (b : Bool) :
    (muGen b).map (Int.cast : ℤ → ZMod 4) = toMod4 (genIdx b) := by
  cases b
  · rw [muGen_false]; ext i j; fin_cases i <;> fin_cases j <;> decide
  · rw [muGen_true]; ext i j; fin_cases i <;> fin_cases j <;> decide

private lemma mu_map_zmod4_eq_toMod4 (w : List Bool) :
    (mu w).map (Int.cast : ℤ → ZMod 4) = toMod4 (wordIdx w) := by
  induction w with
  | nil =>
    dsimp only [wordIdx]
    rw [mu_nil, toMod4_one]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  | cons b w ih =>
    dsimp only [wordIdx]
    rw [mu_cons, toMod4_mul, ← toMod4_genIdx b, ← ih]
    exact (RingHom.mapMatrix (Int.castRingHom (ZMod 4))).map_mul (muGen b) (mu w)

private def MatchesMod4 (m : ZMod 4) (z : ℂ) : Prop :=
  (m = 0 → z = 0) ∧
  ((m = 1 ∨ m = 3) → z ∈ ({1, -1, Complex.I, -Complex.I} : Set ℂ)) ∧
  (m = 2 → z ∈ ({1 + Complex.I, 1 - Complex.I, -1 + Complex.I, -1 - Complex.I} : Set ℂ))

private lemma matchesMod4_I_mul {m : ZMod 4} {z : ℂ} (h : MatchesMod4 m z) :
    MatchesMod4 m (Complex.I * z) := by
  rcases h with ⟨h0, h13, h2⟩
  refine ⟨fun hm ↦ by simp [h0 hm], fun hm ↦ ?_, fun hm ↦ ?_⟩
  · rcases h13 hm with rfl | rfl | rfl | rfl
    · simp
    · simp
    · simp [Complex.I_mul_I]
    · simp [Complex.I_mul_I]
  · rcases h2 hm with rfl | rfl | rfl | rfl
    · right; right; left; apply Complex.ext <;> simp
    · left; apply Complex.ext <;> simp
    · right; right; right; apply Complex.ext <;> simp
    · right; left; apply Complex.ext <;> simp

private lemma matchesMod4_neg {m : ZMod 4} {z : ℂ} (h : MatchesMod4 m z) :
    MatchesMod4 m (-z) := by
  have hII : -z = Complex.I * (Complex.I * z) := by
    rw [← mul_assoc, Complex.I_mul_I, neg_one_mul]
  rw [hII]
  exact matchesMod4_I_mul (matchesMod4_I_mul h)

private lemma matchesMod4_I_pow_mul (r : ℕ) {m : ZMod 4} {z : ℂ} (h : MatchesMod4 m z) :
    MatchesMod4 m (Complex.I ^ r * z) := by
  induction r with
  | zero => simpa using h
  | succ r ih =>
    rw [pow_succ', mul_assoc]
    exact matchesMod4_I_mul ih

private lemma matchesMod4_of_re_im {m : ZMod 4} {z : ℂ}
    (h0 : m = 0 → z.re = 0 ∧ z.im = 0)
    (h13 : (m = 1 ∨ m = 3) →
      (z.re = 1 ∧ z.im = 0) ∨ (z.re = -1 ∧ z.im = 0) ∨
      (z.re = 0 ∧ z.im = 1) ∨ (z.re = 0 ∧ z.im = -1))
    (h2 : m = 2 → (z.re = 1 ∨ z.re = -1) ∧ (z.im = 1 ∨ z.im = -1)) :
    MatchesMod4 m z := by
  refine ⟨fun hm ↦ ?_, fun hm ↦ ?_, fun hm ↦ ?_⟩
  · obtain ⟨hr, hi⟩ := h0 hm
    exact Complex.ext (by simpa using hr) (by simpa using hi)
  · rcases h13 hm with ⟨hr, hi⟩ | ⟨hr, hi⟩ | ⟨hr, hi⟩ | ⟨hr, hi⟩
    · left; exact Complex.ext (by simpa using hr) (by simpa using hi)
    · right; left; exact Complex.ext (by simpa using hr) (by simpa using hi)
    · right; right; left; exact Complex.ext (by simpa using hr) (by simpa using hi)
    · right; right; right; exact Complex.ext (by simpa using hr) (by simpa using hi)
  · rcases h2 hm with ⟨hr | hr, hi | hi⟩
    · left; exact Complex.ext (by simpa using hr) (by simpa using hi)
    · right; left; exact Complex.ext (by simpa using hr) (by simpa using hi)
    · right; right; left; exact Complex.ext (by simpa using hr) (by simpa using hi)
    · right; right; right; exact Complex.ext (by simpa using hr) (by simpa using hi)

private lemma toQMu4_matchesMod4_false (q : Fin 4) (c : Fin 3) (i j : Fin 2) :
    MatchesMod4 (toMod4 (false, q, c) i j) (toQMu4 (false, q, c) i j) := by
  fin_cases q <;> fin_cases c <;> fin_cases i <;> fin_cases j <;>
    (apply matchesMod4_of_re_im <;>
      first
      | (intro h; exfalso; revert h; decide)
      | (intro _;
         simp only [toQMu4, eval24, epsSign, basisMat, cPow, Bool.cond_false, one_smul,
           one_mul, mul_one];
         try rw [c4_sq_eq_neg_a4]
         simp [a4, b4, c4, j1_4, j2_4, j3_4]))

private lemma toQMu4_matchesMod4 (x : Idx24) (i j : Fin 2) :
    MatchesMod4 (toMod4 x i j) (toQMu4 x i j) := by
  rcases x with ⟨s, q, c⟩
  cases s
  · exact toQMu4_matchesMod4_false q c i j
  · have hm : toMod4 (true, q, c) i j = toMod4 (false, q, c) i j := by
      simp [toMod4, eval24, epsSign]
    have hq : toQMu4 (true, q, c) i j = -toQMu4 (false, q, c) i j := by
      simp [toQMu4, eval24, epsSign]
    rw [hm, hq]
    exact matchesMod4_neg (toQMu4_matchesMod4_false q c i j)

private lemma qMu_zeta_four_matchesMod4 (w : List Bool) (i j : Fin 2) :
    MatchesMod4 (mu w i j : ZMod 4) (qMu (zeta 4) w i j) := by
  have hm : (mu w i j : ZMod 4) = toMod4 (wordIdx w) i j :=
    congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod 4) ↦ M i j) (mu_map_zmod4_eq_toMod4 w)
  have hq : qMu (zeta 4) w i j =
      Complex.I ^ (w.length + countOne w) * toQMu4 (wordIdx w) i j := by
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M i j)
      (qMu_eq_zeta_smul_qMuNormalized 4 w)
    simpa [zeta_four, qMuNormalized_four_eq_toQMu4] using h
  rw [hm, hq]
  exact matchesMod4_I_pow_mul _ (toQMu4_matchesMod4 (wordIdx w) i j)

private lemma normSq_eq_one_of_mem_unit {z : ℂ}
    (hz : z ∈ ({1, -1, Complex.I, -Complex.I} : Set ℂ)) : Complex.normSq z = 1 := by
  rcases hz with rfl | rfl | rfl | rfl <;> norm_num [Complex.normSq_apply]

private lemma normSq_eq_two_of_mem_diag {z : ℂ}
    (hz : z ∈ ({1 + Complex.I, 1 - Complex.I, -1 + Complex.I, -1 - Complex.I} : Set ℂ)) :
    Complex.normSq z = 2 := by
  rcases hz with rfl | rfl | rfl | rfl <;> norm_num [Complex.normSq_apply]

private lemma zmod4_cast_eq_of_emod (n : ℤ) :
    (n : ZMod 4) = ((n % 4 : ℤ) : ZMod 4) := by
  have h : 4 * (n / 4) + n % 4 = n := by omega
  have hcast : (n : ZMod 4) = ((4 * (n / 4) + n % 4 : ℤ) : ZMod 4) :=
    congrArg (Int.cast : ℤ → ZMod 4) h.symm
  push_cast at hcast
  rw [show (4 : ZMod 4) = 0 by decide, zero_mul, zero_add] at hcast
  exact hcast

private lemma int_emod_four_cases (n : ℤ) :
    n % 4 = 0 ∨ (n % 4 = 1 ∨ n % 4 = 3) ∨ n % 4 = 2 := by
  omega

private lemma zmod4_of_emod_eq_zero {n : ℤ} (h : n % 4 = 0) : (n : ZMod 4) = 0 := by
  rw [zmod4_cast_eq_of_emod, h]; rfl

private lemma zmod4_of_emod_odd {n : ℤ} (h : n % 4 = 1 ∨ n % 4 = 3) :
    (n : ZMod 4) = 1 ∨ (n : ZMod 4) = 3 := by
  rcases h with h | h
  · left; rw [zmod4_cast_eq_of_emod, h]; rfl
  · right; rw [zmod4_cast_eq_of_emod, h]; decide

private lemma zmod4_of_emod_eq_two {n : ℤ} (h : n % 4 = 2) : (n : ZMod 4) = 2 := by
  rw [zmod4_cast_eq_of_emod, h]; decide

/-- Entrywise characterization modulo $4$ (zero residue):
$\mu_1(w)_{ij} \equiv 0 \pmod 4 \iff \mu_i(w)_{ij} = 0$. -/
theorem mu_mod_four_eq_zero_iff_qMu_zeta_four (w : List Bool) (i j : Fin 2) :
    mu w i j % 4 = 0 ↔ qMu (zeta 4) w i j = 0 := by
  have hm := qMu_zeta_four_matchesMod4 w i j
  refine ⟨fun h ↦ hm.1 (zmod4_of_emod_eq_zero h), fun hz ↦ ?_⟩
  rcases int_emod_four_cases (mu w i j) with h0 | h13 | h2
  · exact h0
  · have hns := normSq_eq_one_of_mem_unit (hm.2.1 (zmod4_of_emod_odd h13))
    rw [hz, map_zero] at hns
    norm_num at hns
  · have hns := normSq_eq_two_of_mem_diag (hm.2.2 (zmod4_of_emod_eq_two h2))
    rw [hz, map_zero] at hns
    norm_num at hns

/-- Entrywise characterization modulo $4$ (odd residues):
$\mu_1(w)_{ij} \equiv 1 \text{ or } 3 \pmod 4 \iff \mu_i(w)_{ij} \in \{1, -1, i, -i\}$. -/
theorem mu_mod_four_odd_iff_qMu_zeta_four (w : List Bool) (i j : Fin 2) :
    (mu w i j % 4 = 1 ∨ mu w i j % 4 = 3) ↔
      qMu (zeta 4) w i j ∈ ({1, -1, Complex.I, -Complex.I} : Set ℂ) := by
  have hm := qMu_zeta_four_matchesMod4 w i j
  refine ⟨fun h ↦ hm.2.1 (zmod4_of_emod_odd h), fun hz ↦ ?_⟩
  have hns := normSq_eq_one_of_mem_unit hz
  rcases int_emod_four_cases (mu w i j) with h0 | h13 | h2
  · have hzero := hm.1 (zmod4_of_emod_eq_zero h0)
    rw [hzero, map_zero] at hns
    norm_num at hns
  · exact h13
  · have hns2 := normSq_eq_two_of_mem_diag (hm.2.2 (zmod4_of_emod_eq_two h2))
    linarith

/-- Entrywise characterization modulo $4$ (residue $2$):
$\mu_1(w)_{ij} \equiv 2 \pmod 4 \iff \mu_i(w)_{ij} \in \{1+i, 1-i, -1+i, -1-i\}$. -/
theorem mu_mod_four_eq_two_iff_qMu_zeta_four (w : List Bool) (i j : Fin 2) :
    mu w i j % 4 = 2 ↔
      qMu (zeta 4) w i j ∈
        ({1 + Complex.I, 1 - Complex.I, -1 + Complex.I, -1 - Complex.I} : Set ℂ) := by
  have hm := qMu_zeta_four_matchesMod4 w i j
  refine ⟨fun h ↦ hm.2.2 (zmod4_of_emod_eq_two h), fun hz ↦ ?_⟩
  have hns := normSq_eq_two_of_mem_diag hz
  rcases int_emod_four_cases (mu w i j) with h0 | h13 | h2
  · have hzero := hm.1 (zmod4_of_emod_eq_zero h0)
    rw [hzero, map_zero] at hns
    norm_num at hns
  · have hns1 := normSq_eq_one_of_mem_unit (hm.2.1 (zmod4_of_emod_odd h13))
    linarith
  · exact h2

end Papers.arxiv_2212_09852
