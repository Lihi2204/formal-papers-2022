module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pedro Lopes, Manpreet Singh, "Constructing
   an infinite family of quandles from a quandle", arXiv:2211.13360,
   https://arxiv.org/abs/2211.13360. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_13360.GL2Classes

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Iterated Conjugation Quandles on $\mathrm{GL}(2, \mathbb{C})$

Formalization of the $\mathrm{GL}(2, \mathbb{C})$ half of Section 5 of Pedro Lopes and Manpreet
Singh,
*Constructing an infinite family of quandles from a quandle*, `arXiv:2211.13360`
(`document.tex`, lines 1018–1190), proved under standard Lean axioms.

In the paper's right-distributive convention $x *_n y = y^{-n} x y^n$, which coincides literally
with `y ◃ x` on `Quandle.ConjN (-n) G`, we prove that every matrix in $\mathrm{GL}(2, \mathbb{C})$
admits an $n$-th root for every $n > 0$, characterize all connected components (`Inn`-orbits) of
`Quandle.ConjN (-n) (GL (Fin 2) ℂ)`, show that Jordan components and ambient conjugation quandles
have infinite type (`⊤`), classify all $n$-subquandles among diagonal classes $M_{a, b}$, and
deduce that $\mathrm{Conj}(\mathrm{GL}(2, \mathbb{C})) \not\cong
\mathrm{Conj}_n(\mathrm{GL}(2, \mathbb{C}))$ for all $n \ge 2$.

## Main declarations

- `exists_pow_eq_gl2_complex`, `conjClassGL2`, `conjClassGL2Pow`,
  `conjClassGL2_eq_conjClassGL2Pow`: $n$-th roots in $\mathrm{GL}(2, \mathbb{C})$ and
  $\mathrm{Cl}(A) = \mathrm{Cl}(A, n)$.
- `orbitSubquandle_conjN_gl2_eq`, `mem_range_orbitSubquandle_gl2_iff`: connected-component
  decomposition of `Quandle.ConjN (-n) (GL (Fin 2) ℂ)`.
- `type_glJordanSubquandle`, `type_conjN_gl2`, `type_conjN_pos_gl2`, `type_conj_gl2`: infinite
  type of $M_a$, `Quandle.ConjN (-n) (GL (Fin 2) ℂ)`, `Quandle.ConjN n (GL (Fin 2) ℂ)`, and
  `Quandle.Conj (GL (Fin 2) ℂ)`.
- `isNQuandle_glDiagSubquandle_of_pow_eq_one`,
  `isTrivial_glDiagSubquandle_conjN_of_pow_eq_one`, `isNQuandle_glDiagSubquandle_conjN_iff`,
  `isNQuandle_glDiagSubquandle_iff`, `type_glDiagSubquandle_ne_top_iff`: characterization of
  $n$-subquandles and finite-type diagonal components.
- `not_isTrivial_of_nontrivial_orbit_gl2`, `isEmpty_conjN_neg_one_gl2_equiv_conjN_neg`,
  `isEmpty_conj_gl2_equiv_conjN`, `isEmpty_conj_gl2_equiv_iter`: non-isomorphism of
  $\mathrm{Conj}(\mathrm{GL}(2, \mathbb{C}))$ with $\mathrm{Conj}_n(\mathrm{GL}(2, \mathbb{C}))$
  and its $n$-th iterate for $n \ge 2$.

## Source correspondence

`document.tex`, Section 5 (lines 1018–1190):
- Proposition (`L1030–1035`, $n$-th roots `L1034`): `exists_pow_eq_gl2_complex`,
  `conjClassGL2_eq_conjClassGL2Pow`.
-  (`L1037–1060`):
  `mem_range_orbitSubquandle_gl2_iff`.
-  (`L1062–1092`) & Corollary (`L1098–1100`):
  `type_glJordanSubquandle`, `type_conjN_gl2`, `type_conjN_pos_gl2`, `type_conj_gl2`.
-  (`L1113–1123`) &
  (`L1125–1127`): `isNQuandle_glDiagSubquandle_of_pow_eq_one`,
  `isTrivial_glDiagSubquandle_conjN_of_pow_eq_one`.
-  (`L1129–1172`) & Corollary (`L1174–1176`):
  `isNQuandle_glDiagSubquandle_conjN_iff`, `isNQuandle_glDiagSubquandle_iff`,
  `type_glDiagSubquandle_ne_top_iff`.
-  (`L1021–1023`, `L1184–1189`):
  `not_isTrivial_of_nontrivial_orbit_gl2`, `isEmpty_conjN_neg_one_gl2_equiv_conjN_neg`,
  `isEmpty_conj_gl2_equiv_conjN`, `isEmpty_conj_gl2_equiv_iter`.

## Formalization notes

None.
-/

public section

open scoped Quandles

namespace Papers.arxiv_2211_13360

/-! ### $n$-th Roots in $\mathrm{GL}(2, \mathbb{C})$ and $\mathrm{Cl}(A) = \mathrm{Cl}(A, n)$ -/

section RootsGL2

private lemma exists_pow_eq_complex {n : ℕ} (hn : 0 < n) (w : ℂ) : ∃ z : ℂ, z ^ n = w := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root
    (Polynomial.X ^ n - Polynomial.C w : Polynomial ℂ) (by
      rw [Polynomial.degree_X_pow_sub_C hn]; exact mod_cast hn.ne')
  exact ⟨z, sub_eq_zero.mp (by simpa using hz)⟩

private lemma exists_unit_pow_eq_complex {n : ℕ} (hn : 0 < n) (u : ℂˣ) : ∃ v : ℂˣ, v ^ n = u := by
  obtain ⟨z, hz⟩ := exists_pow_eq_complex hn (u : ℂ)
  have hz0 : z ≠ 0 := fun h ↦ u.ne_zero (by rw [← hz, h, zero_pow hn.ne'])
  exact ⟨Units.mk0 z hz0, Units.ext (by simpa using hz)⟩

/-- Powers of a `2 × 2` diagonal matrix in `GL (Fin 2) ℂ` raise each diagonal entry to the same
power. -/
theorem diagGL_pair_pow (a b : ℂˣ) (n : ℕ) :
    TauCeti.diagGL ![a, b] ^ n = TauCeti.diagGL ![a ^ n, b ^ n] := by
  rw [← map_pow]
  congr 1
  ext i
  fin_cases i <;> rfl

/-- Every invertible $2 \times 2$ complex matrix admits an $n$-th root in `GL (Fin 2) ℂ` for every
positive integer `n`. -/
theorem exists_pow_eq_gl2_complex {n : ℕ} (hn : 0 < n) (P : GL (Fin 2) ℂ) :
    ∃ Q : GL (Fin 2) ℂ, Q ^ n = P := by
  rcases gl2_complex_conjugacy_classification P with ⟨a, b, _, hconj⟩ | ⟨a, hconj⟩ | ⟨a, rfl⟩
  · obtain ⟨c, hc⟩ := isConj_iff.mp hconj.symm
    obtain ⟨u, rfl⟩ := exists_unit_pow_eq_complex hn a
    obtain ⟨v, rfl⟩ := exists_unit_pow_eq_complex hn b
    exact ⟨c * TauCeti.diagGL ![u, v] * c⁻¹, by rw [conj_pow, diagGL_pair_pow, hc]⟩
  · obtain ⟨c, hc⟩ := isConj_iff.mp hconj.symm
    obtain ⟨u, hu⟩ := exists_unit_pow_eq_complex hn a
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    let q₀ : GL (Fin 2) ℂ :=
      TauCeti.scalarUnipotentHom ℂ (u, Multiplicative.ofAdd ((a⁻¹ : ℂˣ) / (n : ℂ)))
    have hq₀ : q₀ ^ n = TauCeti.jordanGL a 1 := by
      change (TauCeti.scalarUnipotentHom ℂ _) ^ n = _
      rw [← map_pow, Prod.pow_def, ← ofAdd_nsmul, TauCeti.scalarUnipotentHom_apply, hu]
      simp only [toAdd_ofAdd, nsmul_eq_mul, mul_div_cancel₀ _ hn0, Units.mul_inv]
    exact ⟨c * q₀ * c⁻¹, by rw [conj_pow, hq₀, hc]⟩
  · obtain ⟨u, rfl⟩ := exists_unit_pow_eq_complex hn a
    exact ⟨Matrix.GeneralLinearGroup.scalar (Fin 2) u,
      ((Matrix.GeneralLinearGroup.scalar (Fin 2)).map_pow u n).symm⟩

/-- The conjugacy class $\mathrm{Cl}(A) = \{P^{-1} A P \mid P \in \mathrm{GL}(2, \mathbb{C})\}$. -/
def conjClassGL2 (A : GL (Fin 2) ℂ) : Set (GL (Fin 2) ℂ) :=
  {B : GL (Fin 2) ℂ | ∃ P : GL (Fin 2) ℂ, P⁻¹ * A * P = B}

/-- Definitional unfolding of `conjClassGL2`. -/
theorem conjClassGL2_def (A : GL (Fin 2) ℂ) :
    conjClassGL2 A = {B : GL (Fin 2) ℂ | ∃ P : GL (Fin 2) ℂ, P⁻¹ * A * P = B} := by rfl

@[simp, grind =]
theorem mem_conjClassGL2 {A B : GL (Fin 2) ℂ} :
    B ∈ conjClassGL2 A ↔ ∃ P : GL (Fin 2) ℂ, P⁻¹ * A * P = B := Iff.rfl

/-- Membership in `conjClassGL2 A` is equivalent to conjugacy `IsConj A B`. -/
theorem mem_conjClassGL2_iff_isConj {A B : GL (Fin 2) ℂ} :
    B ∈ conjClassGL2 A ↔ IsConj A B := by
  rw [mem_conjClassGL2, isConj_iff]
  exact ⟨fun ⟨P, hP⟩ ↦ ⟨P⁻¹, by simpa using hP⟩, fun ⟨c, hc⟩ ↦ ⟨c⁻¹, by simpa using hc⟩⟩

/-- The $n$-th power conjugation orbit $\mathrm{Cl}(A, n) = \{P^{-n} A P^n \mid
P \in \mathrm{GL}(2, \mathbb{C})\}$. -/
def conjClassGL2Pow (A : GL (Fin 2) ℂ) (n : ℕ) : Set (GL (Fin 2) ℂ) :=
  {B : GL (Fin 2) ℂ | ∃ P : GL (Fin 2) ℂ, (P ^ n)⁻¹ * A * P ^ n = B}

/-- Definitional unfolding of `conjClassGL2Pow`. -/
theorem conjClassGL2Pow_def (A : GL (Fin 2) ℂ) (n : ℕ) :
    conjClassGL2Pow A n = {B | ∃ P : GL (Fin 2) ℂ, (P ^ n)⁻¹ * A * P ^ n = B} := by rfl

@[simp, grind =]
theorem mem_conjClassGL2Pow {A B : GL (Fin 2) ℂ} {n : ℕ} :
    B ∈ conjClassGL2Pow A n ↔ ∃ P : GL (Fin 2) ℂ, (P ^ n)⁻¹ * A * P ^ n = B := Iff.rfl

/-- For every positive integer `n` and `A : GL (Fin 2) ℂ`, $\mathrm{Cl}(A) = \mathrm{Cl}(A, n)$. -/
theorem conjClassGL2_eq_conjClassGL2Pow {n : ℕ} (hn : 0 < n) (A : GL (Fin 2) ℂ) :
    conjClassGL2 A = conjClassGL2Pow A n := by
  ext B
  simp only [mem_conjClassGL2, mem_conjClassGL2Pow]
  refine ⟨fun ⟨P, hP⟩ ↦ ?_, fun ⟨P, hP⟩ ↦ ⟨P ^ n, hP⟩⟩
  obtain ⟨Q, rfl⟩ := exists_pow_eq_gl2_complex hn P
  exact ⟨Q, hP⟩

end RootsGL2

/-! ### Connected Components and Infinite Type in $\mathrm{Conj}_n(\mathrm{GL}(2, \mathbb{C}))$ -/

section ComponentsGL2

/-- For `m ≠ 0`, the `Inn`-orbit of `g` in `Quandle.ConjN m (GL (Fin 2) ℂ)` is its conjugacy
class. -/
theorem orbitSubquandle_conjN_gl2_eq {m : ℤ} (hm : m ≠ 0) (g : GL (Fin 2) ℂ) :
    orbitSubquandle (Quandle.ConjN.ofVal g : Quandle.ConjN m (GL (Fin 2) ℂ)) =
      conjClassSubquandle m g :=
  orbitSubquandle_conjN_eq_conjClassSubquandle
    (exists_pow_eq_gl2_complex (Int.natAbs_pos.mpr hm)) g

/-- For every positive integer `n`, the connected components of
`Quandle.ConjN (-n) (GL (Fin 2) ℂ)` are precisely the diagonal classes $M_{a, b}$ (`a ≠ b`), the
Jordan classes $M_a$, and the scalar singletons $\{a I\}$. -/
theorem mem_range_orbitSubquandle_gl2_iff {n : ℕ} (hn : 0 < n)
    {C : Subquandle (Quandle.ConjN (-(n : ℤ)) (GL (Fin 2) ℂ))} :
    C ∈ Set.range orbitSubquandle ↔
      (∃ a b : ℂˣ, a ≠ b ∧ C = glDiagSubquandle (-(n : ℤ)) a b) ∨
        (∃ a : ℂˣ, C = glJordanSubquandle (-(n : ℤ)) a) ∨
        (∃ a : ℂˣ, C = glScalarSubquandle (-(n : ℤ)) a) := by
  have hm : (-(n : ℤ)) ≠ 0 := by omega
  refine ⟨?_, ?_⟩
  · rintro ⟨x, rfl⟩
    rw [← Quandle.ConjN.ofVal_val x, orbitSubquandle_conjN_gl2_eq hm]
    rcases gl2_complex_conjugacy_classification x.val with ⟨a, b, hab, h⟩ | ⟨a, h⟩ | ⟨a, ha⟩
    · exact Or.inl ⟨a, b, hab, by rw [glDiagSubquandle_def, conjClassSubquandle_eq_iff]; exact h⟩
    · exact Or.inr (Or.inl ⟨a, by rw [glJordanSubquandle_def, conjClassSubquandle_eq_iff]; exact h⟩)
    · exact Or.inr (Or.inr ⟨a, by rw [ha, glScalarSubquandle_def]⟩)
  · rintro (⟨a, b, _, rfl⟩ | ⟨a, rfl⟩ | ⟨a, rfl⟩)
    · rw [glDiagSubquandle_def]
      exact ⟨Quandle.ConjN.ofVal _, orbitSubquandle_conjN_gl2_eq hm _⟩
    · rw [glJordanSubquandle_def]
      exact ⟨Quandle.ConjN.ofVal _, orbitSubquandle_conjN_gl2_eq hm _⟩
    · rw [glScalarSubquandle_def]
      exact ⟨Quandle.ConjN.ofVal _, orbitSubquandle_conjN_gl2_eq hm _⟩

private lemma prod_zpow {A B : Type*} [Group A] [Group B] (a : A) (b : B) (s : ℤ) :
    (a, b) ^ s = (a ^ s, b ^ s) := by
  induction s using Int.induction_on with
  | zero => rfl
  | succ k ih => rw [zpow_add, zpow_one, ih, Prod.mk_mul_mk, ← zpow_add_one, ← zpow_add_one]
  | pred k ih =>
    rw [zpow_sub, zpow_one, ih, zpow_sub, zpow_one, zpow_sub, zpow_one]
    rfl

private lemma zpow_jordanGL_one (a : ℂˣ) (s : ℤ) :
    TauCeti.jordanGL a (1 : ℂ) ^ s =
      TauCeti.jordanGL (a ^ s) ((a ^ s : ℂˣ) * ((s : ℂ) * (a⁻¹ : ℂˣ))) := by
  have h1 : TauCeti.jordanGL a (1 : ℂ) =
      TauCeti.scalarUnipotentHom ℂ (a, Multiplicative.ofAdd (a⁻¹ : ℂˣ)) := by
    rw [TauCeti.scalarUnipotentHom_apply, toAdd_ofAdd, Units.mul_inv]
  rw [h1, ← map_zpow, prod_zpow, ← ofAdd_zsmul, TauCeti.scalarUnipotentHom_apply,
    toAdd_ofAdd, zsmul_eq_mul]

/-- For every nonzero integer `s`, conjugating the lower Jordan block `lowerTriGL a a 1` by
`TauCeti.jordanGL a 1 ^ s` never produces a scalar multiple of `lowerTriGL a a 1`. -/
theorem not_exists_scalar_zpow_jordanGL_conj_lowerTriGL (a : ℂˣ) {s : ℤ} (hs : s ≠ 0) :
    ¬ ∃ c : ℂˣ, TauCeti.jordanGL a (1 : ℂ) ^ s * lowerTriGL a a 1 *
        TauCeti.jordanGL a (1 : ℂ) ^ (-s) =
          Matrix.GeneralLinearGroup.scalar (Fin 2) c * lowerTriGL a a 1 := by
  rintro ⟨c, hc⟩
  have hrel : TauCeti.jordanGL a (1 : ℂ) ^ s * lowerTriGL a a 1 =
      Matrix.GeneralLinearGroup.scalar (Fin 2) c * lowerTriGL a a 1 *
        TauCeti.jordanGL a (1 : ℂ) ^ s := by
    calc TauCeti.jordanGL a (1 : ℂ) ^ s * lowerTriGL a a 1
        = TauCeti.jordanGL a (1 : ℂ) ^ s * lowerTriGL a a 1 *
            TauCeti.jordanGL a (1 : ℂ) ^ (-s) * TauCeti.jordanGL a (1 : ℂ) ^ s := by
          rw [zpow_neg, inv_mul_cancel_right]
      _ = Matrix.GeneralLinearGroup.scalar (Fin 2) c * lowerTriGL a a 1 *
            TauCeti.jordanGL a (1 : ℂ) ^ s := by rw [hc]
  rw [zpow_jordanGL_one a s] at hrel
  have h10 := congrArg (fun g : GL (Fin 2) ℂ ↦ (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0) hrel
  have h00 := congrArg (fun g : GL (Fin 2) ℂ ↦ (g : Matrix (Fin 2) (Fin 2) ℂ) 0 0) hrel
  simp only [Units.val_mul, TauCeti.coe_jordanGL, Matrix.GeneralLinearGroup.coe_scalar,
    Matrix.scalar_apply, Matrix.mul_apply, Fin.sum_univ_two, lowerTriGL_apply_zero_zero,
    lowerTriGL_apply_zero_one, lowerTriGL_apply_one_zero, lowerTriGL_apply_one_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.of_apply,
    Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne _ (by decide : (1 : Fin 2) ≠ 0),
    Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1), zero_mul, mul_zero, mul_one,
    zero_add, add_zero] at h10 h00
  have hc1 : (c : ℂ) = 1 := mul_right_cancel₀ (a ^ s).ne_zero (by linear_combination -h10)
  rw [hc1, one_mul] at h00
  exact mul_ne_zero (a ^ s).ne_zero (mul_ne_zero (Int.cast_ne_zero.mpr hs) a⁻¹.ne_zero)
    (by linear_combination h00)

/-- For every `a : ℂˣ` and positive integer `n`, the Jordan subquandle $M_a$ inside
`Quandle.ConjN (-n) (GL (Fin 2) ℂ)` has infinite type (`⊤`). -/
theorem type_glJordanSubquandle {n : ℕ} (hn : 0 < n) (a : ℂˣ) :
    Quandle.type (glJordanSubquandle (-(n : ℤ)) a) = ⊤ := by
  rw [Quandle.type_eq_top_iff]
  intro k hk hnq
  let p : glJordanSubquandle (-(n : ℤ)) a :=
    ⟨Quandle.ConjN.ofVal (TauCeti.jordanGL a 1), mem_glJordanSubquandle.mpr (IsConj.refl _)⟩
  let x : glJordanSubquandle (-(n : ℤ)) a :=
    ⟨Quandle.ConjN.ofVal (lowerTriGL a a 1),
      mem_glJordanSubquandle.mpr (mem_jordanClass_iff.mp (lowerJordan_mem_jordanClass a))⟩
  have hpx := congrArg (fun u : glJordanSubquandle (-(n : ℤ)) a ↦ u.1.val)
    (Quandle.isNQuandle_iff.mp hnq p x)
  rw [val_pow_innerAut_subquandle_conjN] at hpx
  have hs : (k : ℤ) * (-(n : ℤ)) ≠ 0 := mul_ne_zero (by omega) (by omega)
  exact not_exists_scalar_zpow_jordanGL_conj_lowerTriGL a hs ⟨1, by simpa using hpx⟩

/-- For every positive integer `n`, `Quandle.ConjN (-n) (GL (Fin 2) ℂ)` has infinite type (`⊤`). -/
theorem type_conjN_gl2 {n : ℕ} (hn : 0 < n) :
    Quandle.type (Quandle.ConjN (-(n : ℤ)) (GL (Fin 2) ℂ)) = ⊤ :=
  type_eq_top_of_subquandle (glJordanSubquandle (-(n : ℤ)) 1) (type_glJordanSubquandle hn 1)

/-- For every positive integer `n`, `Quandle.ConjN n (GL (Fin 2) ℂ)` has infinite type (`⊤`). -/
theorem type_conjN_pos_gl2 {n : ℕ} (hn : 0 < n) :
    Quandle.type (Quandle.ConjN (n : ℤ) (GL (Fin 2) ℂ)) = ⊤ :=
  (Quandle.type_congr (conjNNegEquiv (n : ℤ) (GL (Fin 2) ℂ))).symm.trans (type_conjN_gl2 hn)

/-- The conjugation quandle `Quandle.Conj (GL (Fin 2) ℂ)` has infinite type (`⊤`). -/
theorem type_conj_gl2 : Quandle.type (Quandle.Conj (GL (Fin 2) ℂ)) = ⊤ :=
  (Quandle.type_congr ((conjNNegEquiv 1 (GL (Fin 2) ℂ)).trans (Quandle.conjNOneEquivConj _))).symm
    |>.trans (type_conjN_gl2 Nat.one_pos)

end ComponentsGL2

/-! ### $n$-Subquandles in $\mathrm{GL}(2, \mathbb{C})$ and First Main Theorem -/

section NSubquandlesGL2

/-- Every matrix in $M_{a \omega_1, a \omega_2}$ with $\omega_1^n = \omega_2^n = 1$ satisfies
$X^n = a^n I$. -/
theorem pow_eq_scalar_of_mem_glDiagSubquandle {m : ℤ} {n : ℕ} {ω₁ ω₂ : ℂˣ}
    (hω₁ : ω₁ ^ n = 1) (hω₂ : ω₂ ^ n = 1) (a : ℂˣ) {x : Quandle.ConjN m (GL (Fin 2) ℂ)}
    (hx : x ∈ glDiagSubquandle m (a * ω₁) (a * ω₂)) :
    x.val ^ n = Matrix.GeneralLinearGroup.scalar (Fin 2) (a ^ n) := by
  obtain ⟨c, hc⟩ := isConj_iff.mp (mem_glDiagSubquandle.mp hx).symm
  have hdiag : TauCeti.diagGL ![a * ω₁, a * ω₂] ^ n =
      Matrix.GeneralLinearGroup.scalar (Fin 2) (a ^ n) := by
    rw [diagGL_pair_pow, mul_pow, mul_pow, hω₁, hω₂, mul_one, ← TauCeti.diagGL_const]
    congr 1
    ext i
    fin_cases i <;> rfl
  rw [← hc, conj_pow, hdiag,
    (Matrix.GeneralLinearGroup.scalar_commute (a ^ n) c).symm, mul_inv_cancel_right]

private lemma inv_scalar_conj (u : ℂˣ) (g : GL (Fin 2) ℂ) :
    (Matrix.GeneralLinearGroup.scalar (Fin 2) u)⁻¹ * g *
      Matrix.GeneralLinearGroup.scalar (Fin 2) u = g := by
  rw [← map_inv, Matrix.GeneralLinearGroup.scalar_commute u⁻¹ g, mul_assoc, ← map_mul,
    inv_mul_cancel, map_one, mul_one]

/-- If `ω₁ ^ n = 1` and `ω₂ ^ n = 1`, then $M_{a \omega_1, a \omega_2}$ is an `n`-subquandle of
`Quandle.ConjN (-1) (GL (Fin 2) ℂ)`. -/
theorem isNQuandle_glDiagSubquandle_of_pow_eq_one {n : ℕ} {ω₁ ω₂ : ℂˣ}
    (hω₁ : ω₁ ^ n = 1) (hω₂ : ω₂ ^ n = 1) (a : ℂˣ) :
    Quandle.IsNQuandle n (glDiagSubquandle (-1) (a * ω₁) (a * ω₂)) := by
  rw [Quandle.isNQuandle_iff]
  intro x y
  apply Subtype.ext
  apply Quandle.ConjN.ext
  rw [val_pow_innerAut_subquandle_conjN, show (n : ℤ) * (-1 : ℤ) = -(n : ℤ) by ring, neg_neg,
    zpow_neg, zpow_natCast, pow_eq_scalar_of_mem_glDiagSubquandle hω₁ hω₂ a x.2, inv_scalar_conj]

/-- If `ω₁ ^ n = 1` and `ω₂ ^ n = 1`, then $M_{a \omega_1, a \omega_2}$ is a trivial subquandle of
`Quandle.ConjN (-n) (GL (Fin 2) ℂ)`. -/
theorem isTrivial_glDiagSubquandle_conjN_of_pow_eq_one {n : ℕ} {ω₁ ω₂ : ℂˣ}
    (hω₁ : ω₁ ^ n = 1) (hω₂ : ω₂ ^ n = 1) (a : ℂˣ) :
    Shelf.IsTrivial (glDiagSubquandle (-(n : ℤ)) (a * ω₁) (a * ω₂)) := by
  rw [← isNQuandle_one_iff_isTrivial, Quandle.isNQuandle_iff]
  intro x y
  apply Subtype.ext
  apply Quandle.ConjN.ext
  rw [val_pow_innerAut_subquandle_conjN, Nat.cast_one, one_mul, neg_neg, zpow_neg, zpow_natCast,
    pow_eq_scalar_of_mem_glDiagSubquandle hω₁ hω₂ a x.2, inv_scalar_conj]

/-- If conjugating the upper-triangular Borel matrix `GL2Borel.mk a b 1` by
`diagGL ![a ^ d, b ^ d]` multiplies it by a scalar `u`, then `(a / b) ^ d = 1`. -/
theorem pow_eq_one_of_borel_diagGL_scalar {d : ℕ} {a b u : ℂˣ}
    (h : (TauCeti.diagGL ![a ^ d, b ^ d])⁻¹ * TauCeti.GL2Borel.mk a b (1 : ℂ) *
      TauCeti.diagGL ![a ^ d, b ^ d] * Matrix.GeneralLinearGroup.scalar (Fin 2) u =
        TauCeti.GL2Borel.mk a b (1 : ℂ)) :
    (a / b) ^ d = 1 := by
  have hrel : TauCeti.GL2Borel.mk a b (1 : ℂ) * TauCeti.diagGL ![a ^ d, b ^ d] *
      Matrix.GeneralLinearGroup.scalar (Fin 2) u =
      TauCeti.diagGL ![a ^ d, b ^ d] * TauCeti.GL2Borel.mk a b (1 : ℂ) := by
    calc TauCeti.GL2Borel.mk a b (1 : ℂ) * TauCeti.diagGL ![a ^ d, b ^ d] *
          Matrix.GeneralLinearGroup.scalar (Fin 2) u
        = TauCeti.diagGL ![a ^ d, b ^ d] * ((TauCeti.diagGL ![a ^ d, b ^ d])⁻¹ *
            TauCeti.GL2Borel.mk a b (1 : ℂ) * TauCeti.diagGL ![a ^ d, b ^ d] *
            Matrix.GeneralLinearGroup.scalar (Fin 2) u) := by group
      _ = TauCeti.diagGL ![a ^ d, b ^ d] * TauCeti.GL2Borel.mk a b (1 : ℂ) := by rw [h]
  have h00 := congrArg (fun g : GL (Fin 2) ℂ ↦ (g : Matrix (Fin 2) (Fin 2) ℂ) 0 0) hrel
  have h01 := congrArg (fun g : GL (Fin 2) ℂ ↦ (g : Matrix (Fin 2) (Fin 2) ℂ) 0 1) hrel
  simp only [Units.val_mul, TauCeti.GL2Borel.coe_mk, TauCeti.diagGL_coe,
    Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, Matrix.mul_diagonal,
    Matrix.diagonal_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Matrix.of_apply, one_mul, mul_one, Units.val_pow_eq_pow_val] at h00 h01
  have hu1 : (u : ℂ) = 1 :=
    mul_left_cancel₀ (mul_ne_zero a.ne_zero (pow_ne_zero d a.ne_zero)) (by linear_combination h00)
  rw [hu1, mul_one] at h01
  have hab_pow : a ^ d = b ^ d := Units.ext h01.symm
  rw [div_pow, hab_pow, div_self']

/-- For any `a b : ℂˣ` and `r m : ℕ`, $M_{a, b}$ inside `Quandle.ConjN (-m) (GL (Fin 2) ℂ)` is an
`r`-quandle if and only if `(a / b) ^ (r * m) = 1`. -/
theorem isNQuandle_glDiagSubquandle_conjN_iff {r m : ℕ} (a b : ℂˣ) :
    Quandle.IsNQuandle r (glDiagSubquandle (-(m : ℤ)) a b) ↔ (a / b) ^ (r * m) = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · by_cases hab : a = b
    · subst hab; simp
    · let p : glDiagSubquandle (-(m : ℤ)) a b :=
        ⟨Quandle.ConjN.ofVal (TauCeti.diagGL ![a, b]), mem_glDiagSubquandle.mpr (IsConj.refl _)⟩
      let x : glDiagSubquandle (-(m : ℤ)) a b :=
        ⟨Quandle.ConjN.ofVal (TauCeti.GL2Borel.mk a b 1),
          mem_glDiagSubquandle.mpr (mem_diagClass_iff.mp (borel_mem_diagClass hab 1))⟩
      have hpx := congrArg (fun u : glDiagSubquandle (-(m : ℤ)) a b ↦ u.1.val)
        (Quandle.isNQuandle_iff.mp h p x)
      rw [val_pow_innerAut_subquandle_conjN,
        show (r : ℤ) * (-(m : ℤ)) = -((r * m : ℕ) : ℤ) by push_cast; ring, neg_neg, zpow_neg,
        zpow_natCast, diagGL_pair_pow] at hpx
      exact pow_eq_one_of_borel_diagGL_scalar (u := 1) (by simpa using hpx)
  · rw [Quandle.isNQuandle_iff]
    intro x y
    apply Subtype.ext
    apply Quandle.ConjN.ext
    have ha : b * (a / b) = a := by rw [mul_comm b, div_mul_cancel]
    have hx' : Quandle.ConjN.ofVal x.1.val ∈ glDiagSubquandle (-1) (b * (a / b)) (b * 1) := by
      simpa only [mem_glDiagSubquandle, ha, mul_one] using mem_glDiagSubquandle.mp x.2
    rw [val_pow_innerAut_subquandle_conjN,
      show (r : ℤ) * (-(m : ℤ)) = -((r * m : ℕ) : ℤ) by push_cast; ring, neg_neg, zpow_neg,
      zpow_natCast, pow_eq_scalar_of_mem_glDiagSubquandle h (one_pow (r * m)) b hx',
      inv_scalar_conj]

/-- For `a b : ℂˣ` and `n : ℕ`, $M_{a, b}$ is an `n`-subquandle of
`Quandle.ConjN (-1) (GL (Fin 2) ℂ)` if and only if `(a / b) ^ n = 1`. -/
theorem isNQuandle_glDiagSubquandle_iff {n : ℕ} (a b : ℂˣ) :
    Quandle.IsNQuandle n (glDiagSubquandle (-1) a b) ↔ (a / b) ^ n = 1 := by
  simpa using isNQuandle_glDiagSubquandle_conjN_iff (r := n) (m := 1) a b

/-- For `a b : ℂˣ` and `0 < m`, the type of $M_{a, b}$ inside `Quandle.ConjN (-m) (GL (Fin 2) ℂ)`
is finite (`≠ ⊤`) if and only if `(a / b) ^ k = 1` for some positive integer `k`. -/
theorem type_glDiagSubquandle_ne_top_iff {m : ℕ} (hm : 0 < m) (a b : ℂˣ) :
    Quandle.type (glDiagSubquandle (-(m : ℤ)) a b) ≠ ⊤ ↔ ∃ k : ℕ, 0 < k ∧ (a / b) ^ k = 1 := by
  rw [ne_eq, Quandle.type_eq_top_iff]
  push Not
  refine ⟨fun ⟨r, hr, hnq⟩ ↦ ⟨r * m, Nat.mul_pos hr hm,
    (isNQuandle_glDiagSubquandle_conjN_iff a b).mp hnq⟩, fun ⟨k, hk, hpow⟩ ↦ ?_⟩
  exact ⟨k, hk, (isNQuandle_glDiagSubquandle_conjN_iff a b).mpr (by rw [pow_mul, hpow, one_pow])⟩

/-- Every connected component of `Quandle.ConjN (-1) (GL (Fin 2) ℂ)` having more than one element
is a non-trivial subquandle. -/
theorem not_isTrivial_of_nontrivial_orbit_gl2
    {C : Subquandle (Quandle.ConjN (-1) (GL (Fin 2) ℂ))}
    (hC : C ∈ Set.range orbitSubquandle) [Nontrivial C] : ¬ Shelf.IsTrivial C := by
  have hC' : C ∈ Set.range
      (orbitSubquandle (Q := Quandle.ConjN (-((1 : ℕ) : ℤ)) (GL (Fin 2) ℂ))) := hC
  rcases (mem_range_orbitSubquandle_gl2_iff Nat.one_pos).mp hC' with
    ⟨a, b, hab, rfl⟩ | ⟨a, rfl⟩ | ⟨a, rfl⟩
  · intro htriv
    have hpow := (isNQuandle_glDiagSubquandle_conjN_iff (r := 1) (m := 1) a b).mp
      (isNQuandle_one_iff_isTrivial.mpr htriv)
    rw [mul_one, pow_one, div_eq_one] at hpow
    exact hab hpow
  · rw [← isNQuandle_one_iff_isTrivial]
    exact Quandle.type_eq_top_iff.mp (type_glJordanSubquandle Nat.one_pos a) 1 Nat.one_pos
  · exfalso
    obtain ⟨u, v, huv⟩ := exists_pair_ne (glScalarSubquandle (-((1 : ℕ) : ℤ)) a)
    exact huv (Subtype.ext (Quandle.ConjN.ext
      ((mem_glScalarSubquandle.mp u.2).trans (mem_glScalarSubquandle.mp v.2).symm)))

/-- For every `n ≥ 2`, `Quandle.ConjN (-1) (GL (Fin 2) ℂ)` is not isomorphic to
`Quandle.ConjN (-n) (GL (Fin 2) ℂ)`. -/
theorem isEmpty_conjN_neg_one_gl2_equiv_conjN_neg {n : ℕ} (hn : 2 ≤ n) :
    IsEmpty (Quandle.ConjN (-1) (GL (Fin 2) ℂ) ≃◃ Quandle.ConjN (-(n : ℤ)) (GL (Fin 2) ℂ)) := by
  refine ⟨fun e ↦ ?_⟩
  have hn0 : n ≠ 0 := by omega
  let ζ : ℂˣ := Units.mk0 (Complex.exp (2 * Real.pi * Complex.I * (1 : ℕ) / n))
    (Complex.exp_ne_zero _)
  have hζ_ne : ζ ≠ 1 := by
    intro h1
    have hdvd := (Complex.exp_two_pi_mul_I_mul_div_eq_one_iff hn0).mp (congrArg Units.val h1)
    have := Nat.le_of_dvd Nat.one_pos hdvd
    omega
  have hζ_pow : ζ ^ n = 1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one, ← Complex.exp_nat_mul,
      show (n : ℂ) * (2 * Real.pi * Complex.I * (1 : ℕ) / n) =
        2 * Real.pi * Complex.I * (n : ℕ) / n by ring]
    exact (Complex.exp_two_pi_mul_I_mul_div_eq_one_iff hn0).mpr (dvd_refl n)
  let C : Subquandle (Quandle.ConjN (-(n : ℤ)) (GL (Fin 2) ℂ)) := glDiagSubquandle (-(n : ℤ)) 1 ζ
  have hC_orb : C ∈ Set.range orbitSubquandle :=
    (mem_range_orbitSubquandle_gl2_iff (by omega)).mpr (Or.inl ⟨1, ζ, hζ_ne.symm, rfl⟩)
  have hC_triv : Shelf.IsTrivial C := by
    have ht := isTrivial_glDiagSubquandle_conjN_of_pow_eq_one (one_pow n) hζ_pow 1
    rwa [one_mul, one_mul] at ht
  have hC_nt : Nontrivial C := by
    refine ⟨⟨Quandle.ConjN.ofVal (TauCeti.diagGL ![1, ζ]),
        mem_glDiagSubquandle.mpr (IsConj.refl _)⟩,
      ⟨Quandle.ConjN.ofVal (TauCeti.diagGL ![ζ, 1]),
        mem_glDiagSubquandle.mpr ((TauCeti.isConj_diagGL_iff ζ 1 1 ζ).mpr (Or.inr ⟨rfl, rfl⟩))⟩,
      fun heq ↦ ?_⟩
    have hmat := TauCeti.diagGL_injective (congrArg (fun u : C ↦ u.1.val) heq)
    exact hζ_ne (congrFun hmat 0).symm
  obtain ⟨x, hx⟩ := hC_orb
  let C' : Subquandle (Quandle.ConjN (-1) (GL (Fin 2) ℂ)) := C.map e.symm.toShelfHom
  have hC'_orb : C' ∈ Set.range orbitSubquandle :=
    ⟨e.symm x, by rw [← orbitSubquandle_map e.symm x, hx]⟩
  let eqv : C ≃◃ C' := subquandleMapEquiv e.symm C
  have hC'_nt : Nontrivial C' :=
    @Function.Injective.nontrivial C C' hC_nt eqv.toEquiv eqv.injective
  exact @not_isTrivial_of_nontrivial_orbit_gl2 C' hC'_orb hC'_nt
    ((Shelf.isTrivial_congr eqv).mp hC_triv)

/-- For every `n ≥ 2`, `Quandle.Conj (GL (Fin 2) ℂ)` is not isomorphic to
`Quandle.ConjN n (GL (Fin 2) ℂ)`. -/
theorem isEmpty_conj_gl2_equiv_conjN {n : ℕ} (hn : 2 ≤ n) :
    IsEmpty (Quandle.Conj (GL (Fin 2) ℂ) ≃◃ Quandle.ConjN (n : ℤ) (GL (Fin 2) ℂ)) :=
  ⟨fun e ↦ (isEmpty_conjN_neg_one_gl2_equiv_conjN_neg hn).false
    (((conjNNegEquiv 1 _).trans (Quandle.conjNOneEquivConj _)).trans
      (e.trans (conjNNegEquiv (n : ℤ) _).symm))⟩

/-- For every `n ≥ 2`, `Quandle.Conj (GL (Fin 2) ℂ)` is not isomorphic to
`Quandle.Iter n (Quandle.Conj (GL (Fin 2) ℂ))`. -/
theorem isEmpty_conj_gl2_equiv_iter {n : ℕ} (hn : 2 ≤ n) :
    IsEmpty (Quandle.Conj (GL (Fin 2) ℂ) ≃◃ Quandle.Iter (n : ℤ) (Quandle.Conj (GL (Fin 2) ℂ))) :=
  ⟨fun e ↦ (isEmpty_conj_gl2_equiv_conjN hn).false
    (e.trans (Quandle.Iter.conjEquivConjN (n : ℤ) (GL (Fin 2) ℂ)))⟩

end NSubquandlesGL2

end Papers.arxiv_2211_13360
