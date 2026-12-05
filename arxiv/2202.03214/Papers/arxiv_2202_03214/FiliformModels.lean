module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Ceballos, David A. Towers, "Abelian
   subalgebras and ideals of maximal dimension in Zinbiel algebras", arXiv:2202.03214,
   https://arxiv.org/abs/2202.03214, DOI: https://doi.org/10.1080/00927872.2022.2134409.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_03214.NullFiliform

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Canonical Filiform Zinbiel Models and Pairwise Non-Isomorphism

Construction and structural analysis of the canonical $n$-dimensional filiform Zinbiel algebra
models $\mathcal{F}_n^1$, $\mathcal{F}_n^2$, and $\mathcal{F}_n^3$ (`main.tex`:220–222 of
Ceballos–Towers, `arXiv:2202.03214`), their $1$-filiformity over an arbitrary field for $n \ge 3$,
and pairwise non-isomorphism for $n \ge 4$ over characteristic-zero fields via the dimensions of the
centre and left annihilator under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2202_03214.filiformStruct1`, `filiformStruct2`, `filiformStruct3`,
  `isZinbielOp_filiformStruct1`, `isZinbielOp_filiformStruct2`, `isZinbielOp_filiformStruct3`
- `Papers.arxiv_2202_03214.filiformModel1`, `filiformModel2`, `filiformModel3`,
  `filiformModel1_prec_single`, `filiformModel2_prec_single`, `filiformModel3_prec_single`,
  `lowerSeries_filiformModel1`, `lowerSeries_filiformModel2`, `lowerSeries_filiformModel3`,
  `isPFiliform_filiformModel1`, `isPFiliform_filiformModel2`, `isPFiliform_filiformModel3`
- `Papers.arxiv_2202_03214.leftAnnihilator`, `finrank_centre_congr`,
  `finrank_leftAnnihilator_congr`, `not_iso_filiformModel1_filiformModel2`,
  `not_iso_filiformModel1_filiformModel3`, `not_iso_filiformModel2_filiformModel3`

## Source correspondence

- `main.tex` (`arXiv:2202.03214`):
  - Section 4, canonical filiform models $\mathcal{F}_n^1, \mathcal{F}_n^2, \mathcal{F}_n^3$
    (L220–222).
-/

public section

namespace Papers.arxiv_2202_03214

/-! ### 1. Canonical filiform models $\mathcal{F}_n^1, \mathcal{F}_n^2, \mathcal{F}_n^3$ -/

section FiliformModels

/-- Structure constants of the first canonical $n$-dimensional filiform Zinbiel model
$\mathcal{F}_n^1$ in the 0-indexed standard basis (`i` corresponds to $e_{i+1}$):
$[e_{i+1}, e_{j+1}] = \binom{i+j+1}{j+1} e_{i+j+2}$ when $i + j + 1 < n - 1$, and $0$ otherwise. -/
def filiformStruct1 (F : Type*) [Field F] (n : ℕ) (i j m : Fin n) : F :=
  if i.1 + j.1 + 1 < n - 1 ∧ m.1 = i.1 + j.1 + 1 then
    ((Nat.choose (i.1 + j.1 + 1) (j.1 + 1) : ℕ) : F)
  else 0

theorem filiformStruct1_def (F : Type*) [Field F] (n : ℕ) (i j m : Fin n) :
    filiformStruct1 F n i j m =
      if i.1 + j.1 + 1 < n - 1 ∧ m.1 = i.1 + j.1 + 1 then
        ((Nat.choose (i.1 + j.1 + 1) (j.1 + 1) : ℕ) : F)
      else 0 := by rfl

/-- Structure constants of the second canonical $n$-dimensional filiform Zinbiel model
$\mathcal{F}_n^2$ in the 0-indexed standard basis: the binomial block of `filiformStruct1` together
with $[e_n, e_1] = e_{n-1}$. -/
def filiformStruct2 (F : Type*) [Field F] (n : ℕ) (i j m : Fin n) : F :=
  if i.1 + j.1 + 1 < n - 1 ∧ m.1 = i.1 + j.1 + 1 then
    ((Nat.choose (i.1 + j.1 + 1) (j.1 + 1) : ℕ) : F)
  else if i.1 = n - 1 ∧ j.1 = 0 ∧ m.1 = n - 2 then 1
  else 0

theorem filiformStruct2_def (F : Type*) [Field F] (n : ℕ) (i j m : Fin n) :
    filiformStruct2 F n i j m =
      if i.1 + j.1 + 1 < n - 1 ∧ m.1 = i.1 + j.1 + 1 then
        ((Nat.choose (i.1 + j.1 + 1) (j.1 + 1) : ℕ) : F)
      else if i.1 = n - 1 ∧ j.1 = 0 ∧ m.1 = n - 2 then 1
      else 0 := by rfl

/-- Structure constants of the third canonical $n$-dimensional filiform Zinbiel model
$\mathcal{F}_n^3$ in the 0-indexed standard basis: the binomial block of `filiformStruct1` together
with $[e_n, e_n] = e_{n-1}$. -/
def filiformStruct3 (F : Type*) [Field F] (n : ℕ) (i j m : Fin n) : F :=
  if i.1 + j.1 + 1 < n - 1 ∧ m.1 = i.1 + j.1 + 1 then
    ((Nat.choose (i.1 + j.1 + 1) (j.1 + 1) : ℕ) : F)
  else if i.1 = n - 1 ∧ j.1 = n - 1 ∧ m.1 = n - 2 then 1
  else 0

theorem filiformStruct3_def (F : Type*) [Field F] (n : ℕ) (i j m : Fin n) :
    filiformStruct3 F n i j m =
      if i.1 + j.1 + 1 < n - 1 ∧ m.1 = i.1 + j.1 + 1 then
        ((Nat.choose (i.1 + j.1 + 1) (j.1 + 1) : ℕ) : F)
      else if i.1 = n - 1 ∧ j.1 = n - 1 ∧ m.1 = n - 2 then 1
      else 0 := by rfl

/-- Two-parameter family unifying `filiformStruct1` (`a = 0, b = 0`), `filiformStruct2`
(`a = 1, b = 0`), and `filiformStruct3` (`a = 0, b = 1`) via $[e_n, e_1] = a e_{n-1}$ and
$[e_n, e_n] = b e_{n-1}$. -/
def filiformParamStruct (F : Type*) [Field F] (n : ℕ) (a b : F) (i j m : Fin n) : F :=
  if i.1 + j.1 + 1 < n - 1 ∧ m.1 = i.1 + j.1 + 1 then
    ((Nat.choose (i.1 + j.1 + 1) (j.1 + 1) : ℕ) : F)
  else if i.1 = n - 1 ∧ j.1 = 0 ∧ m.1 = n - 2 then a
  else if i.1 = n - 1 ∧ j.1 = n - 1 ∧ m.1 = n - 2 then b
  else 0

theorem filiformParamStruct_def (F : Type*) [Field F] (n : ℕ) (a b : F) (i j m : Fin n) :
    filiformParamStruct F n a b i j m =
      if i.1 + j.1 + 1 < n - 1 ∧ m.1 = i.1 + j.1 + 1 then
        ((Nat.choose (i.1 + j.1 + 1) (j.1 + 1) : ℕ) : F)
      else if i.1 = n - 1 ∧ j.1 = 0 ∧ m.1 = n - 2 then a
      else if i.1 = n - 1 ∧ j.1 = n - 1 ∧ m.1 = n - 2 then b
      else 0 := by rfl

private theorem filiformParamStruct_of_lt {F : Type*} [Field F] {n : ℕ} (a b : F) (i j m : Fin n)
    (hlt : i.1 + j.1 + 1 < n - 1) (hm : m.1 = i.1 + j.1 + 1) :
    filiformParamStruct F n a b i j m = ((Nat.choose (i.1 + j.1 + 1) (j.1 + 1) : ℕ) : F) := by
  rw [filiformParamStruct]; split_ifs <;> first | rfl | omega

private theorem filiformParamStruct_n1_zero {F : Type*} [Field F] {n : ℕ} (a b : F)
    (i j m : Fin n) (hi : i.1 = n - 1) (hj : j.1 = 0) (hm : m.1 = n - 2) :
    filiformParamStruct F n a b i j m = a := by
  rw [filiformParamStruct]; split_ifs <;> first | rfl | omega

private theorem filiformParamStruct_n1_n1 {F : Type*} [Field F] {n : ℕ} (hn : 3 ≤ n) (a b : F)
    (i j m : Fin n) (hi : i.1 = n - 1) (hj : j.1 = n - 1) (hm : m.1 = n - 2) :
    filiformParamStruct F n a b i j m = b := by
  rw [filiformParamStruct]; split_ifs <;> first | rfl | omega

private theorem filiformParamStruct_eq_zero {F : Type*} [Field F] {n : ℕ} (a b : F) (i j m : Fin n)
    (h1 : ¬ (i.1 + j.1 + 1 < n - 1 ∧ m.1 = i.1 + j.1 + 1))
    (h2 : ¬ (i.1 = n - 1 ∧ j.1 = 0 ∧ m.1 = n - 2))
    (h3 : ¬ (i.1 = n - 1 ∧ j.1 = n - 1 ∧ m.1 = n - 2)) :
    filiformParamStruct F n a b i j m = 0 := by
  simp only [filiformParamStruct, h1, h2, h3, ↓reduceIte]

private theorem filiformStruct1_eq_param {F : Type*} [Field F] (n : ℕ) :
    filiformStruct1 F n = filiformParamStruct F n 0 0 := by
  ext i j m; simp [filiformStruct1, filiformParamStruct]

private theorem filiformStruct2_eq_param {F : Type*} [Field F] (n : ℕ) :
    filiformStruct2 F n = filiformParamStruct F n 1 0 := by
  ext i j m; simp [filiformStruct2, filiformParamStruct]

private theorem filiformStruct3_eq_param {F : Type*} [Field F] (n : ℕ) (hn : 3 ≤ n) :
    filiformStruct3 F n = filiformParamStruct F n 0 1 := by
  ext i j m
  dsimp [filiformStruct3, filiformParamStruct]
  split_ifs <;> first | rfl | omega

private theorem choose_zinbiel_id (i j k : ℕ) :
    Nat.choose (i + j + 1) (j + 1) * Nat.choose (i + j + k + 2) (k + 1) =
      Nat.choose (i + j + k + 2) (j + k + 2) *
        (Nat.choose (j + k + 1) (k + 1) + Nat.choose (j + k + 1) (j + 1)) := by
  have hsymm : Nat.choose (j + k + 1) (j + 1) = Nat.choose (j + k + 1) k := by
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      Nat.choose_symm_add (a := j + 1) (b := k)
  rw [hsymm, Nat.add_comm (Nat.choose (j + k + 1) (k + 1)), ← Nat.choose_succ_succ' (j + k + 1) k]
  have hmul := Nat.choose_mul (n := i + j + k + 2) (k := j + k + 2) (s := k + 1) (by omega)
  rw [show j + k + 1 + 1 = j + k + 2 by omega, hmul,
    show i + j + k + 2 - (k + 1) = i + j + 1 by omega,
    show j + k + 2 - (k + 1) = j + 1 by omega, Nat.mul_comm]

/-- For `3 ≤ n` and any scalars `a, b : F`, `filiformParamStruct F n a b` satisfies the Zinbiel
identity. -/
theorem isZinbielOp_filiformParamStruct {F : Type*} [Field F] {n : ℕ} (hn : 3 ≤ n)
    (a b : F) : IsZinbielOp (structPrec (filiformParamStruct F n a b)) := by
  rw [isZinbielOp_structPrec_iff]
  intro i j k m
  by_cases hi : i.1 = n - 1
  · have hL : ∑ p : Fin n, filiformParamStruct F n a b i j p *
        filiformParamStruct F n a b p k m = 0 := Finset.sum_eq_zero fun p _ ↦ by
      by_cases hp : p.1 = n - 2
      · rw [filiformParamStruct_eq_zero a b p k m (by omega) (by omega) (by omega), mul_zero]
      · rw [filiformParamStruct_eq_zero a b i j p (by omega) (by omega) (by omega), zero_mul]
    have hR : ∑ q : Fin n, filiformParamStruct F n a b i q m *
        (filiformParamStruct F n a b j k q + filiformParamStruct F n a b k j q) = 0 :=
      Finset.sum_eq_zero fun q _ ↦ by
        by_cases hq : 1 ≤ q.1 ∧ q.1 ≤ n - 2
        · rw [filiformParamStruct_eq_zero a b i q m (by omega) (by omega) (by omega), zero_mul]
        · rw [filiformParamStruct_eq_zero a b j k q (by omega) (by omega) (by omega),
            filiformParamStruct_eq_zero a b k j q (by omega) (by omega) (by omega), add_zero,
            mul_zero]
    rw [hL, hR]
  · by_cases hjk : j.1 = n - 1 ∨ k.1 = n - 1
    · have hL : ∑ p : Fin n, filiformParamStruct F n a b i j p *
          filiformParamStruct F n a b p k m = 0 := Finset.sum_eq_zero fun p _ ↦ by
        rcases hjk with hj | hk
        · rw [filiformParamStruct_eq_zero a b i j p (by omega) (by omega) (by omega), zero_mul]
        · by_cases hp : p.1 = n - 1
          · rw [filiformParamStruct_eq_zero a b i j p (by omega) (by omega) (by omega), zero_mul]
          · rw [filiformParamStruct_eq_zero a b p k m (by omega) (by omega) (by omega), mul_zero]
      have hR : ∑ q : Fin n, filiformParamStruct F n a b i q m *
          (filiformParamStruct F n a b j k q + filiformParamStruct F n a b k j q) = 0 :=
        Finset.sum_eq_zero fun q _ ↦ by
          by_cases hq : q.1 = n - 2
          · rw [filiformParamStruct_eq_zero a b i q m (by omega) (by omega) (by omega), zero_mul]
          · rcases hjk with hj | hk <;>
              rw [filiformParamStruct_eq_zero a b j k q (by omega) (by omega) (by omega),
                filiformParamStruct_eq_zero a b k j q (by omega) (by omega) (by omega), add_zero,
                mul_zero]
      rw [hL, hR]
    · push Not at hjk
      obtain ⟨hj_ne, hk_ne⟩ := hjk
      by_cases hcond : i.1 + j.1 + k.1 + 2 < n - 1 ∧ m.1 = i.1 + j.1 + k.1 + 2
      · let p₀ : Fin n := ⟨i.1 + j.1 + 1, by omega⟩
        let q₀ : Fin n := ⟨j.1 + k.1 + 1, by omega⟩
        have hp₀v : p₀.1 = i.1 + j.1 + 1 := rfl
        have hq₀v : q₀.1 = j.1 + k.1 + 1 := rfl
        have hL : ∑ p : Fin n, filiformParamStruct F n a b i j p *
            filiformParamStruct F n a b p k m =
            ((Nat.choose (i.1 + j.1 + 1) (j.1 + 1) : ℕ) : F) *
              ((Nat.choose (i.1 + j.1 + k.1 + 2) (k.1 + 1) : ℕ) : F) := by
          rw [Finset.sum_eq_single p₀]
          · rw [filiformParamStruct_of_lt a b i j p₀ (by omega) hp₀v,
              filiformParamStruct_of_lt a b p₀ k m (by omega) (by omega)]
            simp only [hp₀v]
            congr 3; omega
          · intro p _ hp
            have hpv : p.1 ≠ i.1 + j.1 + 1 := fun h ↦ hp (Fin.ext h)
            rw [filiformParamStruct_eq_zero a b i j p (by omega) (by omega) (by omega), zero_mul]
          · intro h; exact (h (Finset.mem_univ _)).elim
        have hR : ∑ q : Fin n, filiformParamStruct F n a b i q m *
            (filiformParamStruct F n a b j k q + filiformParamStruct F n a b k j q) =
            ((Nat.choose (i.1 + j.1 + k.1 + 2) (j.1 + k.1 + 2) : ℕ) : F) *
              (((Nat.choose (j.1 + k.1 + 1) (k.1 + 1) : ℕ) : F) +
                ((Nat.choose (j.1 + k.1 + 1) (j.1 + 1) : ℕ) : F)) := by
          rw [Finset.sum_eq_single q₀]
          · rw [filiformParamStruct_of_lt a b i q₀ m (by dsimp [q₀]; omega) (by dsimp [q₀]; omega),
              filiformParamStruct_of_lt a b j k q₀ (by omega) hq₀v,
              filiformParamStruct_of_lt a b k j q₀ (by omega) (by dsimp [q₀]; omega)]
            rw [show i.1 + q₀.1 + 1 = i.1 + j.1 + k.1 + 2 by dsimp [q₀]; omega,
              show k.1 + j.1 + 1 = j.1 + k.1 + 1 by omega]
          · intro q _ hq
            have hqv : q.1 ≠ j.1 + k.1 + 1 := fun h ↦ hq (Fin.ext h)
            rw [filiformParamStruct_eq_zero a b j k q (by omega) (by omega) (by omega),
              filiformParamStruct_eq_zero a b k j q (by omega) (by omega) (by omega), add_zero,
              mul_zero]
          · intro h; exact (h (Finset.mem_univ _)).elim
        rw [hL, hR]
        simpa only [Nat.cast_mul, Nat.cast_add] using
          congrArg (Nat.cast : ℕ → F) (choose_zinbiel_id i.1 j.1 k.1)
      · have hL : ∑ p : Fin n, filiformParamStruct F n a b i j p *
            filiformParamStruct F n a b p k m = 0 := Finset.sum_eq_zero fun p _ ↦ by
          by_cases hp : p.1 = i.1 + j.1 + 1 ∧ i.1 + j.1 + 1 < n - 1
          · rw [filiformParamStruct_eq_zero a b p k m (by omega) (by omega) (by omega), mul_zero]
          · rw [filiformParamStruct_eq_zero a b i j p (by omega) (by omega) (by omega), zero_mul]
        have hR : ∑ q : Fin n, filiformParamStruct F n a b i q m *
            (filiformParamStruct F n a b j k q + filiformParamStruct F n a b k j q) = 0 :=
          Finset.sum_eq_zero fun q _ ↦ by
            by_cases hq : q.1 = j.1 + k.1 + 1 ∧ j.1 + k.1 + 1 < n - 1
            · rw [filiformParamStruct_eq_zero a b i q m (by omega) (by omega) (by omega), zero_mul]
            · rw [filiformParamStruct_eq_zero a b j k q (by omega) (by omega) (by omega),
                filiformParamStruct_eq_zero a b k j q (by omega) (by omega) (by omega), add_zero,
                mul_zero]
        rw [hL, hR]

/-- For `3 ≤ n`, `filiformStruct1 F n` defines a Zinbiel algebra operation on `Fin n → F`. -/
theorem isZinbielOp_filiformStruct1 {F : Type*} [Field F] {n : ℕ} (hn : 3 ≤ n) :
    IsZinbielOp (structPrec (filiformStruct1 F n)) := by
  rw [filiformStruct1_eq_param]; exact isZinbielOp_filiformParamStruct hn 0 0

/-- For `3 ≤ n`, `filiformStruct2 F n` defines a Zinbiel algebra operation on `Fin n → F`. -/
theorem isZinbielOp_filiformStruct2 {F : Type*} [Field F] {n : ℕ} (hn : 3 ≤ n) :
    IsZinbielOp (structPrec (filiformStruct2 F n)) := by
  rw [filiformStruct2_eq_param]; exact isZinbielOp_filiformParamStruct hn 1 0

/-- For `3 ≤ n`, `filiformStruct3 F n` defines a Zinbiel algebra operation on `Fin n → F`. -/
theorem isZinbielOp_filiformStruct3 {F : Type*} [Field F] {n : ℕ} (hn : 3 ≤ n) :
    IsZinbielOp (structPrec (filiformStruct3 F n)) := by
  rw [filiformStruct3_eq_param n hn]; exact isZinbielOp_filiformParamStruct hn 0 1

/-- The canonical $n$-dimensional filiform Zinbiel algebra $\mathcal{F}_n^1$ (`3 ≤ n`). -/
def filiformModel1 (F : Type*) [Field F] (n : ℕ) (hn : 3 ≤ n) : ZinbielAlgebra F (Fin n → F) :=
  ofStruct (filiformStruct1 F n) (isZinbielOp_filiformStruct1 hn)

/-- The canonical $n$-dimensional filiform Zinbiel algebra $\mathcal{F}_n^2$ (`3 ≤ n`). -/
def filiformModel2 (F : Type*) [Field F] (n : ℕ) (hn : 3 ≤ n) : ZinbielAlgebra F (Fin n → F) :=
  ofStruct (filiformStruct2 F n) (isZinbielOp_filiformStruct2 hn)

/-- The canonical $n$-dimensional filiform Zinbiel algebra $\mathcal{F}_n^3$ (`3 ≤ n`). -/
def filiformModel3 (F : Type*) [Field F] (n : ℕ) (hn : 3 ≤ n) : ZinbielAlgebra F (Fin n → F) :=
  ofStruct (filiformStruct3 F n) (isZinbielOp_filiformStruct3 hn)

theorem filiformModel1_def (F : Type*) [Field F] (n : ℕ) (hn : 3 ≤ n) :
    filiformModel1 F n hn = ofStruct (filiformStruct1 F n) (isZinbielOp_filiformStruct1 hn) := by
  rfl

theorem filiformModel2_def (F : Type*) [Field F] (n : ℕ) (hn : 3 ≤ n) :
    filiformModel2 F n hn = ofStruct (filiformStruct2 F n) (isZinbielOp_filiformStruct2 hn) := by
  rfl

theorem filiformModel3_def (F : Type*) [Field F] (n : ℕ) (hn : 3 ≤ n) :
    filiformModel3 F n hn = ofStruct (filiformStruct3 F n) (isZinbielOp_filiformStruct3 hn) := by
  rfl

/-- `filiformModel1` equals the `(0, 0)` specialization of `filiformParamStruct`. -/
theorem filiformModel1_eq_param {F : Type*} [Field F] {n : ℕ} (hn : 3 ≤ n) :
    filiformModel1 F n hn =
      ofStruct (filiformParamStruct F n 0 0) (isZinbielOp_filiformParamStruct hn 0 0) := by
  simp only [filiformModel1_def, filiformStruct1_eq_param]

/-- `filiformModel2` equals the `(1, 0)` specialization of `filiformParamStruct`. -/
theorem filiformModel2_eq_param {F : Type*} [Field F] {n : ℕ} (hn : 3 ≤ n) :
    filiformModel2 F n hn =
      ofStruct (filiformParamStruct F n 1 0) (isZinbielOp_filiformParamStruct hn 1 0) := by
  simp only [filiformModel2_def, filiformStruct2_eq_param]

/-- `filiformModel3` equals the `(0, 1)` specialization of `filiformParamStruct`. -/
theorem filiformModel3_eq_param {F : Type*} [Field F] {n : ℕ} (hn : 3 ≤ n) :
    filiformModel3 F n hn =
      ofStruct (filiformParamStruct F n 0 1) (isZinbielOp_filiformParamStruct hn 0 1) := by
  simp only [filiformModel3_def, filiformStruct3_eq_param n hn]

private theorem filiformParam_prec_single {F : Type*} [Field F] {n : ℕ} (hn : 3 ≤ n) (a b : F)
    (i j : Fin n) :
    (ofStruct (filiformParamStruct F n a b) (isZinbielOp_filiformParamStruct hn a b)).prec
      (Pi.single i 1) (Pi.single j 1) =
      if hlt : i.1 + j.1 + 1 < n - 1 then
        ((Nat.choose (i.1 + j.1 + 1) (j.1 + 1) : ℕ) : F) • Pi.single ⟨i.1 + j.1 + 1, by omega⟩ 1
      else if i.1 = n - 1 ∧ j.1 = 0 then a • Pi.single ⟨n - 2, by omega⟩ 1
      else if i.1 = n - 1 ∧ j.1 = n - 1 then b • Pi.single ⟨n - 2, by omega⟩ 1
      else 0 := by
  ext m; rw [ofStruct_prec_single]
  by_cases hlt : i.1 + j.1 + 1 < n - 1
  · simp only [hlt, ↓reduceDIte]
    by_cases hm : m.1 = i.1 + j.1 + 1
    · rw [filiformParamStruct_of_lt a b i j m hlt hm, show m = ⟨i.1 + j.1 + 1, by omega⟩ from
        Fin.ext hm]; simp
    · rw [filiformParamStruct_eq_zero a b i j m (by omega) (by omega) (by omega), Pi.smul_apply,
        Pi.single_eq_of_ne (fun h ↦ hm (congrArg Fin.val h)), smul_zero]
  · simp only [hlt, ↓reduceDIte]
    by_cases h2 : i.1 = n - 1 ∧ j.1 = 0
    · simp only [h2, and_self, ↓reduceIte]
      by_cases hm : m.1 = n - 2
      · rw [filiformParamStruct_n1_zero a b i j m h2.1 h2.2 hm,
          show m = ⟨n - 2, by omega⟩ from Fin.ext hm]; simp
      · rw [filiformParamStruct_eq_zero a b i j m (by omega) (by omega) (by omega), Pi.smul_apply,
          Pi.single_eq_of_ne (fun h ↦ hm (congrArg Fin.val h)), smul_zero]
    · simp only [h2, ↓reduceIte]
      by_cases h3 : i.1 = n - 1 ∧ j.1 = n - 1
      · simp only [h3, and_self, ↓reduceIte]
        by_cases hm : m.1 = n - 2
        · rw [filiformParamStruct_n1_n1 hn a b i j m h3.1 h3.2 hm,
            show m = ⟨n - 2, by omega⟩ from Fin.ext hm]; simp
        · rw [filiformParamStruct_eq_zero a b i j m (by omega) (by omega) (by omega), Pi.smul_apply,
            Pi.single_eq_of_ne (fun h ↦ hm (congrArg Fin.val h)), smul_zero]
      · simp only [h3, ↓reduceIte, Pi.zero_apply]
        exact filiformParamStruct_eq_zero a b i j m (by omega) (by omega) (by omega)

/-- Explicit product of standard basis vectors in `filiformModel1`. -/
theorem filiformModel1_prec_single {F : Type*} [Field F] {n : ℕ} (hn : 3 ≤ n) (i j : Fin n) :
    (filiformModel1 F n hn).prec (Pi.single i 1) (Pi.single j 1) =
      if hlt : i.1 + j.1 + 1 < n - 1 then
        ((Nat.choose (i.1 + j.1 + 1) (j.1 + 1) : ℕ) : F) • Pi.single ⟨i.1 + j.1 + 1, by omega⟩ 1
      else 0 := by
  rw [filiformModel1_eq_param hn, filiformParam_prec_single hn 0 0 i j]; simp

/-- Explicit product of standard basis vectors in `filiformModel2`. -/
theorem filiformModel2_prec_single {F : Type*} [Field F] {n : ℕ} (hn : 3 ≤ n) (i j : Fin n) :
    (filiformModel2 F n hn).prec (Pi.single i 1) (Pi.single j 1) =
      if hlt : i.1 + j.1 + 1 < n - 1 then
        ((Nat.choose (i.1 + j.1 + 1) (j.1 + 1) : ℕ) : F) • Pi.single ⟨i.1 + j.1 + 1, by omega⟩ 1
      else if i.1 = n - 1 ∧ j.1 = 0 then Pi.single ⟨n - 2, by omega⟩ 1
      else 0 := by
  rw [filiformModel2_eq_param hn, filiformParam_prec_single hn 1 0 i j]; simp

/-- Explicit product of standard basis vectors in `filiformModel3`. -/
theorem filiformModel3_prec_single {F : Type*} [Field F] {n : ℕ} (hn : 3 ≤ n) (i j : Fin n) :
    (filiformModel3 F n hn).prec (Pi.single i 1) (Pi.single j 1) =
      if hlt : i.1 + j.1 + 1 < n - 1 then
        ((Nat.choose (i.1 + j.1 + 1) (j.1 + 1) : ℕ) : F) • Pi.single ⟨i.1 + j.1 + 1, by omega⟩ 1
      else if i.1 = n - 1 ∧ j.1 = n - 1 then Pi.single ⟨n - 2, by omega⟩ 1
      else 0 := by
  rw [filiformModel3_eq_param hn, filiformParam_prec_single hn 0 1 i j]
  by_cases h1 : i.1 + j.1 + 1 < n - 1
  · simp [h1]
  · simp only [h1, ↓reduceDIte]
    split_ifs <;> first | omega | simp

/-- Every product in `ofStruct (filiformParamStruct F n a b)` vanishes at coordinate `0` and at
coordinates `≥ n - 1`. -/
theorem prec_filiformParam_eq_zero {F : Type*} [Field F] {n : ℕ} (hn : 3 ≤ n) (a b : F)
    (x y : Fin n → F) {m : Fin n} (hm : m.1 = 0 ∨ n - 1 ≤ m.1) :
    (ofStruct (filiformParamStruct F n a b) (isZinbielOp_filiformParamStruct hn a b)).prec x y m =
      0 := by
  rw [ofStruct_prec_apply]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  rw [filiformParamStruct_eq_zero a b i j m (by omega) (by omega) (by omega), mul_zero]

/-- Explicit coordinate formula for `ofStruct (filiformParamStruct F n a b)` at
`1 ≤ m.1 ≤ n - 2`. -/
theorem prec_filiformParam_apply_mid {F : Type*} [Field F] {n : ℕ} (hn : 3 ≤ n) (a b : F)
    (x y : Fin n → F) {m : Fin n} (hm1 : 1 ≤ m.1) (hm2 : m.1 ≤ n - 2) :
    (ofStruct (filiformParamStruct F n a b) (isZinbielOp_filiformParamStruct hn a b)).prec x y m =
      (∑ j : Fin m.1,
        x ⟨m.1 - 1 - j.1, by omega⟩ * y ⟨j.1, by omega⟩ * ((Nat.choose m.1 (j.1 + 1) : ℕ) : F)) +
      if m.1 = n - 2 then
        a * x ⟨n - 1, by omega⟩ * y ⟨0, by omega⟩ +
          b * x ⟨n - 1, by omega⟩ * y ⟨n - 1, by omega⟩
      else 0 := by
  classical
  rw [ofStruct_prec_apply]
  let iN : Fin n := ⟨n - 1, by omega⟩
  have hiNv : iN.1 = n - 1 := rfl
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ iN)]
  congr 1
  · rw [Finset.sum_comm]
    have hsub : (∑ j : Fin n, ∑ i ∈ Finset.univ.erase iN,
        x i * y j * filiformParamStruct F n a b i j m) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < m.1),
          x ⟨m.1 - 1 - j.1, by omega⟩ * y j * ((Nat.choose m.1 (j.1 + 1) : ℕ) : F) := by
      trans (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < m.1),
          ∑ i ∈ Finset.univ.erase iN, x i * y j * filiformParamStruct F n a b i j m)
      · symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hiv1 : i.1 ≠ n - 1 := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
        rw [filiformParamStruct_eq_zero a b i j m (by omega) (by omega) (by omega), mul_zero]
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjlt : j.1 < m.1 := (Finset.mem_filter.mp hj).2
        let i₀ : Fin n := ⟨m.1 - 1 - j.1, by omega⟩
        have hi₀v : i₀.1 = m.1 - 1 - j.1 := rfl
        have hi₀_mem : i₀ ∈ Finset.univ.erase iN := by
          simp only [Finset.mem_erase, Finset.mem_univ, and_true]
          exact fun h ↦ by have := congrArg Fin.val h; omega
        rw [Finset.sum_eq_single i₀]
        · rw [filiformParamStruct_of_lt a b i₀ j m (by omega) (by omega)]
          simp only [hi₀v]
          congr 3; omega
        · intro i hi hne
          have hiv1 : i.1 ≠ n - 1 := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
          have hiv2 : i.1 ≠ m.1 - 1 - j.1 := fun h ↦ hne (Fin.ext h)
          rw [filiformParamStruct_eq_zero a b i j m (by omega) (by omega) (by omega), mul_zero]
        · intro h; exact (h hi₀_mem).elim
    rw [hsub]
    refine Finset.sum_bij (fun j hj ↦ ⟨j.1, (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun j₁ _ j₂ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun k _ ↦ ⟨⟨k.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  · by_cases hm : m.1 = n - 2
    · simp only [hm, ↓reduceIte]
      let j₀ : Fin n := ⟨0, by omega⟩
      have hj₀v : j₀.1 = 0 := rfl
      have hne0N : j₀ ≠ iN := fun h ↦ by have := congrArg Fin.val h; omega
      rw [← Finset.sum_subset (s₁ := {j₀, iN}) (Finset.subset_univ _), Finset.sum_pair hne0N]
      · rw [filiformParamStruct_n1_zero a b iN j₀ m hiNv hj₀v hm,
          filiformParamStruct_n1_n1 hn a b iN iN m hiNv hiNv hm]
        dsimp [j₀, iN]; ring
      · intro j _ hj
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        have hj0 : j.1 ≠ 0 := fun h ↦ hj.1 (Fin.ext h)
        have hjN : j.1 ≠ n - 1 := fun h ↦ hj.2 (Fin.ext h)
        rw [filiformParamStruct_eq_zero a b iN j m (by omega) (by omega) (by omega), mul_zero]
    · simp only [hm, ↓reduceIte]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [filiformParamStruct_eq_zero a b iN j m (by omega) (by omega) (by omega), mul_zero]

/-- Characterization of membership in the span of coordinate vectors `Pi.single j 1` for
`a ≤ j.1 < b`. -/
theorem mem_span_piSingle_Ico_iff {F : Type*} [Field F] {n a b : ℕ} (x : Fin n → F) :
    x ∈ Submodule.span F {y : Fin n → F | ∃ j : Fin n, a ≤ j.1 ∧ j.1 < b ∧ y = Pi.single j 1} ↔
      ∀ j : Fin n, ¬ (a ≤ j.1 ∧ j.1 < b) → x j = 0 := by
  constructor
  · intro hx
    refine Submodule.span_induction
      (p := fun y _ ↦ ∀ j : Fin n, ¬ (a ≤ j.1 ∧ j.1 < b) → y j = 0) ?_
      (fun _ _ ↦ rfl) (fun u v _ _ hu hv j hj ↦ by simp [hu j hj, hv j hj])
      (fun r u _ hu j hj ↦ by simp [hu j hj]) hx
    rintro _ ⟨i, hia, hib, rfl⟩ j hj
    exact Pi.single_eq_of_ne (fun h : j = i ↦ hj (by subst h; exact ⟨hia, hib⟩)) 1
  · intro hx
    classical
    have heq : x = ∑ i ∈ Finset.univ.filter (fun j : Fin n ↦ a ≤ j.1 ∧ j.1 < b),
        x i • Pi.single i 1 := by
      ext m; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hm : a ≤ m.1 ∧ m.1 < b
      · rw [Finset.sum_eq_single m]
        · simp
        · intro i _ him; rw [Pi.single_eq_of_ne (Ne.symm him), mul_zero]
        · intro h; exact (h (Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm⟩)).elim
      · rw [hx m hm, eq_comm]
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hmi : m ≠ i := fun h ↦ hm (by subst h; exact (Finset.mem_filter.mp hi).2)
        rw [Pi.single_eq_of_ne hmi, mul_zero]
    rw [heq]
    refine Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ _ ?_
    obtain ⟨_, hja, hjb⟩ := Finset.mem_filter.mp hj
    exact Submodule.subset_span ⟨j, hja, hjb, rfl⟩

/-- Dimension of the span of coordinate vectors `Pi.single j 1` for `a ≤ j.1 < b` (`b ≤ n`). -/
theorem finrank_span_piSingle_Ico (F : Type*) [Field F] {n a b : ℕ} (hb : b ≤ n) :
    Module.finrank F
      (Submodule.span F {x : Fin n → F | ∃ j : Fin n, a ≤ j.1 ∧ j.1 < b ∧ x = Pi.single j 1}) =
      b - a := by
  rcases le_or_gt b a with hba | hab
  · have hemp : {x : Fin n → F | ∃ j : Fin n, a ≤ j.1 ∧ j.1 < b ∧ x = Pi.single j 1} = ∅ := by
      ext x
      refine ⟨fun ⟨j, _, _, _⟩ ↦ by omega, False.elim⟩
    rw [hemp, Submodule.span_empty, finrank_bot]
    omega
  · let v : Fin (b - a) → (Fin n → F) := fun t ↦ Pi.single ⟨a + t.1, by omega⟩ 1
    let p : Fin (b - a) → Fin n := fun t ↦ ⟨a + t.1, by omega⟩
    have hrng : Set.range v =
        {x : Fin n → F | ∃ j : Fin n, a ≤ j.1 ∧ j.1 < b ∧ x = Pi.single j 1} := by
      ext x; simp only [Set.mem_range, Set.mem_ofPred_eq]
      refine ⟨fun ⟨t, ht⟩ ↦ ⟨p t, by dsimp [p]; omega, by dsimp [p]; omega, ht.symm⟩, ?_⟩
      rintro ⟨j, hja, hjb, rfl⟩
      exact ⟨⟨j.1 - a, by omega⟩, by dsimp [v]; congr 1; ext; dsimp; omega⟩
    rw [← hrng]
    refine finrank_span_range_eq_of_tri v p (fun t ↦ by simp [v, p]) (fun i j hij ↦ ?_)
    dsimp [v, p]
    exact Pi.single_eq_of_ne (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega) 1

private theorem prec_e0_single_pred {F : Type*} [Field F] {n : ℕ} (hn : 3 ≤ n) (a b : F)
    {j : Fin n} (hj1 : 1 ≤ j.1) (hj2 : j.1 < n - 1) :
    (ofStruct (filiformParamStruct F n a b) (isZinbielOp_filiformParamStruct hn a b)).prec
      (Pi.single ⟨0, by omega⟩ 1) (Pi.single ⟨j.1 - 1, by omega⟩ 1) = Pi.single j 1 := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let j₀ : Fin n := ⟨j.1 - 1, by omega⟩
  have hi₀v : i₀.1 = 0 := rfl
  have hj₀v : j₀.1 = j.1 - 1 := rfl
  ext m; rw [ofStruct_prec_single]
  by_cases hmj : m = j
  · rw [hmj, filiformParamStruct_of_lt a b i₀ j₀ j (by omega) (by omega), Pi.single_eq_same,
      hi₀v, hj₀v, show 0 + (j.1 - 1) + 1 = j.1 by omega, show j.1 - 1 + 1 = j.1 by omega,
      Nat.choose_self, Nat.cast_one]
  · have hmv : m.1 ≠ j.1 := fun h ↦ hmj (Fin.ext h)
    rw [filiformParamStruct_eq_zero a b i₀ j₀ m (by omega) (by omega) (by omega),
      Pi.single_eq_of_ne hmj]

private theorem lowerSeries_ofStruct_filiformParamStruct {F : Type*} [Field F] {n : ℕ}
    (hn : 3 ≤ n) (a b : F) {k : ℕ} (hk : 2 ≤ k) :
    lowerSeries
        (ofStruct (filiformParamStruct F n a b) (isZinbielOp_filiformParamStruct hn a b)) k =
      Submodule.span F
        {x : Fin n → F | ∃ j : Fin n, k - 1 ≤ j.1 ∧ j.1 < n - 1 ∧ x = Pi.single j 1} := by
  let Z := ofStruct (filiformParamStruct F n a b) (isZinbielOp_filiformParamStruct hn a b)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk; clear hk
  induction d with
  | zero =>
    change lowerSeries Z 2 = _; rw [lowerSeries_two]
    refine le_antisymm (mulSubmodule_le_iff.mpr fun x _ y _ ↦ ?_) (Submodule.span_le.mpr ?_)
    · rw [mem_span_piSingle_Ico_iff]
      exact fun m hm ↦ prec_filiformParam_eq_zero hn a b x y (by omega)
    · rintro _ ⟨j, hj1, hj2, rfl⟩
      rw [← prec_e0_single_pred hn a b (by omega) hj2]
      exact prec_mem_mulSubmodule Submodule.mem_top Submodule.mem_top
  | succ d ih =>
    rw [show 2 + (d + 1) = (2 + d) + 1 by omega, lowerSeries_succ Z (by omega), ih]
    refine le_antisymm (mulSubmodule_le_iff.mpr fun x _ y hy ↦ ?_) (Submodule.span_le.mpr ?_)
    · rw [mem_span_piSingle_Ico_iff] at hy ⊢
      intro m hm
      by_cases hm_out : m.1 = 0 ∨ n - 1 ≤ m.1
      · exact prec_filiformParam_eq_zero hn a b x y hm_out
      · rw [prec_filiformParam_apply_mid hn a b x y (by omega) (by omega)]
        have hs : (∑ j : Fin m.1,
            x ⟨m.1 - 1 - j.1, by omega⟩ * y ⟨j.1, by omega⟩ *
              ((Nat.choose m.1 (j.1 + 1) : ℕ) : F)) = 0 :=
          Finset.sum_eq_zero fun j _ ↦ by
            have hjy : y ⟨j.1, by omega⟩ = 0 := hy ⟨j.1, by omega⟩ (by simp; omega)
            rw [hjy, mul_zero, zero_mul]
        have htail : (if m.1 = n - 2 then
            a * x ⟨n - 1, by omega⟩ * y ⟨0, by omega⟩ +
              b * x ⟨n - 1, by omega⟩ * y ⟨n - 1, by omega⟩ else 0) = 0 := by
          split_ifs with hm2
          · have hy0 : y ⟨0, by omega⟩ = 0 := hy ⟨0, by omega⟩ (by simp)
            have hyN : y ⟨n - 1, by omega⟩ = 0 := hy ⟨n - 1, by omega⟩ (by simp)
            rw [hy0, hyN, mul_zero, mul_zero, add_zero]
          · rfl
        rw [hs, htail, add_zero]
    · rintro _ ⟨j, hj1, hj2, rfl⟩
      rw [← prec_e0_single_pred hn a b (by omega) hj2]
      exact prec_mem_mulSubmodule Submodule.mem_top
        (Submodule.subset_span ⟨⟨j.1 - 1, by omega⟩, by simp; omega, by simp; omega, rfl⟩)

private theorem isPFiliform_ofStruct_filiformParamStruct {F : Type*} [Field F] {n : ℕ}
    (hn : 3 ≤ n) (a b : F) :
    IsPFiliform
      (ofStruct (filiformParamStruct F n a b) (isZinbielOp_filiformParamStruct hn a b)) 1 := by
  let Z := ofStruct (filiformParamStruct F n a b) (isZinbielOp_filiformParamStruct hn a b)
  have hbot : lowerSeries Z n = ⊥ := by
    rw [lowerSeries_ofStruct_filiformParamStruct hn a b (by omega : 2 ≤ n), Submodule.span_eq_bot]
    rintro x ⟨j, _, _, _⟩; omega
  rw [isPFiliform_iff, isNilpotent_iff, Module.finrank_fin_fun F]
  refine ⟨⟨n, by omega, hbot⟩, Or.inl (by omega), fun i hi2 hle ↦ ?_⟩
  rw [lowerSeries_ofStruct_filiformParamStruct hn a b hi2,
    finrank_span_piSingle_Ico F (by omega : n - 1 ≤ n)]
  omega

/-- Explicit lower central series of `filiformModel1` for `k ≥ 2`. -/
theorem lowerSeries_filiformModel1 {F : Type*} [Field F] {n : ℕ} (hn : 3 ≤ n) {k : ℕ}
    (hk : 2 ≤ k) :
    lowerSeries (filiformModel1 F n hn) k =
      Submodule.span F
        {x : Fin n → F | ∃ j : Fin n, k - 1 ≤ j.1 ∧ j.1 < n - 1 ∧ x = Pi.single j 1} := by
  rw [filiformModel1_eq_param hn]; exact lowerSeries_ofStruct_filiformParamStruct hn 0 0 hk

/-- Explicit lower central series of `filiformModel2` for `k ≥ 2`. -/
theorem lowerSeries_filiformModel2 {F : Type*} [Field F] {n : ℕ} (hn : 3 ≤ n) {k : ℕ}
    (hk : 2 ≤ k) :
    lowerSeries (filiformModel2 F n hn) k =
      Submodule.span F
        {x : Fin n → F | ∃ j : Fin n, k - 1 ≤ j.1 ∧ j.1 < n - 1 ∧ x = Pi.single j 1} := by
  rw [filiformModel2_eq_param hn]; exact lowerSeries_ofStruct_filiformParamStruct hn 1 0 hk

/-- Explicit lower central series of `filiformModel3` for `k ≥ 2`. -/
theorem lowerSeries_filiformModel3 {F : Type*} [Field F] {n : ℕ} (hn : 3 ≤ n) {k : ℕ}
    (hk : 2 ≤ k) :
    lowerSeries (filiformModel3 F n hn) k =
      Submodule.span F
        {x : Fin n → F | ∃ j : Fin n, k - 1 ≤ j.1 ∧ j.1 < n - 1 ∧ x = Pi.single j 1} := by
  rw [filiformModel3_eq_param hn]; exact lowerSeries_ofStruct_filiformParamStruct hn 0 1 hk

/-- Over any field `F` and for `3 ≤ n`, `filiformModel1 F n hn` is $1$-filiform. -/
theorem isPFiliform_filiformModel1 {F : Type*} [Field F] {n : ℕ} (hn : 3 ≤ n) :
    IsPFiliform (filiformModel1 F n hn) 1 := by
  rw [filiformModel1_eq_param hn]; exact isPFiliform_ofStruct_filiformParamStruct hn 0 0

/-- Over any field `F` and for `3 ≤ n`, `filiformModel2 F n hn` is $1$-filiform. -/
theorem isPFiliform_filiformModel2 {F : Type*} [Field F] {n : ℕ} (hn : 3 ≤ n) :
    IsPFiliform (filiformModel2 F n hn) 1 := by
  rw [filiformModel2_eq_param hn]; exact isPFiliform_ofStruct_filiformParamStruct hn 1 0

/-- Over any field `F` and for `3 ≤ n`, `filiformModel3 F n hn` is $1$-filiform. -/
theorem isPFiliform_filiformModel3 {F : Type*} [Field F] {n : ℕ} (hn : 3 ≤ n) :
    IsPFiliform (filiformModel3 F n hn) 1 := by
  rw [filiformModel3_eq_param hn]; exact isPFiliform_ofStruct_filiformParamStruct hn 0 1

end FiliformModels

/-! ### 2. Left annihilator, centre, and pairwise non-isomorphism -/

section NonIsomorphism

/-- The left annihilator `{x ∈ A | ∀ y : A, [x, y] = 0}` of a Zinbiel algebra `Z` as an
`R`-submodule. -/
def leftAnnihilator {R A : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A]
    (Z : ZinbielAlgebra R A) : Submodule R A where
  carrier := {x : A | ∀ y : A, Z.prec x y = 0}
  add_mem' {a b} ha hb y := by rw [map_add, LinearMap.add_apply, ha y, hb y, add_zero]
  zero_mem' y := by rw [map_zero, LinearMap.zero_apply]
  smul_mem' r {x} hx y := by rw [map_smul, LinearMap.smul_apply, hx y, smul_zero]

theorem leftAnnihilator_def {R A : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A]
    (Z : ZinbielAlgebra R A) :
    (leftAnnihilator Z : Set A) = {x : A | ∀ y : A, Z.prec x y = 0} := by rfl

@[simp] theorem mem_leftAnnihilator_iff {R A : Type*} [CommSemiring R] [AddCommMonoid A]
    [Module R A] {Z : ZinbielAlgebra R A} {x : A} :
    x ∈ leftAnnihilator Z ↔ ∀ y : A, Z.prec x y = 0 := Iff.rfl

/-- A Zinbiel algebra isomorphism maps the centre onto the centre. -/
theorem centre_map_eq {R A B : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A]
    [AddCommMonoid B] [Module R B] {Z₁ : ZinbielAlgebra R A} {Z₂ : ZinbielAlgebra R B}
    (e : A ≃ₗ[R] B) (he : IsZinbielHom Z₁.prec Z₂.prec e.toLinearMap) :
    (centre Z₁).map e.toLinearMap = centre Z₂ := by
  ext z; simp only [Submodule.mem_map, mem_centre_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩ w
    obtain ⟨y, rfl⟩ := e.surjective w
    have h1 : e (Z₁.prec x y) = Z₂.prec (e.toLinearMap x) (e y) := he x y
    have h2 : e (Z₁.prec y x) = Z₂.prec (e y) (e.toLinearMap x) := he y x
    rw [(hx y).1, map_zero] at h1; rw [(hx y).2, map_zero] at h2
    exact ⟨h1.symm, h2.symm⟩
  · intro hz
    refine ⟨e.symm z, fun y ↦ ?_, e.apply_symm_apply z⟩
    have h1 : e (Z₁.prec (e.symm z) y) = Z₂.prec z (e y) := by simpa using he (e.symm z) y
    have h2 : e (Z₁.prec y (e.symm z)) = Z₂.prec (e y) z := by simpa using he y (e.symm z)
    rw [(hz (e y)).1] at h1; rw [(hz (e y)).2] at h2
    exact ⟨(map_eq_zero_iff e e.injective).mp h1, (map_eq_zero_iff e e.injective).mp h2⟩

/-- A Zinbiel algebra isomorphism maps the left annihilator onto the left annihilator. -/
theorem leftAnnihilator_map_eq {R A B : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A]
    [AddCommMonoid B] [Module R B] {Z₁ : ZinbielAlgebra R A} {Z₂ : ZinbielAlgebra R B}
    (e : A ≃ₗ[R] B) (he : IsZinbielHom Z₁.prec Z₂.prec e.toLinearMap) :
    (leftAnnihilator Z₁).map e.toLinearMap = leftAnnihilator Z₂ := by
  ext z; simp only [Submodule.mem_map, mem_leftAnnihilator_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩ w
    obtain ⟨y, rfl⟩ := e.surjective w
    have h1 : e (Z₁.prec x y) = Z₂.prec (e.toLinearMap x) (e y) := he x y
    rw [hx y, map_zero] at h1; exact h1.symm
  · intro hz
    refine ⟨e.symm z, fun y ↦ ?_, e.apply_symm_apply z⟩
    have h1 : e (Z₁.prec (e.symm z) y) = Z₂.prec z (e y) := by simpa using he (e.symm z) y
    rw [hz (e y)] at h1; exact (map_eq_zero_iff e e.injective).mp h1

/-- Linear-isomorphism invariance of the dimension of `centre`. -/
theorem finrank_centre_congr {F A B : Type*} [Field F] [AddCommGroup A] [Module F A]
    [AddCommGroup B] [Module F B] {Z₁ : ZinbielAlgebra F A} {Z₂ : ZinbielAlgebra F B}
    (e : A ≃ₗ[F] B) (he : IsZinbielHom Z₁.prec Z₂.prec e.toLinearMap) :
    Module.finrank F (centre Z₁) = Module.finrank F (centre Z₂) := by
  rw [← centre_map_eq e he, (e.submoduleMap (centre Z₁)).finrank_eq]

/-- Linear-isomorphism invariance of the dimension of `leftAnnihilator`. -/
theorem finrank_leftAnnihilator_congr {F A B : Type*} [Field F] [AddCommGroup A] [Module F A]
    [AddCommGroup B] [Module F B] {Z₁ : ZinbielAlgebra F A} {Z₂ : ZinbielAlgebra F B}
    (e : A ≃ₗ[F] B) (he : IsZinbielHom Z₁.prec Z₂.prec e.toLinearMap) :
    Module.finrank F (leftAnnihilator Z₁) = Module.finrank F (leftAnnihilator Z₂) := by
  rw [← leftAnnihilator_map_eq e he, (e.submoduleMap (leftAnnihilator Z₁)).finrank_eq]

private theorem prec_e0_coord_succ {F : Type*} [Field F] {n : ℕ} (hn : 3 ≤ n) (a b : F)
    (x : Fin n → F) {j : ℕ} (hj : j ≤ n - 3) :
    (ofStruct (filiformParamStruct F n a b) (isZinbielOp_filiformParamStruct hn a b)).prec
      (Pi.single ⟨0, by omega⟩ 1) x ⟨j + 1, by omega⟩ = x ⟨j, by omega⟩ := by
  let m : Fin n := ⟨j + 1, by omega⟩
  have hmv : m.1 = j + 1 := rfl
  rw [prec_filiformParam_apply_mid hn a b _ x (m := m) (by omega) (by omega)]
  have hne : (⟨n - 1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ :=
    fun h ↦ by have := congrArg Fin.val h; simp at this; omega
  have htail : (if m.1 = n - 2 then
      a * (Pi.single ⟨0, by omega⟩ (1 : F) : Fin n → F) ⟨n - 1, by omega⟩ * x ⟨0, by omega⟩ +
        b * (Pi.single ⟨0, by omega⟩ (1 : F) : Fin n → F) ⟨n - 1, by omega⟩ *
          x ⟨n - 1, by omega⟩ else 0) = 0 := by
    split_ifs <;> simp [Pi.single_eq_of_ne hne]
  rw [htail, add_zero]
  let k₀ : Fin m.1 := ⟨j, by omega⟩
  rw [Finset.sum_eq_single k₀]
  · simp [k₀, hmv, Nat.choose_self]
  · intro k _ hk
    have hkv : k.1 ≠ j := fun h ↦ hk (Fin.ext h)
    have hne' : (⟨m.1 - 1 - k.1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ :=
      fun h ↦ by have := congrArg Fin.val h; simp [hmv] at this; omega
    rw [Pi.single_eq_of_ne hne', zero_mul, zero_mul]
  · intro h; exact (h (Finset.mem_univ _)).elim

private theorem mem_centre_filiformParam_iff {F : Type*} [Field F] {n : ℕ} (hn : 3 ≤ n)
    (a b : F) (x : Fin n → F) :
    x ∈ centre (ofStruct (filiformParamStruct F n a b) (isZinbielOp_filiformParamStruct hn a b)) ↔
      (∀ i : Fin n, i.1 ≤ n - 3 → x i = 0) ∧
        a * x ⟨n - 1, by omega⟩ = 0 ∧ b * x ⟨n - 1, by omega⟩ = 0 := by
  let m₂ : Fin n := ⟨n - 2, by omega⟩
  have hm₂v : m₂.1 = n - 2 := rfl
  have hne0N : (⟨n - 1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ :=
    fun h ↦ by have := congrArg Fin.val h; simp at this; omega
  rw [mem_centre_iff]
  constructor
  · intro hx
    have hlow : ∀ i : Fin n, i.1 ≤ n - 3 → x i = 0 := fun i hi ↦
      (prec_e0_coord_succ hn a b x hi).symm.trans
        (congrFun (hx (Pi.single ⟨0, by omega⟩ 1)).2 ⟨i.1 + 1, by omega⟩)
    have hsum0 : ∀ y : Fin n → F, (∑ j : Fin m₂.1,
        x ⟨m₂.1 - 1 - j.1, by omega⟩ * y ⟨j.1, by omega⟩ *
          ((Nat.choose m₂.1 (j.1 + 1) : ℕ) : F)) = 0 := fun y ↦
      Finset.sum_eq_zero fun j _ ↦ by
        rw [hlow ⟨m₂.1 - 1 - j.1, by omega⟩ (by simp [hm₂v]; omega), zero_mul, zero_mul]
    have ha0 : a * x ⟨n - 1, by omega⟩ = 0 := by
      have h0 := congrFun (hx (Pi.single ⟨0, by omega⟩ 1)).1 m₂
      rw [prec_filiformParam_apply_mid hn a b x _ (by omega) (by omega), hsum0, zero_add,
        Pi.zero_apply] at h0
      simp only [hm₂v, ↓reduceIte, Pi.single_eq_same, Pi.single_eq_of_ne hne0N, mul_one, mul_zero,
        add_zero] at h0
      exact h0
    have hb0 : b * x ⟨n - 1, by omega⟩ = 0 := by
      have h0 := congrFun (hx (Pi.single ⟨n - 1, by omega⟩ 1)).1 m₂
      rw [prec_filiformParam_apply_mid hn a b x _ (by omega) (by omega), hsum0, zero_add,
        Pi.zero_apply] at h0
      simp only [hm₂v, ↓reduceIte, Pi.single_eq_same, Pi.single_eq_of_ne hne0N.symm, mul_one,
        mul_zero, zero_add] at h0
      exact h0
    exact ⟨hlow, ha0, hb0⟩
  · rintro ⟨hlow, ha0, hb0⟩ y
    constructor <;> ext m <;> by_cases hm : m.1 = 0 ∨ n - 1 ≤ m.1
    · exact prec_filiformParam_eq_zero hn a b x y hm
    · rw [prec_filiformParam_apply_mid hn a b x y (by omega) (by omega), Pi.zero_apply]
      have hs : (∑ j : Fin m.1,
          x ⟨m.1 - 1 - j.1, by omega⟩ * y ⟨j.1, by omega⟩ *
            ((Nat.choose m.1 (j.1 + 1) : ℕ) : F)) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by
          rw [hlow ⟨m.1 - 1 - j.1, by omega⟩ (by simp; omega), zero_mul, zero_mul]
      rw [hs, zero_add]; split_ifs
      · rw [ha0, hb0, zero_mul, zero_mul, add_zero]
      · rfl
    · exact prec_filiformParam_eq_zero hn a b y x hm
    · rw [prec_filiformParam_apply_mid hn a b y x (by omega) (by omega), Pi.zero_apply]
      have hs : (∑ j : Fin m.1,
          y ⟨m.1 - 1 - j.1, by omega⟩ * x ⟨j.1, by omega⟩ *
            ((Nat.choose m.1 (j.1 + 1) : ℕ) : F)) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by
          rw [hlow ⟨j.1, by omega⟩ (by simp; omega), mul_zero, zero_mul]
      rw [hs, zero_add]; split_ifs
      · rw [hlow ⟨0, by omega⟩ (by simp), mul_zero, zero_add,
          show b * y ⟨n - 1, by omega⟩ * x ⟨n - 1, by omega⟩ =
            y ⟨n - 1, by omega⟩ * (b * x ⟨n - 1, by omega⟩) by ring, hb0, mul_zero]
      · rfl

/-- For `3 ≤ n`, the centre of `filiformModel1 F n hn` has dimension `2` (spanned by
$e_{n-1}$ and $e_n$). -/
theorem finrank_centre_filiformModel1 {F : Type*} [Field F] {n : ℕ} (hn : 3 ≤ n) :
    Module.finrank F (centre (filiformModel1 F n hn)) = 2 := by
  have heq : centre (filiformModel1 F n hn) =
      Submodule.span F
        {x : Fin n → F | ∃ j : Fin n, n - 2 ≤ j.1 ∧ j.1 < n ∧ x = Pi.single j 1} := by
    rw [filiformModel1_eq_param hn]; ext x
    rw [mem_centre_filiformParam_iff hn 0 0, mem_span_piSingle_Ico_iff]
    exact ⟨fun ⟨hlow, _, _⟩ j hj ↦ hlow j (by omega),
      fun hx ↦ ⟨fun i hi ↦ hx i (by omega), by simp, by simp⟩⟩
  rw [heq, finrank_span_piSingle_Ico F le_rfl]; omega

/-- For `3 ≤ n`, the centre of `filiformModel2 F n hn` has dimension `1` (spanned by
$e_{n-1}$). -/
theorem finrank_centre_filiformModel2 {F : Type*} [Field F] {n : ℕ} (hn : 3 ≤ n) :
    Module.finrank F (centre (filiformModel2 F n hn)) = 1 := by
  have heq : centre (filiformModel2 F n hn) =
      Submodule.span F
        {x : Fin n → F | ∃ j : Fin n, n - 2 ≤ j.1 ∧ j.1 < n - 1 ∧ x = Pi.single j 1} := by
    rw [filiformModel2_eq_param hn]; ext x
    rw [mem_centre_filiformParam_iff hn 1 0, mem_span_piSingle_Ico_iff]
    refine ⟨fun ⟨hlow, ha0, _⟩ j hj ↦ ?_, fun hx ↦ ⟨fun i hi ↦ hx i (by omega), ?_, by simp⟩⟩
    · by_cases hlt : j.1 ≤ n - 3
      · exact hlow j hlt
      · have hj_eq : j = ⟨n - 1, by omega⟩ := Fin.ext (by have := j.2; simp; omega)
        rw [hj_eq]
        simpa using ha0
    · rw [hx ⟨n - 1, by omega⟩ (by simp), mul_zero]
  rw [heq, finrank_span_piSingle_Ico F (by omega : n - 1 ≤ n)]; omega

/-- For `3 ≤ n`, the centre of `filiformModel3 F n hn` has dimension `1` (spanned by
$e_{n-1}$). -/
theorem finrank_centre_filiformModel3 {F : Type*} [Field F] {n : ℕ} (hn : 3 ≤ n) :
    Module.finrank F (centre (filiformModel3 F n hn)) = 1 := by
  have heq : centre (filiformModel3 F n hn) =
      Submodule.span F
        {x : Fin n → F | ∃ j : Fin n, n - 2 ≤ j.1 ∧ j.1 < n - 1 ∧ x = Pi.single j 1} := by
    rw [filiformModel3_eq_param hn]; ext x
    rw [mem_centre_filiformParam_iff hn 0 1, mem_span_piSingle_Ico_iff]
    refine ⟨fun ⟨hlow, _, hb0⟩ j hj ↦ ?_, fun hx ↦ ⟨fun i hi ↦ hx i (by omega), by simp, ?_⟩⟩
    · by_cases hlt : j.1 ≤ n - 3
      · exact hlow j hlt
      · have hj_eq : j = ⟨n - 1, by omega⟩ := Fin.ext (by have := j.2; simp; omega)
        rw [hj_eq]
        simpa using hb0
    · rw [hx ⟨n - 1, by omega⟩ (by simp), mul_zero]
  rw [heq, finrank_span_piSingle_Ico F (by omega : n - 1 ≤ n)]; omega

private theorem mem_leftAnnihilator_filiformParam_iff {F : Type*} [Field F] [CharZero F] {n : ℕ}
    (hn : 4 ≤ n) (a b : F) (x : Fin n → F) :
    x ∈ leftAnnihilator
        (ofStruct (filiformParamStruct F n a b)
          (isZinbielOp_filiformParamStruct (by omega) a b)) ↔
      (∀ i : Fin n, i.1 < n - 3 → x i = 0) ∧
        ((n - 2 : ℕ) : F) * x ⟨n - 3, by omega⟩ + a * x ⟨n - 1, by omega⟩ = 0 ∧
        b * x ⟨n - 1, by omega⟩ = 0 := by
  let m₂ : Fin n := ⟨n - 2, by omega⟩
  have hm₂v : m₂.1 = n - 2 := rfl
  have hne0N : (⟨n - 1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ :=
    fun h ↦ by have := congrArg Fin.val h; simp at this; omega
  rw [mem_leftAnnihilator_iff]
  constructor
  · intro hx
    have hlt : ∀ i : Fin n, i.1 < n - 3 → x i = 0 := fun i hi ↦ by
      let m : Fin n := ⟨i.1 + 1, by omega⟩
      have hmv : m.1 = i.1 + 1 := rfl
      have hmn2 : m.1 ≠ n - 2 := by omega
      have h0 := congrFun (hx (Pi.single ⟨0, by omega⟩ 1)) m
      rw [prec_filiformParam_apply_mid (by omega) a b x _ (by omega) (by omega),
        Pi.zero_apply] at h0
      simp only [hmn2, ↓reduceIte, add_zero] at h0
      rw [Finset.sum_eq_single ⟨0, by omega⟩] at h0
      · simp only [hmv, Nat.add_sub_cancel, Nat.sub_zero, Fin.eta, Pi.single_eq_same, mul_one,
          zero_add, Nat.choose_one_right] at h0
        exact (mul_eq_zero.mp h0).resolve_right (Nat.cast_ne_zero.mpr (by omega))
      · intro j _ hj0
        have hne : (⟨j.1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ :=
          fun h ↦ hj0 (Fin.ext (Fin.mk.inj h))
        rw [Pi.single_eq_of_ne hne, mul_zero, zero_mul]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hrel1 : ((n - 2 : ℕ) : F) * x ⟨n - 3, by omega⟩ + a * x ⟨n - 1, by omega⟩ = 0 := by
      have h0 := congrFun (hx (Pi.single ⟨0, by omega⟩ 1)) m₂
      rw [prec_filiformParam_apply_mid (by omega) a b x _ (by omega) (by omega),
        Pi.zero_apply] at h0
      have hs : (∑ j : Fin m₂.1,
          x ⟨m₂.1 - 1 - j.1, by omega⟩ *
            (Pi.single ⟨0, by omega⟩ (1 : F) : Fin n → F) ⟨j.1, by omega⟩ *
            ((Nat.choose m₂.1 (j.1 + 1) : ℕ) : F)) =
          ((n - 2 : ℕ) : F) * x ⟨n - 3, by omega⟩ := by
        rw [Finset.sum_eq_single ⟨0, by omega⟩]
        · dsimp only
          rw [show (⟨m₂.1 - 1 - 0, by omega⟩ : Fin n) = ⟨n - 3, by omega⟩ from
            Fin.ext (by simp [hm₂v]; omega)]
          simp only [Pi.single_eq_same, mul_one, zero_add, hm₂v, Nat.choose_one_right]; ring
        · intro j _ hj0
          have hne : (⟨j.1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ :=
            fun h ↦ hj0 (Fin.ext (Fin.mk.inj h))
          rw [Pi.single_eq_of_ne hne, mul_zero, zero_mul]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hs] at h0
      simp only [hm₂v, ↓reduceIte, Pi.single_eq_same, Pi.single_eq_of_ne hne0N] at h0
      linear_combination h0
    have hrel2 : b * x ⟨n - 1, by omega⟩ = 0 := by
      have h0 := congrFun (hx (Pi.single ⟨n - 1, by omega⟩ 1)) m₂
      rw [prec_filiformParam_apply_mid (by omega) a b x _ (by omega) (by omega),
        Pi.zero_apply] at h0
      have hs : (∑ j : Fin m₂.1,
          x ⟨m₂.1 - 1 - j.1, by omega⟩ *
            (Pi.single ⟨n - 1, by omega⟩ (1 : F) : Fin n → F) ⟨j.1, by omega⟩ *
            ((Nat.choose m₂.1 (j.1 + 1) : ℕ) : F)) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by
          have hne : (⟨j.1, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ :=
            fun h ↦ by have := congrArg Fin.val h; simp at this; omega
          rw [Pi.single_eq_of_ne hne, mul_zero, zero_mul]
      rw [hs, zero_add] at h0
      simp only [hm₂v, ↓reduceIte, Pi.single_eq_same, Pi.single_eq_of_ne hne0N.symm] at h0
      linear_combination h0
    exact ⟨hlt, hrel1, hrel2⟩
  · rintro ⟨hlt, hrel1, hrel2⟩ y
    ext m
    by_cases hm : m.1 = 0 ∨ n - 1 ≤ m.1
    · exact prec_filiformParam_eq_zero (by omega) a b x y hm
    · rw [prec_filiformParam_apply_mid (by omega) a b x y (by omega) (by omega), Pi.zero_apply]
      by_cases hm2 : m.1 = n - 2
      · have hs : (∑ j : Fin m.1,
            x ⟨m.1 - 1 - j.1, by omega⟩ * y ⟨j.1, by omega⟩ *
              ((Nat.choose m.1 (j.1 + 1) : ℕ) : F)) =
            ((n - 2 : ℕ) : F) * x ⟨n - 3, by omega⟩ * y ⟨0, by omega⟩ := by
          rw [Finset.sum_eq_single ⟨0, by omega⟩]
          · dsimp only
            have hfin1 : (⟨m.1 - 1 - 0, by omega⟩ : Fin n) = ⟨n - 3, by omega⟩ :=
              Fin.ext (by simp [hm2]; omega)
            have hch1 : Nat.choose m.1 (0 + 1) = n - 2 := by rw [hm2, Nat.choose_one_right]
            rw [hfin1, hch1]; ring
          · intro j _ hj0
            have hjpos : 0 < j.1 := Nat.pos_of_ne_zero fun h ↦ hj0 (Fin.ext h)
            rw [hlt ⟨m.1 - 1 - j.1, by omega⟩ (by simp [hm2]; omega), zero_mul, zero_mul]
          · intro h; exact (h (Finset.mem_univ _)).elim
        rw [hs]; simp only [hm2, ↓reduceIte]
        linear_combination y ⟨0, by omega⟩ * hrel1 + y ⟨n - 1, by omega⟩ * hrel2
      · simp only [hm2, ↓reduceIte, add_zero]
        exact Finset.sum_eq_zero fun j _ ↦ by
          rw [hlt ⟨m.1 - 1 - j.1, by omega⟩ (by simp; omega), zero_mul, zero_mul]

/-- Over a characteristic-zero field `F` and for `4 ≤ n`, the left annihilator of
`filiformModel2 F n` has dimension `2` (spanned by $e_{n-1}$ and $e_{n-2} - (n - 2) e_n$). -/
theorem finrank_leftAnnihilator_filiformModel2 {F : Type*} [Field F] [CharZero F] {n : ℕ}
    (hn : 4 ≤ n) :
    Module.finrank F (leftAnnihilator (filiformModel2 F n (by omega))) = 2 := by
  let i₃ : Fin n := ⟨n - 3, by omega⟩
  let i₂ : Fin n := ⟨n - 2, by omega⟩
  let i₁ : Fin n := ⟨n - 1, by omega⟩
  have h23 : i₂ ≠ i₃ := fun h ↦ by have := congrArg Fin.val h; simp [i₂, i₃] at this; omega
  have h21 : i₂ ≠ i₁ := fun h ↦ by have := congrArg Fin.val h; simp [i₂, i₁] at this; omega
  have h31 : i₃ ≠ i₁ := fun h ↦ by have := congrArg Fin.val h; simp [i₃, i₁] at this; omega
  let v : Fin 2 → (Fin n → F) := fun t ↦
    if t.1 = 0 then Pi.single i₂ 1 else Pi.single i₃ 1 - ((n - 2 : ℕ) : F) • Pi.single i₁ 1
  let p : Fin 2 → Fin n := fun t ↦ if t.1 = 0 then i₂ else i₃
  have hspan : leftAnnihilator (filiformModel2 F n (by omega)) =
      Submodule.span F (Set.range v) := by
    rw [filiformModel2_eq_param (by omega)]
    apply le_antisymm
    · intro x hx
      obtain ⟨hlt, hrel1, _⟩ := (mem_leftAnnihilator_filiformParam_iff hn 1 0 x).mp hx
      have hx_eq : x = x i₂ • v 0 + x i₃ • v 1 := by
        ext m
        simp only [v, Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero, Pi.add_apply,
          Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        by_cases hmlt : m.1 < n - 3
        · have hm2 : m ≠ i₂ := fun h ↦ by have := congrArg Fin.val h; simp [i₂] at this; omega
          have hm3 : m ≠ i₃ := fun h ↦ by have := congrArg Fin.val h; simp [i₃] at this; omega
          have hm1 : m ≠ i₁ := fun h ↦ by have := congrArg Fin.val h; simp [i₁] at this; omega
          rw [hlt m hmlt, Pi.single_eq_of_ne hm2, Pi.single_eq_of_ne hm3, Pi.single_eq_of_ne hm1]
          ring
        · by_cases hm3 : m = i₃
          · rw [hm3, Pi.single_eq_of_ne h23.symm, Pi.single_eq_same, Pi.single_eq_of_ne h31]; ring
          · by_cases hm2 : m = i₂
            · rw [hm2, Pi.single_eq_same, Pi.single_eq_of_ne h23, Pi.single_eq_of_ne h21]; ring
            · have hm1 : m = i₁ := Fin.ext (by
                have : m.1 ≠ n - 3 := fun h ↦ hm3 (Fin.ext h)
                have : m.1 ≠ n - 2 := fun h ↦ hm2 (Fin.ext h)
                simp [i₁]; omega)
              rw [hm1, Pi.single_eq_of_ne h21.symm, Pi.single_eq_of_ne h31.symm, Pi.single_eq_same]
              change x i₁ = _
              linear_combination hrel1
      rw [hx_eq]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
    · rw [Submodule.span_le]
      rintro _ ⟨t, rfl⟩
      rw [SetLike.mem_coe, mem_leftAnnihilator_filiformParam_iff hn 1 0]
      fin_cases t
      · refine ⟨fun i hi ↦ ?_, ?_, by simp⟩
        · have hne : i ≠ i₂ := fun h ↦ by have := congrArg Fin.val h; simp [i₂] at this; omega
          simp [v, Pi.single_eq_of_ne hne]
        · change ((n - 2 : ℕ) : F) * v 0 i₃ + 1 * v 0 i₁ = 0
          simp [v, Pi.single_eq_of_ne h23.symm, Pi.single_eq_of_ne h21.symm]
      · refine ⟨fun i hi ↦ ?_, ?_, by simp⟩
        · have ha : i ≠ i₃ := fun h ↦ by have := congrArg Fin.val h; simp [i₃] at this; omega
          have hb : i ≠ i₁ := fun h ↦ by have := congrArg Fin.val h; simp [i₁] at this; omega
          simp [v, Pi.single_eq_of_ne ha, Pi.single_eq_of_ne hb]
        · change ((n - 2 : ℕ) : F) * v 1 i₃ + 1 * v 1 i₁ = 0
          simp [v, Pi.single_eq_of_ne h31, Pi.single_eq_of_ne h31.symm]
  rw [hspan]
  refine finrank_span_range_eq_of_tri v p (fun i ↦ ?_) (fun i j hij ↦ ?_)
  · fin_cases i
    · simp [v, p]
    · simp [v, p, Pi.single_eq_of_ne h31]
  · fin_cases i <;> fin_cases j
    · simp at hij
    · simp at hij
    · dsimp [v, p]; rw [Pi.single_eq_of_ne h23, Pi.single_eq_of_ne h21]; ring
    · simp at hij

/-- Over a characteristic-zero field `F` and for `4 ≤ n`, the left annihilator of
`filiformModel3 F n` has dimension `1` (spanned by $e_{n-1}$). -/
theorem finrank_leftAnnihilator_filiformModel3 {F : Type*} [Field F] [CharZero F] {n : ℕ}
    (hn : 4 ≤ n) :
    Module.finrank F (leftAnnihilator (filiformModel3 F n (by omega))) = 1 := by
  have heq_l : leftAnnihilator (filiformModel3 F n (by omega)) =
      Submodule.span F
        {x : Fin n → F | ∃ j : Fin n, n - 2 ≤ j.1 ∧ j.1 < n - 1 ∧ x = Pi.single j 1} := by
    rw [filiformModel3_eq_param (by omega)]; ext x
    rw [mem_leftAnnihilator_filiformParam_iff hn 0 1, mem_span_piSingle_Ico_iff]
    constructor
    · rintro ⟨hlt, hrel1, hrel2⟩ j hj
      by_cases hjlt : j.1 < n - 3
      · exact hlt j hjlt
      · by_cases hj3 : j.1 = n - 3
        · rw [show j = ⟨n - 3, by omega⟩ from Fin.ext hj3]
          simp only [zero_mul, add_zero] at hrel1
          exact (mul_eq_zero.mp hrel1).resolve_left (Nat.cast_ne_zero.mpr (by omega))
        · rw [show j = ⟨n - 1, by omega⟩ from Fin.ext (by simp; omega)]
          simpa using hrel2
    · intro hx
      refine ⟨fun i hi ↦ hx i (by omega), ?_, ?_⟩
      · rw [hx ⟨n - 3, by omega⟩ (by simp; omega), hx ⟨n - 1, by omega⟩ (by simp)]; ring
      · rw [hx ⟨n - 1, by omega⟩ (by simp), mul_zero]
  rw [heq_l, finrank_span_piSingle_Ico F (by omega : n - 1 ≤ n)]; omega

/-- Over any field `F` and for `4 ≤ n`, `filiformModel1` and `filiformModel2` are not isomorphic. -/
theorem not_iso_filiformModel1_filiformModel2 {F : Type*} [Field F] {n : ℕ} (hn : 4 ≤ n) :
    ¬ ∃ e : (Fin n → F) ≃ₗ[F] (Fin n → F),
      IsZinbielHom (filiformModel1 F n (by omega)).prec
        (filiformModel2 F n (by omega)).prec e.toLinearMap := by
  rintro ⟨e, he⟩
  have h := finrank_centre_congr e he
  rw [finrank_centre_filiformModel1 (by omega), finrank_centre_filiformModel2 (by omega)] at h
  omega

/-- Over any field `F` and for `4 ≤ n`, `filiformModel1` and `filiformModel3` are not isomorphic. -/
theorem not_iso_filiformModel1_filiformModel3 {F : Type*} [Field F] {n : ℕ} (hn : 4 ≤ n) :
    ¬ ∃ e : (Fin n → F) ≃ₗ[F] (Fin n → F),
      IsZinbielHom (filiformModel1 F n (by omega)).prec
        (filiformModel3 F n (by omega)).prec e.toLinearMap := by
  rintro ⟨e, he⟩
  have h := finrank_centre_congr e he
  rw [finrank_centre_filiformModel1 (by omega), finrank_centre_filiformModel3 (by omega)] at h
  omega

/-- Over a characteristic-zero field `F` and for `4 ≤ n`, `filiformModel2` and `filiformModel3` are
not isomorphic. -/
theorem not_iso_filiformModel2_filiformModel3 {F : Type*} [Field F] [CharZero F] {n : ℕ}
    (hn : 4 ≤ n) :
    ¬ ∃ e : (Fin n → F) ≃ₗ[F] (Fin n → F),
      IsZinbielHom (filiformModel2 F n (by omega)).prec
        (filiformModel3 F n (by omega)).prec e.toLinearMap := by
  rintro ⟨e, he⟩
  have h := finrank_leftAnnihilator_congr e he
  rw [finrank_leftAnnihilator_filiformModel2 hn, finrank_leftAnnihilator_filiformModel3 hn] at h
  omega

end NonIsomorphism

end Papers.arxiv_2202_03214
