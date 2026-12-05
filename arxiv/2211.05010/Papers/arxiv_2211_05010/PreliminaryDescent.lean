module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kalyan Chakraborty, Shubham Gupta, Azizul
   Hoque, "On a conjecture of Franu\v si\'c and Jadrijevi\' c: Counter-examples",
   arXiv:2211.05010, https://arxiv.org/abs/2211.05010. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Diophantine.DiophantineTuple.RingTuple
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.NumberTheory.Zsqrtd.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Preliminary Descent for Diophantine Quadruples in $\mathbb{Z}[\sqrt{d}]$

This module formalizes Section 1 (the Franušić–Jadrijević conjecture) and the Diophantine
quadruple descent, scaling, finiteness, and Euler-type completion lemmas of Section 2 of
Chakraborty, Gupta, and Hoque (`arXiv:2211.05010`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2211_05010.FranusicJadrijevicConjecture`, `franusicJadrijevicConjecture_def`,
  `franusicJadrijevicConjecture_iff`: the conjecture that every commutative ring has the
  Franušić–Jadrijević finiteness property.
* `Papers.arxiv_2211_05010.CoordModEq`, `coordModEq_def`, `coordModEq_iff`: componentwise
  congruence modulo $(c_1, c_2)$ in $\mathbb{Z}[\sqrt{d}]$.
* `Papers.arxiv_2211_05010.setS`, `Papers.arxiv_2211_05010.setT`, `mem_setS_iff`,
  `mem_setT_iff`, `setS_union_setT`, `disjoint_setS_setT`: the partition $\mathbb{Z}[\sqrt{d}] =
  \mathcal{S} \sqcup \mathcal{T}$ of Section 2.
* `Papers.arxiv_2211_05010.not_exists_quadruple_of_mem_setS`: for $d \equiv 2 \pmod 4$ and
  $n \in \mathcal{S}$, no $D(n)$-quadruple exists in $\mathbb{Z}[\sqrt{d}]$.
* `Papers.arxiv_2211_05010.quadruple_mul_left_of_not_isSquare`,
  `Papers.arxiv_2211_05010.quadruple_mul_left_zsqrtd`,
  `Papers.arxiv_2211_05010.counterexample_quadruple_mul_left_zsqrtd_one`:
  scaling $D(n)$-quadruples in $\mathbb{Z}[\sqrt{d}]$ to $D(w^2 n)$-quadruples and the $d = 1$
  zero-divisor counterexample.
* `Papers.arxiv_2211_05010.finite_conic_hyperbola_solutions`: finiteness of integer
  solutions to the simultaneous quadratic/hyperbolic system.
* `Papers.arxiv_2211_05010.isRingDiophantineTuple_eulerQuadruple_zsqrtd`: Euler-type quadruple
  construction $\{a, b, a + b + 2r, a + 4b + 4r\}$ in $\mathbb{Z}[\sqrt{d}]$.

## Source correspondence

* Section 1, `\label{Con1.1}`: `FranusicJadrijevicConjecture`,
  `franusicJadrijevicConjecture_def`, `franusicJadrijevicConjecture_iff`.
* Section 2, notations and `\mathcal{S}`, `\mathcal{T}`: `CoordModEq`, `coordModEq_def`,
  `coordModEq_iff`, `setS`, `setT`, `mem_setS_iff`, `mem_setT_iff`, `setS_union_setT`,
  `disjoint_setS_setT`.
* Section 2, `\label{thm2.1}`: `not_exists_quadruple_of_mem_setS`.
* Section 2, `\label{lemp}`: `quadruple_mul_left_of_not_isSquare`,
  `quadruple_mul_left_zsqrtd`, `counterexample_quadruple_mul_left_zsqrtd_one`.
* Section 2, `\label{lemm1}`: `finite_conic_hyperbola_solutions`.
* Section 2, `\label{lem2.1}`: `isRingDiophantineTuple_eulerQuadruple_zsqrtd`.

## Formalization Notes

* Section 2, `\label{lemp}`: $1 \in \mathbb{Z}$ is squarefree, yet $\mathbb{Z}[\sqrt{1}]$ has zero
  divisors $(1 + \sqrt{1})(1 - \sqrt{1}) = 0$, so scaling a $D(n)$-quadruple by a nonzero element
  $w \in \mathbb{Z}[\sqrt{1}]$ can produce $0$ (`counterexample_quadruple_mul_left_zsqrtd_one`).
  Requiring $d \neq 1$ (or $\neg \mathrm{IsSquare}\ d$) repairs the lemma.
-/

namespace Finset
export PaperLib.Finset (IsRingDiophantineTuple)
end Finset

public section

namespace Papers.arxiv_2211_05010

open PaperLib

universe u

/-! ### Conjecture 1.1 (Franušić–Jadrijević Conjecture) -/

/-- The Franušić–Jadrijević conjecture: for every commutative ring $R$, the existence of a
ring $D(n)$-quadruple in $R$ is equivalent to $n$ being a difference of two squares in $R$ for all
but finitely many nonzero $n \in R$. -/
def FranusicJadrijevicConjecture : Prop :=
  ∀ (R : Type u) [CommRing R], Ring.HasFranusicJadrijevicProperty R

/-- Defining formula for `FranusicJadrijevicConjecture`. -/
theorem franusicJadrijevicConjecture_def :
    FranusicJadrijevicConjecture.{u} =
      (∀ (R : Type u) [CommRing R], Ring.HasFranusicJadrijevicProperty R) := by
  rfl

/-- Unfolding characterization of `FranusicJadrijevicConjecture`. -/
@[simp low, grind =]
theorem franusicJadrijevicConjecture_iff :
    FranusicJadrijevicConjecture.{u} ↔
      ∀ (R : Type u) [CommRing R], Ring.HasFranusicJadrijevicProperty R := by
  exact Iff.rfl

/-! ### Section 2 Notations and the Partition $\mathcal{S} \sqcup \mathcal{T}$ -/

/-- Componentwise congruence modulo $(c_1, c_2)$ in $\mathbb{Z}[\sqrt{d}]$. -/
def CoordModEq {d : ℤ} (c₁ c₂ : ℤ) (x y : ℤ√d) : Prop :=
  x.re ≡ y.re [ZMOD c₁] ∧ x.im ≡ y.im [ZMOD c₂]

/-- Defining formula for `CoordModEq`. -/
theorem coordModEq_def {d : ℤ} (c₁ c₂ : ℤ) (x y : ℤ√d) :
    CoordModEq c₁ c₂ x y = (x.re ≡ y.re [ZMOD c₁] ∧ x.im ≡ y.im [ZMOD c₂]) := by
  rfl

/-- Unfolding characterization of `CoordModEq`. -/
@[simp, grind =]
theorem coordModEq_iff {d : ℤ} {c₁ c₂ : ℤ} {x y : ℤ√d} :
    CoordModEq c₁ c₂ x y ↔ x.re ≡ y.re [ZMOD c₁] ∧ x.im ≡ y.im [ZMOD c₂] := by
  exact Iff.rfl

/-- The nine residue classes modulo $(4, 4)$ in $\mathbb{Z}[\sqrt{d}]$ forming $\mathcal{S}$. -/
def setS (d : ℤ) : Set (ℤ√d) :=
  {n : ℤ√d | ∃ m k : ℤ,
    n = ⟨4 * m, 4 * k + 1⟩ ∨
    n = ⟨4 * m, 4 * k + 2⟩ ∨
    n = ⟨4 * m, 4 * k + 3⟩ ∨
    n = ⟨4 * m + 1, 4 * k + 1⟩ ∨
    n = ⟨4 * m + 1, 4 * k + 3⟩ ∨
    n = ⟨4 * m + 2, 4 * k + 1⟩ ∨
    n = ⟨4 * m + 2, 4 * k + 3⟩ ∨
    n = ⟨4 * m + 3, 4 * k + 1⟩ ∨
    n = ⟨4 * m + 3, 4 * k + 3⟩}

/-- The seven residue classes modulo $(4, 4)$ in $\mathbb{Z}[\sqrt{d}]$ forming $\mathcal{T}$. -/
def setT (d : ℤ) : Set (ℤ√d) :=
  {n : ℤ√d | ∃ m k : ℤ,
    n = ⟨4 * m, 4 * k⟩ ∨
    n = ⟨4 * m + 1, 4 * k⟩ ∨
    n = ⟨4 * m + 1, 4 * k + 2⟩ ∨
    n = ⟨4 * m + 2, 4 * k⟩ ∨
    n = ⟨4 * m + 2, 4 * k + 2⟩ ∨
    n = ⟨4 * m + 3, 4 * k⟩ ∨
    n = ⟨4 * m + 3, 4 * k + 2⟩}

/-- Membership characterization of `setS`: either the $\sqrt{d}$-coefficient is odd, or
$(n.\mathrm{re}, n.\mathrm{im}) \equiv (0, 2) \pmod{(4, 4)}$. -/
theorem mem_setS_iff {d : ℤ} {n : ℤ√d} :
    n ∈ setS d ↔ n.im % 2 = 1 ∨ (n.re % 4 = 0 ∧ n.im % 4 = 2) := by
  constructor
  · rintro ⟨m, k, h | h | h | h | h | h | h | h | h⟩ <;> subst h <;> simp <;> omega
  · rintro (him | ⟨hre, him⟩)
    · refine ⟨n.re / 4, n.im / 4, ?_⟩
      have mk_eq (a b : ℤ) (ha : n.re = a) (hb : n.im = b) : n = ⟨a, b⟩ := Zsqrtd.ext ha hb
      rcases (by omega : n.re % 4 = 0 ∨ n.re % 4 = 1 ∨ n.re % 4 = 2 ∨ n.re % 4 = 3) with
          hr | hr | hr | hr <;> rcases (by omega : n.im % 4 = 1 ∨ n.im % 4 = 3) with hi | hi <;>
        [exact Or.inl (mk_eq _ _ (by omega) (by omega));
         exact Or.inr (Or.inr (Or.inl (mk_eq _ _ (by omega) (by omega))));
         exact Or.inr (Or.inr (Or.inr (Or.inl (mk_eq _ _ (by omega) (by omega)))));
         exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (mk_eq _ _ (by omega) (by omega))))));
         exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
           (mk_eq _ _ (by omega) (by omega)))))));
         exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
           (mk_eq _ _ (by omega) (by omega))))))));
         exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
           (mk_eq _ _ (by omega) (by omega)))))))));
         exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
           (mk_eq _ _ (by omega) (by omega)))))))))]
    · exact ⟨n.re / 4, n.im / 4, Or.inr (Or.inl (Zsqrtd.ext (by dsimp only; omega)
        (by dsimp only; omega)))⟩

/-- Membership characterization of `setT`: the $\sqrt{d}$-coefficient is even and
$(n.\mathrm{re}, n.\mathrm{im}) \not\equiv (0, 2) \pmod{(4, 4)}$. -/
theorem mem_setT_iff {d : ℤ} {n : ℤ√d} :
    n ∈ setT d ↔ n.im % 2 = 0 ∧ ¬ (n.re % 4 = 0 ∧ n.im % 4 = 2) := by
  constructor
  · rintro ⟨m, k, h | h | h | h | h | h | h⟩ <;> subst h <;> simp <;> omega
  · rintro ⟨him, hnot⟩
    refine ⟨n.re / 4, n.im / 4, ?_⟩
    have mk_eq (a b : ℤ) (ha : n.re = a) (hb : n.im = b) : n = ⟨a, b⟩ := Zsqrtd.ext ha hb
    rcases (by omega : n.re % 4 = 0 ∨ n.re % 4 = 1 ∨ n.re % 4 = 2 ∨ n.re % 4 = 3) with
        hr | hr | hr | hr <;> rcases (by omega : n.im % 4 = 0 ∨ n.im % 4 = 2) with hi | hi <;>
      [exact Or.inl (mk_eq _ _ (by omega) (by omega));
       exact False.elim (hnot ⟨hr, hi⟩);
       exact Or.inr (Or.inl (mk_eq _ _ (by omega) (by omega)));
       exact Or.inr (Or.inr (Or.inl (mk_eq _ _ (by omega) (by omega))));
       exact Or.inr (Or.inr (Or.inr (Or.inl (mk_eq _ _ (by omega) (by omega)))));
       exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (mk_eq _ _ (by omega) (by omega))))));
       exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (mk_eq _ _ (by omega) (by omega)))))));
       exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (mk_eq _ _ (by omega) (by omega)))))))]

/-- The union of `setS d` and `setT d` is all of $\mathbb{Z}[\sqrt{d}]$. -/
theorem setS_union_setT (d : ℤ) : setS d ∪ setT d = Set.univ := by
  ext n
  simp only [Set.mem_union, Set.mem_univ, iff_true, mem_setS_iff, mem_setT_iff]
  omega

/-- The sets `setS d` and `setT d` are disjoint. -/
theorem disjoint_setS_setT (d : ℤ) : Disjoint (setS d) (setT d) := by
  rw [Set.disjoint_left]
  intro n hS hT
  rw [mem_setS_iff] at hS
  rw [mem_setT_iff] at hT
  omega

/-! ### Nonexistence of $D(n)$-Quadruples for $n \in \mathcal{S}$ -/

private lemma mod2_no_four (x₁ x₂ x₃ x₄ : Fin 2 × Fin 2)
    (h12 : (x₁.1 * x₂.2 + x₁.2 * x₂.1 : Fin 2) = 1)
    (h13 : (x₁.1 * x₃.2 + x₁.2 * x₃.1 : Fin 2) = 1)
    (h14 : (x₁.1 * x₄.2 + x₁.2 * x₄.1 : Fin 2) = 1)
    (h23 : (x₂.1 * x₃.2 + x₂.2 * x₃.1 : Fin 2) = 1)
    (h24 : (x₂.1 * x₄.2 + x₂.2 * x₄.1 : Fin 2) = 1)
    (h34 : (x₃.1 * x₄.2 + x₃.2 * x₄.1 : Fin 2) = 1) : False := by
  revert x₁ x₂ x₃ x₄ h12 h13 h14 h23 h24 h34
  decide

private def toFin2 (k : ℤ) : Fin 2 := ⟨(k % 2).toNat, by omega⟩

private lemma toFin2_pair_eq_one {x y z w : ℤ} (h : (x * w + y * z) % 2 = 1) :
    (toFin2 x * toFin2 w + toFin2 y * toFin2 z : Fin 2) = 1 := by
  have hval : ((toFin2 x * toFin2 w + toFin2 y * toFin2 z : Fin 2).val : ℤ) =
      ((x % 2) * (w % 2) % 2 + (y % 2) * (z % 2) % 2) % 2 := by
    simp only [toFin2, Fin.val_add, Fin.val_mul]
    push_cast
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide)),
      Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide)),
      Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide)),
      Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))]
  have hmeq : ((x % 2) * (w % 2) % 2 + (y % 2) * (z % 2) % 2) % 2 = (x * w + y * z) % 2 :=
    ((Int.mod_modEq _ 2 |>.trans ((Int.mod_modEq _ 2).mul (Int.mod_modEq _ 2))).add
      (Int.mod_modEq _ 2 |>.trans ((Int.mod_modEq _ 2).mul (Int.mod_modEq _ 2)))).eq
  exact Fin.ext (Int.natCast_inj.mp (by rw [hval, hmeq, h]; rfl))

private lemma im_mul_mod2_eq_one_of_sq {d : ℤ} {a b n r : ℤ√d} (hn : n.im % 2 = 1)
    (hr : a * b + n = r ^ 2) :
    (toFin2 a.re * toFin2 b.im + toFin2 a.im * toFin2 b.re : Fin 2) = 1 := by
  have him : (a * b + n).im = (r ^ 2).im := congrArg Zsqrtd.im hr
  have h2r : r.re * r.im + r.im * r.re = 2 * (r.re * r.im) := by ring
  rw [Zsqrtd.im_add, Zsqrtd.im_mul, sq, Zsqrtd.im_mul, h2r] at him
  exact toFin2_pair_eq_one (by omega)

private def modFourProdOk (x y : Fin 4 × Fin 4) : Bool :=
  let re : Fin 4 := x.1 * y.1 + 2 * x.2 * y.2
  let im : Fin 4 := x.1 * y.2 + x.2 * y.1
  (re == 0 && im == 2) || (re == 1 && im == 2) ||
    (re == 2 && im == 2) || (re == 3 && im == 0)

private lemma mod4_no_four :
    ∀ x₁ x₂ x₃ x₄ : Fin 4 × Fin 4,
      modFourProdOk x₁ x₂ → modFourProdOk x₁ x₃ → modFourProdOk x₁ x₄ →
      modFourProdOk x₂ x₃ → modFourProdOk x₂ x₄ → modFourProdOk x₃ x₄ → False := by
  decide

private def toFin4 (k : ℤ) : Fin 4 := ⟨(k % 4).toNat, by omega⟩

private lemma toFin4_mul_ok {d : ℤ} (hd : d % 4 = 2) {a b n r : ℤ√d}
    (hre : n.re % 4 = 0) (him : n.im % 4 = 2) (hr : a * b + n = r ^ 2) :
    modFourProdOk (toFin4 a.re, toFin4 a.im) (toFin4 b.re, toFin4 b.im) = true := by
  have h1 : a.re * b.re + d * a.im * b.im + n.re = r.re ^ 2 + d * r.im ^ 2 := by
    have := congrArg Zsqrtd.re hr
    simpa [Zsqrtd.re_add, Zsqrtd.re_mul, sq, mul_assoc, mul_left_comm, mul_comm] using this
  have h2 : a.re * b.im + a.im * b.re + n.im = 2 * r.re * r.im := by
    have := congrArg Zsqrtd.im hr
    have h2r : r.re * r.im + r.im * r.re = 2 * r.re * r.im := by ring
    simpa [Zsqrtd.im_add, Zsqrtd.im_mul, sq, h2r] using this
  have hd_eq : d = 4 * (d / 4) + 2 := by omega
  have hr1 : r.re = 4 * (r.re / 4) + r.re % 4 := by omega
  have hr2 : r.im = 4 * (r.im / 4) + r.im % 4 := by omega
  have h1m : (a.re * b.re + 2 * a.im * b.im) % 4 =
      (r.re % 4 * (r.re % 4) + 2 * (r.im % 4) * (r.im % 4)) % 4 := by
    have hnre : n.re = 4 * (n.re / 4) := by omega
    have hdiff : (a.re * b.re + d * a.im * b.im + n.re) - (a.re * b.re + 2 * a.im * b.im) =
        4 * ((d / 4) * a.im * b.im + n.re / 4) := by
      linear_combination a.im * b.im * hd_eq + hnre
    have hdiff2 : (r.re ^ 2 + d * r.im ^ 2) -
          (r.re % 4 * (r.re % 4) + 2 * (r.im % 4) * (r.im % 4)) =
        4 * ((r.re + r.re % 4) * (r.re / 4) +
          (d / 4) * r.im ^ 2 + 2 * ((r.im + r.im % 4) * (r.im / 4))) := by
      linear_combination (r.re + r.re % 4) * hr1 + 2 * (r.im + r.im % 4) * hr2 + r.im ^ 2 * hd_eq
    omega
  have h2m : (a.re * b.im + a.im * b.re) % 4 = (2 * (r.re % 4) * (r.im % 4) + 2) % 4 := by
    have hnim : n.im = 4 * (n.im / 4) + 2 := by omega
    have hdiff : (2 * r.re * r.im - n.im) - (2 * (r.re % 4) * (r.im % 4) + 2) =
        4 * (2 * r.im * (r.re / 4) + 2 * (r.re % 4) * (r.im / 4) - n.im / 4 - 1) := by
      linear_combination 2 * r.im * hr1 + 2 * (r.re % 4) * hr2 - hnim
    omega
  have hre_val : ((toFin4 a.re * toFin4 b.re + 2 * toFin4 a.im * toFin4 b.im : Fin 4).val : ℤ) =
      (a.re * b.re + 2 * a.im * b.im) % 4 := by
    simp only [toFin4, Fin.val_add, Fin.val_mul]
    push_cast
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide)),
      Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide)),
      Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide)),
      Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))]
    exact ((Int.mod_modEq _ 4 |>.trans ((Int.mod_modEq _ 4).mul (Int.mod_modEq _ 4))).add
      (Int.mod_modEq _ 4 |>.trans (((Int.mod_modEq _ 4 |>.trans
        ((Int.mod_modEq _ 4).mul_left 2)).mul (Int.mod_modEq _ 4))))).eq
  have him_val : ((toFin4 a.re * toFin4 b.im + toFin4 a.im * toFin4 b.re : Fin 4).val : ℤ) =
      (a.re * b.im + a.im * b.re) % 4 := by
    simp only [toFin4, Fin.val_add, Fin.val_mul]
    push_cast
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide)),
      Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide)),
      Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide)),
      Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))]
    exact ((Int.mod_modEq _ 4 |>.trans ((Int.mod_modEq _ 4).mul (Int.mod_modEq _ 4))).add
      (Int.mod_modEq _ 4 |>.trans ((Int.mod_modEq _ 4).mul (Int.mod_modEq _ 4)))).eq
  have hr_cases : r.re % 4 = 0 ∨ r.re % 4 = 1 ∨ r.re % 4 = 2 ∨ r.re % 4 = 3 := by omega
  have hi_cases : r.im % 4 = 0 ∨ r.im % 4 = 1 ∨ r.im % 4 = 2 ∨ r.im % 4 = 3 := by omega
  have hsol :
      ((a.re * b.re + 2 * a.im * b.im) % 4 = 0 ∧ (a.re * b.im + a.im * b.re) % 4 = 2) ∨
      ((a.re * b.re + 2 * a.im * b.im) % 4 = 1 ∧ (a.re * b.im + a.im * b.re) % 4 = 2) ∨
      ((a.re * b.re + 2 * a.im * b.im) % 4 = 2 ∧ (a.re * b.im + a.im * b.re) % 4 = 2) ∨
      ((a.re * b.re + 2 * a.im * b.im) % 4 = 3 ∧ (a.re * b.im + a.im * b.re) % 4 = 0) := by
    rcases hr_cases with hrr | hrr | hrr | hrr <;>
      rcases hi_cases with hri | hri | hri | hri <;>
      rw [hrr, hri] at h1m h2m <;> simp at h1m h2m <;> omega
  dsimp only [modFourProdOk]
  rcases hsol with ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩ <;>
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Fin.ext_iff] <;>
    omega

/-- If $d \equiv 2 \pmod 4$ and $n \in \mathcal{S}$, then $\mathbb{Z}[\sqrt{d}]$ contains no
Diophantine quadruple with property $D(n)$. -/
theorem not_exists_quadruple_of_mem_setS {d : ℤ} (hd : d % 4 = 2) {n : ℤ√d} (hn : n ∈ setS d) :
    ¬ ∃ S : Finset (ℤ√d), S.IsRingDiophantineTuple n 4 := by
  rintro ⟨S, hS⟩
  obtain ⟨a₁, a₂, a₃, a₄, h12, h13, h14, h23, h24, h34, rfl⟩ :=
    Finset.card_eq_four.mp hS.card_eq
  have ha₁ : a₁ ∈ ({a₁, a₂, a₃, a₄} : Finset (ℤ√d)) := by simp
  have ha₂ : a₂ ∈ ({a₁, a₂, a₃, a₄} : Finset (ℤ√d)) := by simp
  have ha₃ : a₃ ∈ ({a₁, a₂, a₃, a₄} : Finset (ℤ√d)) := by simp
  have ha₄ : a₄ ∈ ({a₁, a₂, a₃, a₄} : Finset (ℤ√d)) := by simp
  obtain ⟨r12, hr12⟩ := hS.exists_sq_of_ne ha₁ ha₂ h12
  obtain ⟨r13, hr13⟩ := hS.exists_sq_of_ne ha₁ ha₃ h13
  obtain ⟨r14, hr14⟩ := hS.exists_sq_of_ne ha₁ ha₄ h14
  obtain ⟨r23, hr23⟩ := hS.exists_sq_of_ne ha₂ ha₃ h23
  obtain ⟨r24, hr24⟩ := hS.exists_sq_of_ne ha₂ ha₄ h24
  obtain ⟨r34, hr34⟩ := hS.exists_sq_of_ne ha₃ ha₄ h34
  rw [mem_setS_iff] at hn
  rcases hn with him | ⟨hre, him⟩
  · exact mod2_no_four
      (toFin2 a₁.re, toFin2 a₁.im) (toFin2 a₂.re, toFin2 a₂.im)
      (toFin2 a₃.re, toFin2 a₃.im) (toFin2 a₄.re, toFin2 a₄.im)
      (im_mul_mod2_eq_one_of_sq him hr12) (im_mul_mod2_eq_one_of_sq him hr13)
      (im_mul_mod2_eq_one_of_sq him hr14) (im_mul_mod2_eq_one_of_sq him hr23)
      (im_mul_mod2_eq_one_of_sq him hr24) (im_mul_mod2_eq_one_of_sq him hr34)
  · exact mod4_no_four _ _ _ _
      (toFin4_mul_ok hd hre him hr12) (toFin4_mul_ok hd hre him hr13)
      (toFin4_mul_ok hd hre him hr14) (toFin4_mul_ok hd hre him hr23)
      (toFin4_mul_ok hd hre him hr24) (toFin4_mul_ok hd hre him hr34)

/-! ### Scaling $D(n)$-Quadruples in $\mathbb{Z}[\sqrt{d}]$ -/

private lemma not_isSquare_of_squarefree_of_ne_one {d : ℤ} (hsf : Squarefree d) (hd1 : d ≠ 1) :
    ¬ IsSquare d := by
  rintro ⟨n, rfl⟩
  rcases Int.isUnit_iff.mp (hsf n dvd_rfl) with rfl | rfl <;> simp at hd1

private lemma isLeftRegular_of_ne_zero {d : ℤ} (hd : ¬ IsSquare d) {w : ℤ√d} (hw : w ≠ 0) :
    IsLeftRegular w := by
  have hns : ∀ n : ℤ, d ≠ n * n := fun n hn ↦ hd ⟨n, by rw [hn]⟩
  have hwn : w.norm ≠ 0 := (Zsqrtd.norm_eq_zero hns w).not.mpr hw
  intro a b hab
  change w * a = w * b at hab
  have hmul : ((w.norm : ℤ) : ℤ√d) * a = ((w.norm : ℤ) : ℤ√d) * b := by
    rw [Zsqrtd.norm_eq_mul_conj, mul_comm w (star w), mul_assoc, mul_assoc, hab]
  exact Zsqrtd.eq_of_smul_eq_smul_left hwn hmul

/-- If $d \in \mathbb{Z}$ is not a square and $w \in \mathbb{Z}[\sqrt{d}]$ is nonzero, then
multiplying a $D(n)$-quadruple $\{a_1, a_2, a_3, a_4\}$ by $w$ produces a $D(w^2 n)$-quadruple
$\{w a_1, w a_2, w a_3, w a_4\}$. -/
theorem quadruple_mul_left_of_not_isSquare {d : ℤ} (hd : ¬ IsSquare d)
    {a₁ a₂ a₃ a₄ n w : ℤ√d} (hw : w ≠ 0)
    (hS : ({a₁, a₂, a₃, a₄} : Finset (ℤ√d)).IsRingDiophantineTuple n 4) :
    ({w * a₁, w * a₂, w * a₃, w * a₄} : Finset (ℤ√d)).IsRingDiophantineTuple (w ^ 2 * n) 4 :=
  hS.quadruple_mul_left_of_isLeftRegular (isLeftRegular_of_ne_zero hd hw)

/-- Specialization of `quadruple_mul_left_of_not_isSquare` to a squarefree integer $d \ne 1$
(ensuring `Zsqrtd d` is an integral domain modeling $\mathbb{Z}[\sqrt{d}] \subseteq
\mathbb{C}$). -/
theorem quadruple_mul_left_zsqrtd {d : ℤ} (hsf : Squarefree d) (hd1 : d ≠ 1)
    {a₁ a₂ a₃ a₄ n w : ℤ√d} (hw : w ≠ 0)
    (hS : ({a₁, a₂, a₃, a₄} : Finset (ℤ√d)).IsRingDiophantineTuple n 4) :
    ({w * a₁, w * a₂, w * a₃, w * a₄} : Finset (ℤ√d)).IsRingDiophantineTuple (w ^ 2 * n) 4 :=
  quadruple_mul_left_of_not_isSquare (not_isSquare_of_squarefree_of_ne_one hsf hd1) hw hS

/-- Counterexample at $d = 1$: $1 \in \mathbb{Z}$ is squarefree, yet in $\mathbb{Z}[\sqrt{1}]$
scaling the $D(4)$-quadruple $\{k (1 - \sqrt{1}) \mid k \in \{1, 3, 8, 120\}\}$ by
$w = 1 + \sqrt{1} \ne 0$ annihilates every element ($w \cdot a_1 = 0$) and fails to produce a
$D(4 w^2)$-quadruple. -/
theorem counterexample_quadruple_mul_left_zsqrtd_one :
    let u : ℤ√1 := ⟨1, -1⟩
    let w : ℤ√1 := ⟨1, 1⟩
    Squarefree (1 : ℤ) ∧ w ≠ 0 ∧
      ({u, 3 * u, 8 * u, 120 * u} : Finset (ℤ√1)).IsRingDiophantineTuple 4 4 ∧
      ¬ ({w * u, w * (3 * u), w * (8 * u), w * (120 * u)} :
          Finset (ℤ√1)).IsRingDiophantineTuple (w ^ 2 * 4) 4 := by
  dsimp only
  have hw_mul : (⟨1, 1⟩ : ℤ√1) * ⟨1, -1⟩ = 0 := by ext <;> decide
  have hne : ∀ a b : ℤ√1, a.re ≠ b.re → a ≠ b := fun _ _ h hab ↦ h (congrArg Zsqrtd.re hab)
  refine ⟨IsUnit.squarefree isUnit_one, hne _ _ (by decide), ?_, ?_⟩
  · rw [Finset.isRingDiophantineTuple_quadruple_iff]
    refine ⟨hne _ _ (by decide), hne _ _ (by decide), hne _ _ (by decide), hne _ _ (by decide),
      hne _ _ (by decide), hne _ _ (by decide), hne _ _ (by decide), hne _ _ (by decide),
      hne _ _ (by decide), hne _ _ (by decide), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨⟨3, -1⟩, ?_⟩; ext <;> simp
    · refine ⟨⟨4, -2⟩, ?_⟩; ext <;> simp
    · refine ⟨⟨12, -10⟩, ?_⟩; ext <;> simp
    · refine ⟨⟨6, -4⟩, ?_⟩; ext <;> simp
    · refine ⟨⟨20, -18⟩, ?_⟩; ext <;> simp
    · refine ⟨⟨32, -30⟩, ?_⟩; ext <;> simp
  · intro h
    apply h.zero_notMem
    simp [hw_mul]

/-! ### Finiteness of Simultaneous Conic/Hyperbola Solutions -/

/-- If $a_1, b_1, a_2 \in \mathbb{Z}$ are nonzero, then the simultaneous system
$a_1 x^2 + b_1 y^2 + c_1 x + d_1 y + e_1 = 0$ and $a_2 x y + b_2 x + c_2 y + d_2 = 0$
has only finitely many solutions $(x, y) \in \mathbb{Z} \times \mathbb{Z}$. -/
theorem finite_conic_hyperbola_solutions {a₁ b₁ c₁ d₁ e₁ a₂ b₂ c₂ d₂ : ℤ}
    (ha₁ : a₁ ≠ 0) (hb₁ : b₁ ≠ 0) (ha₂ : a₂ ≠ 0) :
    {p : ℤ × ℤ |
      a₁ * p.1 ^ 2 + b₁ * p.2 ^ 2 + c₁ * p.1 + d₁ * p.2 + e₁ = 0 ∧
      a₂ * p.1 * p.2 + b₂ * p.1 + c₂ * p.2 + d₂ = 0}.Finite :=
  Int.finite_quad_hyperbola_solutions (mul_ne_zero (mul_ne_zero ha₁ ha₂) hb₁)

/-! ### Euler-Type Quadruple Completion in $\mathbb{Z}[\sqrt{d}]$ -/

/-- Euler-type quadruple completion in $\mathbb{Z}[\sqrt{d}]$: if $a b + n = r^2$,
$3 n = \alpha_1 \alpha_2$ with $\alpha_1 = a + 2 r + \alpha$ and $\alpha_2 = a + 2 r - \alpha$,
and the four elements $a, b, a + b + 2 r, a + 4 b + 4 r$ are nonzero and pairwise distinct,
then $\{a, b, a + b + 2 r, a + 4 b + 4 r\}$ is a ring $D(n)$-quadruple in $\mathbb{Z}[\sqrt{d}]$. -/
theorem isRingDiophantineTuple_eulerQuadruple_zsqrtd {d : ℤ} {a b r α α₁ α₂ n : ℤ√d}
    (hr : a * b + n = r ^ 2) (h3n : 3 * n = α₁ * α₂)
    (hα₁ : α₁ = a + 2 * r + α) (hα₂ : α₂ = a + 2 * r - α)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : a + b + 2 * r ≠ 0) (hd : a + 4 * b + 4 * r ≠ 0)
    (hab : a ≠ b) (hac : a ≠ a + b + 2 * r) (had : a ≠ a + 4 * b + 4 * r)
    (hbc : b ≠ a + b + 2 * r) (hbd : b ≠ a + 4 * b + 4 * r)
    (hcd : a + b + 2 * r ≠ a + 4 * b + 4 * r) :
    ({a, b, a + b + 2 * r, a + 4 * b + 4 * r} : Finset (ℤ√d)).IsRingDiophantineTuple n 4 :=
  Finset.isRingDiophantineTuple_eulerQuadruple hr (by rw [h3n, hα₁, hα₂])
    ha hb hc hd hab hac had hbc hbd hcd

end Papers.arxiv_2211_05010
