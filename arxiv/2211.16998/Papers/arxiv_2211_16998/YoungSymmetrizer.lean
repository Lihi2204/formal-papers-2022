module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric R. Anschuetz, Andreas Bauer, Bobak T.
   Kiani, Seth Lloyd, "Efficient classical algorithms for simulating symmetric quantum systems",
   arXiv:2211.16998, https://arxiv.org/abs/2211.16998, DOI:
   https://doi.org/10.22331/q-2023-11-28-1189. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_16998.DickeStates
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-Row Young Symmetrizer Construction of Canonical Schur States (Appendix C)

This module formalizes the Young symmetrizer derivation (`main.tex:478-508`, Eqs. (342),
(480)–(508)) of `arXiv:2211.16998` unconditionally under standard Lean axioms:

* Defines the column-standard row subgroup `canonicalRowSubgroup`, column subgroup
  `canonicalColSubgroup`, row symmetrizer `rowSymmetrizer` (Eq. (490)), column antisymmetrizer
  `colAntisymmetrizer` (Eq. (497)), unnormalized Young symmetrizer `unnormYoungSymmetrizer`
  (Eq. (342)), and seed state `seedState n l1 q = |01⟩^{⊗ λ₁} ⊗ |0⟩^{⊗ n - 2λ₁ - q} ⊗ |1⟩^{⊗ q}`
  (Eq. (485)).
* Proves `rowSymmetrizer_seedState` (Eq. (490)) and `unnormYoungSymmetrizer_seedState` (Eq. (507)),
  showing that `(unnormYoungSymmetrizer n l1).toEuclideanLin (seedState n l1 q)` is an explicit
  nonzero scalar multiple of `canonicalSchurState n l1 q = |Ψ⟩^{⊗ λ₁} ⊗ |Σ_{n - 2λ₁}^{q_λ}⟩`.
-/

public section

namespace Papers.arxiv_2211_16998

open scoped Matrix BigOperators InnerProductSpace Kronecker Nat
open Matrix

section YoungSymmetrizer

/-- Predicate selecting qubit positions belonging to the first row of the column-standard two-row
Young tableau `p_{λ0}`: even indices `< 2 * l1` and all tail indices `≥ 2 * l1`. -/
def isFirstRowPos (l1 : ℕ) (j : ℕ) : Bool :=
  decide (2 * l1 ≤ j ∨ j % 2 = 0)

/-- Row-preserving subgroup `Row(p_{λ0}) ≤ S_n` of the column-standard two-row tableau. -/
def canonicalRowSubgroup (n : ℕ) (l1 : Fin (n / 2 + 1)) : Subgroup (Equiv.Perm (Fin n)) where
  carrier := {σ | ∀ j : Fin n, isFirstRowPos l1.1 (σ j).1 = isFirstRowPos l1.1 j.1}
  mul_mem' {σ τ} hσ hτ j := by simp [hσ (τ j), hτ j]
  one_mem' _ := rfl
  inv_mem' {σ} hσ j := by
    have h := hσ (σ⁻¹ j)
    simpa using h.symm

/-- Column-preserving subgroup `Col(p_{λ0}) ≤ S_n` of the column-standard two-row tableau:
permutations that fix all tail indices `≥ 2 * l1` and preserve each pair `{2k, 2k + 1}`. -/
def canonicalColSubgroup (n : ℕ) (l1 : Fin (n / 2 + 1)) : Subgroup (Equiv.Perm (Fin n)) where
  carrier :=
    {σ | (∀ j : Fin n, 2 * l1.1 ≤ j.1 → σ j = j) ∧
         (∀ j : Fin n, j.1 < 2 * l1.1 → (σ j).1 < 2 * l1.1 ∧ (σ j).1 / 2 = j.1 / 2)}
  mul_mem' {σ τ} hσ hτ := by
    refine ⟨fun j hj => by simp [hτ.1 j hj, hσ.1 j hj], fun j hj => ?_⟩
    have h1 := hτ.2 j hj
    have h2 := hσ.2 (τ j) h1.1
    exact ⟨h2.1, h2.2.trans h1.2⟩
  one_mem' := ⟨fun _ _ => rfl, fun _ hj => ⟨hj, rfl⟩⟩
  inv_mem' {σ} hσ := by
    refine ⟨fun j hj => ?_, fun j hj => ?_⟩
    · have h := hσ.1 j hj
      exact Equiv.Perm.inv_eq_iff_eq.mpr h.symm
    · have hlt : (σ⁻¹ j).1 < 2 * l1.1 := by
        by_contra hge
        have hfix := hσ.1 (σ⁻¹ j) (Nat.le_of_not_lt hge)
        rw [show σ (σ⁻¹ j) = j from σ.apply_symm_apply j] at hfix
        exact hge (hfix ▸ hj)
      have h2 := hσ.2 (σ⁻¹ j) hlt
      rw [show σ (σ⁻¹ j) = j from σ.apply_symm_apply j] at h2
      exact ⟨hlt, h2.2.symm⟩

/-- Row symmetrizer `∑_{r ∈ Row(p_{λ0})} R(r)` (Eq. (490)). -/
noncomputable def rowSymmetrizer (n : ℕ) (l1 : Fin (n / 2 + 1)) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  ∑ σ ∈ @Finset.filter _ (fun σ : Equiv.Perm (Fin n) => σ ∈ canonicalRowSubgroup n l1)
      (Classical.decPred _) Finset.univ,
    (permRep n σ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)

/-- Column antisymmetrizer `∑_{c ∈ Col(p_{λ0})} sgn(c) R(c)` (Eq. (497)). -/
noncomputable def colAntisymmetrizer (n : ℕ) (l1 : Fin (n / 2 + 1)) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  ∑ σ ∈ @Finset.filter _ (fun σ : Equiv.Perm (Fin n) => σ ∈ canonicalColSubgroup n l1)
      (Classical.decPred _) Finset.univ,
    ((Equiv.Perm.sign σ : ℤ) : ℂ) • (permRep n σ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)

/-- Unnormalized Young symmetrizer `Π_{λ:p_{λ0}} = C_{col} · R_{row}` (Eq. (342)). -/
noncomputable def unnormYoungSymmetrizer (n : ℕ) (l1 : Fin (n / 2 + 1)) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  colAntisymmetrizer n l1 * rowSymmetrizer n l1

/-- Seed bitstring `x_{q_λ}` of Eq. (485): `|01⟩^{⊗ λ₁} ⊗ |0⟩^{⊗ n - 2λ₁ - q} ⊗ |1⟩^{⊗ q}`. -/
def seedBitstring (n : ℕ) (l1 : Fin (n / 2 + 1)) (q : Fin (n - 2 * l1.1 + 1)) : Fin n → Bool :=
  fun j =>
    if j.1 < 2 * l1.1 then decide (j.1 % 2 = 1)
    else decide (n - q.1 ≤ j.1)

/-- Computational basis state `|x_{q_λ}⟩` of Eq. (485). -/
def seedState (n : ℕ) (l1 : Fin (n / 2 + 1)) (q : Fin (n - 2 * l1.1 + 1)) :
    EuclideanSpace ℂ (Fin n → Bool) :=
  WithLp.toLp 2 fun x : Fin n → Bool => if x = seedBitstring n l1 q then 1 else 0

private def colPermOfBits (n : ℕ) (l1 : Fin (n / 2 + 1)) (s : Fin l1.1 → Bool) :
    Equiv.Perm (Fin n) where
  toFun j :=
    if h : j.1 < 2 * l1.1 then
      if s ⟨j.1 / 2, by omega⟩ = true then
        if hm : j.1 % 2 = 0 then ⟨j.1 + 1, by have := l1.2; omega⟩
        else ⟨j.1 - 1, by omega⟩
      else j
    else j
  invFun j :=
    if h : j.1 < 2 * l1.1 then
      if s ⟨j.1 / 2, by omega⟩ = true then
        if hm : j.1 % 2 = 0 then ⟨j.1 + 1, by have := l1.2; omega⟩
        else ⟨j.1 - 1, by omega⟩
      else j
    else j
  left_inv j := by
    apply Fin.ext
    by_cases h : j.1 < 2 * l1.1
    · simp only [h, ↓reduceDIte]
      by_cases hs : s ⟨j.1 / 2, by omega⟩ = true
      · simp only [hs, ↓reduceIte]
        by_cases hm : j.1 % 2 = 0
        · have h1 : j.1 + 1 < 2 * l1.1 := by omega
          have h2 : (j.1 + 1) / 2 = j.1 / 2 := by omega
          have h3 : (j.1 + 1) % 2 ≠ 0 := by omega
          have h4 : s ⟨(j.1 + 1) / 2, by omega⟩ = true := by
            convert hs using 2; exact Fin.ext h2
          simp [hm, h1, h4, h3]
        · have h1 : j.1 - 1 < 2 * l1.1 := by omega
          have h2 : (j.1 - 1) / 2 = j.1 / 2 := by omega
          have h3 : (j.1 - 1) % 2 = 0 := by omega
          have h4 : s ⟨(j.1 - 1) / 2, by omega⟩ = true := by
            convert hs using 2; exact Fin.ext h2
          simp [hm, h1, h4, h3]; omega
      · simp [h, hs]
    · simp [h]
  right_inv j := by
    apply Fin.ext
    by_cases h : j.1 < 2 * l1.1
    · simp only [h, ↓reduceDIte]
      by_cases hs : s ⟨j.1 / 2, by omega⟩ = true
      · simp only [hs, ↓reduceIte]
        by_cases hm : j.1 % 2 = 0
        · have h1 : j.1 + 1 < 2 * l1.1 := by omega
          have h2 : (j.1 + 1) / 2 = j.1 / 2 := by omega
          have h3 : (j.1 + 1) % 2 ≠ 0 := by omega
          have h4 : s ⟨(j.1 + 1) / 2, by omega⟩ = true := by
            convert hs using 2; exact Fin.ext h2
          simp [hm, h1, h4, h3]
        · have h1 : j.1 - 1 < 2 * l1.1 := by omega
          have h2 : (j.1 - 1) / 2 = j.1 / 2 := by omega
          have h3 : (j.1 - 1) % 2 = 0 := by omega
          have h4 : s ⟨(j.1 - 1) / 2, by omega⟩ = true := by
            convert hs using 2; exact Fin.ext h2
          simp [hm, h1, h4, h3]; omega
      · simp [h, hs]
    · simp [h]

private theorem colPermOfBits_mem (n : ℕ) (l1 : Fin (n / 2 + 1)) (s : Fin l1.1 → Bool) :
    colPermOfBits n l1 s ∈ canonicalColSubgroup n l1 := by
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · have h : ¬(j.1 < 2 * l1.1) := by omega
    simp [colPermOfBits, h]
  · simp only [colPermOfBits, Equiv.coe_fn_mk, hj, ↓reduceDIte]
    split_ifs with hs hm
    · dsimp only; exact ⟨by omega, by omega⟩
    · dsimp only; exact ⟨by omega, by omega⟩
    · exact ⟨hj, rfl⟩

private theorem colPermOfBits_sign (n : ℕ) (l1 : Fin (n / 2 + 1)) (s : Fin l1.1 → Bool) :
    ((Equiv.Perm.sign (colPermOfBits n l1 s) : ℤ) : ℂ) = (-1 : ℂ) ^ hammingWeight s := by
  have hprod : ∀ (k : ℕ) (hk : 2 * k ≤ n) (t : Fin k → Bool),
      ((Equiv.Perm.sign (colPermOfBits n ⟨k, by omega⟩ t) : ℤ) : ℂ) =
        (-1 : ℂ) ^ hammingWeight t := by
    intro k
    induction k with
    | zero =>
      intro hk t
      have h1 : colPermOfBits n ⟨0, by omega⟩ t = 1 := by
        ext j; simp [colPermOfBits]
      rw [h1, map_one]
      have hw : hammingWeight t = 0 := by rw [hammingWeight_eq]; simp
      simp [hw]
    | succ k ih =>
      intro hk t
      let t' : Fin k → Bool := Fin.init t
      let p0 : Fin n := ⟨2 * k, by omega⟩
      let p1 : Fin n := ⟨2 * k + 1, by omega⟩
      let sw : Equiv.Perm (Fin n) :=
        if t (Fin.last k) = true then Equiv.swap p0 p1 else 1
      have hcomp : colPermOfBits n ⟨k + 1, by omega⟩ t =
          sw * colPermOfBits n ⟨k, by omega⟩ t' := by
        ext j
        simp only [Equiv.Perm.mul_apply]
        by_cases hlt : j.1 < 2 * k
        · have hlt2 : j.1 < 2 * (k + 1) := by omega
          have ht : t ⟨j.1 / 2, by omega⟩ = t' ⟨j.1 / 2, by omega⟩ := rfl
          have hne0 : (colPermOfBits n ⟨k, by omega⟩ t' j) ≠ p0 := by
            have := (colPermOfBits_mem n ⟨k, by omega⟩ t').2 j hlt
            intro heq; have hv := congrArg Fin.val heq; dsimp only [p0] at this hv; omega
          have hne1 : (colPermOfBits n ⟨k, by omega⟩ t' j) ≠ p1 := by
            have := (colPermOfBits_mem n ⟨k, by omega⟩ t').2 j hlt
            intro heq; have hv := congrArg Fin.val heq; dsimp only [p1] at this hv; omega
          have hsw : sw (colPermOfBits n ⟨k, by omega⟩ t' j) =
              colPermOfBits n ⟨k, by omega⟩ t' j := by
            dsimp only [sw]
            split_ifs
            · exact Equiv.swap_apply_of_ne_of_ne hne0 hne1
            · rfl
          rw [hsw]
          simp [colPermOfBits, hlt, hlt2, ht]
        · have hfix : colPermOfBits n ⟨k, by omega⟩ t' j = j :=
            (colPermOfBits_mem n ⟨k, by omega⟩ t').1 j (by dsimp only; omega)
          rw [hfix]
          by_cases hlt2 : j.1 < 2 * (k + 1)
          · have hdiv : (⟨j.1 / 2, by omega⟩ : Fin (k + 1)) = Fin.last k :=
              Fin.ext (by simp [Fin.val_last]; omega)
            by_cases hlast : t (Fin.last k) = true
            · have hsw_eq : sw = Equiv.swap p0 p1 := by simp [sw, hlast]
              rw [hsw_eq]
              by_cases hj : j.1 = 2 * k
              · have hj' : j = p0 := Fin.ext hj
                have hswj : (Equiv.swap p0 p1 j).1 = 2 * k + 1 := by
                  rw [hj', Equiv.swap_apply_left]
                rw [hswj]
                have hm0 : j.1 % 2 = 0 := by omega
                simp only [colPermOfBits, Equiv.coe_fn_mk, hlt2, ↓reduceDIte, hdiv, hlast,
                  ↓reduceIte, hm0]
                omega
              · have hj1 : j.1 = 2 * k + 1 := by omega
                have hj' : j = p1 := Fin.ext hj1
                have hswj : (Equiv.swap p0 p1 j).1 = 2 * k := by
                  rw [hj', Equiv.swap_apply_right]
                rw [hswj]
                have hmod : ¬(j.1 % 2 = 0) := by omega
                simp only [colPermOfBits, Equiv.coe_fn_mk, hlt2, ↓reduceDIte, hdiv, hlast,
                  ↓reduceIte, hmod]
                omega
            · simp [sw, hlast, colPermOfBits, hlt2, hdiv]
          · have hne0 : j ≠ p0 := fun h => by
              have hv := congrArg Fin.val h; dsimp only [p0] at hv; omega
            have hne1 : j ≠ p1 := fun h => by
              have hv := congrArg Fin.val h; dsimp only [p1] at hv; omega
            have hsw : sw j = j := by
              dsimp only [sw]; split_ifs
              · exact Equiv.swap_apply_of_ne_of_ne hne0 hne1
              · rfl
            rw [hsw]
            simp [colPermOfBits, hlt2]
      have hwt : hammingWeight t =
          hammingWeight t' + if t (Fin.last k) = true then 1 else 0 :=
        hammingWeight_succ_last t
      rw [hcomp, map_mul, Units.val_mul, Int.cast_mul, ih (by omega) t', hwt, pow_add, mul_comm]
      congr 1
      dsimp only [sw]
      by_cases hl : t (Fin.last k) = true
      · simp only [hl, ↓reduceIte, pow_one]
        have hne : p0 ≠ p1 :=
          fun h => by have hv := congrArg Fin.val h; dsimp only [p0, p1] at hv; omega
        rw [Equiv.Perm.sign_swap hne]
        norm_num
      · simp [hl]
  exact hprod l1.1 (by have := l1.2; omega) s

private def colSubgroupEquiv (n : ℕ) (l1 : Fin (n / 2 + 1)) :
    (Fin l1.1 → Bool) ≃ {σ : Equiv.Perm (Fin n) // σ ∈ canonicalColSubgroup n l1} where
  toFun s := ⟨colPermOfBits n l1 s, colPermOfBits_mem n l1 s⟩
  invFun σ k := decide (σ.1 ⟨2 * k.1, by have := l1.2; omega⟩ ≠ ⟨2 * k.1, by have := l1.2; omega⟩)
  left_inv s := by
    ext k
    have hlt : 2 * k.1 < 2 * l1.1 := by omega
    have hmod : (2 * k.1) % 2 = 0 := by omega
    have hne : (⟨2 * k.1 + 1, by have := l1.2; omega⟩ : Fin n) ≠
        ⟨2 * k.1, by have := l1.2; omega⟩ :=
      fun h => by have hv := congrArg Fin.val h; dsimp only at hv; omega
    dsimp only
    cases hsk : s k <;> simp [colPermOfBits, hlt, hmod, hsk, hne]
  right_inv σ := by
    apply Subtype.ext
    ext j
    by_cases hj : j.1 < 2 * l1.1
    · have hl2 : 2 * l1.1 ≤ n := by have := l1.2; omega
      let k : Fin l1.1 := ⟨j.1 / 2, by omega⟩
      have h2k_val : (σ.1 ⟨2 * k.1, by omega⟩).1 / 2 = k.1 := by
        have h := (σ.2.2 ⟨2 * k.1, by omega⟩ (by dsimp only [k]; omega)).2
        dsimp only [k] at h ⊢; omega
      have h2k1_val : (σ.1 ⟨2 * k.1 + 1, by omega⟩).1 / 2 = k.1 := by
        have h := (σ.2.2 ⟨2 * k.1 + 1, by omega⟩ (by dsimp only [k]; omega)).2
        dsimp only [k] at h ⊢; omega
      have hbij : (σ.1 ⟨2 * k.1, by omega⟩).1 ≠ (σ.1 ⟨2 * k.1 + 1, by omega⟩).1 := by
        intro h
        have h' := congrArg Fin.val (σ.1.injective (Fin.ext h))
        dsimp only at h'; omega
      dsimp only
      simp only [colPermOfBits, Equiv.coe_fn_mk, hj, ↓reduceDIte]
      by_cases hswap : σ.1 ⟨2 * k.1, by omega⟩ ≠ ⟨2 * k.1, by omega⟩
      · have hval0 : (σ.1 ⟨2 * k.1, by omega⟩).1 = 2 * k.1 + 1 := by
          have hne' : (σ.1 ⟨2 * k.1, by omega⟩).1 ≠ 2 * k.1 :=
            fun h => hswap (Fin.ext h)
          omega
        have hval1 : (σ.1 ⟨2 * k.1 + 1, by omega⟩).1 = 2 * k.1 := by omega
        have hdec : decide (σ.1 ⟨2 * (j.1 / 2), by omega⟩ ≠ ⟨2 * (j.1 / 2), by omega⟩) = true := by
          simpa [k] using decide_eq_true hswap
        simp only [hdec, ↓reduceIte]
        by_cases hm : j.1 % 2 = 0
        · simp only [hm, ↓reduceDIte]
          have hj_eq : j = ⟨2 * k.1, by omega⟩ := Fin.ext (by dsimp only [k]; omega)
          rw [hj_eq, hval0]
        · simp only [hm, ↓reduceDIte]
          have hj_eq : j = ⟨2 * k.1 + 1, by omega⟩ := Fin.ext (by dsimp only [k]; omega)
          rw [hj_eq, hval1]; dsimp only [k]; omega
      · push Not at hswap
        have hval0 : (σ.1 ⟨2 * k.1, by omega⟩).1 = 2 * k.1 := congrArg Fin.val hswap
        have hval1 : (σ.1 ⟨2 * k.1 + 1, by omega⟩).1 = 2 * k.1 + 1 := by omega
        have hdec : decide (σ.1 ⟨2 * (j.1 / 2), by omega⟩ ≠ ⟨2 * (j.1 / 2), by omega⟩) = false := by
          rw [decide_eq_false_iff_not, not_not]; exact hswap
        simp only [hdec, Bool.false_eq_true, ↓reduceIte]
        by_cases hm : j.1 % 2 = 0
        · have hj_eq : j = ⟨2 * k.1, by omega⟩ := Fin.ext (by dsimp only [k]; omega)
          rw [hj_eq, hval0]
        · have hj_eq : j = ⟨2 * k.1 + 1, by omega⟩ := Fin.ext (by dsimp only [k]; omega)
          rw [hj_eq, hval1]
    · have hfix := σ.2.1 j (by omega)
      simp [colPermOfBits, hj, hfix]

/-- **Equation (490) of `main.tex`**: Action of the row symmetrizer `R_{row}` on `|x_{q_λ}⟩`. -/
theorem rowSymmetrizer_seedState (n : ℕ) (l1 : Fin (n / 2 + 1)) (q : Fin (n - 2 * l1.1 + 1))
    (x : Fin n → Bool) :
    ((rowSymmetrizer n l1).toEuclideanLin (seedState n l1 q)).ofLp x =
      if (∀ j : Fin n, isFirstRowPos l1.1 j.1 = false → x j = true) ∧
          (Finset.univ.filter fun j : Fin n => isFirstRowPos l1.1 j.1 = true ∧ x j = true).card =
            q.1 then
        ((l1.1 ! * q.1 ! * (n - l1.1 - q.1)! : ℕ) : ℂ)
      else 0 := by
  rw [rowSymmetrizer, map_sum, LinearMap.sum_apply, WithLp.ofLp_sum, Finset.sum_apply]
  simp_rw [permRep_toEuclideanLin_apply, seedState]
  have hsum :
      (∑ σ ∈ @Finset.filter _ (fun σ : Equiv.Perm (Fin n) => σ ∈ canonicalRowSubgroup n l1)
          (Classical.decPred _) Finset.univ,
          (if x ∘ σ = seedBitstring n l1 q then (1 : ℂ) else 0)) =
        ((@Finset.filter _ (fun σ : Equiv.Perm (Fin n) =>
            σ ∈ canonicalRowSubgroup n l1 ∧ x ∘ σ = seedBitstring n l1 q)
          (Classical.decPred _) Finset.univ).card : ℂ) := by
    classical
    rw [← Finset.sum_filter, Finset.filter_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 2; ext σ; simp
  rw [hsum]
  have hrow2_card : (Finset.univ.filter fun j : Fin n => isFirstRowPos l1.1 j.1 = false).card =
      l1.1 := by
    refine (Finset.card_bij (t := (Finset.univ : Finset (Fin l1.1)))
      (fun j hj => ⟨j.1 / 2, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, isFirstRowPos,
          decide_eq_false_iff_not, not_or] at hj; omega⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun j₁ hj₁ j₂ hj₂ h => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, isFirstRowPos,
          decide_eq_false_iff_not, not_or] at hj₁ hj₂
        have hv := congrArg Fin.val h
        dsimp only at hv
        exact Fin.ext (by omega))
      (fun k _ => ⟨⟨2 * k.1 + 1, by have := l1.2; omega⟩, by
        simp [isFirstRowPos]; omega, Fin.ext (by dsimp only; omega)⟩)).trans (by simp)
  have hrow1_card : (Finset.univ.filter fun j : Fin n => isFirstRowPos l1.1 j.1 = true).card =
      n - l1.1 := by
    have hcomp := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n))) (p := fun j : Fin n => isFirstRowPos l1.1 j.1 = true)
    have heq : (Finset.univ.filter fun j : Fin n => ¬(isFirstRowPos l1.1 j.1 = true)) =
        Finset.univ.filter fun j : Fin n => isFirstRowPos l1.1 j.1 = false := by
      ext j; cases isFirstRowPos l1.1 j.1 <;> simp
    rw [heq, hrow2_card, Finset.card_univ, Fintype.card_fin] at hcomp
    omega
  have hseed_row2 : ∀ j : Fin n,
      isFirstRowPos l1.1 j.1 = false → seedBitstring n l1 q j = true := by
    intro j hj
    simp only [isFirstRowPos, decide_eq_false_iff_not, not_or] at hj
    have hlt : j.1 < 2 * l1.1 := by omega
    have hmod : j.1 % 2 = 1 := by omega
    simp [seedBitstring, hlt, hmod]
  have hseed_row1 : (Finset.univ.filter fun j : Fin n =>
      isFirstRowPos l1.1 j.1 = true ∧ seedBitstring n l1 q j = true).card = q.1 := by
    refine (Finset.card_bij (t := (Finset.univ : Finset (Fin q.1)))
      (fun j hj => ⟨j.1 - (n - q.1), by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, isFirstRowPos, seedBitstring,
          decide_eq_true_eq] at hj
        by_cases hlt : j.1 < 2 * l1.1
        · simp [hlt] at hj; omega
        · simp [hlt] at hj; omega⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun j₁ hj₁ j₂ hj₂ h => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, isFirstRowPos, seedBitstring,
          decide_eq_true_eq] at hj₁ hj₂
        have h1 : n - q.1 ≤ j₁.1 := by
          by_cases hlt : j₁.1 < 2 * l1.1 <;> simp [hlt] at hj₁ <;> omega
        have h2 : n - q.1 ≤ j₂.1 := by
          by_cases hlt : j₂.1 < 2 * l1.1 <;> simp [hlt] at hj₂ <;> omega
        have hv := congrArg Fin.val h
        dsimp only at hv
        exact Fin.ext (by omega))
      (fun k _ => ⟨⟨n - q.1 + k.1, by omega⟩, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, isFirstRowPos, seedBitstring,
          decide_eq_true_eq]
        have hge : 2 * l1.1 ≤ n - q.1 + k.1 := by omega
        have hnotlt : ¬(n - q.1 + k.1 < 2 * l1.1) := by omega
        simp [hge, hnotlt], Fin.ext (by dsimp only; omega)⟩)).trans (by simp)
  split_ifs with hcond
  · rcases hcond with ⟨hx2, hx1⟩
    norm_cast
    let T2 := {j : Fin n // isFirstRowPos l1.1 j.1 = false}
    let T1t := {j : Fin n // isFirstRowPos l1.1 j.1 = true ∧ x j = true}
    let T1f := {j : Fin n // isFirstRowPos l1.1 j.1 = true ∧ x j = false}
    let S1t := {j : Fin n // isFirstRowPos l1.1 j.1 = true ∧ seedBitstring n l1 q j = true}
    let S1f := {j : Fin n // isFirstRowPos l1.1 j.1 = true ∧ seedBitstring n l1 q j = false}
    have hcard_T2 : Fintype.card T2 = l1.1 := by rw [Fintype.card_subtype]; exact hrow2_card
    have hcard_T1t : Fintype.card T1t = q.1 := by rw [Fintype.card_subtype]; exact hx1
    have hcard_S1t : Fintype.card S1t = q.1 := by rw [Fintype.card_subtype]; exact hseed_row1
    have hcard_T1f : Fintype.card T1f = n - l1.1 - q.1 := by
      rw [Fintype.card_subtype]
      have hcomp := Finset.card_filter_add_card_filter_not
        (s := Finset.univ.filter fun j : Fin n => isFirstRowPos l1.1 j.1 = true)
        (p := fun j : Fin n => x j = true)
      rw [Finset.filter_filter, Finset.filter_filter, hrow1_card, hx1] at hcomp
      have heq : (Finset.univ.filter fun j : Fin n =>
            isFirstRowPos l1.1 j.1 = true ∧ ¬x j = true) =
          Finset.univ.filter fun j : Fin n => isFirstRowPos l1.1 j.1 = true ∧ x j = false := by
        ext j; cases x j <;> simp
      rw [heq] at hcomp; omega
    have hcard_S1f : Fintype.card S1f = n - l1.1 - q.1 := by
      rw [Fintype.card_subtype]
      have hcomp := Finset.card_filter_add_card_filter_not
        (s := Finset.univ.filter fun j : Fin n => isFirstRowPos l1.1 j.1 = true)
        (p := fun j : Fin n => seedBitstring n l1 q j = true)
      rw [Finset.filter_filter, Finset.filter_filter, hrow1_card, hseed_row1] at hcomp
      have heq : (Finset.univ.filter fun j : Fin n =>
            isFirstRowPos l1.1 j.1 = true ∧ ¬seedBitstring n l1 q j = true) =
          Finset.univ.filter fun j : Fin n =>
            isFirstRowPos l1.1 j.1 = true ∧ seedBitstring n l1 q j = false := by
        ext j; cases seedBitstring n l1 q j <;> simp
      rw [heq] at hcomp; omega
    let eqv : {σ : Equiv.Perm (Fin n) //
        σ ∈ canonicalRowSubgroup n l1 ∧ x ∘ σ = seedBitstring n l1 q} ≃
        (T2 ≃ T2) × (S1t ≃ T1t) × (S1f ≃ T1f) :=
      { toFun := fun ⟨σ, hrow, hcomp⟩ =>
          ({ toFun := fun ⟨j, hj⟩ => ⟨σ j, by rw [hrow j, hj]⟩
             invFun := fun ⟨j, hj⟩ => ⟨σ⁻¹ j, by
               have h := hrow (σ⁻¹ j)
               rw [show σ (σ⁻¹ j) = j from σ.apply_symm_apply j] at h
               rw [← h, hj]⟩
             left_inv := fun ⟨j, _⟩ => Subtype.ext (σ.symm_apply_apply j)
             right_inv := fun ⟨j, _⟩ => Subtype.ext (σ.apply_symm_apply j) },
           { toFun := fun ⟨j, hj1, hj2⟩ => ⟨σ j, by rw [hrow j, hj1], by
               have := congrFun hcomp j; simpa [hj2] using this⟩
             invFun := fun ⟨j, hj1, hj2⟩ => ⟨σ⁻¹ j, by
               have h := hrow (σ⁻¹ j)
               rw [show σ (σ⁻¹ j) = j from σ.apply_symm_apply j] at h
               rw [← h, hj1], by
               have h := congrFun hcomp (σ⁻¹ j)
               dsimp only [Function.comp_apply] at h
               rw [show σ (σ⁻¹ j) = j from σ.apply_symm_apply j] at h
               rw [← h, hj2]⟩
             left_inv := fun ⟨j, _⟩ => Subtype.ext (σ.symm_apply_apply j)
             right_inv := fun ⟨j, _⟩ => Subtype.ext (σ.apply_symm_apply j) },
           { toFun := fun ⟨j, hj1, hj2⟩ => ⟨σ j, by rw [hrow j, hj1], by
               have := congrFun hcomp j; simpa [hj2] using this⟩
             invFun := fun ⟨j, hj1, hj2⟩ => ⟨σ⁻¹ j, by
               have h := hrow (σ⁻¹ j)
               rw [show σ (σ⁻¹ j) = j from σ.apply_symm_apply j] at h
               rw [← h, hj1], by
               have h := congrFun hcomp (σ⁻¹ j)
               dsimp only [Function.comp_apply] at h
               rw [show σ (σ⁻¹ j) = j from σ.apply_symm_apply j] at h
               rw [← h, hj2]⟩
             left_inv := fun ⟨j, _⟩ => Subtype.ext (σ.symm_apply_apply j)
             right_inv := fun ⟨j, _⟩ => Subtype.ext (σ.apply_symm_apply j) })
        invFun := fun ⟨e2, e1t, e1f⟩ =>
          ⟨{ toFun := fun j =>
               if hr : isFirstRowPos l1.1 j.1 = true then
                 if hb : seedBitstring n l1 q j = true then (e1t ⟨j, hr, hb⟩).1
                 else (e1f ⟨j, hr, Bool.eq_false_iff.mpr hb⟩).1
               else (e2 ⟨j, Bool.eq_false_iff.mpr hr⟩).1
             invFun := fun j =>
               if hr : isFirstRowPos l1.1 j.1 = true then
                 if hb : x j = true then (e1t.symm ⟨j, hr, hb⟩).1
                 else (e1f.symm ⟨j, hr, Bool.eq_false_iff.mpr hb⟩).1
               else (e2.symm ⟨j, Bool.eq_false_iff.mpr hr⟩).1
             left_inv := fun j => by
               dsimp only
               by_cases hr : isFirstRowPos l1.1 j.1 = true
               · by_cases hb : seedBitstring n l1 q j = true
                 · have h1 := (e1t ⟨j, hr, hb⟩).2
                   simp only [hr, hb, ↓reduceDIte, h1.1, h1.2]
                   exact congrArg Subtype.val (e1t.symm_apply_apply ⟨j, hr, hb⟩)
                 · have hf : seedBitstring n l1 q j = false := Bool.eq_false_iff.mpr hb
                   have h1 := (e1f ⟨j, hr, hf⟩).2
                   have hnb : ¬(x (e1f ⟨j, hr, hf⟩).1 = true) := by simp [h1.2]
                   rw [dite_eq_left hr, dite_eq_right hb, dite_eq_left h1.1, dite_eq_right hnb]
                   exact congrArg Subtype.val (e1f.symm_apply_apply ⟨j, hr, hf⟩)
               · have hf : isFirstRowPos l1.1 j.1 = false := Bool.eq_false_iff.mpr hr
                 have h1 := (e2 ⟨j, hf⟩).2
                 have hnr : ¬(isFirstRowPos l1.1 (e2 ⟨j, hf⟩).1.1 = true) := by simp [h1]
                 rw [dite_eq_right hr, dite_eq_right hnr]
                 exact congrArg Subtype.val (e2.symm_apply_apply ⟨j, hf⟩)
             right_inv := fun j => by
               dsimp only
               by_cases hr : isFirstRowPos l1.1 j.1 = true
               · by_cases hb : x j = true
                 · have h1 := (e1t.symm ⟨j, hr, hb⟩).2
                   simp only [hr, hb, ↓reduceDIte, h1.1, h1.2]
                   exact congrArg Subtype.val (e1t.apply_symm_apply ⟨j, hr, hb⟩)
                 · have hf : x j = false := Bool.eq_false_iff.mpr hb
                   have h1 := (e1f.symm ⟨j, hr, hf⟩).2
                   have hnb : ¬(seedBitstring n l1 q (e1f.symm ⟨j, hr, hf⟩).1 = true) := by
                     simp [h1.2]
                   rw [dite_eq_left hr, dite_eq_right hb, dite_eq_left h1.1, dite_eq_right hnb]
                   exact congrArg Subtype.val (e1f.apply_symm_apply ⟨j, hr, hf⟩)
               · have hf : isFirstRowPos l1.1 j.1 = false := Bool.eq_false_iff.mpr hr
                 have h1 := (e2.symm ⟨j, hf⟩).2
                 have hnr : ¬(isFirstRowPos l1.1 (e2.symm ⟨j, hf⟩).1.1 = true) := by simp [h1]
                 rw [dite_eq_right hr, dite_eq_right hnr]
                 exact congrArg Subtype.val (e2.apply_symm_apply ⟨j, hf⟩) },
           by
             refine ⟨fun j => ?_, ?_⟩
             · simp only [Equiv.coe_fn_mk]
               by_cases hr : isFirstRowPos l1.1 j.1 = true
               · by_cases hb : seedBitstring n l1 q j = true
                 · rw [dite_eq_left hr, dite_eq_left hb]
                   exact (e1t ⟨j, hr, hb⟩).2.1.trans hr.symm
                 · rw [dite_eq_left hr, dite_eq_right hb]
                   exact (e1f ⟨j, hr, Bool.eq_false_iff.mpr hb⟩).2.1.trans hr.symm
               · have hf : isFirstRowPos l1.1 j.1 = false := Bool.eq_false_iff.mpr hr
                 rw [dite_eq_right hr]
                 exact (e2 ⟨j, hf⟩).2.trans hf.symm
             · ext j
               simp only [Function.comp_apply, Equiv.coe_fn_mk]
               by_cases hr : isFirstRowPos l1.1 j.1 = true
               · by_cases hb : seedBitstring n l1 q j = true
                 · rw [dite_eq_left hr, dite_eq_left hb]
                   exact (e1t ⟨j, hr, hb⟩).2.2.trans hb.symm
                 · have hf : seedBitstring n l1 q j = false := Bool.eq_false_iff.mpr hb
                   rw [dite_eq_left hr, dite_eq_right hb]
                   exact (e1f ⟨j, hr, hf⟩).2.2.trans hf.symm
               · have hf : isFirstRowPos l1.1 j.1 = false := Bool.eq_false_iff.mpr hr
                 rw [dite_eq_right hr]
                 rw [hx2 _ (e2 ⟨j, hf⟩).2, hseed_row2 j hf]⟩
        left_inv := fun ⟨σ, _, _⟩ => by
          apply Subtype.ext; ext j
          simp only [Equiv.coe_fn_mk]
          split_ifs <;> rfl
        right_inv := fun ⟨e2, e1t, e1f⟩ => by
          refine Prod.ext ?_ (Prod.ext ?_ ?_)
          · ext ⟨j, hj⟩
            have hnr : ¬(isFirstRowPos l1.1 j.1 = true) := by simp [hj]
            simp [hnr]
          · ext ⟨j, hj1, hj2⟩; simp [hj1, hj2]
          · ext ⟨j, hj1, hj2⟩
            have hnb : ¬(seedBitstring n l1 q j = true) := by simp [hj2]
            simp [hj1, hnb] }
    have hcard_eq : (@Finset.filter _ (fun σ : Equiv.Perm (Fin n) =>
        σ ∈ canonicalRowSubgroup n l1 ∧ x ∘ σ = seedBitstring n l1 q)
        (Classical.decPred _) Finset.univ).card =
        Fintype.card ((T2 ≃ T2) × (S1t ≃ T1t) × (S1f ≃ T1f)) := by
      classical
      have hfeq : @Finset.filter _ (fun σ : Equiv.Perm (Fin n) =>
          σ ∈ canonicalRowSubgroup n l1 ∧ x ∘ σ = seedBitstring n l1 q)
          (Classical.decPred _) Finset.univ =
          Finset.univ.filter fun σ : Equiv.Perm (Fin n) =>
            σ ∈ canonicalRowSubgroup n l1 ∧ x ∘ σ = seedBitstring n l1 q := by
        ext σ; simp
      rw [hfeq, ← Fintype.card_subtype, Fintype.card_congr eqv]
    rw [hcard_eq, Fintype.card_prod, Fintype.card_prod]
    have hc2 : Fintype.card (T2 ≃ T2) = l1.1 ! := by rw [Fintype.card_perm, hcard_T2]
    have hc1t : Fintype.card (S1t ≃ T1t) = q.1 ! := by
      have e : S1t ≃ T1t := Classical.choice (Fintype.card_eq.mp (hcard_S1t.trans hcard_T1t.symm))
      rw [Fintype.card_congr (Equiv.equivCongr e (Equiv.refl T1t)), Fintype.card_perm, hcard_T1t]
    have hc1f : Fintype.card (S1f ≃ T1f) = (n - l1.1 - q.1)! := by
      have e : S1f ≃ T1f := Classical.choice (Fintype.card_eq.mp (hcard_S1f.trans hcard_T1f.symm))
      rw [Fintype.card_congr (Equiv.equivCongr e (Equiv.refl T1f)), Fintype.card_perm, hcard_T1f]
    rw [hc2, hc1t, hc1f]; ring
  · classical
    have hfeq : @Finset.filter _ (fun σ : Equiv.Perm (Fin n) =>
        σ ∈ canonicalRowSubgroup n l1 ∧ x ∘ σ = seedBitstring n l1 q)
        (Classical.decPred _) Finset.univ =
        Finset.univ.filter fun σ : Equiv.Perm (Fin n) =>
          σ ∈ canonicalRowSubgroup n l1 ∧ x ∘ σ = seedBitstring n l1 q := by
      ext σ; simp
    rw [hfeq, Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro σ _ ⟨hrow, hcomp⟩
    apply hcond
    refine ⟨fun j hj => ?_, ?_⟩
    · have h1 := congrFun hcomp (σ⁻¹ j)
      dsimp only [Function.comp_apply] at h1
      rw [show σ (σ⁻¹ j) = j from σ.apply_symm_apply j] at h1
      have h2 := hrow (σ⁻¹ j)
      rw [show σ (σ⁻¹ j) = j from σ.apply_symm_apply j] at h2
      rw [h1, hseed_row2 (σ⁻¹ j) (h2.symm.trans hj)]
    · rw [← hseed_row1]
      refine Finset.card_bij (fun j _ => σ⁻¹ j) ?_ (fun _ _ _ _ h => σ.symm.injective h) ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        have h2 := hrow (σ⁻¹ j)
        rw [show σ (σ⁻¹ j) = j from σ.apply_symm_apply j] at h2
        have h1 := congrFun hcomp (σ⁻¹ j)
        dsimp only [Function.comp_apply] at h1
        rw [show σ (σ⁻¹ j) = j from σ.apply_symm_apply j] at h1
        exact ⟨h2.symm.trans hj.1, h1.symm.trans hj.2⟩
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        refine ⟨σ j, ?_, σ.symm_apply_apply j⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have h1 := congrFun hcomp j
        exact ⟨(hrow j).trans hj.1, h1.trans hj.2⟩

/-- **Equation (507) of `main.tex`**: Applying the unnormalized Young symmetrizer
`unnormYoungSymmetrizer n l1` to the seed state `|x_{q_λ}⟩` produces a nonzero scalar multiple
of `canonicalSchurState n l1 q = |Ψ⟩^{⊗ λ₁} ⊗ |Σ_{n - 2λ₁}^{q_λ}⟩`. -/
theorem unnormYoungSymmetrizer_seedState (n : ℕ) (l1 : Fin (n / 2 + 1))
    (q : Fin (n - 2 * l1.1 + 1)) :
    (unnormYoungSymmetrizer n l1).toEuclideanLin (seedState n l1 q) =
      (((l1.1 ! * q.1 ! * (n - l1.1 - q.1)! : ℕ) : ℂ) *
          (Real.sqrt 2 : ℂ) ^ l1.1 * (Real.sqrt (Nat.choose (n - 2 * l1.1) q.1) : ℂ)) •
        canonicalSchurState n l1 q := by
  ext x
  rw [unnormYoungSymmetrizer, toEuclideanLin_mul_apply, colAntisymmetrizer, map_sum,
    LinearMap.sum_apply, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
    smul_eq_mul, canonicalSchurState_apply]
  have hsum_col :
      (∑ σ ∈ @Finset.filter _ (fun σ : Equiv.Perm (Fin n) => σ ∈ canonicalColSubgroup n l1)
          (Classical.decPred _) Finset.univ,
          ((((Equiv.Perm.sign σ : ℤ) : ℂ) • (permRep n σ : Matrix _ _ ℂ)).toEuclideanLin
            ((rowSymmetrizer n l1).toEuclideanLin (seedState n l1 q))).ofLp x) =
        ∑ s : Fin l1.1 → Bool, (-1 : ℂ) ^ hammingWeight s *
          ((rowSymmetrizer n l1).toEuclideanLin (seedState n l1 q)).ofLp
            (x ∘ colPermOfBits n l1 s) := by
    classical
    have hfeq : @Finset.filter _ (fun σ : Equiv.Perm (Fin n) => σ ∈ canonicalColSubgroup n l1)
        (Classical.decPred _) Finset.univ =
        Finset.univ.filter fun σ : Equiv.Perm (Fin n) => σ ∈ canonicalColSubgroup n l1 := by
      ext σ; simp
    rw [hfeq, Finset.sum_subtype (Finset.univ.filter fun σ : Equiv.Perm (Fin n) =>
        σ ∈ canonicalColSubgroup n l1) (p := fun σ => σ ∈ canonicalColSubgroup n l1)
      (fun _ => by simp)]
    refine (Fintype.sum_equiv (colSubgroupEquiv n l1) _ _ fun s => ?_).symm
    dsimp only [colSubgroupEquiv, Equiv.coe_fn_mk]
    rw [map_smul, LinearMap.smul_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      permRep_toEuclideanLin_apply, colPermOfBits_sign]
  rw [hsum_col]
  have hpair_at : ∀ (s : Fin l1.1 → Bool) (k : Fin l1.1),
      ((x ∘ colPermOfBits n l1 s) ⟨2 * k.1, by omega⟩ =
        if s k = true then x ⟨2 * k.1 + 1, by omega⟩ else x ⟨2 * k.1, by omega⟩) ∧
      ((x ∘ colPermOfBits n l1 s) ⟨2 * k.1 + 1, by omega⟩ =
        if s k = true then x ⟨2 * k.1, by omega⟩ else x ⟨2 * k.1 + 1, by omega⟩) := by
    intro s k
    have h0 : 2 * k.1 < 2 * l1.1 := by omega
    have h1 : 2 * k.1 + 1 < 2 * l1.1 := by omega
    have hd0 : (⟨2 * k.1 / 2, by omega⟩ : Fin l1.1) = k := Fin.ext (by dsimp only; omega)
    have hd1 : (⟨(2 * k.1 + 1) / 2, by omega⟩ : Fin l1.1) = k := Fin.ext (by dsimp only; omega)
    have hm0 : (2 * k.1) % 2 = 0 := by omega
    have hm1 : ¬((2 * k.1 + 1) % 2 = 0) := by omega
    constructor
    · simp only [Function.comp_apply, colPermOfBits, Equiv.coe_fn_mk, h0, ↓reduceDIte, hd0, hm0]
      split_ifs <;> rfl
    · simp only [Function.comp_apply, colPermOfBits, Equiv.coe_fn_mk, h1, ↓reduceDIte, hd1, hm1]
      split_ifs
      · rfl
      · rfl
  by_cases hanti : ∀ k : Fin l1.1, x ⟨2 * k.1, by omega⟩ ≠ x ⟨2 * k.1 + 1, by omega⟩
  · -- Each pair is `(false, true)` or `(true, false)`: unique surviving `s₀ k = x ⟨2k, _⟩`.
    let s₀ : Fin l1.1 → Bool := fun k => x ⟨2 * k.1, by omega⟩
    rw [Finset.sum_eq_single s₀]
    · rw [rowSymmetrizer_seedState]
      have hrow2_ok : ∀ j : Fin n, isFirstRowPos l1.1 j.1 = false →
          (x ∘ colPermOfBits n l1 s₀) j = true := by
        intro j hj
        simp only [isFirstRowPos, decide_eq_false_iff_not, not_or] at hj
        let k : Fin l1.1 := ⟨j.1 / 2, by omega⟩
        have hj' : j = ⟨2 * k.1 + 1, by omega⟩ := Fin.ext (by dsimp only [k]; omega)
        rw [hj', (hpair_at s₀ k).2]
        dsimp only [s₀]
        by_cases h0 : x ⟨2 * k.1, by omega⟩ = true
        · simp [h0]
        · have h0f : x ⟨2 * k.1, by omega⟩ = false := Bool.eq_false_iff.mpr h0
          have h1 : x ⟨2 * k.1 + 1, by omega⟩ = true := by
            by_contra h1f
            exact hanti k (h0f.trans (Bool.eq_false_iff.mpr h1f).symm)
          simp [h0f, h1]
      have hge_of_mem : ∀ j : Fin n, isFirstRowPos l1.1 j.1 = true →
          (x ∘ colPermOfBits n l1 s₀) j = true → 2 * l1.1 ≤ j.1 := by
        intro j hj1 hj2
        by_contra hlt
        have hmod : j.1 % 2 = 0 := by
          simp only [isFirstRowPos, decide_eq_true_eq] at hj1; omega
        let k : Fin l1.1 := ⟨j.1 / 2, by omega⟩
        have hj' : j = ⟨2 * k.1, by omega⟩ := Fin.ext (by dsimp only [k]; omega)
        rw [hj', (hpair_at s₀ k).1] at hj2
        dsimp only [s₀] at hj2
        by_cases h0 : x ⟨2 * k.1, by omega⟩ = true
        · have h1 : x ⟨2 * k.1 + 1, by omega⟩ = false := by
            cases h : x ⟨2 * k.1 + 1, by omega⟩
            · rfl
            · exact (hanti k (h0.trans h.symm)).elim
          simp [h0, h1] at hj2
        · have h0f : x ⟨2 * k.1, by omega⟩ = false := Bool.eq_false_iff.mpr h0
          simp [h0f] at hj2
      have hrow1_card : (Finset.univ.filter fun j : Fin n =>
          isFirstRowPos l1.1 j.1 = true ∧ (x ∘ colPermOfBits n l1 s₀) j = true).card =
          hammingWeight (fun j : Fin (n - 2 * l1.1) => x ⟨2 * l1.1 + j.1, by omega⟩) := by
        rw [hammingWeight_eq]
        refine Finset.card_bij (fun j hj => ⟨j.1 - 2 * l1.1, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          have hge := hge_of_mem j hj.1 hj.2; omega⟩) ?_ ?_ ?_
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          have hge := hge_of_mem j hj.1 hj.2
          have hfix : (x ∘ colPermOfBits n l1 s₀) j = x j := by
            have := (colPermOfBits_mem n l1 s₀).1 j hge; simp [this]
          rw [hfix] at hj
          convert hj.2 using 2; exact Fin.ext (by dsimp only; omega)
        · intro j₁ hj₁ j₂ hj₂ heq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
          have hge1 := hge_of_mem j₁ hj₁.1 hj₁.2
          have hge2 := hge_of_mem j₂ hj₂.1 hj₂.2
          have hv := congrArg Fin.val heq
          dsimp only at hv
          exact Fin.ext (by omega)
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          refine ⟨⟨2 * l1.1 + j.1, by omega⟩, ?_, Fin.ext (by dsimp only; omega)⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hfix : (x ∘ colPermOfBits n l1 s₀) ⟨2 * l1.1 + j.1, by omega⟩ =
              x ⟨2 * l1.1 + j.1, by omega⟩ := by
            have := (colPermOfBits_mem n l1 s₀).1 ⟨2 * l1.1 + j.1, by omega⟩ (by dsimp only; omega)
            simp [this]
          rw [hfix]
          exact ⟨by simp [isFirstRowPos], hj⟩
      have hsinglet_prod :
          (Real.sqrt 2 : ℂ) ^ l1.1 *
              (∏ k : Fin l1.1,
                singletState.ofLp (x ⟨2 * k.1, by omega⟩, x ⟨2 * k.1 + 1, by omega⟩)) =
            (-1 : ℂ) ^ hammingWeight s₀ := by
        have hsqrt2 : (Real.sqrt 2 : ℂ) ≠ 0 := by
          exact_mod_cast ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))
        rw [show (Real.sqrt 2 : ℂ) ^ l1.1 = ∏ _k : Fin l1.1, (Real.sqrt 2 : ℂ) by simp,
          ← Finset.prod_mul_distrib]
        have hpow : (-1 : ℂ) ^ hammingWeight s₀ =
            ∏ k : Fin l1.1, if s₀ k = true then (-1 : ℂ) else 1 := by
          rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, hammingWeight_eq]
        rw [hpow]
        refine Finset.prod_congr rfl fun k _ => ?_
        dsimp only [s₀]
        by_cases h0 : x ⟨2 * k.1, by omega⟩ = true
        · have h1 : x ⟨2 * k.1 + 1, by omega⟩ = false := by
            cases h : x ⟨2 * k.1 + 1, by omega⟩
            · rfl
            · exact (hanti k (h0.trans h.symm)).elim
          simp only [h0, h1, ↓reduceIte, singletState_apply, mul_neg, mul_inv_cancel₀ hsqrt2]
        · have h0f : x ⟨2 * k.1, by omega⟩ = false := Bool.eq_false_iff.mpr h0
          have h1 : x ⟨2 * k.1 + 1, by omega⟩ = true := by
            cases h : x ⟨2 * k.1 + 1, by omega⟩
            · exact (hanti k (h0f.trans h.symm)).elim
            · rfl
          simp only [h0f, h1, Bool.false_eq_true, ↓reduceIte, singletState_apply,
            mul_inv_cancel₀ hsqrt2]
      rw [hrow1_card, dickeState_apply]
      by_cases hwt : hammingWeight (fun j : Fin (n - 2 * l1.1) => x ⟨2 * l1.1 + j.1, by omega⟩) =
          q.1
      · simp only [hwt, and_true, ↓reduceIte]
        split_ifs
        have hch : (Real.sqrt (Nat.choose (n - 2 * l1.1) q.1) : ℂ) ≠ 0 := by
          have hp : 0 < Real.sqrt (Nat.choose (n - 2 * l1.1) q.1) :=
            Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.choose_pos (Nat.lt_succ_iff.mp q.2)))
          exact_mod_cast ne_of_gt hp
        calc
          (-1 : ℂ) ^ hammingWeight s₀ * ((l1.1 ! * q.1 ! * (n - l1.1 - q.1)! : ℕ) : ℂ)
              = ((l1.1 ! * q.1 ! * (n - l1.1 - q.1)! : ℕ) : ℂ) *
                  ((Real.sqrt 2 : ℂ) ^ l1.1 *
                    ∏ k : Fin l1.1,
                      singletState.ofLp (x ⟨2 * k.1, by omega⟩, x ⟨2 * k.1 + 1, by omega⟩)) *
                  ((Real.sqrt (Nat.choose (n - 2 * l1.1) q.1) : ℂ) *
                    ((Real.sqrt (Nat.choose (n - 2 * l1.1) q.1) : ℂ))⁻¹) := by
                rw [hsinglet_prod, mul_inv_cancel₀ hch, mul_one, mul_comm]
          _ = _ := by ring
      · simp only [hwt, and_false, ↓reduceIte, mul_zero]
    · intro s _ hs
      have hex : ∃ k : Fin l1.1, s k ≠ s₀ k := by
        by_contra hall; push Not at hall; exact hs (funext hall)
      rcases hex with ⟨k, hk⟩
      rw [rowSymmetrizer_seedState]
      have hfalse : ¬(∀ j : Fin n, isFirstRowPos l1.1 j.1 = false →
          (x ∘ colPermOfBits n l1 s) j = true) := by
        intro hrow2
        have hpos : isFirstRowPos l1.1 (2 * k.1 + 1) = false := by simp [isFirstRowPos]; omega
        have hv := hrow2 ⟨2 * k.1 + 1, by omega⟩ hpos
        rw [(hpair_at s k).2] at hv
        dsimp only [s₀] at hk
        cases hsk : s k <;> cases hx0 : x ⟨2 * k.1, by omega⟩ <;> simp_all
        · have h1 := hanti k; simp_all
      split_ifs with h1
      · exact (hfalse h1.1).elim
      · exact mul_zero _
    · intro h; exact (h (Finset.mem_univ _)).elim
  · -- Some pair `k₀` has `x (2k₀) = x (2k₀ + 1)`: RHS vanishes and LHS cancels by flipping `k₀`.
    push Not at hanti
    rcases hanti with ⟨k₀, hk₀⟩
    have hRHS0 : (∏ k : Fin l1.1,
        singletState.ofLp (x ⟨2 * k.1, by omega⟩, x ⟨2 * k.1 + 1, by omega⟩)) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ k₀) ?_
      rw [hk₀]; cases x ⟨2 * k₀.1 + 1, by omega⟩ <;> simp [singletState_apply]
    rw [hRHS0, zero_mul, mul_zero]
    let flip : (Fin l1.1 → Bool) ≃ (Fin l1.1 → Bool) :=
      { toFun := fun s => Function.update s k₀ (!s k₀)
        invFun := fun s => Function.update s k₀ (!s k₀)
        left_inv := fun s => by
          ext k; by_cases h : k = k₀ <;> simp [h]
        right_inv := fun s => by
          ext k; by_cases h : k = k₀ <;> simp [h] }
    have hcomp_eq : ∀ s : Fin l1.1 → Bool,
        x ∘ colPermOfBits n l1 (flip s) = x ∘ colPermOfBits n l1 s := by
      intro s; ext j
      by_cases hj : j.1 < 2 * l1.1
      · let k : Fin l1.1 := ⟨j.1 / 2, by omega⟩
        by_cases hkk : k = k₀
        · subst hkk
          by_cases hm : j.1 % 2 = 0
          · have hj' : j = ⟨2 * k.1, by omega⟩ := Fin.ext (by dsimp only [k]; omega)
            rw [hj', (hpair_at (flip s) k).1, (hpair_at s k).1, hk₀]
            split_ifs <;> rfl
          · have hj' : j = ⟨2 * k.1 + 1, by omega⟩ := Fin.ext (by dsimp only [k]; omega)
            rw [hj', (hpair_at (flip s) k).2, (hpair_at s k).2, hk₀]
            split_ifs <;> rfl
        · have hf : flip s k = s k := Function.update_of_ne hkk _ _
          by_cases hm : j.1 % 2 = 0
          · have hj' : j = ⟨2 * k.1, by omega⟩ := Fin.ext (by dsimp only [k]; omega)
            rw [hj', (hpair_at (flip s) k).1, (hpair_at s k).1, hf]
          · have hj' : j = ⟨2 * k.1 + 1, by omega⟩ := Fin.ext (by dsimp only [k]; omega)
            rw [hj', (hpair_at (flip s) k).2, (hpair_at s k).2, hf]
      · have h1 := (colPermOfBits_mem n l1 (flip s)).1 j (by omega)
        have h2 := (colPermOfBits_mem n l1 s).1 j (by omega)
        simp [h1, h2]
    have hsign_neg : ∀ s : Fin l1.1 → Bool,
        (-1 : ℂ) ^ hammingWeight (flip s) = -((-1 : ℂ) ^ hammingWeight s) := by
      intro s
      have hpow : ∀ t : Fin l1.1 → Bool,
          (-1 : ℂ) ^ hammingWeight t = ∏ k : Fin l1.1, if t k = true then (-1 : ℂ) else 1 := by
        intro t
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, hammingWeight_eq]
      rw [hpow, hpow, ← Finset.mul_prod_erase _ _ (Finset.mem_univ k₀),
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ k₀)]
      have hrest : (∏ k ∈ Finset.univ.erase k₀, if flip s k = true then (-1 : ℂ) else 1) =
          ∏ k ∈ Finset.univ.erase k₀, if s k = true then (-1 : ℂ) else 1 := by
        refine Finset.prod_congr rfl fun k hk => ?_
        simp only [flip, Equiv.coe_fn_mk, Function.update_of_ne (Finset.ne_of_mem_erase hk)]
      rw [hrest]
      have hf0 : flip s k₀ = !s k₀ := Function.update_self k₀ _ _
      rw [hf0]
      cases s k₀ <;> simp
    set S := ∑ s : Fin l1.1 → Bool, (-1 : ℂ) ^ hammingWeight s *
      ((rowSymmetrizer n l1).toEuclideanLin (seedState n l1 q)).ofLp (x ∘ colPermOfBits n l1 s)
    have hneg : S = -S := by
      conv_lhs =>
        rw [show S = ∑ s : Fin l1.1 → Bool, (-1 : ℂ) ^ hammingWeight (flip s) *
          ((rowSymmetrizer n l1).toEuclideanLin (seedState n l1 q)).ofLp
            (x ∘ colPermOfBits n l1 (flip s)) from
          (Fintype.sum_equiv flip _ _ fun _ => rfl).symm]
      simp_rw [hcomp_eq, hsign_neg, neg_mul, Finset.sum_neg_distrib]
      rfl
    have h2 : (2 : ℂ) * S = 0 := by linear_combination hneg
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

end YoungSymmetrizer

end Papers.arxiv_2211_16998
