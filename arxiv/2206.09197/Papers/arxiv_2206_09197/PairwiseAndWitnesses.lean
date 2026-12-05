module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
K. Mahesh Krishna, "C*-algebraic Casas-Alvero Conjecture", arXiv:2206.09197 (2022-06-18),
https://arxiv.org/abs/2206.09197v2. Original paper copyright (c) 2022 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
author is implied. See README.md. -/

public import PaperLib.Algebra.Polynomial.CasasAlvero
public import Mathlib.Analysis.CStarAlgebra.CStarMatrix
public import Papers.arxiv_2206_09197.Defs

import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# $C^*$-Algebraic Casas–Alvero Equivalence and Sharpness / Non-Vacuity Witnesses

This module proves under standard Lean axioms the equivalence between Conjecture 2.1
(`\ref{CALGEBRAICCASASALVERO}` of `arXiv:2206.09197v2`,
`CASAS_ALVERO.tex`, formalized in
`Papers.arxiv_2206_09197.CStarCasasAlveroUnitalAt` and
`Papers.arxiv_2206_09197.CStarCasasAlveroNonUnitalAt`) and the classical complex Casas–Alvero
conjecture `Polynomial.CasasAlveroAt n` at every degree (and across all degrees with
`Polynomial.CasasAlveroConjecture`, as well as polynomial equality in `A[X]`). From Draisma–de
Jong's theorem (`Polynomial.casasAlvero_deg_le_four`), it deduces the unconditional degree `n ≤ 4`
cases of Conjecture `\ref{CALGEBRAICCASASALVERO}` and exhibits non-commutative sharpness and joint
intended-domain non-vacuity witnesses.

## Main declarations

* `Papers.arxiv_2206_09197.casasAlveroAt_imp_cstarCasasAlveroUnital`,
  `Papers.arxiv_2206_09197.casasAlveroAt_imp_cstarCasasAlveroNonUnital`,
  `Papers.arxiv_2206_09197.cstarCasasAlveroUnitalAt_iff_casasAlveroAt`,
  `Papers.arxiv_2206_09197.cstarCasasAlveroNonUnitalAt_iff_casasAlveroAt`,
  `Papers.arxiv_2206_09197.casasAlveroConjecture_iff_cstarCasasAlveroUnital`,
  `Papers.arxiv_2206_09197.casasAlveroConjecture_iff_cstarCasasAlveroNonUnital`,
  `Papers.arxiv_2206_09197.cstarCasasAlveroUnital_deg_le_four`,
  `Papers.arxiv_2206_09197.cstarCasasAlveroNonUnital_deg_le_four`,
  `Papers.arxiv_2206_09197.cstarCasasAlveroUnitalAt_iff_poly`,
  `Papers.arxiv_2206_09197.cstarCasasAlveroUnital_iff_poly`: equivalence of the $C^*$-algebraic
  Casas–Alvero conjecture with classical Casas–Alvero and polynomial equality in `A[X]`, plus
  unconditional `n ≤ 4` theorems.
* `Papers.arxiv_2206_09197.exists_deg_two_common_zero_ne_pow_cstarMatrix`,
  `Papers.arxiv_2206_09197.not_cstarCasasAlvero_two_of_noncomm`,
  `Papers.arxiv_2206_09197.witness_deg_two_prod_complex_casasAlvero`,
  `Papers.arxiv_2206_09197.witness_prod_complex_casasAlvero`,
  `Papers.arxiv_2206_09197.witness_continuousMap_unitInterval_casasAlvero`,
  `Papers.arxiv_2206_09197.witness_zeroAtInfty_nat_casasAlvero`: non-commutative sharpness on
  `CStarMatrix (Fin 2) (Fin 2) ℂ` and joint witnesses on `ℂ × ℂ`, `C(Set.Icc (0 : ℝ) 1, ℂ)`,
  and `C₀(ℕ, ℂ)`.

## Source correspondence

* `CASAS_ALVERO.tex` (`arXiv:2206.09197v2`, §1, lines 96–102; §2,
  lines 110–123; Abstract, line 88): equivalence of `\ref{CALGEBRAICCASASALVERO}` with
  `\ref{CASASALVERO}`, `deg ≤ 4` cases, and sharpness/non-vacuity witnesses.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2206_09197

open scoped Polynomial

universe u

/-! ### 1. Equivalence of $C^*$-Casas–Alvero with Classical Casas–Alvero -/

section PairwiseEquivalence

private lemma list_ofFn_eq_replicate {α : Type*} {n : ℕ} (a : Fin n → α) (c : α)
    (ha : ∀ j : Fin n, a j = c) : List.ofFn a = List.replicate n c := by
  refine List.ext_getElem (by simp) fun i hi1 _ ↦ ?_
  simp [ha ⟨i, by simpa using hi1⟩]

private lemma eq_const_of_pairwise_factorIterDeriv {A : Type*} [CommCStarAlgebra A]
    {n : ℕ} (hn : 1 ≤ n) (hCA : Polynomial.CasasAlveroAt n) (a : Fin n → A)
    (hroots : ∀ k : ℕ, 1 ≤ k → k ≤ n - 1 →
      ∃ b : A, factorProd (List.ofFn a) b = 0 ∧ factorIterDeriv k (List.ofFn a) b = 0) :
    ∀ j : Fin n, a j = a ⟨0, hn⟩ := by
  let j₀ : Fin n := ⟨0, hn⟩
  intro j
  refine sub_eq_zero.mp (eq_zero_of_forall_characterSpace_eq_zero (a j - a j₀) fun χ ↦ ?_)
  let φ : A →ₐ[ℂ] ℂ := WeakDual.CharacterSpace.toAlgHom χ
  let P : ℂ[X] := ∏ i : Fin n, (Polynomial.X - Polynomial.C (φ (a i)))
  have hPmon : P.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_sub_C _
  have hPdeg : P.natDegree = n := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_sub_C _]; simp
  have hProots : ∀ k : ℕ, 1 ≤ k → k ≤ n - 1 →
      ∃ z : ℂ, P.IsRoot z ∧ (Polynomial.derivative^[k] P).IsRoot z := by
    intro k hk1 hk2
    rcases hroots k hk1 hk2 with ⟨b, hb0, hbk⟩
    have hlist : List.ofFn (fun i ↦ φ (a i)) = (List.ofFn a).map φ := by
      rw [List.map_ofFn]; rfl
    refine ⟨φ b, ?_, ?_⟩
    · rw [Polynomial.IsRoot, ← factorProd_ofFn_eq_eval, hlist, ← map_factorProd, hb0, map_zero]
    · rw [Polynomial.IsRoot, ← factorIterDeriv_ofFn_eq_eval, hlist, ← map_factorIterDeriv, hbk,
        map_zero]
  rcases hCA P hPmon hPdeg hProots with ⟨c, hc⟩
  have heval_eq : ∀ i : Fin n, φ (a i) = c := by
    intro i
    have hi : P.eval (φ (a i)) = 0 := by
      rw [Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    rw [hc, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C] at hi
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hi)
  simpa [φ, map_sub] using congrArg₂ (· - ·) (heval_eq j) (heval_eq j₀)

/-- Assuming `Polynomial.CasasAlveroAt n` over `ℂ`, `CStarCasasAlveroUnitalAt n` holds in every
universe. -/
theorem casasAlveroAt_imp_cstarCasasAlveroUnital (n : ℕ) (hCA : Polynomial.CasasAlveroAt n) :
    CStarCasasAlveroUnitalAt.{u} n := by
  rw [cstarCasasAlveroUnitalAt_iff]
  intro A _ a hroots
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, fun z ↦ by simp⟩
  · have ha := eq_const_of_pairwise_factorIterDeriv hn hCA a hroots
    refine ⟨a ⟨0, hn⟩, fun z ↦ ?_⟩
    rw [list_ofFn_eq_replicate a (a ⟨0, hn⟩) ha, factorProd_replicate]

/-- Assuming `Polynomial.CasasAlveroAt n` over `ℂ`, `CStarCasasAlveroNonUnitalAt n` holds in
every universe. -/
theorem casasAlveroAt_imp_cstarCasasAlveroNonUnital (n : ℕ) (hCA : Polynomial.CasasAlveroAt n) :
    CStarCasasAlveroNonUnitalAt.{u} n := by
  rw [cstarCasasAlveroNonUnitalAt_iff]
  intro A _ a hroots
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, fun z ↦ by simp⟩
  · let inr : A → Unitization ℂ A := (↑)
    have hroots_u : ∀ k : ℕ, 1 ≤ k → k ≤ n - 1 →
        ∃ b : Unitization ℂ A,
          factorProd (List.ofFn (fun i ↦ inr (a i))) b = 0 ∧
          factorIterDeriv k (List.ofFn (fun i ↦ inr (a i))) b = 0 := by
      intro k hk1 hk2
      rcases hroots k hk1 hk2 with ⟨b, hb0, hbk⟩
      have hlist : List.ofFn (fun i ↦ inr (a i)) = (List.ofFn a).map inr := by
        rw [List.map_ofFn]; rfl
      refine ⟨inr b, ?_, ?_⟩
      · rw [hlist, ← nonUnitalFactorProd_eq_factorProd (by simp [Nat.ne_of_gt hn]) (inr b),
          ← nonUnitalFactorIterDeriv_zero, ← inr_nonUnitalFactorIterDeriv 0 (List.ofFn a) b,
          nonUnitalFactorIterDeriv_zero, hb0]
        rfl
      · rw [hlist, ← inr_nonUnitalFactorIterDeriv_eq_factorIterDeriv (by simp; omega) b, hbk]
        rfl
    have ha : ∀ j : Fin n, a j = a ⟨0, hn⟩ := fun j ↦
      Unitization.inr_injective (eq_const_of_pairwise_factorIterDeriv hn hCA _ hroots_u j)
    refine ⟨a ⟨0, hn⟩, fun z ↦ ?_⟩
    rw [list_ofFn_eq_replicate a (a ⟨0, hn⟩) ha, nonUnitalFactorProd_replicate hn (a ⟨0, hn⟩) z]

private lemma complex_monic_eq_list_prod_of_natDegree {n : ℕ} {P : ℂ[X]}
    (hmon : P.Monic) (hdeg : P.natDegree = n) :
    ∃ a : Fin n → ℂ, P = ∏ i : Fin n, (Polynomial.X - Polynomial.C (a i)) := by
  have hsp : P.Splits := IsAlgClosed.splits P
  have hcard : P.roots.toList.length = n := by
    rw [Multiset.length_toList, ← hsp.natDegree_eq_card_roots, hdeg]
  let a : Fin n → ℂ := fun i ↦ P.roots.toList[i.1]'(hcard.symm ▸ i.2)
  refine ⟨a, ?_⟩
  have hof : List.ofFn a = P.roots.toList :=
    List.ext_getElem (by simp [hcard]) fun i _ _ ↦ by simp [a]
  have hcoe : ((List.ofFn a : List ℂ) : Multiset ℂ) = P.roots := by
    rw [hof, Multiset.coe_toList]
  calc
    P = (P.roots.map (Polynomial.X - Polynomial.C ·)).prod := hsp.eq_prod_roots_of_monic hmon
    _ = ((List.ofFn a).map (Polynomial.X - Polynomial.C ·)).prod := by rw [← hcoe]; rfl
    _ = ∏ i : Fin n, (Polynomial.X - Polynomial.C (a i)) := by
          rw [List.map_ofFn]
          simpa [Function.comp_def] using
            Fin.prod_ofFn (fun i : Fin n ↦ Polynomial.X - Polynomial.C (a i))

/-- Equivalence between `CStarCasasAlveroUnitalAt.{u} n` and `Polynomial.CasasAlveroAt n` in any
universe `u`. -/
theorem cstarCasasAlveroUnitalAt_iff_casasAlveroAt (n : ℕ) :
    CStarCasasAlveroUnitalAt.{u} n ↔ Polynomial.CasasAlveroAt n := by
  refine ⟨fun hC ↦ ?_, casasAlveroAt_imp_cstarCasasAlveroUnital n⟩
  rw [cstarCasasAlveroUnitalAt_iff] at hC
  intro P hmon hdeg hroots
  rcases complex_monic_eq_list_prod_of_natDegree hmon hdeg with ⟨a, rfl⟩
  let A₀ : Type u := C(PUnit.{u + 1}, ℂ)
  let ι : ℂ →ₐ[ℂ] A₀ := Algebra.ofId ℂ A₀
  let ev : A₀ →ₐ[ℂ] ℂ := ContinuousMap.evalAlgHom ℂ ℂ PUnit.unit
  have hlist_ι : List.ofFn (fun i ↦ ι (a i)) = (List.ofFn a).map ι := by
    rw [List.map_ofFn]; rfl
  have hev_ι : ∀ z : ℂ, ev (ι z) = z := ev.commutes
  have hlist_ev : (List.ofFn (fun i ↦ ι (a i))).map ev = List.ofFn a := by
    rw [List.map_ofFn]
    simp [Function.comp_def, hev_ι]
  rcases hC A₀ (fun i ↦ ι (a i)) fun k hk1 hk2 ↦ by
    rcases hroots k hk1 hk2 with ⟨z, hz0, hzk⟩
    refine ⟨ι z, ?_, ?_⟩
    · rw [hlist_ι, ← map_factorProd, factorProd_ofFn_eq_eval]
      exact (congrArg ι hz0).trans (map_zero ι)
    · rw [hlist_ι, ← map_factorIterDeriv, factorIterDeriv_ofFn_eq_eval]
      exact (congrArg ι hzk).trans (map_zero ι) with ⟨c₀, hc₀⟩
  refine ⟨ev c₀, Polynomial.funext fun z ↦ ?_⟩
  have hev := congrArg ev (hc₀ (ι z))
  rw [map_factorProd, hlist_ev, hev_ι z, factorProd_ofFn_eq_eval, map_pow, map_sub,
    hev_ι z] at hev
  rw [hev, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]

/-- Equivalence between `CStarCasasAlveroNonUnitalAt.{u} n` and `Polynomial.CasasAlveroAt n` in
any universe `u`. -/
theorem cstarCasasAlveroNonUnitalAt_iff_casasAlveroAt (n : ℕ) :
    CStarCasasAlveroNonUnitalAt.{u} n ↔ Polynomial.CasasAlveroAt n := by
  refine ⟨fun hC ↦ ?_, casasAlveroAt_imp_cstarCasasAlveroNonUnital n⟩
  rw [cstarCasasAlveroNonUnitalAt_iff] at hC
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Polynomial.casasAlvero_deg_zero
  · intro P hmon hdeg hroots
    rcases complex_monic_eq_list_prod_of_natDegree hmon hdeg with ⟨a, rfl⟩
    let A₀ : Type u := C(PUnit.{u + 1}, ℂ)
    let ι : ℂ →ₐ[ℂ] A₀ := Algebra.ofId ℂ A₀
    let ιₙ : ℂ →ₙₐ[ℂ] A₀ := ι.toNonUnitalAlgHom
    let ev : A₀ →ₐ[ℂ] ℂ := ContinuousMap.evalAlgHom ℂ ℂ PUnit.unit
    have hev_ι : ∀ z : ℂ, ev (ιₙ z) = z := ev.commutes
    have hlist_ι : List.ofFn (fun i ↦ ιₙ (a i)) = (List.ofFn a).map ιₙ := by
      rw [List.map_ofFn]; rfl
    have hlist_ev : (List.ofFn (fun i ↦ ιₙ (a i))).map ev = List.ofFn a := by
      rw [List.map_ofFn]
      simp [Function.comp_def, hev_ι]
    rcases hC A₀ (fun i ↦ ιₙ (a i)) fun k hk1 hk2 ↦ by
      rcases hroots k hk1 hk2 with ⟨z, hz0, hzk⟩
      refine ⟨ιₙ z, ?_, ?_⟩
      · rw [hlist_ι, ← map_nonUnitalFactorProd,
          nonUnitalFactorProd_eq_factorProd (by simp [Nat.ne_of_gt hn]),
          factorProd_ofFn_eq_eval]
        exact (congrArg ιₙ hz0).trans (map_zero ιₙ)
      · rw [hlist_ι, ← map_nonUnitalFactorIterDeriv,
          nonUnitalFactorIterDeriv_eq_factorIterDeriv (by simp; omega),
          factorIterDeriv_ofFn_eq_eval]
        exact (congrArg ιₙ hzk).trans (map_zero ιₙ) with ⟨c₀, hc₀⟩
    refine ⟨ev c₀, Polynomial.funext fun z ↦ ?_⟩
    have hev := congrArg ev (hc₀ (ιₙ z))
    rw [nonUnitalFactorProd_eq_factorProd (by simp [Nat.ne_of_gt hn]),
      nonUnitalPow_eq_pow _ hn, map_factorProd, hlist_ev, hev_ι z, factorProd_ofFn_eq_eval,
      map_pow, map_sub, hev_ι z] at hev
    rw [hev, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]

/-- The classical Casas–Alvero conjecture over `ℂ` is equivalent to `CStarCasasAlveroUnital.{u}`
in any universe `u`. -/
theorem casasAlveroConjecture_iff_cstarCasasAlveroUnital :
    Polynomial.CasasAlveroConjecture ↔ CStarCasasAlveroUnital.{u} := by
  rw [Polynomial.casasAlveroConjecture_iff, cstarCasasAlveroUnital_iff]
  exact forall_congr' fun n ↦ (cstarCasasAlveroUnitalAt_iff_casasAlveroAt.{u} n).symm

/-- The classical Casas–Alvero conjecture over `ℂ` is equivalent to
`CStarCasasAlveroNonUnital.{u}` in any universe `u`. -/
theorem casasAlveroConjecture_iff_cstarCasasAlveroNonUnital :
    Polynomial.CasasAlveroConjecture ↔ CStarCasasAlveroNonUnital.{u} := by
  rw [Polynomial.casasAlveroConjecture_iff_one_le, cstarCasasAlveroNonUnital_iff]
  exact forall₂_congr fun n _ ↦ (cstarCasasAlveroNonUnitalAt_iff_casasAlveroAt.{u} n).symm

/-- Unconditional $C^*$-algebraic Casas–Alvero theorem for unital commutative $C^*$-algebras in
degrees `n ≤ 4` (from Draisma–de Jong / `Polynomial.casasAlvero_deg_le_four`). -/
theorem cstarCasasAlveroUnital_deg_le_four :
    ∀ n ≤ 4, CStarCasasAlveroUnitalAt.{u} n :=
  fun n hn ↦ casasAlveroAt_imp_cstarCasasAlveroUnital n (Polynomial.casasAlvero_deg_le_four n hn)

/-- Unconditional $C^*$-algebraic Casas–Alvero theorem for possibly non-unital commutative
$C^*$-algebras in degrees `n ≤ 4`. -/
theorem cstarCasasAlveroNonUnital_deg_le_four :
    ∀ n ≤ 4, CStarCasasAlveroNonUnitalAt.{u} n :=
  fun n hn ↦ casasAlveroAt_imp_cstarCasasAlveroNonUnital n (Polynomial.casasAlvero_deg_le_four n hn)

/-- Equivalence between `CStarCasasAlveroUnitalAt.{u} n` and polynomial-ring equality in `A[X]`. -/
theorem cstarCasasAlveroUnitalAt_iff_poly (n : ℕ) :
    CStarCasasAlveroUnitalAt.{u} n ↔
      ∀ (A : Type u) [CommCStarAlgebra A] (a : Fin n → A),
        (∀ k : ℕ, 1 ≤ k → k ≤ n - 1 →
          ∃ b : A, factorProd (List.ofFn a) b = 0 ∧ factorIterDeriv k (List.ofFn a) b = 0) →
        ∃ c : A,
          (∏ j : Fin n, (Polynomial.X - Polynomial.C (a j))) =
            (Polynomial.X - Polynomial.C c) ^ n := by
  rw [cstarCasasAlveroUnitalAt_iff]
  refine forall₃_congr fun A _ a ↦ imp_congr_right fun _ ↦ exists_congr fun c ↦ ?_
  exact factorProd_eq_pow_iff_poly_eq a c

/-- Equivalence between `CStarCasasAlveroUnital.{u}` and polynomial-ring equality in `A[X]` across
all degrees `n : ℕ`. -/
theorem cstarCasasAlveroUnital_iff_poly :
    CStarCasasAlveroUnital.{u} ↔
      ∀ (n : ℕ) (A : Type u) [CommCStarAlgebra A] (a : Fin n → A),
        (∀ k : ℕ, 1 ≤ k → k ≤ n - 1 →
          ∃ b : A, factorProd (List.ofFn a) b = 0 ∧ factorIterDeriv k (List.ofFn a) b = 0) →
        ∃ c : A,
          (∏ j : Fin n, (Polynomial.X - Polynomial.C (a j))) =
            (Polynomial.X - Polynomial.C c) ^ n := by
  rw [cstarCasasAlveroUnital_iff]
  exact forall_congr' fun n ↦ cstarCasasAlveroUnitalAt_iff_poly.{u} n

end PairwiseEquivalence

/-! ### 2. Sharpness and Joint Intended-Domain Non-Vacuity Witnesses -/

section Witnesses

private noncomputable def upperUnit : CStarMatrix (Fin 2) (Fin 2) ℂ :=
  CStarMatrix.ofMatrix (Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0)

private noncomputable def lowerUnit : CStarMatrix (Fin 2) (Fin 2) ℂ :=
  CStarMatrix.ofMatrix (Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0)

private lemma upperUnit_mul_self : upperUnit * upperUnit = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [upperUnit, CStarMatrix.mul_apply]

/-- Non-commutative degree-2 sharpness witness in `CStarMatrix (Fin 2) (Fin 2) ℂ`:
taking `a = 0`, `b = 2 • upperUnit`, and `c = upperUnit` annihilates both $P(c)$ and $P'(c)$,
yet `a ≠ b` and no `d : CStarMatrix (Fin 2) (Fin 2) ℂ` satisfies `P(z) = (z - d)^2` for all
`z`. -/
theorem exists_deg_two_common_zero_ne_pow_cstarMatrix :
    ∃ (a b c : CStarMatrix (Fin 2) (Fin 2) ℂ), a ≠ b ∧
      nonUnitalFactorProd [a, b] c = 0 ∧ nonUnitalFactorDeriv [a, b] c = 0 ∧
      factorProd [a, b] c = 0 ∧ factorDeriv [a, b] c = 0 ∧
      (¬ ∃ d : CStarMatrix (Fin 2) (Fin 2) ℂ,
        ∀ z, nonUnitalFactorProd [a, b] z = nonUnitalPow (z - d) 2) ∧
      (¬ ∃ d : CStarMatrix (Fin 2) (Fin 2) ℂ,
        ∀ z, factorProd [a, b] z = (z - d) ^ 2) := by
  let a : CStarMatrix (Fin 2) (Fin 2) ℂ := 0
  let b : CStarMatrix (Fin 2) (Fin 2) ℂ := (2 : ℂ) • upperUnit
  let c : CStarMatrix (Fin 2) (Fin 2) ℂ := upperUnit
  have ha0 : a = 0 := rfl
  have hcb : c - b = -upperUnit := by simp only [c, b, two_smul]; abel
  have hP_unital : factorProd [a, b] c = 0 := by
    rw [factorProd_pair, ha0, sub_zero, hcb, mul_neg, upperUnit_mul_self, neg_zero]
  have hPd_unital : factorDeriv [a, b] c = 0 := by
    rw [factorDeriv_pair, ha0, sub_zero, hcb, neg_add_cancel]
  have hP_nu : nonUnitalFactorProd [a, b] c = 0 := by
    rw [nonUnitalFactorProd_pair, ha0, sub_zero, hcb, mul_neg, upperUnit_mul_self, neg_zero]
  have hPd_nu : nonUnitalFactorDeriv [a, b] c = 0 := by
    rw [nonUnitalFactorDeriv_pair, ha0, sub_zero, hcb, neg_add_cancel]
  have hab : a ≠ b := fun h ↦ by
    simpa [a, b, upperUnit] using congrArg (fun M : CStarMatrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) h.symm
  have hno_unital : ¬ ∃ d : CStarMatrix (Fin 2) (Fin 2) ℂ,
      ∀ z, factorProd [a, b] z = (z - d) ^ 2 := by
    rintro ⟨d, hd⟩
    have h0 := hd 0
    rw [factorProd_pair, ha0, sub_zero, zero_sub, zero_mul, zero_sub, neg_sq] at h0
    have h1 := hd 1
    have h1d : (1 - d) ^ 2 = 1 - (2 : ℂ) • d := by
      rw [sq, sub_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, ← sq, ← h0, sub_zero,
        sub_sub, ← two_smul ℂ d]
    rw [factorProd_pair, ha0, sub_zero, one_mul, h1d] at h1
    have h2d : (2 : ℂ) • d = b := sub_right_injective h1.symm
    have hd_eq : d = upperUnit := by
      have hhalf := congrArg (fun M : CStarMatrix (Fin 2) (Fin 2) ℂ ↦ (2 : ℂ)⁻¹ • M) h2d
      simpa [b, smul_smul] using hhalf
    have hlow := hd lowerUnit
    rw [hd_eq, factorProd_pair, ha0, sub_zero, sq] at hlow
    have h11 := congrArg (fun M : CStarMatrix (Fin 2) (Fin 2) ℂ ↦ M 1 1) hlow
    simp [lowerUnit, upperUnit, b, CStarMatrix.mul_apply] at h11
  have hno_nu : ¬ ∃ d : CStarMatrix (Fin 2) (Fin 2) ℂ,
      ∀ z, nonUnitalFactorProd [a, b] z = nonUnitalPow (z - d) 2 := by
    rintro ⟨d, hd⟩
    exact hno_unital ⟨d, fun z ↦ by
      rw [← nonUnitalFactorProd_eq_factorProd (List.cons_ne_nil _ _) z, hd z,
        nonUnitalPow_eq_pow _ (by omega)]⟩
  exact ⟨a, b, c, hab, hP_nu, hPd_nu, hP_unital, hPd_unital, hno_nu, hno_unital⟩

/-- Sharpness of commutativity: the degree-2 $C^*$-algebraic Casas–Alvero statement
(`CStarCasasAlveroNonUnitalAt 2` and `CStarCasasAlveroUnitalAt 2`) fails on the non-commutative
$C^*$-algebra `CStarMatrix (Fin 2) (Fin 2) ℂ` (for both non-unital and unital settings). -/
theorem not_cstarCasasAlvero_two_of_noncomm :
    (¬ ∀ (a : Fin 2 → CStarMatrix (Fin 2) (Fin 2) ℂ),
      (∀ k : ℕ, 1 ≤ k → k ≤ 2 - 1 →
        ∃ b : CStarMatrix (Fin 2) (Fin 2) ℂ,
          nonUnitalFactorProd (List.ofFn a) b = 0 ∧
            nonUnitalFactorIterDeriv k (List.ofFn a) b = 0) →
      ∃ c, ∀ z, nonUnitalFactorProd (List.ofFn a) z = nonUnitalPow (z - c) 2) ∧
    (¬ ∀ (a : Fin 2 → CStarMatrix (Fin 2) (Fin 2) ℂ),
      (∀ k : ℕ, 1 ≤ k → k ≤ 2 - 1 →
        ∃ b : CStarMatrix (Fin 2) (Fin 2) ℂ,
          factorProd (List.ofFn a) b = 0 ∧
            factorIterDeriv k (List.ofFn a) b = 0) →
      ∃ c, ∀ z, factorProd (List.ofFn a) z = (z - c) ^ 2) := by
  rcases exists_deg_two_common_zero_ne_pow_cstarMatrix with
    ⟨x, y, c, _, hPnu, hPdnu, hPu, hPdu, hnonu, hnou⟩
  let a : Fin 2 → CStarMatrix (Fin 2) (Fin 2) ℂ := ![x, y]
  have hlist : List.ofFn a = [x, y] := by simp [a, List.ofFn_succ]
  refine ⟨fun H ↦ hnonu ?_, fun H ↦ hnou ?_⟩
  · rcases H a fun k hk1 hk2 ↦ by
      obtain rfl : k = 1 := by omega
      refine ⟨c, ?_, ?_⟩
      · rw [hlist]; exact hPnu
      · rw [hlist, ← nonUnitalFactorDeriv_def]; exact hPdnu with ⟨d, hd⟩
    exact ⟨d, fun z ↦ hlist ▸ hd z⟩
  · rcases H a fun k hk1 hk2 ↦ by
      obtain rfl : k = 1 := by omega
      refine ⟨c, ?_, ?_⟩
      · rw [hlist]; exact hPu
      · rw [hlist, ← factorDeriv_def]; exact hPdu with ⟨d, hd⟩
    exact ⟨d, fun z ↦ hlist ▸ hd z⟩

/-- Non-degenerate degree-2 joint witness in `ℂ × ℂ`: for `b = (1, -Complex.I)` and
`a = fun _ : Fin 2 ↦ b`, `b` has distinct nonzero coordinates, both unital and non-unital
polynomials and first derivatives vanish at `b` while being nonzero at `0`, and `b` realizes the
degree-2 square conclusions. -/
theorem witness_deg_two_prod_complex_casasAlvero :
    let b : ℂ × ℂ := (1, -Complex.I)
    let a : Fin 2 → ℂ × ℂ := fun _ ↦ b
    b.1 ≠ b.2 ∧
      factorProd (List.ofFn a) b = 0 ∧
      factorDeriv (List.ofFn a) b = 0 ∧
      nonUnitalFactorProd (List.ofFn a) b = 0 ∧
      nonUnitalFactorDeriv (List.ofFn a) b = 0 ∧
      factorProd (List.ofFn a) 0 ≠ 0 ∧
      nonUnitalFactorProd (List.ofFn a) 0 ≠ 0 ∧
      (∃ c : ℂ × ℂ, ∀ z : ℂ × ℂ, factorProd (List.ofFn a) z = (z - c) ^ 2) ∧
      (∃ c : ℂ × ℂ, ∀ z : ℂ × ℂ,
        nonUnitalFactorProd (List.ofFn a) z = nonUnitalPow (z - c) 2) := by
  intro b a
  have hneq : b.1 ≠ b.2 := fun h ↦ by simpa [b] using congrArg Complex.im h
  have hlist : List.ofFn a = [b, b] := by simp [a, List.ofFn_succ]
  refine ⟨hneq, by rw [hlist, factorProd_pair, sub_self, zero_mul],
    by rw [hlist, factorDeriv_pair, sub_self, add_zero],
    by rw [hlist, nonUnitalFactorProd_pair, sub_self, zero_mul],
    by rw [hlist, nonUnitalFactorDeriv_pair, sub_self, add_zero],
    fun h0 ↦ by rw [hlist, factorProd_pair, zero_sub, neg_mul_neg] at h0
                simpa [b] using congrArg Prod.fst h0,
    fun h0 ↦ by rw [hlist, nonUnitalFactorProd_pair, zero_sub, neg_mul_neg] at h0
                simpa [b] using congrArg Prod.fst h0,
    ⟨b, fun z ↦ by rw [hlist, factorProd_pair, sq]⟩,
    ⟨b, fun z ↦ by rw [hlist, nonUnitalFactorProd_pair, nonUnitalPow_two]⟩⟩

private lemma eraseIdx_twice_replicate_three {A : Type*} (b : A)
    (j : Fin (List.replicate 3 b).length) (i : Fin ((List.replicate 3 b).eraseIdx j).length) :
    ((List.replicate 3 b).eraseIdx j).eraseIdx i = [b] := by
  have hj : j.1 < 3 := by simpa only [List.length_replicate] using j.2
  have hlen : ((List.replicate 3 b).eraseIdx j).length = 2 := by
    rw [List.length_eraseIdx_of_lt j.2, List.length_replicate]
  have hi : i.1 < 2 := hlen ▸ i.2
  interval_cases hjn : j.1 <;> interval_cases hin : i.1 <;> rfl

private lemma factorIterDeriv_replicate_three_self {A : Type*} [Ring A] (b : A) {k : ℕ}
    (hk : k < 3) : factorIterDeriv k (List.replicate 3 b) b = 0 := by
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
  · simp
  · simp [factorIterDeriv_succ, Fin.sum_univ_three]
  · simp only [factorIterDeriv_succ]
    refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun i _ ↦ ?_
    rw [factorIterDeriv_zero, eraseIdx_twice_replicate_three, factorProd_cons, factorProd_nil,
      sub_self, zero_mul]

private lemma nonUnitalFactorIterDeriv_replicate_three_self {A : Type*} [NonUnitalRing A]
    (b : A) {k : ℕ} (hk : k < 3) : nonUnitalFactorIterDeriv k (List.replicate 3 b) b = 0 := by
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
  · rw [nonUnitalFactorIterDeriv_zero, nonUnitalFactorProd_replicate (by omega), sub_self,
      nonUnitalPow_succ_of_one_le _ (by omega), nonUnitalPow_succ_of_one_le _ (by omega),
      nonUnitalPow_one, mul_zero]
  · simp [nonUnitalFactorIterDeriv_succ, Fin.sum_univ_three]
  · simp only [nonUnitalFactorIterDeriv_succ]
    refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun i _ ↦ ?_
    rw [nonUnitalFactorIterDeriv_zero, eraseIdx_twice_replicate_three,
      nonUnitalFactorProd_singleton, sub_self]

/-- Non-degenerate degree-3 joint witness in `ℂ × ℂ` (`CommCStarAlgebra (ℂ × ℂ)`): for
`b = (1, -Complex.I)` and `a = fun _ : Fin 3 ↦ b`, `b` has distinct nonzero coordinates, all
derivatives of order `< 3` vanish at `b`, the pairwise common-zero hypothesis holds, `factorProd`
is nontrivial at `(0, 0)`, and `b` is a cube center. -/
theorem witness_prod_complex_casasAlvero :
    let b : ℂ × ℂ := (1, -Complex.I)
    let a : Fin 3 → ℂ × ℂ := fun _ ↦ b
    b.1 ≠ b.2 ∧
      (∀ k : ℕ, k < 3 → factorIterDeriv k (List.ofFn a) b = 0) ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ 2 →
        ∃ d : ℂ × ℂ, factorProd (List.ofFn a) d = 0 ∧
          factorIterDeriv k (List.ofFn a) d = 0) ∧
      factorProd (List.ofFn a) 0 ≠ 0 ∧
      ∃ c : ℂ × ℂ, ∀ z : ℂ × ℂ, factorProd (List.ofFn a) z = (z - c) ^ 3 := by
  intro b a
  have hneq : b.1 ≠ b.2 := fun h ↦ by simpa [b] using congrArg Complex.im h
  have hlist : List.ofFn a = List.replicate 3 b := list_ofFn_eq_replicate a b fun _ ↦ rfl
  have hsingle : ∀ k : ℕ, k < 3 → factorIterDeriv k (List.ofFn a) b = 0 := fun k hk ↦ by
    rw [hlist]; exact factorIterDeriv_replicate_three_self b hk
  refine ⟨hneq, hsingle,
    fun k _ hk2 ↦ ⟨b, by simpa using hsingle 0 (by omega), hsingle k (by omega)⟩,
    fun h0 ↦ by
      rw [hlist, factorProd_replicate, zero_sub, neg_pow] at h0
      simpa [b] using congrArg Prod.fst h0,
    ⟨b, fun z ↦ by rw [hlist, factorProd_replicate]⟩⟩

/-- Non-degenerate degree-3 joint witness in the infinite-dimensional unital commutative
$C^*$-algebra `C(Set.Icc (0 : ℝ) 1, ℂ)`: the non-constant coordinate function `x ↦ (x : ℂ)`
satisfies both the single-zero and pairwise degree-3 Casas–Alvero hypotheses with non-zero
evaluation at `0`. -/
theorem witness_continuousMap_unitInterval_casasAlvero :
    let b : C(Set.Icc (0 : ℝ) 1, ℂ) := ⟨fun x ↦ ((x : ℝ) : ℂ), by fun_prop⟩
    let a : Fin 3 → C(Set.Icc (0 : ℝ) 1, ℂ) := fun _ ↦ b
    b ⟨0, by norm_num⟩ ≠ b ⟨1, by norm_num⟩ ∧
      (∀ k : ℕ, k < 3 → factorIterDeriv k (List.ofFn a) b = 0) ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ 2 →
        ∃ d : C(Set.Icc (0 : ℝ) 1, ℂ),
          factorProd (List.ofFn a) d = 0 ∧ factorIterDeriv k (List.ofFn a) d = 0) ∧
      factorProd (List.ofFn a) 0 ≠ 0 ∧
      ∃ c : C(Set.Icc (0 : ℝ) 1, ℂ),
        ∀ z : C(Set.Icc (0 : ℝ) 1, ℂ), factorProd (List.ofFn a) z = (z - c) ^ 3 := by
  intro b a
  have hlist : List.ofFn a = List.replicate 3 b := list_ofFn_eq_replicate a b fun _ ↦ rfl
  have hsingle : ∀ k : ℕ, k < 3 → factorIterDeriv k (List.ofFn a) b = 0 := fun k hk ↦ by
    rw [hlist]; exact factorIterDeriv_replicate_three_self b hk
  refine ⟨by simp [b], hsingle,
    fun k _ hk2 ↦ ⟨b, by simpa using hsingle 0 (by omega), hsingle k (by omega)⟩,
    fun h0 ↦ by
      rw [hlist, factorProd_replicate, zero_sub, neg_pow] at h0
      simpa [b] using DFunLike.congr_fun h0 ⟨1, by norm_num⟩,
    ⟨b, fun z ↦ by rw [hlist, factorProd_replicate]⟩⟩

open scoped ZeroAtInfty in
/-- Non-degenerate degree-3 joint witness in the genuinely non-unital infinite-dimensional
commutative $C^*$-algebra `C₀(ℕ, ℂ)`: the finitely supported function taking values `2, 3, 0, …`
satisfies both the single-zero and pairwise degree-3 non-unital Casas–Alvero hypotheses with
non-zero evaluation at `0`. -/
theorem witness_zeroAtInfty_nat_casasAlvero :
    let b : C₀(ℕ, ℂ) :=
      { toFun := fun k ↦ if k = 0 then 2 else if k = 1 then 3 else 0
        continuous_toFun := continuous_of_discreteTopology
        zero_at_infty' := by
          rw [Filter.cocompact_eq_cofinite, Filter.tendsto_def]
          intro s hs
          refine ((Set.finite_singleton (1 : ℕ)).insert 0).subset fun k hk ↦ ?_
          by_contra hk01
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hk01
          exact hk (by simp [Set.mem_preimage, hk01.1, hk01.2, mem_of_mem_nhds hs]) }
    let a : Fin 3 → C₀(ℕ, ℂ) := fun _ ↦ b
    b 0 ≠ b 1 ∧
      (∀ k : ℕ, k < 3 → nonUnitalFactorIterDeriv k (List.ofFn a) b = 0) ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ 2 →
        ∃ d : C₀(ℕ, ℂ),
          nonUnitalFactorProd (List.ofFn a) d = 0 ∧
            nonUnitalFactorIterDeriv k (List.ofFn a) d = 0) ∧
      nonUnitalFactorProd (List.ofFn a) 0 ≠ 0 ∧
      ∃ c : C₀(ℕ, ℂ),
        ∀ z : C₀(ℕ, ℂ), nonUnitalFactorProd (List.ofFn a) z = nonUnitalPow (z - c) 3 := by
  intro b a
  have hlist : List.ofFn a = List.replicate 3 b := list_ofFn_eq_replicate a b fun _ ↦ rfl
  have hsingle : ∀ k : ℕ, k < 3 → nonUnitalFactorIterDeriv k (List.ofFn a) b = 0 := fun k hk ↦ by
    rw [hlist]; exact nonUnitalFactorIterDeriv_replicate_three_self b hk
  refine ⟨by simp [b], hsingle,
    fun k _ hk2 ↦ ⟨b, by simpa using hsingle 0 (by omega), hsingle k (by omega)⟩,
    fun h0 ↦ by
      rw [hlist, nonUnitalFactorProd_replicate (by omega),
        nonUnitalPow_succ_of_one_le _ (by omega), nonUnitalPow_two] at h0
      simpa [b] using DFunLike.congr_fun h0 0,
    ⟨b, fun z ↦ by rw [hlist, nonUnitalFactorProd_replicate (by omega)]⟩⟩

end Witnesses

end Papers.arxiv_2206_09197
