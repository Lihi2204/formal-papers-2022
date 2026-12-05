module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ibragim A. Tlyustangelov, "On symmetries of
   3-dimensional algebraic continued fractions", arXiv:2212.04758 (arXiv:2212.04758v1),
   https://arxiv.org/abs/2212.04758. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.RingTheory.Trace.Basic
public import Papers.arxiv_2212_04758.Defs
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2212_04758.AlgebraicEigenbasis
import Papers.arxiv_2212_04758.SymmetryAction

/-!
# Low-Dimensional Lattice Normal Forms and Trace Helpers

This module establishes shared spectral, trace, and lattice-conjugation lemmas for low-dimensional
algebraic continued fractions, proves that proper and proper cyclic symmetries coincide for `n = 3`,
computes the characteristic polynomial `X^3 - 1`, and conjugates any `GL_3(ℤ)` proper symmetry to
one of two explicit integer model operators for I. A. Tlyustangelov, *On symmetries of 3-dimensional
algebraic continued fractions* (`arXiv:2212.04758v1`), verified under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2212_04758.trace_zero_of_palindromic`,
  `Papers.arxiv_2212_04758.exists_glZ_row_zero_one`,
  `Papers.arxiv_2212_04758.trace_adjoin_singleton_eq_neg_coeff`
* `Papers.arxiv_2212_04758.isProperSymmetry_iff_isProperCyclicSymmetry_dim2`
* `Papers.arxiv_2212_04758.charpoly_eq_X_pow_three_sub_one_of_proper_dim2`
* `Papers.arxiv_2212_04758.modelSymDim2`,
  `Papers.arxiv_2212_04758.exists_glZ_conj_modelSymDim2`

## Source correspondence

* `main.tex` (`arXiv:2212.04758v1`):
  Section 2, Theorem 1 (, `main.tex:223-230`) and Theorem 2
  (, `main.tex:234-242`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_04758

open KleinPolyhedron Matrix IntermediateField Polynomial
open scoped IntermediateField Polynomial

private abbrev GLZ (m : ℕ) := Matrix.GeneralLinearGroup (Fin m) ℤ

private lemma gl_inv_mul {m : ℕ} (P : GLZ m) : (P⁻¹).1 * P.1 = 1 :=
  congrArg Units.val (inv_mul_cancel P)

private lemma trace_glZ_conj {m : ℕ} (Q : GLZ m) (M : Matrix (Fin m) (Fin m) ℤ) :
    (Q.1 * M * (Q⁻¹).1).trace = M.trace := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, gl_inv_mul Q, Matrix.one_mul]

/-! ### Shared spectral, trace, and lattice-conjugation helpers -/

/-- Every palindromic symmetry of an algebraic continued fraction whose line permutation has no
fixed points has matrix trace `0`. -/
theorem trace_zero_of_palindromic {d : ℕ}
    {l : Fin (d + 1) → Submodule ℝ (Fin (d + 1) → ℝ)} (hl : IsAlgebraicCF l)
    {G : Matrix.GeneralLinearGroup (Fin (d + 1)) ℤ} (hG : IsPalindromicSymmetry l G) :
    G.1.trace = 0 := by
  have hirr := hl.isIrrationalFrame
  have hlf : IsLineFrame l := (isIrrationalFrame_iff.mp hirr).1
  obtain ⟨b, hb⟩ := hlf.exists_basis
  have hGs : G ∈ symZ l := (isPalindromicSymmetry_iff.mp hG).1
  have hdiag : ∀ i : Fin (d + 1), b.repr (glZLinearEquiv G (b i)) i = 0 := fun i ↦ by
    have hmap := map_line_eq_symPerm hirr hGs i
    have hmem : glZLinearEquiv G (b i) ∈ ℝ ∙ b (symPerm l G i) := by
      rw [← hb (symPerm l G i), ← hmap]
      exact ⟨b i, hb i ▸ Submodule.mem_span_singleton_self (b i), rfl⟩
    rcases Submodule.mem_span_singleton.mp hmem with ⟨μ, hμ⟩
    rw [← hμ, map_smul, b.repr_self, Finsupp.smul_apply, Finsupp.single_apply,
      ite_eq_right_iff.mpr fun h ↦ absurd h (hG.symPerm_ne_self hl i), smul_zero]
  let B : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := of fun r i ↦ b i r
  let Cmat : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := of fun i c ↦ b.repr (Pi.single c 1) i
  have hBC : B * Cmat = 1 := by
    ext r c; rw [Matrix.mul_apply, Matrix.one_apply]
    simpa [B, Cmat, Pi.single_apply, mul_comm, eq_comm] using
      congrFun (b.sum_repr (Pi.single c (1 : ℝ))) r
  let GR : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := G.1.map (Int.cast : ℤ → ℝ)
  have hentry : ∀ i : Fin (d + 1), (Cmat * GR * B) i i = 0 := fun i ↦ by
    let φi : (Fin (d + 1) → ℝ) →ₗ[ℝ] ℝ := (Finsupp.lapply i).comp b.repr.toLinearMap
    have hlin : ∑ c : Fin (d + 1), b.repr (Pi.single c 1) i * (glZLinearEquiv G (b i) c) =
        b.repr (glZLinearEquiv G (b i)) i := by
      have hdecomp : glZLinearEquiv G (b i) =
          ∑ c : Fin (d + 1), (glZLinearEquiv G (b i) c) • Pi.single c (1 : ℝ) := by
        ext r; simp [Finset.sum_apply, Pi.single_apply]
      have hmap := congrArg φi hdecomp
      rw [map_sum] at hmap
      refine (Finset.sum_congr rfl fun c _ ↦ ?_).trans hmap.symm
      simp [φi, mul_comm]
    have hmul : (Cmat * GR * B) i i =
        ∑ c : Fin (d + 1), b.repr (Pi.single c 1) i * (glZLinearEquiv G (b i) c) := by
      simp only [Matrix.mul_apply, Cmat, GR, B, of_apply, glZLinearEquiv_apply, mulVec,
        dotProduct, map_apply]
      simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    rw [hmul, hlin, hdiag i]
  have htrR : GR.trace = 0 := by
    calc GR.trace = (GR * (B * Cmat)).trace := by rw [hBC, Matrix.mul_one]
      _ = (Cmat * GR * B).trace := by
          rw [← Matrix.mul_assoc, Matrix.trace_mul_comm (GR * B) Cmat, ← Matrix.mul_assoc]
      _ = 0 := by simp [Matrix.trace, Matrix.diag_apply, hentry]
  apply Int.cast_injective (α := ℝ)
  simpa [GR, Matrix.trace, Matrix.diag_apply] using htrR

/-- Any integer matrix `M` with eigenvalue `1` (`det (M - I) = 0`) is `GL(ℤ)`-conjugate to a
matrix whose zeroth row is `(1, 0, ..., 0)`. -/
theorem exists_glZ_row_zero_one {m : ℕ} {M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ}
    (hdet : (M.map (Int.castRingHom ℚ) - 1).det = 0) :
    ∃ Q : Matrix.GeneralLinearGroup (Fin (m + 1)) ℤ, ∀ k : Fin (m + 1),
      (Q.1 * M * (Q⁻¹).1) 0 k = if k = 0 then 1 else 0 := by
  have hdetT : (Mᵀ.map (Int.castRingHom ℚ) - 1).det = 0 := by
    have htr : (M.map (Int.castRingHom ℚ) - 1)ᵀ = Mᵀ.map (Int.castRingHom ℚ) - 1 := by
      ext r c; simp [Matrix.sub_apply, Matrix.one_apply, eq_comm]
    rw [← htr, det_transpose]; exact hdet
  obtain ⟨q, hq0, hmulQ⟩ := exists_mulVec_eq_zero_iff.mpr hdetT
  let denProd : ℕ := ∏ j : Fin (m + 1), (q j).den
  have hD_pos : 0 < denProd := Finset.prod_pos fun j _ ↦ (q j).den_pos
  have hDq_int : ∀ i : Fin (m + 1), ∃ z : ℤ, (z : ℚ) = (denProd : ℚ) * q i := fun i ↦ by
    rcases Finset.dvd_prod_of_mem (fun j : Fin (m + 1) ↦ (q j).den) (Finset.mem_univ i) with
      ⟨s, hs⟩
    have hden_ne : ((q i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (q i).den_pos.ne'
    refine ⟨(s : ℤ) * (q i).num, ?_⟩
    change (((s : ℤ) * (q i).num : ℤ) : ℚ) = ((∏ j : Fin (m + 1), (q j).den : ℕ) : ℚ) * q i
    rw [hs]; push_cast
    calc (s : ℚ) * ((q i).num : ℚ)
        = (s : ℚ) * (((q i).den : ℚ) * ((q i).num / (q i).den)) := by
          rw [mul_div_cancel₀ _ hden_ne]
      _ = ((q i).den : ℚ) * (s : ℚ) * q i := by rw [Rat.num_div_den]; ring
  choose z hz using hDq_int
  have hz_ne : z ≠ 0 := fun h0 ↦ by
    rcases Function.ne_iff.mp hq0 with ⟨i₀, hi₀⟩
    have hzi : ((z i₀ : ℤ) : ℚ) = 0 := by simp [h0]
    rw [hz i₀, mul_eq_zero] at hzi
    exact hi₀ (hzi.resolve_left (Nat.cast_ne_zero.mpr hD_pos.ne'))
  have hz_fix : Mᵀ *ᵥ z = z := by
    have hqM : Mᵀ.map (Int.castRingHom ℚ) *ᵥ q = q :=
      sub_eq_zero.mp (by rwa [sub_mulVec, one_mulVec] at hmulQ)
    have hMz : Mᵀ.map (Int.castRingHom ℚ) *ᵥ (fun i ↦ (z i : ℚ)) = fun i ↦ (z i : ℚ) := by
      rw [show (fun i ↦ (z i : ℚ)) = (denProd : ℚ) • q from funext hz, mulVec_smul, hqM]
    ext r; apply Int.cast_injective (α := ℚ)
    simpa [mulVec, dotProduct] using congrFun hMz r
  have hz_ker : (Mᵀ - 1) *ᵥ z = 0 := by rw [sub_mulVec, one_mulVec, hz_fix, sub_self]
  let N : Submodule ℤ (Fin (m + 1) → ℤ) := LinearMap.ker (Matrix.toLin' (Mᵀ - 1))
  obtain ⟨n, o, hno, bO, bN, a, hsnf⟩ :=
    N.exists_smith_normal_form_of_le (Pi.basisFun ℤ (Fin (m + 1))) ⊤ le_top
  have ho : o = m + 1 := by
    simpa using Fintype.card_eq.mpr
      ⟨(bO.map (LinearEquiv.ofTop ⊤ rfl)).indexEquiv (Pi.basisFun ℤ (Fin (m + 1)))⟩
  subst o
  let bM : Module.Basis (Fin (m + 1)) ℤ (Fin (m + 1) → ℤ) := bO.map (LinearEquiv.ofTop ⊤ rfl)
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := Nat.eq_zero_of_not_pos h0
    subst hn0
    have hzN : z ∈ N := LinearMap.mem_ker.mpr hz_ker
    have hz_sum := congrArg Subtype.val (bN.sum_repr ⟨z, hzN⟩)
    simp at hz_sum; exact hz_ne hz_sum.symm
  have hbM0 : Mᵀ *ᵥ bM 0 = bM 0 := by
    let i0 : Fin n := ⟨0, hn_pos⟩
    have hsnf0 : (bN i0 : Fin (m + 1) → ℤ) = a i0 • bM 0 := hsnf i0
    have ha0 : a i0 ≠ 0 := fun h0 ↦ bN.ne_zero i0 (Subtype.ext (by simp [hsnf0, h0]))
    have hker0 : (Mᵀ - 1) *ᵥ (bN i0 : Fin (m + 1) → ℤ) = 0 := (bN i0).2
    rw [hsnf0, mulVec_smul] at hker0
    exact sub_eq_zero.mp (by simpa [sub_mulVec, one_mulVec] using
      (smul_eq_zero.mp hker0).resolve_left ha0)
  let Pmat : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ := of fun r k ↦ bM k r
  let Rmat : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ := of fun k c ↦ bM.repr (Pi.single c 1) k
  have hPR : Pmat * Rmat = 1 := by
    ext r c; rw [Matrix.mul_apply, Matrix.one_apply]
    simpa [Pmat, Rmat, Pi.single_apply, zsmul_eq_mul, mul_comm, eq_comm] using
      congrFun (bM.sum_repr (Pi.single c 1)) r
  have hRP : Rmat * Pmat = 1 := mul_eq_one_comm.mp hPR
  let Q : GLZ (m + 1) := ⟨Pmatᵀ, Rmatᵀ,
    by rw [← transpose_mul, hRP, transpose_one],
    by rw [← transpose_mul, hPR, transpose_one]⟩
  refine ⟨Q, fun k ↦ ?_⟩
  have hcol0 : Pmat *ᵥ Pi.single 0 1 = bM 0 := by
    ext r; simp [Pmat, mulVec, dotProduct, Pi.single_apply]
  have hR_bM0 : Rmat *ᵥ bM 0 = Pi.single 0 1 := by
    rw [← hcol0, mulVec_mulVec, hRP, one_mulVec]
  have hentry : (Rmat * Mᵀ * Pmat) k 0 = (if k = 0 then 1 else 0) := by
    have h1 : (Rmat * Mᵀ * Pmat) *ᵥ Pi.single 0 1 = Pi.single 0 1 := by
      rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, hcol0, hbM0, hR_bM0]
    simpa [mulVec, dotProduct, Pi.single_apply] using congrFun h1 k
  have ht : (Rmat * Mᵀ * Pmat)ᵀ = Q.1 * M * (Q⁻¹).1 := by
    change (Rmat * Mᵀ * Pmat)ᵀ = Pmatᵀ * M * Rmatᵀ
    simp [transpose_mul, Matrix.mul_assoc]
  rw [← ht, transpose_apply, hentry]

/-- From `(minpoly ℚ ω).degree = n`, extract integrality of `ω` over `ℚ` and `natDegree = n`. -/
theorem isIntegral_and_natDegree_of_minpoly_degree {ω : ℝ} {n : ℕ} (_hn : 0 < n)
    (hdeg : (minpoly ℚ ω).degree = n) :
    IsIntegral ℚ ω ∧ (minpoly ℚ ω).natDegree = n := by
  have hint : IsIntegral ℚ ω := by
    by_contra h
    rw [minpoly.eq_zero h, Polynomial.degree_zero] at hdeg
    exact WithBot.bot_ne_coe hdeg
  refine ⟨hint, ?_⟩
  rw [Polynomial.degree_eq_natDegree (minpoly.ne_zero hint)] at hdeg
  exact WithBot.coe_inj.mp hdeg

/-- The trace of `ω` in `ℚ(ω)` equals `-(minpoly ℚ ω).coeff (n - 1)` when `deg_ℚ(ω) = n > 0`. -/
theorem trace_adjoin_singleton_eq_neg_coeff {ω : ℝ} {n : ℕ} (hn : 0 < n)
    (hdeg : (minpoly ℚ ω).degree = n) :
    Algebra.trace ℚ (IntermediateField.adjoin ℚ ({ω} : Set ℝ))
      ⟨ω, IntermediateField.subset_adjoin ℚ ({ω} : Set ℝ) rfl⟩ =
      -(minpoly ℚ ω).coeff (n - 1) := by
  rcases isIntegral_and_natDegree_of_minpoly_degree hn hdeg with ⟨hint, hndeg⟩
  let L : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ ({ω} : Set ℝ)
  let ωL : L := ⟨ω, IntermediateField.subset_adjoin ℚ ({ω} : Set ℝ) rfl⟩
  have hFD : FiniteDimensional ℚ L := IntermediateField.adjoin.finiteDimensional hint
  have hfin : Module.finrank ℚ L = n := (IntermediateField.adjoin.finrank hint).trans hndeg
  have hminL : minpoly ℚ ωL = minpoly ℚ ω :=
    (minpoly.algHom_eq L.val L.val.injective ωL).symm
  have hintL : IsIntegral ℚ ωL := Algebra.IsIntegral.isIntegral ωL
  let b := Module.finBasis ℚ L
  let M := Algebra.leftMulMatrix b ωL
  have hchar : M.charpoly = minpoly ℚ ω := by
    rw [← hminL]
    exact Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hintL) M.charpoly_monic
      (minpoly.dvd ℚ ωL (Algebra.aeval_charpoly_leftMulMatrix b ωL))
      (by rw [charpoly_natDegree_eq_dim, Fintype.card_fin, hfin, hminL, hndeg])
  have hne : Nonempty (Fin (Module.finrank ℚ L)) := ⟨⟨0, hfin ▸ hn⟩⟩
  rw [Algebra.trace_eq_matrix_trace b ωL]
  change M.trace = -(minpoly ℚ ω).coeff (n - 1)
  rw [Matrix.trace_eq_neg_charpoly_coeff M, hchar, Fintype.card_fin, hfin]

/-- Recover `VecEquiv v₁ v₂` from `Submodule.map (glZLinearEquiv X) (ℝ ∙ v₁) = ℝ ∙ v₂` when
`v₁ 0 = 1`. -/
theorem vecEquiv_of_map_span_eq {m : ℕ} {v₁ v₂ : Fin (m + 1) → ℝ} (hv₁ : v₁ 0 = 1)
    (X : Matrix.GeneralLinearGroup (Fin (m + 1)) ℤ)
    (hmap : Submodule.map (glZLinearEquiv X).toLinearMap (ℝ ∙ v₁) = ℝ ∙ v₂) :
    VecEquiv v₁ v₂ := by
  rw [vecEquiv_def]
  have hmem : glZLinearEquiv X v₁ ∈ ℝ ∙ v₂ := by
    rw [← hmap]; exact ⟨v₁, Submodule.mem_span_singleton_self v₁, rfl⟩
  rcases Submodule.mem_span_singleton.mp hmem with ⟨μ, hμ⟩
  refine ⟨X, μ, fun h0 ↦ ?_, hμ.symm⟩
  have hv₁0 : v₁ ≠ 0 := fun h ↦ one_ne_zero (hv₁.symm.trans (congrFun h 0))
  exact hv₁0 ((glZLinearEquiv X).injective (by rw [← hμ, h0, zero_smul, map_zero]))

/-- Map a spanned line `ℝ ∙ v₁` onto `ℝ ∙ v₂` using `glZLinearEquiv X v₁ = μ • v₂` (`μ ≠ 0`). -/
theorem map_span_eq_of_vecEquiv {m : ℕ} {v₁ v₂ : Fin (m + 1) → ℝ}
    {X : Matrix.GeneralLinearGroup (Fin (m + 1)) ℤ} {μ : ℝ} (hμ : μ ≠ 0)
    (hX : glZLinearEquiv X v₁ = μ • v₂) :
    Submodule.map (glZLinearEquiv X).toLinearMap (ℝ ∙ v₁) = ℝ ∙ v₂ := by
  rw [Submodule.map_span, Set.image_singleton]
  change ℝ ∙ glZLinearEquiv X v₁ = ℝ ∙ v₂
  rw [hX, Submodule.span_singleton_smul_eq (IsUnit.mk0 μ hμ)]

/-! ### Two-dimensional palindromic symmetries: three-cycle action and normal forms (`n = 3`) -/

/-- Canonical three-cycle `(0 1 2)` on `Fin 3`. -/
def permThreeCycle : Equiv.Perm (Fin 3) :=
  Equiv.swap 0 1 * Equiv.swap 1 2

@[simp]
theorem permThreeCycle_zero : permThreeCycle 0 = 1 := by decide

@[simp]
theorem permThreeCycle_one : permThreeCycle 1 = 2 := by decide

@[simp]
theorem permThreeCycle_two : permThreeCycle 2 = 0 := by decide

private lemma permThreeCycle_isCycle : permThreeCycle.IsCycle := by
  refine ⟨0, by decide, fun y _ ↦ ?_⟩
  fin_cases y
  · exact ⟨0, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨2, by decide⟩

private lemma permThreeCycle_support_card : permThreeCycle.support.card = 3 := by decide

private lemma permThreeCycle_inv_ne : permThreeCycle⁻¹ ≠ permThreeCycle := by decide

private lemma isProperSymmetry_ne_one_and_neg_one {d : ℕ}
    {l : Fin (d + 1) → Submodule ℝ (Fin (d + 1) → ℝ)} (hl : IsAlgebraicCF l)
    {G : GLZ (d + 1)} (_hGs : G ∈ symZ l) (hne : symPerm l G ≠ 1) :
    G ≠ 1 ∧ G.1 ≠ -1 := by
  have hirr := hl.isIrrationalFrame
  have hlf : IsLineFrame l := (isIrrationalFrame_iff.mp hirr).1
  refine ⟨fun h1 ↦ hne ?_, fun hm1 ↦ hne ?_⟩
  · subst h1
    exact symPerm_one hlf
  · refine symPerm_eq_of_map_eq hlf (σ := 1) fun i ↦ ?_
    have hmap : Submodule.map (glZLinearEquiv G).toLinearMap (l i) = l i := by
      ext x
      have hx : ∀ y, glZLinearEquiv G y = -y := fun y ↦ by
        ext r; simp [glZLinearEquiv_apply, hm1, Matrix.mulVec, dotProduct, Matrix.one_apply]
      simp only [Submodule.mem_map]
      exact ⟨fun ⟨y, hy, hyx⟩ ↦ by
          change glZLinearEquiv G y = x at hyx
          rw [← hyx, hx y]; exact (l i).neg_mem hy,
        fun h ↦ ⟨-x, (l i).neg_mem h, by
          change glZLinearEquiv G (-x) = x
          rw [hx (-x), neg_neg]⟩⟩
    exact hmap

/-- Any palindromic symmetry of a `2`-dimensional algebraic continued fraction acts without fixed
points on `Fin 3`. -/
theorem symPerm_ne_self_of_palindromic_dim2
    {l : Fin 3 → Submodule ℝ (Fin 3 → ℝ)} (hl : IsAlgebraicCF l)
    {G : Matrix.GeneralLinearGroup (Fin 3) ℤ} (hpal : IsPalindromicSymmetry l G) (c : Fin 3) :
    symPerm l G c ≠ c := by
  intro hfix
  rcases isPalindromicSymmetry_iff.mp hpal with ⟨hGs, hne1⟩
  let σ := symPerm l G
  have hfin3 : ∀ x y z : Fin 3, x ≠ y → z ≠ x → z ≠ y →
      ∀ w : Fin 3, w ≠ x → w ≠ y → w = z := by decide
  have hother : ∀ m : Fin 3, m ≠ c → σ m ≠ m := fun m hm hfixm ↦ by
    apply hne1
    refine Equiv.Perm.ext fun k ↦ ?_
    by_cases hkc : k = c
    · subst hkc; exact hfix
    · by_cases hkm : k = m
      · subst hkm; exact hfixm
      · have hsc : σ k ≠ c := fun h ↦ hkc (σ.injective (h.trans hfix.symm))
        have hsm : σ k ≠ m := fun h ↦ hkm (σ.injective (h.trans hfixm.symm))
        exact hfin3 c m k hm.symm hkc hkm (σ k) hsc hsm
  have hirr := hl.isIrrationalFrame
  have hlf : IsLineFrame l := (isIrrationalFrame_iff.mp hirr).1
  obtain ⟨b, hb⟩ := hlf.exists_basis
  have hGc_mem : glZLinearEquiv G (b c) ∈ ℝ ∙ b c := by
    have hmap := map_line_eq_symPerm hirr hGs c
    rw [hfix, hb c] at hmap
    rw [← hmap]; exact ⟨b c, Submodule.mem_span_singleton_self _, rfl⟩
  rcases Submodule.mem_span_singleton.mp hGc_mem with ⟨lam, hlam⟩
  have hlam' : glZLinearEquiv G (b c) = lam • b c := hlam.symm
  obtain ⟨hG1, hGm1⟩ := isProperSymmetry_ne_one_and_neg_one hl hGs hne1
  have hlam_irr : lam ∉ Set.range (Rat.cast : ℚ → ℝ) :=
    not_mem_range_ratCast_of_symZ_eigenvector_at hl hGs hG1 hGm1 (b.ne_zero c)
      (hb c ▸ Submodule.mem_span_singleton_self _) hlam'
  let B : Matrix (Fin 3) (Fin 3) ℝ := of fun r i ↦ b i r
  let Cmat : Matrix (Fin 3) (Fin 3) ℝ := of fun i s ↦ b.repr (Pi.single s 1) i
  have hBC : B * Cmat = 1 := by
    ext r s; rw [Matrix.mul_apply, Matrix.one_apply]
    simpa [B, Cmat, Pi.single_apply, mul_comm, eq_comm] using
      congrFun (b.sum_repr (Pi.single s (1 : ℝ))) r
  let GR : Matrix (Fin 3) (Fin 3) ℝ := G.1.map (Int.cast : ℤ → ℝ)
  have hentry : ∀ i : Fin 3, (Cmat * GR * B) i i = b.repr (glZLinearEquiv G (b i)) i := by
    intro i
    let φi : (Fin 3 → ℝ) →ₗ[ℝ] ℝ := (Finsupp.lapply i).comp b.repr.toLinearMap
    have hlin : ∑ s : Fin 3, b.repr (Pi.single s 1) i * (glZLinearEquiv G (b i) s) =
        b.repr (glZLinearEquiv G (b i)) i := by
      have hdecomp : glZLinearEquiv G (b i) =
          ∑ s : Fin 3, (glZLinearEquiv G (b i) s) • Pi.single s (1 : ℝ) := by
        ext r; simp [Finset.sum_apply, Pi.single_apply]
      have hmap := congrArg φi hdecomp
      rw [map_sum] at hmap
      refine (Finset.sum_congr rfl fun s _ ↦ ?_).trans hmap.symm
      simp [φi, mul_comm]
    have hmul : (Cmat * GR * B) i i =
        ∑ s : Fin 3, b.repr (Pi.single s 1) i * (glZLinearEquiv G (b i) s) := by
      simp only [Matrix.mul_apply, Cmat, GR, B, of_apply, glZLinearEquiv_apply, mulVec,
        dotProduct, map_apply]
      simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    exact hmul.trans hlin
  have hdiag : ∀ i : Fin 3, (Cmat * GR * B) i i = if i = c then lam else 0 := fun i ↦ by
    rw [hentry i]
    by_cases hic : i = c
    · subst hic
      simp only [↓reduceIte, hlam', map_smul, b.repr_self, Finsupp.smul_apply,
        Finsupp.single_apply, smul_eq_mul, mul_one]
    · simp only [hic, ↓reduceIte]
      have hmap := map_line_eq_symPerm hirr hGs i
      have hmem : glZLinearEquiv G (b i) ∈ ℝ ∙ b (symPerm l G i) := by
        rw [← hb (symPerm l G i), ← hmap]
        exact ⟨b i, hb i ▸ Submodule.mem_span_singleton_self _, rfl⟩
      rcases Submodule.mem_span_singleton.mp hmem with ⟨μ, hμ⟩
      rw [← hμ, map_smul, b.repr_self, Finsupp.smul_apply, Finsupp.single_apply,
        ite_eq_right_iff.mpr fun h ↦ absurd h (hother i hic), smul_zero]
  have htr : GR.trace = lam := by
    calc GR.trace = (GR * (B * Cmat)).trace := by rw [hBC, Matrix.mul_one]
      _ = (Cmat * GR * B).trace := by
          rw [← Matrix.mul_assoc, Matrix.trace_mul_comm (GR * B) Cmat, ← Matrix.mul_assoc]
      _ = ∑ i : Fin 3, (if i = c then lam else 0) := by
          simp [Matrix.trace, Matrix.diag_apply, hdiag]
      _ = lam := by simp
  have hrat : lam ∈ Set.range (Rat.cast : ℚ → ℝ) := by
    refine ⟨(G.1.trace : ℤ), ?_⟩
    rw [Rat.cast_intCast, ← htr]
    simp [GR, Matrix.trace, Matrix.diag_apply]
  exact hlam_irr hrat

/-- Any fixed-point-free permutation of `Fin 3` is `permThreeCycle` or `permThreeCycle⁻¹`. -/
theorem fixed_point_free_perm_fin3 {σ : Equiv.Perm (Fin 3)} (h : ∀ c : Fin 3, σ c ≠ c) :
    σ = permThreeCycle ∨ σ = permThreeCycle⁻¹ := by
  have h012 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := fun x ↦ by fin_cases x <;> simp
  have hσ0 : σ 0 = 1 ∨ σ 0 = 2 := by
    rcases h012 (σ 0) with h0 | h1 | h2
    · exact absurd h0 (h 0)
    · exact Or.inl h1
    · exact Or.inr h2
  rcases hσ0 with h01 | h02
  · left; apply Equiv.Perm.ext; intro i
    have h12 : σ 1 = 2 := by
      rcases h012 (σ 1) with ha | hb | hc
      · exfalso
        have h21 : σ 2 = 1 := by
          rcases h012 (σ 2) with x0 | x1 | x2
          · exact absurd (σ.injective (x0.trans ha.symm)) (by decide)
          · exact x1
          · exact absurd x2 (h 2)
        exact absurd (σ.injective (h21.trans h01.symm)) (by decide)
      · exact absurd hb (h 1)
      · exact hc
    have h20 : σ 2 = 0 := by
      rcases h012 (σ 2) with ha | hb | hc
      · exact ha
      · exact absurd (σ.injective (hb.trans h01.symm)) (by decide)
      · exact absurd (σ.injective (hc.trans h12.symm)) (by decide)
    fin_cases i <;> [exact h01; exact h12; exact h20]
  · right; apply Equiv.Perm.ext; intro i
    have h10 : σ 1 = 0 := by
      rcases h012 (σ 1) with ha | hb | hc
      · exact ha
      · exact absurd hb (h 1)
      · exact absurd (σ.injective (hc.trans h02.symm)) (by decide)
    have h21 : σ 2 = 1 := by
      rcases h012 (σ 2) with ha | hb | hc
      · exact absurd (σ.injective (ha.trans h10.symm)) (by decide)
      · exact hb
      · exact absurd hc (h 2)
    fin_cases i
    · exact h02.trans (by decide : (2 : Fin 3) = permThreeCycle⁻¹ 0)
    · exact h10.trans (by decide : (0 : Fin 3) = permThreeCycle⁻¹ 1)
    · exact h21.trans (by decide : (1 : Fin 3) = permThreeCycle⁻¹ 2)

/-- For two-dimensional algebraic continued fractions (`n = 3`), every proper symmetry acts as a
three-cycle on `Fin 3`, so proper symmetries and proper cyclic symmetries coincide. -/
theorem isProperSymmetry_iff_isProperCyclicSymmetry_dim2
    {l : Fin 3 → Submodule ℝ (Fin 3 → ℝ)} (hl : IsAlgebraicCF l)
    {G : Matrix.GeneralLinearGroup (Fin 3) ℤ} :
    IsProperSymmetry l G ↔ IsProperCyclicSymmetry l G := by
  rw [isProperCyclicSymmetry_iff]
  refine ⟨fun hG ↦ ⟨hG, ?_⟩, fun h ↦ h.1⟩
  have hpal : IsPalindromicSymmetry l G := ((isProperSymmetry_def l G).mp hG).1
  have hGs : G ∈ symZ l := (isPalindromicSymmetry_iff.mp hpal).1
  rw [isCyclicSymmetry_iff]
  refine ⟨hGs, ?_⟩
  rcases fixed_point_free_perm_fin3 (symPerm_ne_self_of_palindromic_dim2 hl hpal) with h | h
  · rw [h]; exact ⟨permThreeCycle_isCycle, permThreeCycle_support_card⟩
  · rw [h]; exact ⟨permThreeCycle_isCycle.inv, by rw [Equiv.Perm.support_inv]; exact
      permThreeCycle_support_card⟩

/-- Every proper symmetry `G` of a `2`-dimensional algebraic continued fraction has rational
characteristic polynomial `X^3 - 1`. -/
theorem charpoly_eq_X_pow_three_sub_one_of_proper_dim2
    {l : Fin 3 → Submodule ℝ (Fin 3 → ℝ)} (hl : IsAlgebraicCF l)
    {G : Matrix.GeneralLinearGroup (Fin 3) ℤ} (hG : IsProperSymmetry l G) :
    (G.1.map (Int.castRingHom ℚ)).charpoly = Polynomial.X ^ 3 - 1 := by
  have hpal : IsPalindromicSymmetry l G := ((isProperSymmetry_def l G).mp hG).1
  have hGs : G ∈ symZ l := (isPalindromicSymmetry_iff.mp hpal).1
  let π : Equiv.Perm (Fin 3) :=
    if symPerm l G = permThreeCycle then 1 else Equiv.swap 1 2
  have hπ : symPerm (l ∘ π) G = permThreeCycle := by
    rw [symPerm_comp_perm hl.isIrrationalFrame hGs π]
    rcases fixed_point_free_perm_fin3 (symPerm_ne_self_of_palindromic_dim2 hl hpal) with h | h
    · simp only [π, h, ↓reduceIte, inv_one, one_mul, mul_one]
    · have hπ_eq : π = Equiv.swap 1 2 := by
        dsimp only [π]
        split_ifs with heq
        · exact absurd (h.symm.trans heq) permThreeCycle_inv_ne
        · rfl
      rw [hπ_eq, h]; decide
  let l' : Fin 3 → Submodule ℝ (Fin 3 → ℝ) := l ∘ π
  have hl' : IsAlgebraicCF l' := hl.comp_perm π
  have hGs' : G ∈ symZ l' := (mem_symZ_comp_perm_iff π G).mpr hGs
  have hirr' := hl'.isIrrationalFrame
  have hlf' : IsLineFrame l' := (isIrrationalFrame_iff.mp hirr').1
  obtain ⟨b, hb⟩ := hlf'.exists_basis
  have hstep : ∀ i : Fin 3, ∃ μ : ℝ, glZLinearEquiv G (b i) = μ • b (permThreeCycle i) :=
      fun i ↦ by
    have hmap := map_line_eq_symPerm hirr' hGs' i
    rw [hπ, hb (permThreeCycle i)] at hmap
    have hmem : glZLinearEquiv G (b i) ∈ ℝ ∙ b (permThreeCycle i) := by
      rw [← hmap]; exact ⟨b i, hb i ▸ Submodule.mem_span_singleton_self _, rfl⟩
    rcases Submodule.mem_span_singleton.mp hmem with ⟨μ, hμ⟩
    exact ⟨μ, hμ.symm⟩
  obtain ⟨μ₀, hμ₀⟩ := hstep 0
  obtain ⟨μ₁, hμ₁⟩ := hstep 1
  obtain ⟨μ₂, hμ₂⟩ := hstep 2
  simp only [permThreeCycle_zero, permThreeCycle_one, permThreeCycle_two] at hμ₀ hμ₁ hμ₂
  let B : Matrix (Fin 3) (Fin 3) ℝ := of fun r c ↦ b c r
  let Cmat : Matrix (Fin 3) (Fin 3) ℝ := of fun r c ↦ b.repr (Pi.single c 1) r
  have hBC : B * Cmat = 1 := by
    ext r c; rw [Matrix.mul_apply, Matrix.one_apply]
    simpa [B, Cmat, Pi.single_apply, mul_comm, eq_comm] using
      congrFun (b.sum_repr (Pi.single c (1 : ℝ))) r
  have hCB : Cmat * B = 1 := mul_eq_one_comm.mp hBC
  let GR : Matrix (Fin 3) (Fin 3) ℝ := G.1.map (Int.castRingHom ℝ)
  let M : Matrix (Fin 3) (Fin 3) ℝ := of ![![0, 0, μ₂], ![μ₀, 0, 0], ![0, μ₁, 0]]
  have hcol_GR : ∀ c : Fin 3, GR *ᵥ (b c) = glZLinearEquiv G (b c) := fun c ↦ by
    ext r; simp [GR, glZLinearEquiv_apply, mulVec, dotProduct]
  have hCGB : Cmat * GR * B = M := by
    have hrepr : ∀ (i : Fin 3) (v : Fin 3 → ℝ),
        (∑ s : Fin 3, Cmat i s * v s) = b.repr v i := fun i v ↦ by
      let φi : (Fin 3 → ℝ) →ₗ[ℝ] ℝ := (Finsupp.lapply i).comp b.repr.toLinearMap
      have hdecomp : v = ∑ s : Fin 3, v s • Pi.single s (1 : ℝ) := by
        ext r; simp [Finset.sum_apply, Pi.single_apply]
      have hmap := congrArg φi hdecomp
      rw [map_sum] at hmap
      refine (Finset.sum_congr rfl fun s _ ↦ ?_).trans hmap.symm
      simp [φi, Cmat, mul_comm]
    ext i c
    have hmul : (Cmat * GR * B) i c = ∑ s : Fin 3, Cmat i s * (GR *ᵥ b c) s := by
      simp only [Matrix.mul_apply, Cmat, B, of_apply, mulVec, dotProduct]
      simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    rw [hmul, hrepr i (GR *ᵥ b c), hcol_GR c]
    fin_cases c
    · change b.repr (glZLinearEquiv G (b 0)) i = M i 0
      rw [hμ₀, map_smul, b.repr_self, Finsupp.smul_apply, Finsupp.single_apply]
      fin_cases i <;> simp [M]
    · change b.repr (glZLinearEquiv G (b 1)) i = M i 1
      rw [hμ₁, map_smul, b.repr_self, Finsupp.smul_apply, Finsupp.single_apply]
      fin_cases i <;> simp [M]
    · change b.repr (glZLinearEquiv G (b 2)) i = M i 2
      rw [hμ₂, map_smul, b.repr_self, Finsupp.smul_apply, Finsupp.single_apply]
      fin_cases i <;> simp [M]
  have hC_det : Cmat.det ≠ 0 := by
    intro h0
    have h1 := congrArg Matrix.det hCB
    rw [det_mul, det_one, h0, zero_mul] at h1
    exact zero_ne_one h1
  have hC_mul : Cmat * GR = M * Cmat := by
    calc Cmat * GR = Cmat * GR * (B * Cmat) := by rw [hBC, Matrix.mul_one]
      _ = (Cmat * GR * B) * Cmat := by simp only [Matrix.mul_assoc]
      _ = M * Cmat := by rw [hCGB]
  have hchar_eq : GR.charpoly = M.charpoly :=
    (Matrix.charpoly_eq_of_mul_eq_mul hC_det hC_mul.symm).symm
  have hM_char : M.charpoly = Polynomial.X ^ 3 - Polynomial.C (μ₀ * μ₁ * μ₂) := by
    rw [Matrix.charpoly, Matrix.charmatrix, Matrix.det_fin_three]
    simp [M]; ring
  have hdet0Q : (G.1.map (Int.castRingHom ℚ) - 1).det = 0 :=
    (isProperSymmetry_iff_det_sub_one_eq_zero hl hpal).mp hG
  have hdet0R : (GR - 1).det = 0 := by
    have hm : (G.1.map (Int.castRingHom ℚ) - 1).map (algebraMap ℚ ℝ) = GR - 1 := by
      ext r c; by_cases hrc : r = c <;> simp [GR, Matrix.sub_apply, hrc]
    have h0 := congrArg (algebraMap ℚ ℝ) hdet0Q
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hm, map_zero] at h0
    exact h0
  have hev1 : GR.charpoly.eval 1 = 0 := by
    rw [Matrix.eval_charpoly, show Matrix.scalar (Fin 3) (1 : ℝ) = (1 : Matrix (Fin 3) (Fin 3) ℝ)
      by ext r c; simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]]
    have hneg : (1 : Matrix (Fin 3) (Fin 3) ℝ) - GR = (-1 : ℝ) • (GR - 1) := by
      ext r c; simp
    rw [hneg, det_smul, Fintype.card_fin, hdet0R, mul_zero]
  rw [hchar_eq, hM_char, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C, one_pow, sub_eq_zero] at hev1
  have hGR_char : GR.charpoly = Polynomial.X ^ 3 - 1 := by
    rw [hchar_eq, hM_char, ← hev1, map_one]
  apply Polynomial.map_injective (algebraMap ℚ ℝ) (algebraMap ℚ ℝ).injective
  have hmap_char : ((G.1.map (Int.castRingHom ℚ)).charpoly).map (algebraMap ℚ ℝ) = GR.charpoly := by
    rw [← Matrix.charpoly_map, Matrix.map_map]; rfl
  rw [hmap_char, hGR_char]; simp

private def rot3Mat : Matrix (Fin 2) (Fin 2) ℤ := of ![![0, 1], ![-1, -1]]

private def stepGL2Dim2 (k : ℤ) : GLZ 2 :=
  ⟨of ![![0, 1], ![1, k]], of ![![-k, 1], ![1, 0]],
   by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
   by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩

private lemma exists_gl2_conj_of_trace_neg_one_det_one :
    ∀ (m : ℕ) (B : Matrix (Fin 2) (Fin 2) ℤ),
      (B 0 1).natAbs = m → B 0 0 + B 1 1 = -1 →
      B 0 0 * B 1 1 - B 0 1 * B 1 0 = 1 →
      ∃ U : GLZ 2, (U⁻¹).1 * B * U.1 = rot3Mat := by
  intro m; induction m using Nat.strong_induction_on with | ind m ih =>
    intro B hm htr hdet
    let a := B 0 0; let b := B 0 1; let c := B 1 0; let d := B 1 1
    have hd : d = -1 - a := by linarith
    have hbc : b * c = -(a * a + a + 1) := by
      have : a * (-1 - a) - b * c = 1 := by simpa [a, b, c, d, hd] using hdet
      linarith
    have hb_ne : b ≠ 0 := fun hb0 ↦ by
      rw [hb0, zero_mul] at hbc
      nlinarith [sq_nonneg (2 * a + 1)]
    have hm_pos : 1 ≤ m := hm ▸ Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hb_ne)
    have hB_eq : B = of ![![a, b], ![c, d]] := by ext i j; fin_cases i <;> fin_cases j <;> rfl
    by_cases hm1 : m = 1
    · rcases Int.natAbs_eq_iff.mp (hm.trans hm1) with hb_pos | hb_neg
      · have hb1 : b = 1 := by simpa [b] using hb_pos
        rw [hb1, one_mul] at hbc
        refine ⟨⟨of ![![1, 0], ![-a, 1]], of ![![1, 0], ![a, 1]],
          by ext i j; fin_cases i <;> fin_cases j <;> simp,
          by ext i j; fin_cases i <;> fin_cases j <;> simp⟩, ?_⟩
        rw [hB_eq, hb1, hd, hbc]
        ext i j; fin_cases i <;> fin_cases j <;> simp [rot3Mat]; ring
      · have hbm1 : b = -1 := by simpa [b] using hb_neg
        rw [hbm1, neg_one_mul] at hbc
        have hc_eq : c = a * a + a + 1 := by linarith
        refine ⟨⟨of ![![1, 0], ![a, -1]], of ![![1, 0], ![a, -1]],
          by ext i j; fin_cases i <;> fin_cases j <;> simp,
          by ext i j; fin_cases i <;> fin_cases j <;> simp⟩, ?_⟩
        rw [hB_eq, hbm1, hd, hc_eq]
        ext i j; fin_cases i <;> fin_cases j <;> simp [rot3Mat]; ring
    · have hb_sq4 : 4 ≤ b * b := by
        have h1 : (2 : ℤ) ≤ |b| := by
          rw [← Int.natCast_natAbs]; exact_mod_cast (by omega : 2 ≤ b.natAbs)
        nlinarith [sq_abs b]
      have hk_ex : ∃ k : ℤ, (2 * (a + b * k) + 1) * (2 * (a + b * k) + 1) ≤ b * b := by
        have habs_pos : 0 < |b| := abs_pos.mpr hb_ne
        let u : ℤ := 2 * a + 1
        have h2b_pos : 0 < 2 * |b| := by omega
        let q := u / (2 * |b|); let r := u % (2 * |b|)
        have hu_eq : 2 * |b| * q + r = u := Int.mul_ediv_add_emod u (2 * |b|)
        have hr0 : 0 ≤ r := Int.emod_nonneg u (ne_of_gt h2b_pos)
        have hr_lt : r < 2 * |b| := Int.emod_lt_of_pos u h2b_pos
        let q' := if r ≤ |b| then q else q + 1
        have hlin : -|b| ≤ u - 2 * |b| * q' ∧ u - 2 * |b| * q' ≤ |b| := by
          dsimp only [q']
          split_ifs with hr
          · exact ⟨by linarith [hu_eq, hr0], by linarith [hu_eq]⟩
          · rw [mul_add, mul_one]
            exact ⟨by linarith [hu_eq, hr_lt], by linarith [hu_eq]⟩
        have hsq : (u - 2 * |b| * q') * (u - 2 * |b| * q') ≤ b * b := by
          nlinarith [sq_abs b]
        rcases abs_choice b with hb_eq | hb_eq
        · refine ⟨-q', ?_⟩
          have hlin_eq : 2 * (a + b * (-q')) + 1 = u - 2 * |b| * q' := by
            dsimp only [u]; rw [hb_eq]; ring
          rwa [hlin_eq]
        · refine ⟨q', ?_⟩
          have hlin_eq : 2 * (a + b * q') + 1 = u - 2 * |b| * q' := by
            dsimp only [u]; rw [hb_eq]; ring
          rwa [hlin_eq]
      obtain ⟨k, hk⟩ := hk_ex
      let W := stepGL2Dim2 k
      let B' := (W⁻¹).1 * B * W.1
      have hB'_tr : B' 0 0 + B' 1 1 = -1 := by
        have ht :=
          (trace_glZ_conj W⁻¹ B).trans (by simpa [Matrix.trace, Fin.sum_univ_two] using htr)
        simpa [B', Matrix.trace, Fin.sum_univ_two] using ht
      have hB'_det : B' 0 0 * B' 1 1 - B' 0 1 * B' 1 0 = 1 := by
        have hW_det : W.1.det * (W⁻¹).1.det = 1 := by
          rw [← det_mul, show W.1 * (W⁻¹).1 = 1 from Units.mul_inv W, det_one]
        have hdetB' : B'.det = B.det := by
          rw [show B' = (W⁻¹).1 * B * W.1 from rfl, det_mul, det_mul]
          calc (W⁻¹).1.det * B.det * W.1.det = B.det * (W.1.det * (W⁻¹).1.det) := by ring
            _ = B.det := by rw [hW_det, mul_one]
        rw [Matrix.det_fin_two, Matrix.det_fin_two] at hdetB'
        exact hdetB'.trans hdet
      have hB'_10 : B' 1 0 = b := by simp [B', W, stepGL2Dim2, hB_eq]
      have hB'_11 : B' 1 1 = a + b * k := by simp [B', W, stepGL2Dim2, hB_eq]
      have hB'_00 : B' 0 0 = -1 - (a + b * k) := by linarith [hB'_tr, hB'_11]
      have hrel : 4 * (-b * B' 0 1) = (2 * (a + b * k) + 1) * (2 * (a + b * k) + 1) + 3 := by
        have h1 : (-1 - (a + b * k)) * (a + b * k) - B' 0 1 * b = 1 := by
          simpa [hB'_00, hB'_10, hB'_11] using hB'_det
        linarith
      have hlt_sq : B' 0 1 * B' 0 1 < b * b := by
        have hpos : 0 ≤ (2 * (a + b * k) + 1) * (2 * (a + b * k) + 1) := mul_self_nonneg _
        have hsq1 : (4 * (-b * B' 0 1)) * (4 * (-b * B' 0 1)) =
            16 * (b * b) * (B' 0 1 * B' 0 1) := by ring
        have hbound : 4 * (-b * B' 0 1) < 4 * (b * b) := by linarith
        nlinarith
      have hlt_nat : (B' 0 1).natAbs < m := by
        rw [← hm]
        have hnat_sq : (B' 0 1).natAbs * (B' 0 1).natAbs < b.natAbs * b.natAbs := by
          exact_mod_cast (by simpa [Int.natAbs_mul_self] using hlt_sq :
            ((B' 0 1).natAbs : ℤ) * (B' 0 1).natAbs < (b.natAbs : ℤ) * b.natAbs)
        nlinarith
      obtain ⟨U', hU'⟩ := ih (B' 0 1).natAbs hlt_nat B' rfl hB'_tr hB'_det
      refine ⟨W * U', ?_⟩
      rw [_root_.mul_inv_rev, Units.val_mul, Units.val_mul, ← hU']
      simp only [B', Matrix.mul_assoc]

/-- The two model `GL_3(ℤ)` order-3 operators with characteristic polynomial `X^3 - 1`, sending
`(1, a, b) ↦ (1, b, r - a - b)` for `r ∈ {0, 1}`. -/
def modelSymDim2 (r : ℤ) : Matrix.GeneralLinearGroup (Fin 3) ℤ :=
  ⟨of ![![1, 0, 0], ![0, 0, 1], ![r, -1, -1]],
   of ![![1, 0, 0], ![r, -1, -1], ![0, 1, 0]],
   by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three],
   by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]⟩

@[simp]
theorem modelSymDim2_val (r : ℤ) :
    (modelSymDim2 r).1 = of ![![1, 0, 0], ![0, 0, 1], ![r, -1, -1]] := by rfl

private def unip3 (s₀ s₁ : ℤ) : GLZ 3 :=
  ⟨of ![![1, 0, 0], ![-s₀, 1, 0], ![-s₁, 0, 1]],
   of ![![1, 0, 0], ![s₀, 1, 0], ![s₁, 0, 1]],
   by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three],
   by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]⟩

private lemma unip3_conj_mul (x y s₀ s₁ : ℤ) :
    (unip3 s₀ s₁).1 * of ![![1, 0, 0], ![x, 0, 1], ![y, -1, -1]] * ((unip3 s₀ s₁)⁻¹).1 =
      of ![![1, 0, 0], ![x - s₀ + s₁, 0, 1], ![y - s₀ - 2 * s₁, -1, -1]] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [unip3, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

private lemma sign_diag_conj_mul (y : ℤ) :
    (⟨of ![![-1, 0, 0], ![0, 1, 0], ![0, 0, 1]], of ![![-1, 0, 0], ![0, 1, 0], ![0, 0, 1]],
      by decide, by decide⟩ : GLZ 3).1 * of ![![1, 0, 0], ![0, 0, 1], ![y, -1, -1]] *
      (⟨of ![![-1, 0, 0], ![0, 1, 0], ![0, 0, 1]], of ![![-1, 0, 0], ![0, 1, 0], ![0, 0, 1]],
        by decide, by decide⟩ : GLZ 3).1 =
      of ![![1, 0, 0], ![0, 0, 1], ![-y, -1, -1]] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three]

/-- Every `G ∈ GL_3(ℤ)` with rational characteristic polynomial `X^3 - 1` is `GL_3(ℤ)`-conjugate to
`modelSymDim2 r` for `r = 0` or `r = 1`. -/
theorem exists_glZ_conj_modelSymDim2 {G : Matrix.GeneralLinearGroup (Fin 3) ℤ}
    (hchar : (G.1.map (Int.castRingHom ℚ)).charpoly = Polynomial.X ^ 3 - 1) :
    ∃ (X : Matrix.GeneralLinearGroup (Fin 3) ℤ) (r : ℤ),
      (r = 0 ∨ r = 1) ∧ (X * G * X⁻¹).1 = (modelSymDim2 r).1 := by
  have hdet0 : (G.1.map (Int.castRingHom ℚ) - 1).det = 0 := by
    have hev : ((G.1.map (Int.castRingHom ℚ)).charpoly).eval 1 = 0 := by rw [hchar]; simp
    rw [Matrix.eval_charpoly, show Matrix.scalar (Fin 3) (1 : ℚ) =
      (1 : Matrix (Fin 3) (Fin 3) ℚ) by
      ext r c; simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]] at hev
    have hneg : (1 : Matrix (Fin 3) (Fin 3) ℚ) - G.1.map (Int.castRingHom ℚ) =
        (-1 : ℚ) • (G.1.map (Int.castRingHom ℚ) - 1) := by ext r c; simp
    rw [hneg, det_smul, Fintype.card_fin] at hev
    linarith
  obtain ⟨Q₁, hQ₁⟩ := exists_glZ_row_zero_one hdet0
  let M₁ : Matrix (Fin 3) (Fin 3) ℤ := Q₁.1 * G.1 * (Q₁⁻¹).1
  have hM₁_row0 : M₁ 0 0 = 1 ∧ M₁ 0 1 = 0 ∧ M₁ 0 2 = 0 :=
    ⟨by simpa [M₁] using hQ₁ 0, by simpa [M₁] using hQ₁ 1, by simpa [M₁] using hQ₁ 2⟩
  have hM₁_char : M₁.charpoly = Polynomial.X ^ 3 - 1 := by
    apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    have hconj : ((Q₁ * G * Q₁⁻¹).1.map (Int.castRingHom ℚ)).charpoly =
        (G.1.map (Int.castRingHom ℚ)).charpoly := by
      have hdetQ : (Q₁.1.map (Int.castRingHom ℚ)).det ≠ 0 := by
        have hu : (Q₁.1.map (Int.castRingHom ℚ) * (Q₁⁻¹).1.map (Int.castRingHom ℚ)).det = 1 := by
          rw [← Matrix.map_mul, show Q₁.1 * (Q₁⁻¹).1 = 1 from Units.mul_inv Q₁,
            Matrix.map_one (Int.castRingHom ℚ) (map_zero _) (map_one _), det_one]
        rw [det_mul] at hu
        exact left_ne_zero_of_mul_eq_one hu
      have hmul : (Q₁ * G * Q₁⁻¹).1.map (Int.castRingHom ℚ) * Q₁.1.map (Int.castRingHom ℚ) =
          Q₁.1.map (Int.castRingHom ℚ) * G.1.map (Int.castRingHom ℚ) := by
        rw [← Matrix.map_mul, ← Matrix.map_mul]
        congr 1; change Q₁.1 * G.1 * (Q₁⁻¹).1 * Q₁.1 = Q₁.1 * G.1
        rw [Matrix.mul_assoc _ (Q₁⁻¹).1, gl_inv_mul Q₁, Matrix.mul_one]
      exact Matrix.charpoly_eq_of_mul_eq_mul hdetQ hmul
    rw [← Matrix.charpoly_map]
    change ((Q₁ * G * Q₁⁻¹).1.map (Int.castRingHom ℚ)).charpoly = _
    rw [hconj, hchar]; simp
  let B : Matrix (Fin 2) (Fin 2) ℤ := of fun i j ↦ M₁ i.succ j.succ
  have hM₁_fac : M₁.charpoly = (Polynomial.X - 1) * B.charpoly := by
    rw [Matrix.charpoly, Matrix.charpoly, Matrix.charmatrix, Matrix.charmatrix,
      Matrix.det_fin_three, Matrix.det_fin_two]
    simp [B, hM₁_row0.1, hM₁_row0.2.1, hM₁_row0.2.2]
    ring
  have hB_char : B.charpoly = Polynomial.X ^ 2 + Polynomial.X + 1 := by
    have hmul : (Polynomial.X - 1 : ℤ[X]) * B.charpoly =
        (Polynomial.X - 1) * (Polynomial.X ^ 2 + Polynomial.X + 1) := by
      rw [← hM₁_fac, hM₁_char]; ring
    exact mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero (1 : ℤ)) hmul
  have hB_exp : B.charpoly = Polynomial.X ^ 2 - Polynomial.C (B 0 0 + B 1 1) * Polynomial.X +
      Polynomial.C (B 0 0 * B 1 1 - B 0 1 * B 1 0) := by
    rw [Matrix.charpoly, Matrix.charmatrix, Matrix.det_fin_two]
    simp [map_add, map_sub, map_mul]
    ring
  have hB_det : B 0 0 * B 1 1 - B 0 1 * B 1 0 = 1 := by
    have h0 := congrArg (fun p : ℤ[X] ↦ p.eval 0) (hB_exp.symm.trans hB_char)
    simpa using h0
  have hB_tr : B 0 0 + B 1 1 = -1 := by
    have h1 := congrArg (fun p : ℤ[X] ↦ p.eval 1) (hB_exp.symm.trans hB_char)
    simp at h1; linarith
  obtain ⟨U, hU⟩ := exists_gl2_conj_of_trace_neg_one_det_one (B 0 1).natAbs B rfl hB_tr hB_det
  let blk : GLZ 2 → GLZ 3 := fun V ↦
    ⟨of fun j k ↦ if hj : j = 0 then (if k = 0 then 1 else 0) else
        if hk : k = 0 then 0 else V.1 (j.pred hj) (k.pred hk),
     of fun j k ↦ if hj : j = 0 then (if k = 0 then 1 else 0) else
        if hk : k = 0 then 0 else (V⁻¹).1 (j.pred hj) (k.pred hk),
     by
       have hVV := Units.mul_inv V
       ext j k; fin_cases j <;> fin_cases k <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
       · simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hVV 0) 0
       · simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hVV 0) 1
       · simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hVV 1) 0
       · simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hVV 1) 1,
     by
       have hVV := Units.inv_mul V
       ext j k; fin_cases j <;> fin_cases k <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
       · simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hVV 0) 0
       · simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hVV 0) 1
       · simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hVV 1) 0
       · simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hVV 1) 1⟩
  let Q₂ : GLZ 3 := blk U⁻¹
  let M₂ : Matrix (Fin 3) (Fin 3) ℤ := Q₂.1 * M₁ * (Q₂⁻¹).1
  let x : ℤ := M₂ 1 0; let y : ℤ := M₂ 2 0
  have hM₂_eq : M₂ = of ![![1, 0, 0], ![x, 0, 1], ![y, -1, -1]] := by
    have hsub : ∀ r s : Fin 2, M₂ r.succ s.succ = rot3Mat r s := fun r s ↦ by
      rw [← hU]
      fin_cases r <;> fin_cases s <;>
        simp [M₂, Q₂, blk, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two, B]
    ext j k; fin_cases j <;> fin_cases k
    · simp [M₂, Q₂, blk, Matrix.mul_apply, hM₁_row0.1]
    · simp [M₂, Q₂, blk, Matrix.mul_apply, Fin.sum_univ_three, hM₁_row0.2.1, hM₁_row0.2.2]
    · simp [M₂, Q₂, blk, Matrix.mul_apply, Fin.sum_univ_three, hM₁_row0.2.1, hM₁_row0.2.2]
    · rfl
    · simpa [rot3Mat] using hsub 0 0
    · simpa [rot3Mat] using hsub 0 1
    · rfl
    · simpa [rot3Mat] using hsub 1 0
    · simpa [rot3Mat] using hsub 1 1
  let q : ℤ := (y - x) / 3; let rem : ℤ := (y - x) % 3
  have hqr : y - x = 3 * q + rem := by omega
  have hrem_cases : rem = 0 ∨ rem = 1 ∨ rem = 2 := by omega
  rcases hrem_cases with hr0 | hr1 | hr2
  · let Q₃ := unip3 (x + q) q
    refine ⟨Q₃ * Q₂ * Q₁, 0, Or.inl rfl, ?_⟩
    rw [show (Q₃ * Q₂ * Q₁ * G * (Q₃ * Q₂ * Q₁)⁻¹).1 = Q₃.1 * M₂ * (Q₃⁻¹).1 by
      simp [M₂, M₁, Matrix.mul_assoc], hM₂_eq, unip3_conj_mul]
    rw [show x - (x + q) + q = 0 by omega, show y - (x + q) - 2 * q = 0 by omega, modelSymDim2_val]
  · let Q₃ := unip3 (x + q) q
    refine ⟨Q₃ * Q₂ * Q₁, 1, Or.inr rfl, ?_⟩
    rw [show (Q₃ * Q₂ * Q₁ * G * (Q₃ * Q₂ * Q₁)⁻¹).1 = Q₃.1 * M₂ * (Q₃⁻¹).1 by
      simp [M₂, M₁, Matrix.mul_assoc], hM₂_eq, unip3_conj_mul]
    rw [show x - (x + q) + q = 0 by omega, show y - (x + q) - 2 * q = 1 by omega, modelSymDim2_val]
  · let Q₃ := unip3 (x + q + 1) (q + 1)
    let D : GLZ 3 := ⟨of ![![-1, 0, 0], ![0, 1, 0], ![0, 0, 1]],
      of ![![-1, 0, 0], ![0, 1, 0], ![0, 0, 1]], by decide, by decide⟩
    refine ⟨D * Q₃ * Q₂ * Q₁, 1, Or.inr rfl, ?_⟩
    rw [show (D * Q₃ * Q₂ * Q₁ * G * (D * Q₃ * Q₂ * Q₁)⁻¹).1 =
      D.1 * (Q₃.1 * M₂ * (Q₃⁻¹).1) * (D⁻¹).1 by simp [M₂, M₁, Matrix.mul_assoc],
      hM₂_eq, unip3_conj_mul, show x - (x + q + 1) + (q + 1) = 0 by omega,
      show y - (x + q + 1) - 2 * (q + 1) = -1 by omega]
    exact (sign_diag_conj_mul (-1)).trans (by simp [modelSymDim2_val])

end Papers.arxiv_2212_04758
