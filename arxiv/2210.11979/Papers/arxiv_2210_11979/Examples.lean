module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joey Forsman, "Root closure of ideals",
   arXiv:2210.11979, https://arxiv.org/abs/2210.11979. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_11979.ExamplesBasic

/-!
# Examples of Strict Containment in the Closure Hierarchy

Formalization of Examples `\ref{exc}` and `\ref{exd}` and the strict containment summary of
Section 4 from Joey Forsman, *Root closure of ideals* (`arXiv:2210.11979`),
building on `Papers.arxiv_2210_11979.ExamplesBasic`.

## Main declarations

* `Papers.arxiv_2210_11979.ExcRing`, `Papers.arxiv_2210_11979.excIdeal`,
  `Papers.arxiv_2210_11979.exc_t_mem_natural`,
  `Papers.arxiv_2210_11979.exc_t_notMem_boxedSharp`,
  `Papers.arxiv_2210_11979.exc_strict`: Example `\ref{exc}` (`I^{⊞} < I^♮`).
* `Papers.arxiv_2210_11979.ExdRing`, `Papers.arxiv_2210_11979.exdIdeal`,
  `Papers.arxiv_2210_11979.exd_a_mem_integralClosure`,
  `Papers.arxiv_2210_11979.exd_a_notMem_naturalClosure`,
  `Papers.arxiv_2210_11979.exd_strict`: Example `\ref{exd}` (`I^♮ < \overline{I}`).
* `Papers.arxiv_2210_11979.strict_containment_chain`: joint theorem proving that each of the
  four inclusions in `I ≤ I^# ≤ I^{⊞} ≤ I^♮ ≤ \overline{I}` can be strict.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2210.11979`):
* : `ExcPoly`, `excWeight`, `ExcRelIdeal`, `ExcRing`, `excA`, `excB`, `excC`, `excT`,
  `excIdeal`, `exc_t_mem_natural`, `exc_t_notMem_boxedSharp`, `exc_strict`.
* : `ExdPoly`, `ExdRelIdeal`, `ExdRing`, `exdA`, `exdT`, `exdIdeal`,
  `exd_a_mem_integralClosure`, `exd_a_notMem_naturalClosure`, `exd_strict`.
* : `strict_containment_chain`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_11979

section Exc

open MvPolynomial

/-- Ambient polynomial ring `𝔽₂[A, B, C, T]` for the `I^{⊞} < I^♮` separation example. -/
abbrev ExcPoly : Type := MvPolynomial (Fin 4) (ZMod 2)

/-- Degree weights `deg A = 2`, `deg B = 2`, `deg C = 1`, `deg T = 1` on `ExcPoly`. -/
def excWeight : Fin 4 → ℕ := ![2, 2, 1, 1]

/-- Definitional unfolding of `excWeight`. -/
lemma excWeight_def : excWeight = ![2, 2, 1, 1] := by rfl

/-- Defining ideal `⟨A^3 - C^6, B^3 - C^6, T^2 - A - B⟩` for `ExcRing`. -/
noncomputable def ExcRelIdeal : Ideal ExcPoly :=
  Ideal.span {X 0 ^ 3 - X 2 ^ 6, X 1 ^ 3 - X 2 ^ 6, X 3 ^ 2 - X 0 - X 1}

/-- Definitional unfolding of `ExcRelIdeal`. -/
lemma ExcRelIdeal_def :
    ExcRelIdeal =
      Ideal.span {X (0 : Fin 4) ^ 3 - X 2 ^ 6, X 1 ^ 3 - X 2 ^ 6, X 3 ^ 2 - X 0 - X 1} := by
  rfl

/-- Ambient graded quotient ring `𝔽₂[A, B, C, T] / ⟨A^3 - C^6, B^3 - C^6, T^2 - A - B⟩`. -/
abbrev ExcRing : Type := ExcPoly ⧸ ExcRelIdeal

/-- Residue class `a` of `A` in `ExcRing`. -/
noncomputable def excA : ExcRing := Ideal.Quotient.mk ExcRelIdeal (X 0)

/-- Definitional unfolding of `excA`. -/
lemma excA_def : excA = Ideal.Quotient.mk ExcRelIdeal (X 0) := by rfl

/-- Residue class `b` of `B` in `ExcRing`. -/
noncomputable def excB : ExcRing := Ideal.Quotient.mk ExcRelIdeal (X 1)

/-- Definitional unfolding of `excB`. -/
lemma excB_def : excB = Ideal.Quotient.mk ExcRelIdeal (X 1) := by rfl

/-- Residue class `c` of `C` in `ExcRing`. -/
noncomputable def excC : ExcRing := Ideal.Quotient.mk ExcRelIdeal (X 2)

/-- Definitional unfolding of `excC`. -/
lemma excC_def : excC = Ideal.Quotient.mk ExcRelIdeal (X 2) := by rfl

/-- Residue class `t` of `T` in `ExcRing`. -/
noncomputable def excT : ExcRing := Ideal.Quotient.mk ExcRelIdeal (X 3)

/-- Definitional unfolding of `excT`. -/
lemma excT_def : excT = Ideal.Quotient.mk ExcRelIdeal (X 3) := by rfl

/-- Ideal `I = ⟨c⟩ ⊆ ExcRing`. -/
noncomputable def excIdeal : Ideal ExcRing := Ideal.span {excC}

/-- Definitional unfolding of `excIdeal`. -/
lemma excIdeal_def : excIdeal = Ideal.span {excC} := by rfl

section ExcLocalGraded

private noncomputable local instance instExcPolyGraded :
    GradedAlgebra (MvPolynomial.weightedHomogeneousSubmodule (ZMod 2) excWeight) :=
  MvPolynomial.weightedGradedAlgebra (ZMod 2) excWeight

private lemma excWeight_apply (d : Fin 4 →₀ ℕ) :
    Finsupp.weight excWeight d = 2 * d 0 + 2 * d 1 + d 2 + d 3 := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Fin.sum_univ_four]
  simp only [excWeight_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    smul_eq_mul]
  ring

private lemma excRelIdeal_isHomogeneous :
    ExcRelIdeal.IsHomogeneous (MvPolynomial.weightedHomogeneousSubmodule (ZMod 2) excWeight) := by
  rw [ExcRelIdeal_def]
  refine Ideal.homogeneous_span _ _ fun g hg ↦ ?_
  have h0 : (X (0 : Fin 4) : ExcPoly).IsWeightedHomogeneous excWeight 2 :=
    isWeightedHomogeneous_X (ZMod 2) excWeight 0
  have h1 : (X (1 : Fin 4) : ExcPoly).IsWeightedHomogeneous excWeight 2 :=
    isWeightedHomogeneous_X (ZMod 2) excWeight 1
  have h2 : (X (2 : Fin 4) : ExcPoly).IsWeightedHomogeneous excWeight 1 :=
    isWeightedHomogeneous_X (ZMod 2) excWeight 2
  have h3 : (X (3 : Fin 4) : ExcPoly).IsWeightedHomogeneous excWeight 1 :=
    isWeightedHomogeneous_X (ZMod 2) excWeight 3
  rcases hg with rfl | rfl | rfl
  · have h03 : (X (0 : Fin 4) ^ 3 : ExcPoly).IsWeightedHomogeneous excWeight 6 := by
      simpa using h0.pow 3
    have h26 : (X (2 : Fin 4) ^ 6 : ExcPoly).IsWeightedHomogeneous excWeight 6 := by
      simpa using h2.pow 6
    exact ⟨6, (mem_weightedHomogeneousSubmodule _ _ _ _).mpr (h03.sub h26)⟩
  · have h13 : (X (1 : Fin 4) ^ 3 : ExcPoly).IsWeightedHomogeneous excWeight 6 := by
      simpa using h1.pow 3
    have h26 : (X (2 : Fin 4) ^ 6 : ExcPoly).IsWeightedHomogeneous excWeight 6 := by
      simpa using h2.pow 6
    exact ⟨6, (mem_weightedHomogeneousSubmodule _ _ _ _).mpr (h13.sub h26)⟩
  · have h32 : (X (3 : Fin 4) ^ 2 : ExcPoly).IsWeightedHomogeneous excWeight 2 := by
      simpa using h3.pow 2
    exact ⟨2, (mem_weightedHomogeneousSubmodule _ _ _ _).mpr ((h32.sub h0).sub h1)⟩

private noncomputable local instance instExcRingGraded :
    GradedAlgebra
      (TauCeti.GradedAlgebra.quotientPiece
        (MvPolynomial.weightedHomogeneousSubmodule (ZMod 2) excWeight) ExcRelIdeal) :=
  TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece _ _ excRelIdeal_isHomogeneous

private lemma excRing_connected :
    ∀ r ∈ TauCeti.GradedAlgebra.quotientPiece
        (MvPolynomial.weightedHomogeneousSubmodule (ZMod 2) excWeight) ExcRelIdeal 0,
      r ∈ (⊥ : Subalgebra (ZMod 2) ExcRing) := by
  intro r hr
  obtain ⟨p, hp, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp hr
  rw [mem_weightedHomogeneousSubmodule] at hp
  have huniq : ∀ d : Fin 4 →₀ ℕ, Finsupp.weight excWeight d = 0 → d = 0 := fun d hd ↦ by
    rw [excWeight_apply] at hd
    ext i
    fin_cases i <;> simp <;> omega
  let c : ZMod 2 := p.coeff 0
  have hpC : p = MvPolynomial.C c := by
    simpa [c, monomial_zero'] using hp.eq_monomial_of_unique_weight huniq
  refine Algebra.mem_bot.mpr ⟨c, ?_⟩
  rw [hpC, ← Ideal.Quotient.mkₐ_eq_mk (ZMod 2) ExcRelIdeal, ← MvPolynomial.algebraMap_eq,
    AlgHom.commutes]

private lemma excRelIdeal_support_ge_two {f : ExcPoly} (hf : f ∈ ExcRelIdeal)
    {e : Fin 4 →₀ ℕ} (he : e ∈ f.support) : 2 ≤ Finsupp.weight excWeight e := by
  rw [ExcRelIdeal_def] at hf
  refine support_weight_ge_of_mem_span excWeight (D := 2) (fun g hg ↦ ?_) hf e he
  have h0 : (X (0 : Fin 4) : ExcPoly).IsWeightedHomogeneous excWeight 2 :=
    isWeightedHomogeneous_X (ZMod 2) excWeight 0
  have h1 : (X (1 : Fin 4) : ExcPoly).IsWeightedHomogeneous excWeight 2 :=
    isWeightedHomogeneous_X (ZMod 2) excWeight 1
  have h2 : (X (2 : Fin 4) : ExcPoly).IsWeightedHomogeneous excWeight 1 :=
    isWeightedHomogeneous_X (ZMod 2) excWeight 2
  have h3 : (X (3 : Fin 4) : ExcPoly).IsWeightedHomogeneous excWeight 1 :=
    isWeightedHomogeneous_X (ZMod 2) excWeight 3
  rcases hg with rfl | rfl | rfl
  · have h03 : (X (0 : Fin 4) ^ 3 : ExcPoly).IsWeightedHomogeneous excWeight 6 := by
      simpa using h0.pow 3
    have h26 : (X (2 : Fin 4) ^ 6 : ExcPoly).IsWeightedHomogeneous excWeight 6 := by
      simpa using h2.pow 6
    exact ⟨6, by decide, h03.sub h26⟩
  · have h13 : (X (1 : Fin 4) ^ 3 : ExcPoly).IsWeightedHomogeneous excWeight 6 := by
      simpa using h1.pow 3
    have h26 : (X (2 : Fin 4) ^ 6 : ExcPoly).IsWeightedHomogeneous excWeight 6 := by
      simpa using h2.pow 6
    exact ⟨6, by decide, h13.sub h26⟩
  · have h32 : (X (3 : Fin 4) ^ 2 : ExcPoly).IsWeightedHomogeneous excWeight 2 := by
      simpa using h3.pow 2
    exact ⟨2, le_rfl, (h32.sub h0).sub h1⟩

private lemma excT_notMem_ideal : excT ∉ excIdeal := by
  intro hmem
  rw [excIdeal_def, Ideal.mem_span_singleton] at hmem
  obtain ⟨u, hu⟩ := hmem
  obtain ⟨U, rfl⟩ := Ideal.Quotient.mk_surjective u
  rw [excT_def, excC_def, ← map_mul, Ideal.Quotient.eq, mul_comm] at hu
  let d₀ : Fin 4 →₀ ℕ := Finsupp.single 3 1
  have hU2 : (U * X (2 : Fin 4)).coeff d₀ = 0 := by
    rw [X, coeff_mul_monomial']
    split_ifs with hle
    · have h2 := Finsupp.le_def.mp hle 2
      simp [d₀] at h2
    · rfl
  have hcoeff : (X (3 : Fin 4) - U * X 2).coeff d₀ = 1 := by
    rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, hU2, sub_zero, X, coeff_monomial,
      ite_eq_left_iff.mpr (fun hne ↦ absurd rfl hne)]
  have hsupp : d₀ ∈ (X (3 : Fin 4) - U * X 2).support :=
    MvPolynomial.mem_support_iff.mpr (by rw [hcoeff]; exact one_ne_zero)
  have hge := excRelIdeal_support_ge_two hu hsupp
  rw [excWeight_apply] at hge
  simp [d₀] at hge

private lemma excRing_deg_one_form {y : ExcRing}
    (hy : y ∈ TauCeti.GradedAlgebra.quotientPiece
      (MvPolynomial.weightedHomogeneousSubmodule (ZMod 2) excWeight) ExcRelIdeal 1) :
    ∃ l₁ l₂ : ZMod 2, y = l₁ • excC + l₂ • excT := by
  obtain ⟨p, hp, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp hy
  clear hy
  rw [mem_weightedHomogeneousSubmodule] at hp
  have hpoly : ∃ l₁ l₂ : ZMod 2, p = l₁ • X 2 + l₂ • X 3 := by
    induction hp using MvPolynomial.IsWeightedHomogeneous.induction_on with
    | zero => exact ⟨0, 0, by simp⟩
    | add f g _ _ ihf ihg =>
      obtain ⟨a₁, b₁, hf'⟩ := ihf
      obtain ⟨a₂, b₂, hg'⟩ := ihg
      refine ⟨a₁ + a₂, b₁ + b₂, ?_⟩
      rw [hf', hg']
      simp only [add_smul]
      abel
    | monomial d r hd =>
      rw [excWeight_apply] at hd
      have hd0 : d 0 = 0 := by omega
      have hd1 : d 1 = 0 := by omega
      by_cases hd2 : d 2 = 1
      · have hd_eq : d = Finsupp.single 2 1 := by
          ext i; fin_cases i <;> simp <;> omega
        have hmon : monomial d r = r • (X 2 : ExcPoly) := by
          rw [hd_eq, MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ by simp),
            Fin.prod_univ_four]
          simp only [Fin.isValue, Finsupp.single_eq_of_ne (by decide : (0 : Fin 4) ≠ 2),
            Finsupp.single_eq_of_ne (by decide : (1 : Fin 4) ≠ 2), Finsupp.single_eq_same,
            Finsupp.single_eq_of_ne (by decide : (3 : Fin 4) ≠ 2), pow_zero, pow_one,
            mul_one, one_mul, ← MvPolynomial.smul_eq_C_mul]
        exact ⟨r, 0, by rw [hmon]; simp⟩
      · have hd_eq : d = Finsupp.single 3 1 := by
          ext i; fin_cases i <;> simp <;> omega
        have hmon : monomial d r = r • (X 3 : ExcPoly) := by
          rw [hd_eq, MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ by simp),
            Fin.prod_univ_four]
          simp only [Fin.isValue, Finsupp.single_eq_of_ne (by decide : (0 : Fin 4) ≠ 3),
            Finsupp.single_eq_of_ne (by decide : (1 : Fin 4) ≠ 3),
            Finsupp.single_eq_of_ne (by decide : (2 : Fin 4) ≠ 3), Finsupp.single_eq_same,
            pow_zero, pow_one, mul_one, one_mul, ← MvPolynomial.smul_eq_C_mul]
        exact ⟨0, r, by rw [hmon]; simp⟩
  obtain ⟨l₁, l₂, rfl⟩ := hpoly
  refine ⟨l₁, l₂, ?_⟩
  simp only [← Ideal.Quotient.mkₐ_eq_mk (ZMod 2) ExcRelIdeal, map_add, map_smul]
  simp only [Ideal.Quotient.mkₐ_eq_mk, excC_def, excT_def]

private noncomputable def excEvalZero : ExcRing →+* ZMod 2 :=
  liftQuotientEval {X 0 ^ 3 - X 2 ^ 6, X 1 ^ 3 - X 2 ^ 6, X 3 ^ 2 - X 0 - X 1}
    (RingHom.id (ZMod 2)) ![0, 0, 0, 0] fun g hg ↦ by rcases hg with rfl | rfl | rfl <;> simp

private noncomputable def excHom1 : ExcRing →+* ZMod 2 :=
  liftQuotientEval {X 0 ^ 3 - X 2 ^ 6, X 1 ^ 3 - X 2 ^ 6, X 3 ^ 2 - X 0 - X 1}
    (RingHom.id (ZMod 2)) ![1, 1, 1, 0] fun g hg ↦ by rcases hg with rfl | rfl | rfl <;> simp

private noncomputable def excHom2 : ExcRing →+* F4 :=
  liftQuotientEval {X 0 ^ 3 - X 2 ^ 6, X 1 ^ 3 - X 2 ^ 6, X 3 ^ 2 - X 0 - X 1}
    (AdjoinRoot.of f4Poly) ![f4Omega, f4Omega ^ 2, 1, 1] fun g hg ↦ by
      rcases hg with rfl | rfl | rfl
      · simp [f4Omega_cube]
      · simp only [map_sub, map_pow, eval₂Hom_X', Matrix.cons_val_one, Matrix.cons_val,
          one_pow]
        rw [← pow_mul, mul_comm 2 3, pow_mul, f4Omega_cube, one_pow, sub_self]
      · simp only [map_sub, map_pow, eval₂Hom_X', Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, one_pow]
        exact f4Omega_one_add

private lemma exc_pow_ne_smul_c_pow {n : ℕ} (hn : 1 ≤ n) (l r : ZMod 2) :
    (excT + l • excC) ^ n ≠ r • excC ^ n := by
  intro hEq
  have h1 := congr_arg excHom1 hEq
  have h2 := congr_arg excHom2 hEq
  have hc1 : excHom1 excC = 1 := liftQuotientEval_mk_X _ _ _ _ 2
  have ht1 : excHom1 excT = 0 := liftQuotientEval_mk_X _ _ _ _ 3
  have hc2 : excHom2 excC = 1 := liftQuotientEval_mk_X _ _ _ _ 2
  have ht2 : excHom2 excT = 1 := liftQuotientEval_mk_X _ _ _ _ 3
  have hn0 : n ≠ 0 := by omega
  have hfield := f4_field_fact
  have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases hz2 l with rfl | rfl <;> rcases hz2 r with rfl | rfl
  · simp only [zero_smul, add_zero, map_pow, map_zero, ht2, one_pow] at h2
    exact one_ne_zero h2
  · simp only [zero_smul, add_zero, one_smul, map_pow, ht1, hc1, zero_pow hn0, one_pow] at h1
    exact zero_ne_one h1
  · simp only [one_smul, zero_smul, map_pow, map_add, map_zero, ht1, hc1, zero_add,
      one_pow] at h1
    exact one_ne_zero h1
  · simp only [one_smul, map_pow, map_add, ht2, hc2, one_pow] at h2
    rw [show (1 : F4) + 1 = 0 from f4_two_eq_zero 1, zero_pow hn0] at h2
    exact zero_ne_one h2

private lemma exc_pow_mem_c_pow_impossible {n : ℕ} (hn : 1 ≤ n) (l : ZMod 2)
    (hmem : (excT + l • excC) ^ n ∈ excIdeal ^ n) : False := by
  let ℛ := TauCeti.GradedAlgebra.quotientPiece
    (MvPolynomial.weightedHomogeneousSubmodule (ZMod 2) excWeight) ExcRelIdeal
  have hhom_C : excC ∈ ℛ 1 := TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _
    (MvPolynomial.isWeightedHomogeneous_X (ZMod 2) excWeight 2)
  have hhom_T : excT ∈ ℛ 1 := TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _
    (MvPolynomial.isWeightedHomogeneous_X (ZMod 2) excWeight 3)
  have hl_deg : excT + l • excC ∈ ℛ 1 :=
    (ℛ 1).add_mem hhom_T ((ℛ 1).smul_mem l hhom_C)
  have hlhs_deg : (excT + l • excC) ^ n ∈ ℛ n := by
    have hpow := SetLike.pow_mem_graded n hl_deg
    rwa [smul_eq_mul, mul_one] at hpow
  have hCn_deg : excC ^ n ∈ ℛ n := by
    have hpow := SetLike.pow_mem_graded n hhom_C
    rwa [smul_eq_mul, mul_one] at hpow
  rw [excIdeal_def, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hmem
  obtain ⟨q, hq⟩ := hmem
  have hq' : (excT + l • excC) ^ n = q * excC ^ n := hq.trans (mul_comm _ _)
  have hproj := congr_arg (fun z : ExcRing ↦ (DirectSum.decompose ℛ z n : ExcRing)) hq'
  have hq_mul : (DirectSum.decompose ℛ (q * excC ^ n) (0 + n) : ExcRing) =
      (DirectSum.decompose ℛ q 0 : ExcRing) * excC ^ n :=
    DirectSum.coe_decompose_mul_add_of_right_mem ℛ hCn_deg
  rw [zero_add] at hq_mul
  rw [DirectSum.decompose_of_mem_same ℛ hlhs_deg, hq_mul] at hproj
  obtain ⟨r, hr⟩ := Algebra.mem_bot.mp (excRing_connected _ (DirectSum.decompose ℛ q 0).2)
  rw [← hr, ← Algebra.smul_def] at hproj
  exact exc_pow_ne_smul_c_pow hn l r hproj

private noncomputable def excM : Ideal ExcRing := Ideal.span {excA, excB, excC}

private lemma excM_le_ker_evalZero : excM ≤ RingHom.ker excEvalZero := by
  rw [excM, Ideal.span_le]
  intro z hz
  have ha0 : excEvalZero excA = 0 := liftQuotientEval_mk_X _ _ _ _ 0
  have hb0 : excEvalZero excB = 0 := liftQuotientEval_mk_X _ _ _ _ 1
  have hc0 : excEvalZero excC = 0 := liftQuotientEval_mk_X _ _ _ _ 2
  rcases hz with rfl | rfl | rfl
  · exact ha0
  · exact hb0
  · exact hc0

private lemma excM_ne_top : excM ≠ ⊤ := by
  intro htop
  have h1 : (1 : ExcRing) ∈ excM := htop ▸ Submodule.mem_top
  have hz := excM_le_ker_evalZero h1
  rw [RingHom.mem_ker, map_one] at hz
  exact one_ne_zero hz

private lemma excM_normal_form (x : ExcRing) :
    ∃ c₀ c₁ : ZMod 2, ∃ k ∈ excM, x = c₀ • 1 + c₁ • excT + k := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  have ht2 : excT ^ 2 = excA + excB := by
    have hrel : excT ^ 2 - excA - excB = 0 := by
      rw [excT_def, excA_def, excB_def, ← map_pow, ← map_sub, ← map_sub,
        Ideal.Quotient.eq_zero_iff_mem, ExcRelIdeal_def]
      exact Ideal.subset_span (by simp)
    rw [sub_eq_iff_eq_add, sub_eq_iff_eq_add, zero_add] at hrel
    rw [hrel]; ring
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨a, 0, 0, excM.zero_mem, ?_⟩
    rw [← Ideal.Quotient.mkₐ_eq_mk (ZMod 2) ExcRelIdeal, ← MvPolynomial.algebraMap_eq,
      AlgHom.commutes]
    simp [Algebra.smul_def]
  | add p q ihp ihq =>
    obtain ⟨a₀, a₁, ka, hka, hpa⟩ := ihp
    obtain ⟨b₀, b₁, kb, hkb, hqb⟩ := ihq
    refine ⟨a₀ + b₀, a₁ + b₁, ka + kb, excM.add_mem hka hkb, ?_⟩
    rw [map_add, hpa, hqb]
    simp only [add_smul]
    abel
  | mul_X p i ih =>
    obtain ⟨c₀, c₁, k, hk, hp⟩ := ih
    rw [map_mul, hp]
    fin_cases i <;> dsimp
    · refine ⟨0, 0, (c₀ • 1 + c₁ • excT + k) * excA, ?_, by rw [excA_def]; simp⟩
      exact excM.mul_mem_left _ (Ideal.subset_span (by simp))
    · refine ⟨0, 0, (c₀ • 1 + c₁ • excT + k) * excB, ?_, by rw [excB_def]; simp⟩
      exact excM.mul_mem_left _ (Ideal.subset_span (by simp))
    · refine ⟨0, 0, (c₀ • 1 + c₁ • excT + k) * excC, ?_, by rw [excC_def]; simp⟩
      exact excM.mul_mem_left _ (Ideal.subset_span (by simp))
    · refine ⟨0, c₀, algebraMap (ZMod 2) ExcRing c₁ * (excA + excB) + k * excT, ?_, ?_⟩
      · exact excM.add_mem
          (excM.mul_mem_left _ (excM.add_mem (Ideal.subset_span (by simp))
            (Ideal.subset_span (by simp))))
          (excM.mul_mem_right _ hk)
      · change (c₀ • 1 + c₁ • excT + k) * excT = 0 • 1 + c₀ • excT +
          (algebraMap (ZMod 2) ExcRing c₁ * (excA + excB) + k * excT)
        rw [← Algebra.smul_def, add_mul, add_mul, smul_mul_assoc, one_mul, smul_mul_assoc,
          ← sq, ht2, zero_smul, zero_add]
        abel

private lemma exc_t_notMem_sharp_of_hom {J : Ideal ExcRing}
    (hJ_hom : J.IsHomogeneous
      (TauCeti.GradedAlgebra.quotientPiece
        (MvPolynomial.weightedHomogeneousSubmodule (ZMod 2) excWeight) ExcRelIdeal))
    (hJ_ne : J ≠ ⊤)
    (hproj_c : ∀ {m : ℕ} {y : ExcRing}, y ∈ J ^ m →
      (DirectSum.decompose
        (TauCeti.GradedAlgebra.quotientPiece
          (MvPolynomial.weightedHomogeneousSubmodule (ZMod 2) excWeight) ExcRelIdeal)
        y m : ExcRing) ∈ excIdeal ^ m) :
    excT ∉ idealSharp J := by
  intro ht_mem
  let ℛ := TauCeti.GradedAlgebra.quotientPiece
    (MvPolynomial.weightedHomogeneousSubmodule (ZMod 2) excWeight) ExcRelIdeal
  have hhom_T : excT ∈ ℛ 1 := TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _
    (MvPolynomial.isWeightedHomogeneous_X (ZMod 2) excWeight 3)
  have ht_ne : excT ≠ 0 := fun ht0 ↦ excT_notMem_ideal (ht0 ▸ excIdeal.zero_mem)
  obtain ⟨s, n, _, hn, hs, hsum⟩ := lem_ex ℛ excRing_connected hJ_hom hJ_ne ht_mem ht_ne hhom_T
  have hexists : ∃ y ∈ s, y ∉ excIdeal := by
    by_contra hall
    push Not at hall
    exact excT_notMem_ideal (hsum ▸ list_sum_mem_of_mem _ hall)
  obtain ⟨y, hy_s, hy_not⟩ := hexists
  obtain ⟨hy_deg, hy_pow⟩ := hs y hy_s
  obtain ⟨l, l', hy_eq⟩ := excRing_deg_one_form hy_deg
  have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  have hl' : l' = 1 := by
    rcases hz2 l' with rfl | rfl
    · exfalso
      apply hy_not
      rw [hy_eq, zero_smul, add_zero, excIdeal_def, Algebra.smul_def]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
    · rfl
  subst hl'
  rw [one_smul] at hy_eq
  have hy_eq' : y = excT + l • excC := by rw [hy_eq, add_comm]
  have hhom_C : excC ∈ ℛ 1 := TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _
    (MvPolynomial.isWeightedHomogeneous_X (ZMod 2) excWeight 2)
  have hdeg_n : (excT + l • excC) ^ n ∈ ℛ n := by
    have hmem1 : excT + l • excC ∈ ℛ 1 := (ℛ 1).add_mem hhom_T ((ℛ 1).smul_mem l hhom_C)
    have hpow := SetLike.pow_mem_graded n hmem1
    rwa [smul_eq_mul, mul_one] at hpow
  have hmem := hproj_c (hy_eq' ▸ hy_pow)
  rw [DirectSum.decompose_of_mem_same ℛ hdeg_n] at hmem
  exact exc_pow_mem_c_pow_impossible hn l hmem

private lemma exc_t_notMem_sharp : excT ∉ idealSharp excIdeal := by
  let ℛ := TauCeti.GradedAlgebra.quotientPiece
    (MvPolynomial.weightedHomogeneousSubmodule (ZMod 2) excWeight) ExcRelIdeal
  have hhom_C : excC ∈ ℛ 1 := TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _
    (MvPolynomial.isWeightedHomogeneous_X (ZMod 2) excWeight 2)
  have hI_hom : excIdeal.IsHomogeneous ℛ :=
    Ideal.isHomogeneous_span_singleton _ ⟨1, hhom_C⟩
  have hI_le : excIdeal ≤ excM := Ideal.span_le.mpr fun g hg ↦ by
    rw [Set.mem_singleton_iff.mp hg, excM]
    exact Ideal.subset_span (by simp)
  have hI_ne : excIdeal ≠ ⊤ := fun htop ↦ excM_ne_top (top_unique (htop ▸ hI_le))
  exact exc_t_notMem_sharp_of_hom hI_hom hI_ne fun {m y} hy ↦
    (isHomogeneous_ideal_pow ℛ hI_hom m).mem_iff.mp hy m

private lemma excM_pow_proj_mem {m : ℕ} {z : ExcRing} (hz : z ∈ excM ^ m) :
    (∀ j < m, (DirectSum.decompose
      (TauCeti.GradedAlgebra.quotientPiece
        (MvPolynomial.weightedHomogeneousSubmodule (ZMod 2) excWeight) ExcRelIdeal)
      z j : ExcRing) = 0) ∧
    (DirectSum.decompose
      (TauCeti.GradedAlgebra.quotientPiece
        (MvPolynomial.weightedHomogeneousSubmodule (ZMod 2) excWeight) ExcRelIdeal)
      z m : ExcRing) ∈ excIdeal ^ m := by
  let ℛ := TauCeti.GradedAlgebra.quotientPiece
    (MvPolynomial.weightedHomogeneousSubmodule (ZMod 2) excWeight) ExcRelIdeal
  have hhom_A : excA ∈ ℛ 2 := TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _
    (MvPolynomial.isWeightedHomogeneous_X (ZMod 2) excWeight 0)
  have hhom_B : excB ∈ ℛ 2 := TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _
    (MvPolynomial.isWeightedHomogeneous_X (ZMod 2) excWeight 1)
  have hhom_C : excC ∈ ℛ 1 := TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _
    (MvPolynomial.isWeightedHomogeneous_X (ZMod 2) excWeight 2)
  have hI_hom : excIdeal.IsHomogeneous ℛ :=
    Ideal.isHomogeneous_span_singleton _ ⟨1, hhom_C⟩
  have hM_split : excM = Ideal.span {excA, excB} ⊔ excIdeal := by
    rw [excM, excIdeal_def]
    refine le_antisymm (Ideal.span_le.mpr fun g hg ↦ ?_)
      (sup_le (Ideal.span_le.mpr fun g hg ↦ ?_) (Ideal.span_le.mpr fun g hg ↦ ?_))
    · rcases hg with rfl | rfl | rfl
      · exact Ideal.mem_sup_left (Ideal.subset_span (by simp))
      · exact Ideal.mem_sup_left (Ideal.subset_span (by simp))
      · exact Ideal.mem_sup_right (Ideal.subset_span rfl)
    · rcases hg with rfl | rfl <;> exact Ideal.subset_span (by simp)
    · rw [Set.mem_singleton_iff.mp hg]; exact Ideal.subset_span (by simp)
  induction m generalizing z with
  | zero =>
    refine ⟨fun j hj ↦ (Nat.not_lt_zero j hj).elim, ?_⟩
    rw [pow_zero, Ideal.one_eq_top]
    exact Submodule.mem_top
  | succ m ih =>
    rw [pow_succ] at hz
    refine Submodule.mul_induction_on hz (fun a ha b hb ↦ ?_) (fun u v hu hv ↦ ?_)
    · obtain ⟨ha_lt, ha_m⟩ := ih ha
      rw [hM_split, Submodule.mem_sup] at hb
      obtain ⟨b₁, hb₁, b₂, hb₂, rfl⟩ := hb
      have hb₁_lt : ∀ j < 2, (DirectSum.decompose ℛ b₁ j : ExcRing) = 0 := by
        rw [Ideal.mem_span_pair] at hb₁
        obtain ⟨q₁, q₂, rfl⟩ := hb₁
        intro j hj
        rw [DirectSum.decompose_add, DirectSum.add_apply, AddMemClass.coe_add,
          DirectSum.coe_decompose_mul_of_right_mem_of_not_le ℛ hhom_A (by omega),
          DirectSum.coe_decompose_mul_of_right_mem_of_not_le ℛ hhom_B (by omega), add_zero]
      have hb₂_lt : ∀ j < 1, (DirectSum.decompose ℛ b₂ j : ExcRing) = 0 := by
        rw [excIdeal_def, Ideal.mem_span_singleton] at hb₂
        obtain ⟨q, rfl⟩ := hb₂
        intro j hj
        rw [DirectSum.coe_decompose_mul_of_left_mem_of_not_le ℛ hhom_C (by omega)]
      have h1 := coe_decompose_mul_eq_zero_of_lt ℛ ha_lt hb₁_lt
      have h2 := coe_decompose_mul_eq_zero_of_lt ℛ ha_lt hb₂_lt
      rw [mul_add]
      refine ⟨fun j hj ↦ ?_, ?_⟩
      · rw [DirectSum.decompose_add, DirectSum.add_apply, AddMemClass.coe_add,
          h1.1 j (by omega), h2.1 j hj, add_zero]
      · rw [DirectSum.decompose_add, DirectSum.add_apply, AddMemClass.coe_add,
          h1.1 (m + 1) (by omega), zero_add, h2.2, pow_succ]
        exact Ideal.mul_mem_mul ha_m (hI_hom.mem_iff.mp hb₂ 1)
    · refine ⟨fun j hj ↦ ?_, ?_⟩
      · rw [DirectSum.decompose_add, DirectSum.add_apply, AddMemClass.coe_add,
          hu.1 j hj, hv.1 j hj, add_zero]
      · rw [DirectSum.decompose_add, DirectSum.add_apply, AddMemClass.coe_add]
        exact (excIdeal ^ (m + 1)).add_mem hu.2 hv.2

private lemma exc_mem_M_or_t_mem_sharp {J : Ideal ExcRing}
    (hJ_le : J ≤ excM) (hM_le : excM ≤ idealSharp J) {x : ExcRing} (hx : x ∈ idealSharp J) :
    x ∈ excM ∨ excT ∈ idealSharp J := by
  have hker : idealSharp J ≤ RingHom.ker excEvalZero := by
    rw [idealSharp_def, Ideal.span_le]
    intro y hy
    obtain ⟨n, hn, hyn⟩ := mem_idealSharpSet_iff.mp hy
    have hpow_ker : excEvalZero (y ^ n) = 0 :=
      Ideal.pow_le_self (by omega : n ≠ 0)
        (Ideal.pow_right_mono (hJ_le.trans excM_le_ker_evalZero) n hyn)
    rw [map_pow] at hpow_ker
    exact eq_zero_of_pow_eq_zero hpow_ker
  obtain ⟨c₀, c₁, k, hk, rfl⟩ := excM_normal_form x
  have hx0 := hker hx
  rw [RingHom.mem_ker, map_add, map_add] at hx0
  have hk0 : excEvalZero k = 0 := excM_le_ker_evalZero hk
  have ht0 : excEvalZero excT = 0 := liftQuotientEval_mk_X _ _ _ _ 3
  have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  have hc0 : c₀ = 0 := by
    rcases hz2 c₀ with rfl | rfl
    · rfl
    · exfalso
      have hc1_term : excEvalZero (c₁ • excT) = 0 := by
        rcases hz2 c₁ with rfl | rfl
        · simp
        · simp [ht0]
      rw [one_smul, map_one, hc1_term, hk0, add_zero, add_zero] at hx0
      exact one_ne_zero hx0
  subst hc0
  rw [zero_smul, zero_add] at hx ⊢
  rcases hz2 c₁ with rfl | rfl
  · left; simpa using hk
  · right
    rw [one_smul] at hx
    simpa using (idealSharp J).sub_mem hx (hM_le hk)

private lemma exc_idealSharp_eq_M : idealSharp excIdeal = excM := by
  have hM_le : excM ≤ idealSharp excIdeal := by
    rw [excM, Ideal.span_le]
    intro z hz
    have ha_sharp : excA ∈ idealSharp excIdeal := by
      refine mem_idealSharp_of_pow_mem (n := 3) (by decide) ?_
      have ha3 : excA ^ 3 = excC ^ 6 := by
        have hrel : excA ^ 3 - excC ^ 6 = 0 := by
          rw [excA_def, excC_def, ← map_pow, ← map_pow, ← map_sub,
            Ideal.Quotient.eq_zero_iff_mem, ExcRelIdeal_def]
          exact Ideal.subset_span (by simp)
        exact sub_eq_zero.mp hrel
      rw [ha3, excIdeal_def, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      exact ⟨excC ^ 3, by ring⟩
    have hb_sharp : excB ∈ idealSharp excIdeal := by
      refine mem_idealSharp_of_pow_mem (n := 3) (by decide) ?_
      have hb3 : excB ^ 3 = excC ^ 6 := by
        have hrel : excB ^ 3 - excC ^ 6 = 0 := by
          rw [excB_def, excC_def, ← map_pow, ← map_pow, ← map_sub,
            Ideal.Quotient.eq_zero_iff_mem, ExcRelIdeal_def]
          exact Ideal.subset_span (by simp)
        exact sub_eq_zero.mp hrel
      rw [hb3, excIdeal_def, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      exact ⟨excC ^ 3, by ring⟩
    have hc_sharp : excC ∈ idealSharp excIdeal :=
      le_idealSharp excIdeal (by rw [excIdeal_def]; exact Ideal.subset_span rfl)
    rcases hz with rfl | rfl | rfl
    · exact ha_sharp
    · exact hb_sharp
    · exact hc_sharp
  refine le_antisymm (fun x hx ↦ ?_) hM_le
  have hI_le : excIdeal ≤ excM := Ideal.span_le.mpr fun g hg ↦ by
    rw [Set.mem_singleton_iff.mp hg]
    exact Ideal.subset_span (by simp)
  exact (exc_mem_M_or_t_mem_sharp hI_le hM_le hx).resolve_right exc_t_notMem_sharp

private lemma exc_idealSharp_M_eq_M : idealSharp excM = excM := by
  refine le_antisymm (fun x hx ↦ ?_) (le_idealSharp excM)
  let ℛ := TauCeti.GradedAlgebra.quotientPiece
    (MvPolynomial.weightedHomogeneousSubmodule (ZMod 2) excWeight) ExcRelIdeal
  have hhom_A : excA ∈ ℛ 2 := TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _
    (MvPolynomial.isWeightedHomogeneous_X (ZMod 2) excWeight 0)
  have hhom_B : excB ∈ ℛ 2 := TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _
    (MvPolynomial.isWeightedHomogeneous_X (ZMod 2) excWeight 1)
  have hhom_C : excC ∈ ℛ 1 := TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _
    (MvPolynomial.isWeightedHomogeneous_X (ZMod 2) excWeight 2)
  have hM_hom : excM.IsHomogeneous ℛ := by
    rw [excM]
    refine Ideal.homogeneous_span _ _ fun g hg ↦ ?_
    rcases hg with rfl | rfl | rfl
    · exact ⟨2, hhom_A⟩
    · exact ⟨2, hhom_B⟩
    · exact ⟨1, hhom_C⟩
  have ht_not : excT ∉ idealSharp excM :=
    exc_t_notMem_sharp_of_hom hM_hom excM_ne_top fun hy ↦ (excM_pow_proj_mem hy).2
  exact (exc_mem_M_or_t_mem_sharp le_rfl (le_idealSharp excM) hx).resolve_right ht_not

private lemma exc_idealBoxedSharp_eq_M : idealBoxedSharp excIdeal = excM := by
  have hiter : ∀ ℓ : ℕ, idealSharpIter excIdeal (ℓ + 1) = excM := fun ℓ ↦ by
    induction ℓ with
    | zero => simpa [idealSharpIter_one] using exc_idealSharp_eq_M
    | succ ℓ ih => rw [idealSharpIter_succ, ih, exc_idealSharp_M_eq_M]
  refine le_antisymm (fun x hx ↦ ?_) ?_
  · obtain ⟨ℓ, hℓ, hxℓ⟩ := mem_idealBoxedSharp_iff_pos.mp hx
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : ℓ ≠ 0)
    rwa [hiter k] at hxℓ
  · rw [← hiter 0]
    exact idealSharpIter_le_idealBoxedSharp excIdeal 1

/-- In `ExcRing`, `t ∉ I^{⊞}`. -/
theorem exc_t_notMem_boxedSharp : excT ∉ idealBoxedSharp excIdeal := by
  rw [exc_idealBoxedSharp_eq_M, ← exc_idealSharp_eq_M]
  exact exc_t_notMem_sharp

end ExcLocalGraded

/-- In `ExcRing`, `t ∈ I^♮`. -/
theorem exc_t_mem_natural : excT ∈ idealNaturalClosure excIdeal := by
  have ha_sharp : excA ∈ idealSharp (excIdeal ^ 2) := by
    refine mem_idealSharp_of_pow_mem (n := 3) (by decide) ?_
    have ha3 : excA ^ 3 = excC ^ 6 := by
      have hrel : excA ^ 3 - excC ^ 6 = 0 := by
        rw [excA_def, excC_def, ← map_pow, ← map_pow, ← map_sub,
          Ideal.Quotient.eq_zero_iff_mem, ExcRelIdeal_def]
        exact Ideal.subset_span (by simp)
      exact sub_eq_zero.mp hrel
    rw [ha3, excIdeal_def, Ideal.span_singleton_pow, Ideal.span_singleton_pow, ← pow_mul,
      Ideal.mem_span_singleton]
  have hb_sharp : excB ∈ idealSharp (excIdeal ^ 2) := by
    refine mem_idealSharp_of_pow_mem (n := 3) (by decide) ?_
    have hb3 : excB ^ 3 = excC ^ 6 := by
      have hrel : excB ^ 3 - excC ^ 6 = 0 := by
        rw [excB_def, excC_def, ← map_pow, ← map_pow, ← map_sub,
          Ideal.Quotient.eq_zero_iff_mem, ExcRelIdeal_def]
        exact Ideal.subset_span (by simp)
      exact sub_eq_zero.mp hrel
    rw [hb3, excIdeal_def, Ideal.span_singleton_pow, Ideal.span_singleton_pow, ← pow_mul,
      Ideal.mem_span_singleton]
  have ht2 : excT ^ 2 = excA + excB := by
    have hrel : excT ^ 2 - excA - excB = 0 := by
      rw [excT_def, excA_def, excB_def, ← map_pow, ← map_sub, ← map_sub,
        Ideal.Quotient.eq_zero_iff_mem, ExcRelIdeal_def]
      exact Ideal.subset_span (by simp)
    rw [sub_eq_iff_eq_add, sub_eq_iff_eq_add, zero_add] at hrel
    rw [hrel]; ring
  rw [mem_idealNaturalClosure_iff]
  refine ⟨2, by decide, ?_⟩
  rw [ht2]
  exact idealSharp_le_idealBoxedSharp _ ((idealSharp (excIdeal ^ 2)).add_mem ha_sharp hb_sharp)

/-- In `ExcRing`, `I^{⊞} < I^♮`. -/
theorem exc_strict : idealBoxedSharp excIdeal < idealNaturalClosure excIdeal :=
  lt_of_le_of_ne (idealBoxedSharp_le_idealNaturalClosure excIdeal) fun hEq ↦
    exc_t_notMem_boxedSharp (hEq ▸ exc_t_mem_natural)

end Exc

section Exd

open MvPolynomial

/-- Ambient polynomial ring `𝔽₂[A, T]` for the `I^♮ < \overline{I}` separation example. -/
abbrev ExdPoly : Type := MvPolynomial (Fin 2) (ZMod 2)

/-- Defining ideal `⟨A^2 - A T⟩` for `ExdRing`. -/
noncomputable def ExdRelIdeal : Ideal ExdPoly :=
  Ideal.span {X 0 ^ 2 - X 0 * X 1}

/-- Definitional unfolding of `ExdRelIdeal`. -/
lemma ExdRelIdeal_def :
    ExdRelIdeal = Ideal.span {X (0 : Fin 2) ^ 2 - X 0 * X 1} := by rfl

/-- Ambient graded quotient ring `𝔽₂[A, T] / ⟨A^2 - A T⟩`. -/
abbrev ExdRing : Type := ExdPoly ⧸ ExdRelIdeal

/-- Residue class `a` of `A` in `ExdRing`. -/
noncomputable def exdA : ExdRing := Ideal.Quotient.mk ExdRelIdeal (X 0)

/-- Definitional unfolding of `exdA`. -/
lemma exdA_def : exdA = Ideal.Quotient.mk ExdRelIdeal (X 0) := by rfl

/-- Residue class `t` of `T` in `ExdRing`. -/
noncomputable def exdT : ExdRing := Ideal.Quotient.mk ExdRelIdeal (X 1)

/-- Definitional unfolding of `exdT`. -/
lemma exdT_def : exdT = Ideal.Quotient.mk ExdRelIdeal (X 1) := by rfl

/-- Ideal `I = ⟨t⟩ ⊆ ExdRing`. -/
noncomputable def exdIdeal : Ideal ExdRing := Ideal.span {exdT}

/-- Definitional unfolding of `exdIdeal`. -/
lemma exdIdeal_def : exdIdeal = Ideal.span {exdT} := by rfl

section ExdLocalGraded

private lemma exdA_sq : exdA ^ 2 = exdA * exdT := by
  have hrel : exdA ^ 2 - exdA * exdT = 0 := by
    rw [exdA_def, exdT_def, ← map_pow, ← map_mul, ← map_sub, Ideal.Quotient.eq_zero_iff_mem,
      ExdRelIdeal_def]
    exact Ideal.subset_span rfl
  exact sub_eq_zero.mp hrel

private noncomputable local instance instExdPolyGraded :
    GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin 2) (ZMod 2)) :=
  MvPolynomial.gradedAlgebra

private lemma exdRelIdeal_isHomogeneous :
    ExdRelIdeal.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin 2) (ZMod 2)) := by
  rw [ExdRelIdeal_def]
  refine Ideal.homogeneous_span _ _ fun g hg ↦ ?_
  rw [Set.mem_singleton_iff.mp hg]
  refine ⟨2, (MvPolynomial.mem_homogeneousSubmodule 2 _).mpr ?_⟩
  exact ((isHomogeneous_X (ZMod 2) 0).pow 2).sub
    ((isHomogeneous_X (ZMod 2) 0).mul (isHomogeneous_X (ZMod 2) 1))

private noncomputable local instance instExdRingGraded :
    GradedAlgebra
      (TauCeti.GradedAlgebra.quotientPiece
        (MvPolynomial.homogeneousSubmodule (Fin 2) (ZMod 2)) ExdRelIdeal) :=
  TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece _ _ exdRelIdeal_isHomogeneous

private lemma exdRelIdeal_support_ge_two {f : ExdPoly} (hf : f ∈ ExdRelIdeal)
    {e : Fin 2 →₀ ℕ} (he : e ∈ f.support) : 2 ≤ e.degree := by
  rw [ExdRelIdeal_def] at hf
  have hwt := support_weight_ge_of_mem_span (fun _ : Fin 2 ↦ (1 : ℕ)) (D := 2) (fun g hg ↦ ?_)
    hf e he
  · rw [Finsupp.weight_apply] at hwt
    rw [Finsupp.degree_eq_sum, ← Finsupp.sum_fintype e (fun _ c ↦ c) (fun _ ↦ rfl)]
    simpa [smul_eq_mul, mul_one] using hwt
  · rw [Set.mem_singleton_iff.mp hg]
    have h0 : (X (0 : Fin 2) : ExdPoly).IsWeightedHomogeneous (fun _ ↦ 1) 1 :=
      isWeightedHomogeneous_X (ZMod 2) (fun _ ↦ 1) 0
    have h1 : (X (1 : Fin 2) : ExdPoly).IsWeightedHomogeneous (fun _ ↦ 1) 1 :=
      isWeightedHomogeneous_X (ZMod 2) (fun _ ↦ 1) 1
    have h02 : (X (0 : Fin 2) ^ 2 : ExdPoly).IsWeightedHomogeneous (fun _ ↦ 1) 2 := by
      simpa using h0.pow 2
    have h01 : (X (0 : Fin 2) * X 1 : ExdPoly).IsWeightedHomogeneous (fun _ ↦ 1) 2 := by
      simpa using h0.mul h1
    exact ⟨2, le_rfl, h02.sub h01⟩

private lemma exdA_notMem_ideal : exdA ∉ exdIdeal := by
  intro hmem
  rw [exdIdeal_def, Ideal.mem_span_singleton] at hmem
  obtain ⟨u, hu⟩ := hmem
  obtain ⟨U, rfl⟩ := Ideal.Quotient.mk_surjective u
  rw [exdA_def, exdT_def, ← map_mul, Ideal.Quotient.eq, mul_comm] at hu
  let d₀ : Fin 2 →₀ ℕ := Finsupp.single 0 1
  have hU1 : (U * X (1 : Fin 2)).coeff d₀ = 0 := by
    rw [X, coeff_mul_monomial']
    split_ifs with hle
    · have h1 := Finsupp.le_def.mp hle 1
      simp [d₀] at h1
    · rfl
  have hcoeff : (X (0 : Fin 2) - U * X 1).coeff d₀ = 1 := by
    rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, hU1, sub_zero, X, coeff_monomial,
      ite_eq_left_iff.mpr (fun hne ↦ absurd rfl hne)]
  have hsupp : d₀ ∈ (X (0 : Fin 2) - U * X 1).support :=
    MvPolynomial.mem_support_iff.mpr (by rw [hcoeff]; exact one_ne_zero)
  have hge := exdRelIdeal_support_ge_two hu hsupp
  simp [d₀] at hge

private lemma exdRing_normal_form (x : ExdRing) :
    ∃ p₀ p₁ : Polynomial (ZMod 2),
      x = Polynomial.aeval exdT p₀ + exdA * Polynomial.aeval exdT p₁ := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨Polynomial.C a, 0, ?_⟩
    rw [← Ideal.Quotient.mkₐ_eq_mk (ZMod 2) ExdRelIdeal, ← MvPolynomial.algebraMap_eq,
      AlgHom.commutes]
    simp
  | add p q ihp ihq =>
    obtain ⟨p₀, p₁, hp⟩ := ihp
    obtain ⟨q₀, q₁, hq⟩ := ihq
    refine ⟨p₀ + q₀, p₁ + q₁, ?_⟩
    rw [map_add, hp, hq, map_add, map_add, mul_add]
    ring
  | mul_X p i ih =>
    obtain ⟨p₀, p₁, hp⟩ := ih
    rw [map_mul, hp]
    fin_cases i <;> dsimp
    · refine ⟨0, p₀ + Polynomial.X * p₁, ?_⟩
      rw [← exdA_def]
      calc (Polynomial.aeval exdT p₀ + exdA * Polynomial.aeval exdT p₁) * exdA
          = exdA * Polynomial.aeval exdT p₀ + exdA ^ 2 * Polynomial.aeval exdT p₁ := by ring
        _ = exdA * Polynomial.aeval exdT p₀ + exdA * (exdT * Polynomial.aeval exdT p₁) := by
            rw [exdA_sq]; ring
        _ = Polynomial.aeval exdT 0 +
            exdA * Polynomial.aeval exdT (p₀ + Polynomial.X * p₁) := by
            simp only [map_zero, zero_add, map_add, map_mul, Polynomial.aeval_X]
            ring
    · refine ⟨p₀ * Polynomial.X, p₁ * Polynomial.X, ?_⟩
      rw [← exdT_def]
      simp only [map_mul, Polynomial.aeval_X]
      ring

private noncomputable def exdEv0 : ExdRing →+* Polynomial (ZMod 2) :=
  liftQuotientEval {X 0 ^ 2 - X 0 * X 1}
    (Polynomial.C.comp (RingHom.id (ZMod 2))) ![0, Polynomial.X] fun g hg ↦ by
      rw [Set.mem_singleton_iff.mp hg]
      simp

private noncomputable def exdEv1 : ExdRing →+* Polynomial (ZMod 2) :=
  liftQuotientEval {X 0 ^ 2 - X 0 * X 1}
    (Polynomial.C.comp (RingHom.id (ZMod 2))) ![Polynomial.X, Polynomial.X] fun g hg ↦ by
      rw [Set.mem_singleton_iff.mp hg]
      simp [sq]

private lemma exdEv0_algebraMap (a : ZMod 2) :
    exdEv0 (algebraMap (ZMod 2) ExdRing a) = Polynomial.C a := by
  have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases hz2 a with rfl | rfl <;> simp

private lemma exdEv1_algebraMap (a : ZMod 2) :
    exdEv1 (algebraMap (ZMod 2) ExdRing a) = Polynomial.C a := by
  have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases hz2 a with rfl | rfl <;> simp

private lemma exdEv0_aeval (q : Polynomial (ZMod 2)) :
    exdEv0 (Polynomial.aeval exdT q) = q := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial n a =>
    simp only [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
      Polynomial.aeval_X]
    have ht : exdEv0 exdT = Polynomial.X := liftQuotientEval_mk_X _ _ _ _ 1
    rw [exdEv0_algebraMap, ht]

private lemma exdEv1_aeval (q : Polynomial (ZMod 2)) :
    exdEv1 (Polynomial.aeval exdT q) = q := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial n a =>
    simp only [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
      Polynomial.aeval_X]
    have ht : exdEv1 exdT = Polynomial.X := liftQuotientEval_mk_X _ _ _ _ 1
    rw [exdEv1_algebraMap, ht]

private lemma exd_inj_ev {x : ExdRing} (h0 : exdEv0 x = 0) (h1 : exdEv1 x = 0) : x = 0 := by
  obtain ⟨p₀, p₁, rfl⟩ := exdRing_normal_form x
  have ha0 : exdEv0 exdA = 0 := liftQuotientEval_mk_X _ _ _ _ 0
  have ha1 : exdEv1 exdA = Polynomial.X := liftQuotientEval_mk_X _ _ _ _ 0
  rw [map_add, map_mul, ha0, zero_mul, add_zero, exdEv0_aeval] at h0
  subst h0
  rw [map_add, map_mul, ha1, exdEv1_aeval, exdEv1_aeval, zero_add, mul_eq_zero] at h1
  rcases h1 with hX | hp1
  · exact absurd hX Polynomial.X_ne_zero
  · subst hp1; simp

private lemma exd_isReduced {x : ExdRing} {n : ℕ} (hx : x ^ n = 0) : x = 0 := by
  have h0 : exdEv0 x = 0 := eq_zero_of_pow_eq_zero (by rw [← map_pow, hx, map_zero])
  have h1 : exdEv1 x = 0 := eq_zero_of_pow_eq_zero (by rw [← map_pow, hx, map_zero])
  exact exd_inj_ev h0 h1

private lemma exd_mul_t_pow_eq_zero {x : ExdRing} (k : ℕ) (hx : x * exdT ^ k = 0) : x = 0 := by
  have ht0 : exdEv0 exdT = Polynomial.X := liftQuotientEval_mk_X _ _ _ _ 1
  have ht1 : exdEv1 exdT = Polynomial.X := liftQuotientEval_mk_X _ _ _ _ 1
  have h0 : exdEv0 x = 0 := by
    have := congr_arg exdEv0 hx
    rw [map_mul, map_pow, ht0, map_zero, mul_eq_zero] at this
    exact this.resolve_right (pow_ne_zero k Polynomial.X_ne_zero)
  have h1 : exdEv1 x = 0 := by
    have := congr_arg exdEv1 hx
    rw [map_mul, map_pow, ht1, map_zero, mul_eq_zero] at this
    exact this.resolve_right (pow_ne_zero k Polynomial.X_ne_zero)
  exact exd_inj_ev h0 h1

private lemma exdRing_deg_one_form {y : ExdRing}
    (hy : y ∈ TauCeti.GradedAlgebra.quotientPiece
      (MvPolynomial.homogeneousSubmodule (Fin 2) (ZMod 2)) ExdRelIdeal 1) :
    ∃ c₀ c : ZMod 2, y = c₀ • exdA + c • exdT := by
  obtain ⟨p, hp, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp hy
  rw [MvPolynomial.homogeneousSubmodule_one_eq_span_X] at hp
  have hlin : ∀ q ∈ Submodule.span (ZMod 2) (Set.range (X : Fin 2 → ExdPoly)),
      ∃ c₀ c : ZMod 2, q = c₀ • X 0 + c • X 1 := by
    intro q hq
    induction hq using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      fin_cases i
      · exact ⟨1, 0, by simp⟩
      · exact ⟨0, 1, by simp⟩
    | zero => exact ⟨0, 0, by simp⟩
    | add p q _ _ ihp ihq =>
      obtain ⟨a₁, b₁, hp'⟩ := ihp
      obtain ⟨a₂, b₂, hq'⟩ := ihq
      refine ⟨a₁ + a₂, b₁ + b₂, ?_⟩
      rw [hp', hq']
      simp only [add_smul]
      abel
    | smul r p _ ihp =>
      obtain ⟨a, b, hp'⟩ := ihp
      refine ⟨r * a, r * b, ?_⟩
      rw [hp']
      simp only [smul_add, smul_smul]
  obtain ⟨c₀, c, rfl⟩ := hlin p hp
  refine ⟨c₀, c, ?_⟩
  simp only [← Ideal.Quotient.mkₐ_eq_mk (ZMod 2) ExdRelIdeal, map_add, map_smul]
  simp only [Ideal.Quotient.mkₐ_eq_mk, exdA_def, exdT_def]

private lemma exd_mem_span_at_pow {d : ℕ} {y : ExdRing}
    (hy : y ∈ TauCeti.GradedAlgebra.quotientPiece
      (MvPolynomial.homogeneousSubmodule (Fin 2) (ZMod 2)) ExdRelIdeal d) :
    y ∈ Ideal.span {exdA, exdT} ^ d := by
  obtain ⟨p, hp, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp hy
  clear hy
  rw [← MvPolynomial.weightedHomogeneousSubmodule_one,
    MvPolynomial.mem_weightedHomogeneousSubmodule] at hp
  induction hp using MvPolynomial.IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add f g _ _ ihf ihg =>
    rw [map_add]
    exact (Ideal.span {exdA, exdT} ^ d).add_mem ihf ihg
  | monomial e r he =>
    have hdeg : e 0 + e 1 = d := by
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp),
        Fin.sum_univ_two] at he
      simpa [smul_eq_mul, mul_one] using he
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ by simp), Fin.prod_univ_two,
      map_mul, map_mul, map_pow, map_pow, ← exdA_def, ← exdT_def, ← hdeg]
    refine (Ideal.span {exdA, exdT} ^ (e 0 + e 1)).mul_mem_left _ ?_
    rw [pow_add]
    refine Ideal.mul_mem_mul ?_ ?_
    · exact Ideal.pow_mem_pow (Ideal.subset_span (by simp)) (e 0)
    · exact Ideal.pow_mem_pow (Ideal.subset_span (by simp)) (e 1)

private lemma exd_span_at_pow_le {m : ℕ} (hm : 1 ≤ m) :
    Ideal.span {exdA, exdT} ^ m ≤ Ideal.span {exdT ^ (m - 1)} := by
  have hstep : ∀ k : ℕ, Ideal.span {exdA, exdT} ^ (k + 1) ≤
      Ideal.span {exdA * exdT ^ k, exdT ^ (k + 1)} := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ]
      refine (Ideal.mul_mono_left ih).trans ?_
      rw [Submodule.mul_le]
      intro u hu v hv
      rw [Ideal.mem_span_pair] at hu hv
      obtain ⟨r₁, r₂, rfl⟩ := hu
      obtain ⟨s₁, s₂, rfl⟩ := hv
      have h1 : exdA * exdT ^ k * exdA ∈ Ideal.span {exdA * exdT ^ (k + 1), exdT ^ (k + 2)} := by
        have : exdA * exdT ^ k * exdA = exdA ^ 2 * exdT ^ k := by ring
        rw [this, exdA_sq, show exdA * exdT * exdT ^ k = exdA * exdT ^ (k + 1) by ring]
        exact Ideal.subset_span (by simp)
      have h2 : exdA * exdT ^ k * exdT ∈ Ideal.span {exdA * exdT ^ (k + 1), exdT ^ (k + 2)} := by
        rw [show exdA * exdT ^ k * exdT = exdA * exdT ^ (k + 1) by ring]
        exact Ideal.subset_span (by simp)
      have h3 : exdT ^ (k + 1) * exdA ∈ Ideal.span {exdA * exdT ^ (k + 1), exdT ^ (k + 2)} := by
        rw [mul_comm]
        exact Ideal.subset_span (by simp)
      have h4 : exdT ^ (k + 1) * exdT ∈ Ideal.span {exdA * exdT ^ (k + 1), exdT ^ (k + 2)} := by
        rw [← pow_succ]
        exact Ideal.subset_span (by simp)
      have hexp : (r₁ * (exdA * exdT ^ k) + r₂ * exdT ^ (k + 1)) * (s₁ * exdA + s₂ * exdT) =
          (r₁ * s₁) * (exdA * exdT ^ k * exdA) + (r₁ * s₂) * (exdA * exdT ^ k * exdT) +
          (r₂ * s₁) * (exdT ^ (k + 1) * exdA) + (r₂ * s₂) * (exdT ^ (k + 1) * exdT) := by ring
      rw [hexp]
      refine Ideal.add_mem _ (Ideal.add_mem _ (Ideal.add_mem _ ?_ ?_) ?_) ?_
      · exact Ideal.mul_mem_left _ _ h1
      · exact Ideal.mul_mem_left _ _ h2
      · exact Ideal.mul_mem_left _ _ h3
      · exact Ideal.mul_mem_left _ _ h4
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  refine (hstep k).trans (Ideal.span_le.mpr fun g hg ↦ ?_)
  rcases hg with rfl | rfl
  · rw [Nat.succ_sub_one]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
  · rw [Nat.succ_sub_one, pow_succ']
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)

private lemma exd_mem_pow_of_support_gt {m : ℕ} (hm : 1 ≤ m) {z : ExdRing}
    (hz : ∀ d ≤ m, (DirectSum.decompose
      (TauCeti.GradedAlgebra.quotientPiece
        (MvPolynomial.homogeneousSubmodule (Fin 2) (ZMod 2)) ExdRelIdeal) z d : ExdRing) = 0) :
    z ∈ exdIdeal ^ m := by
  classical
  let ℛ := TauCeti.GradedAlgebra.quotientPiece
    (MvPolynomial.homogeneousSubmodule (Fin 2) (ZMod 2)) ExdRelIdeal
  rw [← DirectSum.sum_support_decompose ℛ z]
  refine (exdIdeal ^ m).sum_mem fun d hd ↦ ?_
  have hgt : m < d := by
    by_contra hle
    exact (DFinsupp.mem_support_iff.mp hd) (Subtype.ext (hz d (Nat.le_of_not_lt hle)))
  have hmem_at := exd_mem_span_at_pow (DirectSum.decompose ℛ z d).2
  have hle : Ideal.span {exdA, exdT} ^ d ≤ exdIdeal ^ m :=
    (exd_span_at_pow_le (by omega : 1 ≤ d)).trans (Ideal.span_le.mpr fun g hg ↦ by
      rw [SetLike.mem_coe, Set.mem_singleton_iff.mp hg, exdIdeal_def, Ideal.span_singleton_pow,
        Ideal.mem_span_singleton]
      have hpow : exdT ^ (d - 1) = exdT ^ (d - 1 - m) * exdT ^ m := by
        rw [← pow_add, Nat.sub_add_cancel (by omega : m ≤ d - 1)]
      exact ⟨exdT ^ (d - 1 - m), by rw [hpow, mul_comm]⟩)
  exact hle hmem_at

private lemma exd_hom_pow_mem {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) {y : ExdRing}
    (hy_deg : y ∈ TauCeti.GradedAlgebra.quotientPiece
      (MvPolynomial.homogeneousSubmodule (Fin 2) (ZMod 2)) ExdRelIdeal m)
    (hy_pow : y ^ n ∈ exdIdeal ^ (m * n)) :
    y ∈ exdIdeal ^ m := by
  let ℛ := TauCeti.GradedAlgebra.quotientPiece
    (MvPolynomial.homogeneousSubmodule (Fin 2) (ZMod 2)) ExdRelIdeal
  have hy_span : y ∈ Ideal.span {exdT ^ (m - 1)} :=
    exd_span_at_pow_le hm (exd_mem_span_at_pow hy_deg)
  rw [Ideal.mem_span_singleton] at hy_span
  obtain ⟨q, hq⟩ := hy_span
  have hhom_T : exdT ∈ ℛ 1 := TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _
    (MvPolynomial.isHomogeneous_X _ 1)
  have hTm1 : exdT ^ (m - 1) ∈ ℛ (m - 1) := by
    have hpow := SetLike.pow_mem_graded (m - 1) hhom_T
    rwa [smul_eq_mul, mul_one] at hpow
  let α : ExdRing := (DirectSum.decompose ℛ q 1 : ExdRing)
  have hα_deg : α ∈ ℛ 1 := (DirectSum.decompose ℛ q 1).2
  have hy_eq : y = α * exdT ^ (m - 1) := by
    have hq' : y = q * exdT ^ (m - 1) := hq.trans (mul_comm _ _)
    have hproj := congr_arg (fun z : ExdRing ↦ (DirectSum.decompose ℛ z m : ExdRing)) hq'
    have hq_mul : (DirectSum.decompose ℛ (q * exdT ^ (m - 1)) (1 + (m - 1)) : ExdRing) =
        α * exdT ^ (m - 1) := DirectSum.coe_decompose_mul_add_of_right_mem ℛ hTm1
    rw [show 1 + (m - 1) = m by omega] at hq_mul
    rw [DirectSum.decompose_of_mem_same ℛ hy_deg, hq_mul] at hproj
    exact hproj
  rw [hy_eq, mul_pow, ← pow_mul, exdIdeal_def, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton] at hy_pow
  obtain ⟨w, hw⟩ := hy_pow
  have hmn : m * n = n + (m - 1) * n := by
    calc m * n = ((m - 1) + 1) * n := by rw [Nat.sub_add_cancel hm]
      _ = n + (m - 1) * n := by ring
  have hsub : (α ^ n - w * exdT ^ n) * exdT ^ ((m - 1) * n) = 0 := by
    rw [sub_mul, hw, mul_assoc, ← pow_add, ← hmn, mul_comm (exdT ^ (m * n)) w, sub_self]
  have hα_pow : α ^ n = w * exdT ^ n := sub_eq_zero.mp (exd_mul_t_pow_eq_zero _ hsub)
  obtain ⟨c₀, c, hα_eq⟩ := exdRing_deg_one_form hα_deg
  have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases hz2 c₀ with rfl | rfl
  · rw [zero_smul, zero_add] at hα_eq
    rw [hy_eq, hα_eq, Algebra.smul_def, mul_assoc, ← pow_succ', Nat.sub_add_cancel hm,
      exdIdeal_def, Ideal.span_singleton_pow]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
  · exfalso
    rw [one_smul] at hα_eq
    have hTn : exdT ^ n ∈ ℛ n := by
      have hpow := SetLike.pow_mem_graded n hhom_T
      rwa [smul_eq_mul, mul_one] at hpow
    have hαn_deg : (exdA + c • exdT) ^ n ∈ ℛ n := by
      have hmem1 : exdA + c • exdT ∈ ℛ 1 := by rw [← hα_eq]; exact hα_deg
      have hpow := SetLike.pow_mem_graded n hmem1
      rwa [smul_eq_mul, mul_one] at hpow
    have hw_eq : (exdA + c • exdT) ^ n = w * exdT ^ n := by rw [← hα_eq, hα_pow]
    have hproj := congr_arg (fun z : ExdRing ↦ (DirectSum.decompose ℛ z n : ExdRing)) hw_eq
    have hw_mul : (DirectSum.decompose ℛ (w * exdT ^ n) (0 + n) : ExdRing) =
        (DirectSum.decompose ℛ w 0 : ExdRing) * exdT ^ n :=
      DirectSum.coe_decompose_mul_add_of_right_mem ℛ hTn
    rw [zero_add] at hw_mul
    rw [DirectSum.decompose_of_mem_same ℛ hαn_deg, hw_mul] at hproj
    have hw0_bot : (DirectSum.decompose ℛ w 0 : ExdRing) ∈ (⊥ : Subalgebra (ZMod 2) ExdRing) :=
      ((mvPolynomial_isStandardGraded (Fin 2) (ZMod 2)).quotient exdRelIdeal_isHomogeneous).1 _
        (DirectSum.decompose ℛ w 0).2
    obtain ⟨d, hd⟩ := Algebra.mem_bot.mp hw0_bot
    rw [← hd, ← Algebra.smul_def] at hproj
    have hn0 : n ≠ 0 := by omega
    rcases hz2 d with rfl | rfl
    · rw [zero_smul] at hproj
      have hzero : exdA + c • exdT = 0 := exd_isReduced hproj
      have hmem : exdA ∈ exdIdeal := by
        have h1 : exdA = -(c • exdT) := eq_neg_of_add_eq_zero_left hzero
        rw [h1, exdIdeal_def, Algebra.smul_def]
        exact Submodule.neg_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl))
      exact exdA_notMem_ideal hmem
    · rw [one_smul] at hproj
      rcases hz2 c with rfl | rfl
      · rw [zero_smul, add_zero] at hproj
        have h0 := congr_arg exdEv0 hproj
        have ha0 : exdEv0 exdA = 0 := liftQuotientEval_mk_X _ _ _ _ 0
        have ht0 : exdEv0 exdT = Polynomial.X := liftQuotientEval_mk_X _ _ _ _ 1
        rw [map_pow, map_pow, ha0, ht0, zero_pow hn0] at h0
        exact pow_ne_zero n Polynomial.X_ne_zero h0.symm
      · rw [one_smul] at hproj
        have h1 := congr_arg exdEv1 hproj
        have ha1 : exdEv1 exdA = Polynomial.X := liftQuotientEval_mk_X _ _ _ _ 0
        have ht1 : exdEv1 exdT = Polynomial.X := liftQuotientEval_mk_X _ _ _ _ 1
        rw [map_pow, map_add, map_pow, ha1, ht1] at h1
        have h2X : (Polynomial.X + Polynomial.X : Polynomial (ZMod 2)) = 0 := by
          have h2p : (2 : Polynomial (ZMod 2)) = 0 := by
            rw [show (2 : Polynomial (ZMod 2)) = (1 : Polynomial (ZMod 2)) + 1 from
                one_add_one_eq_two.symm,
              ← map_one Polynomial.C, ← map_add, show (1 + 1 : ZMod 2) = 0 from rfl, map_zero]
          rw [← two_mul, h2p, zero_mul]
        rw [h2X, zero_pow hn0] at h1
        exact pow_ne_zero n Polynomial.X_ne_zero h1.symm

private lemma exd_minDeg_ge_of_pow_mem {m n : ℕ} (hn : 1 ≤ n) {b : ExdRing} (hb : b ≠ 0)
    (hpow : b ^ n ∈ exdIdeal ^ (m * n)) :
    ∃ db : ℕ, m ≤ db ∧ (DirectSum.decompose
      (TauCeti.GradedAlgebra.quotientPiece
        (MvPolynomial.homogeneousSubmodule (Fin 2) (ZMod 2)) ExdRelIdeal)
      b db : ExdRing) ≠ 0 ∧
      ∀ d < db, (DirectSum.decompose
        (TauCeti.GradedAlgebra.quotientPiece
          (MvPolynomial.homogeneousSubmodule (Fin 2) (ZMod 2)) ExdRelIdeal)
        b d : ExdRing) = 0 := by
  let ℛ := TauCeti.GradedAlgebra.quotientPiece
    (MvPolynomial.homogeneousSubmodule (Fin 2) (ZMod 2)) ExdRelIdeal
  obtain ⟨db, hdb_ne, hdb_lt⟩ := exists_minDegree_component ℛ hb
  refine ⟨db, ?_, hdb_ne, hdb_lt⟩
  by_contra hblt
  have hblt' : db < m := Nat.lt_of_not_le hblt
  let bstar : ExdRing := (DirectSum.decompose ℛ b db : ExdRing)
  have hhom_T : exdT ∈ ℛ 1 := TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _
    (MvPolynomial.isHomogeneous_X _ 1)
  have hI_hom : exdIdeal.IsHomogeneous ℛ := Ideal.isHomogeneous_span_singleton _ ⟨1, hhom_T⟩
  have hImn_hom : (exdIdeal ^ (m * n)).IsHomogeneous ℛ :=
    isHomogeneous_ideal_pow ℛ hI_hom (m * n)
  have hpow_mem : bstar ^ n ∈ exdIdeal ^ (m * n) := by
    rw [← (coe_decompose_pow_min ℛ hdb_lt n).2]
    exact hImn_hom.mem_iff.mp hpow (n * db)
  rw [exdIdeal_def, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hpow_mem
  obtain ⟨q, hq⟩ := hpow_mem
  have hTmn : exdT ^ (m * n) ∈ ℛ (m * n) := by
    have hp := SetLike.pow_mem_graded (m * n) hhom_T
    rwa [smul_eq_mul, mul_one] at hp
  have hbstar_deg : bstar ^ n ∈ ℛ (n * db) := by
    have hp := SetLike.pow_mem_graded n (DirectSum.decompose ℛ b db).2
    rwa [smul_eq_mul] at hp
  have hproj := congr_arg (fun z : ExdRing ↦ (DirectSum.decompose ℛ z (n * db) : ExdRing)) hq
  rw [DirectSum.decompose_of_mem_same ℛ hbstar_deg,
    DirectSum.coe_decompose_mul_of_left_mem_of_not_le ℛ hTmn
      (by nlinarith : ¬ m * n ≤ n * db)] at hproj
  exact hdb_ne (exd_isReduced hproj)

private lemma exd_sharp_pow_eq_pow {m : ℕ} (hm : 1 ≤ m) :
    idealSharp (exdIdeal ^ m) = exdIdeal ^ m := by
  classical
  refine le_antisymm (fun x hx ↦ ?_) (le_idealSharp _)
  by_cases hx0 : x = 0
  · subst hx0; exact (exdIdeal ^ m).zero_mem
  let ℛ := TauCeti.GradedAlgebra.quotientPiece
    (MvPolynomial.homogeneousSubmodule (Fin 2) (ZMod 2)) ExdRelIdeal
  obtain ⟨d₀, hd₀_ne, hd₀_lt⟩ := exists_minDegree_component ℛ hx0
  rcases lt_trichotomy d₀ m with hlt | rfl | hgt
  · exfalso
    obtain ⟨t, n, hn_pos, ht, hxt⟩ := idealSharp_exists_common_pow hx
    have hdeg_ge : ∀ b ∈ t, GradedRing.proj ℛ d₀ b = 0 := fun b hb ↦ by
      obtain ⟨hb_ne, hb_pow⟩ := ht b hb
      rw [← pow_mul] at hb_pow
      obtain ⟨db, hbm, _, hdb_lt⟩ := exd_minDeg_ge_of_pow_mem hn_pos hb_ne hb_pow
      rw [GradedRing.proj_apply]
      exact hdb_lt d₀ (lt_of_lt_of_le hlt hbm)
    have hproj_x : GradedRing.proj ℛ d₀ x = (t.map (GradedRing.proj ℛ d₀)).sum := by
      rw [hxt, map_list_sum]
    have hsum0 : (t.map (GradedRing.proj ℛ d₀)).sum = 0 := by
      clear hxt hproj_x ht
      induction t with
      | nil => simp
      | cons a l ih =>
        rw [List.map_cons, List.sum_cons, hdeg_ge a List.mem_cons_self, zero_add]
        exact ih (fun b hb ↦ hdeg_ge b (List.mem_cons_of_mem a hb))
    rw [hsum0, GradedRing.proj_apply] at hproj_x
    exact hd₀_ne hproj_x
  · let x_d₀ : ExdRing := (DirectSum.decompose ℛ x d₀ : ExdRing)
    have hhi : x - x_d₀ ∈ exdIdeal ^ d₀ := by
      refine exd_mem_pow_of_support_gt hm fun d hd ↦ ?_
      rcases lt_or_eq_of_le hd with hlt | rfl
      · rw [DirectSum.decompose_sub, DirectSum.sub_apply, Submodule.coe_sub, hd₀_lt d hlt,
          DirectSum.decompose_of_mem_ne ℛ (DirectSum.decompose ℛ x d₀).2 (ne_of_gt hlt)]
        simp
      · rw [DirectSum.decompose_sub, DirectSum.sub_apply, Submodule.coe_sub,
          DirectSum.decompose_of_mem_same ℛ (DirectSum.decompose ℛ x d).2, sub_self]
    have hxd₀_mem : x_d₀ ∈ exdIdeal ^ d₀ := by
      obtain ⟨t, n, hn_pos, ht, hxt⟩ := idealSharp_exists_common_pow hx
      have hhom_T : exdT ∈ ℛ 1 := TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _
        (MvPolynomial.isHomogeneous_X _ 1)
      have hI_hom : exdIdeal.IsHomogeneous ℛ := Ideal.isHomogeneous_span_singleton _ ⟨1, hhom_T⟩
      have hImn_hom : (exdIdeal ^ (d₀ * n)).IsHomogeneous ℛ :=
        isHomogeneous_ideal_pow ℛ hI_hom (d₀ * n)
      have hterm_mem : ∀ y ∈ t.map (GradedRing.proj ℛ d₀), y ∈ exdIdeal ^ d₀ := fun y hy ↦ by
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
        obtain ⟨hb_ne, hb_pow⟩ := ht b hb
        rw [← pow_mul] at hb_pow
        obtain ⟨db, hbm, _, hdb_lt⟩ := exd_minDeg_ge_of_pow_mem hn_pos hb_ne hb_pow
        rw [GradedRing.proj_apply]
        rcases eq_or_lt_of_le hbm with rfl | hgt_b
        · refine exd_hom_pow_mem hm hn_pos (DirectSum.decompose ℛ b d₀).2 ?_
          rw [← (coe_decompose_pow_min ℛ hdb_lt n).2]
          exact hImn_hom.mem_iff.mp hb_pow (n * d₀)
        · rw [hdb_lt d₀ hgt_b]
          exact (exdIdeal ^ d₀).zero_mem
      have hproj_x : x_d₀ = (t.map (GradedRing.proj ℛ d₀)).sum := by
        have h := congr_arg (GradedRing.proj ℛ d₀) hxt
        rwa [GradedRing.proj_apply, map_list_sum] at h
      rw [hproj_x]
      exact list_sum_mem_of_mem _ hterm_mem
    simpa using (exdIdeal ^ d₀).add_mem hxd₀_mem hhi
  · refine exd_mem_pow_of_support_gt hm fun d hd ↦ ?_
    exact hd₀_lt d (Nat.lt_of_le_of_lt hd hgt)

private lemma exd_boxedSharp_pow_eq_pow {m : ℕ} (hm : 1 ≤ m) :
    idealBoxedSharp (exdIdeal ^ m) = exdIdeal ^ m := by
  have hiter : ∀ ℓ : ℕ, idealSharpIter (exdIdeal ^ m) ℓ = exdIdeal ^ m := fun ℓ ↦ by
    induction ℓ with
    | zero => rw [idealSharpIter_zero]
    | succ ℓ ih => rw [idealSharpIter_succ, ih, exd_sharp_pow_eq_pow hm]
  refine le_antisymm (fun x hx ↦ ?_) (le_idealBoxedSharp _)
  obtain ⟨ℓ, hℓ⟩ := mem_idealBoxedSharp_iff.mp hx
  rwa [hiter ℓ] at hℓ

/-- In `ExdRing`, `a ∉ I^♮`. -/
theorem exd_a_notMem_naturalClosure : exdA ∉ idealNaturalClosure exdIdeal := by
  intro ha_mem
  rw [mem_idealNaturalClosure_iff] at ha_mem
  obtain ⟨m, hm, ham⟩ := ha_mem
  rw [exd_boxedSharp_pow_eq_pow hm] at ham
  have ha_sharp : exdA ∈ idealSharp exdIdeal := mem_idealSharp_of_pow_mem hm ham
  rw [← pow_one exdIdeal, exd_sharp_pow_eq_pow le_rfl, pow_one] at ha_sharp
  exact exdA_notMem_ideal ha_sharp

end ExdLocalGraded

/-- In `ExdRing`, `a ∈ \overline{I}`. -/
theorem exd_a_mem_integralClosure : exdA ∈ exdIdeal.integralClosureIdeal := by
  rw [Ideal.mem_integralClosureIdeal_iff_isIntegralOverIdeal, Ideal.isIntegralOverIdeal_iff]
  refine ⟨1, fun k ↦ if k = 0 then exdT else 0, fun k hk ↦ ?_, ?_⟩
  · dsimp only
    split_ifs with hk0
    · subst hk0
      rw [zero_add, pow_one, exdIdeal_def]
      exact Ideal.subset_span rfl
    · exact Ideal.zero_mem _
  · rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [↓reduceIte, one_ne_zero, Nat.sub_zero, pow_one, Nat.sub_self, pow_zero,
      zero_mul, add_zero]
    rw [exdA_sq, mul_comm exdT exdA]
    have h2 : ∀ z : ExdRing, z + z = 0 := fun z ↦ by
      rw [← two_smul (ZMod 2) z, show (2 : ZMod 2) = 0 from rfl, zero_smul]
    exact h2 (exdA * exdT)

/-- In `ExdRing`, `I^♮ < \overline{I}`. -/
theorem exd_strict : idealNaturalClosure exdIdeal < exdIdeal.integralClosureIdeal :=
  lt_of_le_of_ne (idealNaturalClosure_le_integralClosureIdeal exdIdeal) fun hEq ↦
    exd_a_notMem_naturalClosure (hEq ▸ exd_a_mem_integralClosure)

end Exd

/-- Strict containment summary: each of the four inclusions in
`I ≤ I^# ≤ I^{⊞} ≤ I^♮ ≤ \overline{I}` can be strict. -/
theorem strict_containment_chain :
    (∃ (R₁ : Type) (_ : CommRing R₁) (I₁ : Ideal R₁), I₁ < idealSharp I₁) ∧
    (∃ (R₂ : Type) (_ : CommRing R₂) (I₂ : Ideal R₂), idealSharp I₂ < idealBoxedSharp I₂) ∧
    (∃ (R₃ : Type) (_ : CommRing R₃) (I₃ : Ideal R₃),
      idealBoxedSharp I₃ < idealNaturalClosure I₃) ∧
    (∃ (R₄ : Type) (_ : CommRing R₄) (I₄ : Ideal R₄),
      idealNaturalClosure I₄ < I₄.integralClosureIdeal) :=
  ⟨⟨MvPolynomial (Fin 2) ℂ, inferInstance, exaIdeal, exa_strict⟩,
   ⟨ExbRing, inferInstance, exbIdeal, exb_strict.2⟩,
   ⟨ExcRing, inferInstance, excIdeal, exc_strict⟩,
   ⟨ExdRing, inferInstance, exdIdeal, exd_strict⟩⟩

end Papers.arxiv_2210_11979
