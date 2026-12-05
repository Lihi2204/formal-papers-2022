module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. A. Tlyustangelov, "Proper symmetries of
   3-dimensional continued fractions", arXiv:2205.15384, https://arxiv.org/abs/2205.15384.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.Normal.Defs
public import Papers.arxiv_2205_15384.SymmetryMatrices

import Mathlib.Analysis.Real.Sqrt
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.PowerBasis

/-!
# Palindromic Continued Fraction Without Proper Cyclic Symmetries

This module formalizes the normality obstruction for cyclic symmetries of 3-dimensional algebraic
continued fractions and constructs an explicit palindromic 3-dimensional algebraic continued
fraction over the non-normal totally real quartic field `ℚ(√(4 + √2))` that admits a proper
symmetry (`properSymMatrix 0`) but admits no proper cyclic symmetry (nor any cyclic symmetry),
following Sections 2 and 7 of I. A. Tlyustangelov, *Proper symmetries of 3-dimensional continued
fractions* (`arXiv:2205.15384v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2205_15384.normal_of_exists_isCyclicSymmetry`: any 3-dimensional algebraic
  continued fraction `CF(l) ∈ 𝔄₃` admitting a cyclic symmetry has a normal quartic field
  `ℚ(α, β, γ) / ℚ`.
* `Papers.arxiv_2205_15384.exists_palindromic_not_normal_no_proper_cyclic`: existence of real
  numbers `α, β, γ` and an algebraic continued fraction `CF(l) ∈ 𝔄₃` with `l 0 = ℝ ∙ (1, α, β, γ)`
  whose associated totally real quartic field `ℚ(α, β, γ)` is not normal over `ℚ`, such that
  `CF(l)` is palindromic (and admits a proper symmetry) yet admits no proper cyclic symmetry.

## Source correspondence

* Section 2, Proposition 4 (, lines 305–307):
  `exists_palindromic_not_normal_no_proper_cyclic`.
* Section 7 (, lines 1101–1133):
  `normal_of_exists_isCyclicSymmetry`, `exists_palindromic_not_normal_no_proper_cyclic`.

## Formalization Notes

None.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2205_15384

noncomputable section

/-! ### Normality of `ℚ(α, β, γ) / ℚ` from a cyclic symmetry -/

private theorem range_vec3_eq_triple (α β γ : ℝ) :
    Set.range (![α, β, γ] : Fin 3 → ℝ) = ({α, β, γ} : Set ℝ) := by
  ext x
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨j, rfl⟩
    fin_cases j <;> simp
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩

/-- Any algebraic 3-dimensional continued fraction `CF(l) ∈ 𝔄₃` (with `(1, α, β, γ) ∈ l 0`)
that admits a cyclic symmetry has a normal quartic field `ℚ(α, β, γ) / ℚ`. -/
theorem normal_of_exists_isCyclicSymmetry
    {l : Fin 4 → Submodule ℝ (Fin 4 → ℝ)} (hl : IsAlgebraicCF l)
    {α β γ : ℝ} (hαβγ : (![1, α, β, γ] : Fin 4 → ℝ) ∈ l 0)
    (hcyc : ∃ G : Matrix.GeneralLinearGroup (Fin 4) ℤ, IsCyclicSymmetry hl G) :
    Normal ℚ (IntermediateField.adjoin ℚ ({α, β, γ} : Set ℝ)) := by
  rcases hcyc with ⟨G, hG, hπ_cyc, hπ_supp⟩
  let π : Equiv.Perm (Fin 4) := permOfSym hl ⟨G, hG⟩
  change π.IsCycle at hπ_cyc
  change π.support = Finset.univ at hπ_supp
  obtain ⟨A, hA, hAl⟩ := hl
  let α_vec : Fin 3 → ℝ := ![α, β, γ]
  have hcons : (Fin.cons (1 : ℝ) α_vec : Fin 4 → ℝ) = ![1, α, β, γ] := by
    ext r; fin_cases r <;> rfl
  let K₀ : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ (Set.range α_vec)
  have hK₀_eq : K₀ = IntermediateField.adjoin ℚ ({α, β, γ} : Set ℝ) := by
    dsimp [K₀]
    rw [range_vec3_eq_triple]
  rw [← hK₀_eq]
  obtain ⟨hNF, _, hdeg, ⟨b, hb⟩, ⟨σ, hσ0, hσl⟩⟩ :=
    eigenbasis_of_isHyperbolicGL hA hAl (hcons.symm ▸ hαβγ)
  let _ : NumberField K₀ := hNF
  let _ : FiniteDimensional ℚ K₀ := hNF.to_finiteDimensional
  let w : Fin 4 → (Fin 4 → ℝ) := fun i r ↦ σ i (b r)
  have hb0 : b 0 = 1 := K₀.val.injective (by simpa using hb 0)
  have hw0 : ∀ i : Fin 4, w i 0 = 1 := fun i ↦ by simp [w, hb0]
  have hl_w : ∀ i : Fin 4, l i = Submodule.span ℝ {w i} := by
    intro i
    rw [hσl i]
    congr 1
    rw [Set.singleton_eq_singleton_iff]
    ext r
    refine Fin.cases ?_ (fun j ↦ ?_) r
    · simp [hw0 i]
    · have hbj : ⟨α_vec j, IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩⟩ = b j.succ :=
        K₀.val.injective (by simpa using (hb j.succ).symm)
      simp [w, hbj]
  let K_img : Fin 4 → IntermediateField ℚ ℝ := fun i ↦ (σ i).toRatAlgHom.fieldRange
  have hK_img_zero : K_img 0 = K₀ := by
    have halg : (σ 0).toRatAlgHom = K₀.val := by ext x; simp [hσ0]
    dsimp [K_img]
    rw [halg, IntermediateField.fieldRange_val]
  have hfin_img : ∀ i : Fin 4, Module.finrank ℚ (K_img i) = 4 := fun i ↦ by
    have heqv := (σ i).toRatAlgHom.equivFieldRange
    rw [← LinearEquiv.finrank_eq heqv.toLinearEquiv, hdeg]
  have hFD_img : ∀ i : Fin 4, FiniteDimensional ℚ (K_img i) := fun i ↦
    Module.Finite.equiv (σ i).toRatAlgHom.equivFieldRange.toLinearEquiv
  have hw_mem : ∀ (i r : Fin 4), w i r ∈ K_img i := fun i r ↦ ⟨b r, rfl⟩
  have hstep : ∀ i : Fin 4, K_img (π i) = K_img i := by
    intro i
    have hmap : Submodule.map (glLinearEquiv G).toLinearMap (l i) = l (π i) :=
      map_eq_apply_permOfSym ⟨A, hA, hAl⟩ ⟨G, hG⟩ i
    have hGw_mem : glLinearEquiv G (w i) ∈ l (π i) := by
      rw [← hmap]
      exact Submodule.mem_map_of_mem (by rw [hl_w i]; exact Submodule.subset_span rfl)
    rw [hl_w (π i), Submodule.mem_span_singleton] at hGw_mem
    rcases hGw_mem with ⟨c, hc⟩
    have hc_ne : c ≠ 0 := by
      intro h0
      rw [h0, zero_smul] at hc
      have hw_zero := (glLinearEquiv G).map_eq_zero_iff.mp hc.symm
      have h10 := congr_fun hw_zero 0
      simp [hw0 i] at h10
    have hGw_in : ∀ r : Fin 4, glLinearEquiv G (w i) r ∈ K_img i := fun r ↦ by
      rw [glLinearEquiv_apply, Matrix.mulVec, dotProduct]
      exact (K_img i).sum_mem fun s _ ↦ (K_img i).mul_mem ((K_img i).intCast_mem _) (hw_mem i s)
    have hc_mem : c ∈ K_img i := by
      have hc0 : c = glLinearEquiv G (w i) 0 := by simpa [hw0 (π i)] using congr_fun hc 0
      rw [hc0]
      exact hGw_in 0
    have hw_pi_mem : ∀ r : Fin 4, w (π i) r ∈ K_img i := fun r ↦ by
      have hcr : c * w (π i) r ∈ K_img i := by
        have hr : c * w (π i) r = glLinearEquiv G (w i) r := congr_fun hc r
        rw [hr]
        exact hGw_in r
      simpa [inv_mul_cancel_left₀ hc_ne] using (K_img i).mul_mem ((K_img i).inv_mem hc_mem) hcr
    have hle : K_img (π i) ≤ K_img i := by
      rintro y ⟨x, rfl⟩
      have hx : x = ∑ r : Fin 4, b.repr x r • b r := (b.sum_repr x).symm
      rw [hx, map_sum]
      refine (K_img i).sum_mem fun r _ ↦ ?_
      change (σ (π i)).toRatAlgHom (b.repr x r • b r) ∈ K_img i
      have hsm : (σ (π i)).toRatAlgHom (b.repr x r • b r) =
          algebraMap ℚ ℝ (b.repr x r) * w (π i) r := by
        rw [Algebra.smul_def, map_mul, AlgHom.commutes]
        rfl
      rw [hsm]
      exact (K_img i).mul_mem ((K_img i).algebraMap_mem _) (hw_pi_mem r)
    have _ : FiniteDimensional ℚ (K_img i) := hFD_img i
    have hsub_eq : (K_img (π i)).toSubalgebra.toSubmodule =
        (K_img i).toSubalgebra.toSubmodule := by
      apply Submodule.eq_of_le_of_finrank_eq hle
      change Module.finrank ℚ (K_img (π i)) = Module.finrank ℚ (K_img i)
      rw [hfin_img (π i), hfin_img i]
    ext z
    exact SetLike.ext_iff.mp hsub_eq z
  have hpow : ∀ m : ℕ, K_img ((π ^ m) 0) = K₀ := by
    intro m
    induction m with
    | zero => simpa using hK_img_zero
    | succ m ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, hstep ((π ^ m) 0), ih]
  have hmove : ∀ j : Fin 4, π j ≠ j := fun j ↦ by
    rw [← Equiv.Perm.mem_support, hπ_supp]
    exact Finset.mem_univ j
  have hall_img : ∀ i : Fin 4, K_img i = K₀ := by
    intro i
    obtain ⟨m, hm⟩ := hπ_cyc.exists_pow_eq (hmove 0) (hmove i)
    rw [← hm, hpow m]
  have hmem_K₀ : ∀ (i : Fin 4) (x : K₀), σ i x ∈ K₀ := fun i x ↦ by
    rw [← hall_img i]
    exact ⟨x, rfl⟩
  let g : Fin 4 → (K₀ ≃ₐ[ℚ] K₀) := fun i ↦
    let f_ring : K₀ →+* K₀ :=
      { toFun := fun x ↦ ⟨σ i x, hmem_K₀ i x⟩
        map_one' := Subtype.ext (σ i).map_one
        map_mul' := fun x y ↦ Subtype.ext ((σ i).map_mul x y)
        map_zero' := Subtype.ext (σ i).map_zero
        map_add' := fun x y ↦ Subtype.ext ((σ i).map_add x y) }
    AlgEquiv.ofBijective f_ring.toRatAlgHom f_ring.toRatAlgHom.bijective
  have hg_coe : ∀ (i : Fin 4) (x : K₀), ((g i x : K₀) : ℝ) = σ i x := fun _ _ ↦ rfl
  let e_aut : Fin 4 ≃ (K₀ ≃ₐ[ℚ] K₀) :=
    { toFun := g
      invFun := fun φ ↦ σ.symm (K₀.val.toRingHom.comp φ.toAlgHom.toRingHom)
      left_inv := fun i ↦ by
        apply σ.injective
        rw [σ.apply_symm_apply]
        ext x
        exact hg_coe i x
      right_inv := fun φ ↦ by
        ext x
        rw [hg_coe]
        have h := σ.apply_symm_apply (K₀.val.toRingHom.comp φ.toAlgHom.toRingHom)
        exact RingHom.congr_fun h x }
  have hcard_aut : Nat.card (K₀ ≃ₐ[ℚ] K₀) = Module.finrank ℚ K₀ := by
    rw [Nat.card_congr e_aut.symm, Nat.card_eq_fintype_card, Fintype.card_fin, hdeg]
  have hGal : IsGalois ℚ K₀ := IsGalois.of_card_aut_eq_finrank ℚ K₀ hcard_aut
  exact hGal.to_normal

/-! ### Explicit non-normal quartic field `ℚ(√(4 + √2))` and counterexample construction -/

private def examplePolyZ : Polynomial ℤ :=
  Polynomial.X ^ 4 - Polynomial.C 8 * Polynomial.X ^ 2 + Polynomial.C 14

private def examplePolyQ : Polynomial ℚ :=
  Polynomial.X ^ 4 - Polynomial.C 8 * Polynomial.X ^ 2 + Polynomial.C 14

private theorem coeff_examplePolyZ (n : ℕ) :
    examplePolyZ.coeff n =
      if n = 0 then 14 else if n = 2 then -8 else if n = 4 then 1 else 0 := by
  simp only [examplePolyZ, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
    Polynomial.coeff_C_mul, Polynomial.coeff_C]
  rcases n with _ | _ | _ | _ | _ | n <;> simp

private theorem natDegree_examplePolyZ : examplePolyZ.natDegree = 4 := by
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro n hn
    rw [coeff_examplePolyZ]
    omega
  · rw [coeff_examplePolyZ]
    decide

private theorem monic_examplePolyZ : examplePolyZ.Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, natDegree_examplePolyZ, coeff_examplePolyZ]
  decide

private theorem map_examplePolyZ_eq :
    examplePolyZ.map (algebraMap ℤ ℚ) = examplePolyQ := by
  simp [examplePolyZ, examplePolyQ, map_ofNat]

private theorem irreducible_examplePolyQ :
    Irreducible examplePolyQ ∧ examplePolyQ.Monic ∧ examplePolyQ.natDegree = 4 := by
  let P : Ideal ℤ := Ideal.span {(2 : ℤ)}
  have hP_prime : P.IsPrime :=
    (Ideal.span_singleton_prime (by decide : (2 : ℤ) ≠ 0)).mpr Int.prime_two
  have heis : examplePolyZ.IsEisensteinAt P := by
    refine monic_examplePolyZ.isEisensteinAt_of_mem_of_notMem hP_prime.ne_top ?_ ?_
    · intro n hn
      rw [natDegree_examplePolyZ] at hn
      rw [coeff_examplePolyZ, Ideal.mem_span_singleton]
      interval_cases n <;> decide
    · rw [coeff_examplePolyZ, sq, Ideal.span_singleton_mul_span_singleton,
        Ideal.mem_span_singleton]
      decide
  have hirrZ : Irreducible examplePolyZ :=
    heis.irreducible hP_prime monic_examplePolyZ.isPrimitive (by rw [natDegree_examplePolyZ]; omega)
  have hirrQ : Irreducible examplePolyQ := by
    rw [← map_examplePolyZ_eq]
    exact (monic_examplePolyZ.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp hirrZ
  have hmonQ : examplePolyQ.Monic := by
    rw [← map_examplePolyZ_eq]
    exact monic_examplePolyZ.map (algebraMap ℤ ℚ)
  have hdegQ : examplePolyQ.natDegree = 4 := by
    rw [← map_examplePolyZ_eq, monic_examplePolyZ.natDegree_map, natDegree_examplePolyZ]
  exact ⟨hirrQ, hmonQ, hdegQ⟩

private theorem rat_sq_ne_seven_and_ne_fourteen :
    (∀ q : ℚ, q ^ 2 ≠ 7) ∧ (∀ q : ℚ, q ^ 2 ≠ 14) := by
  have haux : ∀ (n : ℤ), (7 : ℤ) ∣ n → ¬ (49 : ℤ) ∣ n → ∀ q : ℚ, q ^ 2 ≠ (n : ℚ) := by
    intro n h7 h49 q hq
    have hclear : (q.num : ℚ) ^ 2 = (n : ℚ) * (q.den : ℚ) ^ 2 := by
      have hmul := congr_arg (fun z : ℚ ↦ z * (q.den : ℚ) ^ 2) hq
      have hqd : q * (q.den : ℚ) = q.num := Rat.mul_den_eq_num q
      have hlhs : q ^ 2 * (q.den : ℚ) ^ 2 = (q.num : ℚ) ^ 2 := by
        calc q ^ 2 * (q.den : ℚ) ^ 2 = (q * (q.den : ℚ)) ^ 2 := by ring
          _ = (q.num : ℚ) ^ 2 := by rw [hqd]
      exact hlhs.symm.trans hmul
    have hint : q.num ^ 2 = n * (q.den : ℤ) ^ 2 := by exact_mod_cast hclear
    have hp7 : Prime (7 : ℤ) := Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 7)
    have hdvd_num : (7 : ℤ) ∣ q.num :=
      hp7.dvd_of_dvd_pow (hint ▸ dvd_mul_of_dvd_left h7 _)
    rcases hdvd_num with ⟨k, hk⟩
    rcases h7 with ⟨m, rfl⟩
    have hm7 : ¬ (7 : ℤ) ∣ m := by
      rintro ⟨t, rfl⟩
      exact h49 ⟨t, by ring⟩
    have hcancel : 7 * k ^ 2 = m * (q.den : ℤ) ^ 2 := by
      rw [hk] at hint
      linarith
    have hdvd_mul : (7 : ℤ) ∣ m * (q.den : ℤ) ^ 2 := ⟨k ^ 2, hcancel.symm⟩
    have hdvd_denZ : (7 : ℤ) ∣ (q.den : ℤ) :=
      hp7.dvd_of_dvd_pow ((hp7.dvd_or_dvd hdvd_mul).resolve_left hm7)
    have hdvd_abs : 7 ∣ q.num.natAbs := Int.ofNat_dvd_left.mp ⟨k, hk⟩
    have hdvd_den : 7 ∣ q.den := Int.ofNat_dvd.mp hdvd_denZ
    have hdvd_gcd : 7 ∣ Nat.gcd q.num.natAbs q.den := Nat.dvd_gcd hdvd_abs hdvd_den
    rw [q.reduced] at hdvd_gcd
    exact absurd hdvd_gcd (by decide)
  exact ⟨by simpa using haux 7 (by decide) (by decide),
    by simpa using haux 14 (by decide) (by decide)⟩

private def thetaOne : ℝ := Real.sqrt (4 + Real.sqrt 2)

private def thetaTwo : ℝ := Real.sqrt (4 - Real.sqrt 2)

private theorem theta_props :
    0 < thetaOne ∧ 0 < thetaTwo ∧ thetaTwo < thetaOne ∧
    thetaOne ^ 2 = 4 + Real.sqrt 2 ∧ thetaTwo ^ 2 = 4 - Real.sqrt 2 ∧
    (Real.sqrt 2) ^ 2 = 2 ∧
    examplePolyQ.map (algebraMap ℚ ℝ) =
      (Polynomial.X - Polynomial.C thetaOne) * (Polynomial.X + Polynomial.C thetaOne) *
        ((Polynomial.X - Polynomial.C thetaTwo) * (Polynomial.X + Polynomial.C thetaTwo)) := by
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt2_lt2 : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hsqrt2_sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hθ₁_pos : 0 < thetaOne := Real.sqrt_pos.mpr (by linarith)
  have hθ₂_pos : 0 < thetaTwo := Real.sqrt_pos.mpr (by linarith)
  have hθ₂_lt_θ₁ : thetaTwo < thetaOne :=
    Real.sqrt_lt_sqrt (by linarith) (by linarith)
  have hθ₁_sq : thetaOne ^ 2 = 4 + Real.sqrt 2 := Real.sq_sqrt (by linarith)
  have hθ₂_sq : thetaTwo ^ 2 = 4 - Real.sqrt 2 := Real.sq_sqrt (by linarith)
  refine ⟨hθ₁_pos, hθ₂_pos, hθ₂_lt_θ₁, hθ₁_sq, hθ₂_sq, hsqrt2_sq, ?_⟩
  have h1 : (Polynomial.X - Polynomial.C thetaOne) * (Polynomial.X + Polynomial.C thetaOne) =
      Polynomial.X ^ 2 - Polynomial.C (4 + Real.sqrt 2) := by
    rw [← hθ₁_sq, Polynomial.C_pow]
    ring
  have h2 : (Polynomial.X - Polynomial.C thetaTwo) * (Polynomial.X + Polynomial.C thetaTwo) =
      Polynomial.X ^ 2 - Polynomial.C (4 - Real.sqrt 2) := by
    rw [← hθ₂_sq, Polynomial.C_pow]
    ring
  rw [h1, h2]
  have hmul : (Polynomial.C (4 + Real.sqrt 2) : Polynomial ℝ) *
      Polynomial.C (4 - Real.sqrt 2) = Polynomial.C 14 := by
    rw [← Polynomial.C_mul]
    congr 1
    nlinarith [hsqrt2_sq]
  have hadd : (Polynomial.C (4 + Real.sqrt 2) : Polynomial ℝ) +
      Polynomial.C (4 - Real.sqrt 2) = Polynomial.C 8 := by
    rw [← Polynomial.C_add]
    congr 1
    ring
  have hmapR : examplePolyQ.map (algebraMap ℚ ℝ) =
      Polynomial.X ^ 4 - Polynomial.C 8 * Polynomial.X ^ 2 + Polynomial.C 14 := by
    ext n
    simp [examplePolyQ]
  rw [hmapR, ← hmul, ← hadd]
  ring

private theorem aeval_theta_roots :
    Polynomial.aeval thetaOne examplePolyQ = 0 ∧
    Polynomial.aeval (-thetaOne) examplePolyQ = 0 ∧
    Polynomial.aeval thetaTwo examplePolyQ = 0 ∧
    Polynomial.aeval (-thetaTwo) examplePolyQ = 0 := by
  have hfac := theta_props.2.2.2.2.2.2
  have heval : ∀ r : ℝ,
      Polynomial.aeval r examplePolyQ =
        (r - thetaOne) * (r + thetaOne) * ((r - thetaTwo) * (r + thetaTwo)) := fun r ↦ by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, hfac]
    simp
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [heval] <;> ring

private theorem no_rat_quartic_sq_eq_fourteen
    (hrel_rad : ∀ d₀ d₁ d₂ d₃ : ℚ,
      (d₀ : ℝ) + (d₁ : ℝ) * Real.sqrt 2 + (d₂ : ℝ) * thetaOne +
        (d₃ : ℝ) * (Real.sqrt 2 * thetaOne) = 0 →
        d₀ = 0 ∧ d₁ = 0 ∧ d₂ = 0 ∧ d₃ = 0)
    (a b c d : ℚ) :
    (((a : ℝ) + (b : ℝ) * Real.sqrt 2) +
      ((c : ℝ) + (d : ℝ) * Real.sqrt 2) * thetaOne) ^ 2 ≠ 14 := by
  intro huv_sq
  obtain ⟨_, _, _, hθ₁_sq, _, hsqrt2_sq, _⟩ := theta_props
  have hexp :
      ((a ^ 2 + 2 * b ^ 2 + 4 * c ^ 2 + 8 * d ^ 2 + 4 * c * d - 14 : ℚ) : ℝ) +
        ((2 * a * b + c ^ 2 + 2 * d ^ 2 + 8 * c * d : ℚ) : ℝ) * Real.sqrt 2 +
        ((2 * a * c + 4 * b * d : ℚ) : ℝ) * thetaOne +
        ((2 * a * d + 2 * b * c : ℚ) : ℝ) * (Real.sqrt 2 * thetaOne) = 0 := by
    push_cast
    linear_combination huv_sq -
      ((b : ℝ) ^ 2 + (d : ℝ) ^ 2 * (4 + Real.sqrt 2) + 2 * c * d +
        2 * b * d * thetaOne) * hsqrt2_sq -
      ((c : ℝ) + (d : ℝ) * Real.sqrt 2) ^ 2 * hθ₁_sq
  obtain ⟨heq0, heq1, heq2, heq3⟩ := hrel_rad _ _ _ _ hexp
  let u : ℝ := (a : ℝ) + (b : ℝ) * Real.sqrt 2
  let v : ℝ := (c : ℝ) + (d : ℝ) * Real.sqrt 2
  have huv_zero : u * v = 0 := by
    have hprod : u * v =
        ((a * c + 2 * b * d : ℚ) : ℝ) + ((a * d + b * c : ℚ) : ℝ) * Real.sqrt 2 := by
      dsimp [u, v]
      push_cast
      linear_combination (b : ℝ) * d * hsqrt2_sq
    have h1 : a * c + 2 * b * d = 0 := by linarith
    have h2 : a * d + b * c = 0 := by linarith
    rw [hprod, h1, h2]
    simp
  rcases mul_eq_zero.mp huv_zero with hu0 | hv0
  · have hv_sq_mul : v ^ 2 * (4 + Real.sqrt 2) = 14 := by
      change (u + v * thetaOne) ^ 2 = 14 at huv_sq
      rw [hu0, zero_add, mul_pow, hθ₁_sq] at huv_sq
      exact huv_sq
    have hv_sq : v ^ 2 = 4 - Real.sqrt 2 := by
      have hpos4 : (4 + Real.sqrt 2 : ℝ) ≠ 0 := by linarith [Real.sqrt_nonneg 2]
      apply mul_right_cancel₀ hpos4
      rw [hv_sq_mul]
      nlinarith [hsqrt2_sq]
    have hcd :
        ((c ^ 2 + 2 * d ^ 2 - 4 : ℚ) : ℝ) + ((2 * c * d + 1 : ℚ) : ℝ) * Real.sqrt 2 +
          (0 : ℚ) * thetaOne + (0 : ℚ) * (Real.sqrt 2 * thetaOne) = 0 := by
      dsimp [v] at hv_sq
      push_cast
      linear_combination hv_sq - (d : ℝ) ^ 2 * hsqrt2_sq
    obtain ⟨hcd1, hcd2, _, _⟩ := hrel_rad _ _ 0 0 hcd
    have hnorm14 : (c ^ 2 - 2 * d ^ 2) ^ 2 = 14 := by
      nlinarith [hcd1, hcd2]
    exact rat_sq_ne_seven_and_ne_fourteen.2 (c ^ 2 - 2 * d ^ 2) hnorm14
  · have hcd : c = 0 ∧ d = 0 := by
      have h := hrel_rad c d 0 0 (by simpa [v] using hv0)
      exact ⟨h.1, h.2.1⟩
    rcases hcd with ⟨rfl, rfl⟩
    simp only [mul_zero, zero_pow (by decide : 2 ≠ 0), add_zero] at heq0 heq1
    have hab0 : a = 0 ∨ b = 0 := mul_eq_zero.mp (by linarith : a * b = 0)
    rcases hab0 with rfl | rfl
    · exact rat_sq_ne_seven_and_ne_fourteen.1 b (by linarith)
    · exact rat_sq_ne_seven_and_ne_fourteen.2 a (by linarith)

private theorem not_exists_sq_eq_fourteen_in_thetaOneField :
    let K₁ : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ ({thetaOne} : Set ℝ)
    NumberField K₁ ∧ NumberField.IsTotallyReal K₁ ∧ Module.finrank ℚ K₁ = 4 ∧
    ¬ Normal ℚ K₁ := by
  intro K₁
  obtain ⟨hirrQ, hmonQ, hdegQ⟩ := irreducible_examplePolyQ
  obtain ⟨_, _, _, hθ₁_sq, hθ₂_sq, hsqrt2_sq, hfacR⟩ := theta_props
  obtain ⟨hroot1, _, hroot2, _⟩ := aeval_theta_roots
  have hθ₁_int : IsIntegral ℚ thetaOne := ⟨examplePolyQ, hmonQ, hroot1⟩
  have hmin_θ₁ : minpoly ℚ thetaOne = examplePolyQ :=
    (minpoly.eq_of_irreducible_of_monic hirrQ hroot1 hmonQ).symm
  have hFD : FiniteDimensional ℚ K₁ := IntermediateField.adjoin.finiteDimensional hθ₁_int
  let hNF : NumberField K₁ := { to_charZero := inferInstance, to_finiteDimensional := hFD }
  have hdeg : Module.finrank ℚ K₁ = 4 := by
    rw [IntermediateField.adjoin.finrank hθ₁_int, hmin_θ₁, hdegQ]
  let pb : PowerBasis ℚ K₁ := IntermediateField.adjoin.powerBasis hθ₁_int
  have hpb_dim : pb.dim = 4 := by
    rw [IntermediateField.adjoin.powerBasis_dim hθ₁_int, hmin_θ₁, hdegQ]
  have hpb_gen : (pb.gen : ℝ) = thetaOne :=
    congr_arg Subtype.val (IntermediateField.adjoin.powerBasis_gen hθ₁_int)
  have hmin_gen : minpoly ℚ pb.gen = examplePolyQ := by
    rw [← hmin_θ₁, ← hpb_gen]
    exact (minpoly.algebraMap_eq K₁.val.injective pb.gen).symm
  have hTR : NumberField.IsTotallyReal K₁ := by
    rw [NumberField.isTotallyReal_iff]
    intro w
    rw [NumberField.InfinitePlace.isReal_iff, NumberField.ComplexEmbedding.isReal_iff]
    let φ : K₁ →+* ℂ := w.embedding
    have hφ_root : Polynomial.aeval (φ pb.gen) examplePolyQ = 0 := by
      have h1 : Polynomial.aeval pb.gen examplePolyQ = 0 := hmin_gen ▸ minpoly.aeval ℚ pb.gen
      have h2 := congr_arg φ h1
      rw [map_zero, Polynomial.aeval_def] at h2
      rw [Polynomial.aeval_def]
      have hcomp : φ.comp (algebraMap ℚ K₁) = algebraMap ℚ ℂ := RingHom.ext fun q ↦ by simp
      rw [← hcomp, ← Polynomial.hom_eval₂]
      exact h2
    have hfacC :
        (φ pb.gen - (thetaOne : ℂ)) * (φ pb.gen + (thetaOne : ℂ)) *
          ((φ pb.gen - (thetaTwo : ℂ)) * (φ pb.gen + (thetaTwo : ℂ))) = 0 := by
      have hmapC := congr_arg (Polynomial.map Complex.ofRealHom) hfacR
      rw [Polynomial.map_map] at hmapC
      have hcompR : Complex.ofRealHom.comp (algebraMap ℚ ℝ) = algebraMap ℚ ℂ :=
        RingHom.ext fun q ↦ by simp
      rw [hcompR] at hmapC
      have hev := congr_arg (Polynomial.eval (φ pb.gen)) hmapC
      rw [Polynomial.eval_map, ← Polynomial.aeval_def, hφ_root] at hev
      simpa using hev.symm
    have hreal_gen : (NumberField.ComplexEmbedding.conjugate φ) pb.gen = φ pb.gen := by
      rcases mul_eq_zero.mp hfacC with h12 | h34
      · rcases mul_eq_zero.mp h12 with h1 | h2
        · have hz : φ pb.gen = (thetaOne : ℂ) := sub_eq_zero.mp h1
          simp [NumberField.ComplexEmbedding.conjugate_coe_eq, hz]
        · have hz : φ pb.gen = -(thetaOne : ℂ) := eq_neg_of_add_eq_zero_left h2
          simp [NumberField.ComplexEmbedding.conjugate_coe_eq, hz]
      · rcases mul_eq_zero.mp h34 with h3 | h4
        · have hz : φ pb.gen = (thetaTwo : ℂ) := sub_eq_zero.mp h3
          simp [NumberField.ComplexEmbedding.conjugate_coe_eq, hz]
        · have hz : φ pb.gen = -(thetaTwo : ℂ) := eq_neg_of_add_eq_zero_left h4
          simp [NumberField.ComplexEmbedding.conjugate_coe_eq, hz]
    have halg : (NumberField.ComplexEmbedding.conjugate φ).toRatAlgHom = φ.toRatAlgHom :=
      pb.algHom_ext hreal_gen
    exact RingHom.ext fun x ↦ AlgHom.congr_fun halg x
  let e4 : Fin 4 ≃ Fin pb.dim := finCongr hpb_dim.symm
  have hli_pow : LinearIndependent ℚ (fun i : Fin 4 ↦ thetaOne ^ (i : ℕ)) := by
    have hliK : LinearIndependent ℚ (fun i : Fin 4 ↦ pb.basis (e4 i)) :=
      pb.basis.linearIndependent.comp e4 e4.injective
    rw [Fintype.linearIndependent_iff] at hliK ⊢
    intro c hc
    apply hliK c
    apply K₁.val.injective
    rw [map_zero, map_sum]
    have hsum : (∑ i : Fin 4, (K₁.val (c i • pb.basis (e4 i)) : ℝ)) =
        ∑ i : Fin 4, c i • thetaOne ^ (i : ℕ) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change ((c i • pb.basis (e4 i) : K₁) : ℝ) = c i • thetaOne ^ (i : ℕ)
      simp [e4, PowerBasis.basis_eq_pow, hpb_gen, Algebra.smul_def]
    exact hsum.trans hc
  have hrel_pow : ∀ c₀ c₁ c₂ c₃ : ℚ,
      (c₀ : ℝ) + (c₁ : ℝ) * thetaOne + (c₂ : ℝ) * thetaOne ^ 2 +
        (c₃ : ℝ) * thetaOne ^ 3 = 0 →
        c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0 := by
    intro c₀ c₁ c₂ c₃ h0
    let c : Fin 4 → ℚ := ![c₀, c₁, c₂, c₃]
    have hsum : ∑ i : Fin 4, c i • thetaOne ^ (i : ℕ) = 0 := by
      rw [Fin.sum_univ_four]
      simpa [c, Algebra.smul_def, pow_zero, pow_one] using h0
    have hall := Fintype.linearIndependent_iff.mp hli_pow c hsum
    exact ⟨hall 0, hall 1, hall 2, hall 3⟩
  have hrel_rad : ∀ d₀ d₁ d₂ d₃ : ℚ,
      (d₀ : ℝ) + (d₁ : ℝ) * Real.sqrt 2 + (d₂ : ℝ) * thetaOne +
        (d₃ : ℝ) * (Real.sqrt 2 * thetaOne) = 0 →
        d₀ = 0 ∧ d₁ = 0 ∧ d₂ = 0 ∧ d₃ = 0 := by
    intro d₀ d₁ d₂ d₃ h0
    have hsqrt2_eq : Real.sqrt 2 = thetaOne ^ 2 - 4 := by linarith [hθ₁_sq]
    rw [hsqrt2_eq] at h0
    have hpow0 :
        ((d₀ - 4 * d₁ : ℚ) : ℝ) + ((d₂ - 4 * d₃ : ℚ) : ℝ) * thetaOne +
          (d₁ : ℝ) * thetaOne ^ 2 + (d₃ : ℝ) * thetaOne ^ 3 = 0 := by
      push_cast
      linarith
    obtain ⟨h1, h2, hd₁, hd₃⟩ := hrel_pow (d₀ - 4 * d₁) (d₂ - 4 * d₃) d₁ d₃ hpow0
    refine ⟨by linarith, hd₁, by linarith, hd₃⟩
  have hno_sq14 : ∀ z : K₁, (z : ℝ) ^ 2 ≠ 14 := by
    intro z hz
    have hz_sum : (z : ℝ) = ∑ i : Fin 4, (pb.basis.repr z (e4 i) : ℝ) * thetaOne ^ (i : ℕ) := by
      have h1 := congr_arg K₁.val (pb.basis.sum_repr z).symm
      rw [map_sum] at h1
      change K₁.val z = _
      rw [h1, ← e4.sum_comp]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change ((pb.basis.repr z (e4 i) • pb.basis (e4 i) : K₁) : ℝ) = _
      simp [e4, PowerBasis.basis_eq_pow, hpb_gen, Algebra.smul_def]
    have hex_c : ∃ c₀ c₁ c₂ c₃ : ℚ,
        (z : ℝ) = (c₀ : ℝ) * thetaOne ^ 0 + (c₁ : ℝ) * thetaOne ^ 1 +
          (c₂ : ℝ) * thetaOne ^ 2 + (c₃ : ℝ) * thetaOne ^ 3 :=
      ⟨pb.basis.repr z (e4 0), pb.basis.repr z (e4 1),
        pb.basis.repr z (e4 2), pb.basis.repr z (e4 3), by rw [hz_sum, Fin.sum_univ_four]; rfl⟩
    rcases hex_c with ⟨c₀, c₁, c₂, c₃, hz_pow⟩
    have hz_uv : (z : ℝ) = (((c₀ + 4 * c₂ : ℚ) : ℝ) + (c₂ : ℝ) * Real.sqrt 2) +
        (((c₁ + 4 * c₃ : ℚ) : ℝ) + (c₃ : ℝ) * Real.sqrt 2) * thetaOne := by
      rw [hz_pow]
      push_cast
      linear_combination ((c₂ : ℝ) + (c₃ : ℝ) * thetaOne) * hθ₁_sq
    rw [hz_uv] at hz
    exact no_rat_quartic_sq_eq_fourteen hrel_rad (c₀ + 4 * c₂) c₂ (c₁ + 4 * c₃) c₃ hz
  have hnot_norm : ¬ Normal ℚ K₁ := by
    intro hNorm
    have hsplitsK : (examplePolyQ.map (algebraMap ℚ K₁)).Splits := by
      rw [← hmin_gen]
      exact Normal.splits hNorm pb.gen
    have hmonK : (examplePolyQ.map (algebraMap ℚ K₁)).Monic := hmonQ.map (algebraMap ℚ K₁)
    have hprodK := hsplitsK.eq_prod_roots_of_monic hmonK
    let S := (examplePolyQ.map (algebraMap ℚ K₁)).roots
    have hev0 : (Multiset.map (fun r : K₁ ↦ thetaTwo - (r : ℝ)) S).prod = 0 := by
      have hmapR := congr_arg (Polynomial.eval₂ K₁.val.toRingHom thetaTwo) hprodK
      have hlhs : Polynomial.eval₂ K₁.val.toRingHom thetaTwo
          (examplePolyQ.map (algebraMap ℚ K₁)) = 0 := by
        rw [Polynomial.eval₂_map]
        have hcomp : K₁.val.toRingHom.comp (algebraMap ℚ K₁) = algebraMap ℚ ℝ :=
          RingHom.ext fun q ↦ by simp
        rw [hcomp, ← Polynomial.aeval_def]
        exact hroot2
      have hfn : (Polynomial.eval₂ K₁.val.toRingHom thetaTwo) ∘
          (fun a : K₁ ↦ Polynomial.X - Polynomial.C a) =
            fun r : K₁ ↦ thetaTwo - (r : ℝ) := by
        ext r
        simp
      rw [hlhs, Polynomial.eval₂_multiset_prod, Multiset.map_map, hfn] at hmapR
      exact hmapR.symm
    rw [Multiset.prod_eq_zero_iff, Multiset.mem_map] at hev0
    rcases hev0 with ⟨θ₂K, _, hsub⟩
    have hθ₂K_coe : (θ₂K : ℝ) = thetaTwo := (sub_eq_zero.mp hsub).symm
    let z : K₁ := pb.gen * θ₂K
    have hz_sq : (z : ℝ) ^ 2 = 14 := by
      change (pb.gen * θ₂K : ℝ) ^ 2 = 14
      rw [hpb_gen, hθ₂K_coe, mul_pow, hθ₁_sq, hθ₂_sq]
      nlinarith [hsqrt2_sq]
    exact hno_sq14 z hz_sq
  exact ⟨hNF, hTR, hdeg, hnot_norm⟩

private theorem inCFClass_zero_of_field_eq {l : Fin 4 → Submodule ℝ (Fin 4 → ℝ)}
    (hl : IsAlgebraicCF l) {α β γ : ℝ} (hmem : (![1, α, β, γ] : Fin 4 → ℝ) ∈ l 0)
    {K K₁ : IntermediateField ℚ ℝ} (hK : K = K₁)
    (hK_def : K = IntermediateField.adjoin ℚ ({α, β, γ} : Set ℝ))
    {σ : Fin 4 ≃ (K₁ →+* ℝ)} (hσ : HasQuarticSymmetryEmbeddings K₁ σ)
    {α₁ β₁ : K₁} (hα₁ : (α₁ : ℝ) = α) (hβ₁ : (β₁ : ℝ) = β)
    (hrel : SatisfiesRelationPair 0 α (σ 2 α₁) β (σ 2 β₁) γ) :
    InCFClass 0 l := by
  subst hK
  subst hK_def
  rw [inCFClass_iff]
  refine ⟨hl, α, β, γ, hmem, σ, hσ, ?_⟩
  have hα_eq :
      (⟨α, IntermediateField.subset_adjoin _ _ (by simp)⟩ :
        IntermediateField.adjoin ℚ ({α, β, γ} : Set ℝ)) = α₁ :=
    Subtype.ext hα₁.symm
  have hβ_eq :
      (⟨β, IntermediateField.subset_adjoin _ _ (by simp)⟩ :
        IntermediateField.adjoin ℚ ({α, β, γ} : Set ℝ)) = β₁ :=
    Subtype.ext hβ₁.symm
  rwa [hα_eq, hβ_eq]

/-- There exist real numbers `α, β, γ` and a 3-dimensional algebraic continued fraction
`CF(l) ∈ 𝔄₃` with `l 0 = ℝ ∙ (1, α, β, γ)` whose associated totally real quartic field
`ℚ(α, β, γ)` is not normal over `ℚ`, such that `CF(l)` is palindromic and admits a proper symmetry
in `GL₄(ℤ)`, yet admits no proper cyclic symmetry. -/
theorem exists_palindromic_not_normal_no_proper_cyclic :
    ∃ (α β γ : ℝ) (l : Fin 4 → Submodule ℝ (Fin 4 → ℝ)) (hl : IsAlgebraicCF l),
      l 0 = Submodule.span ℝ {(![1, α, β, γ] : Fin 4 → ℝ)} ∧
      NumberField (IntermediateField.adjoin ℚ ({α, β, γ} : Set ℝ)) ∧
      NumberField.IsTotallyReal (IntermediateField.adjoin ℚ ({α, β, γ} : Set ℝ)) ∧
      ¬ Normal ℚ (IntermediateField.adjoin ℚ ({α, β, γ} : Set ℝ)) ∧
      IsPalindromicCF hl ∧
      (∃ G : Matrix.GeneralLinearGroup (Fin 4) ℤ, IsProperSymmetry hl G) ∧
      ¬ ∃ G : Matrix.GeneralLinearGroup (Fin 4) ℤ, IsProperCyclicSymmetry hl G := by
  let θ₁ : ℝ := thetaOne
  let θ₂ : ℝ := thetaTwo
  obtain ⟨hirrQ, hmonQ, hdegQ⟩ := irreducible_examplePolyQ
  obtain ⟨hθ₁_pos, hθ₂_pos, hθ₂_lt_θ₁, _, _, _, _⟩ := theta_props
  obtain ⟨hroot1, hroot_neg1, hroot2, hroot_neg2⟩ := aeval_theta_roots
  obtain ⟨hNF₁, hTR₁, hdeg₁, hnot_norm₁⟩ := not_exists_sq_eq_fourteen_in_thetaOneField
  let K₁ : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ ({θ₁} : Set ℝ)
  let _ : NumberField K₁ := hNF₁
  let _ : NumberField.IsTotallyReal K₁ := hTR₁
  have hθ₁_int : IsIntegral ℚ θ₁ := ⟨examplePolyQ, hmonQ, hroot1⟩
  have hmin_θ₁ : minpoly ℚ θ₁ = examplePolyQ :=
    (minpoly.eq_of_irreducible_of_monic hirrQ hroot1 hmonQ).symm
  let pb : PowerBasis ℚ K₁ := IntermediateField.adjoin.powerBasis hθ₁_int
  have hpb_dim : pb.dim = 4 := by
    rw [IntermediateField.adjoin.powerBasis_dim hθ₁_int, hmin_θ₁, hdegQ]
  have hpb_gen : (pb.gen : ℝ) = θ₁ :=
    congr_arg Subtype.val (IntermediateField.adjoin.powerBasis_gen hθ₁_int)
  have hmin_gen : minpoly ℚ pb.gen = examplePolyQ := by
    rw [← hmin_θ₁, ← hpb_gen]
    exact (minpoly.algebraMap_eq K₁.val.injective pb.gen).symm
  let α : ℝ := θ₁ + θ₁ ^ 2
  let β : ℝ := -θ₁ ^ 2 + θ₁ ^ 3 / 2
  let γ : ℝ := -θ₁ + θ₁ ^ 2
  let K : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ ({α, β, γ} : Set ℝ)
  have hθ₁_mem_K₁ : θ₁ ∈ K₁ := IntermediateField.mem_adjoin_simple_self ℚ θ₁
  have h2_mem₁ : (2 : ℝ) ∈ K₁ := by simp
  have hα_mem₁ : α ∈ K₁ := K₁.add_mem hθ₁_mem_K₁ (K₁.pow_mem hθ₁_mem_K₁ 2)
  have hβ_mem₁ : β ∈ K₁ :=
    K₁.add_mem (K₁.neg_mem (K₁.pow_mem hθ₁_mem_K₁ 2))
      (K₁.div_mem (K₁.pow_mem hθ₁_mem_K₁ 3) h2_mem₁)
  have hγ_mem₁ : γ ∈ K₁ := K₁.add_mem (K₁.neg_mem hθ₁_mem_K₁) (K₁.pow_mem hθ₁_mem_K₁ 2)
  have hKK₁ : K = K₁ := by
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff]
      rintro x (rfl | rfl | rfl)
      · exact hα_mem₁
      · exact hβ_mem₁
      · exact hγ_mem₁
    · rw [IntermediateField.adjoin_le_iff]
      rintro x rfl
      have hαK : α ∈ K := IntermediateField.subset_adjoin _ _ (by simp)
      have hγK : γ ∈ K := IntermediateField.subset_adjoin _ _ (by simp)
      have h2K : (2 : ℝ) ∈ K := by simp
      have hθ₁_eq : θ₁ = (α - γ) / 2 := by dsimp [α, γ]; ring
      rw [hθ₁_eq]
      exact K.div_mem (K.sub_mem hαK hγK) h2K
  let e4 : Fin 4 ≃ Fin pb.dim := finCongr hpb_dim.symm
  have hli_pow : LinearIndependent ℚ (fun i : Fin 4 ↦ θ₁ ^ (i : ℕ)) := by
    have hliK : LinearIndependent ℚ (fun i : Fin 4 ↦ pb.basis (e4 i)) :=
      pb.basis.linearIndependent.comp e4 e4.injective
    rw [Fintype.linearIndependent_iff] at hliK ⊢
    intro c hc
    apply hliK c
    apply K₁.val.injective
    rw [map_zero, map_sum]
    have hsum : (∑ i : Fin 4, (K₁.val (c i • pb.basis (e4 i)) : ℝ)) =
        ∑ i : Fin 4, c i • θ₁ ^ (i : ℕ) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change ((c i • pb.basis (e4 i) : K₁) : ℝ) = c i • θ₁ ^ (i : ℕ)
      simp [e4, PowerBasis.basis_eq_pow, hpb_gen, Algebra.smul_def]
    exact hsum.trans hc
  let bvec : Fin 4 → K₁ :=
    ![1, ⟨α, hα_mem₁⟩, ⟨β, hβ_mem₁⟩, ⟨γ, hγ_mem₁⟩]
  have hcons_eq : (Fin.cons (1 : ℝ) ![α, β, γ] : Fin 4 → ℝ) = ![1, α, β, γ] := by
    ext r; fin_cases r <;> rfl
  have hli_bvec : LinearIndependent ℚ bvec := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hcR : (c 0 : ℝ) + (c 1 : ℝ) * α + (c 2 : ℝ) * β + (c 3 : ℝ) * γ = 0 := by
      have h1 := congr_arg K₁.val hc
      rw [map_zero, map_sum, Fin.sum_univ_four] at h1
      simpa [bvec, Algebra.smul_def] using h1
    let d : Fin 4 → ℚ := ![c 0, c 1 - c 3, c 1 - c 2 + c 3, c 2 / 2]
    have hd_sum : ∑ i : Fin 4, d i • θ₁ ^ (i : ℕ) = 0 := by
      rw [Fin.sum_univ_four]
      change (c 0 : ℝ) * θ₁ ^ 0 + ((c 1 - c 3 : ℚ) : ℝ) * θ₁ ^ 1 +
          ((c 1 - c 2 + c 3 : ℚ) : ℝ) * θ₁ ^ 2 + ((c 2 / 2 : ℚ) : ℝ) * θ₁ ^ 3 = 0
      push_cast
      dsimp [α, β, γ] at hcR
      linarith
    have hd0 := Fintype.linearIndependent_iff.mp hli_pow d hd_sum
    have h0 : c 0 = 0 := hd0 0
    have h1 : c 1 - c 3 = 0 := hd0 1
    have h2 : c 1 - c 2 + c 3 = 0 := hd0 2
    have h3 : c 2 / 2 = 0 := hd0 3
    have hc2 : c 2 = 0 := by linarith
    have hc1 : c 1 = 0 := by linarith
    have hc3 : c 3 = 0 := by linarith
    intro r
    fin_cases r
    · exact h0
    · exact hc1
    · exact hc2
    · exact hc3
  have htop_bvec : Submodule.span ℚ (Set.range bvec) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hli_bvec, Fintype.card_fin, hdeg₁]
  let bK₁ : Module.Basis (Fin 4) ℚ K₁ :=
    basisOfTopLeSpanOfCardEqFinrank bvec (le_of_eq htop_bvec.symm)
      (by rw [Fintype.card_fin, hdeg₁])
  have hbK₁ : ∀ j : Fin 4, (bK₁ j : ℝ) = (Fin.cons (1 : ℝ) ![α, β, γ] : Fin 4 → ℝ) j := by
    intro j
    rw [hcons_eq]
    fin_cases j <;> simp [bK₁, bvec, coe_basisOfTopLeSpanOfCardEqFinrank]
  obtain ⟨A_sl, hA_sl, μ₀, hA_mul⟩ :=
    (exists_totallyReal_basis_iff_exists_isHyperbolicSL ![α, β, γ]).mp
      ⟨K₁, hNF₁, hTR₁, bK₁, hbK₁⟩
  let A : Matrix.GeneralLinearGroup (Fin 4) ℤ := slToGL A_sl
  have hA : IsHyperbolicGL A := by rwa [← isHyperbolicSL_def]
  have hAv₀ : glLinearEquiv A (Fin.cons (1 : ℝ) ![α, β, γ]) =
      μ₀ • (Fin.cons (1 : ℝ) ![α, β, γ]) := by
    simpa [glLinearEquiv_apply, A] using hA_mul
  obtain ⟨l, hl_eig, hl, hl0_cons⟩ := exists_eigenspaceFamily_of_isHyperbolicGL hA hAv₀
  have hl0 : l 0 = Submodule.span ℝ {(![1, α, β, γ] : Fin 4 → ℝ)} := by
    rwa [hcons_eq] at hl0_cons
  have hαβγ_mem : (![1, α, β, γ] : Fin 4 → ℝ) ∈ l 0 := by
    rw [hl0]
    exact Submodule.subset_span rfl
  obtain ⟨_, _, _, _, ⟨σ₀, _, _⟩⟩ :=
    eigenbasis_of_isHyperbolicGL hA hl_eig (hcons_eq.symm ▸ hαβγ_mem)
  have hK₀_eq_K₁ : IntermediateField.adjoin ℚ (Set.range (![α, β, γ] : Fin 3 → ℝ)) = K₁ := by
    rw [range_vec3_eq_triple]
    exact hKK₁
  let eK : IntermediateField.adjoin ℚ (Set.range (![α, β, γ] : Fin 3 → ℝ)) ≃ₐ[ℚ] K₁ :=
    IntermediateField.equivOfEq hK₀_eq_K₁
  let eEmb : (IntermediateField.adjoin ℚ (Set.range (![α, β, γ] : Fin 3 → ℝ)) →+* ℝ) ≃
      (K₁ →+* ℝ) :=
    { toFun := fun f ↦ f.comp eK.symm.toAlgHom.toRingHom
      invFun := fun g ↦ g.comp eK.toAlgHom.toRingHom
      left_inv := fun f ↦ by ext x; simp
      right_inv := fun g ↦ by ext x; simp }
  have hcard_emb : Fintype.card (K₁ →+* ℝ) = 4 := by
    rw [← Fintype.card_congr eEmb, ← Fintype.card_congr σ₀, Fintype.card_fin]
  let φ_fn : Fin 4 → (K₁ →+* ℝ) :=
    ![K₁.val.toRingHom,
      (pb.lift θ₂ (by rw [hmin_gen]; exact hroot2)).toRingHom,
      (pb.lift (-θ₁) (by rw [hmin_gen]; exact hroot_neg1)).toRingHom,
      (pb.lift (-θ₂) (by rw [hmin_gen]; exact hroot_neg2)).toRingHom]
  have hφ_gen : φ_fn 0 pb.gen = θ₁ ∧ φ_fn 1 pb.gen = θ₂ ∧
      φ_fn 2 pb.gen = -θ₁ ∧ φ_fn 3 pb.gen = -θ₂ := by
    refine ⟨hpb_gen, ?_, ?_, ?_⟩
    · exact pb.lift_gen θ₂ _
    · exact pb.lift_gen (-θ₁) _
    · exact pb.lift_gen (-θ₂) _
  have hφ_inj : Function.Injective φ_fn := by
    intro i j hij
    have hg := congr_arg (fun f : K₁ →+* ℝ ↦ f pb.gen) hij
    rcases hφ_gen with ⟨h0, h1, h2, h3⟩
    rcases i with ⟨vi, hvi⟩
    rcases j with ⟨vj, hvj⟩
    interval_cases vi <;> interval_cases vj
    · rfl
    · change φ_fn 0 pb.gen = φ_fn 1 pb.gen at hg; linarith
    · change φ_fn 0 pb.gen = φ_fn 2 pb.gen at hg; linarith
    · change φ_fn 0 pb.gen = φ_fn 3 pb.gen at hg; linarith
    · change φ_fn 1 pb.gen = φ_fn 0 pb.gen at hg; linarith
    · rfl
    · change φ_fn 1 pb.gen = φ_fn 2 pb.gen at hg; linarith
    · change φ_fn 1 pb.gen = φ_fn 3 pb.gen at hg; linarith
    · change φ_fn 2 pb.gen = φ_fn 0 pb.gen at hg; linarith
    · change φ_fn 2 pb.gen = φ_fn 1 pb.gen at hg; linarith
    · rfl
    · change φ_fn 2 pb.gen = φ_fn 3 pb.gen at hg; linarith
    · change φ_fn 3 pb.gen = φ_fn 0 pb.gen at hg; linarith
    · change φ_fn 3 pb.gen = φ_fn 1 pb.gen at hg; linarith
    · change φ_fn 3 pb.gen = φ_fn 2 pb.gen at hg; linarith
    · rfl
  have hφ_bij : Function.Bijective φ_fn :=
    (Fintype.bijective_iff_injective_and_card φ_fn).mpr
      ⟨hφ_inj, by rw [Fintype.card_fin, hcard_emb]⟩
  let σ : Fin 4 ≃ (K₁ →+* ℝ) := Equiv.ofBijective φ_fn hφ_bij
  have hneg_gen_root : Polynomial.aeval (-pb.gen) (minpoly ℚ pb.gen) = 0 := by
    rw [hmin_gen]
    apply K₁.val.injective
    change K₁.val (Polynomial.aeval (-pb.gen) examplePolyQ) = 0
    rw [← Polynomial.aeval_algHom_apply K₁.val (-pb.gen) examplePolyQ]
    simpa [hpb_gen] using hroot_neg1
  let τ_alg : K₁ →ₐ[ℚ] K₁ := pb.lift (-pb.gen) hneg_gen_root
  let τ : K₁ →+* K₁ := τ_alg.toRingHom
  have hτ_gen : τ_alg pb.gen = -pb.gen := pb.lift_gen (-pb.gen) hneg_gen_root
  have hτ_coe : ∀ x : K₁, (τ x : ℝ) = σ 2 x := by
    have halg : K₁.val.comp τ_alg = (σ 2).toRatAlgHom := by
      apply pb.algHom_ext
      change (τ_alg pb.gen : ℝ) = φ_fn 2 pb.gen
      simp [hτ_gen, hpb_gen, hφ_gen.2.2.1]
    exact fun x ↦ AlgHom.congr_fun halg x
  have hτ_sq : τ.comp τ = RingHom.id K₁ := by
    have halg : τ_alg.comp τ_alg = AlgHom.id ℚ K₁ := by
      apply pb.algHom_ext
      simp [hτ_gen]
    exact RingHom.ext fun x ↦ AlgHom.congr_fun halg x
  have hτ_surj : Function.Surjective τ := fun x ↦ ⟨τ x, RingHom.congr_fun hτ_sq x⟩
  have hσ1_comp_τ : (σ 1).comp τ = σ 3 := by
    have halg : ((σ 1).toRatAlgHom).comp τ_alg = (σ 3).toRatAlgHom := by
      apply pb.algHom_ext
      change φ_fn 1 (τ_alg pb.gen) = φ_fn 3 pb.gen
      rw [hτ_gen, map_neg, hφ_gen.2.1, hφ_gen.2.2.2]
    exact RingHom.ext fun x ↦ AlgHom.congr_fun halg x
  have hrange_σ2 : Set.range (σ 2) = (K₁ : Set ℝ) := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      rw [← hτ_coe x]
      exact (τ x).2
    · intro hy
      obtain ⟨x, hx⟩ := hτ_surj ⟨y, hy⟩
      exact ⟨x, (hτ_coe x).symm.trans (congr_arg Subtype.val hx)⟩
  have hrange_σ3 : Set.range (σ 3) = Set.range (σ 1) := by
    rw [← hσ1_comp_τ]
    change Set.range (σ 1 ∘ τ) = Set.range (σ 1)
    rw [Set.range_comp, Set.range_eq_univ.mpr hτ_surj, Set.image_univ]
  have hσ_sym : HasQuarticSymmetryEmbeddings K₁ σ := by
    rw [hasQuarticSymmetryEmbeddings_iff]
    exact ⟨rfl, hrange_σ2, hrange_σ3, τ, hτ_coe, hτ_sq, hσ1_comp_τ⟩
  let α₁ : K₁ := ⟨α, hα_mem₁⟩
  let β₁ : K₁ := ⟨β, hβ_mem₁⟩
  have hα₁_eq : α₁ = pb.gen + pb.gen ^ 2 := Subtype.ext (by simp [α₁, α, hpb_gen])
  have hβ₁_eq : β₁ = -pb.gen ^ 2 + pb.gen ^ 3 / 2 :=
    Subtype.ext (by simp [β₁, β, hpb_gen]; rfl)
  have hσ2_α₁ : σ 2 α₁ = γ := by
    change φ_fn 2 α₁ = γ
    rw [hα₁_eq, map_add, map_pow, hφ_gen.2.2.1]
    dsimp [γ]
    ring
  have hσ2_β₁ : σ 2 β₁ = -θ₁ ^ 2 - θ₁ ^ 3 / 2 := by
    change φ_fn 2 β₁ = -θ₁ ^ 2 - θ₁ ^ 3 / 2
    rw [hβ₁_eq, map_add, map_neg, map_div₀, map_pow, map_pow, map_ofNat, hφ_gen.2.2.1]
    ring
  have hrel0 : SatisfiesRelationPair 0 α (σ 2 α₁) β (σ 2 β₁) γ := by
    rw [satisfiesRelationPair_iff, satisfiesTraceSumRel_zero, fourthCoordOfPair_zero,
      hσ2_α₁, hσ2_β₁]
    refine ⟨?_, rfl⟩
    dsimp [α, β, γ]
    ring
  have hinCF0 : InCFClass 0 l :=
    inCFClass_zero_of_field_eq hl hαβγ_mem hKK₁ rfl hσ_sym rfl rfl hrel0
  obtain ⟨hproper0, _⟩ := (inCFClass_iff_isProperSymmetry_properSymMatrix hl 0).mp hinCF0
  have hpal : IsPalindromicCF hl := ⟨properSymMatrix 0, hproper0.1⟩
  have hNF_K : NumberField K := hKK₁ ▸ hNF₁
  have hTR_K : NumberField.IsTotallyReal K := hKK₁ ▸ hTR₁
  have hnot_norm_K : ¬ Normal ℚ K := hKK₁ ▸ hnot_norm₁
  have hno_pcyc : ¬ ∃ G : Matrix.GeneralLinearGroup (Fin 4) ℤ, IsProperCyclicSymmetry hl G := by
    rintro ⟨G, _, hcyc⟩
    exact hnot_norm_K (normal_of_exists_isCyclicSymmetry hl hαβγ_mem ⟨G, hcyc⟩)
  exact ⟨α, β, γ, l, hl, hl0, hNF_K, hTR_K, hnot_norm_K, hpal, ⟨properSymMatrix 0, hproper0⟩,
    hno_pcyc⟩

end

end Papers.arxiv_2205_15384
