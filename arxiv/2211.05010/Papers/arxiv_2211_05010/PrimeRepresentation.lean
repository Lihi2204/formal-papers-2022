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

public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Set.Finite.Basic

import TauCeti.Algebra.Group.ConjFinite
import TauCeti.NumberTheory.ArithmeticDirichletSeries.DirichletDensity.Negligible
import TauCeti.NumberTheory.Chebotarev.Density.Chebotarev
import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.RayClassField
import TauCeti.NumberTheory.NumberField.Quadratic.Model
import TauCeti.NumberTheory.NumberField.ResidueDegree
import TauCeti.NumberTheory.NumberField.RingOfIntegers.Norm

/-!
# Quadratic Ray-Class and Chebotarev Prime Representation

This module establishes the quadratic prime-representation theorems via narrow ray class fields
modulo $2$ and Chebotarev density needed in Section 2 and Section 5 of
Chakraborty, Gupta, and Hoque (`arXiv:2211.05010`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2211_05010.infinite_primes_mod_four_eq_three_odd_repr`: for any squarefree
  integer $d \equiv 2 \pmod 4$, infinitely many rational primes $p \equiv 3 \pmod 4$ admit a
  representation $(2m + 1)^2 - d (2k + 1)^2 = p$ with $m, k \in \mathbb{Z}$.
* `Papers.arxiv_2211_05010.exists_prime_four_mul_eq_odd_repr_of_mod_eight_eq_five`: for any
  squarefree integer $d \equiv 5 \pmod 8$, there exist a prime $p$ and $m, k \in \mathbb{Z}$ such
  that $(2m + 1)^2 - d (2k + 1)^2 = 4 p$.

## Source correspondence

* Section 5 prime-representation step (Meyer / Mertens theorem on primes represented by binary
  quadratic forms in arithmetic progressions) and Section 2:
  `infinite_primes_mod_four_eq_three_odd_repr`,
  `exists_prime_four_mul_eq_odd_repr_of_mod_eight_eq_five`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2211_05010

open scoped symmDiff

private lemma sq_mod_four_of_odd_int {z : ℤ} (hz : z % 2 = 1) : z ^ 2 % 4 = 1 := by
  have hq : z = 2 * (z / 2) + 1 := by omega
  have hsq : z ^ 2 = 4 * ((z / 2) ^ 2 + z / 2) + 1 := by
    linear_combination (z + 2 * (z / 2) + 1) * hq
  rw [hsq]; omega

private lemma sq_mod_eight_of_odd_int {z : ℤ} (hz : z % 2 = 1) : z ^ 2 % 8 = 1 := by
  obtain ⟨q, rfl⟩ : ∃ q : ℤ, z = 2 * q + 1 := ⟨z / 2, by omega⟩
  rcases (by omega : q % 2 = 0 ∨ q % 2 = 1) with hq0 | hq1
  · obtain ⟨m, rfl⟩ : ∃ m : ℤ, q = 2 * m := ⟨q / 2, by omega⟩
    have hsq : (2 * (2 * m) + 1) ^ 2 = 8 * (2 * m ^ 2 + m) + 1 := by ring
    omega
  · obtain ⟨m, rfl⟩ : ∃ m : ℤ, q = 2 * m + 1 := ⟨q / 2, by omega⟩
    have hsq : (2 * (2 * m + 1) + 1) ^ 2 = 8 * (2 * m ^ 2 + 3 * m + 1) + 1 := by ring
    omega

private lemma not_isSquare_of_squarefree_of_ne_one {d : ℤ} (hsf : Squarefree d) (hd1 : d ≠ 1) :
    ¬ IsSquare d := by
  rintro ⟨n, rfl⟩
  rcases Int.isUnit_iff.mp (hsf n dvd_rfl) with rfl | rfl <;> simp at hd1

private lemma infinite_primes_in_rayClass_two_univ (K : Type) [Field K] [NumberField K]
    (α₀ : NumberField.RingOfIntegers K)
    (hα₀_pos : NumberField.IsTotallyPositive (α₀ : K))
    (hα₀_odd : Algebra.norm ℤ α₀ % 2 = 1) :
    Set.Infinite {𝔭 : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) |
      𝔭 ∉ TauCeti.higherDegreePrimes K ∧
        ∃ β : NumberField.RingOfIntegers K,
          𝔭.asIdeal = Ideal.span {β} ∧
          NumberField.IsTotallyPositive (β : K) ∧
          β - α₀ ∈ Ideal.span {(2 : NumberField.RingOfIntegers K)}} := by
  classical
  let 𝔪 : TauCeti.GlobalNumberFields.Modulus K :=
    { finitePart := Ideal.span {(2 : NumberField.RingOfIntegers K)}
      finitePart_ne_bot := mt Ideal.span_singleton_eq_bot.mp (by norm_num)
      infinitePart := (TauCeti.GlobalNumberFields.narrowModulus K).infinitePart }
  have hα₀_ne : α₀ ≠ 0 := by
    rintro rfl
    simp at hα₀_odd
  have hJ₀_ne : Ideal.span {α₀} ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp hα₀_ne
  have hJ₀_sup : Ideal.span {α₀} ⊔ 𝔪.finitePart = ⊤ := by
    rw [Ideal.eq_top_iff_one]
    have hdvd : α₀ ∣ ((Algebra.norm ℤ α₀).natAbs : NumberField.RingOfIntegers K) :=
      NumberField.RingOfIntegers.dvd_natAbs_norm α₀
    have hmemN : ((Algebra.norm ℤ α₀).natAbs : NumberField.RingOfIntegers K) ∈
        Ideal.span {α₀} :=
      Ideal.mem_span_singleton.mpr hdvd
    have hnat_odd : (Algebra.norm ℤ α₀).natAbs % 2 = 1 := by
      rcases Int.natAbs_eq (Algebra.norm ℤ α₀) with h | h <;> omega
    let q : ℕ := (Algebra.norm ℤ α₀).natAbs / 2
    have hq_eq : (Algebra.norm ℤ α₀).natAbs = 2 * q + 1 := by omega
    have h1 : (1 : NumberField.RingOfIntegers K) =
        ((Algebra.norm ℤ α₀).natAbs : NumberField.RingOfIntegers K) -
          (q : NumberField.RingOfIntegers K) * 2 := by
      have hcast : ((Algebra.norm ℤ α₀).natAbs : NumberField.RingOfIntegers K) =
          (2 : NumberField.RingOfIntegers K) * (q : NumberField.RingOfIntegers K) + 1 := by
        exact_mod_cast hq_eq
      rw [hcast]; ring
    rw [h1]
    exact Submodule.sub_mem _ (Ideal.mem_sup_left hmemN)
      (Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))))
  let J₀ : TauCeti.GlobalNumberFields.integralIdealsPrimeTo 𝔪 :=
    ⟨Ideal.span {α₀}, TauCeti.GlobalNumberFields.Modulus.mem_integralIdealsPrimeTo.mpr
      (TauCeti.GlobalNumberFields.Modulus.isCoprimeTo_iff_sup_eq_top.mpr ⟨hJ₀_ne, hJ₀_sup⟩)⟩
  let L := TauCeti.ClassFieldTheory.rayClassField 𝔪
  let σ₀ := TauCeti.ClassFieldTheory.rayClassArtinEquiv 𝔪
    (TauCeti.GlobalNumberFields.idealClass 𝔪 J₀)
  let C : ConjClasses (L ≃ₐ[K] L) := ConjClasses.mk σ₀
  let S₀ : Set (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)) :=
    NumberField.Chebotarev.frobeniusPrimeSet K L C
  let S₁ := (S₀ ∩ (TauCeti.higherDegreePrimes K)ᶜ) \ (𝔪.support : Set _)
  have hS₀ : NumberField.Set.HasDirichletDensity S₀
      ((Nat.card C.carrier : ℝ) / (Nat.card (L ≃ₐ[K] L) : ℝ)) :=
    NumberField.Chebotarev.hasDirichletDensity_frobeniusPrimeSet K L C
  have hS₀' : NumberField.Set.HasDirichletDensity (S₀ ∩ (TauCeti.higherDegreePrimes K)ᶜ)
      ((Nat.card C.carrier : ℝ) / (Nat.card (L ≃ₐ[K] L) : ℝ)) :=
    TauCeti.hasDirichletDensity_inter_compl_higherDegreePrimes_iff.mpr hS₀
  have hsymm : (S₁ ∆ (S₀ ∩ (TauCeti.higherDegreePrimes K)ᶜ)).Finite := by
    refine (𝔪.support.finite_toSet).subset fun 𝔭 h𝔭 ↦ ?_
    simp only [Set.mem_symmDiff, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_compl_iff,
      Finset.mem_coe, S₁] at h𝔭
    tauto
  have hS₁ : NumberField.Set.HasDirichletDensity S₁
      ((Nat.card C.carrier : ℝ) / (Nat.card (L ≃ₐ[K] L) : ℝ)) :=
    (NumberField.Set.hasDirichletDensity_iff_of_finite_symmDiff hsymm).mpr hS₀'
  have hδ : (Nat.card C.carrier : ℝ) / (Nat.card (L ≃ₐ[K] L) : ℝ) ≠ 0 := by
    have hCpos : 0 < Nat.card C.carrier := ConjClasses.card_carrier_pos C
    have hGpos : 0 < Nat.card (L ≃ₐ[K] L) := Nat.card_pos
    positivity
  have hS₁_inf : S₁.Infinite := hS₁.infinite hδ
  refine hS₁_inf.mono fun 𝔭 h𝔭 ↦ ?_
  rcases h𝔭 with ⟨⟨h𝔭_S₀, h𝔭_deg⟩, h𝔭_supp⟩
  refine ⟨h𝔭_deg, ?_⟩
  have h𝔭_mem : 𝔭.asIdeal ∈ TauCeti.GlobalNumberFields.integralIdealsPrimeTo 𝔪 := by
    refine TauCeti.NumberFieldArithmetic.mem_integralIdealsAway_iff.mpr
      ⟨𝔭.ne_bot, fun w hw hdvd ↦ ?_⟩
    have hw_eq : 𝔭.asIdeal = w.asIdeal :=
      𝔭.isMaximal.eq_of_le w.isPrime.ne_top (Ideal.le_of_dvd hdvd)
    exact h𝔭_supp (Finset.mem_coe.mpr ((IsDedekindDomain.HeightOneSpectrum.ext hw_eq) ▸ hw))
  let I_𝔭 : TauCeti.GlobalNumberFields.integralIdealsPrimeTo 𝔪 := ⟨𝔭.asIdeal, h𝔭_mem⟩
  have hI_max : (I_𝔭 : Ideal (NumberField.RingOfIntegers K)).IsMaximal := 𝔭.isMaximal
  have hadm := TauCeti.ClassFieldTheory.isAdmissibleModulus_rayClassField 𝔪
  have hur : ∀ (Q : Ideal (NumberField.RingOfIntegers L)) [Q.IsPrime] [Q.LiesOver 𝔭.asIdeal],
      Algebra.IsUnramifiedAt (NumberField.RingOfIntegers K) Q :=
    fun Q _ _ ↦ hadm.isUnramifiedAt_of_integralIdealsPrimeTo I_𝔭 Q
  have hartin : NumberField.artinSymbol (L := L) 𝔭.asIdeal hur = C :=
    (NumberField.Chebotarev.mem_frobeniusPrimeSet_iff_artinSymbol_eq hur C).mp h𝔭_S₀
  have hrec := TauCeti.ClassFieldTheory.rayClassArtinMap_idealClass hadm I_𝔭 hur
  rw [hartin, ← TauCeti.ClassFieldTheory.rayClassArtinEquiv_apply] at hrec
  have hconj : IsConj (TauCeti.ClassFieldTheory.rayClassArtinEquiv 𝔪
      (TauCeti.GlobalNumberFields.idealClass 𝔪 I_𝔭)) σ₀ :=
    ConjClasses.mk_eq_mk_iff_isConj.mp hrec
  have heq_gal : TauCeti.ClassFieldTheory.rayClassArtinEquiv 𝔪
      (TauCeti.GlobalNumberFields.idealClass 𝔪 I_𝔭) = σ₀ := by
    rcases hconj with ⟨c, hc⟩
    have hcomm := TauCeti.algEquiv_commute_of_isAbelianGalois (K := K) (L := L) c
      (TauCeti.ClassFieldTheory.rayClassArtinEquiv 𝔪
        (TauCeti.GlobalNumberFields.idealClass 𝔪 I_𝔭))
    exact mul_right_cancel (hcomm.eq.symm.trans hc.eq)
  have heq_cl : TauCeti.GlobalNumberFields.idealClass 𝔪 I_𝔭 =
      TauCeti.GlobalNumberFields.idealClass 𝔪 J₀ :=
    (TauCeti.ClassFieldTheory.rayClassArtinEquiv 𝔪).injective heq_gal
  let I_f := TauCeti.NumberFieldArithmetic.integralIdealsAwayHom K 𝔪.support I_𝔭
  let J_f := TauCeti.NumberFieldArithmetic.integralIdealsAwayHom K 𝔪.support J₀
  have hquo_one : TauCeti.GlobalNumberFields.rayClassMk 𝔪 (I_f * J_f⁻¹) = 1 := by
    rw [map_mul, map_inv, ← TauCeti.GlobalNumberFields.idealClass_apply,
      ← TauCeti.GlobalNumberFields.idealClass_apply, heq_cl, mul_inv_cancel]
  rw [TauCeti.GlobalNumberFields.rayClassMk_eq_one_iff,
    TauCeti.GlobalNumberFields.mem_ray_iff] at hquo_one
  obtain ⟨x, hx, hxIJ⟩ := hquo_one
  have hfrac : ((I_𝔭 : Ideal (NumberField.RingOfIntegers K)) :
        FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers K)) K) =
      FractionalIdeal.spanSingleton (nonZeroDivisors (NumberField.RingOfIntegers K))
        ((x : K) * (α₀ : K)) := by
    have hx_frac : FractionalIdeal.spanSingleton
          (nonZeroDivisors (NumberField.RingOfIntegers K)) (x : K) =
        ((I_f : (FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers K)) K)ˣ) :
          FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers K)) K) *
        ((J_f⁻¹ : (FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers K)) K)ˣ) :
          FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers K)) K) := by
      have hu := congrArg Units.val hxIJ
      rw [coe_toPrincipalIdeal] at hu
      simpa only [Subgroup.coe_mul, Subgroup.coe_inv, Units.val_mul] using hu
    have hIf : ((I_f : (FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers K)) K)ˣ) :
          FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers K)) K) =
        ((I_𝔭 : Ideal (NumberField.RingOfIntegers K)) :
          FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers K)) K) :=
      TauCeti.NumberFieldArithmetic.coe_integralIdealsAwayHom 𝔪.support I_𝔭
    have hJf : ((J_f : (FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers K)) K)ˣ) :
          FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers K)) K) =
        ((J₀ : Ideal (NumberField.RingOfIntegers K)) :
          FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers K)) K) :=
      TauCeti.NumberFieldArithmetic.coe_integralIdealsAwayHom 𝔪.support J₀
    have hmul := congrArg (· *
        ((J_f : (FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers K)) K)ˣ) :
          FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers K)) K)) hx_frac
    rw [mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one, hIf, hJf] at hmul
    have hJspan : ((J₀ : Ideal (NumberField.RingOfIntegers K)) :
          FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers K)) K) =
        FractionalIdeal.spanSingleton (nonZeroDivisors (NumberField.RingOfIntegers K))
          (α₀ : K) := by
      change ((Ideal.span {α₀} : Ideal (NumberField.RingOfIntegers K)) :
          FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers K)) K) = _
      rw [FractionalIdeal.coeIdeal_span_singleton]
    rw [hJspan, ← map_mul] at hmul
    exact hmul.symm
  have hmem_I : ((x : K) * (α₀ : K)) ∈
      ((I_𝔭 : Ideal (NumberField.RingOfIntegers K)) :
        FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers K)) K) := by
    rw [hfrac]
    exact FractionalIdeal.mem_spanSingleton_self _ _
  obtain ⟨β, -, hβ⟩ := (FractionalIdeal.mem_coeIdeal _).mp hmem_I
  have hβ_eq : (β : K) = (x : K) * (α₀ : K) := hβ
  have hspan_β : 𝔭.asIdeal = Ideal.span {β} := by
    apply FractionalIdeal.coeIdeal_injective (K := K)
    change ((I_𝔭 : Ideal (NumberField.RingOfIntegers K)) :
        FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers K)) K) =
      ((Ideal.span {β} : Ideal (NumberField.RingOfIntegers K)) :
        FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers K)) K)
    rw [hfrac, FractionalIdeal.coeIdeal_span_singleton, hβ]
  have hx_pos : NumberField.IsTotallyPositive (x : K) := by
    rw [NumberField.isTotallyPositive_iff]
    intro w hw
    exact (TauCeti.GlobalNumberFields.isCongrOne_iff.mp hx).2 ⟨w, hw⟩
      (TauCeti.GlobalNumberFields.mem_narrowModulus_infinitePart ⟨w, hw⟩)
  have hβ_pos : NumberField.IsTotallyPositive (β : K) := by
    rw [hβ_eq]
    exact hx_pos.mul hα₀_pos
  have hβ_congr : β - α₀ ∈ 𝔪.finitePart := by
    refine TauCeti.GlobalNumberFields.Modulus.mem_finitePart_of_forall_mem_pow_exponent 𝔪
      fun v hv ↦ ?_
    rw [← IsDedekindDomain.HeightOneSpectrum.intValuation_le_pow_iff_mem,
      ← IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap (K := K)]
    have hsub : (↑(β - α₀) : K) = ((x : K) - 1) * (α₀ : K) := by
      push_cast [hβ_eq]; ring
    change v.valuation K (↑(β - α₀) : K) ≤ _
    rw [hsub, map_mul]
    have hv1 : v.valuation K ((x : K) - 1) ≤ WithZero.exp (-(𝔪.exponent v : ℤ)) :=
      (TauCeti.GlobalNumberFields.isCongrOne_iff.mp hx).1 v hv
    have hv2 : v.valuation K (α₀ : K) ≤ 1 := by
      rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
      exact v.intValuation_le_one α₀
    exact mul_le_one' hv1 hv2
  exact ⟨β, hspan_β, hβ_pos, hβ_congr⟩

private lemma quadratic_alpha0_totallyPositive {d : ℤ} [Fact (¬ IsSquare d)]
    {α : QuadraticAlgebra ℚ (d : ℚ) 0}
    (hα : (2 : QuadraticAlgebra ℚ (d : ℚ) 0) * α =
        ⟨2 * (d.natAbs : ℚ) + 1, 1⟩ ∨
      α = ⟨2 * (d.natAbs : ℚ) + 1, 1⟩) :
    NumberField.IsTotallyPositive α := by
  rw [NumberField.isTotallyPositive_iff]
  intro w hw
  set φ := NumberField.InfinitePlace.embedding_of_isReal hw
  have hω_sq : (QuadraticAlgebra.omega : QuadraticAlgebra ℚ (d : ℚ) 0) *
      QuadraticAlgebra.omega =
      algebraMap ℚ (QuadraticAlgebra ℚ (d : ℚ) 0) (d : ℚ) := by
    ext <;> simp
  have hφω_sq : φ QuadraticAlgebra.omega * φ QuadraticAlgebra.omega = (d : ℝ) := by
    rw [← map_mul, hω_sq]
    simp
  have hc_pos : (0 : ℝ) < 2 * (d.natAbs : ℝ) + 1 := by positivity
  have hd_lt : (d : ℝ) < (2 * (d.natAbs : ℝ) + 1) ^ 2 := by
    have hd_le : (d : ℝ) ≤ (d.natAbs : ℝ) := Int.cast_le.mpr Int.le_natAbs
    have hna : (d.natAbs : ℝ) ≤ (d.natAbs : ℝ) ^ 2 := by
      rcases eq_or_ne d.natAbs 0 with h0 | hpos
      · simp [h0]
      · have h1 : (1 : ℝ) ≤ d.natAbs := by
          exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hpos)
        nlinarith
    nlinarith
  have hsum_pos : 0 < 2 * (d.natAbs : ℝ) + 1 + φ QuadraticAlgebra.omega := by
    nlinarith [sq_nonneg (φ QuadraticAlgebra.omega)]
  have hmk : (⟨2 * (d.natAbs : ℚ) + 1, 1⟩ : QuadraticAlgebra ℚ (d : ℚ) 0) =
      ((2 * d.natAbs + 1 : ℕ) : QuadraticAlgebra ℚ (d : ℚ) 0) +
        QuadraticAlgebra.omega := by
    ext <;> simp [QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat,
      QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  have hφ_mk : φ ⟨2 * (d.natAbs : ℚ) + 1, 1⟩ =
      2 * (d.natAbs : ℝ) + 1 + φ QuadraticAlgebra.omega := by
    rw [hmk, map_add, map_natCast]
    push_cast
    rfl
  rcases hα with h2 | h1
  · have h2φ : 2 * φ α = φ ⟨2 * (d.natAbs : ℚ) + 1, 1⟩ := by
      calc 2 * φ α = φ 2 * φ α := by rw [map_ofNat]
        _ = φ (2 * α) := (map_mul φ 2 α).symm
        _ = φ ⟨2 * (d.natAbs : ℚ) + 1, 1⟩ := by rw [h2]
    linarith
  · rw [h1, hφ_mk]
    exact hsum_pos

private lemma infinite_rationalPrimes_of_heightOne {K : Type} [Field K] [NumberField K]
    {S : Set (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K))}
    (hS : S.Infinite) (hdeg : ∀ 𝔭 ∈ S, 𝔭 ∉ TauCeti.higherDegreePrimes K)
    {P : Set ℕ}
    (himg : ∀ 𝔭 ∈ S, Ideal.absNorm 𝔭.asIdeal ∈ P) : P.Infinite := by
  let f : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) → ℕ :=
    fun 𝔭 ↦ Ideal.absNorm 𝔭.asIdeal
  have hfin_fib : ∀ p : ℕ, (S ∩ f ⁻¹' {p}).Finite := by
    intro p
    by_contra hinf
    have hinf' : (S ∩ f ⁻¹' {p}).Infinite := hinf
    obtain ⟨F, hFS, hFcard⟩ := hinf'.exists_subset_card_eq (Module.finrank ℚ K + 1)
    have hF_sub : ∀ 𝔭 ∈ F, TauCeti.rationalPrimeBelow 𝔭 = p := by
      intro 𝔭 h𝔭
      have hmem := hFS h𝔭
      have hdeg1 : Ideal.inertiaDeg 𝔭.asIdeal ℤ = 1 := by
        have hpos := Ideal.inertiaDeg_pos 𝔭.asIdeal ℤ
        have hnlt : ¬ 1 < Ideal.inertiaDeg 𝔭.asIdeal ℤ := by
          simpa only [TauCeti.mem_higherDegreePrimes] using hdeg 𝔭 hmem.1
        omega
      have habs : Ideal.absNorm 𝔭.asIdeal = TauCeti.rationalPrimeBelow 𝔭 := by
        rw [TauCeti.absNorm_eq_rationalPrimeBelow_pow, hdeg1, pow_one]
      have hfp : f 𝔭 = p := hmem.2
      exact habs.symm.trans hfp
    have hle := TauCeti.card_filter_rationalPrimeBelow_le_finrank F p
    rw [Finset.filter_true_of_mem hF_sub, hFcard] at hle
    omega
  have himg_inf : (f '' S).Infinite := by
    intro hfin
    have hcov : S ⊆ ⋃ p ∈ f '' S, (S ∩ f ⁻¹' {p}) := fun 𝔭 h𝔭 ↦
      Set.mem_biUnion (Set.mem_image_of_mem f h𝔭) ⟨h𝔭, rfl⟩
    exact hS ((hfin.biUnion fun p _ ↦ hfin_fib p).subset hcov)
  refine himg_inf.mono ?_
  rintro p ⟨𝔭, h𝔭, rfl⟩
  exact himg 𝔭 h𝔭

/-- For a squarefree integer $d \equiv 2 \pmod 4$, there exist infinitely many rational primes
$p \equiv 3 \pmod 4$ representable in the form $(2m + 1)^2 - d (2k + 1)^2 = p$ with
$m, k \in \mathbb{Z}$. -/
theorem infinite_primes_mod_four_eq_three_odd_repr {d : ℤ} (hsf : Squarefree d)
    (hd4 : d % 4 = 2) :
    {p : ℕ | p.Prime ∧ p % 4 = 3 ∧
      ∃ m k : ℤ, (2 * m + 1) ^ 2 - d * (2 * k + 1) ^ 2 = p}.Infinite := by
  have hd1 : d ≠ 1 := by omega
  have hd_ns : Fact (¬ IsSquare d) := ⟨not_isSquare_of_squarefree_of_ne_one hsf hd1⟩
  let K := QuadraticAlgebra ℚ (d : ℚ) 0
  let e := QuadraticAlgebra.ringOfIntegersEquiv (d := d) hsf (by omega : d % 4 ≠ 1)
  let α₀ : NumberField.RingOfIntegers K := e.symm ⟨2 * (d.natAbs : ℤ) + 1, 1⟩
  have hα₀_coe : (α₀ : K) = ⟨2 * (d.natAbs : ℚ) + 1, 1⟩ := by
    rw [QuadraticAlgebra.ringOfIntegersEquiv_symm_apply_coe]
    ext <;> simp
  have hα₀_pos : NumberField.IsTotallyPositive (α₀ : K) :=
    quadratic_alpha0_totallyPositive (Or.inr hα₀_coe)
  have hα₀_norm : Algebra.norm ℤ α₀ = (2 * (d.natAbs : ℤ) + 1) ^ 2 - d := by
    change Algebra.norm ℤ (e.symm ⟨2 * (d.natAbs : ℤ) + 1, 1⟩) = _
    rw [QuadraticAlgebra.norm_ringOfIntegersEquiv_symm]
    simp
  have hα₀_odd : Algebra.norm ℤ α₀ % 2 = 1 := by
    rw [hα₀_norm]
    have hsq := sq_mod_four_of_odd_int (z := 2 * (d.natAbs : ℤ) + 1) (by omega)
    omega
  have hS := infinite_primes_in_rayClass_two_univ K α₀ hα₀_pos hα₀_odd
  refine infinite_rationalPrimes_of_heightOne hS (fun _ h𝔭 ↦ h𝔭.1) fun 𝔭 h𝔭 ↦ ?_
  rcases h𝔭 with ⟨hdeg, β, hspan, hβ_pos, hβ_congr⟩
  have hp_prime : (Ideal.absNorm 𝔭.asIdeal).Prime :=
    not_not.mp ((TauCeti.mem_higherDegreePrimes_iff_not_prime_absNorm).not.mp hdeg)
  have hβ_ne : β ≠ 0 := by
    intro h0
    apply 𝔭.ne_bot
    rw [hspan, h0, Ideal.span_singleton_eq_bot]
  have hβ_norm_pos : 0 < Algebra.norm ℤ β := by
    have hQ : 0 < Algebra.norm ℚ (β : K) := NumberField.norm_pos_of_isTotallyPositive
      (NumberField.RingOfIntegers.coe_ne_zero_iff.mpr hβ_ne) hβ_pos
    rw [← Algebra.coe_norm_int] at hQ
    exact_mod_cast hQ
  have hp_eq_norm : (Ideal.absNorm 𝔭.asIdeal : ℤ) = Algebra.norm ℤ β := by
    rw [hspan, Ideal.absNorm_span_singleton, Int.natCast_natAbs, abs_of_pos hβ_norm_pos]
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hβ_congr
  have he_sub : e β - e α₀ = 2 * e q := by
    rw [← map_sub, hq, map_mul, map_ofNat]
  have he_α₀ : e α₀ = ⟨2 * (d.natAbs : ℤ) + 1, 1⟩ := e.apply_symm_apply _
  let m : ℤ := (e q).re + d.natAbs
  let k : ℤ := (e q).im
  have he_re : (e β).re = 2 * m + 1 := by
    have hre := congrArg QuadraticAlgebra.re he_sub
    rw [QuadraticAlgebra.re_sub, he_α₀, QuadraticAlgebra.re_mul,
      QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat] at hre
    dsimp only [m]
    linarith
  have he_im : (e β).im = 2 * k + 1 := by
    have him := congrArg QuadraticAlgebra.im he_sub
    rw [QuadraticAlgebra.im_sub, he_α₀, QuadraticAlgebra.im_mul,
      QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat] at him
    dsimp only [k]
    linarith
  have hnorm_formula : Algebra.norm ℤ β = (2 * m + 1) ^ 2 - d * (2 * k + 1) ^ 2 := by
    calc Algebra.norm ℤ β
      _ = Algebra.norm ℤ (e.symm (e β)) := by rw [e.symm_apply_apply]
      _ = (e β).re ^ 2 - d * (e β).im ^ 2 := QuadraticAlgebra.norm_ringOfIntegersEquiv_symm hsf _ _
      _ = (2 * m + 1) ^ 2 - d * (2 * k + 1) ^ 2 := by rw [he_re, he_im]
  have hrepr : (2 * m + 1) ^ 2 - d * (2 * k + 1) ^ 2 = (Ideal.absNorm 𝔭.asIdeal : ℤ) := by
    rw [hp_eq_norm, hnorm_formula]
  have hp_mod4 : Ideal.absNorm 𝔭.asIdeal % 4 = 3 := by
    have h1 := sq_mod_four_of_odd_int (z := 2 * m + 1) (by omega)
    have h2 := sq_mod_four_of_odd_int (z := 2 * k + 1) (by omega)
    have h4y : (2 * k + 1) ^ 2 = 4 * ((2 * k + 1) ^ 2 / 4) + 1 := by omega
    have hd' : d = 4 * (d / 4) + 2 := by omega
    have hZ : ((Ideal.absNorm 𝔭.asIdeal : ℤ)) % 4 = 3 := by
      have hdiff : (Ideal.absNorm 𝔭.asIdeal : ℤ) - ((2 * m + 1) ^ 2 - 2 * 1) =
          4 * (-((d / 4) * (2 * k + 1) ^ 2) - 2 * ((2 * k + 1) ^ 2 / 4)) := by
        linear_combination -hrepr - (2 * k + 1) ^ 2 * hd' - 2 * h4y
      omega
    omega
  exact ⟨hp_prime, hp_mod4, m, k, hrepr⟩

/-- For a squarefree integer $d \equiv 5 \pmod 8$, there exist a prime $p$ and integers $m, k$
such that $(2m + 1)^2 - d (2k + 1)^2 = 4 p$. -/
theorem exists_prime_four_mul_eq_odd_repr_of_mod_eight_eq_five {d : ℤ} (hsf : Squarefree d)
    (hd8 : d % 8 = 5) :
    ∃ (p : ℕ) (m k : ℤ), p.Prime ∧
      4 * (p : ℤ) = (2 * m + 1) ^ 2 - d * (2 * k + 1) ^ 2 := by
  have hd_ne1 : d ≠ 1 := by omega
  have hd_ns : Fact (¬ IsSquare d) := ⟨not_isSquare_of_squarefree_of_ne_one hsf hd_ne1⟩
  let K := QuadraticAlgebra ℚ (d : ℚ) 0
  let e := QuadraticAlgebra.ringOfIntegersEquivHalf (d := d) hsf (by omega : d % 4 = 1)
  let α₀ : NumberField.RingOfIntegers K := e.symm ⟨(d.natAbs : ℤ), 1⟩
  have hα₀_coe : (2 : K) * (α₀ : K) = ⟨2 * (d.natAbs : ℚ) + 1, 1⟩ := by
    change (2 : K) * ((e.symm ⟨(d.natAbs : ℤ), 1⟩ : NumberField.RingOfIntegers K) : K) = _
    rw [QuadraticAlgebra.ringOfIntegersEquivHalf_symm_apply_coe]
    dsimp only [K]
    ext
    · simp [QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat]; ring
    · simp [QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat]
  have hα₀_pos : NumberField.IsTotallyPositive (α₀ : K) :=
    quadratic_alpha0_totallyPositive (Or.inl hα₀_coe)
  have hα₀_norm : Algebra.norm ℤ α₀ =
      (d.natAbs : ℤ) ^ 2 + (d.natAbs : ℤ) - (d - 1) / 4 := by
    change Algebra.norm ℤ (e.symm ⟨(d.natAbs : ℤ), 1⟩) = _
    rw [QuadraticAlgebra.norm_ringOfIntegersEquivHalf_symm]
    simp
  have hα₀_odd : Algebra.norm ℤ α₀ % 2 = 1 := by
    have hd4' : 4 * ((d - 1) / 4) = d - 1 := by omega
    have h4n : 4 * Algebra.norm ℤ α₀ = (2 * (d.natAbs : ℤ) + 1) ^ 2 - d := by
      linear_combination 4 * hα₀_norm - hd4'
    have hsq8 := sq_mod_eight_of_odd_int (z := 2 * (d.natAbs : ℤ) + 1) (by omega)
    have h8s : (2 * (d.natAbs : ℤ) + 1) ^ 2 =
        8 * (((2 * (d.natAbs : ℤ) + 1) ^ 2) / 8) + 1 := by omega
    have hd8' : d = 8 * (d / 8) + 5 := by omega
    have h4eq : Algebra.norm ℤ α₀ =
        2 * (((2 * (d.natAbs : ℤ) + 1) ^ 2) / 8 - d / 8) - 1 := by
      apply mul_left_cancel₀ (by decide : (4 : ℤ) ≠ 0)
      linear_combination h4n + h8s - hd8'
    omega
  obtain ⟨𝔭, hdeg, β, hspan, hβ_pos, hβ_congr⟩ :=
    (infinite_primes_in_rayClass_two_univ K α₀ hα₀_pos hα₀_odd).nonempty
  have hp_prime : (Ideal.absNorm 𝔭.asIdeal).Prime :=
    not_not.mp ((TauCeti.mem_higherDegreePrimes_iff_not_prime_absNorm).not.mp hdeg)
  have hβ_ne : β ≠ 0 := by
    intro h0; apply 𝔭.ne_bot; rw [hspan, h0, Ideal.span_singleton_eq_bot]
  have hβ_norm_pos : 0 < Algebra.norm ℤ β := by
    have hQ : 0 < Algebra.norm ℚ (β : K) := NumberField.norm_pos_of_isTotallyPositive
      (NumberField.RingOfIntegers.coe_ne_zero_iff.mpr hβ_ne) hβ_pos
    rw [← Algebra.coe_norm_int] at hQ
    exact_mod_cast hQ
  have hp_eq_norm : (Ideal.absNorm 𝔭.asIdeal : ℤ) = Algebra.norm ℤ β := by
    rw [hspan, Ideal.absNorm_span_singleton, Int.natCast_natAbs, abs_of_pos hβ_norm_pos]
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hβ_congr
  have he_sub : e β - e α₀ = 2 * e q := by rw [← map_sub, hq, map_mul, map_ofNat]
  have he_α₀ : e α₀ = ⟨(d.natAbs : ℤ), 1⟩ := e.apply_symm_apply _
  let k : ℤ := (e q).im
  have he_im : (e β).im = 2 * k + 1 := by
    have him := congrArg QuadraticAlgebra.im he_sub
    rw [QuadraticAlgebra.im_sub, he_α₀, QuadraticAlgebra.im_mul,
      QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat] at him
    dsimp only [k]; linarith
  let m : ℤ := (e β).re + k
  have h4p : 4 * (Ideal.absNorm 𝔭.asIdeal : ℤ) =
      (2 * m + 1) ^ 2 - d * (2 * k + 1) ^ 2 := by
    have hnb : Algebra.norm ℤ β =
        (e β).re ^ 2 + (e β).re * (e β).im - (d - 1) / 4 * (e β).im ^ 2 := by
      calc Algebra.norm ℤ β
        _ = Algebra.norm ℤ (e.symm (e β)) := by rw [e.symm_apply_apply]
        _ = _ := QuadraticAlgebra.norm_ringOfIntegersEquivHalf_symm hsf _ _
    have hd4' : 4 * ((d - 1) / 4) = d - 1 := by omega
    have hm_eq : 2 * m + 1 = 2 * (e β).re + (e β).im := by dsimp only [m]; linarith
    calc 4 * (Ideal.absNorm 𝔭.asIdeal : ℤ)
      _ = 4 * ((e β).re ^ 2 + (e β).re * (e β).im - (d - 1) / 4 * (e β).im ^ 2) := by
            rw [hp_eq_norm, hnb]
      _ = (2 * (e β).re + (e β).im) ^ 2 - (4 * ((d - 1) / 4) + 1) * (e β).im ^ 2 := by ring
      _ = (2 * m + 1) ^ 2 - d * (2 * k + 1) ^ 2 := by rw [hd4', hm_eq, he_im]; ring
  exact ⟨Ideal.absNorm 𝔭.asIdeal, m, k, hp_prime, h4p⟩

end Papers.arxiv_2211_05010
