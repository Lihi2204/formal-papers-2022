module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dieter van Melkebeek and Andrew Morgan,
   "Polynomial Identity Testing via Evaluation of Rational Functions", lipics-itcs-2022-119, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2022.119. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2022_119.Defs
public import Mathlib.Data.NNRat.Defs
public import Mathlib.RingTheory.Ideal.Prime
public import Mathlib.RingTheory.Localization.FractionRing

import CslibFrontier.Foundations.Data.MvPolynomial.SchwartzZippel
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Data.Fintype.Pi
import Mathlib.FieldTheory.Separable
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic

/-!
# Appendix results: Rational Schwartz-Zippel, generic seeds, and SV–RFE equivalence

This module formalizes Appendix A and Appendix B of the paper:
- **Lemma 21** (`lemma21_rational_schwartz_zippel`): union-bound Schwartz-Zippel estimate for a
  nonzero rational function `g / h`, together with a compiling witness
  (`lemma21_counterexample_zero_num`) documenting the necessity of `g ≠ 0` and `h ≠ 0`.
- **Generic formal seed equivalence** (`mem_rfeVanishingIdeal_iff_generic`,
  `mem_svVanishingIdeal_iff_generic`) and primality of `Van[RFE_l^k]`
  (`rfeVanishingIdeal_isPrime`).
- **Lemma 23** (`lemma23_sv_iff_rfe`): equivalence up to invertible diagonal rescaling between
  `Van[SV^l]` and `Van[RFE_l^{l-1}]` for all `l ≥ 1`, and subsumption of `RFE_l^k` by
  `SV^{max(k+1, l)}` (`rfe_subsumed_by_sv`).
-/

public section

open scoped Polynomial NNRat

namespace Papers.lipics_itcs_2022_119

universe u

/-- Variable index type for the generic `RFE_l^k` seed: `k + 1` numerator coefficients and
`l + 1` denominator coefficients. -/
abbrev RFECoeffVar (k l : ℕ) : Type := Fin (k + 1) ⊕ Fin (l + 1)

/-- The generic rational function field `F(u_0, ..., u_k, v_0, ..., v_l)` for `RFE_l^k`. -/
abbrev RFEGenericField (F : Type u) [Field F] (k l : ℕ) : Type u :=
  FractionRing (MvPolynomial (RFECoeffVar k l) F)

/-- The generic numerator polynomial `∑_{c=0}^k u_c α^c` over `RFEGenericField F k l`. -/
@[expose] noncomputable def rfeGenericNum (F : Type u) [Field F] (k l : ℕ) :
    (RFEGenericField F k l)[X] :=
  ∑ c : Fin (k + 1),
    Polynomial.C (algebraMap (MvPolynomial (RFECoeffVar k l) F) (RFEGenericField F k l)
      (MvPolynomial.X (Sum.inl c))) * Polynomial.X ^ (c : ℕ)

/-- The generic denominator polynomial `∑_{c=0}^l v_c α^c` over `RFEGenericField F k l`. -/
@[expose] noncomputable def rfeGenericDen (F : Type u) [Field F] (k l : ℕ) :
    (RFEGenericField F k l)[X] :=
  ∑ c : Fin (l + 1),
    Polynomial.C (algebraMap (MvPolynomial (RFECoeffVar k l) F) (RFEGenericField F k l)
      (MvPolynomial.X (Sum.inr c))) * Polynomial.X ^ (c : ℕ)

/-- Variable index type for the generic `SV^l` seed `(y_1, ..., y_l, z_1, ..., z_l)`. -/
abbrev SVVar (l : ℕ) : Type := Fin l ⊕ Fin l

/-- The generic rational function field `F(y_1, ..., y_l, z_1, ..., z_l)` for `SV^l`. -/
abbrev SVGenericField (F : Type u) [Field F] (l : ℕ) : Type u :=
  FractionRing (MvPolynomial (SVVar l) F)

variable {F : Type u} [Field F] {n : ℕ}

section Lemma21

/-- **Lemma 21 (Rational Schwartz-Zippel)**: For nonzero multivariate polynomials `g, h` of total
degree at most `d` over a field `F` and a finite subset `S ⊆ F`, the fraction of points in `S^m`
at which `g / h` vanishes or is undefined (`g(τ) = 0 ∨ h(τ) = 0`) is at most `2 * d / |S|`.

Note: the hypotheses `hg : g ≠ 0` and `hh : h ≠ 0` are required (see
`lemma21_counterexample_zero_num`). -/
theorem lemma21_rational_schwartz_zippel [DecidableEq F] {m d : ℕ}
    {g h : MvPolynomial (Fin m) F} (hg : g ≠ 0) (hh : h ≠ 0)
    (hdeg_g : g.totalDegree ≤ d) (hdeg_h : h.totalDegree ≤ d) (S : Finset F) :
    (({τ ∈ Fintype.piFinset (fun _ : Fin m => S) |
        MvPolynomial.eval τ g = 0 ∨ MvPolynomial.eval τ h = 0}).card : ℚ≥0) /
      ((S.card : ℚ≥0) ^ m) ≤ (2 * d : ℚ≥0) / S.card := by
  have hsub :
      {τ ∈ Fintype.piFinset (fun _ : Fin m => S) |
        MvPolynomial.eval τ g = 0 ∨ MvPolynomial.eval τ h = 0} ⊆
      {τ ∈ Fintype.piFinset (fun _ : Fin m => S) | MvPolynomial.eval τ g = 0} ∪
      {τ ∈ Fintype.piFinset (fun _ : Fin m => S) | MvPolynomial.eval τ h = 0} := by
    intro τ hτ
    rw [Finset.mem_filter] at hτ
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    rcases hτ.2 with h1 | h2
    · exact Or.inl ⟨hτ.1, h1⟩
    · exact Or.inr ⟨hτ.1, h2⟩
  have hcard :
      (({τ ∈ Fintype.piFinset (fun _ : Fin m => S) |
          MvPolynomial.eval τ g = 0 ∨ MvPolynomial.eval τ h = 0}).card : ℚ≥0) ≤
      (({τ ∈ Fintype.piFinset (fun _ : Fin m => S) | MvPolynomial.eval τ g = 0}).card : ℚ≥0) +
      (({τ ∈ Fintype.piFinset (fun _ : Fin m => S) | MvPolynomial.eval τ h = 0}).card : ℚ≥0) := by
    have hnat := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    exact_mod_cast hnat
  have hsz_g := MvPolynomial.schwartz_zippel_totalDegree_fintype hg S
  have hsz_h := MvPolynomial.schwartz_zippel_totalDegree_fintype hh S
  rw [Fintype.card_fin] at hsz_g hsz_h
  have h1 :
      (({τ ∈ Fintype.piFinset (fun _ : Fin m => S) |
          MvPolynomial.eval τ g = 0 ∨ MvPolynomial.eval τ h = 0}).card : ℚ≥0) /
        ((S.card : ℚ≥0) ^ m) ≤
      (({τ ∈ Fintype.piFinset (fun _ : Fin m => S) | MvPolynomial.eval τ g = 0}).card : ℚ≥0) /
        ((S.card : ℚ≥0) ^ m) +
      (({τ ∈ Fintype.piFinset (fun _ : Fin m => S) | MvPolynomial.eval τ h = 0}).card : ℚ≥0) /
        ((S.card : ℚ≥0) ^ m) := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right hcard zero_le
  have h2 : (g.totalDegree : ℚ≥0) / S.card + (h.totalDegree : ℚ≥0) / S.card ≤
      (2 * d : ℚ≥0) / S.card := by
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ zero_le
    have hg' : (g.totalDegree : ℚ≥0) ≤ d := by exact_mod_cast hdeg_g
    have hh' : (h.totalDegree : ℚ≥0) ≤ d := by exact_mod_cast hdeg_h
    calc (g.totalDegree : ℚ≥0) + h.totalDegree
        ≤ (d : ℚ≥0) + d := add_le_add hg' hh'
      _ = 2 * d := by ring
  exact h1.trans ((add_le_add hsz_g hsz_h).trans h2)

/-- Witness showing that the non-vanishing hypotheses `g ≠ 0` and `h ≠ 0` in Lemma 21 are
necessary: when `g = 0`, `h = 1`, `d = 0`, and `S = {0, 1} ⊆ ℚ`, the probability that `g = 0 ∨
h = 0` is `1`, strictly exceeding `2 * d / |S| = 0`. -/
theorem lemma21_counterexample_zero_num :
    let g : MvPolynomial (Fin 1) ℚ := 0
    let h : MvPolynomial (Fin 1) ℚ := 1
    let S : Finset ℚ := {0, 1}
    g.totalDegree ≤ 0 ∧ h.totalDegree ≤ 0 ∧
      ¬ ((({τ ∈ Fintype.piFinset (fun _ : Fin 1 => S) |
          MvPolynomial.eval τ g = 0 ∨ MvPolynomial.eval τ h = 0}).card : ℚ≥0) /
        ((S.card : ℚ≥0) ^ 1) ≤ (2 * (0 : ℕ) : ℚ≥0) / S.card) := by
  refine ⟨by simp only [MvPolynomial.totalDegree_zero, le_refl],
    by simp only [MvPolynomial.totalDegree_one, le_refl], ?_⟩
  have hfilter :
      {τ ∈ Fintype.piFinset (fun _ : Fin 1 => ({0, 1} : Finset ℚ)) |
        MvPolynomial.eval τ (0 : MvPolynomial (Fin 1) ℚ) = 0 ∨
        MvPolynomial.eval τ (1 : MvPolynomial (Fin 1) ℚ) = 0} =
      Fintype.piFinset (fun _ : Fin 1 => ({0, 1} : Finset ℚ)) := by
    ext τ
    simp only [Finset.mem_filter, map_zero, true_or, and_true]
  rw [hfilter, Fintype.card_piFinset_const]
  have hcard : (({0, 1} : Finset ℚ).card : ℚ≥0) = 2 := by
    norm_num
  rw [hcard]
  norm_num

end Lemma21

section GenericSeed

/-- The polynomial expression for `rfeGenericNum` evaluated at `a i` in the coefficient ring
`MvPolynomial (RFECoeffVar k l) F`. -/
private noncomputable def rfeGenericNumPoly (a : Fin n → F) (k l : ℕ) (i : Fin n) :
    MvPolynomial (RFECoeffVar k l) F :=
  ∑ c : Fin (k + 1), MvPolynomial.X (Sum.inl c) * MvPolynomial.C (a i ^ (c : ℕ))

/-- The polynomial expression for `rfeGenericDen` evaluated at `a i` in the coefficient ring
`MvPolynomial (RFECoeffVar k l) F`. -/
private noncomputable def rfeGenericDenPoly (a : Fin n → F) (k l : ℕ) (i : Fin n) :
    MvPolynomial (RFECoeffVar k l) F :=
  ∑ c : Fin (l + 1), MvPolynomial.X (Sum.inr c) * MvPolynomial.C (a i ^ (c : ℕ))

private theorem algHom_aeval {R S : Type*} [CommSemiring R] [CommSemiring S]
    [Algebra F R] [Algebra F S] (φ : R →ₐ[F] S) (v : Fin n → R) (p : MvPolynomial (Fin n) F) :
    φ (MvPolynomial.aeval v p) = MvPolynomial.aeval (fun i => φ (v i)) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp only [MvPolynomial.aeval_C, AlgHom.commutes]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, MvPolynomial.aeval_X, hp]

private theorem rfeGenericNum_eval (a : Fin n → F) (k l : ℕ) (i : Fin n) :
    (rfeGenericNum F k l).eval (algebraMap F (RFEGenericField F k l) (a i)) =
      algebraMap (MvPolynomial (RFECoeffVar k l) F) (RFEGenericField F k l)
        (rfeGenericNumPoly a k l i) := by
  rw [rfeGenericNum, rfeGenericNumPoly, ← Polynomial.coe_evalRingHom, map_sum, map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    map_mul, ← map_pow, ← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]

private theorem rfeGenericDen_eval (a : Fin n → F) (k l : ℕ) (i : Fin n) :
    (rfeGenericDen F k l).eval (algebraMap F (RFEGenericField F k l) (a i)) =
      algebraMap (MvPolynomial (RFECoeffVar k l) F) (RFEGenericField F k l)
        (rfeGenericDenPoly a k l i) := by
  rw [rfeGenericDen, rfeGenericDenPoly, ← Polynomial.coe_evalRingHom, map_sum, map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    map_mul, ← map_pow, ← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]

private theorem rfeGenericDenPoly_ne_zero (a : Fin n → F) (k l : ℕ) (i : Fin n) :
    rfeGenericDenPoly a k l i ≠ 0 := by
  intro h0
  let ev : RFECoeffVar k l → F := fun
    | Sum.inl _ => 0
    | Sum.inr c => if (c : ℕ) = 0 then 1 else 0
  have h1 := congrArg (MvPolynomial.eval ev) h0
  rw [map_zero, rfeGenericDenPoly, map_sum] at h1
  have hsum : ∑ c : Fin (l + 1), MvPolynomial.eval ev
      (MvPolynomial.X (Sum.inr c) * MvPolynomial.C (a i ^ (c : ℕ))) = 1 := by
    rw [Finset.sum_eq_single (0 : Fin (l + 1))]
    · simp only [map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C, Fin.val_zero, ↓reduceIte,
        pow_zero, mul_one, ev]
    · intro c _ hc
      have hne : (c : ℕ) ≠ 0 := fun h => hc (Fin.ext h)
      simp only [map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C, hne, ↓reduceIte, zero_mul, ev]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  rw [hsum] at h1
  exact one_ne_zero h1

/-- The generic pair `(rfeGenericNum F k l, rfeGenericDen F k l)` is a valid `RFE_l^k` seed over
`RFEGenericField F k l`. -/
theorem isRFESeed_generic (a : Fin n → F) (k l : ℕ) :
    IsRFESeed a k l (rfeGenericNum F k l) (rfeGenericDen F k l) := by
  refine ⟨?_, ?_, ?_⟩
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun c _ => ?_
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp c.2)
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun c _ => ?_
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp c.2)
  · intro i
    rw [rfeGenericDen_eval]
    intro h0
    exact rfeGenericDenPoly_ne_zero a k l i
      ((IsFractionRing.injective (MvPolynomial (RFECoeffVar k l) F) (RFEGenericField F k l))
        (h0.trans (map_zero _).symm))

/-- Numerator obtained by multiplying `p(num / den)` by `∏ i, den i ^ p.totalDegree`. -/
private noncomputable def clearDenomPoly {R : Type*} [CommRing R] [Algebra F R]
    (num den : Fin n → R) (p : MvPolynomial (Fin n) F) : R :=
  ∑ d ∈ p.support,
    algebraMap F R (p.coeff d) *
      ∏ i : Fin n, num i ^ d i * den i ^ (p.totalDegree - d i)

private theorem map_clearDenomPoly {R K : Type*} [CommRing R] [Field K]
    [Algebra F R] [Algebra F K] (ψ : R →ₐ[F] K)
    (num den : Fin n → R) (hden : ∀ i, ψ (den i) ≠ 0) (p : MvPolynomial (Fin n) F) :
    ψ (clearDenomPoly num den p) =
      (∏ i : Fin n, ψ (den i) ^ p.totalDegree) *
        MvPolynomial.aeval (fun i => ψ (num i) / ψ (den i)) p := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Finset.mul_sum]
  simp only [clearDenomPoly, map_sum, map_mul, map_prod, map_pow, AlgHom.commutes]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hle : ∀ i, d i ≤ p.totalDegree := by
    intro i
    by_cases hi : i ∈ d.support
    · exact (Finset.single_le_sum (f := fun j => d j) (fun _ _ => Nat.zero_le _) hi).trans
        (MvPolynomial.le_totalDegree hd)
    · rw [Finsupp.notMem_support_iff.mp hi]
      exact Nat.zero_le _
  have hprod :
      (∏ i : Fin n, ψ (den i) ^ p.totalDegree) *
        (∏ i : Fin n, (ψ (num i) / ψ (den i)) ^ d i) =
      ∏ i : Fin n, ψ (num i) ^ d i * ψ (den i) ^ (p.totalDegree - d i) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [div_pow, mul_div_assoc', div_eq_iff (pow_ne_zero _ (hden i))]
    have hadd : p.totalDegree - d i + d i = p.totalDegree := Nat.sub_add_cancel (hle i)
    calc ψ (den i) ^ p.totalDegree * ψ (num i) ^ d i
        = ψ (num i) ^ d i * (ψ (den i) ^ (p.totalDegree - d i) * ψ (den i) ^ d i) := by
            rw [← pow_add, hadd, mul_comm]
      _ = ψ (num i) ^ d i * ψ (den i) ^ (p.totalDegree - d i) * ψ (den i) ^ d i := by
            ring
  rw [← hprod]
  ring

/-- A polynomial belongs to `Van[RFE_l^k]` if and only if it vanishes at the single generic
formal `RFE_l^k` seed over `RFEGenericField F k l`. -/
theorem mem_rfeVanishingIdeal_iff_generic {a : Fin n → F} {k l : ℕ}
    {p : MvPolynomial (Fin n) F} :
    p ∈ rfeVanishingIdeal a k l ↔
      MvPolynomial.aeval (rfePoint a (rfeGenericNum F k l) (rfeGenericDen F k l)) p = 0 := by
  constructor
  · intro hp
    exact hp (RFEGenericField F k l) (rfeGenericNum F k l) (rfeGenericDen F k l)
      (isRFESeed_generic a k l)
  · intro hgen K _ _ g h ⟨hg, hh, hne⟩
    let φ := IsScalarTower.toAlgHom F (MvPolynomial (RFECoeffVar k l) F) (RFEGenericField F k l)
    have hφ_den : ∀ i, φ (rfeGenericDenPoly a k l i) ≠ 0 := by
      intro i
      change algebraMap (MvPolynomial (RFECoeffVar k l) F) (RFEGenericField F k l)
        (rfeGenericDenPoly a k l i) ≠ 0
      rw [← rfeGenericDen_eval]
      exact (isRFESeed_generic a k l).2.2 i
    have hφP := map_clearDenomPoly φ (rfeGenericNumPoly a k l) (rfeGenericDenPoly a k l) hφ_den p
    have hpt_eq : (fun i => φ (rfeGenericNumPoly a k l i) / φ (rfeGenericDenPoly a k l i)) =
        rfePoint a (rfeGenericNum F k l) (rfeGenericDen F k l) := by
      ext i
      simp only [φ, IsScalarTower.coe_toAlgHom', rfePoint_apply, rfeGenericNum_eval,
        rfeGenericDen_eval]
    rw [hpt_eq, hgen, mul_zero] at hφP
    have hP0 : clearDenomPoly (rfeGenericNumPoly a k l) (rfeGenericDenPoly a k l) p = 0 :=
      (IsFractionRing.injective (MvPolynomial (RFECoeffVar k l) F) (RFEGenericField F k l))
        (hφP.trans (map_zero _).symm)
    let ψ : MvPolynomial (RFECoeffVar k l) F →ₐ[F] K :=
      MvPolynomial.aeval (fun
        | Sum.inl c => g.coeff (c : ℕ)
        | Sum.inr c => h.coeff (c : ℕ))
    have hψ_num : ∀ i, ψ (rfeGenericNumPoly a k l i) = g.eval (algebraMap F K (a i)) := by
      intro i
      rw [rfeGenericNumPoly, map_sum, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hg),
        ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun c _ => ?_
      simp only [ψ, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_C, map_pow]
    have hψ_den : ∀ i, ψ (rfeGenericDenPoly a k l i) = h.eval (algebraMap F K (a i)) := by
      intro i
      rw [rfeGenericDenPoly, map_sum, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hh),
        ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun c _ => ?_
      simp only [ψ, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_C, map_pow]
    have hψ_den_ne : ∀ i, ψ (rfeGenericDenPoly a k l i) ≠ 0 := fun i => by
      rw [hψ_den i]; exact hne i
    have hψP := map_clearDenomPoly ψ (rfeGenericNumPoly a k l) (rfeGenericDenPoly a k l)
      hψ_den_ne p
    rw [hP0, map_zero] at hψP
    have hprod_ne : (∏ i : Fin n, ψ (rfeGenericDenPoly a k l i) ^ p.totalDegree) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hψ_den_ne i)
    have hval0 : MvPolynomial.aeval
        (fun i => ψ (rfeGenericNumPoly a k l i) / ψ (rfeGenericDenPoly a k l i)) p = 0 :=
      (mul_eq_zero.mp hψP.symm).resolve_left hprod_ne
    have hpt_K : (fun i => ψ (rfeGenericNumPoly a k l i) / ψ (rfeGenericDenPoly a k l i)) =
        rfePoint a g h := by
      ext i
      rw [rfePoint_apply, hψ_num i, hψ_den i]
    rw [hpt_K] at hval0
    exact hval0

/-- `Van[RFE_l^k]` is a prime ideal of `F[x_1, ..., x_n]`. -/
theorem rfeVanishingIdeal_isPrime (a : Fin n → F) (k l : ℕ) :
    (rfeVanishingIdeal a k l).IsPrime := by
  refine ⟨?_, ?_⟩
  · intro htop
    have h1 : (1 : MvPolynomial (Fin n) F) ∈ rfeVanishingIdeal a k l :=
      htop ▸ Submodule.mem_top
    rw [mem_rfeVanishingIdeal_iff_generic, map_one] at h1
    exact one_ne_zero h1
  · intro p q hpq
    rw [mem_rfeVanishingIdeal_iff_generic, map_mul, mul_eq_zero] at hpq
    rcases hpq with hp | hq
    · exact Or.inl (mem_rfeVanishingIdeal_iff_generic.mpr hp)
    · exact Or.inr (mem_rfeVanishingIdeal_iff_generic.mpr hq)

/-- A polynomial belongs to `Van[SV^l]` iff it vanishes at the generic `SV^l` point over
`SVGenericField F l`. -/
theorem mem_svVanishingIdeal_iff_generic {a : Fin n → F} {l : ℕ} {p : MvPolynomial (Fin n) F} :
    p ∈ svVanishingIdeal a l ↔
      MvPolynomial.aeval
        (svPoint a
          (fun j : Fin l => algebraMap (MvPolynomial (SVVar l) F) (SVGenericField F l)
            (MvPolynomial.X (Sum.inl j)))
          (fun j : Fin l => algebraMap (MvPolynomial (SVVar l) F) (SVGenericField F l)
            (MvPolynomial.X (Sum.inr j))))
        p = 0 := by
  constructor
  · intro hp
    exact hp (SVGenericField F l) _ _
  · intro hgen K _ _ y z
    let q_sv : Fin n → MvPolynomial (SVVar l) F := fun i =>
      ∑ j : Fin l, MvPolynomial.X (Sum.inr j) *
        ∏ i' ∈ Finset.univ.erase i,
          (MvPolynomial.X (Sum.inl j) - MvPolynomial.C (a i')) *
            MvPolynomial.C ((a i - a i')⁻¹)
    let φ := IsScalarTower.toAlgHom F (MvPolynomial (SVVar l) F) (SVGenericField F l)
    let ψ : MvPolynomial (SVVar l) F →ₐ[F] K :=
      MvPolynomial.aeval (fun
        | Sum.inl j => y j
        | Sum.inr j => z j)
    have hmap : ∀ (L : Type u) [Field L] [Algebra F L] (η : MvPolynomial (SVVar l) F →ₐ[F] L)
        (y' z' : Fin l → L),
        (∀ j, η (MvPolynomial.X (Sum.inl j)) = y' j) →
        (∀ j, η (MvPolynomial.X (Sum.inr j)) = z' j) →
        ∀ i, η (q_sv i) = svPoint a y' z' i := by
      intro L _ _ η y' z' hy' hz' i
      simp only [q_sv, svPoint_apply, svLagrange_eq_prod, map_sum, map_mul, map_prod, map_sub,
        ← MvPolynomial.algebraMap_eq, AlgHom.commutes, hy', hz', map_inv₀, div_eq_mul_inv]
    have hφ : ∀ i, φ (q_sv i) =
        svPoint a
          (fun j => algebraMap (MvPolynomial (SVVar l) F) (SVGenericField F l)
            (MvPolynomial.X (Sum.inl j)))
          (fun j => algebraMap (MvPolynomial (SVVar l) F) (SVGenericField F l)
            (MvPolynomial.X (Sum.inr j))) i :=
      hmap (SVGenericField F l) φ _ _ (fun _ => rfl) (fun _ => rfl)
    have hψ : ∀ i, ψ (q_sv i) = svPoint a y z i :=
      hmap K ψ y z (fun j => MvPolynomial.aeval_X _ _) (fun j => MvPolynomial.aeval_X _ _)
    have hcomp_φ : φ (MvPolynomial.aeval q_sv p) = 0 := by
      rw [algHom_aeval]
      have hfun : (fun i => φ (q_sv i)) = svPoint a
          (fun j => algebraMap (MvPolynomial (SVVar l) F) (SVGenericField F l)
            (MvPolynomial.X (Sum.inl j)))
          (fun j => algebraMap (MvPolynomial (SVVar l) F) (SVGenericField F l)
            (MvPolynomial.X (Sum.inr j))) := funext hφ
      rw [hfun]
      exact hgen
    have hp0 : MvPolynomial.aeval q_sv p = 0 :=
      (IsFractionRing.injective (MvPolynomial (SVVar l) F) (SVGenericField F l))
        (hcomp_φ.trans (map_zero _).symm)
    have hcomp_ψ := congrArg ψ hp0
    rw [map_zero, algHom_aeval] at hcomp_ψ
    have hfun' : (fun i => ψ (q_sv i)) = svPoint a y z := funext hψ
    rw [hfun'] at hcomp_ψ
    exact hcomp_ψ

end GenericSeed

section Lemma23

private theorem coeff_finset_sum_poly {R ι : Type*} [Semiring R] (s : Finset ι)
    (f : ι → R[X]) (m : ℕ) : (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, Polynomial.coeff_zero]
  | insert a s ha ih => simp only [Finset.sum_insert ha, Polynomial.coeff_add, ih]

private theorem rfeGenericDen_coeff (k l : ℕ) (m : ℕ) :
    (rfeGenericDen F k l).coeff m =
      if h : m < l + 1 then
        algebraMap (MvPolynomial (RFECoeffVar k l) F) (RFEGenericField F k l)
          (MvPolynomial.X (Sum.inr ⟨m, h⟩))
      else 0 := by
  rw [rfeGenericDen, coeff_finset_sum_poly]
  split_ifs with hm
  · rw [Finset.sum_eq_single ⟨m, hm⟩]
    · rw [Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl]
    · intro c _ hne
      rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (fun h => hne (Fin.ext h.symm))]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · refine Finset.sum_eq_zero fun c _ => ?_
    rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (fun (h : m = (c : ℕ)) => hm (h ▸ c.2))]

private theorem rfeGenericDen_natDegree (k l : ℕ) :
    (rfeGenericDen F k l).natDegree = l := by
  refine le_antisymm (isRFESeed_generic (n := 0) Fin.elim0 k l).2.1 ?_
  refine Polynomial.le_natDegree_of_ne_zero ?_
  rw [rfeGenericDen_coeff, dite_eq_left (Nat.lt_succ_self l)]
  intro h0
  have hX : (MvPolynomial.X (Sum.inr ⟨l, Nat.lt_succ_self l⟩) :
      MvPolynomial (RFECoeffVar k l) F) = 0 :=
    (IsFractionRing.injective (MvPolynomial (RFECoeffVar k l) F) (RFEGenericField F k l))
      (h0.trans (map_zero _).symm)
  exact MvPolynomial.X_ne_zero _ hX

/-- The generic denominator polynomial `rfeGenericDen F k l` is separable whenever `l ≥ 1`
(in every characteristic). -/
private theorem rfeGenericDen_separable (k l : ℕ) (hl : 1 ≤ l) :
    (rfeGenericDen F k l).Separable := by
  classical
  set h := rfeGenericDen F k l
  set y₀ : RFECoeffVar k l := Sum.inr ⟨0, Nat.zero_lt_succ l⟩
  set R := MvPolynomial (RFECoeffVar k l) F
  set K := RFEGenericField F k l
  have hh'_ne : Polynomial.derivative h ≠ 0 := by
    intro h0
    have hcoeff : (Polynomial.derivative h).coeff 0 = 0 := by rw [h0, Polynomial.coeff_zero]
    rw [Polynomial.coeff_derivative, zero_add, Nat.cast_zero, zero_add, mul_one,
      rfeGenericDen_coeff, dite_eq_left (Nat.succ_lt_succ hl)] at hcoeff
    have hX : (MvPolynomial.X (Sum.inr ⟨1, Nat.succ_lt_succ hl⟩) : R) = 0 :=
      (IsFractionRing.injective R K) (hcoeff.trans (map_zero _).symm)
    exact MvPolynomial.X_ne_zero _ hX
  rw [Polynomial.Separable]
  by_contra hnc
  set g := EuclideanDomain.gcd h (Polynomial.derivative h)
  have hg_dvd_h : g ∣ h := EuclideanDomain.gcd_dvd_left _ _
  have hg_dvd_h' : g ∣ Polynomial.derivative h := EuclideanDomain.gcd_dvd_right _ _
  have hg_ne_zero : g ≠ 0 := fun hg0 => hh'_ne (zero_dvd_iff.mp (hg0 ▸ hg_dvd_h'))
  have hg_not_unit : ¬ IsUnit g := fun hu => by
    apply hnc
    rcases hu with ⟨u, hu⟩
    have hbez := EuclideanDomain.gcd_eq_gcd_ab h (Polynomial.derivative h)
    refine ⟨EuclideanDomain.gcdA h (Polynomial.derivative h) * (u⁻¹ : K[X]ˣ),
      EuclideanDomain.gcdB h (Polynomial.derivative h) * (u⁻¹ : K[X]ˣ), ?_⟩
    calc EuclideanDomain.gcdA h (Polynomial.derivative h) * (u⁻¹ : K[X]ˣ) * h +
          EuclideanDomain.gcdB h (Polynomial.derivative h) * (u⁻¹ : K[X]ˣ) *
            Polynomial.derivative h
        = (h * EuclideanDomain.gcdA h (Polynomial.derivative h) +
            Polynomial.derivative h * EuclideanDomain.gcdB h (Polynomial.derivative h)) *
            (u⁻¹ : K[X]ˣ) := by ring
      _ = g * (u⁻¹ : K[X]ˣ) := by rw [← hbez]
      _ = (u : K[X]) * (u⁻¹ : K[X]ˣ) := by rw [hu]
      _ = 1 := Units.mul_inv u
  have hg_deg : 0 < g.natDegree := by
    by_contra hle
    push Not at hle
    have h0 : g.natDegree = 0 := Nat.eq_zero_of_le_zero hle
    have heq := Polynomial.eq_C_of_natDegree_eq_zero h0
    have hc0 : g.coeff 0 ≠ 0 := fun hc => hg_ne_zero (by rw [heq, hc, map_zero])
    exact hg_not_unit (by rw [heq]; exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0))
  -- Work in the splitting field `L` of `g` over `K`, where `g` has a root `r`.
  let L := g.SplittingField
  have hg_splits : (g.map (algebraMap K L)).Splits := Polynomial.SplittingField.splits g
  have hdeg_map : (g.map (algebraMap K L)).degree ≠ 0 := by
    have hne0 : g.map (algebraMap K L) ≠ 0 :=
      (Polynomial.map_ne_zero_iff (algebraMap K L).injective).mpr hg_ne_zero
    rw [Polynomial.degree_eq_natDegree hne0, Polynomial.natDegree_map]
    exact_mod_cast Nat.ne_of_gt hg_deg
  obtain ⟨r, hr⟩ := hg_splits.exists_eval_eq_zero hdeg_map
  have hr_h : (h.map (algebraMap K L)).eval r = 0 := by
    rcases hg_dvd_h with ⟨q, hq⟩
    rw [hq, Polynomial.map_mul, Polynomial.eval_mul, hr, zero_mul]
  have hr_h' : ((Polynomial.derivative h).map (algebraMap K L)).eval r = 0 := by
    rcases hg_dvd_h' with ⟨q, hq⟩
    rw [hq, Polynomial.map_mul, Polynomial.eval_mul, hr, zero_mul]
  -- Embed subring `R₀` (all variables except `y₀`) and fraction field `K₀` into `K` and `L`.
  let R₀ := MvPolynomial {v : RFECoeffVar k l // v ≠ y₀} F
  let K₀ := FractionRing R₀
  let embR : R₀ →+* R := (MvPolynomial.rename Subtype.val).toRingHom
  have hembR_inj : Function.Injective embR := MvPolynomial.rename_injective _ Subtype.val_injective
  let embK : K₀ →+* K :=
    IsFractionRing.lift (g := (algebraMap R K).comp embR)
      ((IsFractionRing.injective R K).comp hembR_inj)
  let algK₀K : Algebra K₀ K := embK.toAlgebra
  let algK₀L : Algebra K₀ L := ((algebraMap K L).comp embK).toAlgebra
  -- Lift `h'` to a nonzero polynomial `h'₀ ∈ K₀[X]` whose image in `K[X]` is `h'`.
  let h'₀ : K₀[X] :=
    ∑ c : Fin l,
      Polynomial.C (algebraMap R₀ K₀
        (MvPolynomial.X ⟨Sum.inr c.succ, fun heq =>
          Nat.succ_ne_zero c.1 (congrArg Fin.val (Sum.inr.inj heq))⟩) *
        ((c.succ : ℕ) : K₀)) * Polynomial.X ^ (c : ℕ)
  have hh'₀_map : h'₀.map embK = Polynomial.derivative h := by
    ext m
    rw [Polynomial.coeff_map, Polynomial.coeff_derivative]
    simp only [h'₀, coeff_finset_sum_poly, Polynomial.coeff_C_mul_X_pow]
    by_cases hm : m < l
    · rw [Finset.sum_eq_single ⟨m, hm⟩]
      · rw [ite_eq_left rfl, rfeGenericDen_coeff, dite_eq_left (Nat.succ_lt_succ hm),
          map_mul, map_natCast, Fin.val_succ, Nat.cast_add, Nat.cast_one]
        dsimp only [embK, embR]
        rw [IsFractionRing.lift_algebraMap, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, MvPolynomial.rename_X]
        rfl
      · intro c _ hne
        rw [ite_eq_right (fun hc => hne (Fin.ext hc.symm))]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    · rw [Finset.sum_eq_zero fun (c : Fin l) _ =>
          ite_eq_right (fun (hc : m = (c : ℕ)) => hm (hc ▸ c.2)),
        map_zero, rfeGenericDen_coeff, dite_eq_right (fun hlt => hm (Nat.lt_of_succ_lt_succ hlt)),
        zero_mul]
  have hh'₀_ne : h'₀ ≠ 0 := by
    intro h0
    apply hh'_ne
    rw [← hh'₀_map, h0, Polynomial.map_zero]
  have hr_int : @IsIntegral K₀ L _ _ algK₀L r := by
    refine @IsAlgebraic.isIntegral K₀ L _ _ algK₀L r ⟨h'₀, hh'₀_ne, ?_⟩
    rw [@Polynomial.aeval_def K₀ L _ _ algK₀L, Polynomial.eval₂_eq_eval_map]
    have hmap : h'₀.map ((algebraMap K L).comp embK) =
        (Polynomial.derivative h).map (algebraMap K L) := by
      rw [← hh'₀_map, Polynomial.map_map]
    exact hmap.symm ▸ hr_h'
  -- Express `y₀` in `L` as a polynomial in `r` with coefficients in `K₀`, so `y₀` is integral.
  have hy₀_eq : algebraMap K L (algebraMap R K (MvPolynomial.X y₀)) =
      - ∑ c : Fin l,
          ((algebraMap K L).comp embK) (algebraMap R₀ K₀
            (MvPolynomial.X ⟨Sum.inr c.succ, fun heq =>
              Nat.succ_ne_zero c.1 (congrArg Fin.val (Sum.inr.inj heq))⟩)) *
            r ^ (c.succ : ℕ) := by
    have hsum : (h.map (algebraMap K L)).eval r =
        algebraMap K L (algebraMap R K (MvPolynomial.X y₀)) +
        ∑ c : Fin l,
          ((algebraMap K L).comp embK) (algebraMap R₀ K₀
            (MvPolynomial.X ⟨Sum.inr c.succ, fun heq =>
              Nat.succ_ne_zero c.1 (congrArg Fin.val (Sum.inr.inj heq))⟩)) *
            r ^ (c.succ : ℕ) := by
      dsimp only [h]
      rw [rfeGenericDen, Polynomial.map_sum, ← Polynomial.coe_evalRingHom, map_sum,
        Fin.sum_univ_succ]
      simp only [Polynomial.coe_evalRingHom, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.map_pow, Polynomial.map_X, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, Fin.val_zero, pow_zero, mul_one]
      congr 1
      refine Finset.sum_congr rfl fun c _ => ?_
      congr 1
      dsimp only [embK, embR]
      rw [RingHom.comp_apply, IsFractionRing.lift_algebraMap, RingHom.comp_apply,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.rename_X]
    rw [hsum] at hr_h
    exact eq_neg_of_add_eq_zero_left hr_h
  have hy₀_int_L :
      @IsIntegral K₀ L _ _ algK₀L (algebraMap K L (algebraMap R K (MvPolynomial.X y₀))) := by
    rw [hy₀_eq]
    have hterm : ∀ c : Fin l, @IsIntegral K₀ L _ _ algK₀L
        (((algebraMap K L).comp embK) (algebraMap R₀ K₀
          (MvPolynomial.X ⟨Sum.inr c.succ, fun heq =>
            Nat.succ_ne_zero c.1 (congrArg Fin.val (Sum.inr.inj heq))⟩)) *
          r ^ (c.succ : ℕ)) := fun c =>
      @IsIntegral.mul K₀ L _ _ algK₀L _ _
        (@isIntegral_algebraMap K₀ L _ _ algK₀L _)
        (@IsIntegral.pow K₀ L _ _ algK₀L _ hr_int _)
    have hsum_int : ∀ s : Finset (Fin l), @IsIntegral K₀ L _ _ algK₀L
        (∑ c ∈ s, ((algebraMap K L).comp embK) (algebraMap R₀ K₀
          (MvPolynomial.X ⟨Sum.inr c.succ, fun heq =>
            Nat.succ_ne_zero c.1 (congrArg Fin.val (Sum.inr.inj heq))⟩)) *
          r ^ (c.succ : ℕ)) := fun s => by
      induction s using Finset.induction_on with
      | empty =>
        rw [Finset.sum_empty]
        exact @isIntegral_zero K₀ L _ _ algK₀L
      | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        exact @IsIntegral.add K₀ L _ _ algK₀L _ _ (hterm a) ih
    exact @IsIntegral.neg K₀ L _ _ algK₀L _ (hsum_int Finset.univ)
  -- Pull back integrality from `L` to `K` (since `algebraMap K L` is injective).
  rcases hy₀_int_L with ⟨P, hP_monic, hP_eval⟩
  have hP_eval_K : Polynomial.eval₂ embK (algebraMap R K (MvPolynomial.X y₀)) P = 0 := by
    apply (algebraMap K L).injective
    rw [map_zero, Polynomial.hom_eval₂]
    exact hP_eval
  -- Clear denominators of `P ∈ K₀[T]` to obtain a nonzero polynomial over `R₀` satisfied by `X y₀`.
  have hclear : ∀ d : ℕ, ∃ (s : R₀), s ≠ 0 ∧
      ∀ i ≤ d, ∃ r_i : R₀, algebraMap R₀ K₀ r_i = algebraMap R₀ K₀ s * P.coeff i := by
    intro d
    induction d with
    | zero =>
      obtain ⟨⟨a0, b0⟩, hb0⟩ := IsLocalization.surj (nonZeroDivisors R₀) (P.coeff 0)
      refine ⟨b0.1, mem_nonZeroDivisors_iff_ne_zero.mp b0.2, fun i hi => ?_⟩
      obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hi
      exact ⟨a0, by rw [mul_comm, hb0]⟩
    | succ d ih =>
      obtain ⟨s, hs, hih⟩ := ih
      obtain ⟨⟨ad, bd⟩, hbd⟩ := IsLocalization.surj (nonZeroDivisors R₀) (P.coeff (d + 1))
      refine ⟨s * bd.1, mul_ne_zero hs (mem_nonZeroDivisors_iff_ne_zero.mp bd.2), fun i hi => ?_⟩
      rcases Nat.le_succ_iff.mp hi with hle | rfl
      · obtain ⟨r_i, hr_i⟩ := hih i hle
        refine ⟨bd.1 * r_i, ?_⟩
        rw [map_mul, map_mul, hr_i]
        ring
      · refine ⟨s * ad, ?_⟩
        rw [map_mul, map_mul, mul_assoc, mul_comm (algebraMap R₀ K₀ bd.1), hbd]
  obtain ⟨s, hs, hcoeff_s⟩ := hclear P.natDegree
  choose coeffR hcoeffR using hcoeff_s
  let Q_sum : R := ∑ i : Fin (P.natDegree + 1),
    embR (coeffR i.1 (Nat.lt_succ_iff.mp i.2)) * (MvPolynomial.X y₀ : R) ^ (i : ℕ)
  have hQ_map : algebraMap R K Q_sum = 0 := by
    rw [map_sum]
    have hterm : ∀ i : Fin (P.natDegree + 1),
        algebraMap R K (embR (coeffR i.1 (Nat.lt_succ_iff.mp i.2)) *
            (MvPolynomial.X y₀ : R) ^ (i : ℕ)) =
          embK (algebraMap R₀ K₀ s) *
            (embK (P.coeff (i : ℕ)) * (algebraMap R K (MvPolynomial.X y₀)) ^ (i : ℕ)) := by
      intro i
      rw [map_mul, map_pow, ← mul_assoc, ← map_mul]
      congr 1
      have h1 : algebraMap R K (embR (coeffR i.1 (Nat.lt_succ_iff.mp i.2))) =
          embK (algebraMap R₀ K₀ (coeffR i.1 (Nat.lt_succ_iff.mp i.2))) := by
        simp only [embK, IsFractionRing.lift_algebraMap, RingHom.comp_apply]
      rw [h1, hcoeffR i.1 (Nat.lt_succ_iff.mp i.2)]
    simp_rw [hterm, ← Finset.mul_sum]
    have hsum_eq : ∑ i : Fin (P.natDegree + 1),
        embK (P.coeff (i : ℕ)) * (algebraMap R K (MvPolynomial.X y₀)) ^ (i : ℕ) =
        Polynomial.eval₂ embK (algebraMap R K (MvPolynomial.X y₀)) P := by
      rw [Polynomial.eval₂_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
    rw [hsum_eq, hP_eval_K, mul_zero]
  have hQ_zero : Q_sum = 0 :=
    (IsFractionRing.injective R K) (hQ_map.trans (map_zero _).symm)
  have htop_eq : coeffR P.natDegree (le_refl _) = s := by
    apply IsFractionRing.injective R₀ K₀
    rw [hcoeffR P.natDegree (le_refl _), hP_monic.coeff_natDegree, mul_one]
  have hs_supp : s.support.Nonempty := MvPolynomial.support_nonempty.mpr hs
  obtain ⟨d₀, hd₀⟩ := hs_supp
  let target : RFECoeffVar k l →₀ ℕ :=
    d₀.mapDomain Subtype.val + Finsupp.single y₀ P.natDegree
  have htarget_y₀ : target y₀ = P.natDegree := by
    simp only [target, Finsupp.add_apply, Finsupp.single_eq_same]
    have h0 : d₀.mapDomain Subtype.val y₀ = 0 := by
      rw [Finsupp.mapDomain_of_notMem_range]
      rintro ⟨⟨_, hne⟩, rfl⟩
      exact hne rfl
    rw [h0, zero_add]
  have hQ_coeff : Q_sum.coeff target = 0 := by
    rw [hQ_zero]; rfl
  rw [MvPolynomial.coeff_sum] at hQ_coeff
  have hterm_zero : ∀ i : Fin (P.natDegree + 1), i ≠ Fin.last P.natDegree →
      (embR (coeffR i.1 (Nat.lt_succ_iff.mp i.2)) *
        (MvPolynomial.X y₀ : R) ^ (i : ℕ)).coeff target = 0 := by
    intro i hi
    have hlt : (i : ℕ) < P.natDegree :=
      Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.2) (fun h => hi (Fin.ext h))
    rw [MvPolynomial.coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [Finset.mem_antidiagonal] at hx
    have hnot_y₀ :
        x.1 y₀ = 0 ∨ (embR (coeffR i.1 (Nat.lt_succ_iff.mp i.2))).coeff x.1 = 0 := by
      by_cases hx1 : x.1 y₀ = 0
      · exact Or.inl hx1
      · right
        dsimp only [embR]
        rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.coeff_rename_eq_zero]
        intro d hd
        have h1 := Finsupp.ext_iff.mp hd y₀
        have h0 : Finsupp.mapDomain Subtype.val d y₀ = 0 :=
          Finsupp.mapDomain_of_notMem_range d y₀ (by rintro ⟨⟨_, hne⟩, rfl⟩; exact hne rfl)
        exact absurd (h0.symm.trans h1).symm hx1
    rcases hnot_y₀ with hx10 | hzero
    · have hx2 : x.2 y₀ = P.natDegree := by
        have := Finsupp.ext_iff.mp hx y₀
        rw [Finsupp.add_apply, hx10, zero_add, htarget_y₀] at this
        exact this
      have hx2_ne : x.2 ≠ Finsupp.single y₀ (i : ℕ) := by
        intro heq
        have := Finsupp.ext_iff.mp heq y₀
        rw [Finsupp.single_eq_same, hx2] at this
        exact Nat.ne_of_gt hlt this
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial, ite_eq_right hx2_ne.symm,
        mul_zero]
    · rw [hzero, zero_mul]
  rw [Finset.sum_eq_single (Fin.last P.natDegree) (fun i _ hi => hterm_zero i hi)
    (fun hmem => absurd (Finset.mem_univ _) hmem)] at hQ_coeff
  simp only [Fin.val_last, htop_eq, MvPolynomial.X_pow_eq_monomial] at hQ_coeff
  have hmul_coeff :
      ((embR s * MvPolynomial.monomial (Finsupp.single y₀ P.natDegree) 1 :
          MvPolynomial (RFECoeffVar k l) F)).coeff target =
        ((embR s : MvPolynomial (RFECoeffVar k l) F)).coeff (d₀.mapDomain Subtype.val) * 1 :=
    MvPolynomial.coeff_mul_monomial (d₀.mapDomain Subtype.val) (Finsupp.single y₀ P.natDegree)
      (1 : F) (embR s)
  rw [hmul_coeff, mul_one] at hQ_coeff
  dsimp only [embR] at hQ_coeff
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    MvPolynomial.coeff_rename_mapDomain _ Subtype.val_injective] at hQ_coeff
  exact (MvPolynomial.mem_support_iff.mp hd₀) hQ_coeff

/-- **Lemma 23 (SV–RFE Equivalence)**: For any `l ≥ 1`, injective abscissas `a : Fin n → F`, and
polynomial `p ∈ F[x_1, ..., x_n]`, `p` vanishes on `SV^l` if and only if the diagonally rescaled
polynomial `rescaleHom (svRescaleCoeff a) p` vanishes on `RFE_l^{l-1}`. -/
theorem lemma23_sv_iff_rfe {a : Fin n → F} (ha : Function.Injective a) {l : ℕ} (hl : 1 ≤ l)
    (p : MvPolynomial (Fin n) F) :
    p ∈ svVanishingIdeal a l ↔
      rescaleHom (svRescaleCoeff a) p ∈ rfeVanishingIdeal a (l - 1) l := by
  constructor
  · -- (→) Embed `RFEGenericField F (l - 1) l` into the splitting field `L` of `rfeGenericDen`,
    -- where `h` splits into `l` distinct linear factors; apply Lagrange interpolation to express
    -- `rfePoint` as a rescaled `svPoint` over `L`.
    intro hp_sv
    rw [mem_rfeVanishingIdeal_iff_generic]
    set g := rfeGenericNum F (l - 1) l
    set h := rfeGenericDen F (l - 1) l
    set K := RFEGenericField F (l - 1) l
    let L := h.SplittingField
    have hsep : h.Separable := rfeGenericDen_separable (l - 1) l hl
    have hdeg : h.natDegree = l := rfeGenericDen_natDegree (l - 1) l
    have hsplits : (h.map (algebraMap K L)).Splits := Polynomial.SplittingField.splits h
    have hroots_card : (h.map (algebraMap K L)).roots.card = l := by
      rw [← Polynomial.Splits.natDegree_eq_card_roots hsplits, Polynomial.natDegree_map, hdeg]
    have hroots_nodup : (h.map (algebraMap K L)).roots.Nodup :=
      Polynomial.nodup_roots (hsep.map)
    let rootsList := (h.map (algebraMap K L)).roots.toList
    have hlen : rootsList.length = l := by
      rw [Multiset.length_toList, hroots_card]
    let τ : Fin l → L := fun j => rootsList.get (j.cast hlen.symm)
    have hτ_inj : Function.Injective τ := by
      intro j₁ j₂ heq
      have hnodup_list : rootsList.Nodup := by
        rwa [← Multiset.coe_nodup, Multiset.coe_toList]
      have hidx := (List.nodup_iff_injective_get.mp hnodup_list) heq
      exact Fin.ext (by simpa only [Fin.val_cast] using congrArg Fin.val hidx)
    have hτ_mem : ∀ j : Fin l, τ j ∈ (h.map (algebraMap K L)).roots := fun j =>
      Multiset.mem_toList.mp (List.get_mem _ _)
    have hroots_eq : (h.map (algebraMap K L)).roots = Finset.univ.val.map τ := by
      have hlist : List.ofFn τ = rootsList := by
        refine List.ext_get (by rw [List.length_ofFn, hlen]) fun i hi₁ hi₂ => ?_
        simp only [List.get_eq_getElem, List.getElem_ofFn, τ, Fin.cast_mk]
      have hfin : (Finset.univ : Finset (Fin l)).val.map τ = (List.ofFn τ : Multiset L) := by
        simp only [Fin.univ_val_map]
      rw [hfin, hlist, Multiset.coe_toList]
    have hL_prod : h.map (algebraMap K L) =
        Polynomial.C (h.map (algebraMap K L)).leadingCoeff *
          ∏ j : Fin l, (Polynomial.X - Polynomial.C (τ j)) := by
      have hfac := hsplits.eq_prod_roots
      rw [hroots_eq, Multiset.map_map] at hfac
      exact hfac
    have hlead_ne : (h.map (algebraMap K L)).leadingCoeff ≠ 0 := by
      rw [Polynomial.leadingCoeff_ne_zero]
      intro h0
      have := congrArg Polynomial.natDegree h0
      rw [Polynomial.natDegree_map, hdeg, Polynomial.natDegree_zero] at this
      exact Nat.ne_of_gt hl this
    have hτ_ne_a : ∀ (j : Fin l) (i : Fin n), τ j ≠ algebraMap F L (a i) := by
      intro j i heq
      have hroot : (h.map (algebraMap K L)).eval (τ j) = 0 :=
        Polynomial.isRoot_of_mem_roots (hτ_mem j)
      rw [heq] at hroot
      have hne_K := (isRFESeed_generic a (l - 1) l).2.2 i
      have hmap_eval : (h.map (algebraMap K L)).eval (algebraMap F L (a i)) =
          algebraMap K L (h.eval (algebraMap F K (a i))) := by
        rw [Polynomial.eval_map, IsScalarTower.algebraMap_apply F K L, ← Polynomial.eval₂_at_apply]
      rw [hmap_eval] at hroot
      exact hne_K ((algebraMap K L).injective (hroot.trans (map_zero _).symm))
    have hg_deg : (g.map (algebraMap K L)).degree <
        ((Finset.univ : Finset (Fin l)).card : WithBot ℕ) := by
      refine lt_of_le_of_lt Polynomial.degree_le_natDegree ?_
      rw [Polynomial.natDegree_map, Finset.card_fin]
      exact Nat.cast_lt.mpr
        (Nat.lt_of_le_of_lt (isRFESeed_generic a (l - 1) l).1 (Nat.sub_lt hl Nat.zero_lt_one))
    have hlag : g.map (algebraMap K L) =
        Lagrange.interpolate Finset.univ τ (fun j => (g.map (algebraMap K L)).eval (τ j)) :=
      Lagrange.eq_interpolate (Set.injOn_of_injective hτ_inj) hg_deg
    let z_L : Fin l → L := fun j =>
      -((g.map (algebraMap K L)).eval (τ j) /
          ((h.map (algebraMap K L)).leadingCoeff *
            ∏ j' ∈ Finset.univ.erase j, (τ j - τ j'))) /
        ∏ i' : Fin n, (τ j - algebraMap F L (a i'))
    have hpt_L : ∀ i : Fin n,
        svPoint a τ z_L i =
          algebraMap F L (svRescaleCoeff a i) *
            algebraMap K L (rfePoint a g h i) := by
      intro i
      have hprod_τ_ne : ∀ j : Fin l, (∏ j' ∈ Finset.univ.erase j, (τ j - τ j')) ≠ 0 :=
        fun j => Finset.prod_ne_zero_iff.mpr fun j' hj' =>
          sub_ne_zero.mpr fun heq => (Finset.mem_erase.mp hj').1 (hτ_inj heq).symm
      have hg_eval_L : algebraMap K L (g.eval (algebraMap F K (a i))) =
          (g.map (algebraMap K L)).eval (algebraMap F L (a i)) := by
        rw [Polynomial.eval_map, IsScalarTower.algebraMap_apply F K L, ← Polynomial.eval₂_at_apply]
      have hh_eval_L : algebraMap K L (h.eval (algebraMap F K (a i))) =
          (h.map (algebraMap K L)).leadingCoeff *
            ∏ j : Fin l, (algebraMap F L (a i) - τ j) := by
        have h1 : algebraMap K L (h.eval (algebraMap F K (a i))) =
            (h.map (algebraMap K L)).eval (algebraMap F L (a i)) := by
          rw [Polynomial.eval_map, IsScalarTower.algebraMap_apply F K L,
            ← Polynomial.eval₂_at_apply]
        rw [h1]
        conv_lhs => rw [hL_prod]
        rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
        congr 1
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      have hlag_eval : (Lagrange.interpolate Finset.univ τ
          (fun j => (g.map (algebraMap K L)).eval (τ j))).eval (algebraMap F L (a i)) =
          ∑ j : Fin l, (g.map (algebraMap K L)).eval (τ j) *
            (Lagrange.basis Finset.univ τ j).eval (algebraMap F L (a i)) := by
        rw [Lagrange.interpolate_apply, ← Polynomial.coe_evalRingHom, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C]
      rw [rfePoint_apply, map_div₀, hg_eval_L, hh_eval_L]
      conv_rhs => rw [hlag]
      rw [hlag_eval, div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
      simp only [svPoint_apply, svLagrange_eq_prod, z_L, svRescaleCoeff_apply, map_inv₀, map_prod,
        map_sub]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hbasis_eval : (Lagrange.basis Finset.univ τ j).eval (algebraMap F L (a i)) =
          ∏ j' ∈ Finset.univ.erase j, (algebraMap F L (a i) - τ j') / (τ j - τ j') := by
        rw [Lagrange.basis, Polynomial.eval_prod]
        refine Finset.prod_congr rfl fun j' _ => ?_
        simp only [Lagrange.basisDivisor, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_sub, Polynomial.eval_X]
        rw [div_eq_mul_inv, mul_comm]
      rw [hbasis_eval]
      have hsplit_a :
          ∏ i' : Fin n, (τ j - algebraMap F L (a i')) =
            (τ j - algebraMap F L (a i)) *
              ∏ i' ∈ Finset.univ.erase i, (τ j - algebraMap F L (a i')) :=
        (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)).symm
      have hsplit_τ :
          ∏ j' : Fin l, (algebraMap F L (a i) - τ j') =
            (algebraMap F L (a i) - τ j) *
              ∏ j' ∈ Finset.univ.erase j, (algebraMap F L (a i) - τ j') :=
        (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)).symm
      have hprod_ai_erase_ne :
          (∏ j' ∈ Finset.univ.erase j, (algebraMap F L (a i) - τ j')) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun j' _ => sub_ne_zero.mpr (hτ_ne_a j' i).symm
      have hprod_a_erase_ne :
          (∏ i' ∈ Finset.univ.erase i, (τ j - algebraMap F L (a i'))) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i' _ => sub_ne_zero.mpr (hτ_ne_a j i')
      have hdiff_ne : algebraMap F L (a i) - τ j ≠ 0 := sub_ne_zero.mpr (hτ_ne_a j i).symm
      have hdiff_ne' : τ j - algebraMap F L (a i) ≠ 0 := sub_ne_zero.mpr (hτ_ne_a j i)
      have hsc_ne : (∏ i' ∈ Finset.univ.erase i,
          (algebraMap F L (a i) - algebraMap F L (a i'))) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i' hi' => sub_ne_zero.mpr fun heq =>
          (Finset.mem_erase.mp hi').1 (ha ((algebraMap F L).injective heq)).symm
      rw [hsplit_a, hsplit_τ, Finset.prod_div_distrib, Finset.prod_div_distrib]
      field_simp [hlead_ne, hprod_τ_ne j, hprod_ai_erase_ne, hprod_a_erase_ne, hdiff_ne,
        hdiff_ne', hsc_ne]
      ring
    have hev_L : MvPolynomial.aeval (svPoint a τ z_L) p = 0 := hp_sv L τ z_L
    have hfun : svPoint a τ z_L =
        fun i => algebraMap F L (svRescaleCoeff a i) * algebraMap K L (rfePoint a g h i) :=
      funext hpt_L
    rw [hfun, ← aeval_rescaleHom] at hev_L
    have hcomm : MvPolynomial.aeval (fun i => algebraMap K L (rfePoint a g h i))
        (rescaleHom (svRescaleCoeff a) p) =
        algebraMap K L (MvPolynomial.aeval (rfePoint a g h) (rescaleHom (svRescaleCoeff a) p)) :=
      (algHom_aeval (IsScalarTower.toAlgHom F K L) (rfePoint a g h)
        (rescaleHom (svRescaleCoeff a) p)).symm
    rw [hcomm] at hev_L
    exact (algebraMap K L).injective (hev_L.trans (map_zero _).symm)
  · -- (←) On the generic `SV^l` point over `SVGenericField F l`, express each coordinate as a
    -- rescaled `RFE_l^{l-1}` evaluation using `h(α) = ∏_j (α - y_j)`.
    intro hp_rfe
    rw [mem_svVanishingIdeal_iff_generic]
    set K := SVGenericField F l
    let y : Fin l → K := fun j =>
      algebraMap (MvPolynomial (SVVar l) F) K (MvPolynomial.X (Sum.inl j))
    let z : Fin l → K := fun j =>
      algebraMap (MvPolynomial (SVVar l) F) K (MvPolynomial.X (Sum.inr j))
    let h_sv : K[X] := ∏ j : Fin l, (Polynomial.X - Polynomial.C (y j))
    let g_sv : K[X] := ∑ j : Fin l,
      Polynomial.C (-z j * ∏ i' : Fin n, (y j - algebraMap F K (a i'))) *
        ∏ j' ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (y j'))
    have hy_ne_a : ∀ (j : Fin l) (i : Fin n), y j ≠ algebraMap F K (a i) := by
      intro j i heq
      have hpoly : (MvPolynomial.X (Sum.inl j) : MvPolynomial (SVVar l) F) =
          MvPolynomial.C (a i) := by
        apply IsFractionRing.injective (MvPolynomial (SVVar l) F) K
        simpa only [y, ← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply] using heq
      have hdeg := congrArg (MvPolynomial.totalDegree) hpoly
      rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_C] at hdeg
      exact one_ne_zero hdeg
    have hnatDeg_prod : ∀ (s : Finset (Fin l)) (f : Fin l → K[X]),
        (∏ j ∈ s, f j).natDegree ≤ ∑ j ∈ s, (f j).natDegree := fun s f => by
      classical
      induction s using Finset.induction_on with
      | empty => simp only [Finset.prod_empty, Polynomial.natDegree_one, Finset.sum_empty, le_refl]
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha]
        exact (Polynomial.natDegree_mul_le).trans (Nat.add_le_add_left ih _)
    have hseed : IsRFESeed a (l - 1) l g_sv h_sv := by
      refine ⟨?_, ?_, ?_⟩
      · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
        refine (Polynomial.natDegree_mul_le).trans ?_
        rw [Polynomial.natDegree_C, zero_add]
        refine (hnatDeg_prod _ _).trans ?_
        simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin, smul_eq_mul, mul_one,
          le_refl]
      · refine (hnatDeg_prod _ _).trans ?_
        simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_fin, smul_eq_mul,
          mul_one, le_refl]
      · intro i
        simp only [h_sv, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
          Polynomial.eval_C]
        exact Finset.prod_ne_zero_iff.mpr fun j _ =>
          sub_ne_zero.mpr (hy_ne_a j i).symm
    have hpt : (fun i => algebraMap F K (svRescaleCoeff a i) * rfePoint a g_sv h_sv i) =
        svPoint a y z := by
      ext i
      have hg_eval : g_sv.eval (algebraMap F K (a i)) =
          ∑ j : Fin l, (-z j * ∏ i' : Fin n, (y j - algebraMap F K (a i'))) *
            ∏ j' ∈ Finset.univ.erase j, (algebraMap F K (a i) - y j') := by
        dsimp only [g_sv]
        rw [← Polynomial.coe_evalRingHom, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X]
      have hh_eval : h_sv.eval (algebraMap F K (a i)) =
          ∏ j : Fin l, (algebraMap F K (a i) - y j) := by
        simp only [h_sv, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
          Polynomial.eval_C]
      rw [rfePoint_apply, hg_eval, hh_eval, div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
      simp only [svPoint_apply, svLagrange_eq_prod, svRescaleCoeff_apply, map_inv₀, map_prod,
        map_sub]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hden_j : algebraMap F K (a i) - y j ≠ 0 := sub_ne_zero.mpr (hy_ne_a j i).symm
      have hprod_split :
          ∏ j' : Fin l, (algebraMap F K (a i) - y j') =
            (algebraMap F K (a i) - y j) *
              ∏ j' ∈ Finset.univ.erase j, (algebraMap F K (a i) - y j') :=
        (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)).symm
      have hprod_ne : (∏ j' ∈ Finset.univ.erase j, (algebraMap F K (a i) - y j')) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun j' _ => sub_ne_zero.mpr (hy_ne_a j' i).symm
      have hprod_a_split :
          ∏ i' : Fin n, (y j - algebraMap F K (a i')) =
            (y j - algebraMap F K (a i)) *
              ∏ i' ∈ Finset.univ.erase i, (y j - algebraMap F K (a i')) :=
        (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)).symm
      have hsc_ne : (∏ i' ∈ Finset.univ.erase i,
          (algebraMap F K (a i) - algebraMap F K (a i'))) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i' hi' => sub_ne_zero.mpr fun heq =>
          (Finset.mem_erase.mp hi').1 (ha ((algebraMap F K).injective heq)).symm
      rw [hprod_split, hprod_a_split, Finset.prod_div_distrib]
      field_simp [hden_j, hprod_ne, hsc_ne]
      ring
    have heval := hp_rfe K g_sv h_sv hseed
    rw [aeval_rescaleHom, hpt] at heval
    exact heval

/-- `SV^{max(k+1, l)}` encompasses `RFE_l^k` up to the invertible diagonal rescaling of Lemma 23. -/
theorem rfe_subsumed_by_sv {a : Fin n → F} (ha : Function.Injective a) (k l : ℕ)
    (p : MvPolynomial (Fin n) F) :
    p ∈ svVanishingIdeal a (max (k + 1) l) →
      rescaleHom (svRescaleCoeff a) p ∈ rfeVanishingIdeal a k l := by
  intro hp
  have hm : 1 ≤ max (k + 1) l := le_trans (Nat.succ_le_succ (Nat.zero_le k)) (le_max_left _ _)
  have hrfe := (lemma23_sv_iff_rfe ha hm p).mp hp
  have hk : k ≤ max (k + 1) l - 1 := Nat.le_sub_one_of_lt (Nat.lt_of_succ_le (le_max_left _ _))
  have hl : l ≤ max (k + 1) l := le_max_right _ _
  exact rfeVanishingIdeal_antitone hk hl hrfe

end Lemma23

end Papers.lipics_itcs_2022_119
