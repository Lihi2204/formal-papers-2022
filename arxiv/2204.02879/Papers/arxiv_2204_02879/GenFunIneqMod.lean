module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhicong Lin, Huan Xiong, Sherry H.F. Yan,
   "Combinatorics of integer partitions with prescribed perimeter", arXiv:2204.02879,
   https://arxiv.org/abs/2204.02879, DOI: https://doi.org/10.1016/j.jcta.2023.105747. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Papers.arxiv_2204_02879.Word01Stats

import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.MvPowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.Substitution
import TauCeti.RingTheory.PowerSeries.Geometric

/-!
# Generating Functions for Non-Congruent Parts (Lemma `le:gfm`)

This module defines the bivariate perimeter specialization `evalXY` and `partBivSeries`, and
formalizes Lemma `le:gfm` (`gf:mod1`, `gf:nmod1`, `main.tex:555-580`) of Lin--Xiong--Yan
(`arXiv:2204.02879`) under standard Lean axioms:

- `evalXY`, `partBivSeries`, `evalXY_partBivSeries`: specialization $(x, y) \mapsto (c x, x)$ of
  partition-perimeter bivariate series to univariate perimeter generating functions over `H n`.
- `modBivSeries`, `modBivSeries_mul_denom`, `modBivSeries_eq` (`gf:mod1`): bivariate series for
  $\mathrm{mod}_d(\lambda)$ over `[CommRing R]`.
- `modComplPeriSeries`, `modComplPeriSeries_mul_denom`, `modComplPeriSeries_eq` (`gf:nmod1`):
  univariate perimeter series for $\mathrm{mod}'_d(\lambda)$.

## Source correspondence

Corresponds to Section 3.1 (`main.tex:555-580`, Lemma `le:gfm`) of `arXiv:2204.02879`.

## Formalization Notes

None in this module.
-/

public section

open scoped Finset

namespace Papers.arxiv_2204_02879

/-! ### Common bivariate/substitution helpers -/

private noncomputable def pair01 (a b : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![a, b]

private theorem pair01_apply_zero (a b : ℕ) : pair01 a b 0 = a := by simp [pair01]
private theorem pair01_apply_one (a b : ℕ) : pair01 a b 1 = b := by simp [pair01]

private theorem pair01_eq_iff (a b : ℕ) (e : Fin 2 →₀ ℕ) :
    e = pair01 a b ↔ e 0 = a ∧ e 1 = b :=
  ⟨fun h ↦ by simp [h, pair01],
    fun ⟨h0, h1⟩ ↦ by ext i; fin_cases i <;> simp [pair01, h0, h1]⟩

private theorem ps_eq_mul_invOfUnit {R : Type*} [CommRing R] (a : PowerSeries R)
    {b c : PowerSeries R} (u : Rˣ) (hab : b * a = c)
    (ha : PowerSeries.constantCoeff a = u) : b = c * PowerSeries.invOfUnit a u := by
  calc b = b * (a * PowerSeries.invOfUnit a u) := by
          rw [PowerSeries.mul_invOfUnit a u ha, mul_one]
    _ = c * PowerSeries.invOfUnit a u := by rw [← mul_assoc, hab]

private theorem ps_invOfUnit_eq {R : Type*} [CommRing R] (a : PowerSeries R) {b : PowerSeries R}
    (u : Rˣ) (hab : a * b = 1) (ha : PowerSeries.constantCoeff a = u) :
    PowerSeries.invOfUnit a u = b := by
  calc PowerSeries.invOfUnit a u
      = PowerSeries.invOfUnit a u * (a * b) := by rw [hab, mul_one]
    _ = b := by rw [← mul_assoc, PowerSeries.invOfUnit_mul a u ha, one_mul]

private theorem mvps_eq_mul_invOfUnit {R : Type*} [CommRing R]
    (a : MvPowerSeries (Fin 2) R) {b c : MvPowerSeries (Fin 2) R} (u : Rˣ)
    (hab : b * a = c) (ha : MvPowerSeries.constantCoeff a = u) :
    b = c * MvPowerSeries.invOfUnit a u := by
  calc b = b * (a * MvPowerSeries.invOfUnit a u) := by
          rw [MvPowerSeries.mul_invOfUnit a u ha, mul_one]
    _ = c * MvPowerSeries.invOfUnit a u := by rw [← mul_assoc, hab]

private noncomputable def substX0 {R : Type*} [CommRing R] :
    PowerSeries R →ₐ[R] MvPowerSeries (Fin 2) R :=
  PowerSeries.substAlgHom (PowerSeries.HasSubst.X 0)

private theorem coeff_substX0 {R : Type*} [CommRing R] (f : PowerSeries R) (e : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff e (substX0 f) =
      if e 1 = 0 then PowerSeries.coeff (e 0) f else 0 := by
  rw [substX0, PowerSeries.coe_substAlgHom, PowerSeries.coeff_subst_single]
  have heq : e = Finsupp.single 0 (e 0) ↔ e 1 = 0 :=
    ⟨fun h ↦ by rw [h]; simp, fun h ↦ by ext i; fin_cases i <;> simp [h]⟩
  simp only [heq]

private theorem substX0_X {R : Type*} [CommRing R] :
    substX0 (PowerSeries.X : PowerSeries R) = MvPowerSeries.X 0 := by
  rw [substX0, PowerSeries.substAlgHom_X]

private theorem substX0_C {R : Type*} [CommRing R] (r : R) :
    substX0 (PowerSeries.C r) = MvPowerSeries.C r := by
  rw [substX0, PowerSeries.coe_substAlgHom, PowerSeries.subst_C]

private theorem coeff_mul_substX0 {R : Type*} [CommRing R]
    (G : MvPowerSeries (Fin 2) R) (f : PowerSeries R) (e : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff e (G * substX0 f) =
      ∑ x ∈ Finset.antidiagonal (e 0),
        MvPowerSeries.coeff (pair01 x.1 (e 1)) G * PowerSeries.coeff x.2 f := by
  rw [MvPowerSeries.coeff_mul]; symm
  refine Finset.sum_bij_ne_zero (fun x _ _ ↦ (pair01 x.1 (e 1), Finsupp.single 0 x.2)) ?_ ?_ ?_ ?_
  · intro x hx _; rw [Finset.mem_antidiagonal] at hx ⊢
    ext i; fin_cases i <;> simp [pair01_apply_zero, pair01_apply_one, hx]
  · intro _ _ _ _ _ _ heq
    exact Prod.ext (by simpa [pair01_apply_zero] using congrArg (fun p ↦ p.1 0) heq)
      (by simpa using congrArg (fun p ↦ p.2 0) heq)
  · intro p hp hne; rw [Finset.mem_antidiagonal] at hp; rw [coeff_substX0] at hne
    by_cases hp2 : p.2 1 = 0
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hp2 h] at hne
      have hp1 : p.1 1 = e 1 := by simpa [hp2] using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) hp
      have hp1' : pair01 (p.1 0) (e 1) = p.1 :=
        ((pair01_eq_iff (p.1 0) (e 1) p.1).mpr ⟨rfl, hp1⟩).symm
      refine ⟨(p.1 0, p.2 0), Finset.mem_antidiagonal.mpr (by
        simpa using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) hp),
        by simpa [hp1'] using hne, Prod.ext hp1' ?_⟩
      ext i; fin_cases i <;> simp [hp2]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp2, mul_zero] at hne; exact absurd rfl hne
  · intro _ _ _; simp [coeff_substX0]

private theorem coeff_mul_Y_pow {R : Type*} [CommRing R]
    (G : MvPowerSeries (Fin 2) R) (k : ℕ) (e : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff e (G * (MvPowerSeries.X 1) ^ k) =
      if k ≤ e 1 then MvPowerSeries.coeff (pair01 (e 0) (e 1 - k)) G else 0 := by
  rw [MvPowerSeries.X_pow_eq, MvPowerSeries.coeff_mul_monomial, mul_one]
  by_cases hle : k ≤ e 1
  · simp [hle, Finsupp.single_le_iff.mpr hle, (pair01_eq_iff (e 0) (e 1 - k) _).mpr]
  · simp [hle, show ¬ Finsupp.single 1 k ≤ e from fun h ↦ hle (Finsupp.single_le_iff.mp h)]

private theorem coeff_substX0_mul_Y_pow {R : Type*} [CommRing R]
    (f : PowerSeries R) (k : ℕ) (e : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff e (substX0 f * (MvPowerSeries.X 1) ^ k) =
      if e 1 = k then PowerSeries.coeff (e 0) f else 0 := by
  rw [coeff_mul_Y_pow, coeff_substX0, pair01_apply_zero, pair01_apply_one]
  by_cases hle : k ≤ e 1
  · by_cases he : e 1 = k <;> [simp [he]; simp [hle, he, show e 1 - k ≠ 0 by omega]]
  · simp [hle, show e 1 ≠ k by omega]

private theorem coeff_mul_X1 {R : Type*} [CommRing R]
    (G : MvPowerSeries (Fin 2) R) (e : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff e (G * MvPowerSeries.X 1) =
      if e 1 = 0 then 0 else MvPowerSeries.coeff (pair01 (e 0) (e 1 - 1)) G := by
  rw [← pow_one (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R), coeff_mul_Y_pow]
  by_cases he : e 1 = 0 <;> [simp [he]; simp [he, show 1 ≤ e 1 by omega]]

/-- Algebra homomorphism substituting `(x, y) ↦ (c * x, x)` into `PowerSeries R`. -/
noncomputable def evalXY {R : Type*} [CommRing R] (c : R) :
    MvPowerSeries (Fin 2) R →ₐ[R] PowerSeries R :=
  let a : Fin 2 → PowerSeries R := ![PowerSeries.C c * PowerSeries.X, PowerSeries.X]
  MvPowerSeries.substAlgHom (MvPowerSeries.hasSubst_of_constantCoeff_zero (a := a) fun i ↦ by
    fin_cases i <;> simp [a, ← PowerSeries.constantCoeff_eq])

/-- Evaluation of `X 0` under `evalXY c`. -/
theorem evalXY_X0 {R : Type*} [CommRing R] (c : R) :
    evalXY c (MvPowerSeries.X 0) = PowerSeries.C c * PowerSeries.X := by
  rw [evalXY, MvPowerSeries.substAlgHom_X]; rfl

/-- Evaluation of `X 1` under `evalXY c`. -/
theorem evalXY_X1 {R : Type*} [CommRing R] (c : R) :
    evalXY c (MvPowerSeries.X 1) = PowerSeries.X := by
  rw [evalXY, MvPowerSeries.substAlgHom_X]; rfl

/-- Evaluation of constants under `evalXY c`. -/
theorem evalXY_C {R : Type*} [CommRing R] (c r : R) :
    evalXY c (MvPowerSeries.C r) = PowerSeries.C r := by
  rw [evalXY, MvPowerSeries.substAlgHom_apply, MvPowerSeries.subst_C, PowerSeries.C_apply]

/-- Generic bivariate generating series $\sum_{\lambda \in \mathcal{P}} t^{\mathrm{stat}(\lambda)}
x^{\ell(\lambda)} y^{\lambda_1}$ over nonempty integer partitions. -/
noncomputable def partBivSeries (stat : ∀ {m : ℕ}, Nat.Partition m → ℕ)
    {R : Type*} [CommSemiring R] (t : R) : MvPowerSeries (Fin 2) R :=
  fun e ↦
    if e 0 = 0 ∨ e 1 = 0 then 0
    else ∑ lam ∈ (H (e 0 + e 1 - 1)).filter
      (fun lam ↦ lam.2.parts.card = e 0 ∧ lam.2.largestPart = e 1), t ^ stat lam.2

/-- Coefficient extraction for `partBivSeries`. -/
@[simp]
theorem coeff_partBivSeries (stat : ∀ {m : ℕ}, Nat.Partition m → ℕ)
    {R : Type*} [CommSemiring R] (t : R) (e : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff e (partBivSeries stat t) =
      if e 0 = 0 ∨ e 1 = 0 then 0
      else ∑ lam ∈ (H (e 0 + e 1 - 1)).filter
        (fun lam ↦ lam.2.parts.card = e 0 ∧ lam.2.largestPart = e 1), t ^ stat lam.2 := by rfl

/-- Univariate specialization `(x, y) ↦ (c * x, x)` of `partBivSeries`, converting `(ℓ(λ), λ₁)`
into perimeter `Γ(λ) + 1`. -/
theorem evalXY_partBivSeries (stat : ∀ {m : ℕ}, Nat.Partition m → ℕ)
    {R : Type*} [CommRing R] (t₀ c : R) :
    evalXY c (partBivSeries stat t₀) =
      PowerSeries.X * PowerSeries.mk fun n ↦
        if n = 0 then 0 else ∑ lam ∈ H n, c ^ lam.2.parts.card * t₀ ^ stat lam.2 := by
  let a : Fin 2 → PowerSeries R := ![PowerSeries.C c * PowerSeries.X, PowerSeries.X]
  have ha : MvPowerSeries.HasSubst a :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero (a := a) fun i ↦ by
      fin_cases i <;> simp [a, ← PowerSeries.constantCoeff_eq]
  rw [evalXY, MvPowerSeries.substAlgHom_apply]
  ext m; rw [← PowerSeries.coeff_coeToMvPowerSeries, MvPowerSeries.coeff_subst ha]
  have hterm : ∀ d : Fin 2 →₀ ℕ,
      MvPowerSeries.coeff d (partBivSeries stat t₀) •
        MvPowerSeries.coeff (Finsupp.single () m) (d.prod fun s k ↦ (a s) ^ k) =
      if d 0 + d 1 = m then MvPowerSeries.coeff d (partBivSeries stat t₀) * c ^ d 0 else 0 := by
    intro d
    have hprod : (d.prod fun s k ↦ (a s) ^ k) =
        PowerSeries.C (c ^ d 0) * PowerSeries.X ^ (d 0 + d 1) := by
      rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ d.support) _ (fun _ _ ↦ pow_zero _)]
      simp [Fin.prod_univ_two, a, mul_pow, ← map_pow, pow_add, mul_assoc]
    rw [hprod, PowerSeries.coeff_coeToMvPowerSeries, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_X_pow]
    by_cases hdm : d 0 + d 1 = m <;> simp [hdm, smul_eq_mul, Ne.symm]
  simp only [hterm]
  have hz : ∀ d : Fin 2 →₀ ℕ, d 0 = 0 ∨ d 1 = 0 →
      MvPowerSeries.coeff d (partBivSeries stat t₀) = 0 := fun d hd ↦ by
    change partBivSeries stat t₀ d = 0; simp [partBivSeries, hd]
  rcases m with _ | _ | n
  · rw [PowerSeries.coeff_zero_X_mul, finsum_eq_zero_of_forall_eq_zero]
    intro d; split_ifs with hd <;> [rw [hz d (Or.inl (by omega)), zero_mul]; rfl]
  · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, ite_eq_left_iff.mpr (by simp),
      finsum_eq_zero_of_forall_eq_zero]
    intro d; split_ifs with hd <;> [rw [hz d (by omega), zero_mul]; rfl]
  · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, ite_eq_right_iff.mpr (by simp)]
    have hsupp :
        (Function.support fun d : Fin 2 →₀ ℕ ↦ if d 0 + d 1 = n + 2 then
          MvPowerSeries.coeff d (partBivSeries stat t₀) * c ^ d 0 else 0) ⊆
          (Finset.Icc 1 (n + 1)).image (fun k ↦ pair01 k (n + 2 - k)) := by
      intro d hd; rw [Function.mem_support] at hd
      have hsum : d 0 + d 1 = n + 2 :=
        by_contra fun hne ↦ hd (ite_eq_right_iff.mpr fun h ↦ absurd h hne)
      have hd0 : d 0 ≠ 0 := fun h ↦ hd (by
        rw [ite_eq_left_iff.mpr fun hne ↦ absurd hsum hne, hz d (Or.inl h), zero_mul])
      have hd1 : d 1 ≠ 0 := fun h ↦ hd (by
        rw [ite_eq_left_iff.mpr fun hne ↦ absurd hsum hne, hz d (Or.inr h), zero_mul])
      have h12 : d 1 = n + 2 - d 0 := by omega
      rw [Finset.coe_image, Set.mem_image]
      exact ⟨d 0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
        ((pair01_eq_iff (d 0) (n + 2 - d 0) d).mpr ⟨rfl, h12⟩).symm⟩
    rw [finsum_eq_sum_of_support_subset _ hsupp, Finset.sum_image
      (fun _ _ _ _ heq ↦ by simpa [pair01_apply_zero] using congrArg (fun f ↦ f 0) heq)]
    have hbij : ∑ lam ∈ H (n + 1), c ^ lam.2.parts.card * t₀ ^ stat lam.2 =
        ∑ k ∈ Finset.Icc 1 (n + 1), (∑ lam ∈ (H (n + 1)).filter
          (fun lam ↦ lam.2.parts.card = k ∧ lam.2.largestPart = n + 2 - k),
          t₀ ^ stat lam.2) * c ^ k := by
      have h1 : ∀ k ∈ Finset.Icc 1 (n + 1),
          (∑ lam ∈ (H (n + 1)).filter
            (fun lam ↦ lam.2.parts.card = k ∧ lam.2.largestPart = n + 2 - k),
            t₀ ^ stat lam.2) * c ^ k =
          ∑ lam ∈ (H (n + 1)).filter
            (fun lam ↦ lam.2.parts.card = k ∧ lam.2.largestPart = n + 2 - k),
            c ^ lam.2.parts.card * t₀ ^ stat lam.2 := fun k _ ↦ by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun lam hl ↦ by
          rw [(Finset.mem_filter.mp hl).2.1, mul_comm]
      rw [Finset.sum_congr rfl h1, ← Finset.sum_biUnion (fun _ _ _ _ hne ↦
        Finset.disjoint_left.mpr fun lam h1 h2 ↦
          hne ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1))]
      congr 1; ext lam; simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter]
      refine ⟨fun hm ↦ ?_, fun ⟨_, _, hm, _⟩ ↦ hm⟩
      have hpos := (mem_H_iff_pos.mp hm).1; have hper := (mem_H_iff_pos.mp hm).2
      have ⟨_, h2⟩ := largestPart_add_card_of_pos hpos lam.2; rw [perimeter_def] at hper
      exact ⟨lam.2.parts.card, ⟨h2, by omega⟩, hm, rfl, by omega⟩
    rw [hbij]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' := Finset.mem_Icc.mp hk; have hsum_k : k + (n + 2 - k) = n + 2 := by omega
    change (if pair01 k (n + 2 - k) 0 + pair01 k (n + 2 - k) 1 = n + 2 then _ else 0) = _
    simp only [pair01_apply_zero, pair01_apply_one, hsum_k, ↓reduceIte, MvPowerSeries.coeff_apply]
    dsimp only [partBivSeries]
    simp [pair01_apply_zero, pair01_apply_one, hsum_k,
      Nat.ne_of_gt hk'.1, Nat.ne_of_gt (by omega : 0 < n + 2 - k)]

/-! ### Part 1: Lemma `le:gfm` (`gf:mod1` and `gf:nmod1`) -/

/-- Bivariate generating series $\sum_{\lambda \in \mathcal{P}} t^{\mathrm{mod}_d(\lambda)}
x^{\ell(\lambda)} y^{\lambda_1}$ over nonempty integer partitions. -/
def modBivSeries (d : ℕ) {R : Type*} [CommSemiring R] (t : R) : MvPowerSeries (Fin 2) R :=
  fun e ↦ if e 0 = 0 ∨ e 1 = 0 then 0 else ∑ lam ∈ (H (e 0 + e 1 - 1)).filter
    (fun lam ↦ lam.2.parts.card = e 0 ∧ lam.2.largestPart = e 1), t ^ modCount d lam.2

theorem modBivSeries_def (d : ℕ) {R : Type*} [CommSemiring R] (t : R) :
    modBivSeries d t = (fun e : Fin 2 →₀ ℕ ↦
      if e 0 = 0 ∨ e 1 = 0 then 0 else ∑ lam ∈ (H (e 0 + e 1 - 1)).filter
        (fun lam ↦ lam.2.parts.card = e 0 ∧ lam.2.largestPart = e 1),
        t ^ modCount d lam.2 : MvPowerSeries (Fin 2) R) := by rfl

@[simp]
theorem coeff_modBivSeries (d : ℕ) {R : Type*} [CommSemiring R] (t : R) (e : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff e (modBivSeries d t) =
      if e 0 = 0 ∨ e 1 = 0 then 0
      else ∑ lam ∈ (H (e 0 + e 1 - 1)).filter
        (fun lam ↦ lam.2.parts.card = e 0 ∧ lam.2.largestPart = e 1), t ^ modCount d lam.2 := by
  rfl

theorem coeff_modBivSeries_pair (d : ℕ) {R : Type*} [CommSemiring R] (t : R) (a b : ℕ) :
    MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm ![a, b]) (modBivSeries d t) =
      if a = 0 ∨ b = 0 then 0
      else ∑ lam ∈ (H (a + b - 1)).filter
        (fun lam ↦ lam.2.parts.card = a ∧ lam.2.largestPart = b), t ^ modCount d lam.2 := by simp

private theorem sizedPartition_ext {x y : SizedPartition} (h : x.2.parts = y.2.parts) : x = y := by
  have hm : x.1 = y.1 := by rw [← x.2.parts_sum, ← y.2.parts_sum, h]
  rcases x with ⟨m₁, p₁⟩; rcases y with ⟨m₂, p₂⟩
  dsimp at hm h; subst hm; congr 1; exact Nat.Partition.ext h

private def partsLe (M a : ℕ) : Finset SizedPartition :=
  (Finset.range (a * M + 1)).sigma fun m ↦
    Finset.univ.filter fun p : Nat.Partition m ↦ p.parts.card = a ∧ ∀ r ∈ p.parts, r ≤ M

private theorem mem_partsLe {M a : ℕ} {lam : SizedPartition} :
    lam ∈ partsLe M a ↔ lam.2.parts.card = a ∧ ∀ r ∈ lam.2.parts, r ≤ M := by
  rw [partsLe, Finset.mem_sigma]
  simp only [Finset.mem_range, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun h ↦ h.2, fun ⟨hc, hle⟩ ↦ ⟨?_, hc, hle⟩⟩
  have hsum : lam.1 ≤ lam.2.parts.card * M :=
    lam.2.parts_sum.symm.trans_le ((Multiset.sum_le_card_nsmul _ _ fun r hr ↦ hle r hr).trans
      (smul_eq_mul _ _).le)
  rw [hc] at hsum; omega

private theorem partsLe_zero_right (M : ℕ) : partsLe M 0 = {⟨0, default⟩} := by
  ext lam; rw [mem_partsLe, Finset.mem_singleton]
  exact ⟨fun ⟨hc, _⟩ ↦ sizedPartition_ext (by simp [Multiset.card_eq_zero.mp hc]),
    fun h ↦ h ▸ by simp⟩

private theorem partsLe_zero_succ (a : ℕ) : partsLe 0 (a + 1) = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro lam hlam; obtain ⟨_, hle⟩ := mem_partsLe.mp hlam
  obtain ⟨r, hr⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < lam.2.parts.card)
  have := lam.2.parts_pos hr; have := hle r hr; omega

private theorem partsLe_subset_succ (M a : ℕ) : partsLe M a ⊆ partsLe (M + 1) a :=
  fun _ h ↦ let ⟨hc, hle⟩ := mem_partsLe.mp h
    mem_partsLe.mpr ⟨hc, fun r hr ↦ (hle r hr).trans (Nat.le_succ _)⟩

private theorem partsLe_succ_sdiff_eq {M a : ℕ} (ha : 1 ≤ a) :
    (partsLe (M + 1) a).filter (fun lam ↦ lam ∉ partsLe M a) =
      (H (a + (M + 1) - 1)).filter
        (fun lam ↦ lam.2.parts.card = a ∧ lam.2.largestPart = M + 1) := by
  ext lam; simp only [Finset.mem_filter, mem_partsLe]; constructor
  · rintro ⟨⟨hc, hle⟩, hnot⟩
    have ⟨r, hr, hMr⟩ : ∃ r ∈ lam.2.parts, M < r :=
      by_contra fun hall ↦ hnot ⟨hc, by push Not at hall; exact hall⟩
    have hr_eq : r = M + 1 := by have := hle r hr; omega
    subst hr_eq
    have hmax : lam.2.largestPart = M + 1 :=
      (Nat.Partition.largestPart_eq_iff (Nat.succ_pos M)).mpr ⟨hr, hle⟩
    exact ⟨(mem_H_iff (by omega)).mpr (by rw [perimeter_def, hmax, hc]; omega), hc, hmax⟩
  · rintro ⟨_, hc, hmax⟩
    have hm := ((Nat.Partition.largestPart_eq_iff (Nat.succ_pos M)).mp hmax).1
    exact ⟨⟨hc, fun r hr ↦ hmax ▸ Nat.Partition.le_largestPart_of_mem hr⟩,
      fun ⟨_, hleM⟩ ↦ by have := hleM (M + 1) hm; omega⟩

private noncomputable def modPartsLeSeries (d M : ℕ) {R : Type*} [CommSemiring R] (t : R) :
    PowerSeries R :=
  PowerSeries.mk fun a ↦ ∑ lam ∈ partsLe M a, t ^ modCount d lam.2

private theorem coeff_modBivSeries_eq_sub {R : Type*} [CommRing R] (d : ℕ) (t : R) (a b : ℕ) :
    MvPowerSeries.coeff (pair01 a (b + 1)) (modBivSeries d t) =
      PowerSeries.coeff a (modPartsLeSeries d (b + 1) t - modPartsLeSeries d b t) := by
  rw [pair01, coeff_modBivSeries_pair, map_sub, modPartsLeSeries, modPartsLeSeries,
    PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  cases a with
  | zero => simp [partsLe_zero_right]
  | succ a =>
    have hsub := Finset.sum_sdiff_eq_sub
      (f := fun lam : SizedPartition ↦ t ^ modCount d lam.2) (partsLe_subset_succ b (a + 1))
    rw [← hsub, Finset.sdiff_eq_filter, partsLe_succ_sdiff_eq (Nat.succ_pos a)]; simp

private theorem modPartsLeSeries_zero {R : Type*} [CommSemiring R] (d : ℕ) (t : R) :
    modPartsLeSeries d 0 t = 1 := by
  ext a; rw [modPartsLeSeries, PowerSeries.coeff_mk, PowerSeries.coeff_one]
  cases a with
  | zero => simp [partsLe_zero_right, modCount_def]
  | succ a => simp [partsLe_zero_succ]

private noncomputable def modStepSeries (d M : ℕ) {R : Type*} [CommRing R] (t : R) :
    PowerSeries R :=
  if M ≡ 1 [MOD d + 1] then PowerSeries.invOfUnit (1 - PowerSeries.C t * PowerSeries.X) 1
  else PowerSeries.invOfUnit (1 - PowerSeries.X) 1

private theorem invOfUnit_one_sub_C_mul_X {R : Type*} [CommRing R] (a : R) :
    PowerSeries.invOfUnit (1 - PowerSeries.C a * PowerSeries.X) 1 =
      PowerSeries.mk fun n ↦ a ^ n :=
  ps_invOfUnit_eq _ 1 (by
    rw [mul_comm]; exact TauCeti.powerSeries_mk_pow_mul_one_sub_C_mul_X_eq_one a) (by simp)

private theorem coeff_modStepSeries (d M : ℕ) {R : Type*} [CommRing R] (t : R) (k : ℕ) :
    PowerSeries.coeff k (modStepSeries d M t) = if M ≡ 1 [MOD d + 1] then t ^ k else 1 := by
  rw [modStepSeries]; by_cases hM : M ≡ 1 [MOD d + 1]
  · simp [hM, invOfUnit_one_sub_C_mul_X]
  · have h1 : (1 - PowerSeries.X : PowerSeries R) = 1 - PowerSeries.C 1 * PowerSeries.X := by simp
    simp [hM, h1, invOfUnit_one_sub_C_mul_X]

private theorem multiset_split_count (s : Multiset ℕ) (v : ℕ) :
    s.filter (· ≠ v) + Multiset.replicate (s.count v) v = s := by
  ext x; rw [Multiset.count_add, Multiset.count_filter, Multiset.count_replicate]
  split_ifs with h1 h2 <;> simp_all

private def dropPart (v : ℕ) (lam : SizedPartition) : SizedPartition :=
  ⟨(lam.2.parts.filter (· ≠ v)).sum,
    { parts := lam.2.parts.filter (· ≠ v)
      parts_pos := fun hr ↦ lam.2.parts_pos (Multiset.mem_of_mem_filter hr)
      parts_sum := rfl }⟩

private theorem modPartsLeSeries_succ {R : Type*} [CommRing R] (d M : ℕ) (t : R) :
    modPartsLeSeries d (M + 1) t = modPartsLeSeries d M t * modStepSeries d (M + 1) t := by
  ext a; rw [modPartsLeSeries, PowerSeries.coeff_mk, PowerSeries.coeff_mul,
    ← Finset.Nat.sum_antidiagonal_swap]
  simp_rw [Prod.fst_swap, Prod.snd_swap]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ PowerSeries.coeff j (modPartsLeSeries d M t) *
      PowerSeries.coeff i (modStepSeries d (M + 1) t))]
  have hsum :
      ∑ k ∈ Finset.range (a + 1), PowerSeries.coeff (a - k) (modPartsLeSeries d M t) *
          PowerSeries.coeff k (modStepSeries d (M + 1) t) =
      ∑ k ∈ Finset.range (a + 1), ∑ lam' ∈ partsLe M (a - k),
        t ^ modCount d lam'.2 * (if M + 1 ≡ 1 [MOD d + 1] then t ^ k else 1) :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [modPartsLeSeries, PowerSeries.coeff_mk, coeff_modStepSeries, Finset.sum_mul]
  rw [hsum, Finset.sum_sigma']
  refine Finset.sum_bij (fun lam _ ↦ ⟨lam.2.parts.count (M + 1), dropPart (M + 1) lam⟩)
    ?_ ?_ ?_ ?_
  · intro lam hlam; obtain ⟨hc, hle⟩ := mem_partsLe.mp hlam
    have hcard := congrArg Multiset.card (multiset_split_count lam.2.parts (M + 1))
    simp only [Multiset.card_add, Multiset.card_replicate, hc, ne_eq] at hcard
    rw [Finset.mem_sigma, Finset.mem_range, mem_partsLe]
    refine ⟨by dsimp only; omega, by dsimp only [dropPart]; simp only [ne_eq]; omega, fun r hr ↦ ?_⟩
    dsimp only [dropPart] at hr; have hhr := Multiset.mem_filter.mp hr
    have := hle r hhr.1; have : r ≠ M + 1 := hhr.2; omega
  · intro lam₁ _ lam₂ _ heq
    have hk : lam₁.2.parts.count (M + 1) = lam₂.2.parts.count (M + 1) := congrArg Sigma.fst heq
    have hfilt : lam₁.2.parts.filter (· ≠ M + 1) = lam₂.2.parts.filter (· ≠ M + 1) :=
      congrArg (fun x : SizedPartition ↦ x.2.parts) (eq_of_heq (Sigma.ext_iff.mp heq).2)
    exact sizedPartition_ext (by
      rw [← multiset_split_count lam₁.2.parts (M + 1),
        ← multiset_split_count lam₂.2.parts (M + 1), hfilt, hk])
  · rintro ⟨k, lam'⟩ hmem; rw [Finset.mem_sigma, Finset.mem_range, mem_partsLe] at hmem
    obtain ⟨hk, hc', hle'⟩ := hmem; dsimp only at hk hc'
    let lam : SizedPartition := ⟨lam'.1 + k * (M + 1),
      { parts := lam'.2.parts + Multiset.replicate k (M + 1)
        parts_pos := fun hr ↦ (Multiset.mem_add.mp hr).elim lam'.2.parts_pos
          fun hr' ↦ (Multiset.mem_replicate.mp hr').2 ▸ Nat.succ_pos M
        parts_sum := by rw [Multiset.sum_add, lam'.2.parts_sum, Multiset.sum_replicate,
          smul_eq_mul] }⟩
    have hnot : M + 1 ∉ lam'.2.parts := fun h ↦ by have := hle' (M + 1) h; omega
    refine ⟨lam, mem_partsLe.mpr ⟨by
        dsimp only [lam]; rw [Multiset.card_add, Multiset.card_replicate, hc']; omega,
      fun r hr ↦ (Multiset.mem_add.mp hr).elim (fun hr' ↦ (hle' r hr').trans (Nat.le_succ _))
        (fun hr' ↦ by rw [(Multiset.mem_replicate.mp hr').2])⟩, ?_⟩
    have hcnt : lam.2.parts.count (M + 1) = k := by
      dsimp [lam]; rw [Multiset.count_add, Multiset.count_eq_zero.mpr hnot, zero_add,
        Multiset.count_replicate, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    refine Sigma.ext hcnt (heq_of_eq (sizedPartition_ext ?_)); dsimp only [dropPart, lam]
    have h1 : lam'.2.parts.filter (· ≠ M + 1) = lam'.2.parts :=
      Multiset.filter_eq_self.mpr fun r hr hEq ↦ hnot (hEq ▸ hr)
    have h2 : (Multiset.replicate k (M + 1)).filter (· ≠ M + 1) = 0 :=
      Multiset.filter_eq_nil.mpr fun r hr ↦ by simp [(Multiset.mem_replicate.mp hr).2]
    rw [Multiset.filter_add, h1, h2, add_zero]
  · intro lam _
    set k := lam.2.parts.count (M + 1); set qParts := lam.2.parts.filter (· ≠ M + 1)
    let qPart := (dropPart (M + 1) lam).2
    have hmod : modCount d lam.2 = modCount d qPart + if M + 1 ≡ 1 [MOD d + 1] then k else 0 := by
      rw [modCount_def, modCount_def]
      change (lam.2.parts.filter (· ≡ 1 [MOD d + 1])).card =
        (qParts.filter (· ≡ 1 [MOD d + 1])).card + _
      rw [← multiset_split_count lam.2.parts (M + 1), Multiset.filter_add, Multiset.card_add]
      congr 1; by_cases hm : M + 1 ≡ 1 [MOD d + 1]
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hm h, Multiset.filter_eq_self.mpr (fun r hr ↦ by
          rw [(Multiset.mem_replicate.mp hr).2]; exact hm), Multiset.card_replicate]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm, Multiset.filter_eq_nil.mpr (fun r hr ↦ by
          rw [(Multiset.mem_replicate.mp hr).2]; exact hm), Multiset.card_zero]
    rw [hmod]; dsimp only [qPart]; by_cases hm : M + 1 ≡ 1 [MOD d + 1] <;> simp [hm, pow_add]

private theorem modPartsLeSeries_le_d_add_one {R : Type*} [CommRing R] {d : ℕ} (hd : 1 ≤ d)
    (t : R) : ∀ {r : ℕ}, r ≤ d →
      modPartsLeSeries d (r + 1) t =
        PowerSeries.invOfUnit (1 - PowerSeries.C t * PowerSeries.X) 1 *
          (PowerSeries.invOfUnit (1 - PowerSeries.X) 1) ^ r
  | 0, _ => by
    rw [Nat.zero_add, modPartsLeSeries_succ, modPartsLeSeries_zero, one_mul, modStepSeries,
      ite_eq_left_iff.mpr fun h ↦ absurd (Nat.ModEq.refl 1) h, pow_zero, mul_one]
  | r + 1, hr => by
    have ih := modPartsLeSeries_le_d_add_one hd t (by omega : r ≤ d)
    have hnot : ¬ (r + 2 ≡ 1 [MOD d + 1]) := fun hmod ↦ by
      rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega : 1 < d + 1)] at hmod
      rcases eq_or_lt_of_le hr with heq | hlt
      · rw [show r + 2 = d + 1 by omega, Nat.mod_self] at hmod; omega
      · rw [Nat.mod_eq_of_lt (by omega : r + 2 < d + 1)] at hmod; omega
    rw [show r + 1 + 1 = (r + 1) + 1 by ring, modPartsLeSeries_succ, ih, modStepSeries,
      ite_eq_right_iff.mpr fun h ↦ absurd h hnot, pow_succ, mul_assoc]

private theorem modPartsLeSeries_add_period {R : Type*} [CommRing R] {d : ℕ} (hd : 1 ≤ d)
    (t : R) (b : ℕ) :
    modPartsLeSeries d (b + (d + 1)) t =
      PowerSeries.invOfUnit (1 - PowerSeries.C t * PowerSeries.X) 1 *
        (PowerSeries.invOfUnit (1 - PowerSeries.X) 1) ^ d * modPartsLeSeries d b t := by
  induction b with
  | zero =>
    rw [zero_add, modPartsLeSeries_zero, mul_one]; exact modPartsLeSeries_le_d_add_one hd t le_rfl
  | succ b ih =>
    have hstep : modStepSeries d ((b + 1) + (d + 1)) t = modStepSeries d (b + 1) t := by
      simp only [modStepSeries, show ((b + 1) + (d + 1) ≡ 1 [MOD d + 1]) ↔
        (b + 1 ≡ 1 [MOD d + 1]) by simp [Nat.ModEq, Nat.add_mod_right]]
    rw [show b + 1 + (d + 1) = (b + (d + 1)) + 1 by ring, modPartsLeSeries_succ, ih,
      show b + (d + 1) + 1 = (b + 1) + (d + 1) by ring, hstep, modPartsLeSeries_succ, mul_assoc]

/-- **Lemma `le:gfm` (`gf:mod1`, `main.tex:563`), cleared-denominator form**: valid for `1 ≤ d`
over any commutative ring `R`. -/
theorem modBivSeries_mul_denom {d : ℕ} (hd : 1 ≤ d) {R : Type*} [CommRing R] (t : R) :
    let x : MvPowerSeries (Fin 2) R := MvPowerSeries.X 0
    let y : MvPowerSeries (Fin 2) R := MvPowerSeries.X 1
    modBivSeries d t * ((1 - MvPowerSeries.C t * x) * (1 - x) ^ d - y ^ (d + 1)) *
        (x + y - 1) =
      MvPowerSeries.C t * x * y * (1 - x) ^ d * (x + y - 1) +
        x * y * (y ^ (d + 1) - y * (1 - x) ^ d) := by
  intro x y
  let U_uni : PowerSeries R := PowerSeries.invOfUnit (1 - PowerSeries.C t * PowerSeries.X) 1
  let V_uni : PowerSeries R := PowerSeries.invOfUnit (1 - PowerSeries.X) 1
  let D_uni : PowerSeries R := (1 - PowerSeries.C t * PowerSeries.X) * (1 - PowerSeries.X) ^ d
  have hU_mul : (1 - PowerSeries.C t * PowerSeries.X) * U_uni = 1 :=
    PowerSeries.mul_invOfUnit _ 1 (by simp)
  have hV_mul : (1 - PowerSeries.X : PowerSeries R) * V_uni = 1 :=
    PowerSeries.mul_invOfUnit _ 1 (by simp)
  have hper_D : ∀ b : ℕ, modPartsLeSeries d (b + (d + 1)) t * D_uni = modPartsLeSeries d b t := by
    intro b; rw [modPartsLeSeries_add_period hd]
    calc U_uni * V_uni ^ d * modPartsLeSeries d b t * D_uni
        = ((1 - PowerSeries.C t * PowerSeries.X) * U_uni) *
            (((1 - PowerSeries.X) * V_uni) ^ d) * modPartsLeSeries d b t := by
            dsimp [D_uni]; rw [mul_pow]; ring
      _ = modPartsLeSeries d b t := by rw [hU_mul, hV_mul, one_pow, one_mul, one_mul]
  have hS1 : (modPartsLeSeries d 1 t - modPartsLeSeries d 0 t) * D_uni =
      PowerSeries.C t * PowerSeries.X * (1 - PowerSeries.X) ^ d := by
    rw [modPartsLeSeries_le_d_add_one hd t (Nat.zero_le d), pow_zero, mul_one,
      modPartsLeSeries_zero]; dsimp [D_uni]; linear_combination (1 - PowerSeries.X) ^ d * hU_mul
  have hSi : ∀ i ∈ Finset.Icc 1 d,
      (modPartsLeSeries d (i + 1) t - modPartsLeSeries d i t) * D_uni =
        PowerSeries.X * (1 - PowerSeries.X) ^ (d - i) := by
    intro i hi; have hi' := Finset.mem_Icc.mp hi
    rcases Nat.exists_eq_add_of_le' hi'.1 with ⟨j, rfl⟩
    rw [modPartsLeSeries_le_d_add_one hd t hi'.2,
      modPartsLeSeries_le_d_add_one hd t (by omega : j ≤ d)]
    have hV_step : V_uni ^ j = (1 - PowerSeries.X) * V_uni ^ (j + 1) := by
      rw [pow_succ V_uni j]; linear_combination - V_uni ^ j * hV_mul
    have hpow : V_uni ^ (j + 1) * (1 - PowerSeries.X) ^ d =
        (1 - PowerSeries.X) ^ (d - (j + 1)) := by
      rw [show (1 - PowerSeries.X : PowerSeries R) ^ d =
          (1 - PowerSeries.X) ^ (j + 1) * (1 - PowerSeries.X) ^ (d - (j + 1)) by
            rw [← pow_add, Nat.add_sub_of_le hi'.2],
        ← mul_assoc, ← mul_pow, mul_comm V_uni, hV_mul, one_pow, one_mul]
    calc (U_uni * V_uni ^ (j + 1) - U_uni * V_uni ^ j) * D_uni
        = (U_uni * V_uni ^ (j + 1) -
            U_uni * ((1 - PowerSeries.X) * V_uni ^ (j + 1))) * D_uni := by
            conv_lhs => rw [hV_step]
      _ = PowerSeries.X * ((1 - PowerSeries.C t * PowerSeries.X) * U_uni) *
            (V_uni ^ (j + 1) * (1 - PowerSeries.X) ^ d) := by dsimp [D_uni]; ring
      _ = PowerSeries.X * (1 - PowerSeries.X) ^ (d - (j + 1)) := by rw [hU_mul, hpow, mul_one]
  let rhs : MvPowerSeries (Fin 2) R :=
    substX0 (PowerSeries.C t * PowerSeries.X * (1 - PowerSeries.X) ^ d) * y ^ 1 +
      ∑ i ∈ Finset.Icc 1 d,
        substX0 (PowerSeries.X * (1 - PowerSeries.X) ^ (d - i)) * y ^ (i + 1)
  have hrhs_eq : rhs = MvPowerSeries.C t * x * y * (1 - x) ^ d +
      x * y * ∑ i ∈ Finset.Icc 1 d, y ^ i * (1 - x) ^ (d - i) := by
    dsimp only [rhs]; rw [Finset.mul_sum]
    simp only [map_mul, map_sub, map_one, map_pow, substX0_C, substX0_X, pow_one]
    congr 1; · change (MvPowerSeries.C t * x * (1 - x) ^ d) * y = _; ring
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      change (x * (1 - x) ^ (d - i)) * y ^ (i + 1) = _; rw [pow_succ' y i]; ring
  have hmid : modBivSeries d t * ((1 - MvPowerSeries.C t * x) * (1 - x) ^ d - y ^ (d + 1)) =
      rhs := by
    rw [show (1 - MvPowerSeries.C t * x) * (1 - x) ^ d = substX0 D_uni by
      simp [D_uni, x, map_mul, map_sub, map_one, map_pow, substX0_C, substX0_X]]
    ext e; dsimp only [rhs, y]
    rw [mul_sub, map_sub, coeff_mul_substX0, coeff_mul_Y_pow, map_add, map_sum,
      coeff_substX0_mul_Y_pow]; simp_rw [coeff_substX0_mul_Y_pow]
    rcases he1 : e 1 with _ | b
    · simp [pair01]
    · have hleft : (∑ x ∈ Finset.antidiagonal (e 0),
          MvPowerSeries.coeff (pair01 x.1 (b + 1)) (modBivSeries d t) *
            PowerSeries.coeff x.2 D_uni) =
          PowerSeries.coeff (e 0) ((modPartsLeSeries d (b + 1) t - modPartsLeSeries d b t) *
            D_uni) := by
        rw [PowerSeries.coeff_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by
          rw [coeff_modBivSeries_eq_sub]
      rw [hleft]; rcases b with _ | b
      · rw [ite_eq_right_iff.mpr (by omega), sub_zero, hS1,
          ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), Finset.sum_eq_zero (fun i hi ↦ by
            have := (Finset.mem_Icc.mp hi).1; exact ite_eq_right_iff.mpr (by omega)), add_zero]
      · by_cases hbd : b + 1 ≤ d
        · have hmem : b + 1 ∈ Finset.Icc 1 d := Finset.mem_Icc.mpr ⟨by omega, hbd⟩
          have hr1 : (∑ i ∈ Finset.Icc 1 d, if b + 2 = i + 1 then
              PowerSeries.coeff (e 0) ((PowerSeries.X : PowerSeries R) *
                (1 - PowerSeries.X) ^ (d - i)) else 0) =
              PowerSeries.coeff (e 0) ((PowerSeries.X : PowerSeries R) *
                (1 - PowerSeries.X) ^ (d - (b + 1))) := by
            rw [Finset.sum_eq_single (b + 1)]
            · simp
            · intro i _ hne; exact ite_eq_right_iff.mpr (by omega)
            · intro hnot; exact absurd hmem hnot
          have hsub0 : (if d + 1 ≤ b + 2 then
              MvPowerSeries.coeff (pair01 (e 0) (b + 2 - (d + 1))) (modBivSeries d t) else 0) =
              0 := by
            split_ifs with hle
            · rw [show b + 2 - (d + 1) = 0 by omega, pair01, coeff_modBivSeries_pair]; simp
            · rfl
          rw [hsub0, sub_zero, show b + 2 = (b + 1) + 1 by ring, hSi (b + 1) hmem,
            ite_eq_right_iff.mpr (by omega), zero_add, hr1]
        · have hsub_eq :
              (modPartsLeSeries d (b + 2) t - modPartsLeSeries d (b + 1) t) * D_uni =
                modPartsLeSeries d (b + 1 - d) t - modPartsLeSeries d (b - d) t := by
            rw [sub_mul, show b + 2 = (b + 1 - d) + (d + 1) by omega, hper_D,
              show b + 1 = (b - d) + (d + 1) by omega, hper_D]
          rw [ite_eq_left_iff.mpr (by omega), show b + 2 - (d + 1) = (b - d) + 1 by omega,
            coeff_modBivSeries_eq_sub, show b - d + 1 = b + 1 - d by omega, hsub_eq, sub_self,
            ite_eq_right_iff.mpr (by omega), Finset.sum_eq_zero (fun i hi ↦ by
              have := (Finset.mem_Icc.mp hi).2; exact ite_eq_right_iff.mpr (by omega)), add_zero]
  have htel : ∀ k : ℕ, 1 ≤ k →
      (∑ i ∈ Finset.Icc 1 k, y ^ i * (1 - x) ^ (k - i)) * (x + y - 1) =
        y ^ (k + 1) - y * (1 - x) ^ k := by
    intro k hk; induction k, hk using Nat.le_induction with
    | base => simp; ring
    | succ k hk ih =>
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), Nat.sub_self, pow_zero, mul_one, add_mul]
      have hcongr : ∑ i ∈ Finset.Icc 1 k, y ^ i * (1 - x) ^ (k + 1 - i) =
          (1 - x) * ∑ i ∈ Finset.Icc 1 k, y ^ i * (1 - x) ^ (k - i) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
        have := (Finset.mem_Icc.mp hi).2
        rw [show k + 1 - i = (k - i) + 1 by omega, pow_succ]; ring
      rw [hcongr, mul_assoc (1 - x), ih]; ring
  rw [hmid, hrhs_eq, add_mul, mul_assoc (x * y), htel d hd]

/-- **Lemma `le:gfm` (`gf:mod1`, `main.tex:563`), `invOfUnit` form**: valid for `1 ≤ d` over any
commutative ring `R`. -/
theorem modBivSeries_eq {d : ℕ} (hd : 1 ≤ d) {R : Type*} [CommRing R] (t : R) :
    let x : MvPowerSeries (Fin 2) R := MvPowerSeries.X 0
    let y : MvPowerSeries (Fin 2) R := MvPowerSeries.X 1
    modBivSeries d t =
      (MvPowerSeries.C t * x * y * (1 - x) ^ d * (x + y - 1) +
          x * y * (y ^ (d + 1) - y * (1 - x) ^ d)) *
        MvPowerSeries.invOfUnit ((1 - MvPowerSeries.C t * x) * (1 - x) ^ d - y ^ (d + 1)) 1 *
        MvPowerSeries.invOfUnit (x + y - 1) (-1) := by
  intro x y
  have h1 := mvps_eq_mul_invOfUnit (x + y - 1) (-1) (modBivSeries_mul_denom hd t) (by simp [x, y])
  have h2 := mvps_eq_mul_invOfUnit ((1 - MvPowerSeries.C t * x) * (1 - x) ^ d - y ^ (d + 1)) 1 h1
    (by simp [x, y])
  rw [h2, mul_right_comm]

/-- Univariate perimeter generating series $\sum_{\lambda \in \mathcal{P}}
t^{\mathrm{mod}'_d(\lambda)} x^{\Gamma(\lambda)}$ for nonempty partitions. -/
def modComplPeriSeries (d : ℕ) {R : Type*} [CommSemiring R] (t : R) : PowerSeries R :=
  PowerSeries.mk fun n ↦ if n = 0 then 0 else ∑ lam ∈ H n, t ^ modComplCount d lam.2

theorem modComplPeriSeries_def (d : ℕ) {R : Type*} [CommSemiring R] (t : R) :
    modComplPeriSeries d t = PowerSeries.mk (fun n ↦
      if n = 0 then 0 else ∑ lam ∈ H n, t ^ modComplCount d lam.2) := by rfl

@[simp]
theorem coeff_modComplPeriSeries (d : ℕ) {R : Type*} [CommSemiring R] (t : R) (n : ℕ) :
    PowerSeries.coeff n (modComplPeriSeries d t) =
      if n = 0 then 0 else ∑ lam ∈ H n, t ^ modComplCount d lam.2 := by
  rw [modComplPeriSeries_def, PowerSeries.coeff_mk]

private theorem modComplPeriSeries_mul_denom_poly {d : ℕ} (hd : 1 ≤ d) :
    modComplPeriSeries d (Polynomial.X : Polynomial ℤ) *
        ((1 - PowerSeries.X - PowerSeries.C (Polynomial.X : Polynomial ℤ) * PowerSeries.X) *
          ((1 - PowerSeries.C (Polynomial.X : Polynomial ℤ) * PowerSeries.X) ^ d *
            (PowerSeries.X - 1) + PowerSeries.X ^ (d + 1))) =
      PowerSeries.X *
        (PowerSeries.C (Polynomial.X : Polynomial ℤ) * PowerSeries.X ^ (d + 1) +
          (1 - PowerSeries.C (Polynomial.X : Polynomial ℤ) * PowerSeries.X) ^ d *
            (PowerSeries.X - 1)) := by
  let A : Polynomial ℤ := Polynomial.X
  let K := FractionRing (Polynomial ℤ); let f : Polynomial ℤ →+* K := algebraMap _ K
  have hf_inj : Function.Injective f := IsFractionRing.injective (Polynomial ℤ) K
  let T : K := f A
  have hT_ne : T ≠ 0 := fun h ↦ Polynomial.X_ne_zero (hf_inj (h.trans (map_zero f).symm))
  have hTinv : T * T⁻¹ = 1 := mul_inv_cancel₀ hT_ne
  have hid := congrArg (evalXY T) (modBivSeries_mul_denom hd T⁻¹)
  have hG : evalXY T (modBivSeries d T⁻¹) = PowerSeries.X * modComplPeriSeries d T := by
    have hmb : modBivSeries d T⁻¹ = partBivSeries (modCount d) T⁻¹ := rfl
    rw [hmb, evalXY_partBivSeries (modCount d) T⁻¹ T]
    congr 1; ext n; rw [PowerSeries.coeff_mk, coeff_modComplPeriSeries]
    split_ifs <;> [rfl; refine Finset.sum_congr rfl fun lam _ ↦ ?_]
    rw [(modCount_add_modComplCount d lam.2).symm, pow_add, mul_assoc,
      mul_comm (T ^ modComplCount d lam.2), ← mul_assoc, ← mul_pow, hTinv, one_pow, one_mul]
  have hCT : PowerSeries.C T⁻¹ * (PowerSeries.C T * PowerSeries.X) = PowerSeries.X := by
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hT_ne, map_one, one_mul]
  simp only [map_mul, map_sub, map_add, map_one, map_pow, evalXY_X0, evalXY_X1, evalXY_C,
    hG] at hid
  rw [hCT] at hid
  have hid' :
      PowerSeries.X * (modComplPeriSeries d T *
          ((1 - PowerSeries.X - PowerSeries.C T * PowerSeries.X) *
            ((1 - PowerSeries.C T * PowerSeries.X) ^ d * (PowerSeries.X - 1) +
              PowerSeries.X ^ (d + 1)))) =
        PowerSeries.X * (PowerSeries.X *
          (PowerSeries.C T * PowerSeries.X ^ (d + 1) +
            (1 - PowerSeries.C T * PowerSeries.X) ^ d * (PowerSeries.X - 1))) := by
    linear_combination hid
  refine PowerSeries.map_injective f hf_inj ?_
  have hmap : PowerSeries.map f (modComplPeriSeries d A) = modComplPeriSeries d T := by
    ext n; simp only [PowerSeries.coeff_map, coeff_modComplPeriSeries]; split_ifs <;> simp [T]
  simpa [map_mul, map_sub, map_add, map_one, map_pow, PowerSeries.map_C, PowerSeries.map_X,
    hmap, T, A] using PowerSeries.X_mul_cancel hid'

/-- **Lemma `le:gfm` (`gf:nmod1`, `main.tex:567`), cleared-denominator form**: valid for `1 ≤ d`
over any commutative ring `R`. -/
theorem modComplPeriSeries_mul_denom {d : ℕ} (hd : 1 ≤ d) {R : Type*} [CommRing R] (t : R) :
    modComplPeriSeries d t *
        ((1 - PowerSeries.X - PowerSeries.C t * PowerSeries.X) *
          ((1 - PowerSeries.C t * PowerSeries.X) ^ d * (PowerSeries.X - 1) +
            PowerSeries.X ^ (d + 1))) =
      PowerSeries.X *
        (PowerSeries.C t * PowerSeries.X ^ (d + 1) +
          (1 - PowerSeries.C t * PowerSeries.X) ^ d * (PowerSeries.X - 1)) := by
  let ev : Polynomial ℤ →+* R := Polynomial.eval₂RingHom (Int.castRingHom R) t
  have hmap : PowerSeries.map ev (modComplPeriSeries d (Polynomial.X : Polynomial ℤ)) =
      modComplPeriSeries d t := by
    ext n; simp only [PowerSeries.coeff_map, coeff_modComplPeriSeries]; split_ifs <;> simp [ev]
  simpa [map_mul, map_sub, map_add, map_one, map_pow, PowerSeries.map_C, PowerSeries.map_X,
    hmap, ev] using congrArg (PowerSeries.map ev) (modComplPeriSeries_mul_denom_poly hd)

/-- **Lemma `le:gfm` (`gf:nmod1`, `main.tex:567`), `invOfUnit` form**: valid for `1 ≤ d` over any
commutative ring `R`. -/
theorem modComplPeriSeries_eq {d : ℕ} (hd : 1 ≤ d) {R : Type*} [CommRing R] (t : R) :
    modComplPeriSeries d t =
      PowerSeries.X *
          (PowerSeries.C t * PowerSeries.X ^ (d + 1) +
            (1 - PowerSeries.C t * PowerSeries.X) ^ d * (PowerSeries.X - 1)) *
        PowerSeries.invOfUnit
          ((1 - PowerSeries.X - PowerSeries.C t * PowerSeries.X) *
            ((1 - PowerSeries.C t * PowerSeries.X) ^ d * (PowerSeries.X - 1) +
              PowerSeries.X ^ (d + 1))) (-1) :=
  ps_eq_mul_invOfUnit _ (-1) (modComplPeriSeries_mul_denom hd t) (by simp)

end Papers.arxiv_2204_02879
