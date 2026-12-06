module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Backes, Davor Dragicevic, Wenmeng
   Zhang, "Smooth linearization of nonautonomous dynamics under polynomial behaviour",
   arXiv:2210.04804, https://arxiv.org/abs/2210.04804. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.NonautonomousDichotomy.ModuleNormCocycle
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.PNat.Basic

/-!
# Discrete Nonautonomous Cocycles, Polynomial and Exponential Dichotomies, and Spectra

Core discrete-time definitions from Section 2 of Backes, Dragičević, and
Zhang, *Smooth linearization of nonautonomous dynamics under polynomial behaviour*
(`arXiv:2210.04804v1`), stated over an arbitrary real normed space `X` so that both the
finite-dimensional Euclidean setting `EuclideanSpace ℝ (Fin d)` and the infinite-dimensional
Hilbert/Banach extension of Section 3.3 share a single canonical
interface.

Following the paper's index conventions (`main.tex:154`), positive integers `\N = {1, 2, ...}` are
modeled by `ℕ+`, nonnegative integers `\Z^+ = {0, 1, ...}` by `ℕ`, and discrete time domains
`J ∈ {\Z, \Z^+, \Z^-}` by `Set.univ`, `Set.Ici (0 : ℤ)`, and `Set.Iic (0 : ℤ)` in `Set ℤ`.

## Main declarations

* `Papers.arxiv_2210_04804.pnatCocycle`, `Papers.arxiv_2210_04804.natCocycle`: discrete
  invertible linear cocycles `\cA(m, n)` on `ℕ+` and `ℕ` (`\eqref{eq: cocycle}`).
* `Papers.arxiv_2210_04804.dyadicPNat`, `Papers.arxiv_2210_04804.dyadicBlockOp`,
  `Papers.arxiv_2210_04804.dyadicNormSeq`: dyadic times `2^n ∈ ℕ+`, dyadic block operators
  `B_n = \cA(2^{n+1}, 2^n)` (`\eqref{BN}`), and dyadically sampled norm sequences `‖·‖_{2^n}`.
* `Papers.arxiv_2210_04804.HasNonunifStrongPolyDichotomyWith`,
  `Papers.arxiv_2210_04804.HasNonunifStrongPolyDichotomy`,
  `Papers.arxiv_2210_04804.HasUnifStrongPolyDichotomy`: nonuniform and uniform strong polynomial
  dichotomies.
* `Papers.arxiv_2210_04804.IsDiscreteTimeAxis`,
  `Papers.arxiv_2210_04804.HasNonunifStrongExpDichotomyOnWith`,
  `Papers.arxiv_2210_04804.HasNonunifStrongExpDichotomyOn`,
  `Papers.arxiv_2210_04804.HasUnifStrongExpDichotomyOn`: nonuniform and uniform strong
  exponential dichotomies on `J ∈ {\Z, \Z^+, \Z^-}`.
* `Papers.arxiv_2210_04804.HasPNatPolyGrowthWith`, `Papers.arxiv_2210_04804.HasPNatPolyGrowth`,
  `Papers.arxiv_2210_04804.HasStrongPolyDichotomyWith`,
  `Papers.arxiv_2210_04804.HasStrongPolyDichotomy`: bounded polynomial growth and strong
  polynomial dichotomy with respect to a sequence of norms on `ℕ+`.
* `Papers.arxiv_2210_04804.HasStrongExpDichotomyOnWith`,
  `Papers.arxiv_2210_04804.HasStrongExpDichotomyOn`,
  `Papers.arxiv_2210_04804.HasNatExpGrowthWith`, `Papers.arxiv_2210_04804.HasNatExpGrowth`,
  `Papers.arxiv_2210_04804.HasNatStrongExpDichotomyWith`,
  `Papers.arxiv_2210_04804.HasNatStrongExpDichotomy`: strong exponential dichotomies with respect
  to norm sequences on `J` and on `ℕ`.
* `Papers.arxiv_2210_04804.polyRescaleSeq`,
  `Papers.arxiv_2210_04804.polyDichotomySpectrum`,
  `Papers.arxiv_2210_04804.natExpDichotomySpectrum`: polynomial dichotomy spectrum
  `Σ_{PD, A, S}` and one-sided exponential dichotomy spectrum `Σ_{ED, A, S}`.

## Source correspondence

* `main.tex` (`arXiv:2210.04804v1`):
  * Equation `\eqref{eq: cocycle}` (`main.tex:155-160`): `pnatCocycle`, `natCocycle`.
  * Definition 1 `\label{def-SPD}` (`main.tex:168-189`): `HasNonunifStrongPolyDichotomyWith`,
    `HasNonunifStrongPolyDichotomy`, `HasUnifStrongPolyDichotomy`.
  * Definition 2 `\label{ED-1}` / `\label{be}` (`main.tex:195-214`): `IsDiscreteTimeAxis`,
    `HasNonunifStrongExpDichotomyOnWith`, `HasNonunifStrongExpDichotomyOn`,
    `HasUnifStrongExpDichotomyOn`.
  * Definition 3 `\label{def-SPD-SN}` (`main.tex:220-241`): `HasPNatPolyGrowthWith`,
    `HasPNatPolyGrowth`, `HasStrongPolyDichotomyWith`, `HasStrongPolyDichotomy`.
  * Definition 4 `\label{1753}` (`main.tex:349-371`): `HasStrongExpDichotomyOnWith`,
    `HasStrongExpDichotomyOn`, `HasNatExpGrowthWith`, `HasNatExpGrowth`,
    `HasNatStrongExpDichotomyWith`, `HasNatStrongExpDichotomy`.
  * Equation `\eqref{BN}` (`main.tex:391-393`): `dyadicPNat`, `dyadicBlockOp`, `dyadicNormSeq`.
  * Definition 5 `\label{def-01}` (`main.tex:488-491`): `polyRescaleSeq`, `polyDichotomySpectrum`.
  * Definition 6 `\label{def-SED}` (`main.tex:493-496`): `natExpDichotomySpectrum`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_04804

open Dynamics Set

/-! ### 1. Discrete linear cocycles on `ℕ+` and `ℕ`, rescaling, and dyadic blocks -/

section Cocycles

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private def intExtendPNat (A : ℕ+ → (X ≃L[ℝ] X)) (k : ℤ) : X ≃L[ℝ] X :=
  if hk : 1 ≤ k then A ⟨k.toNat, by omega⟩ else ContinuousLinearEquiv.refl ℝ X

private lemma intExtendPNat_coe (A : ℕ+ → (X ≃L[ℝ] X)) (n : ℕ+) :
    intExtendPNat A (n : ℤ) = A n := by
  have hn : 1 ≤ (n : ℤ) := Nat.one_le_cast.mpr n.pos
  simp only [intExtendPNat, hn, ↓reduceDIte]
  exact congrArg A (Subtype.ext (Int.toNat_natCast n))

private def intExtendNat (B : ℕ → (X ≃L[ℝ] X)) (k : ℤ) : X ≃L[ℝ] X :=
  if 0 ≤ k then B k.toNat else ContinuousLinearEquiv.refl ℝ X

private lemma intExtendNat_coe (B : ℕ → (X ≃L[ℝ] X)) (n : ℕ) :
    intExtendNat B (n : ℤ) = B n := by
  simp [intExtendNat]

/-- Two-parameter invertible linear cocycle `\cA(m, n)` generated by a `ℕ+`-indexed sequence
`A : ℕ+ → (X ≃L[ℝ] X)` (`\eqref{eq: cocycle}`, `main.tex:155-160`). -/
def pnatCocycle (A : ℕ+ → (X ≃L[ℝ] X)) (m n : ℕ+) : X ≃L[ℝ] X :=
  intCocycle (intExtendPNat A) (m : ℤ) (n : ℤ)

@[simp] lemma pnatCocycle_self (A : ℕ+ → (X ≃L[ℝ] X)) (n : ℕ+) :
    pnatCocycle A n n = ContinuousLinearEquiv.refl ℝ X := by
  simp [pnatCocycle]

@[simp] lemma pnatCocycle_add_one_self (A : ℕ+ → (X ≃L[ℝ] X)) (n : ℕ+) :
    pnatCocycle A (n + 1) n = A n := by
  have hcast : (((n + 1 : ℕ+) : ℕ) : ℤ) = ((n : ℕ) : ℤ) + 1 := by
    rw [PNat.add_coe, PNat.val_ofNat, Nat.cast_add, Nat.cast_one]
  rw [pnatCocycle, hcast, intCocycle_add_one_self, intExtendPNat_coe]

@[simp] lemma pnatCocycle_symm (A : ℕ+ → (X ≃L[ℝ] X)) (m n : ℕ+) :
    (pnatCocycle A m n).symm = pnatCocycle A n m := by
  simp [pnatCocycle]

@[simp] lemma pnatCocycle_add_one_left (A : ℕ+ → (X ≃L[ℝ] X)) (m n : ℕ+) (x : X) :
    pnatCocycle A (m + 1) n x = A m (pnatCocycle A m n x) := by
  have hcast : (((m + 1 : ℕ+) : ℕ) : ℤ) = ((m : ℕ) : ℤ) + 1 := by
    rw [PNat.add_coe, PNat.val_ofNat, Nat.cast_add, Nat.cast_one]
  rw [pnatCocycle, hcast, intCocycle_add_one_left, intExtendPNat_coe]; rfl

/-- Cocycle composition law for `pnatCocycle`. -/
theorem pnatCocycle_comp (A : ℕ+ → (X ≃L[ℝ] X)) (m k n : ℕ+) :
    (pnatCocycle A k n).trans (pnatCocycle A m k) = pnatCocycle A m n := by
  exact intCocycle_comp (intExtendPNat A) (m : ℤ) (k : ℤ) (n : ℤ)

@[simp] lemma pnatCocycle_comp_apply (A : ℕ+ → (X ≃L[ℝ] X)) (m k n : ℕ+) (x : X) :
    pnatCocycle A m k (pnatCocycle A k n x) = pnatCocycle A m n x :=
  DFunLike.congr_fun (pnatCocycle_comp A m k n) x

lemma pnatCocycle_add_one_right (A : ℕ+ → (X ≃L[ℝ] X)) (m n : ℕ+) (x : X) :
    pnatCocycle A m (n + 1) x = pnatCocycle A m n ((A n).symm x) := by
  have h := (pnatCocycle_comp_apply A m n (n + 1) x).symm
  rwa [← pnatCocycle_symm A (n + 1) n, pnatCocycle_add_one_self] at h

/-- Single-step intertwining `A_n P_n = P_{n+1} A_n` on `ℕ+` propagates to all `pnatCocycle A m n`
transitions. -/
theorem pnatCocycle_comp_proj {A : ℕ+ → (X ≃L[ℝ] X)} {P : ℕ+ → (X →L[ℝ] X)}
    (hP : ∀ n : ℕ+, (A n : X →L[ℝ] X).comp (P n) = (P (n + 1)).comp (A n : X →L[ℝ] X))
    (m n : ℕ+) :
    (pnatCocycle A m n : X →L[ℝ] X).comp (P n) = (P m).comp (pnatCocycle A m n : X →L[ℝ] X) := by
  have hfwd : ∀ (d : ℕ) (k : ℕ+),
      (pnatCocycle A ⟨(k : ℕ) + d, by positivity⟩ k : X →L[ℝ] X).comp (P k) =
        (P ⟨(k : ℕ) + d, by positivity⟩).comp
          (pnatCocycle A ⟨(k : ℕ) + d, by positivity⟩ k : X →L[ℝ] X) := by
    intro d
    induction d with
    | zero =>
      intro k
      have hk : (⟨(k : ℕ) + 0, by positivity⟩ : ℕ+) = k := Subtype.ext (Nat.add_zero k)
      rw [hk]; ext x; simp
    | succ d ih =>
      intro k
      let m' : ℕ+ := ⟨(k : ℕ) + d, by positivity⟩
      have hsucc : (⟨(k : ℕ) + (d + 1), by positivity⟩ : ℕ+) = m' + (1 : ℕ+) :=
        Subtype.ext (Nat.add_assoc (k : ℕ) d 1).symm
      rw [hsucc]; ext x
      have h1 : pnatCocycle A m' k (P k x) = P m' (pnatCocycle A m' k x) :=
        DFunLike.congr_fun (ih k) x
      have h2 := DFunLike.congr_fun (hP m') (pnatCocycle A m' k x)
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        pnatCocycle_add_one_left] at h2 ⊢
      rw [h1, h2]
  rcases le_total n m with hnm | hmn
  · have hm : m = ⟨(n : ℕ) + ((m : ℕ) - (n : ℕ)), by positivity⟩ :=
      Subtype.ext (Nat.add_sub_of_le hnm).symm
    rw [hm]; exact hfwd ((m : ℕ) - (n : ℕ)) n
  · have hn : n = ⟨(m : ℕ) + ((n : ℕ) - (m : ℕ)), by positivity⟩ :=
      Subtype.ext (Nat.add_sub_of_le hmn).symm
    have hrev := hfwd ((n : ℕ) - (m : ℕ)) m
    rw [← hn] at hrev
    ext x
    have hx := DFunLike.congr_fun hrev (pnatCocycle A m n x)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      pnatCocycle_comp_apply, pnatCocycle_self, ContinuousLinearEquiv.refl_apply] at hx
    exact (congrArg (pnatCocycle A m n) hx).symm.trans (by simp)

lemma pnatCocycle_proj_apply {A : ℕ+ → (X ≃L[ℝ] X)} {P : ℕ+ → (X →L[ℝ] X)}
    (hP : ∀ n : ℕ+, (A n : X →L[ℝ] X).comp (P n) = (P (n + 1)).comp (A n : X →L[ℝ] X))
    (m n : ℕ+) (x : X) :
    pnatCocycle A m n (P n x) = P m (pnatCocycle A m n x) :=
  DFunLike.congr_fun (pnatCocycle_comp_proj hP m n) x

lemma pnatCocycle_id_sub_proj_apply {A : ℕ+ → (X ≃L[ℝ] X)} {P : ℕ+ → (X →L[ℝ] X)}
    (hP : ∀ n : ℕ+, (A n : X →L[ℝ] X).comp (P n) = (P (n + 1)).comp (A n : X →L[ℝ] X))
    (m n : ℕ+) (x : X) :
    pnatCocycle A m n ((ContinuousLinearMap.id ℝ X - P n) x) =
      (ContinuousLinearMap.id ℝ X - P m) (pnatCocycle A m n x) := by
  simp [map_sub, pnatCocycle_proj_apply hP m n x]

/-- Polynomially rescaled operator sequence `(((n + 1) / n)^{-τ} A_n)_{n ∈ ℕ+}` appearing in the
definition of `Σ_{PD, A, S}` (`\label{def-01}`, `main.tex:490`). -/
noncomputable def polyRescaleSeq (τ : ℝ) (A : ℕ+ → (X ≃L[ℝ] X)) (n : ℕ+) : X ≃L[ℝ] X :=
  scaleCLE ((((n : ℝ) + 1) / (n : ℝ)) ^ (-τ)) (by positivity) (A n)

lemma polyRescaleSeq_def (τ : ℝ) (A : ℕ+ → (X ≃L[ℝ] X)) (n : ℕ+) :
    polyRescaleSeq τ A n =
      scaleCLE ((((n : ℝ) + 1) / (n : ℝ)) ^ (-τ)) (by positivity) (A n) := by rfl

@[simp] lemma polyRescaleSeq_apply (τ : ℝ) (A : ℕ+ → (X ≃L[ℝ] X)) (n : ℕ+) (x : X) :
    polyRescaleSeq τ A n x = ((((n : ℝ) + 1) / (n : ℝ)) ^ (-τ)) • A n x := by rfl

@[simp] lemma polyRescaleSeq_zero (A : ℕ+ → (X ≃L[ℝ] X)) :
    polyRescaleSeq 0 A = A := by
  funext n; ext x; simp

/-- Telescoping cocycle formula for `polyRescaleSeq τ A`:
`\cA_{τ}(m, n) x = (m / n)^{-τ} \cA(m, n) x`. -/
theorem pnatCocycle_polyRescaleSeq (τ : ℝ) (A : ℕ+ → (X ≃L[ℝ] X)) (m n : ℕ+) (x : X) :
    pnatCocycle (polyRescaleSeq τ A) m n x =
      (((m : ℝ) / (n : ℝ)) ^ (-τ)) • pnatCocycle A m n x := by
  have hfwd : ∀ (d : ℕ) (k : ℕ+) (z : X),
      pnatCocycle (polyRescaleSeq τ A) ⟨(k : ℕ) + d, by positivity⟩ k z =
        (((((k : ℕ) + d : ℕ) : ℝ) / (k : ℝ)) ^ (-τ)) •
          pnatCocycle A ⟨(k : ℕ) + d, by positivity⟩ k z := by
    intro d
    induction d with
    | zero =>
      intro k z
      have hk : (⟨(k : ℕ) + 0, by positivity⟩ : ℕ+) = k := Subtype.ext (Nat.add_zero k)
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr k.pos
      rw [hk, pnatCocycle_self, pnatCocycle_self, Nat.add_zero, div_self hk_pos.ne',
        Real.one_rpow, one_smul]
    | succ d ih =>
      intro k z
      let m' : ℕ+ := ⟨(k : ℕ) + d, by positivity⟩
      have hsucc : (⟨(k : ℕ) + (d + 1), by positivity⟩ : ℕ+) = m' + (1 : ℕ+) :=
        Subtype.ext (Nat.add_assoc (k : ℕ) d 1).symm
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr k.pos
      have hm'_pos : (0 : ℝ) < (m' : ℝ) := Nat.cast_pos.mpr m'.pos
      rw [hsucc, pnatCocycle_add_one_left, ih k z, polyRescaleSeq_apply, map_smul, smul_smul,
        ← pnatCocycle_add_one_left]
      congr 1
      have hcast_m' : ((m' : ℕ) : ℝ) = (((k : ℕ) + d : ℕ) : ℝ) := rfl
      have hcast_succ : ((((k : ℕ) + (d + 1) : ℕ) : ℝ)) = (m' : ℝ) + 1 := by
        simp [m', Nat.cast_add, add_assoc]
      rw [← hcast_m', hcast_succ, ← Real.mul_rpow (by positivity) (by positivity)]
      congr 1
      field_simp [hk_pos.ne', hm'_pos.ne']
  rcases le_total n m with hnm | hmn
  · have hm : m = ⟨(n : ℕ) + ((m : ℕ) - (n : ℕ)), by positivity⟩ :=
      Subtype.ext (Nat.add_sub_of_le hnm).symm
    have h := hfwd ((m : ℕ) - (n : ℕ)) n x
    rw [← hm] at h
    have hcast : (((n : ℕ) + ((m : ℕ) - (n : ℕ)) : ℕ) : ℝ) = (m : ℝ) := by
      exact_mod_cast Nat.add_sub_of_le hnm
    rwa [hcast] at h
  · have hn : n = ⟨(m : ℕ) + ((n : ℕ) - (m : ℕ)), by positivity⟩ :=
      Subtype.ext (Nat.add_sub_of_le hmn).symm
    have h := hfwd ((n : ℕ) - (m : ℕ)) m (pnatCocycle (polyRescaleSeq τ A) m n x)
    rw [← hn, pnatCocycle_comp_apply, pnatCocycle_self, ContinuousLinearEquiv.refl_apply] at h
    have hcast : (((m : ℕ) + ((n : ℕ) - (m : ℕ)) : ℕ) : ℝ) = (n : ℝ) := by
      exact_mod_cast Nat.add_sub_of_le hmn
    rw [hcast] at h
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr m.pos
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr n.pos
    have hinv := congrArg (fun y ↦ (((m : ℝ) / (n : ℝ)) ^ (-τ)) • (pnatCocycle A m n) y) h
    simp only [map_smul, smul_smul, pnatCocycle_comp_apply, pnatCocycle_self,
      ContinuousLinearEquiv.refl_apply] at hinv
    have hprod : ((m : ℝ) / (n : ℝ)) ^ (-τ) * ((n : ℝ) / (m : ℝ)) ^ (-τ) = 1 := by
      rw [← Real.mul_rpow (by positivity) (by positivity),
        div_mul_div_cancel₀ hn_pos.ne', div_self hm_pos.ne', Real.one_rpow]
    rw [hprod, one_smul] at hinv
    exact hinv.symm

/-- Two-parameter invertible linear cocycle `\cB(m, n)` generated by a `ℕ`-indexed (`\Z^+`)
sequence `B : ℕ → (X ≃L[ℝ] X)` (`\eqref{eq: cocycle}`, `main.tex:155-160`). -/
def natCocycle (B : ℕ → (X ≃L[ℝ] X)) (m n : ℕ) : X ≃L[ℝ] X :=
  intCocycle (intExtendNat B) (m : ℤ) (n : ℤ)

@[simp] lemma natCocycle_self (B : ℕ → (X ≃L[ℝ] X)) (n : ℕ) :
    natCocycle B n n = ContinuousLinearEquiv.refl ℝ X := by
  simp [natCocycle]

@[simp] lemma natCocycle_add_one_self (B : ℕ → (X ≃L[ℝ] X)) (n : ℕ) :
    natCocycle B (n + 1) n = B n := by
  rw [natCocycle, Nat.cast_add, Nat.cast_one, intCocycle_add_one_self, intExtendNat_coe]

@[simp] lemma natCocycle_symm (B : ℕ → (X ≃L[ℝ] X)) (m n : ℕ) :
    (natCocycle B m n).symm = natCocycle B n m := by
  simp [natCocycle]

@[simp] lemma natCocycle_add_one_left (B : ℕ → (X ≃L[ℝ] X)) (m n : ℕ) (x : X) :
    natCocycle B (m + 1) n x = B m (natCocycle B m n x) := by
  rw [natCocycle, Nat.cast_add, Nat.cast_one, intCocycle_add_one_left, intExtendNat_coe]; rfl

/-- Cocycle composition law for `natCocycle`. -/
theorem natCocycle_comp (B : ℕ → (X ≃L[ℝ] X)) (m k n : ℕ) :
    (natCocycle B k n).trans (natCocycle B m k) = natCocycle B m n := by
  exact intCocycle_comp (intExtendNat B) (m : ℤ) (k : ℤ) (n : ℤ)

@[simp] lemma natCocycle_comp_apply (B : ℕ → (X ≃L[ℝ] X)) (m k n : ℕ) (x : X) :
    natCocycle B m k (natCocycle B k n x) = natCocycle B m n x :=
  DFunLike.congr_fun (natCocycle_comp B m k n) x

lemma natCocycle_add_one_right (B : ℕ → (X ≃L[ℝ] X)) (m n : ℕ) (x : X) :
    natCocycle B m (n + 1) x = natCocycle B m n ((B n).symm x) := by
  have h := (natCocycle_comp_apply B m n (n + 1) x).symm
  rwa [← natCocycle_symm B (n + 1) n, natCocycle_add_one_self] at h

/-- Scaling every `B k` by `c ≠ 0` scales `natCocycle B m n` by `c ^ ((m : ℤ) - (n : ℤ))`. -/
theorem natCocycle_scaleCLE (c : ℝ) (hc : c ≠ 0) (B : ℕ → (X ≃L[ℝ] X)) (m n : ℕ) (x : X) :
    natCocycle (fun k ↦ scaleCLE c hc (B k)) m n x =
      c ^ ((m : ℤ) - (n : ℤ)) • natCocycle B m n x := by
  suffices ∀ (d : ℕ) (k : ℕ) (z : X),
      natCocycle (fun i ↦ scaleCLE c hc (B i)) (k + d) k z =
        c ^ (d : ℤ) • natCocycle B (k + d) k z by
    rcases le_total n m with hnm | hmn
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
      simpa [Nat.cast_add, add_sub_cancel_left] using this d n x
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
      have h := this d m (natCocycle (fun i ↦ scaleCLE c hc (B i)) m (m + d) x)
      rw [natCocycle_comp_apply, natCocycle_self, ContinuousLinearEquiv.refl_apply] at h
      have hinv := congrArg (fun y ↦ c ^ (-(d : ℤ)) • natCocycle B m (m + d) y) h
      simp only [map_smul, smul_smul, ← zpow_add₀ hc, neg_add_cancel, zpow_zero, one_smul,
        natCocycle_comp_apply, natCocycle_self, ContinuousLinearEquiv.refl_apply] at hinv
      simpa [Nat.cast_add, sub_add_cancel_left] using hinv.symm
  intro d
  induction d with
  | zero => simp
  | succ d ih =>
    intro k z
    rw [Nat.add_succ, natCocycle_add_one_left, ih k z, scaleCLE_apply, map_smul, smul_smul,
      ← natCocycle_add_one_left, Nat.cast_succ, zpow_add_one₀ hc, mul_comm]

/-- Single-step intertwining `B_n P_n = P_{n+1} B_n` on `ℕ` propagates to all `natCocycle B m n`
transitions. -/
theorem natCocycle_comp_proj {B : ℕ → (X ≃L[ℝ] X)} {P : ℕ → (X →L[ℝ] X)}
    (hP : ∀ n : ℕ, (B n : X →L[ℝ] X).comp (P n) = (P (n + 1)).comp (B n : X →L[ℝ] X))
    (m n : ℕ) :
    (natCocycle B m n : X →L[ℝ] X).comp (P n) = (P m).comp (natCocycle B m n : X →L[ℝ] X) := by
  have hfwd : ∀ (d k : ℕ),
      (natCocycle B (k + d) k : X →L[ℝ] X).comp (P k) =
        (P (k + d)).comp (natCocycle B (k + d) k : X →L[ℝ] X) := by
    intro d
    induction d with
    | zero => intro k; ext x; simp
    | succ d ih =>
      intro k; rw [Nat.add_succ]; ext x
      have h1 := DFunLike.congr_fun (ih k) x
      have h2 := DFunLike.congr_fun (hP (k + d)) (natCocycle B (k + d) k x)
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        natCocycle_add_one_left] at h1 h2 ⊢
      rw [h1, h2]
  rcases le_total n m with hnm | hmn
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
    exact hfwd d n
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
    have hrev := hfwd d m
    ext x
    have hx := DFunLike.congr_fun hrev (natCocycle B m (m + d) x)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      natCocycle_comp_apply, natCocycle_self, ContinuousLinearEquiv.refl_apply] at hx
    exact (congrArg (natCocycle B m (m + d)) hx).symm.trans (by simp)

lemma natCocycle_proj_apply {B : ℕ → (X ≃L[ℝ] X)} {P : ℕ → (X →L[ℝ] X)}
    (hP : ∀ n : ℕ, (B n : X →L[ℝ] X).comp (P n) = (P (n + 1)).comp (B n : X →L[ℝ] X))
    (m n : ℕ) (x : X) :
    natCocycle B m n (P n x) = P m (natCocycle B m n x) :=
  DFunLike.congr_fun (natCocycle_comp_proj hP m n) x

lemma natCocycle_id_sub_proj_apply {B : ℕ → (X ≃L[ℝ] X)} {P : ℕ → (X →L[ℝ] X)}
    (hP : ∀ n : ℕ, (B n : X →L[ℝ] X).comp (P n) = (P (n + 1)).comp (B n : X →L[ℝ] X))
    (m n : ℕ) (x : X) :
    natCocycle B m n ((ContinuousLinearMap.id ℝ X - P n) x) =
      (ContinuousLinearMap.id ℝ X - P m) (natCocycle B m n x) := by
  simp [map_sub, natCocycle_proj_apply hP m n x]

/-- Dyadic positive integer `2^n ∈ ℕ+` for `n : ℕ`. -/
def dyadicPNat (n : ℕ) : ℕ+ := ⟨2 ^ n, Nat.two_pow_pos n⟩

@[simp] lemma coe_dyadicPNat (n : ℕ) : ((dyadicPNat n : ℕ+) : ℕ) = 2 ^ n := by rfl

lemma coe_real_dyadicPNat (n : ℕ) : ((dyadicPNat n : ℕ+) : ℝ) = (2 : ℝ) ^ n := by
  rw [coe_dyadicPNat, Nat.cast_pow, Nat.cast_ofNat]

lemma dyadicPNat_le_iff {m n : ℕ} : dyadicPNat m ≤ dyadicPNat n ↔ m ≤ n := by
  change 2 ^ m ≤ 2 ^ n ↔ m ≤ n
  exact Nat.pow_le_pow_iff_right (by norm_num)

/-- Dyadic block operator `B_n := \cA(2^{n+1}, 2^n)` (`\eqref{BN}`, `main.tex:391-393`). -/
def dyadicBlockOp (A : ℕ+ → (X ≃L[ℝ] X)) (n : ℕ) : X ≃L[ℝ] X :=
  pnatCocycle A (dyadicPNat (n + 1)) (dyadicPNat n)

lemma dyadicBlockOp_def (A : ℕ+ → (X ≃L[ℝ] X)) (n : ℕ) :
    dyadicBlockOp A n = pnatCocycle A (dyadicPNat (n + 1)) (dyadicPNat n) := by rfl

@[simp] lemma dyadicBlockOp_apply (A : ℕ+ → (X ≃L[ℝ] X)) (n : ℕ) (x : X) :
    dyadicBlockOp A n x = pnatCocycle A (dyadicPNat (n + 1)) (dyadicPNat n) x := by rfl

/-- The cocycle generated by `dyadicBlockOp A` is the dyadic sampling `\cA(2^m, 2^n)` of
`pnatCocycle A`. -/
@[simp] theorem natCocycle_dyadicBlockOp (A : ℕ+ → (X ≃L[ℝ] X)) (m n : ℕ) :
    natCocycle (dyadicBlockOp A) m n = pnatCocycle A (dyadicPNat m) (dyadicPNat n) := by
  suffices ∀ d k : ℕ,
      natCocycle (dyadicBlockOp A) (k + d) k =
        pnatCocycle A (dyadicPNat (k + d)) (dyadicPNat k) by
    rcases le_total n m with hnm | hmn
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm; exact this d n
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
      rw [← natCocycle_symm, this d m, pnatCocycle_symm]
  intro d
  induction d with
  | zero => intro k; simp
  | succ d ih =>
    intro k; ext x
    rw [Nat.add_succ, natCocycle_add_one_left, ih k, dyadicBlockOp_apply, pnatCocycle_comp_apply]

/-- Dyadically sampled norm sequence `n ↦ ‖·‖_{2^n}` on `ℕ` (`main.tex:397, 515`). -/
def dyadicNormSeq (S : ℕ+ → ModuleNorm ℝ X) (n : ℕ) : ModuleNorm ℝ X :=
  S (dyadicPNat n)

lemma dyadicNormSeq_def (S : ℕ+ → ModuleNorm ℝ X) (n : ℕ) :
    dyadicNormSeq S n = S (dyadicPNat n) := by rfl

@[simp] lemma dyadicNormSeq_apply (S : ℕ+ → ModuleNorm ℝ X) (n : ℕ) (x : X) :
    dyadicNormSeq S n x = S (dyadicPNat n) x := by rfl

end Cocycles

/-! ### 2. Nonuniform and norm-sequence dichotomies and dichotomy spectra (Definitions 1–6) -/

section Dichotomies

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Nonuniform strong polynomial dichotomy on `ℕ+` with explicit projections `P` and constants
`K > 0`, `0 < lam ≤ a`, `0 ≤ ε` (Definition 1, `main.tex:168-189`). -/
def HasNonunifStrongPolyDichotomyWith (A : ℕ+ → (X ≃L[ℝ] X)) (P : ℕ+ → (X →L[ℝ] X))
    (K a lam ε : ℝ) : Prop :=
  0 < K ∧ 0 < lam ∧ lam ≤ a ∧ 0 ≤ ε ∧
    (∀ n : ℕ+, IsIdempotentElem (P n)) ∧
    (∀ n : ℕ+, (A n : X →L[ℝ] X).comp (P n) = (P (n + 1)).comp (A n : X →L[ℝ] X)) ∧
    (∀ m n : ℕ+, n ≤ m →
      ‖(pnatCocycle A m n : X →L[ℝ] X).comp (P n)‖ ≤
        K * ((m : ℝ) / (n : ℝ)) ^ (-lam) * (n : ℝ) ^ ε ∧
      ‖(pnatCocycle A n m : X →L[ℝ] X).comp (ContinuousLinearMap.id ℝ X - P m)‖ ≤
        K * ((m : ℝ) / (n : ℝ)) ^ (-lam) * (m : ℝ) ^ ε) ∧
    (∀ m n : ℕ+, n ≤ m →
      ‖(pnatCocycle A m n : X →L[ℝ] X)‖ ≤ K * ((m : ℝ) / (n : ℝ)) ^ a * (n : ℝ) ^ ε ∧
      ‖(pnatCocycle A n m : X →L[ℝ] X)‖ ≤ K * ((m : ℝ) / (n : ℝ)) ^ a * (m : ℝ) ^ ε)

lemma hasNonunifStrongPolyDichotomyWith_def (A : ℕ+ → (X ≃L[ℝ] X)) (P : ℕ+ → (X →L[ℝ] X))
    (K a lam ε : ℝ) :
    HasNonunifStrongPolyDichotomyWith A P K a lam ε =
      (0 < K ∧ 0 < lam ∧ lam ≤ a ∧ 0 ≤ ε ∧
        (∀ n : ℕ+, IsIdempotentElem (P n)) ∧
        (∀ n : ℕ+, (A n : X →L[ℝ] X).comp (P n) = (P (n + 1)).comp (A n : X →L[ℝ] X)) ∧
        (∀ m n : ℕ+, n ≤ m →
          ‖(pnatCocycle A m n : X →L[ℝ] X).comp (P n)‖ ≤
            K * ((m : ℝ) / (n : ℝ)) ^ (-lam) * (n : ℝ) ^ ε ∧
          ‖(pnatCocycle A n m : X →L[ℝ] X).comp (ContinuousLinearMap.id ℝ X - P m)‖ ≤
            K * ((m : ℝ) / (n : ℝ)) ^ (-lam) * (m : ℝ) ^ ε) ∧
        (∀ m n : ℕ+, n ≤ m →
          ‖(pnatCocycle A m n : X →L[ℝ] X)‖ ≤ K * ((m : ℝ) / (n : ℝ)) ^ a * (n : ℝ) ^ ε ∧
          ‖(pnatCocycle A n m : X →L[ℝ] X)‖ ≤ K * ((m : ℝ) / (n : ℝ)) ^ a * (m : ℝ) ^ ε)) := by rfl

@[simp] lemma hasNonunifStrongPolyDichotomyWith_iff {A : ℕ+ → (X ≃L[ℝ] X)}
    {P : ℕ+ → (X →L[ℝ] X)} {K a lam ε : ℝ} :
    HasNonunifStrongPolyDichotomyWith A P K a lam ε ↔
      0 < K ∧ 0 < lam ∧ lam ≤ a ∧ 0 ≤ ε ∧
        (∀ n : ℕ+, IsIdempotentElem (P n)) ∧
        (∀ n : ℕ+, (A n : X →L[ℝ] X).comp (P n) = (P (n + 1)).comp (A n : X →L[ℝ] X)) ∧
        (∀ m n : ℕ+, n ≤ m →
          ‖(pnatCocycle A m n : X →L[ℝ] X).comp (P n)‖ ≤
            K * ((m : ℝ) / (n : ℝ)) ^ (-lam) * (n : ℝ) ^ ε ∧
          ‖(pnatCocycle A n m : X →L[ℝ] X).comp (ContinuousLinearMap.id ℝ X - P m)‖ ≤
            K * ((m : ℝ) / (n : ℝ)) ^ (-lam) * (m : ℝ) ^ ε) ∧
        (∀ m n : ℕ+, n ≤ m →
          ‖(pnatCocycle A m n : X →L[ℝ] X)‖ ≤ K * ((m : ℝ) / (n : ℝ)) ^ a * (n : ℝ) ^ ε ∧
          ‖(pnatCocycle A n m : X →L[ℝ] X)‖ ≤ K * ((m : ℝ) / (n : ℝ)) ^ a * (m : ℝ) ^ ε) := by
  rfl

/-- Nonuniform strong polynomial dichotomy on `ℕ+` (Definition 1). -/
def HasNonunifStrongPolyDichotomy (A : ℕ+ → (X ≃L[ℝ] X)) : Prop :=
  ∃ P K a lam ε, HasNonunifStrongPolyDichotomyWith A P K a lam ε

lemma hasNonunifStrongPolyDichotomy_def (A : ℕ+ → (X ≃L[ℝ] X)) :
    HasNonunifStrongPolyDichotomy A =
      ∃ P K a lam ε, HasNonunifStrongPolyDichotomyWith A P K a lam ε := by rfl

@[simp] lemma hasNonunifStrongPolyDichotomy_iff {A : ℕ+ → (X ≃L[ℝ] X)} :
    HasNonunifStrongPolyDichotomy A ↔
      ∃ P K a lam ε, HasNonunifStrongPolyDichotomyWith A P K a lam ε := by rfl

/-- Uniform strong polynomial dichotomy (`ε = 0` case of Definition 1, `main.tex:188`). -/
def HasUnifStrongPolyDichotomy (A : ℕ+ → (X ≃L[ℝ] X)) : Prop :=
  ∃ P K a lam, HasNonunifStrongPolyDichotomyWith A P K a lam 0

lemma hasUnifStrongPolyDichotomy_def (A : ℕ+ → (X ≃L[ℝ] X)) :
    HasUnifStrongPolyDichotomy A =
      ∃ P K a lam, HasNonunifStrongPolyDichotomyWith A P K a lam 0 := by rfl

@[simp] lemma hasUnifStrongPolyDichotomy_iff {A : ℕ+ → (X ≃L[ℝ] X)} :
    HasUnifStrongPolyDichotomy A ↔
      ∃ P K a lam, HasNonunifStrongPolyDichotomyWith A P K a lam 0 := by rfl

/-- Predicate that `J ⊆ ℤ` is one of the three discrete time domains `\Z`, `\Z^+`, or `\Z^-`
(`main.tex:154, 196, 350, 374`). -/
def IsDiscreteTimeAxis (J : Set ℤ) : Prop :=
  J = univ ∨ J = Ici 0 ∨ J = Iic 0

lemma isDiscreteTimeAxis_def (J : Set ℤ) :
    IsDiscreteTimeAxis J = (J = univ ∨ J = Ici 0 ∨ J = Iic 0) := by rfl

@[simp] lemma isDiscreteTimeAxis_iff {J : Set ℤ} :
    IsDiscreteTimeAxis J ↔ J = univ ∨ J = Ici 0 ∨ J = Iic 0 := by rfl

/-- Nonuniform strong exponential dichotomy on `J ⊆ ℤ` with explicit projections `P` and constants
`K > 0`, `0 < lam ≤ a`, `0 ≤ ε` (Definition 2, `main.tex:195-214`). -/
def HasNonunifStrongExpDichotomyOnWith (J : Set ℤ) (A : ℤ → (X ≃L[ℝ] X)) (P : ℤ → (X →L[ℝ] X))
    (K a lam ε : ℝ) : Prop :=
  0 < K ∧ 0 < lam ∧ lam ≤ a ∧ 0 ≤ ε ∧
    (∀ n ∈ J, IsIdempotentElem (P n)) ∧
    (∀ n ∈ J, n + 1 ∈ J → (A n : X →L[ℝ] X).comp (P n) = (P (n + 1)).comp (A n : X →L[ℝ] X)) ∧
    (∀ m ∈ J, ∀ n ∈ J, n ≤ m →
      ‖(intCocycle A m n : X →L[ℝ] X).comp (P n)‖ ≤
        K * Real.exp (-lam * (m - n) + ε * |(n : ℝ)|) ∧
      ‖(intCocycle A n m : X →L[ℝ] X).comp (ContinuousLinearMap.id ℝ X - P m)‖ ≤
        K * Real.exp (-lam * (m - n) + ε * |(m : ℝ)|)) ∧
    (∀ m ∈ J, ∀ n ∈ J, n ≤ m →
      ‖(intCocycle A m n : X →L[ℝ] X)‖ ≤ K * Real.exp (a * (m - n) + ε * |(n : ℝ)|) ∧
      ‖(intCocycle A n m : X →L[ℝ] X)‖ ≤ K * Real.exp (a * (m - n) + ε * |(m : ℝ)|))

lemma hasNonunifStrongExpDichotomyOnWith_def (J : Set ℤ) (A : ℤ → (X ≃L[ℝ] X))
    (P : ℤ → (X →L[ℝ] X)) (K a lam ε : ℝ) :
    HasNonunifStrongExpDichotomyOnWith J A P K a lam ε =
      (0 < K ∧ 0 < lam ∧ lam ≤ a ∧ 0 ≤ ε ∧
        (∀ n ∈ J, IsIdempotentElem (P n)) ∧
        (∀ n ∈ J, n + 1 ∈ J →
          (A n : X →L[ℝ] X).comp (P n) = (P (n + 1)).comp (A n : X →L[ℝ] X)) ∧
        (∀ m ∈ J, ∀ n ∈ J, n ≤ m →
          ‖(intCocycle A m n : X →L[ℝ] X).comp (P n)‖ ≤
            K * Real.exp (-lam * (m - n) + ε * |(n : ℝ)|) ∧
          ‖(intCocycle A n m : X →L[ℝ] X).comp (ContinuousLinearMap.id ℝ X - P m)‖ ≤
            K * Real.exp (-lam * (m - n) + ε * |(m : ℝ)|)) ∧
        (∀ m ∈ J, ∀ n ∈ J, n ≤ m →
          ‖(intCocycle A m n : X →L[ℝ] X)‖ ≤ K * Real.exp (a * (m - n) + ε * |(n : ℝ)|) ∧
          ‖(intCocycle A n m : X →L[ℝ] X)‖ ≤ K * Real.exp (a * (m - n) + ε * |(m : ℝ)|))) := by
  rfl

@[simp] lemma hasNonunifStrongExpDichotomyOnWith_iff {J : Set ℤ} {A : ℤ → (X ≃L[ℝ] X)}
    {P : ℤ → (X →L[ℝ] X)} {K a lam ε : ℝ} :
    HasNonunifStrongExpDichotomyOnWith J A P K a lam ε ↔
      0 < K ∧ 0 < lam ∧ lam ≤ a ∧ 0 ≤ ε ∧
        (∀ n ∈ J, IsIdempotentElem (P n)) ∧
        (∀ n ∈ J, n + 1 ∈ J →
          (A n : X →L[ℝ] X).comp (P n) = (P (n + 1)).comp (A n : X →L[ℝ] X)) ∧
        (∀ m ∈ J, ∀ n ∈ J, n ≤ m →
          ‖(intCocycle A m n : X →L[ℝ] X).comp (P n)‖ ≤
            K * Real.exp (-lam * (m - n) + ε * |(n : ℝ)|) ∧
          ‖(intCocycle A n m : X →L[ℝ] X).comp (ContinuousLinearMap.id ℝ X - P m)‖ ≤
            K * Real.exp (-lam * (m - n) + ε * |(m : ℝ)|)) ∧
        (∀ m ∈ J, ∀ n ∈ J, n ≤ m →
          ‖(intCocycle A m n : X →L[ℝ] X)‖ ≤ K * Real.exp (a * (m - n) + ε * |(n : ℝ)|) ∧
          ‖(intCocycle A n m : X →L[ℝ] X)‖ ≤ K * Real.exp (a * (m - n) + ε * |(m : ℝ)|)) := by
  rfl

/-- Nonuniform strong exponential dichotomy on `J ⊆ ℤ` (Definition 2, `main.tex:195-214`). -/
def HasNonunifStrongExpDichotomyOn (J : Set ℤ) (A : ℤ → (X ≃L[ℝ] X)) : Prop :=
  ∃ P K a lam ε, HasNonunifStrongExpDichotomyOnWith J A P K a lam ε

lemma hasNonunifStrongExpDichotomyOn_def (J : Set ℤ) (A : ℤ → (X ≃L[ℝ] X)) :
    HasNonunifStrongExpDichotomyOn J A =
      ∃ P K a lam ε, HasNonunifStrongExpDichotomyOnWith J A P K a lam ε := by rfl

@[simp] lemma hasNonunifStrongExpDichotomyOn_iff {J : Set ℤ} {A : ℤ → (X ≃L[ℝ] X)} :
    HasNonunifStrongExpDichotomyOn J A ↔
      ∃ P K a lam ε, HasNonunifStrongExpDichotomyOnWith J A P K a lam ε := by rfl

/-- Uniform strong exponential dichotomy on `J ⊆ ℤ` (`ε = 0`, `main.tex:213`). -/
def HasUnifStrongExpDichotomyOn (J : Set ℤ) (A : ℤ → (X ≃L[ℝ] X)) : Prop :=
  ∃ P K a lam, HasNonunifStrongExpDichotomyOnWith J A P K a lam 0

lemma hasUnifStrongExpDichotomyOn_def (J : Set ℤ) (A : ℤ → (X ≃L[ℝ] X)) :
    HasUnifStrongExpDichotomyOn J A =
      ∃ P K a lam, HasNonunifStrongExpDichotomyOnWith J A P K a lam 0 := by rfl

@[simp] lemma hasUnifStrongExpDichotomyOn_iff {J : Set ℤ} {A : ℤ → (X ≃L[ℝ] X)} :
    HasUnifStrongExpDichotomyOn J A ↔
      ∃ P K a lam, HasNonunifStrongExpDichotomyOnWith J A P K a lam 0 := by rfl

/-- Bounded polynomial growth on `ℕ+` with respect to a norm sequence `S` and constants `K, a > 0`
(`\eqref{bg1sn}`, `main.tex:236-238`). -/
def HasPNatPolyGrowthWith (S : ℕ+ → ModuleNorm ℝ X) (A : ℕ+ → (X ≃L[ℝ] X)) (K a : ℝ) : Prop :=
  0 < K ∧ 0 < a ∧ ∀ m n : ℕ+, n ≤ m →
    (∀ x : X, S m (pnatCocycle A m n x) ≤ K * ((m : ℝ) / (n : ℝ)) ^ a * S n x) ∧
    (∀ x : X, S n (pnatCocycle A n m x) ≤ K * ((m : ℝ) / (n : ℝ)) ^ a * S m x)

lemma hasPNatPolyGrowthWith_def (S : ℕ+ → ModuleNorm ℝ X) (A : ℕ+ → (X ≃L[ℝ] X)) (K a : ℝ) :
    HasPNatPolyGrowthWith S A K a = (0 < K ∧ 0 < a ∧ ∀ m n : ℕ+, n ≤ m →
      (∀ x : X, S m (pnatCocycle A m n x) ≤ K * ((m : ℝ) / (n : ℝ)) ^ a * S n x) ∧
      (∀ x : X, S n (pnatCocycle A n m x) ≤ K * ((m : ℝ) / (n : ℝ)) ^ a * S m x)) := by rfl

@[simp] lemma hasPNatPolyGrowthWith_iff {S : ℕ+ → ModuleNorm ℝ X} {A : ℕ+ → (X ≃L[ℝ] X)}
    {K a : ℝ} :
    HasPNatPolyGrowthWith S A K a ↔ 0 < K ∧ 0 < a ∧ ∀ m n : ℕ+, n ≤ m →
      (∀ x : X, S m (pnatCocycle A m n x) ≤ K * ((m : ℝ) / (n : ℝ)) ^ a * S n x) ∧
      (∀ x : X, S n (pnatCocycle A n m x) ≤ K * ((m : ℝ) / (n : ℝ)) ^ a * S m x) := by rfl

/-- Existential bounded polynomial growth on `ℕ+` with respect to `S` (`\eqref{bg1sn}`). -/
def HasPNatPolyGrowth (S : ℕ+ → ModuleNorm ℝ X) (A : ℕ+ → (X ≃L[ℝ] X)) : Prop :=
  ∃ K a : ℝ, HasPNatPolyGrowthWith S A K a

lemma hasPNatPolyGrowth_def (S : ℕ+ → ModuleNorm ℝ X) (A : ℕ+ → (X ≃L[ℝ] X)) :
    HasPNatPolyGrowth S A = ∃ K a : ℝ, HasPNatPolyGrowthWith S A K a := by rfl

@[simp] lemma hasPNatPolyGrowth_iff {S : ℕ+ → ModuleNorm ℝ X} {A : ℕ+ → (X ≃L[ℝ] X)} :
    HasPNatPolyGrowth S A ↔ ∃ K a : ℝ, HasPNatPolyGrowthWith S A K a := by rfl

/-- Strong polynomial dichotomy on `ℕ+` with respect to a norm sequence `S`, projections `P`, and
constants `K > 0`, `0 < lam ≤ a` (Definition 3, `main.tex:220-241`). -/
def HasStrongPolyDichotomyWith (S : ℕ+ → ModuleNorm ℝ X) (A : ℕ+ → (X ≃L[ℝ] X))
    (P : ℕ+ → (X →L[ℝ] X)) (K a lam : ℝ) : Prop :=
  0 < K ∧ 0 < lam ∧ lam ≤ a ∧
    (∀ n : ℕ+, IsIdempotentElem (P n)) ∧
    (∀ n : ℕ+, (A n : X →L[ℝ] X).comp (P n) = (P (n + 1)).comp (A n : X →L[ℝ] X)) ∧
    (∀ m n : ℕ+, n ≤ m →
      (∀ x : X, S m (pnatCocycle A m n (P n x)) ≤ K * ((m : ℝ) / (n : ℝ)) ^ (-lam) * S n x) ∧
      (∀ x : X, S n (pnatCocycle A n m ((ContinuousLinearMap.id ℝ X - P m) x)) ≤
        K * ((m : ℝ) / (n : ℝ)) ^ (-lam) * S m x)) ∧
    (∀ m n : ℕ+, n ≤ m →
      (∀ x : X, S m (pnatCocycle A m n x) ≤ K * ((m : ℝ) / (n : ℝ)) ^ a * S n x) ∧
      (∀ x : X, S n (pnatCocycle A n m x) ≤ K * ((m : ℝ) / (n : ℝ)) ^ a * S m x))

lemma hasStrongPolyDichotomyWith_def (S : ℕ+ → ModuleNorm ℝ X) (A : ℕ+ → (X ≃L[ℝ] X))
    (P : ℕ+ → (X →L[ℝ] X)) (K a lam : ℝ) :
    HasStrongPolyDichotomyWith S A P K a lam =
      (0 < K ∧ 0 < lam ∧ lam ≤ a ∧
        (∀ n : ℕ+, IsIdempotentElem (P n)) ∧
        (∀ n : ℕ+, (A n : X →L[ℝ] X).comp (P n) = (P (n + 1)).comp (A n : X →L[ℝ] X)) ∧
        (∀ m n : ℕ+, n ≤ m →
          (∀ x : X, S m (pnatCocycle A m n (P n x)) ≤
            K * ((m : ℝ) / (n : ℝ)) ^ (-lam) * S n x) ∧
          (∀ x : X, S n (pnatCocycle A n m ((ContinuousLinearMap.id ℝ X - P m) x)) ≤
            K * ((m : ℝ) / (n : ℝ)) ^ (-lam) * S m x)) ∧
        (∀ m n : ℕ+, n ≤ m →
          (∀ x : X, S m (pnatCocycle A m n x) ≤ K * ((m : ℝ) / (n : ℝ)) ^ a * S n x) ∧
          (∀ x : X, S n (pnatCocycle A n m x) ≤ K * ((m : ℝ) / (n : ℝ)) ^ a * S m x))) := by rfl

@[simp] lemma hasStrongPolyDichotomyWith_iff {S : ℕ+ → ModuleNorm ℝ X} {A : ℕ+ → (X ≃L[ℝ] X)}
    {P : ℕ+ → (X →L[ℝ] X)} {K a lam : ℝ} :
    HasStrongPolyDichotomyWith S A P K a lam ↔
      0 < K ∧ 0 < lam ∧ lam ≤ a ∧
        (∀ n : ℕ+, IsIdempotentElem (P n)) ∧
        (∀ n : ℕ+, (A n : X →L[ℝ] X).comp (P n) = (P (n + 1)).comp (A n : X →L[ℝ] X)) ∧
        (∀ m n : ℕ+, n ≤ m →
          (∀ x : X, S m (pnatCocycle A m n (P n x)) ≤
            K * ((m : ℝ) / (n : ℝ)) ^ (-lam) * S n x) ∧
          (∀ x : X, S n (pnatCocycle A n m ((ContinuousLinearMap.id ℝ X - P m) x)) ≤
            K * ((m : ℝ) / (n : ℝ)) ^ (-lam) * S m x)) ∧
        (∀ m n : ℕ+, n ≤ m →
          (∀ x : X, S m (pnatCocycle A m n x) ≤ K * ((m : ℝ) / (n : ℝ)) ^ a * S n x) ∧
          (∀ x : X, S n (pnatCocycle A n m x) ≤ K * ((m : ℝ) / (n : ℝ)) ^ a * S m x)) := by rfl

/-- Strong polynomial dichotomy on `ℕ+` with respect to a norm sequence `S`
(Definition 3). -/
def HasStrongPolyDichotomy (S : ℕ+ → ModuleNorm ℝ X) (A : ℕ+ → (X ≃L[ℝ] X)) : Prop :=
  ∃ P K a lam, HasStrongPolyDichotomyWith S A P K a lam

lemma hasStrongPolyDichotomy_def (S : ℕ+ → ModuleNorm ℝ X) (A : ℕ+ → (X ≃L[ℝ] X)) :
    HasStrongPolyDichotomy S A = ∃ P K a lam, HasStrongPolyDichotomyWith S A P K a lam := by rfl

@[simp] lemma hasStrongPolyDichotomy_iff {S : ℕ+ → ModuleNorm ℝ X} {A : ℕ+ → (X ≃L[ℝ] X)} :
    HasStrongPolyDichotomy S A ↔ ∃ P K a lam, HasStrongPolyDichotomyWith S A P K a lam := by rfl

lemma HasStrongPolyDichotomy.hasPNatPolyGrowth {S : ℕ+ → ModuleNorm ℝ X} {A : ℕ+ → (X ≃L[ℝ] X)}
    (h : HasStrongPolyDichotomy S A) : HasPNatPolyGrowth S A := by
  obtain ⟨_, K, a, lam, hK, hlam, hle, _, _, _, hbg⟩ := h
  exact ⟨K, a, hK, hlam.trans_le hle, hbg⟩

/-- Strong exponential dichotomy on `J ⊆ ℤ` with respect to a norm sequence `S`, projections `P`,
and constants `K > 0`, `0 < lam ≤ a` (Definition 4, `main.tex:349-371`). -/
def HasStrongExpDichotomyOnWith (J : Set ℤ) (S : ℤ → ModuleNorm ℝ X) (A : ℤ → (X ≃L[ℝ] X))
    (P : ℤ → (X →L[ℝ] X)) (K a lam : ℝ) : Prop :=
  0 < K ∧ 0 < lam ∧ lam ≤ a ∧
    (∀ n ∈ J, IsIdempotentElem (P n)) ∧
    (∀ n ∈ J, n + 1 ∈ J → (A n : X →L[ℝ] X).comp (P n) = (P (n + 1)).comp (A n : X →L[ℝ] X)) ∧
    (∀ m ∈ J, ∀ n ∈ J, n ≤ m →
      (∀ x : X, S m (intCocycle A m n (P n x)) ≤ K * Real.exp (-lam * (m - n)) * S n x) ∧
      (∀ x : X, S n (intCocycle A n m ((ContinuousLinearMap.id ℝ X - P m) x)) ≤
        K * Real.exp (-lam * (m - n)) * S m x)) ∧
    (∀ m ∈ J, ∀ n ∈ J, n ≤ m →
      (∀ x : X, S m (intCocycle A m n x) ≤ K * Real.exp (a * (m - n)) * S n x) ∧
      (∀ x : X, S n (intCocycle A n m x) ≤ K * Real.exp (a * (m - n)) * S m x))

lemma hasStrongExpDichotomyOnWith_def (J : Set ℤ) (S : ℤ → ModuleNorm ℝ X) (A : ℤ → (X ≃L[ℝ] X))
    (P : ℤ → (X →L[ℝ] X)) (K a lam : ℝ) :
    HasStrongExpDichotomyOnWith J S A P K a lam =
      (0 < K ∧ 0 < lam ∧ lam ≤ a ∧
        (∀ n ∈ J, IsIdempotentElem (P n)) ∧
        (∀ n ∈ J, n + 1 ∈ J →
          (A n : X →L[ℝ] X).comp (P n) = (P (n + 1)).comp (A n : X →L[ℝ] X)) ∧
        (∀ m ∈ J, ∀ n ∈ J, n ≤ m →
          (∀ x : X, S m (intCocycle A m n (P n x)) ≤ K * Real.exp (-lam * (m - n)) * S n x) ∧
          (∀ x : X, S n (intCocycle A n m ((ContinuousLinearMap.id ℝ X - P m) x)) ≤
            K * Real.exp (-lam * (m - n)) * S m x)) ∧
        (∀ m ∈ J, ∀ n ∈ J, n ≤ m →
          (∀ x : X, S m (intCocycle A m n x) ≤ K * Real.exp (a * (m - n)) * S n x) ∧
          (∀ x : X, S n (intCocycle A n m x) ≤ K * Real.exp (a * (m - n)) * S m x))) := by rfl

@[simp] lemma hasStrongExpDichotomyOnWith_iff {J : Set ℤ} {S : ℤ → ModuleNorm ℝ X}
    {A : ℤ → (X ≃L[ℝ] X)} {P : ℤ → (X →L[ℝ] X)} {K a lam : ℝ} :
    HasStrongExpDichotomyOnWith J S A P K a lam ↔
      0 < K ∧ 0 < lam ∧ lam ≤ a ∧
        (∀ n ∈ J, IsIdempotentElem (P n)) ∧
        (∀ n ∈ J, n + 1 ∈ J →
          (A n : X →L[ℝ] X).comp (P n) = (P (n + 1)).comp (A n : X →L[ℝ] X)) ∧
        (∀ m ∈ J, ∀ n ∈ J, n ≤ m →
          (∀ x : X, S m (intCocycle A m n (P n x)) ≤ K * Real.exp (-lam * (m - n)) * S n x) ∧
          (∀ x : X, S n (intCocycle A n m ((ContinuousLinearMap.id ℝ X - P m) x)) ≤
            K * Real.exp (-lam * (m - n)) * S m x)) ∧
        (∀ m ∈ J, ∀ n ∈ J, n ≤ m →
          (∀ x : X, S m (intCocycle A m n x) ≤ K * Real.exp (a * (m - n)) * S n x) ∧
          (∀ x : X, S n (intCocycle A n m x) ≤ K * Real.exp (a * (m - n)) * S m x)) := by rfl

/-- Strong exponential dichotomy on `J ⊆ ℤ` with respect to `S`
(Definition 4). -/
def HasStrongExpDichotomyOn (J : Set ℤ) (S : ℤ → ModuleNorm ℝ X) (A : ℤ → (X ≃L[ℝ] X)) : Prop :=
  ∃ P K a lam, HasStrongExpDichotomyOnWith J S A P K a lam

lemma hasStrongExpDichotomyOn_def (J : Set ℤ) (S : ℤ → ModuleNorm ℝ X) (A : ℤ → (X ≃L[ℝ] X)) :
    HasStrongExpDichotomyOn J S A =
      ∃ P K a lam, HasStrongExpDichotomyOnWith J S A P K a lam := by rfl

@[simp] lemma hasStrongExpDichotomyOn_iff {J : Set ℤ} {S : ℤ → ModuleNorm ℝ X}
    {A : ℤ → (X ≃L[ℝ] X)} :
    HasStrongExpDichotomyOn J S A ↔
      ∃ P K a lam, HasStrongExpDichotomyOnWith J S A P K a lam := by rfl

/-- On `J = univ` (`\Z`), `HasStrongExpDichotomyOn univ` coincides with
`Dynamics.HasSeqStrongExpDichotomy`. -/
theorem hasStrongExpDichotomyOn_univ_iff {S : ℤ → ModuleNorm ℝ X}
    {A : ℤ → (X ≃L[ℝ] X)} :
    HasStrongExpDichotomyOn univ S A ↔ HasSeqStrongExpDichotomy S A := by
  simp [hasStrongExpDichotomyOn_iff, hasStrongExpDichotomyOnWith_iff,
    hasSeqStrongExpDichotomy_iff, hasSeqStrongExpDichotomyWith_iff]

/-- Bounded exponential growth on `ℕ` (`\Z^+`) with respect to `S : ℕ → ModuleNorm ℝ X`
(`\eqref{bg1sne}`, `main.tex:366-368`). -/
def HasNatExpGrowthWith (S : ℕ → ModuleNorm ℝ X) (B : ℕ → (X ≃L[ℝ] X)) (K a : ℝ) : Prop :=
  0 < K ∧ 0 < a ∧ ∀ m n : ℕ, n ≤ m →
    (∀ x : X, S m (natCocycle B m n x) ≤ K * Real.exp (a * ((m : ℝ) - (n : ℝ))) * S n x) ∧
    (∀ x : X, S n (natCocycle B n m x) ≤ K * Real.exp (a * ((m : ℝ) - (n : ℝ))) * S m x)

lemma hasNatExpGrowthWith_def (S : ℕ → ModuleNorm ℝ X) (B : ℕ → (X ≃L[ℝ] X)) (K a : ℝ) :
    HasNatExpGrowthWith S B K a = (0 < K ∧ 0 < a ∧ ∀ m n : ℕ, n ≤ m →
      (∀ x : X, S m (natCocycle B m n x) ≤ K * Real.exp (a * ((m : ℝ) - (n : ℝ))) * S n x) ∧
      (∀ x : X, S n (natCocycle B n m x) ≤ K * Real.exp (a * ((m : ℝ) - (n : ℝ))) * S m x)) := by
  rfl

@[simp] lemma hasNatExpGrowthWith_iff {S : ℕ → ModuleNorm ℝ X} {B : ℕ → (X ≃L[ℝ] X)} {K a : ℝ} :
    HasNatExpGrowthWith S B K a ↔ 0 < K ∧ 0 < a ∧ ∀ m n : ℕ, n ≤ m →
      (∀ x : X, S m (natCocycle B m n x) ≤ K * Real.exp (a * ((m : ℝ) - (n : ℝ))) * S n x) ∧
      (∀ x : X, S n (natCocycle B n m x) ≤ K * Real.exp (a * ((m : ℝ) - (n : ℝ))) * S m x) := by
  rfl

/-- Existential bounded exponential growth on `ℕ` (`\Z^+`) with respect to `S`. -/
def HasNatExpGrowth (S : ℕ → ModuleNorm ℝ X) (B : ℕ → (X ≃L[ℝ] X)) : Prop :=
  ∃ K a : ℝ, HasNatExpGrowthWith S B K a

lemma hasNatExpGrowth_def (S : ℕ → ModuleNorm ℝ X) (B : ℕ → (X ≃L[ℝ] X)) :
    HasNatExpGrowth S B = ∃ K a : ℝ, HasNatExpGrowthWith S B K a := by rfl

@[simp] lemma hasNatExpGrowth_iff {S : ℕ → ModuleNorm ℝ X} {B : ℕ → (X ≃L[ℝ] X)} :
    HasNatExpGrowth S B ↔ ∃ K a : ℝ, HasNatExpGrowthWith S B K a := by rfl

/-- Strong exponential dichotomy on `ℕ` (`\Z^+`) with respect to `S : ℕ → ModuleNorm ℝ X`,
projections `P`, and constants `K > 0`, `0 < lam ≤ a` (`\label{1753}` for `J = \Z^+`). -/
def HasNatStrongExpDichotomyWith (S : ℕ → ModuleNorm ℝ X) (B : ℕ → (X ≃L[ℝ] X))
    (P : ℕ → (X →L[ℝ] X)) (K a lam : ℝ) : Prop :=
  0 < K ∧ 0 < lam ∧ lam ≤ a ∧
    (∀ n : ℕ, IsIdempotentElem (P n)) ∧
    (∀ n : ℕ, (B n : X →L[ℝ] X).comp (P n) = (P (n + 1)).comp (B n : X →L[ℝ] X)) ∧
    (∀ m n : ℕ, n ≤ m →
      (∀ x : X, S m (natCocycle B m n (P n x)) ≤
        K * Real.exp (-lam * ((m : ℝ) - (n : ℝ))) * S n x) ∧
      (∀ x : X, S n (natCocycle B n m ((ContinuousLinearMap.id ℝ X - P m) x)) ≤
        K * Real.exp (-lam * ((m : ℝ) - (n : ℝ))) * S m x)) ∧
    (∀ m n : ℕ, n ≤ m →
      (∀ x : X, S m (natCocycle B m n x) ≤ K * Real.exp (a * ((m : ℝ) - (n : ℝ))) * S n x) ∧
      (∀ x : X, S n (natCocycle B n m x) ≤ K * Real.exp (a * ((m : ℝ) - (n : ℝ))) * S m x))

lemma hasNatStrongExpDichotomyWith_def (S : ℕ → ModuleNorm ℝ X) (B : ℕ → (X ≃L[ℝ] X))
    (P : ℕ → (X →L[ℝ] X)) (K a lam : ℝ) :
    HasNatStrongExpDichotomyWith S B P K a lam =
      (0 < K ∧ 0 < lam ∧ lam ≤ a ∧
        (∀ n : ℕ, IsIdempotentElem (P n)) ∧
        (∀ n : ℕ, (B n : X →L[ℝ] X).comp (P n) = (P (n + 1)).comp (B n : X →L[ℝ] X)) ∧
        (∀ m n : ℕ, n ≤ m →
          (∀ x : X, S m (natCocycle B m n (P n x)) ≤
            K * Real.exp (-lam * ((m : ℝ) - (n : ℝ))) * S n x) ∧
          (∀ x : X, S n (natCocycle B n m ((ContinuousLinearMap.id ℝ X - P m) x)) ≤
            K * Real.exp (-lam * ((m : ℝ) - (n : ℝ))) * S m x)) ∧
        (∀ m n : ℕ, n ≤ m →
          (∀ x : X, S m (natCocycle B m n x) ≤
            K * Real.exp (a * ((m : ℝ) - (n : ℝ))) * S n x) ∧
          (∀ x : X, S n (natCocycle B n m x) ≤
            K * Real.exp (a * ((m : ℝ) - (n : ℝ))) * S m x))) := by
  rfl

@[simp] lemma hasNatStrongExpDichotomyWith_iff {S : ℕ → ModuleNorm ℝ X} {B : ℕ → (X ≃L[ℝ] X)}
    {P : ℕ → (X →L[ℝ] X)} {K a lam : ℝ} :
    HasNatStrongExpDichotomyWith S B P K a lam ↔
      0 < K ∧ 0 < lam ∧ lam ≤ a ∧
        (∀ n : ℕ, IsIdempotentElem (P n)) ∧
        (∀ n : ℕ, (B n : X →L[ℝ] X).comp (P n) = (P (n + 1)).comp (B n : X →L[ℝ] X)) ∧
        (∀ m n : ℕ, n ≤ m →
          (∀ x : X, S m (natCocycle B m n (P n x)) ≤
            K * Real.exp (-lam * ((m : ℝ) - (n : ℝ))) * S n x) ∧
          (∀ x : X, S n (natCocycle B n m ((ContinuousLinearMap.id ℝ X - P m) x)) ≤
            K * Real.exp (-lam * ((m : ℝ) - (n : ℝ))) * S m x)) ∧
        (∀ m n : ℕ, n ≤ m →
          (∀ x : X, S m (natCocycle B m n x) ≤
            K * Real.exp (a * ((m : ℝ) - (n : ℝ))) * S n x) ∧
          (∀ x : X, S n (natCocycle B n m x) ≤
            K * Real.exp (a * ((m : ℝ) - (n : ℝ))) * S m x)) := by
  rfl

/-- Strong exponential dichotomy on `ℕ` (`\Z^+`) with respect to `S`. -/
def HasNatStrongExpDichotomy (S : ℕ → ModuleNorm ℝ X) (B : ℕ → (X ≃L[ℝ] X)) : Prop :=
  ∃ P K a lam, HasNatStrongExpDichotomyWith S B P K a lam

lemma hasNatStrongExpDichotomy_def (S : ℕ → ModuleNorm ℝ X) (B : ℕ → (X ≃L[ℝ] X)) :
    HasNatStrongExpDichotomy S B = ∃ P K a lam, HasNatStrongExpDichotomyWith S B P K a lam := by rfl

@[simp] lemma hasNatStrongExpDichotomy_iff {S : ℕ → ModuleNorm ℝ X} {B : ℕ → (X ≃L[ℝ] X)} :
    HasNatStrongExpDichotomy S B ↔ ∃ P K a lam, HasNatStrongExpDichotomyWith S B P K a lam := by
  rfl

lemma HasNatStrongExpDichotomy.hasNatExpGrowth {S : ℕ → ModuleNorm ℝ X} {B : ℕ → (X ≃L[ℝ] X)}
    (h : HasNatStrongExpDichotomy S B) : HasNatExpGrowth S B := by
  obtain ⟨_, K, a, lam, hK, hlam, hle, _, _, _, hbg⟩ := h
  exact ⟨K, a, hK, hlam.trans_le hle, hbg⟩

/-- Polynomial dichotomy spectrum `Σ_{PD, A, S} ⊆ ℝ` (Definition 5,
`main.tex:488-491`): real parameters `τ` for which `(((n + 1) / n)^{-τ} A_n)_{n ∈ ℕ+}` fails to
admit a strong polynomial dichotomy with respect to `S`. -/
def polyDichotomySpectrum (S : ℕ+ → ModuleNorm ℝ X) (A : ℕ+ → (X ≃L[ℝ] X)) : Set ℝ :=
  {τ : ℝ | ¬ HasStrongPolyDichotomy S (polyRescaleSeq τ A)}

lemma polyDichotomySpectrum_def (S : ℕ+ → ModuleNorm ℝ X) (A : ℕ+ → (X ≃L[ℝ] X)) :
    polyDichotomySpectrum S A = {τ : ℝ | ¬ HasStrongPolyDichotomy S (polyRescaleSeq τ A)} := by rfl

@[simp] lemma mem_polyDichotomySpectrum_iff {S : ℕ+ → ModuleNorm ℝ X} {A : ℕ+ → (X ≃L[ℝ] X)}
    {τ : ℝ} :
    τ ∈ polyDichotomySpectrum S A ↔ ¬ HasStrongPolyDichotomy S (polyRescaleSeq τ A) := by rfl

lemma zero_notMem_polyDichotomySpectrum {S : ℕ+ → ModuleNorm ℝ X} {A : ℕ+ → (X ≃L[ℝ] X)}
    (h : HasStrongPolyDichotomy S A) : (0 : ℝ) ∉ polyDichotomySpectrum S A := by
  simpa [mem_polyDichotomySpectrum_iff] using h

/-- One-sided exponential dichotomy spectrum `Σ_{ED, B, S} ⊆ (0, ∞)` on `ℕ` (`\Z^+`)
(Definition 6, `main.tex:493-496`). -/
def natExpDichotomySpectrum (S : ℕ → ModuleNorm ℝ X) (B : ℕ → (X ≃L[ℝ] X)) : Set ℝ :=
  {τ : ℝ | ∃ hτ : 0 < τ,
    ¬ HasNatStrongExpDichotomy S (fun n ↦ scaleCLE τ⁻¹ (inv_ne_zero hτ.ne') (B n))}

lemma natExpDichotomySpectrum_def (S : ℕ → ModuleNorm ℝ X) (B : ℕ → (X ≃L[ℝ] X)) :
    natExpDichotomySpectrum S B = {τ : ℝ | ∃ hτ : 0 < τ,
      ¬ HasNatStrongExpDichotomy S (fun n ↦ scaleCLE τ⁻¹ (inv_ne_zero hτ.ne') (B n))} := by rfl

@[simp] lemma mem_natExpDichotomySpectrum_iff {S : ℕ → ModuleNorm ℝ X} {B : ℕ → (X ≃L[ℝ] X)}
    {τ : ℝ} :
    τ ∈ natExpDichotomySpectrum S B ↔
      ∃ hτ : 0 < τ,
        ¬ HasNatStrongExpDichotomy S (fun n ↦ scaleCLE τ⁻¹ (inv_ne_zero hτ.ne') (B n)) := by
  rfl

lemma pos_of_mem_natExpDichotomySpectrum {S : ℕ → ModuleNorm ℝ X} {B : ℕ → (X ≃L[ℝ] X)} {τ : ℝ}
    (hτ : τ ∈ natExpDichotomySpectrum S B) : 0 < τ := hτ.1

lemma one_notMem_natExpDichotomySpectrum {S : ℕ → ModuleNorm ℝ X} {B : ℕ → (X ≃L[ℝ] X)}
    (h : HasNatStrongExpDichotomy S B) : (1 : ℝ) ∉ natExpDichotomySpectrum S B := by
  rintro ⟨h1, hnot⟩
  refine hnot ?_
  have hfun : (fun n ↦ scaleCLE (1 : ℝ)⁻¹ (inv_ne_zero h1.ne') (B n)) = B := by
    funext n; ext x; simp
  rwa [hfun]

end Dichotomies

end Papers.arxiv_2210_04804
