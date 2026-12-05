/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Calin Iuliu Lazaroiu, "On the slow roll
   expansion of one-field cosmological models", arXiv:2211.10610 (v1),
   https://arxiv.org/abs/2211.10610, DOI: https://doi.org/10.1016/j.nuclphysb.2024.116466.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.EvenSmoothFactorization
public import PaperLib.Analysis.Calculus.HadamardIdeal.Basic
public import PaperLib.Analysis.Calculus.HadamardIdeal.Factorization
public import PaperLib.Analysis.Calculus.TaylorJet.Basic
public import Mathlib.Order.Filter.Germ.Basic
public import Mathlib.RingTheory.LocalRing.Basic
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs
public import Mathlib.RingTheory.Noetherian.Defs
public import Mathlib.RingTheory.PowerSeries.Basic
public import Papers.arxiv_2211_10610.ModelDefs
public import Papers.arxiv_2211_10610.PolyAlgebra
public import TauCeti.Order.Filter.Germ

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Smooth Germs, Taylor Jet Algebras, and One-Dimensional Borel Realization

This file formalizes Appendix A (`app:jets`) and the jet-space preparations of Section 4.2 of
Calin Iuliu Lazaroiu, *On the slow roll expansion of one-field cosmological models*
(`arXiv:2211.10610v1`).

## Main declarations

* `smoothGerm`, `ofContDiffAt`, `germIteratedDeriv`, `evalAlgHom`, `germCoord`,
  `germMaximalIdeal`, `instIsLocalRingSmoothGerm`, `germMaximalIdeal_eq_span`,
  `mem_germMaximalIdeal_pow_succ_iff`, `germFlatIdeal`, `mem_germFlatIdeal_iff`,
  `germFlatIdeal_ne_bot`, `not_isNoetherianRing_smoothGerm`: the non-Noetherian local
  `ℝ`-algebra `C^∞_x` of smooth germs at `x ∈ ℝ`, its maximal ideal `m_x = (e_x)`, its powers
  `m_x^{n+1}`, and its flat ideal `m_x^∞`.
* `infJetAlgHom`, `smoothGermQuotEquivInfJet`, `finJetAlgHom`, `smoothGermQuotEquivFinJet`,
  `powerSeriesTruncHom`, `powerSeriesQuotEquivTruncatedPolynomial`: the infinite-order and
  finite-order jet prolongation homomorphisms `C^∞_x → PowerSeries ℝ` and
  `C^∞_x → TruncatedPolynomial ℝ n` and the induced quotient algebra isomorphisms
  `C^∞_x / m_x^{ν+1} ≃ J_x^ν`.
* `reducedInfJet`, `reducedFinJet`, `truncJet_reducedInfJet`, `posJetFinCone`, `posJetInfCone`,
  `infJetToReducedEquiv`, `finJetToReducedEquiv`: reduced infinite and finite jets `j_x^ν(f)`,
  positive jet cones `ℝ_0^{n+1}` and `ℝ_0^ℕ`, and linear isomorphisms `J_x^ν ≃ ℝ^ν`.
* `exists_contDiff_reducedInfJet_eq`, `exists_smoothPosPotential_reducedInfJet_eq`,
  `exists_smoothPosPotential_reducedFinJet_eq`: 1D Borel realization and positive-cone Borel
  realization in `SmoothPosPotential`.

## Source correspondence

* `single.tex` (`sec:deformed` preparations, lines 2269–2321,
  and Appendix `app:jets`, lines 3245–3296).

## Formalization Notes

* None in these sections (for `n = 0`, `R_0^n` requires `n + 1` coordinates so `w_0` is
  well-defined, formalized as `posJetFinCone n ⊆ Fin (n + 1) → ℝ`).
-/

public section

namespace Papers.arxiv_2211_10610

open Filter PaperLib Set Topology
open scoped ContDiff Nat

/-! ### 1. Smooth germs `C^∞_x`, maximal ideal `m_x`, and flat ideal `m_x^∞` -/

/-- The commutative `ℝ`-subalgebra `C^∞_x` of germs at `x ∈ ℝ` represented by functions
`f : ℝ → ℝ` satisfying `ContDiffAt ℝ ∞ f x`. -/
def smoothGerm (x : ℝ) : Subalgebra ℝ (Filter.Germ (𝓝 x) ℝ) where
  carrier := { P : Filter.Germ (𝓝 x) ℝ |
    ∃ f : ℝ → ℝ, ContDiffAt ℝ ∞ f x ∧ (f : Filter.Germ (𝓝 x) ℝ) = P }
  mul_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f * g, hf.mul hg, rfl⟩
  one_mem' := ⟨fun _ ↦ 1, contDiffAt_const, rfl⟩
  add_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f + g, hf.add hg, rfl⟩
  zero_mem' := ⟨fun _ ↦ 0, contDiffAt_const, rfl⟩
  algebraMap_mem' r := ⟨fun _ ↦ r, contDiffAt_const, (Filter.Germ.algebraMap_eq r).symm⟩

/-- Carrier set characterization of `smoothGerm x`. -/
theorem smoothGerm_def (x : ℝ) :
    (smoothGerm x : Set (Filter.Germ (𝓝 x) ℝ)) =
      { P : Filter.Germ (𝓝 x) ℝ |
        ∃ f : ℝ → ℝ, ContDiffAt ℝ ∞ f x ∧ (f : Filter.Germ (𝓝 x) ℝ) = P } := by
  rfl

/-- Membership in `smoothGerm x` holds iff `P` is the germ of a function smooth at `x`. -/
@[simp]
theorem mem_smoothGerm_iff (x : ℝ) (P : Filter.Germ (𝓝 x) ℝ) :
    P ∈ smoothGerm x ↔
      ∃ f : ℝ → ℝ, ContDiffAt ℝ ∞ f x ∧ (f : Filter.Germ (𝓝 x) ℝ) = P := by
  rfl

/-- Construct an element of `smoothGerm x` from a function `f : ℝ → ℝ` smooth at `x`. -/
def ofContDiffAt (x : ℝ) (f : ℝ → ℝ) (hf : ContDiffAt ℝ ∞ f x) : smoothGerm x :=
  ⟨(f : Filter.Germ (𝓝 x) ℝ), (mem_smoothGerm_iff x _).mpr ⟨f, hf, rfl⟩⟩

/-- Underlying germ of `ofContDiffAt x f hf` in `Filter.Germ (𝓝 x) ℝ`. -/
@[simp]
theorem coe_ofContDiffAt (x : ℝ) (f : ℝ → ℝ) (hf : ContDiffAt ℝ ∞ f x) :
    ((ofContDiffAt x f hf : smoothGerm x) : Filter.Germ (𝓝 x) ℝ) =
      (f : Filter.Germ (𝓝 x) ℝ) := by
  rfl

/-- Two smooth functions represent the same smooth germ at `x` iff they agree near `x`. -/
theorem ofContDiffAt_eq_iff {x : ℝ} {f g : ℝ → ℝ} (hf : ContDiffAt ℝ ∞ f x)
    (hg : ContDiffAt ℝ ∞ g x) :
    ofContDiffAt x f hf = ofContDiffAt x g hg ↔ f =ᶠ[𝓝 x] g := by
  rw [Subtype.ext_iff, coe_ofContDiffAt, coe_ofContDiffAt, Filter.Germ.coe_eq]

/-- Two locally equal smooth functions yield the same element of `smoothGerm x`. -/
theorem ofContDiffAt_eq_of_eventuallyEq {x : ℝ} {f g : ℝ → ℝ} (hf : ContDiffAt ℝ ∞ f x)
    (hg : ContDiffAt ℝ ∞ g x) (h : f =ᶠ[𝓝 x] g) :
    ofContDiffAt x f hf = ofContDiffAt x g hg :=
  (ofContDiffAt_eq_iff hf hg).mpr h

/-- Every element of `smoothGerm x` is of the form `ofContDiffAt x f hf`. -/
theorem exists_rep_ofContDiffAt {x : ℝ} (P : smoothGerm x) :
    ∃ (f : ℝ → ℝ) (hf : ContDiffAt ℝ ∞ f x), P = ofContDiffAt x f hf := by
  obtain ⟨f, hf, hP⟩ := (mem_smoothGerm_iff x P).mp P.2
  exact ⟨f, hf, Subtype.ext hP.symm⟩

/-- Constant germs equal `algebraMap ℝ (smoothGerm x)`. -/
theorem ofContDiffAt_const (x c : ℝ) :
    ofContDiffAt x (fun _ ↦ c) contDiffAt_const = algebraMap ℝ (smoothGerm x) c := by
  apply Subtype.ext
  rw [coe_ofContDiffAt]
  exact (Filter.Germ.algebraMap_eq c).symm

/-- The zero germ in `smoothGerm x`. -/
@[simp]
theorem ofContDiffAt_zero (x : ℝ) :
    ofContDiffAt x (fun _ ↦ (0 : ℝ)) contDiffAt_const = 0 := by
  rw [ofContDiffAt_const, map_zero]

/-- The unit germ in `smoothGerm x`. -/
@[simp]
theorem ofContDiffAt_one (x : ℝ) :
    ofContDiffAt x (fun _ ↦ (1 : ℝ)) contDiffAt_const = 1 := by
  rw [ofContDiffAt_const, map_one]

/-- Addition of smooth germs on representatives. -/
theorem ofContDiffAt_add {x : ℝ} {f g : ℝ → ℝ} (hf : ContDiffAt ℝ ∞ f x)
    (hg : ContDiffAt ℝ ∞ g x) :
    ofContDiffAt x (fun t ↦ f t + g t) (hf.add hg) =
      ofContDiffAt x f hf + ofContDiffAt x g hg := by
  apply Subtype.ext
  rfl

/-- Negation of smooth germs on representatives. -/
theorem ofContDiffAt_neg {x : ℝ} {f : ℝ → ℝ} (hf : ContDiffAt ℝ ∞ f x) :
    ofContDiffAt x (fun t ↦ -f t) hf.neg = -ofContDiffAt x f hf := by
  apply Subtype.ext
  rfl

/-- Subtraction of smooth germs on representatives. -/
theorem ofContDiffAt_sub {x : ℝ} {f g : ℝ → ℝ} (hf : ContDiffAt ℝ ∞ f x)
    (hg : ContDiffAt ℝ ∞ g x) :
    ofContDiffAt x (fun t ↦ f t - g t) (hf.sub hg) =
      ofContDiffAt x f hf - ofContDiffAt x g hg := by
  apply Subtype.ext
  rfl

/-- Scalar multiplication of smooth germs on representatives. -/
theorem ofContDiffAt_smul {x : ℝ} (c : ℝ) {f : ℝ → ℝ} (hf : ContDiffAt ℝ ∞ f x) :
    ofContDiffAt x (fun t ↦ c * f t) (contDiffAt_const.mul hf) = c • ofContDiffAt x f hf := by
  apply Subtype.ext
  rw [coe_ofContDiffAt]
  exact Filter.Germ.coe_smul c f

/-- Multiplication of smooth germs on representatives. -/
theorem ofContDiffAt_mul {x : ℝ} {f g : ℝ → ℝ} (hf : ContDiffAt ℝ ∞ f x)
    (hg : ContDiffAt ℝ ∞ g x) :
    ofContDiffAt x (fun t ↦ f t * g t) (hf.mul hg) =
      ofContDiffAt x f hf * ofContDiffAt x g hg := by
  apply Subtype.ext
  rfl

/-- The `k`-th iterated derivative at `x` as an `ℝ`-linear functional `smoothGerm x →ₗ[ℝ] ℝ`. -/
noncomputable def germIteratedDeriv (k : ℕ) (x : ℝ) : smoothGerm x →ₗ[ℝ] ℝ where
  toFun P := Filter.Germ.liftOn (P : Filter.Germ (𝓝 x) ℝ)
    (fun f ↦ iteratedDeriv k f x) (fun _ _ h ↦ h.iteratedDeriv_eq k)
  map_add' P Q := by
    obtain ⟨f, hf, rfl⟩ := exists_rep_ofContDiffAt P
    obtain ⟨g, hg, rfl⟩ := exists_rep_ofContDiffAt Q
    change iteratedDeriv k (fun t ↦ f t + g t) x = iteratedDeriv k f x + iteratedDeriv k g x
    exact iteratedDeriv_fun_add (hf.of_le (by simp)) (hg.of_le (by simp))
  map_smul' c P := by
    obtain ⟨f, hf, rfl⟩ := exists_rep_ofContDiffAt P
    change iteratedDeriv k (fun t ↦ c * f t) x = c * iteratedDeriv k f x
    exact iteratedDeriv_const_mul_field c f

/-- Definitional characterization of `germIteratedDeriv`. -/
theorem germIteratedDeriv_def (k : ℕ) (x : ℝ) (P : smoothGerm x) :
    germIteratedDeriv k x P =
      Filter.Germ.liftOn (P : Filter.Germ (𝓝 x) ℝ)
        (fun f ↦ iteratedDeriv k f x) (fun _ _ h ↦ h.iteratedDeriv_eq k) := by
  rfl

/-- Evaluating `germIteratedDeriv k x` on `ofContDiffAt x f hf` yields `iteratedDeriv k f x`. -/
@[simp]
theorem germIteratedDeriv_ofContDiffAt (k : ℕ) (x : ℝ) (f : ℝ → ℝ)
    (hf : ContDiffAt ℝ ∞ f x) :
    germIteratedDeriv k x (ofContDiffAt x f hf) = iteratedDeriv k f x := by
  rfl

/-- `germIteratedDeriv k x` on `algebraMap ℝ (smoothGerm x) c`. -/
@[simp]
theorem germIteratedDeriv_algebraMap (k : ℕ) (x c : ℝ) :
    germIteratedDeriv k x (algebraMap ℝ (smoothGerm x) c) = if k = 0 then c else 0 := by
  rw [← ofContDiffAt_const x c, germIteratedDeriv_ofContDiffAt]
  cases k with
  | zero => simp
  | succ k => simp [iteratedDeriv_const]

/-- `germIteratedDeriv k x` on `1 : smoothGerm x`. -/
@[simp]
theorem germIteratedDeriv_one (k : ℕ) (x : ℝ) :
    germIteratedDeriv k x 1 = if k = 0 then 1 else 0 := by
  simpa only [map_one] using germIteratedDeriv_algebraMap k x 1

/-- Leibniz rule for `germIteratedDeriv` of a product in `smoothGerm x`. -/
theorem germIteratedDeriv_mul (k : ℕ) (x : ℝ) (P Q : smoothGerm x) :
    germIteratedDeriv k x (P * Q) =
      ∑ i ∈ Finset.range (k + 1),
        (k.choose i : ℝ) * germIteratedDeriv i x P * germIteratedDeriv (k - i) x Q := by
  obtain ⟨f, hf, rfl⟩ := exists_rep_ofContDiffAt P
  obtain ⟨g, hg, rfl⟩ := exists_rep_ofContDiffAt Q
  rw [← ofContDiffAt_mul hf hg, germIteratedDeriv_ofContDiffAt]
  exact iteratedDeriv_fun_mul (hf.of_le (by simp)) (hg.of_le (by simp))

/-- Evaluation at `x` as an `ℝ`-algebra homomorphism `smoothGerm x →ₐ[ℝ] ℝ`. -/
noncomputable def evalAlgHom (x : ℝ) : smoothGerm x →ₐ[ℝ] ℝ where
  toFun := germIteratedDeriv 0 x
  map_one' := by simp
  map_mul' P Q := by
    rw [germIteratedDeriv_mul, Finset.range_one, Finset.sum_singleton]
    simp
  map_zero' := (germIteratedDeriv 0 x).map_zero
  map_add' P Q := (germIteratedDeriv 0 x).map_add P Q
  commutes' r := by simp

/-- Evaluation at `x` agrees with `germIteratedDeriv 0 x`. -/
theorem evalAlgHom_eq_germIteratedDeriv_zero (x : ℝ) (P : smoothGerm x) :
    evalAlgHom x P = germIteratedDeriv 0 x P := by
  rfl

/-- Evaluating `evalAlgHom x` on `ofContDiffAt x f hf` returns `f x`. -/
@[simp]
theorem evalAlgHom_ofContDiffAt (x : ℝ) (f : ℝ → ℝ) (hf : ContDiffAt ℝ ∞ f x) :
    evalAlgHom x (ofContDiffAt x f hf) = f x := by
  rw [evalAlgHom_eq_germIteratedDeriv_zero, germIteratedDeriv_ofContDiffAt, iteratedDeriv_zero]

/-- `evalAlgHom x : smoothGerm x →ₐ[ℝ] ℝ` is surjective. -/
theorem evalAlgHom_surjective (x : ℝ) : Function.Surjective (evalAlgHom x) :=
  fun r ↦ ⟨algebraMap ℝ (smoothGerm x) r, by simp⟩

/-- The canonical coordinate germ `e_x ∈ C^∞_x` represented by `t ↦ t - x`. -/
noncomputable def germCoord (x : ℝ) : smoothGerm x :=
  ofContDiffAt x (fun t ↦ t - x)
    (contDiff_id.sub contDiff_const : ContDiff ℝ ∞ fun t ↦ t - x).contDiffAt

/-- Definitional characterization of `germCoord x`. -/
theorem germCoord_def (x : ℝ) :
    germCoord x =
      ofContDiffAt x (fun t ↦ t - x)
        (contDiff_id.sub contDiff_const : ContDiff ℝ ∞ fun t ↦ t - x).contDiffAt := by
  rfl

/-- The coordinate germ `germCoord x` vanishes at `x`. -/
@[simp]
theorem evalAlgHom_germCoord (x : ℝ) : evalAlgHom x (germCoord x) = 0 := by
  rw [germCoord_def, evalAlgHom_ofContDiffAt, sub_self]

/-- The `k`-th derivative of `germCoord x` at `x` is `1` for `k = 1` and `0` otherwise. -/
@[simp]
theorem germIteratedDeriv_germCoord (k : ℕ) (x : ℝ) :
    germIteratedDeriv k x (germCoord x) = if k = 1 then 1 else 0 := by
  rw [germCoord_def, germIteratedDeriv_ofContDiffAt]
  have hshift := congrFun (iteratedDeriv_comp_sub_const k (id : ℝ → ℝ) x) x
  rw [show (fun t : ℝ ↦ t - x) = (fun t : ℝ ↦ id (t - x)) from rfl, hshift, sub_self]
  exact iteratedDeriv_fun_id_zero

/-- The `k`-th derivative of `germCoord x ^ m` at `x` is `m!` for `k = m` and `0` otherwise. -/
@[simp]
theorem germIteratedDeriv_germCoord_pow (k m : ℕ) (x : ℝ) :
    germIteratedDeriv k x (germCoord x ^ m) = if k = m then (m ! : ℝ) else 0 := by
  have hrep : germCoord x ^ m =
      ofContDiffAt x (fun t ↦ (t - x) ^ m)
        (((contDiff_id.sub contDiff_const : ContDiff ℝ ∞ fun t ↦ t - x).pow m).contDiffAt) := by
    induction m with
    | zero =>
      rw [pow_zero]
      exact (ofContDiffAt_one x).symm
    | succ m ih =>
      rw [pow_succ, ih, germCoord_def, ← ofContDiffAt_mul]
      refine ofContDiffAt_eq_of_eventuallyEq _ _ (Filter.Eventually.of_forall fun t ↦ ?_)
      dsimp only
      rw [pow_succ]
  rw [hrep, germIteratedDeriv_ofContDiffAt]
  have hshift := congrFun (iteratedDeriv_comp_sub_const k (fun z : ℝ ↦ z ^ m) x) x
  rw [hshift, sub_self, iteratedDeriv_fun_pow_zero]
  by_cases hkm : k = m <;> simp [hkm]

/-- The ideal `m_x = ker (evalAlgHom x)` of smooth germs vanishing at `x`. -/
noncomputable def germMaximalIdeal (x : ℝ) : Ideal (smoothGerm x) :=
  RingHom.ker (evalAlgHom x).toRingHom

/-- Definitional characterization of `germMaximalIdeal x`. -/
theorem germMaximalIdeal_def (x : ℝ) :
    germMaximalIdeal x = RingHom.ker (evalAlgHom x).toRingHom := by
  rfl

/-- Membership in `germMaximalIdeal x` holds iff evaluation at `x` vanishes. -/
@[simp]
theorem mem_germMaximalIdeal_iff {x : ℝ} {P : smoothGerm x} :
    P ∈ germMaximalIdeal x ↔ evalAlgHom x P = 0 := by
  rfl

/-- The coordinate germ `germCoord x` lies in `germMaximalIdeal x`. -/
theorem germCoord_mem_germMaximalIdeal (x : ℝ) : germCoord x ∈ germMaximalIdeal x := by
  simp

/-- A smooth germ at `x` is a unit in `C^∞_x` iff its value at `x` is nonzero. -/
theorem isUnit_iff_eval_ne_zero {x : ℝ} {P : smoothGerm x} :
    IsUnit P ↔ evalAlgHom x P ≠ 0 := by
  constructor
  · rintro ⟨u, rfl⟩ h0
    have h1 : evalAlgHom x ((u : smoothGerm x) * ((u⁻¹ : (smoothGerm x)ˣ) : smoothGerm x)) = 1 :=
      by simp
    rw [map_mul, h0, zero_mul] at h1
    exact zero_ne_one h1
  · intro hne
    obtain ⟨f, hf, rfl⟩ := exists_rep_ofContDiffAt P
    rw [evalAlgHom_ofContDiffAt] at hne
    let Q : smoothGerm x := ofContDiffAt x (fun t ↦ (f t)⁻¹) (hf.fun_inv hne)
    refine IsUnit.of_mul_eq_one Q ?_
    rw [← ofContDiffAt_mul hf (hf.fun_inv hne), ← ofContDiffAt_one x, ofContDiffAt_eq_iff]
    filter_upwards [hf.continuousAt.eventually_ne hne] with t ht
    exact mul_inv_cancel₀ ht

/-- `smoothGerm x` is a commutative local ring for every `x ∈ ℝ`. -/
instance instIsLocalRingSmoothGerm (x : ℝ) : IsLocalRing (smoothGerm x) :=
  IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun P ↦ by
    rw [isUnit_iff_eval_ne_zero, isUnit_iff_eval_ne_zero, map_sub, map_one]
    by_cases h : evalAlgHom x P = 0
    · right; simp [h]
    · left; exact h

/-- `germMaximalIdeal x` is maximal in `smoothGerm x`. -/
theorem isMaximal_germMaximalIdeal (x : ℝ) : (germMaximalIdeal x).IsMaximal := by
  refine Ideal.Quotient.maximal_of_isField _ ?_
  let e : (smoothGerm x ⧸ germMaximalIdeal x) ≃ₐ[ℝ] ℝ :=
    Ideal.quotientKerAlgEquivOfSurjective (evalAlgHom_surjective x)
  exact e.toMulEquiv.isField (Field.toIsField ℝ)

/-- `IsLocalRing.maximalIdeal (smoothGerm x)` equals `germMaximalIdeal x`. -/
theorem maximalIdeal_smoothGerm_eq (x : ℝ) :
    IsLocalRing.maximalIdeal (smoothGerm x) = germMaximalIdeal x :=
  (IsLocalRing.eq_maximalIdeal (isMaximal_germMaximalIdeal x)).symm

/-- The residue field `C^∞_x / m_x` is canonically `ℝ`-algebra isomorphic to `ℝ`. -/
noncomputable def residueFieldSmoothGermEquiv (x : ℝ) :
    (smoothGerm x ⧸ germMaximalIdeal x) ≃ₐ[ℝ] ℝ :=
  Ideal.quotientKerAlgEquivOfSurjective (evalAlgHom_surjective x)

/-- Evaluating `residueFieldSmoothGermEquiv x` on a quotient class gives `evalAlgHom x P`. -/
@[simp]
theorem residueFieldSmoothGermEquiv_mk (x : ℝ) (P : smoothGerm x) :
    residueFieldSmoothGermEquiv x (Ideal.Quotient.mk (germMaximalIdeal x) P) =
      evalAlgHom x P := by
  rfl

private lemma contDiffAt_hadamardQuotient {x : ℝ} {f : ℝ → ℝ} (hf : ContDiffAt ℝ ∞ f x) :
    ContDiffAt ℝ ∞ (fun t ↦ if t = x then deriv f x else (f t - f x) / (t - x)) x := by
  classical
  let g : ℝ → ℝ := fun t ↦ if t = x then deriv f x else (f t - f x) / (t - x)
  refine contDiffAt_infty.mpr fun n ↦ ?_
  have hf_n1 : ContDiffAt ℝ (n + 1 : ℕ) f x := hf.of_le (by simp)
  obtain ⟨F, hF, -, hFeq⟩ := hf_n1.exists_contDiff_eventuallyEq_of_finiteDimensional (n + 1)
  let G : ℝ → ℝ := fun t ↦ hadamardFactor F x t 1
  have hG_smooth : ContDiff ℝ n G :=
    (ContDiff.contDiff_hadamardFactor_of_succ (n : ℕ∞) F (by simpa using hF) x).clm_apply
      contDiff_const
  have hG_at : ContDiffAt ℝ n G x := hG_smooth.contDiffAt
  have hFx : F x = f x := hFeq.eq_of_nhds
  have hderiv : deriv F x = deriv f x := hFeq.deriv_eq
  have hev : g =ᶠ[𝓝 x] G := by
    filter_upwards [hFeq] with t ht
    by_cases htx : t = x
    · subst htx
      simp only [g, G, ↓reduceIte, hadamardFactor_self, ← hderiv]
      rfl
    · simp only [g, G, ite_eq_right_iff.mpr (fun h ↦ absurd h htx)]
      have hhad := ContDiff.sub_eq_hadamardFactor_apply F (hF.of_le (by simp)) x t
      have hlin : hadamardFactor F x t (t - x) = (t - x) * hadamardFactor F x t 1 := by
        simpa [smul_eq_mul] using (hadamardFactor F x t).map_smul (t - x) (1 : ℝ)
      rw [← ht, ← hFx, hhad, hlin]
      have hne : t - x ≠ 0 := sub_ne_zero.mpr htx
      field_simp
  exact hG_at.congr_of_eventuallyEq hev

/-- **Hadamard's lemma for smooth germs:** `m_x = (e_x)` in `C^∞_x`. -/
theorem germMaximalIdeal_eq_span (x : ℝ) :
    germMaximalIdeal x = Ideal.span {germCoord x} := by
  refine le_antisymm (fun P hP ↦ ?_) ?_
  · obtain ⟨f, hf, rfl⟩ := exists_rep_ofContDiffAt P
    rw [mem_germMaximalIdeal_iff, evalAlgHom_ofContDiffAt] at hP
    let g : ℝ → ℝ := fun t ↦ if t = x then deriv f x else (f t - f x) / (t - x)
    have hg : ContDiffAt ℝ ∞ g x := contDiffAt_hadamardQuotient hf
    have hmul : ofContDiffAt x f hf = ofContDiffAt x g hg * germCoord x := by
      rw [germCoord_def, ← ofContDiffAt_mul, ofContDiffAt_eq_iff]
      refine Filter.Eventually.of_forall fun t ↦ ?_
      by_cases htx : t = x
      · subst htx; simp [g, hP]
      · have hne : t - x ≠ 0 := sub_ne_zero.mpr htx
        simp only [g, ite_eq_right_iff.mpr (fun h ↦ absurd h htx), hP, sub_zero]
        field_simp
    rw [hmul]
    exact Ideal.mul_mem_left _ (ofContDiffAt x g hg) (Ideal.subset_span (Set.mem_singleton _))
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    exact germCoord_mem_germMaximalIdeal x

private lemma germIteratedDeriv_germCoord_pow_mul_lt {x : ℝ} (Q : smoothGerm x) {k m : ℕ}
    (hkm : k < m) : germIteratedDeriv k x (germCoord x ^ m * Q) = 0 := by
  rw [germIteratedDeriv_mul]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have him : i ≠ m := (hik.trans_lt hkm).ne
  simp [him]

private lemma germIteratedDeriv_germCoord_pow_mul_self {x : ℝ} (Q : smoothGerm x) (m : ℕ) :
    germIteratedDeriv m x (germCoord x ^ m * Q) = (m ! : ℝ) * evalAlgHom x Q := by
  rw [germIteratedDeriv_mul, Finset.sum_eq_single m]
  · simp [evalAlgHom_eq_germIteratedDeriv_zero]
  · intro i _ him
    simp [him]
  · intro hm
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) hm

/-- Characterization of powers `m_x^k` (`k : ℕ`): `P ∈ m_x^k` iff `P^{(j)}(x) = 0` for all
`j < k`. -/
theorem mem_germMaximalIdeal_pow_iff (x : ℝ) (k : ℕ) (P : smoothGerm x) :
    P ∈ germMaximalIdeal x ^ k ↔ ∀ j < k, germIteratedDeriv j x P = 0 := by
  induction k generalizing P with
  | zero => simp
  | succ k ih =>
    rw [germMaximalIdeal_eq_span, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    constructor
    · rintro ⟨Q, rfl⟩ j hj
      exact germIteratedDeriv_germCoord_pow_mul_lt Q hj
    · intro hder
      have hmem_k : P ∈ germMaximalIdeal x ^ k :=
        (ih P).mpr fun j hj ↦ hder j (Nat.lt_succ_of_lt hj)
      rw [germMaximalIdeal_eq_span, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hmem_k
      obtain ⟨Q, rfl⟩ := hmem_k
      have hzero : evalAlgHom x Q = 0 := by
        have hk := hder k (Nat.lt_succ_self k)
        rw [germIteratedDeriv_germCoord_pow_mul_self] at hk
        exact (mul_eq_zero.mp hk).resolve_left (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
      have hQ : Q ∈ Ideal.span {germCoord x} := by
        rw [← germMaximalIdeal_eq_span, mem_germMaximalIdeal_iff]
        exact hzero
      obtain ⟨R, rfl⟩ := Ideal.mem_span_singleton.mp hQ
      refine ⟨R, ?_⟩
      rw [pow_succ]
      ring

/-- Characterization of `m_x^{n+1}`: `P ∈ m_x^{n+1} ↔ ∀ k ≤ n, P^{(k)}(x) = 0`. -/
theorem mem_germMaximalIdeal_pow_succ_iff (x : ℝ) (n : ℕ) (P : smoothGerm x) :
    P ∈ germMaximalIdeal x ^ (n + 1) ↔ ∀ k ≤ n, germIteratedDeriv k x P = 0 := by
  rw [mem_germMaximalIdeal_pow_iff]
  refine ⟨fun h k hk ↦ h k (Nat.lt_succ_of_le hk), fun h k hk ↦ h k (Nat.le_of_lt_succ hk)⟩

/-- The flat ideal `m_x^∞ = ⋂_{n ≥ 0} m_x^{n+1}` of smooth germs flat at `x`. -/
noncomputable def germFlatIdeal (x : ℝ) : Ideal (smoothGerm x) :=
  ⨅ n : ℕ, germMaximalIdeal x ^ (n + 1)

/-- Definitional characterization of `germFlatIdeal x`. -/
theorem germFlatIdeal_def (x : ℝ) :
    germFlatIdeal x = ⨅ n : ℕ, germMaximalIdeal x ^ (n + 1) := by
  rfl

/-- Characterization of `m_x^∞`: `P ∈ m_x^∞ ↔ ∀ k : ℕ, P^{(k)}(x) = 0`. -/
theorem mem_germFlatIdeal_iff (x : ℝ) (P : smoothGerm x) :
    P ∈ germFlatIdeal x ↔ ∀ k : ℕ, germIteratedDeriv k x P = 0 := by
  rw [germFlatIdeal_def, Ideal.mem_iInf]
  constructor
  · intro h k
    exact (mem_germMaximalIdeal_pow_succ_iff x k P).mp (h k) k (le_refl k)
  · intro h n
    exact (mem_germMaximalIdeal_pow_succ_iff x n P).mpr fun k _ ↦ h k

/-- `germFlatIdeal x` is nonzero: the shifted bump `expNegInvGlue (t - x)` is nonzero as a
germ at `x` yet flat at `x`. -/
theorem germFlatIdeal_ne_bot (x : ℝ) : germFlatIdeal x ≠ ⊥ := by
  let f : ℝ → ℝ := fun t ↦ expNegInvGlue (t - x)
  have hf : ContDiff ℝ ∞ f := expNegInvGlue.contDiff.comp (contDiff_id.sub contDiff_const)
  let P : smoothGerm x := ofContDiffAt x f hf.contDiffAt
  have hflat : P ∈ germFlatIdeal x := by
    rw [mem_germFlatIdeal_iff]
    intro k
    rw [germIteratedDeriv_ofContDiffAt]
    have hcont : ContinuousAt (iteratedDeriv k f) x :=
      (hf.continuous_iteratedDeriv k (by simp)).continuousAt
    have hzero : ∀ t < x, iteratedDeriv k f t = 0 := fun t ht ↦ by
      have hev : f =ᶠ[𝓝 t] 0 := by
        filter_upwards [gt_mem_nhds ht] with y hy
        exact expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr hy.le)
      rw [hev.iteratedDeriv_eq k]
      simp
    have htend : Tendsto (iteratedDeriv k f) (𝓝[<] x) (𝓝 0) :=
      tendsto_const_nhds.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦
        (hzero t ht).symm)
    exact tendsto_nhds_unique (hcont.tendsto.mono_left nhdsWithin_le_nhds) htend
  have hne : P ≠ 0 := by
    intro h0
    have hev : f =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
      have h0' : ofContDiffAt x f hf.contDiffAt = ofContDiffAt x (fun _ ↦ (0 : ℝ))
          contDiffAt_const := by
        simpa [P] using h0
      exact (ofContDiffAt_eq_iff hf.contDiffAt contDiffAt_const).mp h0'
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hev
    have hmem : x + δ / 2 ∈ Metric.ball x δ := by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ)]
      exact half_lt_self hδ
    have hpos : 0 < f (x + δ / 2) := by
      simpa [f] using expNegInvGlue.pos_of_pos (half_pos hδ)
    exact hpos.ne' (hball hmem)
  intro hbot
  rw [hbot, Ideal.mem_bot] at hflat
  exact hne hflat

/-- The ring `C^∞_x` of smooth germs at `x ∈ ℝ` is non-Noetherian. -/
theorem not_isNoetherianRing_smoothGerm (x : ℝ) : ¬ IsNoetherianRing (smoothGerm x) := by
  intro hnoeth
  have hne_top : germMaximalIdeal x ≠ ⊤ := (isMaximal_germMaximalIdeal x).ne_top
  have hiInf : (⨅ i : ℕ, germMaximalIdeal x ^ i) = ⊥ :=
    Ideal.iInf_pow_eq_bot_of_isLocalRing (germMaximalIdeal x) hne_top
  have hle : germFlatIdeal x ≤ ⨅ i : ℕ, germMaximalIdeal x ^ i := by
    refine le_iInf fun i ↦ ?_
    cases i with
    | zero => simp
    | succ n => exact iInf_le (fun m ↦ germMaximalIdeal x ^ (m + 1)) n
  rw [hiInf, le_bot_iff] at hle
  exact germFlatIdeal_ne_bot x hle

/-- Canonical restriction homomorphism from `ContDiff.smoothSubalgebra ℝ` to `smoothGerm x`. -/
def toSmoothGermAlgHom (x : ℝ) : ContDiff.smoothSubalgebra ℝ →ₐ[ℝ] smoothGerm x where
  toFun f := ofContDiffAt x (f : ℝ → ℝ) (ContDiff.contDiff_coe f).contDiffAt
  map_one' := by
    change ofContDiffAt x (1 : ℝ → ℝ) _ = 1
    exact ofContDiffAt_one x
  map_mul' f g := by
    change ofContDiffAt x (fun t ↦ (f : ℝ → ℝ) t * (g : ℝ → ℝ) t) _ =
      ofContDiffAt x (f : ℝ → ℝ) _ * ofContDiffAt x (g : ℝ → ℝ) _
    exact ofContDiffAt_mul _ _
  map_zero' := by
    change ofContDiffAt x (0 : ℝ → ℝ) _ = 0
    exact ofContDiffAt_zero x
  map_add' f g := by
    change ofContDiffAt x (fun t ↦ (f : ℝ → ℝ) t + (g : ℝ → ℝ) t) _ =
      ofContDiffAt x (f : ℝ → ℝ) _ + ofContDiffAt x (g : ℝ → ℝ) _
    exact ofContDiffAt_add _ _
  commutes' r := by
    change ofContDiffAt x (fun _ ↦ r) _ = algebraMap ℝ (smoothGerm x) r
    exact ofContDiffAt_const x r

/-- Applying `toSmoothGermAlgHom x` yields `ofContDiffAt`. -/
@[simp]
theorem toSmoothGermAlgHom_apply (x : ℝ) (f : ContDiff.smoothSubalgebra ℝ) :
    toSmoothGermAlgHom x f =
      ofContDiffAt x (f : ℝ → ℝ) (ContDiff.contDiff_coe f).contDiffAt := by
  rfl

/-- Pullback of `germMaximalIdeal x ^ k` along `toSmoothGermAlgHom x` equals
`ContDiff.vanishingIdeal x ^ k` via Hadamard's jet-power theorem. -/
theorem comap_germMaximalIdeal_pow (x : ℝ) (k : ℕ) :
    (germMaximalIdeal x ^ k).comap (toSmoothGermAlgHom x).toRingHom =
      ContDiff.vanishingIdeal x ^ k := by
  ext f
  rw [Ideal.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, toSmoothGermAlgHom_apply,
    mem_germMaximalIdeal_pow_iff, ContDiff.mem_vanishingIdeal_pow_iff]
  refine forall₂_congr fun j _ ↦ ?_
  rw [germIteratedDeriv_ofContDiffAt, ← norm_eq_zero, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv,
    norm_eq_zero]

/-! ### 2. Infinite and finite jet algebras `J_x^∞` and `J_x^n` -/

/-- Infinite-order jet prolongation `j_x^∞ : C^∞_x →ₐ[ℝ] PowerSeries ℝ` sending a smooth germ
`P` to its formal Taylor series `∑_{k ≥ 0} (P^{(k)}(x) / k!) X^k`. -/
noncomputable def infJetAlgHom (x : ℝ) : smoothGerm x →ₐ[ℝ] PowerSeries ℝ where
  toFun P := PowerSeries.mk fun k ↦ germIteratedDeriv k x P / (k ! : ℝ)
  map_one' := by
    ext k
    simp only [PowerSeries.coeff_mk, germIteratedDeriv_one, PowerSeries.coeff_one]
    by_cases hk : k = 0 <;> simp [hk]
  map_mul' P Q := by
    ext k
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j ↦ PowerSeries.coeff i _ * PowerSeries.coeff j _),
      germIteratedDeriv_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hik : i ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    have hchoose : (k.choose i : ℝ) * (i ! : ℝ) * ((k - i)! : ℝ) = (k ! : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hik
    have hci : (k.choose i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hik).ne'
    have hfi : (i ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
    have hfki : ((k - i)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - i))
    have hfk : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    rw [← hchoose]
    field_simp
  map_zero' := by
    ext k
    simp
  map_add' P Q := by
    ext k
    simp [add_div]
  commutes' r := by
    ext k
    rw [PowerSeries.coeff_mk, PowerSeries.algebraMap_apply, PowerSeries.coeff_C,
      germIteratedDeriv_algebraMap]
    by_cases hk : k = 0 <;> simp [hk]

/-- Definitional characterization of `infJetAlgHom`. -/
theorem infJetAlgHom_def (x : ℝ) (P : smoothGerm x) :
    infJetAlgHom x P = PowerSeries.mk fun k ↦ germIteratedDeriv k x P / (k ! : ℝ) := by
  rfl

/-- Extracting the `k`-th coefficient of `infJetAlgHom x P` yields `P^{(k)}(x) / k!`. -/
@[simp]
theorem coeff_infJetAlgHom (x : ℝ) (P : smoothGerm x) (k : ℕ) :
    PowerSeries.coeff k (infJetAlgHom x P) = germIteratedDeriv k x P / (k ! : ℝ) := by
  rw [infJetAlgHom_def, PowerSeries.coeff_mk]

/-- `infJetAlgHom x` maps the coordinate germ `e_x` to the formal variable `X`. -/
@[simp]
theorem infJetAlgHom_germCoord (x : ℝ) :
    infJetAlgHom x (germCoord x) = (PowerSeries.X : PowerSeries ℝ) := by
  ext k
  rw [coeff_infJetAlgHom, germIteratedDeriv_germCoord, PowerSeries.coeff_X]
  by_cases hk : k = 1 <;> simp [hk]

/-- The kernel of `infJetAlgHom x` is the flat ideal `m_x^∞`. -/
theorem ker_infJetAlgHom (x : ℝ) :
    RingHom.ker (infJetAlgHom x).toRingHom = germFlatIdeal x := by
  ext P
  rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, PowerSeries.ext_iff,
    mem_germFlatIdeal_iff]
  refine forall_congr' fun k ↦ ?_
  have hfac : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [coeff_infJetAlgHom, map_zero, div_eq_zero_iff]
  simp [hfac]

/-- **1D Borel realization for jets**: `infJetAlgHom x : C^∞_x →ₐ[ℝ] ℝ[[X]]` is surjective. -/
theorem infJetAlgHom_surjective (x : ℝ) : Function.Surjective (infJetAlgHom x) := by
  intro S
  obtain ⟨g, hg, hder⟩ :=
    ContDiff.exists_contDiff_iteratedDeriv_zero fun k ↦ (k ! : ℝ) * PowerSeries.coeff k S
  let f : ℝ → ℝ := fun t ↦ g (t - x)
  have hf : ContDiff ℝ ∞ f := hg.comp (contDiff_id.sub contDiff_const)
  refine ⟨ofContDiffAt x f hf.contDiffAt, ?_⟩
  ext k
  rw [coeff_infJetAlgHom, germIteratedDeriv_ofContDiffAt]
  have hshift := congrFun (iteratedDeriv_comp_sub_const k g x) x
  have hfder : iteratedDeriv k f x = (k ! : ℝ) * PowerSeries.coeff k S := by
    rw [show f = (fun t ↦ g (t - x)) from rfl, hshift, sub_self, hder k]
  rw [hfder]
  have hfac : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp

/-- `infJetAlgHom x` is a local ring homomorphism: `P` is a unit iff `infJetAlgHom x P` is a
unit in `PowerSeries ℝ`. -/
theorem isLocalHom_infJetAlgHom (x : ℝ) : IsLocalHom (infJetAlgHom x).toRingHom where
  map_nonunit P hP := by
    rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coeff_infJetAlgHom, Nat.factorial_zero,
      Nat.cast_one, div_one, ← evalAlgHom_eq_germIteratedDeriv_zero] at hP
    exact isUnit_iff_eval_ne_zero.mpr (isUnit_iff_ne_zero.mp hP)

/-- Canonical `ℝ`-algebra isomorphism `C^∞_x / m_x^∞ ≃ₐ[ℝ] ℝ[[X]]`. -/
noncomputable def smoothGermQuotEquivInfJet (x : ℝ) :
    (smoothGerm x ⧸ germFlatIdeal x) ≃ₐ[ℝ] PowerSeries ℝ :=
  (Ideal.quotientEquivAlgOfEq ℝ (ker_infJetAlgHom x).symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (infJetAlgHom_surjective x))

/-- Definitional characterization of `smoothGermQuotEquivInfJet`. -/
theorem smoothGermQuotEquivInfJet_def (x : ℝ) :
    smoothGermQuotEquivInfJet x =
      (Ideal.quotientEquivAlgOfEq ℝ (ker_infJetAlgHom x).symm).trans
        (Ideal.quotientKerAlgEquivOfSurjective (infJetAlgHom_surjective x)) := by
  rfl

/-- Applying `smoothGermQuotEquivInfJet x` to a quotient class yields `infJetAlgHom x P`. -/
@[simp]
theorem smoothGermQuotEquivInfJet_mk (x : ℝ) (P : smoothGerm x) :
    smoothGermQuotEquivInfJet x (Ideal.Quotient.mk (germFlatIdeal x) P) = infJetAlgHom x P := by
  rfl

/-- Order-`n` jet prolongation `j_x^n : C^∞_x →ₐ[ℝ] TruncatedPolynomial ℝ n` sending a smooth
germ to its order-`n` Taylor polynomial at `x`. -/
noncomputable def finJetAlgHom (x : ℝ) (n : ℕ) :
    smoothGerm x →ₐ[ℝ] TruncatedPolynomial ℝ n where
  toFun P := Filter.Germ.liftOn (P : Filter.Germ (𝓝 x) ℝ)
    (fun f ↦ TaylorJet.taylorJet n f x)
    (fun _ _ h ↦ TaylorJet.taylorJet_congr_of_eventuallyEq h)
  map_one' := TaylorJet.taylorJet_const n 1 x
  map_mul' P Q := by
    obtain ⟨f, hf, rfl⟩ := exists_rep_ofContDiffAt P
    obtain ⟨g, hg, rfl⟩ := exists_rep_ofContDiffAt Q
    exact TaylorJet.taylorJet_mul (hf.of_le (by simp)) (hg.of_le (by simp))
  map_zero' := by
    change TaylorJet.taylorJet n (fun _ ↦ 0) x = 0
    rw [TaylorJet.taylorJet_const, map_zero]
  map_add' P Q := by
    obtain ⟨f, hf, rfl⟩ := exists_rep_ofContDiffAt P
    obtain ⟨g, hg, rfl⟩ := exists_rep_ofContDiffAt Q
    exact TaylorJet.taylorJet_add (hf.of_le (by simp)) (hg.of_le (by simp))
  commutes' r := TaylorJet.taylorJet_const n r x

/-- Evaluating `finJetAlgHom x n` on `ofContDiffAt x f hf` yields `TaylorJet.taylorJet n f x`. -/
@[simp]
theorem finJetAlgHom_ofContDiffAt (x : ℝ) (n : ℕ) (f : ℝ → ℝ)
    (hf : ContDiffAt ℝ ∞ f x) :
    finJetAlgHom x n (ofContDiffAt x f hf) = TaylorJet.taylorJet n f x := by
  rfl

/-- Extracting the `k`-th coefficient of `finJetAlgHom x n P` yields `P^{(k)}(x) / k!` for
`k ≤ n` and `0` otherwise. -/
@[simp]
theorem coeff_finJetAlgHom (x : ℝ) (n : ℕ) (P : smoothGerm x) (k : ℕ) :
    TruncatedPolynomial.coeff k (finJetAlgHom x n P) =
      if k ≤ n then germIteratedDeriv k x P / (k ! : ℝ) else 0 := by
  obtain ⟨f, hf, rfl⟩ := exists_rep_ofContDiffAt P
  rw [finJetAlgHom_ofContDiffAt, TaylorJet.coeff_taylorJet, germIteratedDeriv_ofContDiffAt]

/-- `finJetAlgHom x n` maps `germCoord x` to `TruncatedPolynomial.eps ℝ n`. -/
@[simp]
theorem finJetAlgHom_germCoord (x : ℝ) (n : ℕ) :
    finJetAlgHom x n (germCoord x) = TruncatedPolynomial.eps ℝ n := by
  apply TruncatedPolynomial.ext
  intro k hk
  rw [coeff_finJetAlgHom, ite_eq_left_iff.mpr (fun h ↦ absurd hk h),
    germIteratedDeriv_germCoord, TruncatedPolynomial.coeff_eps]
  by_cases h1 : k = 1 <;> simp [h1, hk]
  omega

/-- Truncation compatibility for `finJetAlgHom`. -/
@[simp]
theorem truncMap_finJetAlgHom (x : ℝ) {m n : ℕ} (hmn : m ≤ n) (P : smoothGerm x) :
    TruncatedPolynomial.truncMap hmn (finJetAlgHom x n P) = finJetAlgHom x m P := by
  obtain ⟨f, hf, rfl⟩ := exists_rep_ofContDiffAt P
  exact TaylorJet.truncMap_taylorJet hmn f x

/-- The kernel of `finJetAlgHom x n` is `m_x^{n+1}`. -/
theorem ker_finJetAlgHom (x : ℝ) (n : ℕ) :
    RingHom.ker (finJetAlgHom x n).toRingHom = germMaximalIdeal x ^ (n + 1) := by
  ext P
  rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, TruncatedPolynomial.ext_iff,
    mem_germMaximalIdeal_pow_succ_iff]
  refine forall₂_congr fun k hk ↦ ?_
  have hfac : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [coeff_finJetAlgHom, ite_eq_left_iff.mpr (fun h ↦ absurd hk h),
    TruncatedPolynomial.coeff_zero, div_eq_zero_iff]
  simp [hfac]

/-- `finJetAlgHom x n : C^∞_x →ₐ[ℝ] TruncatedPolynomial ℝ n` is surjective. -/
theorem finJetAlgHom_surjective (x : ℝ) (n : ℕ) :
    Function.Surjective (finJetAlgHom x n) := by
  intro q
  let f : ℝ → ℝ := fun t ↦ q.eval (t - x)
  have hf_eval : ContDiff ℝ ∞ q.eval := by
    rw [funext (TruncatedPolynomial.eval_def q)]
    exact ContDiff.sum fun i _ ↦ contDiff_const.mul (contDiff_id.pow i.1)
  have hf : ContDiff ℝ ∞ f := hf_eval.comp (contDiff_id.sub contDiff_const)
  refine ⟨ofContDiffAt x f hf.contDiffAt, ?_⟩
  rw [finJetAlgHom_ofContDiffAt]
  apply TruncatedPolynomial.ext
  intro k hk
  rw [TaylorJet.coeff_taylorJet_of_le hk]
  have hshift := congrFun (iteratedDeriv_comp_sub_const k q.eval x) x
  have hfder : iteratedDeriv k f x = iteratedDeriv k q.eval 0 := by
    rw [show f = (fun t ↦ q.eval (t - x)) from rfl, hshift, sub_self]
  rw [hfder, ← TaylorJet.coeff_taylorJet_of_le hk, TaylorJet.taylorJet_eval]

/-- Canonical `ℝ`-algebra isomorphism `C^∞_x / m_x^{n+1} ≃ₐ[ℝ] TruncatedPolynomial ℝ n`. -/
noncomputable def smoothGermQuotEquivFinJet (x : ℝ) (n : ℕ) :
    (smoothGerm x ⧸ germMaximalIdeal x ^ (n + 1)) ≃ₐ[ℝ] TruncatedPolynomial ℝ n :=
  (Ideal.quotientEquivAlgOfEq ℝ (ker_finJetAlgHom x n).symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (finJetAlgHom_surjective x n))

/-- Definitional characterization of `smoothGermQuotEquivFinJet`. -/
theorem smoothGermQuotEquivFinJet_def (x : ℝ) (n : ℕ) :
    smoothGermQuotEquivFinJet x n =
      (Ideal.quotientEquivAlgOfEq ℝ (ker_finJetAlgHom x n).symm).trans
        (Ideal.quotientKerAlgEquivOfSurjective (finJetAlgHom_surjective x n)) := by
  rfl

/-- Applying `smoothGermQuotEquivFinJet x n` to a quotient class yields `finJetAlgHom x n P`. -/
@[simp]
theorem smoothGermQuotEquivFinJet_mk (x : ℝ) (n : ℕ) (P : smoothGerm x) :
    smoothGermQuotEquivFinJet x n (Ideal.Quotient.mk (germMaximalIdeal x ^ (n + 1)) P) =
      finJetAlgHom x n P := by
  rfl

private lemma coeff_ofCoeff_of_le {n k : ℕ} (hk : k ≤ n) (v : Fin (n + 1) → ℝ) :
    TruncatedPolynomial.coeff k (TruncatedPolynomial.ofCoeff v) =
      v ⟨k, Nat.lt_succ_of_le hk⟩ :=
  TruncatedPolynomial.coeff_ofCoeff_fin ⟨k, Nat.lt_succ_of_le hk⟩ v

/-- Canonical truncation `ℝ`-algebra homomorphism `PowerSeries ℝ →ₐ[ℝ] TruncatedPolynomial ℝ n`
identifying `J_x^n` with `J_x^∞ / μ_x^{n+1}`. -/
noncomputable def powerSeriesTruncHom (n : ℕ) :
    PowerSeries ℝ →ₐ[ℝ] TruncatedPolynomial ℝ n where
  toFun S := TruncatedPolynomial.ofCoeff fun i ↦ PowerSeries.coeff i.1 S
  map_one' := by
    apply TruncatedPolynomial.ext
    intro k hk
    rw [coeff_ofCoeff_of_le hk, TruncatedPolynomial.coeff_one]
    dsimp only
    rw [PowerSeries.coeff_one]
  map_mul' S T := by
    apply TruncatedPolynomial.ext
    intro k hk
    rw [coeff_ofCoeff_of_le hk, TruncatedPolynomial.coeff_mul_of_le hk, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun pq hpq ↦ ?_
    have hpq_sum := Finset.mem_antidiagonal.mp hpq
    rw [coeff_ofCoeff_of_le (by omega), coeff_ofCoeff_of_le (by omega)]
  map_zero' := by
    apply TruncatedPolynomial.ext
    intro k hk
    rw [coeff_ofCoeff_of_le hk, TruncatedPolynomial.coeff_zero]
    simp
  map_add' S T := by
    apply TruncatedPolynomial.ext
    intro k hk
    rw [coeff_ofCoeff_of_le hk, TruncatedPolynomial.coeff_add, coeff_ofCoeff_of_le hk,
      coeff_ofCoeff_of_le hk]
    simp
  commutes' r := by
    apply TruncatedPolynomial.ext
    intro k hk
    rw [coeff_ofCoeff_of_le hk, TruncatedPolynomial.coeff_algebraMap]
    dsimp only
    rw [PowerSeries.algebraMap_apply, PowerSeries.coeff_C]
    simp

/-- Definitional characterization of `powerSeriesTruncHom n`. -/
theorem powerSeriesTruncHom_def (n : ℕ) (S : PowerSeries ℝ) :
    powerSeriesTruncHom n S =
      TruncatedPolynomial.ofCoeff fun i : Fin (n + 1) ↦ PowerSeries.coeff i.1 S := by
  rfl

/-- Coefficient extraction after `powerSeriesTruncHom n`. -/
@[simp]
theorem coeff_powerSeriesTruncHom (n k : ℕ) (S : PowerSeries ℝ) :
    TruncatedPolynomial.coeff k (powerSeriesTruncHom n S) =
      if k ≤ n then PowerSeries.coeff k S else 0 := by
  rw [powerSeriesTruncHom_def, TruncatedPolynomial.coeff_ofCoeff]
  split_ifs <;> rfl

/-- `powerSeriesTruncHom n` sends `PowerSeries.X` to `TruncatedPolynomial.eps ℝ n`. -/
@[simp]
theorem powerSeriesTruncHom_X (n : ℕ) :
    powerSeriesTruncHom n (PowerSeries.X : PowerSeries ℝ) = TruncatedPolynomial.eps ℝ n := by
  apply TruncatedPolynomial.ext
  intro k hk
  rw [coeff_powerSeriesTruncHom, ite_eq_left_iff.mpr (fun h ↦ absurd hk h),
    PowerSeries.coeff_X, TruncatedPolynomial.coeff_eps]
  by_cases h1 : k = 1 <;> simp [h1, hk]
  omega

/-- Compatibility `powerSeriesTruncHom n ∘ infJetAlgHom x = finJetAlgHom x n`. -/
@[simp]
theorem powerSeriesTruncHom_infJetAlgHom (n : ℕ) (x : ℝ) (P : smoothGerm x) :
    powerSeriesTruncHom n (infJetAlgHom x P) = finJetAlgHom x n P := by
  apply TruncatedPolynomial.ext
  intro k hk
  rw [coeff_powerSeriesTruncHom, ite_eq_left_iff.mpr (fun h ↦ absurd hk h),
    coeff_infJetAlgHom, coeff_finJetAlgHom, ite_eq_left_iff.mpr (fun h ↦ absurd hk h)]

/-- `powerSeriesTruncHom n` is surjective. -/
theorem powerSeriesTruncHom_surjective (n : ℕ) :
    Function.Surjective (powerSeriesTruncHom n) := by
  intro q
  refine ⟨PowerSeries.mk fun k ↦ TruncatedPolynomial.coeff k q, ?_⟩
  apply TruncatedPolynomial.ext
  intro k hk
  rw [coeff_powerSeriesTruncHom, ite_eq_left_iff.mpr (fun h ↦ absurd hk h), PowerSeries.coeff_mk]

/-- The kernel of `powerSeriesTruncHom n` is `(X^{n+1})`. -/
theorem ker_powerSeriesTruncHom (n : ℕ) :
    RingHom.ker (powerSeriesTruncHom n).toRingHom =
      Ideal.span {(PowerSeries.X : PowerSeries ℝ) ^ (n + 1)} := by
  ext S
  rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, TruncatedPolynomial.ext_iff,
    Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff]
  constructor
  · intro h k hk
    have hk' : k ≤ n := Nat.lt_succ_iff.mp hk
    have h' := h k hk'
    rw [coeff_powerSeriesTruncHom, ite_eq_left_iff.mpr (fun hnot ↦ absurd hk' hnot),
      TruncatedPolynomial.coeff_zero] at h'
    exact h'
  · intro h k hk
    rw [coeff_powerSeriesTruncHom, ite_eq_left_iff.mpr (fun hnot ↦ absurd hk hnot),
      TruncatedPolynomial.coeff_zero]
    exact h k (Nat.lt_succ_of_le hk)

/-- Canonical `ℝ`-algebra isomorphism
`PowerSeries ℝ ⧸ (X^{n+1}) ≃ₐ[ℝ] TruncatedPolynomial ℝ n`. -/
noncomputable def powerSeriesQuotEquivTruncatedPolynomial (n : ℕ) :
    (PowerSeries ℝ ⧸ Ideal.span {(PowerSeries.X : PowerSeries ℝ) ^ (n + 1)}) ≃ₐ[ℝ]
      TruncatedPolynomial ℝ n :=
  (Ideal.quotientEquivAlgOfEq ℝ (ker_powerSeriesTruncHom n).symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (powerSeriesTruncHom_surjective n))

/-- Definitional characterization of `powerSeriesQuotEquivTruncatedPolynomial`. -/
theorem powerSeriesQuotEquivTruncatedPolynomial_def (n : ℕ) :
    powerSeriesQuotEquivTruncatedPolynomial n =
      (Ideal.quotientEquivAlgOfEq ℝ (ker_powerSeriesTruncHom n).symm).trans
        (Ideal.quotientKerAlgEquivOfSurjective (powerSeriesTruncHom_surjective n)) := by
  rfl

/-- Applying `powerSeriesQuotEquivTruncatedPolynomial n` to a quotient class yields
`powerSeriesTruncHom n S`. -/
@[simp]
theorem powerSeriesQuotEquivTruncatedPolynomial_mk (n : ℕ) (S : PowerSeries ℝ) :
    powerSeriesQuotEquivTruncatedPolynomial n
        (Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries ℝ) ^ (n + 1)}) S) =
      powerSeriesTruncHom n S := by
  rfl

/-! ### 3. Reduced jets `j_x^∞(f)`, `j_x^n(f)`, cones, and Borel realization -/

/-- The reduced infinite jet `j^∞_x(f) ∈ ℝ^ℕ` with `k`-th component `f^{(k)}(x)`. -/
noncomputable def reducedInfJet (x : ℝ) (f : ℝ → ℝ) (k : ℕ) : ℝ :=
  iteratedDeriv k f x

/-- Definitional characterization of `reducedInfJet`. -/
theorem reducedInfJet_def (x : ℝ) (f : ℝ → ℝ) :
    reducedInfJet x f = fun k ↦ iteratedDeriv k f x := by
  rfl

/-- Componentwise evaluation of `reducedInfJet`. -/
@[simp]
theorem reducedInfJet_apply (x : ℝ) (f : ℝ → ℝ) (k : ℕ) :
    reducedInfJet x f k = iteratedDeriv k f x := by
  rfl

/-- The `0`-th component of `reducedInfJet x f` is `f x`. -/
theorem reducedInfJet_zero (x : ℝ) (f : ℝ → ℝ) :
    reducedInfJet x f 0 = f x := by
  rw [reducedInfJet_apply, iteratedDeriv_zero]

/-- `reducedInfJet x` depends only on the germ of `f` at `x`. -/
theorem reducedInfJet_congr_of_eventuallyEq {x : ℝ} {f g : ℝ → ℝ} (h : f =ᶠ[𝓝 x] g) :
    reducedInfJet x f = reducedInfJet x g :=
  funext fun k ↦ h.iteratedDeriv_eq k

/-- The reduced `n`-th order jet `j^n_x(f) ∈ ℝ^{n+1}` with components `f^{(k)}(x)` for
`k = 0, ..., n`. -/
noncomputable def reducedFinJet (n : ℕ) (x : ℝ) (f : ℝ → ℝ) : Fin (n + 1) → ℝ :=
  fun k ↦ iteratedDeriv k.1 f x

/-- Definitional characterization of `reducedFinJet`. -/
theorem reducedFinJet_def (n : ℕ) (x : ℝ) (f : ℝ → ℝ) :
    reducedFinJet n x f = fun k ↦ iteratedDeriv k.1 f x := by
  rfl

/-- Componentwise evaluation of `reducedFinJet`. -/
@[simp]
theorem reducedFinJet_apply (n : ℕ) (x : ℝ) (f : ℝ → ℝ) (k : Fin (n + 1)) :
    reducedFinJet n x f k = iteratedDeriv k.1 f x := by
  rfl

/-- Truncating the reduced infinite jet `j^∞_x(f)` to order `n` gives `j^n_x(f)`. -/
@[simp]
theorem truncJet_reducedInfJet (n : ℕ) (x : ℝ) (f : ℝ → ℝ) :
    truncJet n (reducedInfJet x f) = reducedFinJet n x f := by
  ext k
  rw [truncJet_apply, reducedInfJet_apply, reducedFinJet_apply]

/-- `reducedFinJet n x` depends only on the germ of `f` at `x`. -/
theorem reducedFinJet_congr_of_eventuallyEq (n : ℕ) {x : ℝ} {f g : ℝ → ℝ} (h : f =ᶠ[𝓝 x] g) :
    reducedFinJet n x f = reducedFinJet n x g :=
  funext fun k ↦ h.iteratedDeriv_eq k.1

/-- The positive jet cone `ℝ_0^{n+1} = {w ∈ ℝ^{n+1} | w_0 > 0}`. -/
def posJetFinCone (n : ℕ) : Set (Fin (n + 1) → ℝ) :=
  { w : Fin (n + 1) → ℝ | 0 < w 0 }

/-- Membership in `posJetFinCone n`. -/
@[simp]
theorem mem_posJetFinCone_iff (n : ℕ) (w : Fin (n + 1) → ℝ) :
    w ∈ posJetFinCone n ↔ 0 < w 0 := by
  rfl

/-- The infinite positive jet cone `ℝ_0^ℕ = {w ∈ ℝ^ℕ | w_0 > 0}`. -/
def posJetInfCone : Set (ℕ → ℝ) :=
  { w : ℕ → ℝ | 0 < w 0 }

/-- Membership in `posJetInfCone`. -/
@[simp]
theorem mem_posJetInfCone_iff (w : ℕ → ℝ) :
    w ∈ posJetInfCone ↔ 0 < w 0 := by
  rfl

/-- Truncation sends `posJetInfCone` into `posJetFinCone n`. -/
theorem truncJet_mem_posJetFinCone {w : ℕ → ℝ} (hw : w ∈ posJetInfCone) (n : ℕ) :
    truncJet n w ∈ posJetFinCone n := by
  rw [mem_posJetFinCone_iff, truncJet_apply]
  exact hw

/-- A positive potential `Φ : SmoothPosPotential` has `j^∞_x(Φ) ∈ ℝ_0^ℕ`. -/
theorem reducedInfJet_mem_posJetInfCone (Φ : SmoothPosPotential) (x : ℝ) :
    reducedInfJet x Φ.1 ∈ posJetInfCone := by
  rw [mem_posJetInfCone_iff, reducedInfJet_zero]
  exact Φ.2.pos x

/-- A positive potential `Φ : SmoothPosPotential` has `j^n_x(Φ) ∈ ℝ_0^{n+1}`. -/
theorem reducedFinJet_mem_posJetFinCone (Φ : SmoothPosPotential) (n : ℕ) (x : ℝ) :
    reducedFinJet n x Φ.1 ∈ posJetFinCone n := by
  rw [mem_posJetFinCone_iff, reducedFinJet_apply, Fin.val_zero, iteratedDeriv_zero]
  exact Φ.2.pos x

/-- Linear isomorphism `PowerSeries ℝ ≃ₗ[ℝ] (ℕ → ℝ)` extracting reduced coefficients
`S ↦ (k ↦ k! * S_k)`. -/
noncomputable def infJetToReducedEquiv : PowerSeries ℝ ≃ₗ[ℝ] (ℕ → ℝ) where
  toFun S k := (k ! : ℝ) * PowerSeries.coeff k S
  invFun w := PowerSeries.mk fun k ↦ w k / (k ! : ℝ)
  map_add' S T := funext fun k ↦ by simp [mul_add]
  map_smul' c S := funext fun k ↦ by simp [smul_eq_mul]; ring
  left_inv S := by
    ext k
    have hfac : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    simp only [PowerSeries.coeff_mk]
    field_simp
  right_inv w := funext fun k ↦ by
    have hfac : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    simp only [PowerSeries.coeff_mk]
    field_simp

/-- Evaluation of `infJetToReducedEquiv`. -/
@[simp]
theorem infJetToReducedEquiv_apply (S : PowerSeries ℝ) (k : ℕ) :
    infJetToReducedEquiv S k = (k ! : ℝ) * PowerSeries.coeff k S := by
  rfl

/-- Evaluation of `infJetToReducedEquiv.symm`. -/
@[simp]
theorem infJetToReducedEquiv_symm_apply (w : ℕ → ℝ) :
    infJetToReducedEquiv.symm w = PowerSeries.mk fun k ↦ w k / (k ! : ℝ) := by
  rfl

/-- Linear isomorphism `TruncatedPolynomial ℝ n ≃ₗ[ℝ] (Fin (n + 1) → ℝ)` extracting reduced
coefficients `q ↦ (k ↦ k! * coeff k q)`. -/
noncomputable def finJetToReducedEquiv (n : ℕ) :
    TruncatedPolynomial ℝ n ≃ₗ[ℝ] (Fin (n + 1) → ℝ) where
  toFun q k := ((k.1)! : ℝ) * TruncatedPolynomial.coeff k.1 q
  invFun w := TruncatedPolynomial.ofCoeff fun k ↦ w k / ((k.1)! : ℝ)
  map_add' q r := funext fun k ↦ by simp [mul_add]
  map_smul' c q := funext fun k ↦ by simp [smul_eq_mul]; ring
  left_inv q := by
    apply TruncatedPolynomial.ext
    intro k hk
    have hfac : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    rw [coeff_ofCoeff_of_le hk]
    dsimp only
    field_simp
  right_inv w := funext fun k ↦ by
    have hfac : ((k.1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k.1)
    dsimp only
    rw [TruncatedPolynomial.coeff_ofCoeff_fin]
    field_simp

/-- Evaluation of `finJetToReducedEquiv n`. -/
@[simp]
theorem finJetToReducedEquiv_apply (n : ℕ) (q : TruncatedPolynomial ℝ n) (k : Fin (n + 1)) :
    finJetToReducedEquiv n q k = ((k.1)! : ℝ) * TruncatedPolynomial.coeff k.1 q := by
  rfl

/-- Evaluation of `(finJetToReducedEquiv n).symm`. -/
@[simp]
theorem finJetToReducedEquiv_symm_apply (n : ℕ) (w : Fin (n + 1) → ℝ) :
    (finJetToReducedEquiv n).symm w =
      TruncatedPolynomial.ofCoeff fun k ↦ w k / ((k.1)! : ℝ) := by
  rfl

/-- Compatibility between `infJetToReducedEquiv`, `infJetAlgHom`, and `reducedInfJet`. -/
@[simp]
theorem infJetToReducedEquiv_infJetAlgHom_ofContDiffAt (x : ℝ) (f : ℝ → ℝ)
    (hf : ContDiffAt ℝ ∞ f x) :
    infJetToReducedEquiv (infJetAlgHom x (ofContDiffAt x f hf)) = reducedInfJet x f := by
  ext k
  have hfac : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [infJetToReducedEquiv_apply, coeff_infJetAlgHom, germIteratedDeriv_ofContDiffAt,
    reducedInfJet_apply]
  field_simp

/-- Compatibility between `finJetToReducedEquiv`, `TaylorJet.taylorJet`, and `reducedFinJet`. -/
@[simp]
theorem finJetToReducedEquiv_taylorJet (n : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    finJetToReducedEquiv n (TaylorJet.taylorJet n f x) = reducedFinJet n x f := by
  ext k
  have hfac : ((k.1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k.1)
  have hkn : k.1 ≤ n := Nat.lt_succ_iff.mp k.2
  rw [finJetToReducedEquiv_apply, TaylorJet.coeff_taylorJet_of_le hkn, reducedFinJet_apply]
  field_simp

/-- Compatibility between `finJetToReducedEquiv`, `finJetAlgHom`, and `reducedFinJet`. -/
theorem finJetToReducedEquiv_finJetAlgHom_ofContDiffAt (n : ℕ) (x : ℝ) (f : ℝ → ℝ)
    (hf : ContDiffAt ℝ ∞ f x) :
    finJetToReducedEquiv n (finJetAlgHom x n (ofContDiffAt x f hf)) = reducedFinJet n x f := by
  rw [finJetAlgHom_ofContDiffAt, finJetToReducedEquiv_taylorJet]

/-- Truncation commutes with the reduced jet identifications `infJetToReducedEquiv` and
`finJetToReducedEquiv n`. -/
@[simp]
theorem truncJet_infJetToReducedEquiv (n : ℕ) (S : PowerSeries ℝ) :
    truncJet n (infJetToReducedEquiv S) = finJetToReducedEquiv n (powerSeriesTruncHom n S) := by
  ext k
  have hkn : k.1 ≤ n := Nat.lt_succ_iff.mp k.2
  rw [truncJet_apply, infJetToReducedEquiv_apply, finJetToReducedEquiv_apply,
    coeff_powerSeriesTruncHom, ite_eq_left_iff.mpr (fun h ↦ absurd hkn h)]

/-- **1D Borel realization at an arbitrary point `x : ℝ`**: every sequence `w : ℕ → ℝ` is
realized as `reducedInfJet x f` for a globally smooth function `f : ℝ → ℝ`. -/
theorem exists_contDiff_reducedInfJet_eq (x : ℝ) (w : ℕ → ℝ) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ reducedInfJet x f = w := by
  obtain ⟨g, hg, hder⟩ := ContDiff.exists_contDiff_iteratedDeriv_zero w
  refine ⟨fun t ↦ g (t - x), hg.comp (contDiff_id.sub contDiff_const), ?_⟩
  ext k
  have hshift := congrFun (iteratedDeriv_comp_sub_const k g x) x
  rw [reducedInfJet_apply, hshift, sub_self, hder k]

/-- **Positive-cone Borel realization**: every infinite sequence `w : ℕ → ℝ` with `w 0 > 0`
(`w ∈ ℝ_0^ℕ`) is realized as `reducedInfJet x Φ.1` for a globally smooth everywhere-positive
potential `Φ : SmoothPosPotential`. -/
theorem exists_smoothPosPotential_reducedInfJet_eq (x : ℝ) {w : ℕ → ℝ} (hw : 0 < w 0) :
    ∃ Φ : SmoothPosPotential, reducedInfJet x Φ.1 = w := by
  obtain ⟨f, hf, hfw⟩ := exists_contDiff_reducedInfJet_eq x w
  have hfx : 0 < f x := by
    have h0 := congrFun hfw 0
    rw [reducedInfJet_zero] at h0
    rwa [h0]
  let U : Set ℝ := { y : ℝ | 0 < f y }
  have hU : IsOpen U := isOpen_lt continuous_const hf.continuous
  have hxU : x ∈ U := hfx
  obtain ⟨ψ, hψ_smooth, hψ_range, hψ_one, -, hψ_supp⟩ :=
    isCompact_singleton.exists_contDiff_cutoff_eventuallyEq_one hU
      (Set.singleton_subset_iff.mpr hxU)
  let Φfun : ℝ → ℝ := fun y ↦ ψ y * f y + (1 - ψ y) * w 0
  have hΦ_smooth : ContDiff ℝ ∞ Φfun :=
    (hψ_smooth.mul hf).add ((contDiff_const.sub hψ_smooth).mul contDiff_const)
  have hΦ_pos : ∀ y : ℝ, 0 < Φfun y := fun y ↦ by
    have h01 : ψ y ∈ Set.Icc (0 : ℝ) 1 := hψ_range (Set.mem_range_self y)
    by_cases hψ0 : ψ y = 0
    · simpa [Φfun, hψ0] using hw
    · have hyU : y ∈ U := hψ_supp (subset_tsupport ψ (Function.mem_support.mpr hψ0))
      have hψ_pos : 0 < ψ y := lt_of_le_of_ne h01.1 (Ne.symm hψ0)
      have hterm1 : 0 < ψ y * f y := mul_pos hψ_pos hyU
      have hterm2 : 0 ≤ (1 - ψ y) * w 0 := mul_nonneg (sub_nonneg.mpr h01.2) hw.le
      exact add_pos_of_pos_of_nonneg hterm1 hterm2
  refine ⟨⟨Φfun, (isSmoothPosPotential_def Φfun).mpr ⟨hΦ_smooth, hΦ_pos⟩⟩, ?_⟩
  have hev : Φfun =ᶠ[𝓝 x] f := by
    filter_upwards [hψ_one x (Set.mem_singleton x)] with y hy
    simp [Φfun, hy]
  exact (reducedInfJet_congr_of_eventuallyEq hev).trans hfw

/-- Finite positive-cone Borel realization: every finite jet `w : Fin (n + 1) → ℝ` with
`0 < w 0` is realized as `reducedFinJet n x Φ.1` for some `Φ : SmoothPosPotential`. -/
theorem exists_smoothPosPotential_reducedFinJet_eq (n : ℕ) (x : ℝ) {w : Fin (n + 1) → ℝ}
    (hw : 0 < w 0) :
    ∃ Φ : SmoothPosPotential, reducedFinJet n x Φ.1 = w := by
  have h0 : 0 < liftJet w 0 := by
    rw [liftJet_of_le w (Nat.zero_le n)]
    exact hw
  obtain ⟨Φ, hΦ⟩ := exists_smoothPosPotential_reducedInfJet_eq x h0
  refine ⟨Φ, ?_⟩
  rw [← truncJet_reducedInfJet, hΦ, truncJet_liftJet]

end Papers.arxiv_2211_10610
