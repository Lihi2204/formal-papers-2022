/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalPapers Contributors
-/

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omar Alrabiah, Eshan Chattopadhyay, Jesse
   Goodman, Xin Li, and João Ribeiro, "Low-Degree Polynomials Extract From Local Sources",
   lipics-icalp-2022-10, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2022.10. Original paper
   copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.lipics_icalp_2022_10.Defs
public import Papers.lipics_icalp_2022_10.ReedMullerBias
public import Papers.lipics_icalp_2022_10.ReedMullerConcentrate
public import Papers.lipics_icalp_2022_10.UpperBound
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Logb
import CslibFrontier.Foundations.BooleanAnalysis.LowDegree.Dimension
import CslibFrontier.Foundations.Data.BitString.AffineSubspace
import CslibFrontier.Foundations.Data.BitString.ZModTwo
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tightness of the Affine Lower Bound (`Theorem 3`)

Formalizes `theorem_3_tightness`: there exist universal constants `C, c > 0` such that for all
`n, r, d : ℕ`, there exists a degree-`≤ r` polynomial `g` over `𝔽₂` that is a
`2^(-c k / r)`-extractor for all `d`-local affine sources of dimension
`k ≥ C r (d n log₂ n)^(1/r)`.
-/

public section

namespace Papers.lipics_icalp_2022_10

open Cslib Cslib.BitString Cslib.Probability Cslib.Probability.PMF Cslib.AffineDisperser.Li
open Finset Module

private lemma restrictAffine_mem_lowDegree {n k r : ℕ} (x₀ : BitString n)
    (v : Fin k → BitString n) (P : lowDegree (ZMod 2) (Fin n) r) :
    (fun y : BitString k => P.1 (x₀ + ∑ j : Fin k, if y j then v j else 0)) ∈
      lowDegree (ZMod 2) (Fin k) r := by
  let φ : BitString k → BitString n := fun y =>
    x₀ + ∑ j : Fin k, if y j then v j else 0
  have hcoord : ∀ i : Fin n,
      (fun y : BitString k => bitVal (ZMod 2) (φ y i)) ∈ lowDegree (ZMod 2) (Fin k) 1 := by
    intro i
    have hfun : (fun y : BitString k => bitVal (ZMod 2) (φ y i)) =
        (fun _ => bitVal (ZMod 2) (x₀ i)) +
          ∑ j : Fin k, bitVal (ZMod 2) (v j i) •
            (fun y => bitVal (ZMod 2) (y j)) := by
      funext y
      simp only [φ, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [← bitEquiv_symm_apply, Bool.add_eq_xor]
      have hif (c : Bool) (w : BitString n) :
          (if c = true then w else 0) i = if c = true then w i else false := by
        cases c <;> rfl
      simp_rw [hif]
      have hxor : bitEquiv.symm (x₀ i ^^ ∑ j : Fin k, if y j then v j i else false) =
          bitEquiv.symm (x₀ i) +
            ∑ j : Fin k, bitEquiv.symm (if y j then v j i else false) := by
        rw [← Bool.add_eq_xor, map_add, map_sum]
      rw [hxor, bitEquiv_symm_apply]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [bitEquiv_symm_apply]
      cases y j <;> simp [bitVal]
    rw [hfun]
    exact Submodule.add_mem _ (const_mem_lowDegree 1 _)
      (sum_mem_lowDegree Finset.univ fun j _ =>
        Submodule.smul_mem _ _ (bitVal_mem_lowDegree j))
  obtain ⟨f, hf⟩ := P
  change (fun y : BitString k => f (φ y)) ∈ lowDegree (ZMod 2) (Fin k) r
  rw [lowDegree] at hf
  induction hf using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨S, hSr, rfl⟩ := hu
    have hprod : (fun y : BitString k => monomial (ZMod 2) S (φ y)) =
        ∏ i ∈ S, (fun y => bitVal (ZMod 2) (φ y i)) := by
      funext y; simp [monomial, Finset.prod_apply]
    rw [hprod]
    exact lowDegree_mono (by simpa using Nat.mul_le_mul_right 1 hSr)
      (prod_mem_lowDegree S fun i _ => hcoord i)
  | zero => exact (lowDegree (ZMod 2) (Fin k) r).zero_mem
  | add u₁ u₂ _ _ ih1 ih2 => exact (lowDegree (ZMod 2) (Fin k) r).add_mem ih1 ih2
  | smul c u _ ih => exact (lowDegree (ZMod 2) (Fin k) r).smul_mem c ih

private lemma restrictAffine_surjective {n k r : ℕ} (x₀ : BitString n)
    (v : Fin k → BitString n) (hli : LinearIndependent Bool v) :
    Function.Surjective (fun P : lowDegree (ZMod 2) (Fin n) r =>
      (⟨fun y : BitString k => P.1 (x₀ + ∑ j : Fin k, if y j then v j else 0),
        restrictAffine_mem_lowDegree x₀ v P⟩ : lowDegree (ZMod 2) (Fin k) r)) := by
  classical
  let vZ : Fin k → (Fin n → ZMod 2) := fun j i => bitVal (ZMod 2) (v j i)
  have hliZ : LinearIndependent (ZMod 2) vZ := by
    rw [Fintype.linearIndependent_iff]
    intro g hg j
    have hgB : ∑ j' : Fin k, bitEquiv (g j') • v j' = 0 := by
      funext i
      have hgi := congrFun hg i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hgi ⊢
      have hmap := congrArg bitEquiv hgi
      rw [map_zero, map_sum] at hmap
      convert hmap using 1
      refine Finset.sum_congr rfl fun j' _ => ?_
      rw [map_mul]
      congr 1
      have hbv : vZ j' i = bitEquiv.symm (v j' i) := (bitEquiv_symm_apply _).symm
      rw [hbv, bitEquiv.apply_symm_apply]
    have hcoeff : bitEquiv (g j) = false := (Fintype.linearIndependent_iff.mp hli) _ hgB j
    simpa using congrArg bitEquiv.symm hcoeff
  let S := Submodule.span (ZMod 2) (Set.range vZ)
  obtain ⟨T, hST⟩ := Submodule.exists_isCompl S
  let B := Basis.span hliZ
  let proj : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin k → ZMod 2) :=
    LinearMap.ofIsCompl hST B.equivFun.toLinearMap 0
  have hproj_vZ : ∀ j' j : Fin k, proj (vZ j') j = if j' = j then 1 else 0 := by
    intro j' j
    have hmem : vZ j' ∈ S := Submodule.subset_span ⟨j', rfl⟩
    change proj (⟨vZ j', hmem⟩ : S) j = _
    have hBeq : (⟨vZ j', hmem⟩ : S) = B j' := (Basis.span_apply hliZ j').symm
    rw [LinearMap.ofIsCompl_apply_left, hBeq]
    simp only [LinearEquiv.coe_toLinearMap, Basis.equivFun_apply, Basis.repr_self]
    by_cases hjj : j' = j <;> simp [hjj]
  let φ : BitString k → BitString n := fun y =>
    x₀ + ∑ j : Fin k, if y j then v j else 0
  let ell (j : Fin k) (x : BitString n) : ZMod 2 :=
    proj (fun i => bitVal (ZMod 2) (x i)) j - proj (fun i => bitVal (ZMod 2) (x₀ i)) j
  have hell_eval : ∀ j : Fin k, ∀ y : BitString k, ell j (φ y) = bitVal (ZMod 2) (y j) := by
    intro j y
    have hvec : (fun i : Fin n => bitVal (ZMod 2) (φ y i)) =
        (fun i => bitVal (ZMod 2) (x₀ i)) +
          ∑ j' : Fin k, bitVal (ZMod 2) (y j') • vZ j' := by
      funext i
      simp only [φ, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vZ]
      rw [← bitEquiv_symm_apply, Bool.add_eq_xor]
      have hif (c : Bool) (w : BitString n) :
          (if c = true then w else 0) i = if c = true then w i else false := by
        cases c <;> rfl
      simp_rw [hif]
      have hxor : bitEquiv.symm (x₀ i ^^ ∑ j' : Fin k, if y j' then v j' i else false) =
          bitEquiv.symm (x₀ i) +
            ∑ j' : Fin k, bitEquiv.symm (if y j' then v j' i else false) := by
        rw [← Bool.add_eq_xor, map_add, map_sum]
      rw [hxor, bitEquiv_symm_apply]
      congr 1
      refine Finset.sum_congr rfl fun j' _ => ?_
      rw [bitEquiv_symm_apply]
      cases y j' <;> simp [bitVal]
    dsimp only [ell]
    rw [hvec, map_add, map_sum, Pi.add_apply, Finset.sum_apply, add_sub_cancel_left]
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, hproj_vZ]
    simp
  have hell_deg : ∀ j : Fin k, ell j ∈ lowDegree (ZMod 2) (Fin n) 1 := by
    intro j
    let f_lin : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
      (LinearMap.proj j).comp proj
    have hsum_lin : ∀ w : Fin n → ZMod 2,
        f_lin w = ∑ i : Fin n, w i * f_lin (Pi.single i 1) := fun w => by
      have hw : w = ∑ i : Fin n, w i • Pi.single i (1 : ZMod 2) := by
        funext i'; simp [Pi.single_apply]
      conv_lhs => rw [hw, map_sum]
      refine Finset.sum_congr rfl fun i _ => by simp [smul_eq_mul]
    have hell_eq : ell j =
        (∑ i : Fin n, f_lin (Pi.single i 1) • (fun x : BitString n => bitVal (ZMod 2) (x i))) -
          fun _ => proj (fun i => bitVal (ZMod 2) (x₀ i)) j := by
      funext x
      simp only [ell, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      change f_lin (fun i => bitVal (ZMod 2) (x i)) - _ = _
      rw [hsum_lin]
      congr 1
      refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [hell_eq]
    exact Submodule.sub_mem _
      (sum_mem_lowDegree Finset.univ fun i _ =>
        Submodule.smul_mem _ _ (bitVal_mem_lowDegree i))
      (const_mem_lowDegree 1 _)
  intro Q
  let c := (monoEquiv r k).symm Q
  let P_fn : BitString n → ZMod 2 := fun x =>
    ∑ U : {U : Finset (Fin k) // #U ≤ r}, c U • ∏ j ∈ U.1, ell j x
  have hP_deg : P_fn ∈ lowDegree (ZMod 2) (Fin n) r := by
    have hP_eq : P_fn =
        ∑ U : {U : Finset (Fin k) // #U ≤ r}, c U • (∏ j ∈ U.1, ell j) := by
      funext x; simp [P_fn, Finset.sum_apply, Finset.prod_apply]
    rw [hP_eq]
    refine sum_mem_lowDegree Finset.univ fun U _ => Submodule.smul_mem _ _ ?_
    exact lowDegree_mono (by simpa using U.2) (prod_mem_lowDegree U.1 fun j _ => hell_deg j)
  refine ⟨⟨P_fn, hP_deg⟩, Subtype.ext (funext fun y => ?_)⟩
  have hQ : Q = monoEquiv r k c := ((monoEquiv r k).apply_symm_apply Q).symm
  conv_rhs => rw [hQ]
  rw [monoEquiv_apply]
  simp only [P_fn, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, monomial]
  refine Finset.sum_congr rfl fun U _ => ?_
  congr 1
  exact Finset.prod_congr rfl fun j _ => hell_eval j y

private lemma uniformAffine_eq_map_generator {n k : ℕ}
    (A : AffineSubspace Bool (BitString n)) (hAne : (A : Set (BitString n)).Nonempty)
    (x₀ : BitString n) (hx₀ : x₀ ∈ A) (v : Fin k → BitString n)
    (hli : LinearIndependent Bool v) (hspan : Submodule.span Bool (Set.range v) = A.direction) :
    uniformAffine A hAne =
      (PMF.uniformOfFintype (BitString k)).map
        (fun y : BitString k => x₀ + ∑ j : Fin k, if y j then v j else 0) := by
  classical
  let g : BitString k → BitString n := fun y => x₀ + ∑ j : Fin k, if y j then v j else 0
  have hfinrank : finrank Bool A.direction = k := by
    rw [← hspan, finrank_span_eq_card hli, Fintype.card_fin]
  have hcardA : (Set.toFinite (A : Set (BitString n))).toFinset.card = 2 ^ k := by
    rw [card_affineSubspace_toFinset A hAne, hfinrank]
  have hg_mem : ∀ y : BitString k, g y ∈ A := fun y => by
    have hsum_mem : (∑ j : Fin k, if y j then v j else 0) ∈ A.direction := by
      rw [← hspan]
      refine Submodule.sum_mem _ fun j _ => ?_
      split_ifs
      · exact Submodule.subset_span ⟨j, rfl⟩
      · exact (Submodule.span Bool (Set.range v)).zero_mem
    have := AffineSubspace.vadd_mem_of_mem_direction hsum_mem hx₀
    simpa only [vadd_eq_add, add_comm _ x₀] using this
  have hg_inj : Function.Injective g := by
    intro y₁ y₂ heq
    have hdiff : (∑ j : Fin k, (if y₁ j then v j else 0) -
        ∑ j : Fin k, (if y₂ j then v j else 0)) = 0 := by
      have : x₀ + ∑ j : Fin k, (if y₁ j then v j else 0) =
          x₀ + ∑ j : Fin k, (if y₂ j then v j else 0) := heq
      rw [add_left_cancel_iff] at this
      rw [this, sub_self]
    have hbool (y₁ y₂ w : Bool) :
        (if y₁ = true then w else (0 : Bool)) - (if y₂ = true then w else (0 : Bool)) =
          (y₁ != y₂) * w := by
      cases y₁ <;> cases y₂ <;> cases w <;> decide
    have hlin : ∑ j : Fin k, (y₁ j != y₂ j) • v j = 0 := by
      rw [← hdiff]
      funext i
      rw [Finset.sum_apply, Pi.sub_apply, Finset.sum_apply, Finset.sum_apply,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Pi.smul_apply, smul_eq_mul, ← hbool (y₁ j) (y₂ j) (v j i)]
      cases y₁ j <;> cases y₂ j <;> rfl
    have hcoeff := linearIndependent_iff.mp hli
      (Finsupp.onFinset Finset.univ (fun j => y₁ j != y₂ j) (fun _ _ => Finset.mem_univ _))
      (by simpa [Finsupp.linearCombination_apply, Finsupp.sum_fintype] using hlin)
    funext j
    have hj := congrFun (congrArg DFunLike.coe hcoeff) j
    simp only [Finsupp.onFinset_apply, Finsupp.coe_zero, Pi.zero_apply] at hj
    cases hy1 : y₁ j <;> cases hy2 : y₂ j <;> simp_all
  ext x
  by_cases hx : x ∈ A
  · have hsurj : ∃ y : BitString k, g y = x := by
      let Sfin := (Set.toFinite (A : Set (BitString n))).toFinset
      have himg_sub : Finset.univ.image g ⊆ Sfin := by
        rintro z hz
        obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hz
        exact (Set.Finite.mem_toFinset _).mpr (hg_mem y)
      have hcard_eq : (Finset.univ.image g).card = Sfin.card := by
        rw [Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_fun,
          Fintype.card_bool, Fintype.card_fin, hcardA]
      have himg_eq := Finset.eq_of_subset_of_card_le himg_sub hcard_eq.ge
      have hxfin : x ∈ Finset.univ.image g := himg_eq ▸ (Set.Finite.mem_toFinset _).mpr hx
      obtain ⟨y, _, hy⟩ := Finset.mem_image.mp hxfin
      exact ⟨y, hy⟩
    obtain ⟨y₀, hy₀⟩ := hsurj
    rw [uniformAffine_apply]
    simp only [hx, ite_true, PMF.map_apply]
    rw [tsum_eq_single y₀]
    · have hy₀' : x = x₀ + ∑ j : Fin k, if y₀ j = true then v j else 0 := hy₀.symm
      simp [hy₀', PMF.uniformOfFintype_apply, hfinrank]
    · intro y hy
      have hne : ¬x = x₀ + ∑ j : Fin k, if y j = true then v j else 0 :=
        fun h => hy (hg_inj (hy₀.trans h)).symm
      simp [hne]
  · have hnot : ∀ y, g y ≠ x := fun y h => hx (h ▸ hg_mem y)
    rw [uniformAffine_apply]
    simp only [hx, ite_false, PMF.map_apply, tsum_fintype]
    symm
    refine Finset.sum_eq_zero fun y _ => ?_
    have hnot' : ¬x = x₀ + ∑ j : Fin k, if y j = true then v j else 0 := (hnot y).symm
    simp [hnot']

private lemma theorem_3_tightness_main {n r d : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ d) (hr : 1 ≤ r) :
    ∃ g : MvPolynomial (Fin n) (ZMod 2), g.totalDegree ≤ r ∧
      ∀ k : ℕ, 16384 * (r : ℝ) * ((d : ℝ) * n * Real.logb 2 n) ^ ((1 : ℝ) / r) ≤ k →
        IsExtractor (polyEval g) {X : PMF (BitString n) | IsLocalAffineSource d k X}
          ((2 : ℝ) ^ (-(1 / 64 : ℝ) * (k : ℝ) / (r : ℝ))) := by
  classical
  have hlog1 : 1 ≤ Real.logb 2 n := by
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hn)
  let M : ℝ := (d : ℝ) * n * Real.logb 2 n
  have hM_ge2 : 2 ≤ M := by
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hdn : (2 : ℝ) ≤ (d : ℝ) * n := by nlinarith
    dsimp only [M]; nlinarith
  have hM_rpow : 1 ≤ M ^ ((1 : ℝ) / r) := Real.one_le_rpow (by linarith) (by positivity)
  let k₀ : ℝ := 16384 * (r : ℝ) * M ^ ((1 : ℝ) / r)
  let Good : Finset (lowDegree (ZMod 2) (Fin n) r) :=
    Finset.univ.filter fun P =>
      ∀ k : ℕ, k₀ ≤ k →
        IsExtractor (fun x => decide (P.1 x = 1))
          {X : PMF (BitString n) | IsLocalAffineSource d k X}
          ((2 : ℝ) ^ (-(1 / 64 : ℝ) * (k : ℝ) / (r : ℝ)))
  let Kset := Finset.Icc (Nat.ceil k₀) n
  let Cols (k : ℕ) := Fin n → {T : Finset (Fin k) // #T ≤ min d k}
  let vOf {k : ℕ} (cols : Cols k) (j : Fin k) (i : Fin n) : Bool :=
    decide (j ∈ (cols i).1)
  let ColsSet (k : ℕ) : Finset (Cols k) :=
    Finset.univ.filter fun cols => LinearIndependent Bool (vOf cols)
  let φOf {k : ℕ} (x₀ : BitString n) (cols : Cols k) (y : BitString k) : BitString n :=
    x₀ + ∑ j : Fin k, if y j then vOf cols j else 0
  let BadOf (k : ℕ) (x₀ : BitString n) (cols : Cols k) :
      Finset (lowDegree (ZMod 2) (Fin n) r) :=
    Finset.univ.filter fun P =>
      (2 : ℝ) ^ (-(k : ℝ) / (64 * (r : ℝ))) ≤ |signBias (P.1 ∘ φOf x₀ cols)|
  let BadUnion : Finset (lowDegree (ZMod 2) (Fin n) r) :=
    Kset.biUnion fun k =>
      (Finset.univ : Finset (BitString n)).biUnion fun x₀ =>
        (ColsSet k).biUnion fun cols => BadOf k x₀ cols
  have hcompl_sub : Finset.univ \ Good ⊆ BadUnion := by
    intro P hP
    have hnot : ¬∀ k : ℕ, k₀ ≤ k →
        IsExtractor (fun x => decide (P.1 x = 1))
          {X : PMF (BitString n) | IsLocalAffineSource d k X}
          ((2 : ℝ) ^ (-(1 / 64 : ℝ) * (k : ℝ) / (r : ℝ))) := by
      simpa [Good] using hP
    simp only [isExtractor_iff_abs, Set.mem_ofPred_eq, not_forall, not_le] at hnot
    rcases hnot with ⟨k, hk_ge, X, ⟨A, hA_ne, hA_sub, rfl⟩, hfail⟩
    have hkn : k ≤ n := by
      have hfin : finrank Bool A.direction ≤ finrank Bool (BitString n) :=
        Submodule.finrank_le A.direction
      rw [hA_sub.finrank_eq, Module.finrank_pi_fintype, finrank_self, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hfin
      exact hfin
    have hkK : k ∈ Kset := Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr hk_ge, hkn⟩
    rcases hA_sub with ⟨_, v, hli, hspan, hloc⟩
    rcases hA_ne with ⟨x₀, hx₀⟩
    have hAne : (A : Set (BitString n)).Nonempty := ⟨x₀, hx₀⟩
    let cols : Cols k := fun i =>
      ⟨Finset.univ.filter (fun j : Fin k => v j i = true),
       le_min (hloc i) ((Finset.card_le_univ _).trans_eq (Fintype.card_fin k))⟩
    have hv_eq : vOf cols = v := by
      funext j i
      simp [vOf, cols]
    have hcols_mem : cols ∈ ColsSet k :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hv_eq]; exact hli⟩
    have hX_eq : uniformAffine A hAne =
        (PMF.uniformOfFintype (BitString k)).map (φOf x₀ cols) := by
      rw [uniformAffine_eq_map_generator A hAne x₀ hx₀ v hli hspan]
      congr 1; funext y; simp [φOf, hv_eq]
    have hdist := dist_uniform_map_poly_eq_half_signBias (φOf x₀ cols) P.1
    change _ < |((PMF.map (fun x => decide (P.1 x = 1))
        (uniformAffine A hAne)) true).toReal - 1 / 2| at hfail
    rw [hX_eq, hdist] at hfail
    have herr_le : (2 : ℝ) ^ (-(k : ℝ) / (64 * (r : ℝ))) / 2 ≤
        (2 : ℝ) ^ (-(1 / 64 : ℝ) * (k : ℝ) / (r : ℝ)) := by
      have hdiv : -(1 / 64 : ℝ) * (k : ℝ) / (r : ℝ) = -(k : ℝ) / (64 * (r : ℝ)) := by ring
      rw [hdiv]
      have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (-(k : ℝ) / (64 * (r : ℝ))) := by positivity
      linarith
    have hP_bad : P ∈ BadOf k x₀ cols :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩
    exact Finset.mem_biUnion.mpr ⟨k, hkK, Finset.mem_biUnion.mpr
      ⟨x₀, Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨cols, hcols_mem, hP_bad⟩⟩⟩
  have hprob_bad_each : ∀ k ∈ Kset, ∀ x₀ : BitString n, ∀ cols ∈ ColsSet k,
      ((BadOf k x₀ cols).card : ℝ) /
        (Fintype.card (lowDegree (ZMod 2) (Fin n) r) : ℝ) ≤
        (2 : ℝ) ^ (-((k : ℝ) / (64 * (r : ℝ))) ^ r) := by
    intro k hk x₀ cols hcols
    have hk₀_le : k₀ ≤ k := Nat.ceil_le.mp (Finset.mem_Icc.mp hk).1
    have hk_8192 : 8192 * r ≤ k := by
      have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
      have h1 : (8192 : ℝ) * r ≤ k := by
        dsimp only [k₀] at hk₀_le
        nlinarith [mul_le_mul_of_nonneg_left hM_rpow (by positivity : (0 : ℝ) ≤ 16384 * r)]
      exact_mod_cast h1
    have hli : LinearIndependent Bool (vOf cols) := (Finset.mem_filter.mp hcols).2
    let restr : lowDegree (ZMod 2) (Fin n) r →ₗ[ZMod 2] lowDegree (ZMod 2) (Fin k) r :=
      { toFun := fun P => ⟨P.1 ∘ φOf x₀ cols, restrictAffine_mem_lowDegree x₀ (vOf cols) P⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hsurj : Function.Surjective restr :=
      restrictAffine_surjective (r := r) x₀ (vOf cols) hli
    let L : lowDegree (ZMod 2) (Fin n) r →ₗ[ZMod 2] (Fin 1 → lowDegree (ZMod 2) (Fin k) r) :=
      { toFun := fun P _ => restr P
        map_add' := fun P₁ P₂ => funext fun _ => map_add restr P₁ P₂
        map_smul' := fun c P => funext fun _ => map_smul restr c P }
    have hL : Function.Surjective L := fun w => by
      obtain ⟨P, hP⟩ := hsurj (w 0)
      exact ⟨P, funext fun j => by fin_cases j; exact hP⟩
    let B_fin : Fin 1 → Finset (lowDegree (ZMod 2) (Fin k) r) := fun _ =>
      Finset.univ.filter fun Q : lowDegree (ZMod 2) (Fin k) r =>
        (2 : ℝ) ^ (-(k : ℝ) / (64 * (r : ℝ))) ≤ |signBias Q.1|
    have hfilter_eq : BadOf k x₀ cols =
        Finset.univ.filter fun P : lowDegree (ZMod 2) (Fin n) r => ∀ j : Fin 1,
          L P j ∈ B_fin j := by
      ext P
      simp only [BadOf, Finset.mem_filter, Finset.mem_univ, true_and, B_fin, L, restr]
      exact ⟨fun h _ => h, fun h => h 0⟩
    rw [hfilter_eq, fiber_prob_linear_surj L hL B_fin, Fin.prod_univ_one]
    have hbehl := behl_bias_concentration r k hr hk_8192 0
    simpa [B_fin] using hbehl
  have hexp_bound : ∀ k ∈ Kset,
      (2 : ℝ) ^ (-((k : ℝ) / (64 * (r : ℝ))) ^ r) ≤ (2 : ℝ) ^ (-256 * M) := by
    intro k hk
    have hk₀_le : k₀ ≤ k := Nat.ceil_le.mp (Finset.mem_Icc.mp hk).1
    have hbase : 256 * M ^ ((1 : ℝ) / r) ≤ (k : ℝ) / (64 * (r : ℝ)) := by
      have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
      rw [le_div_iff₀ (by positivity)]
      dsimp only [k₀] at hk₀_le
      linarith
    have hpow : (256 * M ^ ((1 : ℝ) / r)) ^ r ≤ ((k : ℝ) / (64 * (r : ℝ))) ^ r :=
      pow_le_pow_left₀ (by positivity) hbase r
    have hM_pow : (256 * M ^ ((1 : ℝ) / r)) ^ r = 256 ^ r * M := by
      rw [mul_pow, ← Real.rpow_natCast (M ^ ((1 : ℝ) / r)) r, ← Real.rpow_mul (by positivity)]
      have hmul : (1 : ℝ) / r * r = 1 := by
        have hr0 : (r : ℝ) ≠ 0 := by positivity
        field_simp [hr0]
      rw [hmul, Real.rpow_one]
    have h256 : (256 : ℝ) ≤ (256 : ℝ) ^ r := by
      exact_mod_cast Nat.le_self_pow (by omega : r ≠ 0) 256
    have hcomb : 256 * M ≤ ((k : ℝ) / (64 * (r : ℝ))) ^ r := by
      calc
        256 * M ≤ (256 : ℝ) ^ r * M := mul_le_mul_of_nonneg_right h256 (by positivity)
        _ = (256 * M ^ ((1 : ℝ) / r)) ^ r := hM_pow.symm
        _ ≤ ((k : ℝ) / (64 * (r : ℝ))) ^ r := hpow
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hbad_prob : ((BadUnion.card : ℝ) /
      (Fintype.card (lowDegree (ZMod 2) (Fin n) r) : ℝ)) ≤ 1 / 100 := by
    have hV_pos : (0 : ℝ) < (Fintype.card (lowDegree (ZMod 2) (Fin n) r) : ℝ) :=
      Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨0⟩)
    have hcard_le : (BadUnion.card : ℝ) ≤
        ∑ k ∈ Kset, ∑ _x₀ : BitString n, ∑ cols ∈ ColsSet k, ((BadOf k _x₀ cols).card : ℝ) := by
      have hnat : BadUnion.card ≤
          ∑ k ∈ Kset, ∑ _x₀ : BitString n, ∑ cols ∈ ColsSet k, (BadOf k _x₀ cols).card :=
        Finset.card_biUnion_le.trans (Finset.sum_le_sum fun k _ =>
          Finset.card_biUnion_le.trans (Finset.sum_le_sum fun x₀ _ => Finset.card_biUnion_le))
      exact_mod_cast hnat
    have hK_card : (Kset.card : ℝ) ≤ (2 : ℝ) ^ n := by
      have h1 : Kset.card ≤ n + 1 := by
        calc
          Kset.card ≤ (Finset.Icc 0 n).card :=
            Finset.card_le_card (Finset.Icc_subset_Icc_left (Nat.zero_le _))
          _ = n + 1 := by simp
      have h2 : ∀ m : ℕ, m + 1 ≤ 2 ^ m := fun m => by
        induction m with
        | zero => norm_num
        | succ m ih => rw [pow_succ']; omega
      exact_mod_cast h1.trans (h2 n)
    have hCols_card : ∀ k ∈ Kset, ((ColsSet k).card : ℝ) ≤ ((n : ℝ) + 1) ^ (d * n) := by
      intro k hk
      have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
      have h1 : (ColsSet k).card ≤ Fintype.card (Cols k) := Finset.card_le_univ _
      have h2 : Fintype.card (Cols k) ≤ ((n + 1) ^ d) ^ n := by
        rw [Fintype.card_pi]
        calc
          ∏ _i : Fin n, Fintype.card {T : Finset (Fin k) // #T ≤ min d k}
            ≤ ∏ _i : Fin n, (n + 1) ^ d := Finset.prod_le_prod fun _ _ => by
                calc
                  Fintype.card {T : Finset (Fin k) // #T ≤ min d k}
                    ≤ (k + 1) ^ min d k := by
                        simpa [Fintype.card_fin] using
                          card_finset_card_le_le_pow (α := Fin k) (min d k)
                  _ ≤ (n + 1) ^ min d k := Nat.pow_le_pow_left (by omega) _
                  _ ≤ (n + 1) ^ d := Nat.pow_le_pow_right (by omega) (min_le_left _ _)
          _ = ((n + 1) ^ d) ^ n := by simp
      calc
        ((ColsSet k).card : ℝ) ≤ (((n + 1) ^ d) ^ n : ℕ) := by exact_mod_cast h1.trans h2
        _ = ((n : ℝ) + 1) ^ (d * n) := by push_cast; rw [← pow_mul]
    have hn1_le : ((n : ℝ) + 1) ≤ (2 : ℝ) ^ (1 + Real.logb 2 n) := by
      have hn_pos : (0 : ℝ) < n := by positivity
      have hn1_2n : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by
        have : (2 : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      calc
        (n : ℝ) + 1 ≤ 2 * (n : ℝ) := hn1_2n
        _ = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ Real.logb 2 n := by
            rw [Real.rpow_one, Real.rpow_logb (by norm_num) (by norm_num) hn_pos]
        _ = (2 : ℝ) ^ (1 + Real.logb 2 n) :=
            (Real.rpow_add (by norm_num : (0 : ℝ) < 2) _ _).symm
    have hcount_pow : (2 : ℝ) ^ n * (2 : ℝ) ^ n * ((n : ℝ) + 1) ^ (d * n) ≤
      (2 : ℝ) ^ (4 * M) := by
      have hdn_pow : ((n : ℝ) + 1) ^ (d * n) ≤ (2 : ℝ) ^ ((d * n : ℝ) * (1 + Real.logb 2 n)) := by
        calc
          ((n : ℝ) + 1) ^ (d * n) ≤ ((2 : ℝ) ^ (1 + Real.logb 2 n)) ^ (d * n) :=
              pow_le_pow_left₀ (by positivity) hn1_le _
          _ = (2 : ℝ) ^ ((1 + Real.logb 2 n) * ((d * n : ℕ) : ℝ)) := by
              rw [← Real.rpow_natCast _ (d * n), ← Real.rpow_mul (by norm_num)]
          _ = (2 : ℝ) ^ ((d * n : ℝ) * (1 + Real.logb 2 n)) := by push_cast; ring_nf
      calc
        (2 : ℝ) ^ n * (2 : ℝ) ^ n * ((n : ℝ) + 1) ^ (d * n)
          ≤ (2 : ℝ) ^ (n : ℝ) * (2 : ℝ) ^ (n : ℝ) * (2 : ℝ) ^ ((d * n : ℝ) * (1 +
            Real.logb 2 n)) := by
              gcongr <;> norm_cast
        _ = (2 : ℝ) ^ ((n : ℝ) + (n : ℝ) + (d * n : ℝ) * (1 + Real.logb 2 n)) := by
              rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
        _ ≤ (2 : ℝ) ^ (4 * M) := by
              refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
              have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
              have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
              have hn_le_M : (n : ℝ) ≤ M := by
                have h1 : 1 ≤ (d : ℝ) * Real.logb 2 n := by nlinarith
                dsimp only [M]; nlinarith
              have hdn_le_M : (d : ℝ) * n ≤ M := by dsimp only [M]; nlinarith
              dsimp only [M] at hn_le_M hdn_le_M ⊢
              linarith
    calc
      (BadUnion.card : ℝ) / (Fintype.card (lowDegree (ZMod 2) (Fin n) r) : ℝ)
        ≤ (∑ k ∈ Kset, ∑ x₀ : BitString n, ∑ cols ∈ ColsSet k, ((BadOf k x₀ cols).card : ℝ)) /
            (Fintype.card (lowDegree (ZMod 2) (Fin n) r) : ℝ) :=
            div_le_div_of_nonneg_right hcard_le hV_pos.le
      _ = ∑ k ∈ Kset, ∑ x₀ : BitString n, ∑ cols ∈ ColsSet k,
            ((BadOf k x₀ cols).card : ℝ) / (Fintype.card (lowDegree (ZMod 2) (Fin n) r) : ℝ) := by
            simp only [Finset.sum_div]
      _ ≤ ∑ k ∈ Kset, ∑ _x₀ : BitString n, ∑ _cols ∈ ColsSet k, (2 : ℝ) ^ (-256 * M) := by
            refine Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun x₀ _ =>
              Finset.sum_le_sum fun cols hcols =>
                (hprob_bad_each k hk x₀ cols hcols).trans (hexp_bound k hk)
      _ = ∑ k ∈ Kset, (2 : ℝ) ^ n * (((ColsSet k).card : ℝ) * (2 : ℝ) ^ (-256 * M)) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            simp [Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul]
      _ ≤ ∑ _k ∈ Kset, (2 : ℝ) ^ n * (((n : ℝ) + 1) ^ (d * n) * (2 : ℝ) ^ (-256 * M)) := by
            refine Finset.sum_le_sum fun k hk => ?_
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (hCols_card k hk) (by positivity)) (by positivity)
      _ = (Kset.card : ℝ) * ((2 : ℝ) ^ n * (((n : ℝ) + 1) ^ (d * n) * (2 : ℝ) ^ (-256 * M))) := by
            simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((2 : ℝ) ^ n * (2 : ℝ) ^ n * ((n : ℝ) + 1) ^ (d * n)) * (2 : ℝ) ^ (-256 * M) := by
            calc
              (Kset.card : ℝ) * ((2 : ℝ) ^ n * (((n : ℝ) + 1) ^ (d * n) * (2 : ℝ) ^ (-256 * M)))
                ≤ (2 : ℝ) ^ n * ((2 : ℝ) ^ n * (((n : ℝ) +
                  1) ^ (d * n) * (2 : ℝ) ^ (-256 * M))) :=
                    mul_le_mul_of_nonneg_right hK_card (by positivity)
              _ = _ := by ring
      _ ≤ (2 : ℝ) ^ (4 * M) * (2 : ℝ) ^ (-256 * M) :=
            mul_le_mul_of_nonneg_right hcount_pow (by positivity)
      _ = (2 : ℝ) ^ (-252 * M) := by
            rw [← Real.rpow_add (by norm_num)]; congr 1; ring
      _ ≤ (2 : ℝ) ^ (-504 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ ≤ 1 / 100 := by
            have hpow : (2 : ℝ) ^ (-504 : ℝ) ≤ (2 : ℝ) ^ (-7 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            exact hpow.trans (by norm_num)
  have hV_pos : (0 : ℝ) < (Fintype.card (lowDegree (ZMod 2) (Fin n) r) : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨0⟩)
  have hgood_ge : (Good.card : ℝ) / (Fintype.card (lowDegree (ZMod 2) (Fin n) r) : ℝ) ≥
      99 / 100 := by
    have hgood_bad : (Good.card : ℝ) + (BadUnion.card : ℝ) ≥
        (Fintype.card (lowDegree (ZMod 2) (Fin n) r) : ℝ) := by
      have hNat : Fintype.card (lowDegree (ZMod 2) (Fin n) r) ≤ Good.card + BadUnion.card := by
        have h1 : Good.card + (Finset.univ \ Good).card =
            Fintype.card (lowDegree (ZMod 2) (Fin n) r) := by
          rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_right,
            Finset.union_sdiff_of_subset (Finset.subset_univ Good), Finset.card_univ]
        rw [← h1]
        exact Nat.add_le_add_left (Finset.card_le_card hcompl_sub) _
      exact_mod_cast hNat
    have hdiv : (Good.card : ℝ) / (Fintype.card (lowDegree (ZMod 2) (Fin n) r) : ℝ) +
        (BadUnion.card : ℝ) / (Fintype.card (lowDegree (ZMod 2) (Fin n) r) : ℝ) ≥ 1 := by
      rw [← add_div, ge_iff_le, le_div_iff₀ hV_pos, one_mul]
      exact hgood_bad
    linarith
  have hne : Good.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div] at hgood_ge
    norm_num at hgood_ge
  obtain ⟨P, hP⟩ := hne
  have hP_all := (Finset.mem_filter.mp hP).2
  obtain ⟨g, hg_deg, hg_eq⟩ := exists_mvPolynomial_of_mem_lowDegree P.2
  refine ⟨g, hg_deg, fun k hk => ?_⟩
  have hpoly : polyEval g = fun x => decide (P.1 x = 1) := by
    funext x; simp [polyEval_eq_decide, hg_eq]
  rw [hpoly]
  exact hP_all k hk

/-- **Theorem 3 (Tightness for local affine sources)**:
There exist universal constants `C, c > 0` such that for all `n, r, d : ℕ`, there exists a
degree-`≤ r` polynomial `g` over `𝔽₂` that is a `2^(-c k / r)`-extractor for all `d`-local affine
sources of dimension `k ≥ C r (d n log₂ n)^(1/r)`. -/
theorem theorem_3_tightness :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (n r d : ℕ),
      ∃ g : MvPolynomial (Fin n) (ZMod 2), g.totalDegree ≤ r ∧
        ∀ k : ℕ, C * (r : ℝ) * ((d : ℝ) * n * Real.logb 2 n) ^ ((1 : ℝ) / r) ≤ k →
          IsExtractor (polyEval g) {X : PMF (BitString n) | IsLocalAffineSource d k X}
            ((2 : ℝ) ^ (-c * (k : ℝ) / (r : ℝ))) := by
  classical
  refine ⟨16384, 1 / 64, by norm_num, by norm_num, fun n r d => ?_⟩
  by_cases hcase : 2 ≤ n ∧ 1 ≤ d ∧ 1 ≤ r
  · exact theorem_3_tightness_main hcase.1 hcase.2.1 hcase.2.2
  · by_cases h1rn1 : 1 ≤ r ∧ n = 1
    · rcases h1rn1 with ⟨hr, rfl⟩
      refine ⟨MvPolynomial.X 0, (MvPolynomial.totalDegree_X 0).le.trans hr, fun k _ => ?_⟩
      intro X hX
      rcases hX with ⟨A, hA_ne, hA_sub, rfl⟩
      have hk1 : k ≤ 1 := by
        have hfin : finrank Bool A.direction ≤ finrank Bool (BitString 1) :=
          Submodule.finrank_le A.direction
        rw [hA_sub.finrank_eq, Module.finrank_pi_fintype, finrank_self, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hfin
        exact hfin
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk1 with rfl | rfl
      · have h01 : 0 ≤ (((uniformAffine A hA_ne).map (polyEval (MvPolynomial.X 0))) true).toReal ∧
            (((uniformAffine A hA_ne).map (polyEval (MvPolynomial.X 0))) true).toReal ≤ 1 :=
          ⟨ENNReal.toReal_nonneg, by
            calc
              ((_ : PMF Bool) true).toReal ≤ (1 : ENNReal).toReal :=
                ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one _ _)
              _ = 1 := ENNReal.toReal_one⟩
        have herr1 : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-(1 / 64 : ℝ) * ((0 : ℕ) : ℝ) / (r : ℝ)) := by
          simp [Real.rpow_zero]; norm_num
        exact (abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩).trans herr1
      · have hA_top : A = ⊤ := by
          rcases hA_ne with ⟨x₀, hx₀⟩
          rcases hA_sub with ⟨_, v, hli, hspan, _⟩
          have hv0_ne : v 0 ≠ 0 := hli.ne_zero 0
          have hv0_true : v 0 = fun _ => true := by
            funext i; fin_cases i
            cases h0 : v 0 0
            · exact False.elim (hv0_ne (funext fun j => by fin_cases j; exact h0))
            · simpa using h0
          have hv0_dir : v 0 ∈ A.direction := hspan ▸ Submodule.subset_span ⟨0, rfl⟩
          ext x
          refine ⟨fun _ => trivial, fun _ => ?_⟩
          by_cases hxx₀ : x = x₀
          · exact hxx₀ ▸ hx₀
          · have hxv : v 0 +ᵥ x₀ = x := by
              funext i; fin_cases i
              have hx_ne : x 0 ≠ x₀ 0 := fun h => hxx₀ (funext fun j => by fin_cases j; exact h)
              change v 0 0 + x₀ 0 = x 0
              have hv00 : v 0 0 = true := congrFun hv0_true 0
              rw [hv00]
              revert hx_ne
              cases h1 : x 0 <;> cases h2 : x₀ 0 <;> intro hx_ne <;>
                first | exact False.elim (hx_ne rfl) | decide
            exact hxv ▸ AffineSubspace.vadd_mem_of_mem_direction hv0_dir hx₀
        have hU : uniformAffine A hA_ne = PMF.uniformOfFintype (BitString 1) := by
          ext x
          rw [uniformAffine_apply, PMF.uniformOfFintype_apply]
          have hx : x ∈ A := hA_top ▸ trivial
          have hfin : finrank Bool A.direction = 1 := hA_sub.finrank_eq
          simp [hx, hfin]
        have hmap : (PMF.uniformOfFintype (BitString 1)).map (polyEval (MvPolynomial.X 0)) =
            PMF.uniformOfFintype Bool := by
          ext b
          rw [PMF.map_apply, PMF.uniformOfFintype_apply, tsum_fintype]
          have hb_uniq : ∀ x : BitString 1,
              polyEval (MvPolynomial.X 0) x = b ↔ x = (fun _ => b) := fun x => by
            constructor
            · intro h
              funext i
              fin_cases i
              cases hb : x 0 <;> simp [polyEval_eq_decide, evalZMod_X, bitVal, hb] at h <;>
                simp [hb, h]
            · intro h
              subst h
              cases b <;> simp [polyEval_eq_decide, evalZMod_X, bitVal]
          have htrue : polyEval (MvPolynomial.X 0) (fun _ => b) = b := (hb_uniq _).mpr rfl
          rw [Finset.sum_eq_single (fun _ => b)]
          · simp [htrue, PMF.uniformOfFintype_apply, Fintype.card_bool]
          · intro x _ hne
            have hneq : ¬ b = polyEval (MvPolynomial.X 0) x := fun h => hne ((hb_uniq x).mp h.symm)
            simp [hneq]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        rw [hU, hmap, PMF.uniformOfFintype_apply, Fintype.card_bool]
        simp only [ENNReal.toReal_inv]
        norm_num
        positivity
    · refine ⟨0, by simp, fun k _ X ⟨A, _, hA_sub, _⟩ => ?_⟩
      have hk0 : r = 0 ∨ k = 0 := by
        by_cases hr0 : r = 0
        · exact Or.inl hr0
        · right
          have hnd : n = 0 ∨ d = 0 := by omega
          rcases hnd with rfl | rfl
          · have hfin : finrank Bool A.direction ≤ finrank Bool (BitString 0) :=
              Submodule.finrank_le A.direction
            rw [hA_sub.finrank_eq] at hfin
            have hb : finrank Bool (BitString 0) = 0 := by simp
            omega
          · by_contra hk_ne
            have hk_pos : 0 < k := Nat.pos_of_ne_zero hk_ne
            rcases hA_sub with ⟨_, v, hli, _, hloc⟩
            let j₀ : Fin k := ⟨0, hk_pos⟩
            have hv0 : v j₀ = 0 := by
              funext i
              have hcard0 : #{j : Fin k | v j i = true} = 0 := Nat.le_zero.mp (hloc i)
              rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hcard0
              exact Bool.eq_false_iff.mpr (@hcard0 j₀ (Finset.mem_univ _))
            exact hli.ne_zero j₀ hv0
      have herr1 : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-(1 / 64 : ℝ) * (k : ℝ) / (r : ℝ)) := by
        rcases hk0 with rfl | rfl
        · simp [Real.rpow_zero]; norm_num
        · simp [Real.rpow_zero]; norm_num
      have h01 : 0 ≤ (((X.map (polyEval 0)) true).toReal) ∧
          (((X.map (polyEval 0)) true).toReal) ≤ 1 :=
        ⟨ENNReal.toReal_nonneg, by
          calc
            ((X.map (polyEval 0)) true).toReal ≤ (1 : ENNReal).toReal :=
              ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one _ _)
            _ = 1 := ENNReal.toReal_one⟩
      exact (abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩).trans herr1

end Papers.lipics_icalp_2022_10
