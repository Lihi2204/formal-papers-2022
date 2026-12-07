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
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Logb
import CslibFrontier.Probability.MinEntropy.ChainRule
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Reduction from local sources to biased local NOBF sources (Lemmas 3.1 and 4.5)

Formalizes:
* `lemma_3_1`: min-entropy chain rule when the revealed variable `Y` is uniform over its support.
* `lemma_4_5`: for `d ≥ 1`, reducing any `d`-local source to a convex combination of
  `(δ, k')`-biased `d`-local NOBF sources (`δ ≤ 1 - 2 ^ (-d)`, `k' ≥ k / (2 d^2)`).
-/

public section

namespace Papers.lipics_icalp_2022_10

open Cslib Cslib.BitString Cslib.Probability Cslib.Probability.PMF
open Finset
open scoped ENNReal

/-! ### Lemma 3.1 (Uniform-Support Min-Entropy Chain Rule) -/

/-- **Lemma 3.1**: If `Y = J.map Prod.fst` is uniformly distributed over its support `S`, then
conditioning `X = J.map Prod.snd` on any `y ∈ S` reduces min-entropy by at most `log₂ |supp Y|`. -/
theorem lemma_3_1 {L α : Type*} [Finite L] (J : PMF (L × α))
    (hunif : ∀ y₁ ∈ (J.map Prod.fst).support, ∀ y₂ ∈ (J.map Prod.fst).support,
      (J.map Prod.fst) y₁ = (J.map Prod.fst) y₂)
    {y : L} (hy : y ∈ (J.map Prod.fst).support) :
    minEntropy (J.map Prod.snd) -
        Real.logb 2 ((Set.toFinite (J.map Prod.fst).support).toFinset.card : ℝ) ≤
      minEntropy (conditionalSnd J y) := by
  classical
  let : Fintype L := Fintype.ofFinite L
  let S : Finset L := (Set.toFinite (J.map Prod.fst).support).toFinset
  have hS_pos : 0 < S.card := Finset.card_pos.mpr ⟨y, (Set.Finite.mem_toFinset _).mpr hy⟩
  have hS_posR : (0 : ℝ) < S.card := by exact_mod_cast hS_pos
  have hL_posR : (0 : ℝ) < Fintype.card L := by exact_mod_cast (Fintype.card_pos_iff.mpr ⟨y⟩)
  have hmass : ((J.map Prod.fst) y).toReal = (S.card : ℝ)⁻¹ := by
    have hsum : ∑ y' ∈ S, ((J.map Prod.fst) y').toReal = 1 := by
      have htot := sum_toReal (J.map Prod.fst)
      rw [← htot]
      refine Finset.sum_subset (f := fun z => ((J.map Prod.fst) z).toReal)
        (Finset.subset_univ S) fun z _ hz => ?_
      have hns : z ∉ (J.map Prod.fst).support := fun h => hz ((Set.Finite.mem_toFinset _).mpr h)
      rw [((J.map Prod.fst).apply_eq_zero_iff z).mpr hns, ENNReal.toReal_zero]
    have hconst : ∑ y' ∈ S, ((J.map Prod.fst) y').toReal =
        (S.card : ℝ) * ((J.map Prod.fst) y).toReal := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun y' hy' => ?_
      rw [hunif y' ((Set.Finite.mem_toFinset _).mp hy') y hy]
    rw [hconst] at hsum
    exact eq_inv_of_mul_eq_one_right hsum
  let δ : ℝ := (Fintype.card L : ℝ) / (S.card : ℝ)
  have hδ : 0 < δ := div_pos hL_posR hS_posR
  have hy_ge : δ / Fintype.card L ≤ ((J.map Prod.fst) y).toReal := by
    rw [hmass]
    simp only [δ, div_div_cancel_left₀ hL_posR.ne']
    exact le_rfl
  have hcr := minEntropy_map_conditionalSnd_ge_of_apply_ge J id hδ
    (by simp only [PMF.map_id]; exact le_rfl) hy_ge
  simp only [PMF.map_id] at hcr
  have hlog : Real.logb 2 (Fintype.card L) + Real.logb 2 δ⁻¹ = Real.logb 2 S.card := by
    have hinv : δ⁻¹ = (S.card : ℝ) / Fintype.card L := by simp [δ]
    rw [hinv, ← Real.logb_mul hL_posR.ne' (div_pos hS_posR hL_posR).ne',
      mul_div_cancel₀ _ hL_posR.ne']
  linarith

/-! ### Min-Entropy Under Deterministic Functions & Bit Conditioning -/

private theorem minEntropy_map_le {α β : Type*} (μ : PMF α) (f : α → β) :
    minEntropy (μ.map f) ≤ minEntropy μ := by
  classical
  rw [le_minEntropy_iff]
  intro a
  have hle : (μ a).toReal ≤ ((μ.map f) (f a)).toReal := by
    refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
    rw [PMF.map_apply]
    have hle_sum : (if f a = f a then μ a else 0) ≤ ∑' x, if f a = f x then μ x else 0 :=
      le_tsum (fun x => if f a = f x then μ x else 0) a
    simpa only [ite_true] using hle_sum
  exact hle.trans (toReal_apply_le_rpow_neg_minEntropy (μ.map f) (f a))

private theorem minEntropy_cond_uniform_bits {m : ℕ} (T : Finset (Fin m)) {α : Type*}
    (g : BitString m → α) (yT : T → Bool) :
    minEntropy ((PMF.uniformOfFintype (BitString m)).map g) - (#T : ℝ) ≤
      minEntropy ((PMF.uniformOfFintype (BitString m)).map fun z =>
        g (fun i => if hi : i ∈ T then yT ⟨i, hi⟩ else z i)) := by
  classical
  let proj : BitString m → (T → Bool) := fun z i => z i.1
  let rest : BitString m → ({i : Fin m // i ∉ T} → Bool) := fun z i => z i.1
  let e : BitString m ≃ (T → Bool) × ({i : Fin m // i ∉ T} → Bool) :=
    { toFun := fun z => (proj z, rest z)
      invFun := fun p i => if hi : i ∈ T then p.1 ⟨i, hi⟩ else p.2 ⟨i, hi⟩
      left_inv := fun z => funext fun i => by by_cases hi : i ∈ T <;> simp [proj, rest, hi]
      right_inv := fun ⟨p₁, p₂⟩ => Prod.ext (funext fun ⟨i, hi⟩ => by simp [proj, hi])
        (funext fun ⟨i, hi⟩ => by simp [rest, hi]) }
  let g' : BitString m → α := fun z => g (fun i => if hi : i ∈ T then yT ⟨i, hi⟩ else z i)
  rw [le_minEntropy_iff]
  intro x
  have hle_orig : (((PMF.uniformOfFintype (BitString m)).map g) x).toReal ≤
      (2 : ℝ) ^ (-minEntropy ((PMF.uniformOfFintype (BitString m)).map g)) :=
    (le_minEntropy_iff _).mp le_rfl x
  let C : Finset (BitString m) := Finset.univ.filter fun z => g z = x
  let C' : Finset (BitString m) := Finset.univ.filter fun z => g' z = x
  have hmap_val (h : BitString m → α) :
      (((PMF.uniformOfFintype (BitString m)).map h) x).toReal =
        ((Finset.univ.filter fun z => h z = x).card : ℝ) / ((2 ^ m : ℕ) : ℝ) := by
    rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun _ _ => by
      split_ifs <;> simp [PMF.uniformOfFintype_apply])]
    have hterm (z : BitString m) :
        (if x = h z then PMF.uniformOfFintype (BitString m) z else 0).toReal =
          if h z = x then ((2 ^ m : ℕ) : ℝ)⁻¹ else 0 := by
      by_cases hz : h z = x
      · simp [hz, PMF.uniformOfFintype_apply]
      · have hne : x ≠ h z := Ne.symm hz
        simp only [hne, hz, ite_false, ENNReal.toReal_zero]
    simp_rw [hterm]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  have hcard_le : C'.card ≤ (2 ^ #T) * C.card := by
    let φ : C' → (T → Bool) × C := fun ⟨z, hz⟩ =>
      (proj z, ⟨e.symm (yT, rest z), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have hz' : g' z = x := (Finset.mem_filter.mp hz).2
        simpa [e, rest, g'] using hz'⟩⟩)
    have hφ : Function.Injective φ := by
      rintro ⟨z₁, _⟩ ⟨z₂, _⟩ h
      have hproj : proj z₁ = proj z₂ := congrArg Prod.fst h
      have hrest : rest z₁ = rest z₂ := by
        have h2 := congrArg (fun p : (T → Bool) × C => (e (p.2.1)).2) h
        simpa [φ] using h2
      have he : e z₁ = e z₂ := Prod.ext hproj hrest
      exact Subtype.ext (e.injective he)
    have hle := Fintype.card_le_of_injective φ hφ
    simpa only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool] using hle
  rw [hmap_val g', show -(minEntropy ((PMF.uniformOfFintype (BitString m)).map g) - (#T : ℝ)) =
      (#T : ℝ) + (-minEntropy ((PMF.uniformOfFintype (BitString m)).map g)) by ring,
    Real.rpow_add two_pos, Real.rpow_natCast]
  have hC'_real : (C'.card : ℝ) ≤ (2 : ℝ) ^ #T * (C.card : ℝ) := by exact_mod_cast hcard_le
  have h2m_pos : (0 : ℝ) < ((2 ^ m : ℕ) : ℝ) := by positivity
  calc
    (C'.card : ℝ) / ((2 ^ m : ℕ) : ℝ)
      ≤ ((2 : ℝ) ^ #T * (C.card : ℝ)) / ((2 ^ m : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right hC'_real h2m_pos.le
    _ = (2 : ℝ) ^ #T * ((C.card : ℝ) / ((2 ^ m : ℕ) : ℝ)) := by ring
    _ = (2 : ℝ) ^ #T * (((PMF.uniformOfFintype (BitString m)).map g) x).toReal := by
        rw [hmap_val g]
    _ ≤ (2 : ℝ) ^ #T * (2 : ℝ) ^ (-minEntropy ((PMF.uniformOfFintype (BitString m)).map g)) :=
        mul_le_mul_of_nonneg_left hle_orig (by positivity)

private theorem uniformOfFintype_map_cond {m : ℕ} (T : Finset (Fin m)) {α : Type*}
    (g : BitString m → α) :
    (PMF.uniformOfFintype (BitString m)).map g =
      (PMF.uniformOfFintype (T → Bool)).bind fun yT =>
        (PMF.uniformOfFintype (BitString m)).map fun z =>
          g (fun i => if hi : i ∈ T then yT ⟨i, hi⟩ else z i) := by
  classical
  let proj : BitString m → (T → Bool) := fun z i => z i.1
  let rest : BitString m → ({i : Fin m // i ∉ T} → Bool) := fun z i => z i.1
  let e : BitString m ≃ (T → Bool) × ({i : Fin m // i ∉ T} → Bool) :=
    { toFun := fun z => (proj z, rest z)
      invFun := fun p i => if hi : i ∈ T then p.1 ⟨i, hi⟩ else p.2 ⟨i, hi⟩
      left_inv := fun z => funext fun i => by by_cases hi : i ∈ T <;> simp [proj, rest, hi]
      right_inv := fun ⟨p₁, p₂⟩ => Prod.ext (funext fun ⟨i, hi⟩ => by simp [proj, hi])
        (funext fun ⟨i, hi⟩ => by simp [rest, hi]) }
  ext x
  rw [PMF.map_apply, PMF.bind_apply, tsum_fintype, tsum_fintype]
  have hrhs (yT : T → Bool) :
      ((PMF.uniformOfFintype (T → Bool) yT) *
        ((PMF.uniformOfFintype (BitString m)).map fun z =>
          g (fun i => if hi : i ∈ T then yT ⟨i, hi⟩ else z i)) x) =
        ∑' z : BitString m, if proj z = yT then (if x = g z then ((2 ^ m : ℕ) : ENNReal)⁻¹ else 0)
          else 0 := by
    rw [PMF.map_apply, PMF.uniformOfFintype_apply, ← ENNReal.tsum_mul_left]
    rw [tsum_fintype, tsum_fintype]
    let eqv : BitString m ≃ (T → Bool) × ({i : Fin m // i ∉ T} → Bool) := e
    rw [← Equiv.sum_comp eqv.symm, ← Equiv.sum_comp eqv.symm]
    rw [Fintype.sum_prod_type]
    have hsum_left : ∑ p₁ : T → Bool, ∑ p₂ : {i : Fin m // i ∉ T} → Bool,
        ((Fintype.card (T → Bool) : ENNReal)⁻¹ *
          (if x = g (fun i => if hi : i ∈ T then yT ⟨i, hi⟩ else eqv.symm (p₁, p₂) i) then
            PMF.uniformOfFintype (BitString m) (eqv.symm (p₁, p₂)) else 0)) =
        ∑ p₂ : {i : Fin m // i ∉ T} → Bool,
          (if x = g (eqv.symm (yT, p₂)) then ((2 ^ m : ℕ) : ENNReal)⁻¹ else 0) := by
      have hinner (p₁ : T → Bool) (p₂ : {i : Fin m // i ∉ T} → Bool) :
          (fun i => if hi : i ∈ T then yT ⟨i, hi⟩ else eqv.symm (p₁, p₂) i) =
            eqv.symm (yT, p₂) := by
        funext i; by_cases hi : i ∈ T <;> simp [eqv, e, hi]
      simp_rw [hinner, PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin]
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
      refine Finset.sum_congr rfl fun p₂ _ => ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_coe, nsmul_eq_mul, ← mul_assoc]
      have h2t : ((2 : ENNReal) ^ #T) * ((2 : ENNReal) ^ #T)⁻¹ = 1 :=
        ENNReal.mul_inv_cancel (by positivity) (ENNReal.pow_ne_top (by norm_num))
      rw [Nat.cast_pow, Nat.cast_ofNat, h2t, one_mul]
    have hsum_right : ∑ p₁ : T → Bool, ∑ p₂ : {i : Fin m // i ∉ T} → Bool,
        (if proj (eqv.symm (p₁, p₂)) = yT then
          (if x = g (eqv.symm (p₁, p₂)) then ((2 ^ m : ℕ) : ENNReal)⁻¹ else 0) else 0) =
        ∑ p₂ : {i : Fin m // i ∉ T} → Bool,
          (if x = g (eqv.symm (yT, p₂)) then ((2 ^ m : ℕ) : ENNReal)⁻¹ else 0) := by
      rw [Finset.sum_eq_single yT]
      · refine Finset.sum_congr rfl fun p₂ _ => ?_
        have hpe : proj (eqv.symm (yT, p₂)) = yT := by
          funext ⟨i, hi⟩; simp [eqv, e, proj, hi]
        simp [hpe]
      · intro p₁ _ hp₁
        refine Finset.sum_eq_zero fun p₂ _ => ?_
        have hpe : proj (eqv.symm (p₁, p₂)) = p₁ := by
          funext ⟨i, hi⟩; simp [eqv, e, proj, hi]
        simp [hpe, hp₁]
      · intro hyT; exact False.elim (hyT (Finset.mem_univ _))
    rw [Fintype.sum_prod_type]
    exact hsum_left.trans hsum_right.symm
  have hrhs' : ∑ yT : T → Bool, ((PMF.uniformOfFintype (T → Bool) yT) *
        ((PMF.uniformOfFintype (BitString m)).map fun z =>
          g (fun i => if hi : i ∈ T then yT ⟨i, hi⟩ else z i)) x) =
      ∑ yT : T → Bool, ∑ z : BitString m,
        if proj z = yT then (if x = g z then ((2 ^ m : ℕ) : ENNReal)⁻¹ else 0) else 0 := by
    refine Finset.sum_congr rfl fun yT _ => ?_
    simpa [tsum_fintype] using hrhs yT
  rw [hrhs', Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_eq_single (proj z)]
  · simp [PMF.uniformOfFintype_apply]
  · intro yT _ hyT; simp [Ne.symm hyT]
  · intro hz; exact False.elim (hz (Finset.mem_univ _))

/-! ### Minimal Dependency Sets & Base Case `d = 1` -/

private theorem exists_minimal_dep {m : ℕ} (d : ℕ) (h : BitString m → Bool)
    (hex : ∃ S : Finset (Fin m), #S ≤ d ∧ DependsOn h S) :
    ∃ S : Finset (Fin m), #S ≤ d ∧ DependsOn h S ∧
      ∀ r ∈ S, ∃ z₁ z₂ : BitString m, (∀ j, j ≠ r → z₁ j = z₂ j) ∧ h z₁ ≠ h z₂ := by
  classical
  let good : Finset (Finset (Fin m)) :=
    Finset.univ.filter fun S => #S ≤ d ∧ DependsOn h S
  obtain ⟨S₀, hS₀d, hS₀dep⟩ := hex
  have hne : good.Nonempty := ⟨S₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS₀d, hS₀dep⟩⟩
  obtain ⟨S, hS_mem, hS_min⟩ := good.exists_min_image Finset.card hne
  obtain ⟨hSd, hSdep⟩ := (Finset.mem_filter.mp hS_mem).2
  refine ⟨S, hSd, hSdep, fun r hr => ?_⟩
  by_contra hcon
  push Not at hcon
  have hsub : DependsOn h (S.erase r) := by
    intro x y hxy
    let x' : BitString m := fun j => if j = r then y r else x j
    have h1 : h x = h x' := hcon x x' fun j hj => by simp [x', hj]
    have h2 : h x' = h y := hSdep x' y fun j hj => by
      by_cases hjr : j = r
      · subst hjr; simp [x']
      · simp only [x', hjr, ite_false]
        exact hxy j (Finset.mem_erase.mpr ⟨hjr, hj⟩)
    exact h1.trans h2
  have herase_mem : S.erase r ∈ good :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.card_erase_le.trans hSd), hsub⟩
  have hcard_lt : (S.erase r).card < S.card := Finset.card_erase_lt_of_mem hr
  exact Nat.not_le_of_gt hcard_lt (hS_min (S.erase r) herase_mem)

private theorem isBiasedLocalNOBFSource_of_one_local {n : ℕ} {X : PMF (BitString n)}
    (hX : IsLocalSource 1 X) {δ : ℝ} (hδ : 0 ≤ δ) {t : ℕ}
    (ht : (t : ℝ) ≤ minEntropy X ∨ (t = 1 ∧ 0 < minEntropy X)) :
    InConvexHull X {Z : PMF (BitString n) | IsBiasedLocalNOBFSource δ 1 t Z} := by
  classical
  rcases hX with ⟨m, g, rfl, hdep⟩
  choose S hSd hSdep hSmin using fun i : Fin n => exists_minimal_dep 1 (fun z => g z i) (hdep i)
  let used : Finset (Fin m) := Finset.univ.biUnion S
  have hS_sub_one (i : Fin n) : #(S i) = 0 ∨ #(S i) = 1 := by
    have := hSd i; omega
  have hdep_used : ∀ z₁ z₂ : BitString m, (∀ r ∈ used, z₁ r = z₂ r) → g z₁ = g z₂ := by
    intro z₁ z₂ hz
    funext i
    exact hSdep i z₁ z₂ fun r hr => hz r (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hr⟩)
  have hcard_used : t ≤ #used := by
    by_contra hlt
    have hlt' : #used < t := Nat.lt_of_not_le hlt
    have hmin_le : minEntropy ((PMF.uniformOfFintype (BitString m)).map g) ≤ (#used : ℝ) := by
      let g_used : (used → Bool) → BitString n :=
        fun u => g (fun r => if hr : r ∈ used then u ⟨r, hr⟩ else false)
      have hfac : (PMF.uniformOfFintype (BitString m)).map g =
          ((PMF.uniformOfFintype (BitString m)).map fun z (r : used) => z r.1).map g_used := by
        rw [PMF.map_comp]
        congr 1
        funext z
        exact hdep_used z _ fun r hr => by simp [hr]
      rw [hfac]
      refine (minEntropy_map_le _ _).trans ?_
      have hproj_unif : (PMF.uniformOfFintype (BitString m)).map (fun z (r : used) => z r.1) =
          PMF.uniformOfFintype (used → Bool) := by
        let e : BitString m ≃ (used → Bool) × ({r : Fin m // r ∉ used} → Bool) :=
          { toFun := fun z => (fun r => z r.1, fun r => z r.1)
            invFun := fun p r => if hr : r ∈ used then p.1 ⟨r, hr⟩ else p.2 ⟨r, hr⟩
            left_inv := fun z => funext fun r => by by_cases hr : r ∈ used <;> simp [hr]
            right_inv := fun ⟨p₁, p₂⟩ => Prod.ext (funext fun ⟨r, hr⟩ => by simp [hr])
              (funext fun ⟨r, hr⟩ => by simp [hr]) }
        rw [show (fun z (r : used) => z r.1) = Prod.fst ∘ e from rfl, ← PMF.map_comp,
          PMF.uniformOfFintype_map_equiv]
        ext u
        rw [PMF.map_apply, tsum_fintype, PMF.uniformOfFintype_apply]
        simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
        have hsum : ∑ p : (used → Bool) × ({r : Fin m // r ∉ used} → Bool),
            (if u = p.1 then
                ((2 ^ #used * 2 ^ Fintype.card {r : Fin m // r ∉ used} : ℕ) : ENNReal)⁻¹
              else 0) =
            ((2 ^ #used : ℕ) : ENNReal)⁻¹ := by
          rw [Fintype.sum_prod_type, Finset.sum_eq_single u]
          · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
              ↓reduceIte, nsmul_eq_mul]
            have hne0_r : ((2 ^ Fintype.card {r : Fin m // r ∉ used} : ℕ) : ENNReal) ≠ 0 := by
              positivity
            have htop_r : ((2 ^ Fintype.card {r : Fin m // r ∉ used} : ℕ) : ENNReal) ≠ ⊤ :=
              ENNReal.natCast_ne_top _
            rw [Nat.cast_mul, ENNReal.mul_inv (Or.inr htop_r) (Or.inr hne0_r),
              mul_comm ((2 ^ #used : ℕ) : ENNReal)⁻¹ _, ← mul_assoc,
              ENNReal.mul_inv_cancel hne0_r htop_r, one_mul]
          · intro p₁ _ hp₁; exact Finset.sum_eq_zero fun p₂ _ => by simp [hp₁.symm]
          · intro hu; exact False.elim (hu (Finset.mem_univ _))
        simpa [PMF.uniformOfFintype_apply] using hsum
      rw [hproj_unif, minEntropy_uniformOfFintype, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_coe, Nat.cast_pow, Nat.cast_ofNat, Real.logb_two_pow]
    have ht_le_used : (#used : ℝ) < (t : ℝ) := by exact_mod_cast hlt'
    rcases ht with ht_le | ⟨rfl, hpos⟩
    · linarith
    · have hused_zero : #used = 0 := by omega
      rw [hused_zero] at hmin_le
      norm_num at hmin_le
      linarith
  obtain ⟨R, hR_sub, hR_card⟩ := Finset.exists_subset_card_eq hcard_used
  have hex_coord : ∀ r : R, ∃ i : Fin n, S i = {r.1} := by
    intro ⟨r, hr⟩
    obtain ⟨i, _, hri⟩ := Finset.mem_biUnion.mp (hR_sub hr)
    refine ⟨i, ?_⟩
    rcases hS_sub_one i with h0 | h1
    · rw [Finset.card_eq_zero.mp h0] at hri; exact False.elim (Finset.notMem_empty _ hri)
    · obtain ⟨r', hr'⟩ := Finset.card_eq_one.mp h1
      rw [hr'] at hri
      have := Finset.mem_singleton.mp hri
      subst this
      exact hr'
  choose idx hidx using hex_coord
  have hidx_inj : Function.Injective idx := by
    intro r₁ r₂ heq
    have hsing : ({r₁.1} : Finset (Fin m)) = {r₂.1} := by rw [← hidx r₁, ← hidx r₂, heq]
    exact Subtype.ext (Finset.singleton_injective hsing)
  let I : Finset (Fin n) := Finset.univ.image idx
  have hI_card : #I = t := by
    rw [Finset.card_image_of_injective _ hidx_inj, Finset.card_univ, Fintype.card_coe, hR_card]
  have hbit_bij (r : R) : ∃ c : Bool, ∀ z : BitString m, g z (idx r) = (z r.1 != c) := by
    let f0 := g (fun _ => false) (idx r)
    let f1 := g (fun j => j == r.1) (idx r)
    have hne : f0 ≠ f1 := by
      obtain ⟨z₁, z₂, _, hgn⟩ := hSmin (idx r) r.1
        (by rw [hidx r]; exact Finset.mem_singleton_self _)
      have hz1 : g z₁ (idx r) = if z₁ r.1 then f1 else f0 := by
        cases h : z₁ r.1 <;> exact hSdep (idx r) z₁ _ fun j hj => by
          rw [hidx r, Finset.mem_singleton] at hj; subst hj; simp [h]
      have hz2 : g z₂ (idx r) = if z₂ r.1 then f1 else f0 := by
        cases h : z₂ r.1 <;> exact hSdep (idx r) z₂ _ fun j hj => by
          rw [hidx r, Finset.mem_singleton] at hj; subst hj; simp [h]
      intro heq
      rw [← heq, ite_self] at hz1 hz2
      exact hgn (hz1.trans hz2.symm)
    refine ⟨f0, fun z => ?_⟩
    have hz : g z (idx r) = if z r.1 then f1 else f0 := by
      cases h : z r.1 <;> exact hSdep (idx r) z _ fun j hj => by
        rw [hidx r, Finset.mem_singleton] at hj; subst hj; simp [h]
    rw [hz]
    cases hf0 : f0 <;> cases hf1 : f1 <;> cases hzr : z r.1 <;> simp_all
  choose flip hflip using hbit_bij
  let restSet : Finset (Fin m) := Finset.univ \ R
  let toZ (w : restSet → Bool) (y : I → Bool) : BitString m := fun j =>
    if hj : j ∈ R then
      (y ⟨idx ⟨j, hj⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩) != flip ⟨j, hj⟩
    else w ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hj⟩⟩
  refine ⟨restSet → Bool, inferInstance, PMF.uniformOfFintype (restSet → Bool),
    fun w => (PMF.uniformOfFintype (I → Bool)).map fun y => g (toZ w y), ?_, ?_⟩
  · intro w _
    refine isBiasedLocalNOBFSource_mono hδ (Nat.le_refl 1) ?_
    change IsLocalNOBFSource 1 t ((PMF.uniformOfFintype (I → Bool)).map fun y => g (toZ w y))
    rw [isLocalNOBFSource_iff_uniform]
    refine ⟨I, fun y => g (toZ w y), hI_card, ?_, ?_, rfl⟩
    · intro y ⟨i, hi⟩
      obtain ⟨r, _, hri⟩ := Finset.mem_image.mp hi
      subst hri
      dsimp only
      rw [hflip r]
      simp only [toZ, dite_eq_left r.2]
      cases y ⟨idx r, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩ <;>
        cases flip r <;> rfl
    · intro j hj
      rcases hS_sub_one j with h0 | h1
      · refine ⟨∅, by simp, fun y₁ y₂ _ => ?_⟩
        exact hSdep j _ _ fun r hr => by rw [Finset.card_eq_zero.mp h0] at hr; simp at hr
      · obtain ⟨r₀, hr₀⟩ := Finset.card_eq_one.mp h1
        by_cases hmem : r₀ ∈ R
        · let r : R := ⟨r₀, hmem⟩
          let ir : I := ⟨idx r, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
          refine ⟨{ir}, by simp, fun y₁ y₂ hy => ?_⟩
          refine hSdep j _ _ fun q hq => ?_
          rw [hr₀, Finset.mem_singleton] at hq
          subst hq
          simp only [toZ, dite_eq_left hmem]
          congr 1
          exact hy ir (Finset.mem_singleton_self _)
        · refine ⟨∅, by simp, fun y₁ y₂ _ => ?_⟩
          refine hSdep j _ _ fun q hq => ?_
          rw [hr₀, Finset.mem_singleton] at hq
          subst hq
          simp [toZ, hmem]
  · have hbij : Function.Bijective (fun p : (restSet → Bool) × (I → Bool) => toZ p.1 p.2) := by
      refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩
      · rintro ⟨w₁, y₁⟩ ⟨w₂, y₂⟩ heq
        have hw : w₁ = w₂ := funext fun ⟨j, hj⟩ => by
          have hj' := (Finset.mem_sdiff.mp hj).2
          have h := congrFun heq j
          simpa [toZ, hj'] using h
        have hy : y₁ = y₂ := funext fun ⟨i, hi⟩ => by
          obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hi
          have h := congrFun heq r.1
          simp only [toZ, dite_eq_left r.2] at h
          cases h1 : y₁ ⟨idx r, hi⟩ <;> cases h2 : y₂ ⟨idx r, hi⟩ <;>
            cases h3 : flip r <;> simp_all
        exact Prod.ext hw hy
      · simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe,
          hI_card, restSet]
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ R), Finset.card_univ, Fintype.card_fin,
          ← pow_add, ← hR_card, Nat.sub_add_cancel (Finset.card_le_univ R |>.trans_eq (by simp))]
    have hprod : ((PMF.uniformOfFintype (restSet → Bool)).bind fun w =>
        (PMF.uniformOfFintype (I → Bool)).map fun y => toZ w y) =
        PMF.uniformOfFintype (BitString m) := by
      let eqv := Equiv.ofBijective _ hbij
      have h1 : (PMF.uniformOfFintype ((restSet → Bool) × (I → Bool))).map eqv =
          PMF.uniformOfFintype (BitString m) := PMF.uniformOfFintype_map_equiv eqv
      rw [← h1]
      ext z
      rw [PMF.bind_apply, PMF.map_apply, tsum_fintype, tsum_fintype, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [PMF.map_apply, tsum_fintype, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [eqv, PMF.uniformOfFintype_apply, Equiv.ofBijective_apply, Fintype.card_prod,
        Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, mul_ite, mul_zero]
      split_ifs
      · have hne0_1 : ((2 ^ #restSet : ℕ) : ENNReal) ≠ 0 := by positivity
        have htop_1 : ((2 ^ #restSet : ℕ) : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
        rw [Nat.cast_mul, ENNReal.mul_inv (Or.inl hne0_1) (Or.inl htop_1)]
      · rfl
    rw [← hprod, PMF.map_bind]
    congr 1
    funext w
    rw [PMF.map_comp]
    rfl

/-! ### Lemma 4.5 (Reduction from `d`-local sources to biased `d`-local NOBF sources) -/

private theorem stitch_law_eq {m n : ℕ} (S : Fin n → Finset (Fin m)) (I : Finset (Fin n))
    (hdisj_I : ∀ i₁ i₂ : I, i₁ ≠ i₂ → Disjoint (S i₁.1) (S i₂.1))
    (floc : ∀ i : I, (S i.1 → Bool) → Bool)
    (hp_pos : ∀ i : I, 0 < (Finset.univ.filter fun u : S i.1 → Bool => floc i u = true).card)
    (hq_pos : ∀ i : I, 0 < (Finset.univ.filter fun u : S i.1 → Bool => floc i u = false).card) :
    let Rest : Finset (Fin m) := Finset.univ \ I.biUnion S
    let Ttrue (i : I) := Finset.univ.filter fun u : S i.1 → Bool => floc i u = true
    let Tfalse (i : I) := Finset.univ.filter fun u : S i.1 → Bool => floc i u = false
    let p_cnt (i : I) : ℕ := (Ttrue i).card
    let q_cnt (i : I) : ℕ := (Tfalse i).card
    let p_coin (i : I) : PMF Bool :=
      PMF.ofFintype (fun b => if b then ((p_cnt i : ENNReal) / (2 ^ #(S i.1) : ℕ))
        else ((q_cnt i : ENNReal) / (2 ^ #(S i.1) : ℕ))) (by
        have hsum : p_cnt i + q_cnt i = 2 ^ #(S i.1) := by
          have hdisj : Disjoint (Ttrue i) (Tfalse i) :=
            Finset.disjoint_filter.mpr fun u _ h1 h2 => by rw [h1] at h2; exact Bool.noConfusion h2
          have hunion : Ttrue i ∪ Tfalse i = Finset.univ := by
            ext u
            simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
              Ttrue, Tfalse]
            cases floc i u <;> simp
          rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fun,
            Fintype.card_bool, Fintype.card_coe]
        rw [Fintype.sum_bool]
        simp only [ite_true, Bool.false_eq_true, ite_false]
        rw [← ENNReal.add_div, ← Nat.cast_add, hsum, ENNReal.div_self (by simp) (by simp)])
    let B := (∀ i : I, Ttrue i) × (∀ i : I, Tfalse i) × (Rest → Bool)
    let stitch (b : B) (a : I → Bool) : BitString m := fun r =>
      if hr : ∃ i : I, r ∈ S i.1 then
        let i := Classical.choose hr
        let hi : r ∈ S i.1 := Classical.choose_spec hr
        if a i then (b.1 i).1 ⟨r, hi⟩ else (b.2.1 i).1 ⟨r, hi⟩
      else b.2.2 ⟨r, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem =>
        let ⟨i, hiI, hri⟩ := Finset.mem_biUnion.mp hmem
        hr ⟨⟨i, hiI⟩, hri⟩⟩⟩
    (@PMF.uniformOfFintype B _ ⟨fun i => ⟨(Finset.card_pos.mp (hp_pos i)).choose,
        (Finset.card_pos.mp (hp_pos i)).choose_spec⟩,
       fun i => ⟨(Finset.card_pos.mp (hq_pos i)).choose,
        (Finset.card_pos.mp (hq_pos i)).choose_spec⟩,
       fun _ => false⟩).bind
        (fun b => (PMF.pi p_coin).map (fun a => stitch b a)) =
      PMF.uniformOfFintype (BitString m) := by
  classical
  intro Rest Ttrue Tfalse p_cnt q_cnt p_coin B stitch
  have : Nonempty B :=
    ⟨fun i => ⟨(Finset.card_pos.mp (hp_pos i)).choose,
        (Finset.card_pos.mp (hp_pos i)).choose_spec⟩,
     fun i => ⟨(Finset.card_pos.mp (hq_pos i)).choose,
        (Finset.card_pos.mp (hq_pos i)).choose_spec⟩,
     fun _ => false⟩
  have hstitch_mem (b : B) (a : I → Bool) (i : I) (r : S i.1) :
      stitch b a r.1 = if a i then (b.1 i).1 r else (b.2.1 i).1 r := by
    have hex : ∃ i' : I, r.1 ∈ S i'.1 := ⟨i, r.2⟩
    simp only [stitch, dite_eq_left hex]
    have hchoose_eq : Classical.choose hex = i := by
      by_contra hne
      exact (Finset.disjoint_left.mp (hdisj_I _ _ hne)) (Classical.choose_spec hex) r.2
    have hsub_eq : ∀ (j : I) (hj : r.1 ∈ S j.1), j = i →
        (if a j then (b.1 j).1 ⟨r.1, hj⟩ else (b.2.1 j).1 ⟨r.1, hj⟩) =
          if a i then (b.1 i).1 r else (b.2.1 i).1 r := by
      rintro j hj rfl; rfl
    exact hsub_eq _ _ hchoose_eq
  ext z
  rw [PMF.bind_apply, tsum_fintype, PMF.uniformOfFintype_apply]
  have hterm (b : B) :
      (PMF.uniformOfFintype B b) * ((PMF.pi p_coin).map (fun a => stitch b a)) z =
        (Fintype.card B : ENNReal)⁻¹ *
          ∑ a : I → Bool, if z = stitch b a then PMF.pi p_coin a else 0 := by
    rw [PMF.uniformOfFintype_apply, PMF.map_apply, tsum_fintype]
    convert rfl
  simp_rw [hterm, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  let pick_a : I → Bool := fun i => floc i (fun r => z r.1)
  have hnonzero (a : I → Bool) (b : B) :
      (if z = stitch b a then (Fintype.card B : ENNReal)⁻¹ * PMF.pi p_coin a else 0) =
        if a = pick_a ∧ (∀ i : I,
            (if pick_a i then (b.1 i).1 else (b.2.1 i).1) = fun r : S i.1 => z r.1) ∧
            b.2.2 = (fun r : Rest => z r.1) then
          (Fintype.card B : ENNReal)⁻¹ * PMF.pi p_coin pick_a
        else 0 := by
    by_cases hz : z = stitch b a
    · have ha_eq : a = pick_a := by
        funext i
        have harg : (fun r : S i.1 => z r.1) =
            fun r => if a i then (b.1 i).1 r else (b.2.1 i).1 r := by
          funext r; rw [hz, hstitch_mem b a i r]
        change a i = floc i (fun r : S i.1 => z r.1)
        rw [harg]
        cases hai : a i <;> simp only [ite_true, Bool.false_eq_true, ite_false]
        · exact ((Finset.mem_filter.mp (b.2.1 i).2).2).symm
        · exact ((Finset.mem_filter.mp (b.1 i).2).2).symm
      have hb12 : ∀ i : I,
          (if pick_a i then (b.1 i).1 else (b.2.1 i).1) = fun r : S i.1 => z r.1 := by
        intro i; funext r
        have hr := congrFun hz r.1
        rw [hstitch_mem b a i r, ha_eq] at hr
        cases hp : pick_a i <;> simpa [hp] using hr.symm
      have hb3 : b.2.2 = fun r : Rest => z r.1 := by
        funext ⟨r, hr⟩
        have hr' : ¬ ∃ i : I, r ∈ S i.1 := by
          rintro ⟨i, hri⟩
          exact (Finset.mem_sdiff.mp hr).2 (Finset.mem_biUnion.mpr ⟨i.1, i.2, hri⟩)
        have hzr := congrFun hz r
        dsimp only [stitch] at hzr
        rw [dite_eq_right hr'] at hzr
        exact hzr.symm
      simp only [hz, ha_eq, hb12, hb3, implies_true, and_self, ite_true]
    · have hneg : ¬ (a = pick_a ∧ (∀ i : I,
          (if pick_a i then (b.1 i).1 else (b.2.1 i).1) = fun r : S i.1 => z r.1) ∧
          b.2.2 = (fun r : Rest => z r.1)) := by
        rintro ⟨rfl, hb12, hb3⟩
        apply hz
        funext r
        by_cases hr : ∃ i : I, r ∈ S i.1
        · obtain ⟨i, hi⟩ := hr
          have hsm := hstitch_mem b pick_a i ⟨r, hi⟩
          have hzi := congrFun (hb12 i) ⟨r, hi⟩
          rw [hsm, ← hzi]
          cases pick_a i <;> rfl
        · have hrr : r ∈ Rest := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem =>
            let ⟨i, hiI, hri⟩ := Finset.mem_biUnion.mp hmem; hr ⟨⟨i, hiI⟩, hri⟩⟩
          have hbz := congrFun hb3 ⟨r, hrr⟩
          dsimp only [stitch]
          rw [dite_eq_right hr]
          exact hbz.symm
      simp only [hz, hneg, ite_false]
  simp_rw [hnonzero]
  rw [Finset.sum_eq_single pick_a]
  · have hgood_card :
        (Finset.univ.filter fun b : B =>
          (∀ i : I, (if pick_a i then (b.1 i).1 else (b.2.1 i).1) =
              fun r : S i.1 => z r.1) ∧ b.2.2 = fun r : Rest => z r.1).card =
          ∏ i : I, if pick_a i then q_cnt i else p_cnt i := by
      let Bfilter := Finset.univ.filter fun b : B =>
        (∀ i : I, (if pick_a i then (b.1 i).1 else (b.2.1 i).1) =
            fun r : S i.1 => z r.1) ∧ b.2.2 = fun r : Rest => z r.1
      let tgt := ∀ i : I, {u : S i.1 → Bool // floc i u = !pick_a i}
      let toTgt : Bfilter → tgt := fun ⟨b, _⟩ i =>
        if hp : pick_a i then
          ⟨(b.2.1 i).1, by rw [hp, Bool.not_true]; exact (Finset.mem_filter.mp (b.2.1 i).2).2⟩
        else
          ⟨(b.1 i).1, by
            rw [Bool.eq_false_iff.mpr hp, Bool.not_false]
            exact (Finset.mem_filter.mp (b.1 i).2).2⟩
      have hbi : Function.Bijective toTgt := by
        refine ⟨?_, ?_⟩
        · rintro ⟨⟨u₁, v₁, w₁⟩, hb₁⟩ ⟨⟨u₂, v₂, w₂⟩, hb₂⟩ heq
          obtain ⟨huv1, hw1⟩ := (Finset.mem_filter.mp hb₁).2
          obtain ⟨huv2, hw2⟩ := (Finset.mem_filter.mp hb₂).2
          have hw : w₁ = w₂ := hw1.trans hw2.symm
          have hu : u₁ = u₂ := funext fun i => by
            by_cases hp : pick_a i
            · have h1 := huv1 i; have h2 := huv2 i
              simp only [hp, ite_true] at h1 h2
              exact Subtype.ext (h1.trans h2.symm)
            · have h := congrArg Subtype.val (congrFun heq i)
              simp only [toTgt, dite_eq_right hp] at h
              exact Subtype.ext h
          have hv : v₁ = v₂ := funext fun i => by
            by_cases hp : pick_a i
            · have h := congrArg Subtype.val (congrFun heq i)
              simp only [toTgt, dite_eq_left hp] at h
              exact Subtype.ext h
            · have h1 := huv1 i; have h2 := huv2 i
              simp only [hp] at h1 h2
              exact Subtype.ext (h1.trans h2.symm)
          subst hw; subst hu; subst hv; rfl
        · intro g_tgt
          let hu_ex (i : I) : Ttrue i :=
            if hp : pick_a i then
              ⟨fun r => z r.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩⟩
            else
              ⟨(g_tgt i).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                (g_tgt i).2.trans (by simp [Bool.eq_false_iff.mpr hp])⟩⟩
          let hv_ex (i : I) : Tfalse i :=
            if hp : pick_a i then
              ⟨(g_tgt i).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                (g_tgt i).2.trans (by simp [hp])⟩⟩
            else
              ⟨fun r => z r.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                Bool.eq_false_iff.mpr hp⟩⟩
          refine ⟨⟨⟨hu_ex, hv_ex, fun r => z r.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            fun i => by
              by_cases hp : pick_a i
              · rw [ite_eq_left hp]; dsimp only [hu_ex]; rw [dite_eq_left hp]
              · rw [ite_eq_right hp]; dsimp only [hv_ex]; rw [dite_eq_right hp],
            rfl⟩⟩, ?_⟩
          funext i
          apply Subtype.ext
          by_cases hp : pick_a i
          · simp only [toTgt, hv_ex, dite_eq_left hp]
          · simp only [toTgt, hu_ex, dite_eq_right hp]
      rw [← Fintype.card_coe, Fintype.card_of_bijective hbi, Fintype.card_pi]
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases hp : pick_a i
      · simp only [hp, ite_true, Bool.not_true, q_cnt, Tfalse, Fintype.card_subtype]
      · simp only [hp, Bool.false_eq_true, ite_false, Bool.not_false, p_cnt, Ttrue,
          Fintype.card_subtype]
    have hsum_filt : ∑ x : B, (if pick_a = pick_a ∧ (∀ i : I,
        (if pick_a i then (x.1 i).1 else (x.2.1 i).1) = fun r : S i.1 => z r.1) ∧
        x.2.2 = (fun r : Rest => z r.1) then
        (Fintype.card B : ENNReal)⁻¹ * PMF.pi p_coin pick_a else 0) =
        ((∏ i : I, if pick_a i then q_cnt i else p_cnt i : ℕ) : ENNReal) *
          ((Fintype.card B : ENNReal)⁻¹ * PMF.pi p_coin pick_a) := by
      simp only [true_and]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hgood_card]
    rw [hsum_filt]
    have hcard_B : (Fintype.card B : ENNReal) =
        (∏ i : I, (p_cnt i : ENNReal)) * (∏ i : I, (q_cnt i : ENNReal)) *
          ((2 ^ #Rest : ℕ) : ENNReal) := by
      have h1 : Fintype.card (∀ i : I, Ttrue i) = ∏ i : I, p_cnt i := by
        rw [Fintype.card_pi]; simp only [Fintype.card_coe]; rfl
      have h2 : Fintype.card (∀ i : I, Tfalse i) = ∏ i : I, q_cnt i := by
        rw [Fintype.card_pi]; simp only [Fintype.card_coe]; rfl
      have h3 : Fintype.card (Rest → Bool) = 2 ^ #Rest := by
        rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
      dsimp only [B]
      rw [Fintype.card_prod, Fintype.card_prod, h1, h2, h3, Nat.cast_mul, Nat.cast_mul,
        Nat.cast_prod, Nat.cast_prod]
      ring
    have hpi_pick : PMF.pi p_coin pick_a =
        (∏ i : I, if pick_a i then (p_cnt i : ENNReal) else (q_cnt i : ENNReal)) /
          ∏ i : I, ((2 ^ #(S i.1) : ℕ) : ENNReal) := by
      have hcoin (i : I) : p_coin i (pick_a i) =
          (if pick_a i then (p_cnt i : ENNReal) else (q_cnt i : ENNReal)) /
            ((2 ^ #(S i.1) : ℕ) : ENNReal) := by
        by_cases hp : pick_a i
        · simp [p_coin, PMF.ofFintype_apply, hp]
        · simp [p_coin, PMF.ofFintype_apply, hp]
      rw [PMF.pi_apply]
      simp_rw [hcoin]
      have hprod_div (s : Finset I) :
          (∏ i ∈ s, (if pick_a i then (p_cnt i : ENNReal) else (q_cnt i : ENNReal)) /
              ((2 ^ #(S i.1) : ℕ) : ENNReal)) =
            (∏ i ∈ s, if pick_a i then (p_cnt i : ENNReal) else (q_cnt i : ENNReal)) /
              ∏ i ∈ s, ((2 ^ #(S i.1) : ℕ) : ENNReal) := by
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.prod_insert ha, ih]
          have ha0 : ((2 ^ #(S a.1) : ℕ) : ENNReal) ≠ 0 := by positivity
          have hatop : ((2 ^ #(S a.1) : ℕ) : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
          have hs0 : (∏ i ∈ s, ((2 ^ #(S i.1) : ℕ) : ENNReal)) ≠ 0 :=
            Finset.prod_ne_zero_iff.mpr fun _ _ => by positivity
          rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
            ENNReal.mul_inv (Or.inl ha0) (Or.inl hatop)]
          ring
      exact hprod_div Finset.univ
    have hsum_m : (∑ i : I, #(S i.1)) + #Rest = m := by
      have huniv_eq : (I.biUnion S) ∪ Rest = Finset.univ :=
        Finset.union_sdiff_of_subset (Finset.subset_univ _)
      have hdisj_ur : Disjoint (I.biUnion S) Rest := disjoint_sdiff_self_right
      have hcard_bi : #(I.biUnion S) = ∑ i : I, #(S i.1) := by
        rw [Finset.card_biUnion (fun i₁ hi1 i₂ hi2 hne =>
          hdisj_I ⟨i₁, hi1⟩ ⟨i₂, hi2⟩ (fun h => hne (congrArg Subtype.val h)))]
        exact (Finset.sum_attach I (fun i => #(S i))).symm
      rw [← hcard_bi, (Finset.card_union_of_disjoint hdisj_ur).symm, huniv_eq,
        Finset.card_univ, Fintype.card_fin]
    rw [hpi_pick, hcard_B]
    have hprod_pq :
        ((∏ i : I, if pick_a i then (q_cnt i : ENNReal) else (p_cnt i : ENNReal)) : ENNReal) *
          (∏ i : I, if pick_a i then (p_cnt i : ENNReal) else (q_cnt i : ENNReal)) =
        (∏ i : I, (p_cnt i : ENNReal)) * (∏ i : I, (q_cnt i : ENNReal)) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases hp : pick_a i
      · simp only [hp, ite_true, mul_comm]
      · simp only [hp, Bool.false_eq_true, ite_false]
    have hP_ne0 : (∏ i : I, (p_cnt i : ENNReal)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => Nat.cast_ne_zero.mpr (hp_pos i).ne'
    have hQ_ne0 : (∏ i : I, (q_cnt i : ENNReal)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => Nat.cast_ne_zero.mpr (hq_pos i).ne'
    have hP_top : (∏ i : I, (p_cnt i : ENNReal)) ≠ ⊤ :=
      ENNReal.prod_ne_top (fun _ _ => ENNReal.natCast_ne_top _)
    have hQ_top : (∏ i : I, (q_cnt i : ENNReal)) ≠ ⊤ :=
      ENNReal.prod_ne_top (fun _ _ => ENNReal.natCast_ne_top _)
    have hS_pow : (∏ i : I, ((2 ^ #(S i.1) : ℕ) : ENNReal)) * ((2 ^ #Rest : ℕ) : ENNReal) =
        ((2 ^ m : ℕ) : ENNReal) := by
      calc
        (∏ i : I, ((2 ^ #(S i.1) : ℕ) : ENNReal)) * ((2 ^ #Rest : ℕ) : ENNReal)
          = ((∏ i : I, 2 ^ #(S i.1) : ℕ) : ENNReal) * ((2 ^ #Rest : ℕ) : ENNReal) := by
            rw [Nat.cast_prod]
        _ = ((2 ^ (∑ i : I, #(S i.1)) * 2 ^ #Rest : ℕ) : ENNReal) := by
            rw [Nat.cast_mul, Finset.prod_pow_eq_pow_sum]
        _ = ((2 ^ m : ℕ) : ENNReal) := by rw [← pow_add, hsum_m]
    have hcast_q : ((∏ i : I, if pick_a i then q_cnt i else p_cnt i : ℕ) : ENNReal) =
        ∏ i : I, if pick_a i then (q_cnt i : ENNReal) else (p_cnt i : ENNReal) := by
      rw [Nat.cast_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      split_ifs <;> rfl
    have h2R_ne0 : ((2 ^ #Rest : ℕ) : ENNReal) ≠ 0 := by positivity
    have h2R_top : ((2 ^ #Rest : ℕ) : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
    calc
      (↑(∏ i : I, if pick_a i then q_cnt i else p_cnt i) : ENNReal) *
          (((∏ i : I, (p_cnt i : ENNReal)) * (∏ i : I, (q_cnt i : ENNReal)) *
            ((2 ^ #Rest : ℕ) : ENNReal))⁻¹ *
            ((∏ i : I, if pick_a i then (p_cnt i : ENNReal) else (q_cnt i : ENNReal)) /
              ∏ i : I, ((2 ^ #(S i.1) : ℕ) : ENNReal)))
        = (((∏ i : I, if pick_a i then (q_cnt i : ENNReal) else (p_cnt i : ENNReal)) *
              (∏ i : I, if pick_a i then (p_cnt i : ENNReal) else (q_cnt i : ENNReal))) *
              ((∏ i : I, (p_cnt i : ENNReal)) * (∏ i : I, (q_cnt i : ENNReal)) *
                ((2 ^ #Rest : ℕ) : ENNReal))⁻¹) /
            ∏ i : I, ((2 ^ #(S i.1) : ℕ) : ENNReal) := by
          rw [hcast_q, div_eq_mul_inv, div_eq_mul_inv]
          ring
      _ = ((∏ i : I, (p_cnt i : ENNReal)) * (∏ i : I, (q_cnt i : ENNReal))) *
            ((∏ i : I, (p_cnt i : ENNReal)) * (∏ i : I, (q_cnt i : ENNReal)) *
              ((2 ^ #Rest : ℕ) : ENNReal))⁻¹ /
            ∏ i : I, ((2 ^ #(S i.1) : ℕ) : ENNReal) := by
          rw [hprod_pq]
      _ = (((2 ^ #Rest : ℕ) : ENNReal))⁻¹ / ∏ i : I, ((2 ^ #(S i.1) : ℕ) : ENNReal) := by
          rw [ENNReal.mul_inv (Or.inl (mul_ne_zero hP_ne0 hQ_ne0))
            (Or.inl (ENNReal.mul_ne_top hP_top hQ_top)), ← mul_assoc,
            ENNReal.mul_inv_cancel (mul_ne_zero hP_ne0 hQ_ne0)
              (ENNReal.mul_ne_top hP_top hQ_top), one_mul]
      _ = (((2 ^ m : ℕ) : ENNReal))⁻¹ := by
          rw [div_eq_mul_inv, mul_comm ((2 ^ #Rest : ℕ) : ENNReal)⁻¹ _,
            ← ENNReal.mul_inv (Or.inr h2R_top) (Or.inr h2R_ne0), hS_pow]
      _ = (Fintype.card (BitString m) : ENNReal)⁻¹ := by simp
  · intro a _ ha
    exact Finset.sum_eq_zero fun b _ => by simp only [ha, false_and, ite_false]
  · intro hp; exact False.elim (hp (Finset.mem_univ _))

private theorem lemma_4_5_step {n d t : ℕ} (hd : 2 ≤ d) {X : PMF (BitString n)}
    (hX : IsLocalSource d X) {k : ℝ} (hk : k ≤ minEntropy X) :
    InConvexHull X {Z : PMF (BitString n) | IsBiasedLocalNOBFSource (1 - (2 : ℝ)⁻¹ ^ d) d t Z} ∨
      InConvexHull X {Z : PMF (BitString n) |
        IsLocalSource (d - 1) Z ∧ k - ((t - 1 : ℕ) : ℝ) * d ≤ minEntropy Z} := by
  classical
  rcases hX with ⟨m, g, rfl, hdep⟩
  choose S hSd hSdep hSmin using fun i : Fin n => exists_minimal_dep d (fun z => g z i) (hdep i)
  have hnonconst : ∀ i, (S i).Nonempty →
      ∃ z₀ z₁ : BitString m, g z₀ i = false ∧ g z₁ i = true := by
    intro i ⟨r, hr⟩
    obtain ⟨z₁, z₂, _, hne⟩ := hSmin i r hr
    cases h1 : g z₁ i <;> cases h2 : g z₂ i
    · exact False.elim (hne (h1.trans h2.symm))
    · exact ⟨z₁, z₂, h1, h2⟩
    · exact ⟨z₂, z₁, h2, h1⟩
    · exact False.elim (hne (h1.trans h2.symm))
  let cands : Finset (Finset (Fin n)) :=
    Finset.univ.filter fun T =>
      (∀ i ∈ T, (S i).Nonempty) ∧
        ∀ i ∈ T, ∀ j ∈ T, i ≠ j → Disjoint (S i) (S j)
  have hcands_ne : cands.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
  obtain ⟨T, hT_mem, hT_max⟩ := cands.exists_max_image Finset.card hcands_ne
  obtain ⟨hT_ne, hT_disj⟩ := (Finset.mem_filter.mp hT_mem).2
  by_cases hτ : #T < t
  · right
    let U : Finset (Fin m) := T.biUnion S
    have hU_card : #U ≤ #T * d :=
      (Finset.card_biUnion_le).trans ((Finset.sum_le_sum fun i _ => hSd i).trans_eq (by simp))
    have hU_lt : (#U : ℝ) ≤ ((t - 1 : ℕ) : ℝ) * d := by
      have hT_le : #T ≤ t - 1 := Nat.le_pred_of_lt hτ
      have hTd : #T * d ≤ (t - 1) * d := Nat.mul_le_mul_right d hT_le
      exact_mod_cast hU_card.trans hTd
    refine ⟨U → Bool, inferInstance, PMF.uniformOfFintype (U → Bool),
      fun yU => (PMF.uniformOfFintype (BitString m)).map
        (fun z => g (fun r => if hr : r ∈ U then yU ⟨r, hr⟩ else z r)),
      ?_, uniformOfFintype_map_cond U g⟩
    intro yU _
    refine ⟨?_, ?_⟩
    · refine ⟨m, fun z => g (fun r => if hr : r ∈ U then yU ⟨r, hr⟩ else z r), rfl, fun j => ?_⟩
      refine ⟨S j \ U, ?_, fun z₁ z₂ hz => ?_⟩
      · by_cases hSj : (S j).Nonempty
        · have hnotdisj : ¬ Disjoint (S j) U := by
            by_cases hjT : j ∈ T
            · intro hd_disj
              have hsub : S j ⊆ U := Finset.subset_biUnion_of_mem S hjT
              obtain ⟨r, hr⟩ := hSj
              exact (Finset.disjoint_left.mp hd_disj) hr (hsub hr)
            · intro hd_disj
              let T' := insert j T
              have hT'_mem : T' ∈ cands := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                fun i hi => by
                  rcases Finset.mem_insert.mp hi with rfl | hiT
                  · exact hSj
                  · exact hT_ne i hiT,
                fun i hi k hk hik => by
                  rcases Finset.mem_insert.mp hi with rfl | hiT <;>
                    rcases Finset.mem_insert.mp hk with rfl | hkT
                  · exact False.elim (hik rfl)
                  · exact Finset.disjoint_of_subset_right
                      (Finset.subset_biUnion_of_mem S hkT) hd_disj
                  · exact (Finset.disjoint_of_subset_right
                      (Finset.subset_biUnion_of_mem S hiT) hd_disj).symm
                  · exact hT_disj i hiT k hkT hik⟩
              have hle := hT_max T' hT'_mem
              rw [Finset.card_insert_of_notMem hjT] at hle
              omega
          rw [Finset.not_disjoint_iff] at hnotdisj
          obtain ⟨r, hrS, hrU⟩ := hnotdisj
          have hcard_lt : #(S j \ U) < #(S j) := by
            have : S j \ U ⊂ S j := Finset.ssubset_iff_subset_ne.mpr
              ⟨Finset.sdiff_subset, fun heq => by
                have := heq ▸ hrS
                exact (Finset.mem_sdiff.mp this).2 hrU⟩
            exact Finset.card_lt_card this
          have := hSd j
          omega
        · rw [Finset.not_nonempty_iff_eq_empty.mp hSj]
          simp
      · refine hSdep j _ _ fun r hr => ?_
        by_cases hrU : r ∈ U
        · simp [hrU]
        · simp only [hrU, dite_eq_right, not_false_eq_true]
          exact hz r (Finset.mem_sdiff.mpr ⟨hr, hrU⟩)
    · have hcond := minEntropy_cond_uniform_bits U g yU
      linarith
  · left
    obtain ⟨I, hI_sub, hI_card⟩ := Finset.exists_subset_card_eq (Nat.le_of_not_lt hτ)
    let Rest : Finset (Fin m) := Finset.univ \ I.biUnion S
    let floc : ∀ i : I, (S i.1 → Bool) → Bool := fun i u =>
      g (fun r => if hr : r ∈ S i.1 then u ⟨r, hr⟩ else false) i.1
    have hfloc_eq (i : I) (z : BitString m) :
        floc i (fun r => z r.1) = g z i.1 :=
      hSdep i.1 _ z fun r hr => by simp [hr]
    have hne_sets (i : I) :
        (Finset.univ.filter fun u : S i.1 → Bool => floc i u = true).Nonempty ∧
          (Finset.univ.filter fun u : S i.1 → Bool => floc i u = false).Nonempty := by
      obtain ⟨z₀, z₁, hz0, hz1⟩ := hnonconst i.1 (hT_ne i.1 (hI_sub i.2))
      refine ⟨⟨fun r => z₁ r.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩,
        ⟨fun r => z₀ r.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩⟩
      · have := hfloc_eq i z₁; simpa [hz1] using this
      · have := hfloc_eq i z₀; simpa [hz0] using this
    let Ttrue (i : I) := Finset.univ.filter fun u : S i.1 → Bool => floc i u = true
    let Tfalse (i : I) := Finset.univ.filter fun u : S i.1 → Bool => floc i u = false
    let p_cnt (i : I) : ℕ := (Ttrue i).card
    let q_cnt (i : I) : ℕ := (Tfalse i).card
    have hp_pos (i : I) : 0 < p_cnt i := Finset.card_pos.mpr (hne_sets i).1
    have hq_pos (i : I) : 0 < q_cnt i := Finset.card_pos.mpr (hne_sets i).2
    have hpq_sum (i : I) : p_cnt i + q_cnt i = 2 ^ #(S i.1) := by
      have hdisj : Disjoint (Ttrue i) (Tfalse i) := Finset.disjoint_filter.mpr fun u _ h1 h2 => by
        rw [h1] at h2; exact Bool.noConfusion h2
      have hunion : Ttrue i ∪ Tfalse i = Finset.univ := by
        ext u
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Ttrue,
          Tfalse]
        cases floc i u <;> simp
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_coe]
    let p_coin (i : I) : PMF Bool :=
      PMF.ofFintype (fun b => if b then ((p_cnt i : ENNReal) / (2 ^ #(S i.1) : ℕ))
        else ((q_cnt i : ENNReal) / (2 ^ #(S i.1) : ℕ))) (by
        rw [Fintype.sum_bool]
        simp only [ite_true, Bool.false_eq_true, ite_false]
        rw [← ENNReal.add_div, ← Nat.cast_add, hpq_sum i, ENNReal.div_self (by simp) (by simp)])
    have hp_bias (i : I) :
        |(p_coin i true).toReal - (p_coin i false).toReal| ≤ 1 - (2 : ℝ)⁻¹ ^ d := by
      simp only [p_coin, PMF.ofFintype_apply, ite_true, Bool.false_eq_true, ite_false]
      have hp_toR : ((p_cnt i : ENNReal) / ((2 ^ #(S i.1) : ℕ) : ENNReal)).toReal =
          (p_cnt i : ℝ) / (2 ^ #(S i.1) : ℝ) := by
        rw [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
        norm_cast
      have hq_toR : ((q_cnt i : ENNReal) / ((2 ^ #(S i.1) : ℕ) : ENNReal)).toReal =
          (q_cnt i : ℝ) / (2 ^ #(S i.1) : ℝ) := by
        rw [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
        norm_cast
      rw [hp_toR, hq_toR, ← sub_div]
      have hsumR : (p_cnt i : ℝ) + (q_cnt i : ℝ) = (2 : ℝ) ^ #(S i.1) := by exact_mod_cast hpq_sum i
      have hp1 : (1 : ℝ) ≤ p_cnt i := by exact_mod_cast hp_pos i
      have hq1 : (1 : ℝ) ≤ q_cnt i := by exact_mod_cast hq_pos i
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ #(S i.1) := by positivity
      have habs : |(p_cnt i : ℝ) - (q_cnt i : ℝ)| ≤ (2 : ℝ) ^ #(S i.1) - 2 := by
        rw [abs_le]; constructor <;> linarith
      calc
        |((p_cnt i : ℝ) - (q_cnt i : ℝ)) / (2 : ℝ) ^ #(S i.1)|
          = |(p_cnt i : ℝ) - (q_cnt i : ℝ)| / (2 : ℝ) ^ #(S i.1) := by
            rw [abs_div, abs_of_pos h2pos]
        _ ≤ ((2 : ℝ) ^ #(S i.1) - 2) / (2 : ℝ) ^ #(S i.1) :=
            div_le_div_of_nonneg_right habs h2pos.le
        _ = 1 - 2 * (2 : ℝ)⁻¹ ^ #(S i.1) := by
            rw [sub_div, div_self h2pos.ne', div_eq_mul_inv, inv_pow]
        _ ≤ 1 - (2 : ℝ)⁻¹ ^ d := by
            have hpow_le : (2 : ℝ)⁻¹ ^ d ≤ 2 * (2 : ℝ)⁻¹ ^ #(S i.1) := by
              have hs_le : (2 : ℝ)⁻¹ ^ d ≤ (2 : ℝ)⁻¹ ^ #(S i.1) :=
                pow_le_pow_of_le_one (by positivity) (by norm_num) (hSd i.1)
              have : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ #(S i.1) := by positivity
              linarith
            linarith
    let B := (∀ i : I, Ttrue i) × (∀ i : I, Tfalse i) × (Rest → Bool)
    have : Nonempty B :=
      ⟨fun i => ⟨(hne_sets i).1.choose, (hne_sets i).1.choose_spec⟩,
       fun i => ⟨(hne_sets i).2.choose, (hne_sets i).2.choose_spec⟩,
       fun _ => false⟩
    have hdisj_I : ∀ i₁ i₂ : I, i₁ ≠ i₂ → Disjoint (S i₁.1) (S i₂.1) := fun i₁ i₂ h =>
      hT_disj i₁.1 (hI_sub i₁.2) i₂.1 (hI_sub i₂.2) (fun heq => h (Subtype.ext heq))
    let stitch (b : B) (a : I → Bool) : BitString m := fun r =>
      if hr : ∃ i : I, r ∈ S i.1 then
        let i := Classical.choose hr
        let hi : r ∈ S i.1 := Classical.choose_spec hr
        if a i then (b.1 i).1 ⟨r, hi⟩ else (b.2.1 i).1 ⟨r, hi⟩
      else b.2.2 ⟨r, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem =>
        let ⟨i, hiI, hri⟩ := Finset.mem_biUnion.mp hmem
        hr ⟨⟨i, hiI⟩, hri⟩⟩⟩
    have hstitch_mem (b : B) (a : I → Bool) (i : I) (r : S i.1) :
        stitch b a r.1 = if a i then (b.1 i).1 r else (b.2.1 i).1 r := by
      have hex : ∃ i' : I, r.1 ∈ S i'.1 := ⟨i, r.2⟩
      simp only [stitch, dite_eq_left hex]
      have hchoose_eq : Classical.choose hex = i := by
        by_contra hne
        exact (Finset.disjoint_left.mp (hdisj_I _ _ hne)) (Classical.choose_spec hex) r.2
      have hsub_eq : ∀ (j : I) (hj : r.1 ∈ S j.1), j = i →
          (if a j then (b.1 j).1 ⟨r.1, hj⟩ else (b.2.1 j).1 ⟨r.1, hj⟩) =
            if a i then (b.1 i).1 r else (b.2.1 i).1 r := by
        rintro j hj rfl; rfl
      exact hsub_eq _ _ hchoose_eq
    refine ⟨B, inferInstance, PMF.uniformOfFintype B,
      fun b => (PMF.pi p_coin).map (fun a => g (stitch b a)), ?_, ?_⟩
    · intro b _
      refine ⟨I, p_coin, fun a => g (stitch b a), hI_card, hp_bias, ?_, ?_, rfl⟩
      · intro a i
        dsimp only
        rw [← hfloc_eq i (stitch b a)]
        have harg : (fun r : S i.1 => stitch b a r.1) =
            fun r => if a i then (b.1 i).1 r else (b.2.1 i).1 r :=
          funext fun r => hstitch_mem b a i r
        rw [harg]
        cases hai : a i <;> simp only [ite_true, Bool.false_eq_true, ite_false]
        · exact (Finset.mem_filter.mp (b.2.1 i).2).2
        · exact (Finset.mem_filter.mp (b.1 i).2).2
      · intro j hj
        obtain ⟨Tj, hTjd, hTjdep⟩ := hdep j
        let Qj : Finset I := Finset.univ.filter fun i : I => ¬ Disjoint (S i.1) Tj
        have hQjd : #Qj ≤ d := by
          have hex_w (i : Qj) : ∃ r : Fin m, r ∈ S i.1.1 ∧ r ∈ Tj := by
            have := (Finset.mem_filter.mp i.2).2
            rw [Finset.not_disjoint_iff] at this
            exact this
          let w (i : Qj) : Tj := ⟨Classical.choose (hex_w i), (Classical.choose_spec (hex_w i)).2⟩
          have hw_inj : Function.Injective w := by
            intro i₁ i₂ h
            by_contra hne
            have h1 := (Classical.choose_spec (hex_w i₁)).1
            have h2 := (Classical.choose_spec (hex_w i₂)).1
            have hce : Classical.choose (hex_w i₁) = Classical.choose (hex_w i₂) :=
              congrArg Subtype.val h
            rw [← hce] at h2
            exact (Finset.disjoint_left.mp
              (hdisj_I i₁.1 i₂.1 (fun he => hne (Subtype.ext he)))) h1 h2
          have hle := Fintype.card_le_of_injective w hw_inj
          simp only [Fintype.card_coe] at hle
          exact hle.trans hTjd
        refine ⟨Qj, hQjd, fun a₁ a₂ ha => ?_⟩
        refine hTjdep _ _ fun r hr => ?_
        by_cases hri : ∃ i : I, r ∈ S i.1
        · obtain ⟨i, hi⟩ := hri
          have hiQ : i ∈ Qj := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Finset.not_disjoint_iff.mpr ⟨r, hi, hr⟩⟩
          change stitch b a₁ (⟨r, hi⟩ : S i.1).1 = stitch b a₂ (⟨r, hi⟩ : S i.1).1
          rw [hstitch_mem b a₁ i ⟨r, hi⟩, hstitch_mem b a₂ i ⟨r, hi⟩, ha i hiQ]
        · dsimp only [stitch]
          rw [dite_eq_right hri, dite_eq_right hri]
    · have hstitch_law := stitch_law_eq S I hdisj_I floc hp_pos hq_pos
      rw [← hstitch_law, PMF.map_bind]
      congr 1
      funext b
      rw [PMF.map_comp]
      rfl

private theorem lemma_4_5_rec (d : ℕ) (hd : 1 ≤ d) {n t : ℕ} {X : PMF (BitString n)}
    (hX : IsLocalSource d X) {k : ℝ} (hk : k ≤ minEntropy X)
    (ht : (t = 1 ∧ 0 < k) ∨ (((t - 1 : ℕ) : ℝ) * ((d : ℝ) ^ 2 - 1) + (t : ℝ) ≤ k))
    (δ : ℝ) (hδ : 1 - (2 : ℝ)⁻¹ ^ d ≤ δ) :
    InConvexHull X {Z : PMF (BitString n) | IsBiasedLocalNOBFSource δ d t Z} := by
  induction d generalizing X k with
  | zero => omega
  | succ d ih =>
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hd) with rfl | hd1
    · refine isBiasedLocalNOBFSource_of_one_local hX
        (by linarith [show (2 : ℝ)⁻¹ ^ 1 ≤ 1 by norm_num]) ?_
      rcases ht with ⟨rfl, hk_pos⟩ | ht_le
      · exact Or.inr ⟨rfl, hk_pos.trans_le hk⟩
      · left
        have hzero : (((0 + 1 : ℕ) : ℝ) ^ 2 - 1) = 0 := by norm_num
        rw [hzero, mul_zero, zero_add] at ht_le
        exact ht_le.trans hk
    · have hd2 : 2 ≤ d + 1 := by omega
      rcases lemma_4_5_step hd2 hX hk with h1 | h2
      · exact inConvexHull_mono (fun Z hZ => isBiasedLocalNOBFSource_mono hδ le_rfl hZ) h1
      · rcases h2 with ⟨ι, _, μ, F, hF, rfl⟩
        refine inConvexHull_bind fun i hi => ?_
        have hloc' : IsLocalSource d (F i) := (hF i hi).1
        have hk' : k - ((t - 1 : ℕ) : ℝ) * (d + 1) ≤ minEntropy (F i) := by
          simpa [Nat.cast_add, Nat.cast_one] using (hF i hi).2
        have ht' : (t = 1 ∧ 0 < k - ((t - 1 : ℕ) : ℝ) * (d + 1)) ∨
            (((t - 1 : ℕ) : ℝ) * ((d : ℝ) ^ 2 - 1) + (t : ℝ) ≤
              k - ((t - 1 : ℕ) : ℝ) * (d + 1)) := by
          rcases ht with ⟨rfl, hk_pos⟩ | ht_le
          · left; simpa using hk_pos
          · right
            have ht0 : (0 : ℝ) ≤ ((t - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
            have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
            have hsub :
                ((t - 1 : ℕ) : ℝ) * ((d : ℝ) ^ 2 - 1) + (t : ℝ) +
                  ((t - 1 : ℕ) : ℝ) * ((d : ℝ) + 1) ≤
                  ((t - 1 : ℕ) : ℝ) * (((d + 1 : ℕ) : ℝ) ^ 2 - 1) + (t : ℝ) := by
              push_cast
              nlinarith
            linarith
        have hδ' : 1 - (2 : ℝ)⁻¹ ^ d ≤ δ := by
          have hpow : (2 : ℝ)⁻¹ ^ (d + 1) ≤ (2 : ℝ)⁻¹ ^ d :=
            pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_succ d)
          linarith
        exact inConvexHull_mono (fun Z hZ => isBiasedLocalNOBFSource_mono le_rfl (Nat.le_succ d) hZ)
          (ih (by omega) hloc' hk' ht' hδ')

/-- **Lemma 4.5**: Every `d`-local source (`d ≥ 1`) with min-entropy `≥ k` lies in the convex hull
of `(δ, k')`-biased `d`-local NOBF sources with `δ ≤ 1 - 2 ^ (-d)` and `k' ≥ k / (2 d^2)`. -/
theorem lemma_4_5 {n d : ℕ} (hd : 1 ≤ d) {X : PMF (BitString n)} {k : ℝ}
    (hX : IsLocalSource d X) (hk : k ≤ minEntropy X) :
    ∃ k' : ℕ, k / (2 * (d : ℝ) ^ 2) ≤ (k' : ℝ) ∧
      InConvexHull X {Z : PMF (BitString n) |
        IsBiasedLocalNOBFSource (1 - (2 : ℝ)⁻¹ ^ d) d k' Z} := by
  have hd2_pos : (0 : ℝ) < 2 * (d : ℝ) ^ 2 := by positivity
  by_cases hk0 : k ≤ 0
  · refine ⟨0, ?_, ?_⟩
    · simpa using div_nonpos_of_nonpos_of_nonneg hk0 hd2_pos.le
    · exact lemma_4_5_rec d hd hX (minEntropy_nonneg X)
        (Or.inr (by norm_num)) (1 - (2 : ℝ)⁻¹ ^ d) le_rfl
  push Not at hk0
  let t : ℕ := Nat.ceil (k / (2 * (d : ℝ) ^ 2))
  have ht_ge : k / (2 * (d : ℝ) ^ 2) ≤ (t : ℝ) := Nat.le_ceil _
  have ht_pos : 1 ≤ t := Nat.ceil_pos.mpr (div_pos hk0 hd2_pos)
  refine ⟨t, ht_ge, lemma_4_5_rec d hd hX hk ?_ (1 - (2 : ℝ)⁻¹ ^ d) le_rfl⟩
  by_cases ht1 : t = 1
  · exact Or.inl ⟨ht1, hk0⟩
  · right
    have ht2 : 2 ≤ t := by omega
    have hgt1 : 1 < k / (2 * (d : ℝ) ^ 2) := by
      by_contra hle
      push Not at hle
      have : t ≤ 1 := Nat.ceil_le.mpr (by simpa using hle)
      omega
    have hk_gt : 2 * (d : ℝ) ^ 2 < k := (one_lt_div hd2_pos).mp hgt1
    have ht_lt : (t : ℝ) - 1 < k / (2 * (d : ℝ) ^ 2) := by
      have hceil_lt := Nat.ceil_lt_add_one (div_nonneg hk0.le hd2_pos.le)
      change (t : ℝ) < k / (2 * (d : ℝ) ^ 2) + 1 at hceil_lt
      linarith
    have htm1 : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by
      rw [Nat.cast_sub ht_pos, Nat.cast_one]
    rw [htm1]
    rcases eq_or_lt_of_le hd with rfl | hd2
    · norm_num at hk_gt ⊢
      linarith
    · have hd2_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
      have hk_gt8 : 8 < k := by nlinarith
      have hd2_ge0 : (0 : ℝ) ≤ (d : ℝ) ^ 2 - 1 := by nlinarith
      have hmul : ((t : ℝ) - 1) * (d : ℝ) ^ 2 < k / 2 := by
        calc
          ((t : ℝ) - 1) * (d : ℝ) ^ 2
            < (k / (2 * (d : ℝ) ^ 2)) * (d : ℝ) ^ 2 :=
              mul_lt_mul_of_pos_right ht_lt (by positivity)
          _ = k / 2 := by field_simp
      nlinarith

end Papers.lipics_icalp_2022_10
