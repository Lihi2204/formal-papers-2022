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
public import Papers.lipics_icalp_2022_10.LowerBound
public import Papers.lipics_icalp_2022_10.Reduction
public import Papers.lipics_icalp_2022_10.ReedMullerBias
public import Papers.lipics_icalp_2022_10.ReedMullerConcentrate
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Logb
import CslibFrontier.Foundations.BooleanAnalysis.LowDegree.Dimension
import CslibFrontier.Probability.MinEntropy
import CslibFrontier.Probability.MinEntropy.ChainRule
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Entropy Upper Bounds for Low-Degree Polynomial Extractors (Theorems 4.2, 1.1, 1)

Formalizes:
* `theorem_4_2`: for `r ≥ 1`, a random degree-`≤ r` polynomial over `𝔽₂` is with probability
  `≥ 0.99` an `ε`-extractor for all `d`-local NOBF sources of min-entropy
  `k = C r (2^d n log₂ n)^(1/r)`.
* `theorem_1_1`: for `d ≥ 1, r ≥ 1`, combining `theorem_2` and `theorem_4_2`, a random degree-`≤ r`
  polynomial is with probability `≥ 0.99` an `ε`-extractor for `d`-local sources with min-entropy
  `k = C 2^d d^2 r (2^d n log₂ n)^(1/r)`.
* `theorem_1_upper_repaired`, `theorem_1_counterexample_r_eq_zero`, and `theorem_1_repaired`:
  the main theorem (`Theorem 1`) and the degree-`0` (`r = 0`) impossibility result.
-/

public section

namespace Papers.lipics_icalp_2022_10

open Cslib Cslib.BitString Cslib.Probability Cslib.Probability.PMF
open Finset Module
open scoped ENNReal

/-! ### Bias-to-Extractor Conversion and Subset Concentration -/

/-- Exact relation between extractor error on a uniform pushforward and `signBias`. -/
theorem dist_uniform_map_poly_eq_half_signBias {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n : ℕ} (g : (ι → Bool) → BitString n) (f : BitString n → ZMod 2) :
    |((((PMF.uniformOfFintype (ι → Bool)).map g).map (fun x => decide (f x = 1))) true).toReal -
        (1 / 2 : ℝ)| =
      |signBias (f ∘ g)| / 2 := by
  let k := Fintype.card ι
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hmap : (((PMF.uniformOfFintype (ι → Bool)).map g).map
      (fun x => decide (f x = 1)) true).toReal =
      (#(Finset.univ.filter fun y : ι → Bool => f (g y) = 1) : ℝ) / (2 : ℝ) ^ k := by
    have hcard : Fintype.card (ι → Bool) = 2 ^ k := by
      simp [k, Fintype.card_bool]
    rw [PMF.map_comp, PMF.map_apply, tsum_fintype, ENNReal.toReal_sum]
    · simp only [Function.comp_apply]
      trans ∑ a : ι → Bool, if f (g a) = 1 then ((2 : ℝ) ^ k)⁻¹ else 0
      · refine Finset.sum_congr rfl fun a _ => ?_
        by_cases ha : f (g a) = 1
        · simp [ha, PMF.uniformOfFintype_apply, hcard]
        · simp [ha]
      · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
    · intro a _
      split_ifs <;> simp
  have hbias : signBias (f ∘ g) =
      1 - 2 * ((#(Finset.univ.filter fun y : ι → Bool => f (g y) = 1) : ℝ) / (2 : ℝ) ^ k) := by
    simp only [signBias_eq, Function.comp_apply]
    change (∑ y : ι → Bool, if f (g y) = 1 then (-1 : ℝ) else 1) / (2 : ℝ) ^ k = _
    have hsplit : (∑ y : ι → Bool, if f (g y) = 1 then (-1 : ℝ) else 1) =
        (2 : ℝ) ^ k - 2 * (#(Finset.univ.filter fun y : ι → Bool => f (g y) = 1) : ℝ) := by
      have hterm (y : ι → Bool) :
          (if f (g y) = 1 then (-1 : ℝ) else 1) =
            1 - 2 * (if f (g y) = 1 then (1 : ℝ) else 0) := by
        split_ifs <;> norm_num
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole,
        Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul,
        mul_one, Nat.cast_pow, Nat.cast_ofNat]
      rfl
    rw [hsplit]
    field_simp [h2k_pos.ne']
  rw [hmap, hbias]
  have hid : ((#(Finset.univ.filter fun y : ι → Bool => f (g y) = 1) : ℝ) / (2 : ℝ) ^ k - 1 / 2) =
      -((1 - 2 * ((#(Finset.univ.filter fun y : ι → Bool => f (g y) = 1) : ℝ) / (2 : ℝ) ^ k)) /
        2) := by ring
  rw [hid, abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

private lemma signBias_congr_equiv {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₁] [DecidableEq ι₂] (e : ι₂ ≃ ι₁) (f : (ι₁ → Bool) → ZMod 2) :
    signBias (fun y : ι₂ → Bool => f (y ∘ e.symm)) = signBias f := by
  simp only [signBias_eq]
  have hcard : Fintype.card ι₂ = Fintype.card ι₁ := Fintype.card_congr e
  rw [hcard]
  congr 1
  let eqv : (ι₂ → Bool) ≃ (ι₁ → Bool) := Equiv.piCongrLeft' (fun _ => Bool) e
  refine Fintype.sum_equiv eqv _ _ fun y => ?_
  simp only [eqv, Equiv.piCongrLeft']
  rfl

/-- Conditioning on monomials outside a `k'`-subset `S`, `behl_bias_concentration` applies to any
map `g : (S → Bool) → BitString n` fixing the `S`-coordinates. -/
theorem bias_concentration_on_fixed_good_bits {n k' r : ℕ} (hr : 1 ≤ r) (hk' : 8192 * r ≤ k')
    (S : Finset (Fin n)) (hSk : #S = k') (g : (S → Bool) → BitString n)
    (hgood : ∀ (y : S → Bool) (i : S), g y i.1 = y i)
    [Fintype (lowDegree (ZMod 2) (Fin n) r)] :
    (#(Finset.univ.filter fun P : lowDegree (ZMod 2) (Fin n) r =>
        (2 : ℝ) ^ (-(k' : ℝ) / (64 * (r : ℝ))) ≤ |signBias (P.1 ∘ g)|) : ℝ) /
      (Fintype.card (lowDegree (ZMod 2) (Fin n) r) : ℝ) ≤
      (2 : ℝ) ^ (-((k' : ℝ) / (64 * (r : ℝ))) ^ r) := by
  classical
  let eS' : Fin k' ≃ S := (Equiv.cast (congrArg Fin hSk.symm)).trans (Finset.equivFin S).symm
  let emb : Fin k' ↪ Fin n := eS'.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩
  let g' : BitString k' → BitString n := fun y => g (y ∘ eS'.symm)
  have hbias_eq (P : lowDegree (ZMod 2) (Fin n) r) :
      signBias (P.1 ∘ g) = signBias (P.1 ∘ g') := by
    simpa [g', Function.comp_def] using (signBias_congr_equiv eS' (P.1 ∘ g)).symm
  let M_n := {T : Finset (Fin n) // #T ≤ r}
  let M_k := {T : Finset (Fin k') // #T ≤ r}
  let mapT (T : M_k) : M_n := ⟨T.1.map emb, by simpa [Finset.card_map] using T.2⟩
  have hmapT_inj : Function.Injective mapT := by
    intro T₁ T₂ h
    refine Subtype.ext (Finset.map_injective emb ?_)
    exact congrArg Subtype.val h
  let inS : Finset M_n := Finset.univ.image mapT
  let Rest := {T : M_n // T ∉ inS}
  let U_rest := Rest → ZMod 2
  let eqv_sum : (Rest ⊕ M_k) ≃ M_n := by
    refine Equiv.ofBijective (Sum.elim Subtype.val mapT) ⟨?_, ?_⟩
    · rintro (⟨T₁, h1⟩ | T₁) (⟨T₂, h2⟩ | T₂) h
      · exact congrArg Sum.inl (Subtype.ext h)
      · exact absurd (Finset.mem_image.mpr ⟨T₂, Finset.mem_univ _, h.symm⟩) h1
      · exact absurd (Finset.mem_image.mpr ⟨T₁, Finset.mem_univ _, h⟩) h2
      · exact congrArg Sum.inr (hmapT_inj h)
    · intro T
      by_cases hT : T ∈ inS
      · obtain ⟨T₁, _, hT1⟩ := Finset.mem_image.mp hT
        exact ⟨Sum.inr T₁, hT1⟩
      · exact ⟨Sum.inl ⟨T, hT⟩, rfl⟩
  let polyRest (u : U_rest) : BitString n → ZMod 2 :=
    ∑ T : Rest, u T • monomial (ZMod 2) T.1.1
  let polyInS (Q : lowDegree (ZMod 2) (Fin k') r) : BitString n → ZMod 2 :=
    ∑ T : M_k, ((monoEquiv r k').symm Q) T • monomial (ZMod 2) (mapT T).1
  let e1 : U_rest × lowDegree (ZMod 2) (Fin k') r ≃ (Rest ⊕ M_k → ZMod 2) :=
    { toFun := fun p => Sum.elim p.1 ((monoEquiv r k').symm p.2)
      invFun := fun f => (fun T => f (Sum.inl T), monoEquiv r k' (fun T => f (Sum.inr T)))
      left_inv := fun ⟨u, Q⟩ => Prod.ext rfl (by simp)
      right_inv := fun f => funext fun s => by cases s <;> simp }
  let e2 : (Rest ⊕ M_k → ZMod 2) ≃ (M_n → ZMod 2) :=
    Equiv.piCongrLeft' (fun _ => ZMod 2) eqv_sum
  let eqv : U_rest × lowDegree (ZMod 2) (Fin k') r ≃ lowDegree (ZMod 2) (Fin n) r :=
    e1.trans (e2.trans (monoEquiv r n).toEquiv)
  have hdecomp (u : U_rest) (Q : lowDegree (ZMod 2) (Fin k') r) :
      (eqv (u, Q)).1 = polyRest u + polyInS Q := by
    change (monoEquiv r n (e2 (e1 (u, Q)))).1 = _
    rw [monoEquiv_apply]
    have hrew : ∑ T : M_n, e2 (e1 (u, Q)) T • monomial (ZMod 2) T.1 =
        ∑ s : Rest ⊕ M_k, e1 (u, Q) s • monomial (ZMod 2) (eqv_sum s).1 := by
      rw [← Fintype.sum_equiv eqv_sum]
      intro s
      congr 1
      simp [e2, Equiv.piCongrLeft']
    rw [hrew, Fintype.sum_sum_type]
    rfl
  have hpolyInS_eval (Q : lowDegree (ZMod 2) (Fin k') r) (y : BitString k') :
      polyInS Q (g' y) = Q.1 y := by
    have hQ : Q = monoEquiv r k' ((monoEquiv r k').symm Q) :=
      ((monoEquiv r k').apply_symm_apply Q).symm
    conv_rhs => rw [hQ, monoEquiv_apply]
    simp only [polyInS, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun T _ => ?_
    congr 1
    simp only [mapT, monomial, Finset.prod_map]
    refine Finset.prod_congr rfl fun j _ => ?_
    have hemb : emb j = (eS' j).1 := rfl
    rw [hemb]
    simp only [g', hgood (y ∘ eS'.symm) (eS' j), Function.comp_apply, eS'.symm_apply_apply]
  let η : ℝ := (2 : ℝ) ^ (-(k' : ℝ) / (64 * (r : ℝ)))
  have hcard_eq : Fintype.card (lowDegree (ZMod 2) (Fin n) r) =
      Fintype.card U_rest * Fintype.card (lowDegree (ZMod 2) (Fin k') r) := by
    rw [← Fintype.card_prod]
    exact Fintype.card_congr eqv.symm
  have hpart : #(Finset.univ.filter fun P : lowDegree (ZMod 2) (Fin n) r =>
        η ≤ |signBias (P.1 ∘ g)|) =
      ∑ u : U_rest, #(Finset.univ.filter fun Q : lowDegree (ZMod 2) (Fin k') r =>
        η ≤ |signBias ((polyRest u ∘ g') + Q.1)|) := by
    have h1 : #(Finset.univ.filter fun P : lowDegree (ZMod 2) (Fin n) r =>
          η ≤ |signBias (P.1 ∘ g)|) =
        #(Finset.univ.filter fun p : U_rest × lowDegree (ZMod 2) (Fin k') r =>
          η ≤ |signBias ((polyRest p.1 ∘ g') + p.2.1)|) := by
      refine Finset.card_nbij (fun P => eqv.symm P) ?_ ?_ ?_
      · intro P hP
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hP ⊢
        rw [hbias_eq] at hP
        have hPe : (eqv (eqv.symm P)).1 = P.1 := congrArg Subtype.val (eqv.apply_symm_apply P)
        rw [hdecomp] at hPe
        have hfun : ((polyRest (eqv.symm P).1 ∘ g') + (eqv.symm P).2.1) = P.1 ∘ g' := by
          funext y
          rw [← hPe]
          simp [Pi.add_apply, hpolyInS_eval]
        rwa [hfun]
      · intro a _ b _ heq; exact eqv.symm.injective heq
      · intro ⟨u, Q⟩ hq
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hq
        refine ⟨eqv (u, Q), Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩),
          eqv.symm_apply_apply _⟩
        rw [hbias_eq]
        have hfun : (eqv (u, Q)).1 ∘ g' = (polyRest u ∘ g') + Q.1 := by
          funext y
          rw [hdecomp]
          simp [Pi.add_apply, hpolyInS_eval]
        rwa [hfun]
    rw [h1]
    have hbi : (Finset.univ.filter fun p : U_rest × lowDegree (ZMod 2) (Fin k') r =>
          η ≤ |signBias ((polyRest p.1 ∘ g') + p.2.1)|) =
        (Finset.univ : Finset U_rest).biUnion fun u =>
          (Finset.univ.filter fun Q : lowDegree (ZMod 2) (Fin k') r =>
            η ≤ |signBias ((polyRest u ∘ g') + Q.1)|).map
            ⟨fun Q => (u, Q), fun _ _ h => (Prod.ext_iff.mp h).2⟩ := by
      ext ⟨u, Q⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_map]
      exact ⟨fun hmem => ⟨u, Q, hmem, rfl⟩, fun ⟨u', Q', hmem, heq⟩ => by
        rcases Prod.ext_iff.mp heq with ⟨rfl, rfl⟩; exact hmem⟩
    rw [hbi, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun u _ => Finset.card_map _
    · intro u₁ _ u₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      rintro ⟨u, Q⟩ h1 h2
      obtain ⟨_, _, h1e⟩ := Finset.mem_map.mp h1
      obtain ⟨_, _, h2e⟩ := Finset.mem_map.mp h2
      exact hne ((Prod.ext_iff.mp h1e).1.trans (Prod.ext_iff.mp h2e).1.symm)
  rw [hpart, hcard_eq, Nat.cast_sum, Nat.cast_mul]
  have hUrest_pos : (0 : ℝ) < (Fintype.card U_rest : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨0⟩)
  calc
    (∑ u : U_rest, (#(Finset.univ.filter fun Q : lowDegree (ZMod 2) (Fin k') r =>
          η ≤ |signBias ((polyRest u ∘ g') + Q.1)|) : ℝ)) /
        ((Fintype.card U_rest : ℝ) * (Fintype.card (lowDegree (ZMod 2) (Fin k') r) : ℝ))
      = (∑ u : U_rest, (#(Finset.univ.filter fun Q : lowDegree (ZMod 2) (Fin k') r =>
          η ≤ |signBias ((polyRest u ∘ g') + Q.1)|) : ℝ) /
          (Fintype.card (lowDegree (ZMod 2) (Fin k') r) : ℝ)) / (Fintype.card U_rest : ℝ) := by
        rw [Finset.sum_div, Finset.sum_div]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [div_div, mul_comm (Fintype.card U_rest : ℝ)
          (Fintype.card (lowDegree (ZMod 2) (Fin k') r) : ℝ)]
    _ ≤ (∑ _u : U_rest, (2 : ℝ) ^ (-((k' : ℝ) / (64 * (r : ℝ))) ^ r)) /
          (Fintype.card U_rest : ℝ) := by
        gcongr with u
        exact behl_bias_concentration r k' hr hk' (polyRest u ∘ g')
    _ = ((Fintype.card U_rest : ℝ) * (2 : ℝ) ^ (-((k' : ℝ) / (64 * (r : ℝ))) ^ r)) /
          (Fintype.card U_rest : ℝ) := by
        simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = (2 : ℝ) ^ (-((k' : ℝ) / (64 * (r : ℝ))) ^ r) :=
        mul_div_cancel_left₀ _ hUrest_pos.ne'

/-! ### Counting Bounds for Local NOBF Parameterizations -/

/-- Cardinality of subsets of size `≤ m` in a finite type of size `k`. -/
theorem card_finset_card_le_le_pow {α : Type*} [Fintype α] (m : ℕ) :
    Fintype.card {T : Finset α // #T ≤ m} ≤ (Fintype.card α + 1) ^ m := by
  classical
  let toFun : {T : Finset α // #T ≤ m} → (Fin m → Option α) := fun T idx =>
    if h : idx.1 < #T.1 then some ((Finset.equivFin T.1).symm ⟨idx.1, h⟩).1 else none
  have hinj : Function.Injective toFun := by
    intro T₁ T₂ heq
    refine Subtype.ext (Finset.ext fun x => ?_)
    have hmem (T : {T : Finset α // #T ≤ m}) (a : α) :
        a ∈ T.1 ↔ ∃ idx : Fin m, toFun T idx = some a := by
      constructor
      · intro ha
        let idx0 := Finset.equivFin T.1 ⟨a, ha⟩
        refine ⟨⟨idx0.1, idx0.2.trans_le T.2⟩, ?_⟩
        simp only [toFun, idx0.2, ↓reduceDIte, Fin.eta]
        dsimp only [idx0]
        rw [Equiv.symm_apply_apply]
      · rintro ⟨idx, hidx⟩
        dsimp only [toFun] at hidx
        split_ifs at hidx with hlt
        · have ha : ((Finset.equivFin T.1).symm ⟨idx.1, hlt⟩).1 = a := Option.some.inj hidx
          rw [← ha]
          exact ((Finset.equivFin T.1).symm ⟨idx.1, hlt⟩).2
    rw [hmem T₁ x, hmem T₂ x, heq]
  exact (Fintype.card_le_of_injective toFun hinj).trans_eq (by
    simp [Fintype.card_option])

private lemma two_pow_le_two_pow_self_mul_logb {n d : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) ≤ (2 : ℝ) ^ d * n * Real.logb 2 n ∧
      1 ≤ Real.logb 2 n ∧
      (d : ℝ) ≤ (2 : ℝ) ^ d := by
  have hlog : 1 ≤ Real.logb 2 n := by
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hn)
  have hd_le : (d : ℝ) ≤ (2 : ℝ) ^ d := by
    exact_mod_cast (Nat.lt_two_pow_self (n := d)).le
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ d := by exact_mod_cast Nat.one_le_two_pow (n := d)
  have h2n : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hprod : 1 ≤ (2 : ℝ) ^ d * Real.logb 2 n := by nlinarith
  refine ⟨?_, hlog, hd_le⟩
  nlinarith

/-! ### Theorem 4.2: Random Low-Degree Polynomials Extract From `d`-Local NOBF Sources -/

/-- Universal threshold constant in `theorem_4_2`. -/
@[expose] noncomputable def nobfUpperC : ℝ := 16384

/-- Universal error constant in `theorem_4_2`. -/
@[expose] noncomputable def nobfUpperc : ℝ := 1 / 128

/-- Strong simultaneous version of `Theorem 4.2` (`2 ≤ n`, `1 ≤ r`) over all min-entropies
`k' ≥ k₀`, giving error `(2 : ℝ) ^ (-(k' : ℝ) / (64 * r)) / 2`. -/
theorem theorem_4_2_all_k {n d r : ℕ} (hn : 2 ≤ n) (hr : 1 ≤ r)
    [Fintype (lowDegree (ZMod 2) (Fin n) r)] :
    (#(@Finset.filter (lowDegree (ZMod 2) (Fin n) r)
        (fun P => ∀ k' : ℕ,
          nobfUpperC * (r : ℝ) * ((2 : ℝ) ^ d * n * Real.logb 2 n) ^ ((1 : ℝ) / r) ≤ k' →
          IsExtractor (fun x => decide (P.1 x = 1))
            {X : PMF (BitString n) | IsLocalNOBFSource d k' X}
            ((2 : ℝ) ^ (-(k' : ℝ) / (64 * (r : ℝ))) / 2))
        (Classical.decPred _) Finset.univ) : ℝ) /
      (Fintype.card (lowDegree (ZMod 2) (Fin n) r) : ℝ) ≥ 99 / 100 := by
  classical
  let k₀ : ℝ := nobfUpperC * (r : ℝ) * ((2 : ℝ) ^ d * n * Real.logb 2 n) ^ ((1 : ℝ) / r)
  obtain ⟨hn_le_M, hlog1, hd_le⟩ := two_pow_le_two_pow_self_mul_logb (d := d) hn
  let M : ℝ := (2 : ℝ) ^ d * n * Real.logb 2 n
  have hM_ge2 : 2 ≤ M := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hM_ge1 : 1 ≤ M := by linarith
  have hk₀_pos : 0 < k₀ := by
    dsimp only [k₀, nobfUpperC]
    positivity
  have hM_rpow : 1 ≤ M ^ ((1 : ℝ) / r) := Real.one_le_rpow hM_ge1 (by positivity)
  have hr_ge1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hk₀_ge : 16384 * (r : ℝ) ≤ k₀ := by
    dsimp only [k₀, nobfUpperC, M]
    have hprod : 1 ≤ (r : ℝ) * ((2 : ℝ) ^ d * n * Real.logb 2 n) ^ ((1 : ℝ) / r) :=
      one_le_mul_of_one_le_of_one_le hr_ge1 hM_rpow
    nlinarith [mul_le_mul_of_nonneg_left hM_rpow (by positivity : (0 : ℝ) ≤ 16384 * r)]
  let Good : Finset (lowDegree (ZMod 2) (Fin n) r) :=
    Finset.univ.filter fun P =>
      ∀ k' : ℕ, k₀ ≤ k' →
        IsExtractor (fun x => decide (P.1 x = 1))
          {X : PMF (BitString n) | IsLocalNOBFSource d k' X}
          ((2 : ℝ) ^ (-(k' : ℝ) / (64 * (r : ℝ))) / 2)
  let Kset := Finset.Icc (Nat.ceil k₀) n
  let Sset (k' : ℕ) : Finset (Finset (Fin n)) := Finset.univ.filter fun S => #S = k'
  let Data (S : Finset (Fin n)) :=
    (j : Fin n) → Σ T : {T : Finset S // #T ≤ min d #S}, ((T.1 → Bool) → Bool)
  let gOf (S : Finset (Fin n)) (data : Data S) (y : S → Bool) (j : Fin n) : Bool :=
    if hj : j ∈ S then y ⟨j, hj⟩ else (data j).2 (fun u => y u.1)
  let BadOf (k' : ℕ) (S : Finset (Fin n)) (_hSk : #S = k') (data : Data S) :
      Finset (lowDegree (ZMod 2) (Fin n) r) :=
    Finset.univ.filter fun P =>
      (2 : ℝ) ^ (-(k' : ℝ) / (64 * (r : ℝ))) ≤ |signBias (P.1 ∘ gOf S data)|
  let BadUnion : Finset (lowDegree (ZMod 2) (Fin n) r) :=
    Kset.biUnion fun k' =>
      (Sset k').biUnion fun S =>
        if hSk : #S = k' then Finset.univ.biUnion fun data : Data S => BadOf k' S hSk data
        else ∅
  have hcompl_sub : Finset.univ \ Good ⊆ BadUnion := by
    intro P hP
    have hnot : ¬(∀ k' : ℕ, k₀ ≤ k' →
        IsExtractor (fun x => decide (P.1 x = 1))
          {X : PMF (BitString n) | IsLocalNOBFSource d k' X}
          ((2 : ℝ) ^ (-(k' : ℝ) / (64 * (r : ℝ))) / 2)) := by
      simpa [Good] using hP
    simp only [isExtractor_iff_abs, Set.mem_ofPred_eq, not_forall, not_le] at hnot
    rcases hnot with ⟨k', hk', X, hX, hfail⟩
    rw [isLocalNOBFSource_iff_uniform] at hX
    rcases hX with ⟨S, g, hSk, hgood, hbad, rfl⟩
    have hk'n : k' ≤ n := by
      rw [← hSk]
      exact (Finset.card_le_univ S).trans_eq (Fintype.card_fin n)
    have hk'K : k' ∈ Kset := Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr hk', hk'n⟩
    have hSS : S ∈ Sset k' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSk⟩
    have hdata_ex : ∀ j : Fin n,
        ∃ p : Σ T : {T : Finset S // #T ≤ min d #S}, ((T.1 → Bool) → Bool),
          j ∉ S → ∀ y : S → Bool, g y j = p.2 (fun u => y u.1) := by
      intro j
      by_cases hj : j ∈ S
      · exact ⟨Sigma.mk ⟨∅, by simp⟩ (fun _ => false), fun h _ => absurd hj h⟩
      · obtain ⟨T, hTd, hdep⟩ := hbad j hj
        have hTm : #T ≤ min d #S :=
          le_min hTd ((Finset.card_le_univ T).trans_eq (Fintype.card_coe S))
        let φ : (T → Bool) → Bool := fun z =>
          g (fun s => if hs : s ∈ T then z ⟨s, hs⟩ else false) j
        refine ⟨Sigma.mk ⟨T, hTm⟩ φ, fun _ y => ?_⟩
        exact hdep y (fun s => if hs : s ∈ T then y s else false) fun s hs => by simp [hs]
    choose data hdata using hdata_ex
    have hg_eq : g = gOf S data := by
      funext y j
      by_cases hj : j ∈ S
      · simp [gOf, hj, hgood y ⟨j, hj⟩]
      · simp [gOf, hj, hdata j hj y]
    have hP_bad : P ∈ BadOf k' S hSk data := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [← hg_eq]
      have hdist := dist_uniform_map_poly_eq_half_signBias g P.1
      rw [hdist] at hfail
      linarith
    refine Finset.mem_biUnion.mpr ⟨k', hk'K, Finset.mem_biUnion.mpr ⟨S, hSS, ?_⟩⟩
    simp only [hSk, ↓reduceDIte]
    exact Finset.mem_biUnion.mpr ⟨data, Finset.mem_univ _, hP_bad⟩
  have hprob_bad_each : ∀ k' ∈ Kset, ∀ S (hSk : #S = k') (data : Data S),
      ((BadOf k' S hSk data).card : ℝ) /
        (Fintype.card (lowDegree (ZMod 2) (Fin n) r) : ℝ) ≤
        (2 : ℝ) ^ (-((k' : ℝ) / (64 * (r : ℝ))) ^ r) := by
    intro k' hk' S hSk data
    have hk₀_le : k₀ ≤ k' := Nat.ceil_le.mp (Finset.mem_Icc.mp hk').1
    have hk'_8192 : 8192 * r ≤ k' := by
      have h1 : (8192 : ℝ) * r ≤ k' := by linarith
      exact_mod_cast h1
    exact bias_concentration_on_fixed_good_bits hr hk'_8192 S hSk (gOf S data)
      (fun y i => by simp [gOf, i.2])
  have hexp_bound : ∀ k' ∈ Kset,
      (2 : ℝ) ^ (-((k' : ℝ) / (64 * (r : ℝ))) ^ r) ≤ (2 : ℝ) ^ (-256 * M) := by
    intro k' hk'
    have hk₀_le : k₀ ≤ k' := Nat.ceil_le.mp (Finset.mem_Icc.mp hk').1
    have hbase : 256 * M ^ ((1 : ℝ) / r) ≤ (k' : ℝ) / (64 * (r : ℝ)) := by
      have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
      rw [le_div_iff₀ (by positivity)]
      dsimp only [k₀, nobfUpperC, M] at hk₀_le
      nlinarith
    have hpow : (256 * M ^ ((1 : ℝ) / r)) ^ r ≤ ((k' : ℝ) / (64 * (r : ℝ))) ^ r :=
      pow_le_pow_left₀ (by positivity) hbase r
    have hM_pow : (256 * M ^ ((1 : ℝ) / r)) ^ r = 256 ^ r * M := by
      rw [mul_pow, ← Real.rpow_natCast (M ^ ((1 : ℝ) / r)) r,
        ← Real.rpow_mul (by positivity)]
      have hmul : (1 : ℝ) / r * r = 1 := by
        have hr0 : (r : ℝ) ≠ 0 := by positivity
        field_simp [hr0]
      rw [hmul, Real.rpow_one]
    have h256 : (256 : ℝ) ≤ (256 : ℝ) ^ r := by
      exact_mod_cast Nat.le_self_pow (by omega : r ≠ 0) 256
    have hcomb : 256 * M ≤ ((k' : ℝ) / (64 * (r : ℝ))) ^ r := by
      nlinarith [hpow, hM_pow, h256]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) ?_
    linarith
  have hdata_card : ∀ k' ∈ Kset, ∀ S : Finset (Fin n), #S = k' →
      (Fintype.card (Data S) : ℝ) ≤ (2 : ℝ) ^ (3 * M) := by
    intro k' hk' S hSk
    have hk'n : k' ≤ n := (Finset.mem_Icc.mp hk').2
    have hsingle : Fintype.card
        (Σ T : {T : Finset S // #T ≤ min d #S}, ((T.1 → Bool) → Bool)) ≤
        (n + 1) ^ d * 2 ^ (2 ^ d) := by
      rw [Fintype.card_sigma]
      calc
        ∑ T : {T : Finset S // #T ≤ min d #S}, Fintype.card ((T.1 → Bool) → Bool)
          = ∑ T : {T : Finset S // #T ≤ min d #S}, 2 ^ (2 ^ (#T.1)) := by
              refine Finset.sum_congr rfl fun T _ => ?_
              simp [Fintype.card_bool]
        _ ≤ ∑ _T : {T : Finset S // #T ≤ min d #S}, 2 ^ (2 ^ d) := by
              refine Finset.sum_le_sum fun T _ => Nat.pow_le_pow_right (by omega)
                (Nat.pow_le_pow_right (by omega) (T.2.trans (min_le_left _ _)))
        _ = Fintype.card {T : Finset S // #T ≤ min d #S} * 2 ^ (2 ^ d) := by simp
        _ ≤ (k' + 1) ^ min d k' * 2 ^ (2 ^ d) := by
              refine Nat.mul_le_mul_right _ ?_
              simpa [Fintype.card_coe, hSk] using
                card_finset_card_le_le_pow (α := S) (min d k')
        _ ≤ (n + 1) ^ d * 2 ^ (2 ^ d) := by
              refine Nat.mul_le_mul_right _ ?_
              exact (Nat.pow_le_pow_left (by omega) _).trans
                (Nat.pow_le_pow_right (by omega) (min_le_left _ _))
    have hprod_bound :
        (Fintype.card (Data S) : ℝ) ≤ ((n + 1 : ℝ) ^ d * (2 : ℝ) ^ (2 ^ d)) ^ n := by
      have hNat : Fintype.card (Data S) ≤ ((n + 1) ^ d * 2 ^ (2 ^ d)) ^ n := by
        rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        exact Nat.pow_le_pow_left hsingle n
      exact_mod_cast hNat
    have hbase_le : (n + 1 : ℝ) ^ d * (2 : ℝ) ^ (2 ^ d) ≤
        (2 : ℝ) ^ (3 * (2 : ℝ) ^ d * Real.logb 2 n) := by
      have hn1_sq : (n + 1 : ℝ) ≤ (n : ℝ) ^ 2 := by
        have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
        nlinarith
      have hnd : (n + 1 : ℝ) ^ d ≤ (2 : ℝ) ^ (2 * (d : ℝ) * Real.logb 2 n) := by
        calc
          (n + 1 : ℝ) ^ d ≤ ((n : ℝ) ^ 2) ^ d :=
              pow_le_pow_left₀ (by positivity) hn1_sq d
          _ = (n : ℝ) ^ (2 * d) := by rw [← pow_mul, mul_comm 2 d]
          _ = ((2 : ℝ) ^ Real.logb 2 n) ^ (2 * d) := by
              rw [Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]
          _ = (2 : ℝ) ^ (2 * (d : ℝ) * Real.logb 2 n) := by
              rw [← Real.rpow_natCast _ (2 * d), ← Real.rpow_mul (by norm_num)]
              congr 1; push_cast; ring
      have h2d : (2 : ℝ) ^ (2 ^ d) ≤ (2 : ℝ) ^ ((2 : ℝ) ^ d * Real.logb 2 n) := by
        rw [← Real.rpow_natCast (2 : ℝ) (2 ^ d), Nat.cast_pow, Nat.cast_ofNat]
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        exact le_mul_of_one_le_right (by positivity) hlog1
      calc
        (n + 1 : ℝ) ^ d * (2 : ℝ) ^ (2 ^ d)
          ≤ (2 : ℝ) ^ (2 * (d : ℝ) * Real.logb 2 n) *
              (2 : ℝ) ^ ((2 : ℝ) ^ d * Real.logb 2 n) :=
              mul_le_mul hnd h2d (by positivity) (by positivity)
        _ = (2 : ℝ) ^ (2 * (d : ℝ) * Real.logb 2 n + (2 : ℝ) ^ d * Real.logb 2 n) :=
              (Real.rpow_add (by norm_num) _ _).symm
        _ ≤ (2 : ℝ) ^ (3 * (2 : ℝ) ^ d * Real.logb 2 n) := by
              refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
              nlinarith [hd_le, hlog1]
    refine hprod_bound.trans ?_
    calc
      ((n + 1 : ℝ) ^ d * (2 : ℝ) ^ (2 ^ d)) ^ n
        ≤ ((2 : ℝ) ^ (3 * (2 : ℝ) ^ d * Real.logb 2 n)) ^ n :=
            pow_le_pow_left₀ (by positivity) hbase_le n
      _ = (2 : ℝ) ^ (3 * M) := by
            rw [← Real.rpow_natCast _ n, ← Real.rpow_mul (by norm_num)]
            congr 1; dsimp only [M]; ring
  have hbad_prob : (BadUnion.card : ℝ) / (Fintype.card (lowDegree (ZMod 2) (Fin n) r) : ℝ) ≤
      1 / 100 := by
    have hV_pos : (0 : ℝ) < (Fintype.card (lowDegree (ZMod 2) (Fin n) r) : ℝ) :=
      Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨0⟩)
    have hcard_le : (BadUnion.card : ℝ) ≤
        ∑ k' ∈ Kset, ∑ S ∈ Sset k',
          if hSk : #S = k' then ∑ data : Data S, ((BadOf k' S hSk data).card : ℝ) else 0 := by
      have hNat : BadUnion.card ≤ ∑ k' ∈ Kset, ∑ S ∈ Sset k',
          (if hSk : #S = k' then Finset.univ.biUnion fun data : Data S => BadOf k' S hSk data
            else ∅).card := by
        refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun k' _ => Finset.card_biUnion_le)
      refine (Nat.cast_le.mpr hNat).trans ?_
      push_cast
      refine Finset.sum_le_sum fun k' _ => Finset.sum_le_sum fun S _ => ?_
      split_ifs
      · exact_mod_cast Finset.card_biUnion_le
      · simp
    calc
      (BadUnion.card : ℝ) / (Fintype.card (lowDegree (ZMod 2) (Fin n) r) : ℝ)
        ≤ (∑ k' ∈ Kset, ∑ S ∈ Sset k',
            if hSk : #S = k' then ∑ data : Data S, ((BadOf k' S hSk data).card : ℝ) else 0) /
            (Fintype.card (lowDegree (ZMod 2) (Fin n) r) : ℝ) := by gcongr
      _ = ∑ k' ∈ Kset, ∑ S ∈ Sset k',
            if hSk : #S = k' then ∑ data : Data S,
              ((BadOf k' S hSk data).card : ℝ) /
                (Fintype.card (lowDegree (ZMod 2) (Fin n) r) : ℝ)
            else 0 := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun k' _ => ?_
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun S _ => ?_
          split_ifs with hSk
          · exact Finset.sum_div _ _ _
          · simp
      _ ≤ ∑ k' ∈ Kset, ∑ S ∈ Sset k',
            if #S = k' then (Fintype.card (Data S) : ℝ) * (2 : ℝ) ^ (-256 * M) else 0 := by
          refine Finset.sum_le_sum fun k' hk' => Finset.sum_le_sum fun S _ => ?_
          split_ifs with hSk
          · calc
              ∑ data : Data S, ((BadOf k' S hSk data).card : ℝ) /
                  (Fintype.card (lowDegree (ZMod 2) (Fin n) r) : ℝ)
                ≤ ∑ _data : Data S, (2 : ℝ) ^ (-256 * M) :=
                    Finset.sum_le_sum fun data _ =>
                      (hprob_bad_each k' hk' S hSk data).trans (hexp_bound k' hk')
              _ = (Fintype.card (Data S) : ℝ) * (2 : ℝ) ^ (-256 * M) := by
                    simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          · rfl
      _ ≤ ∑ k' ∈ Kset, ∑ _S ∈ Sset k', (2 : ℝ) ^ (3 * M) * (2 : ℝ) ^ (-256 * M) := by
          refine Finset.sum_le_sum fun k' hk' => Finset.sum_le_sum fun S hS => ?_
          have hSk : #S = k' := (Finset.mem_filter.mp hS).2
          simp only [hSk, ↓reduceIte]
          exact mul_le_mul_of_nonneg_right (hdata_card k' hk' S hSk) (by positivity)
      _ ≤ (n + 1 : ℝ) * (2 ^ n : ℝ) * ((2 : ℝ) ^ (3 * M) * (2 : ℝ) ^ (-256 * M)) := by
          have hK_le : Kset.card ≤ n + 1 := by
            have hsub : Kset ⊆ Finset.range (n + 1) :=
              Finset.Icc_subset_Iic_self.trans fun x hx =>
                Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Iic.mp hx))
            exact (Finset.card_le_card hsub).trans_eq (Finset.card_range (n + 1))
          have hS_le (k' : ℕ) : (Sset k').card ≤ 2 ^ n := by
            refine (Finset.card_le_univ (Sset k')).trans_eq ?_
            simp [Fintype.card_fin]
          have hstep1 : ∀ k' ∈ Kset,
              ∑ _S ∈ Sset k', (2 : ℝ) ^ (3 * M) * (2 : ℝ) ^ (-256 * M) ≤
                (2 ^ n : ℝ) * ((2 : ℝ) ^ (3 * M) * (2 : ℝ) ^ (-256 * M)) := by
            intro k' _
            rw [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hS_le k') (by positivity)
          calc
            ∑ k' ∈ Kset, ∑ _S ∈ Sset k', (2 : ℝ) ^ (3 * M) * (2 : ℝ) ^ (-256 * M)
              ≤ ∑ _k' ∈ Kset, (2 ^ n : ℝ) * ((2 : ℝ) ^ (3 * M) * (2 : ℝ) ^ (-256 * M)) :=
                  Finset.sum_le_sum hstep1
            _ = (Kset.card : ℝ) * ((2 ^ n : ℝ) * ((2 : ℝ) ^ (3 * M) * (2 : ℝ) ^ (-256 * M))) := by
                  simp [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (n + 1 : ℝ) * ((2 ^ n : ℝ) * ((2 : ℝ) ^ (3 * M) * (2 : ℝ) ^ (-256 * M))) :=
                  mul_le_mul_of_nonneg_right (by exact_mod_cast hK_le) (by positivity)
            _ = (n + 1 : ℝ) * (2 ^ n : ℝ) * ((2 : ℝ) ^ (3 * M) * (2 : ℝ) ^ (-256 * M)) := by ring
      _ ≤ (2 : ℝ) ^ (-502 : ℝ) := by
          have hn1_2n : (n + 1 : ℝ) ≤ (2 : ℝ) ^ n := by
            have hnat : ∀ m : ℕ, m + 1 ≤ 2 ^ m := by
              intro m
              induction m with
              | zero => simp
              | succ q ih =>
                rw [pow_succ']
                omega
            exact_mod_cast hnat n
          have h2n_M : (2 : ℝ) ^ (2 * n) ≤ (2 : ℝ) ^ (2 * M) := by
            rw [← Real.rpow_natCast (2 : ℝ) (2 * n)]
            refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
            push_cast
            nlinarith [hn_le_M]
          have hfront : (n + 1 : ℝ) * (2 ^ n : ℝ) ≤ (2 : ℝ) ^ (2 * M) := by
            calc
              (n + 1 : ℝ) * (2 ^ n : ℝ) ≤ (2 : ℝ) ^ n * (2 : ℝ) ^ n :=
                  mul_le_mul_of_nonneg_right hn1_2n (by positivity)
              _ = (2 : ℝ) ^ (2 * n) := by rw [← pow_add, two_mul]
              _ ≤ (2 : ℝ) ^ (2 * M) := h2n_M
          calc
            (n + 1 : ℝ) * (2 ^ n : ℝ) * ((2 : ℝ) ^ (3 * M) * (2 : ℝ) ^ (-256 * M))
              ≤ (2 : ℝ) ^ (2 * M) * ((2 : ℝ) ^ (3 * M) * (2 : ℝ) ^ (-256 * M)) :=
                  mul_le_mul_of_nonneg_right hfront (by positivity)
            _ = (2 : ℝ) ^ (2 * M + 3 * M + -256 * M) := by
                  rw [Real.rpow_add (by norm_num), Real.rpow_add (by norm_num), mul_assoc]
            _ = (2 : ℝ) ^ (-251 * M) := by congr 1; ring
            _ ≤ (2 : ℝ) ^ (-502 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ ≤ 1 / 100 := by
          have hpow : (2 : ℝ) ^ (-502 : ℝ) ≤ (2 : ℝ) ^ (-7 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          exact hpow.trans (by norm_num)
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
  have hV_pos : (0 : ℝ) < (Fintype.card (lowDegree (ZMod 2) (Fin n) r) : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨0⟩)
  have hdiv : (Good.card : ℝ) / (Fintype.card (lowDegree (ZMod 2) (Fin n) r) : ℝ) +
      (BadUnion.card : ℝ) / (Fintype.card (lowDegree (ZMod 2) (Fin n) r) : ℝ) ≥ 1 := by
    rw [← add_div, ge_iff_le, le_div_iff₀ hV_pos, one_mul]
    exact hgood_bad
  change (Good.card : ℝ) / _ ≥ 99 / 100
  linarith

/-- **Theorem 4.2** (Low-degree polynomials extract from `d`-local NOBF sources):
With probability at least `0.99` over a uniform random `P ∈ lowDegree (ZMod 2) (Fin n) r`
(`1 ≤ r`), `P` is a `(2 : ℝ) ^ (-nobfUpperc * k / r^3)`-extractor for `d`-local NOBF sources of
min-entropy `k = nobfUpperC * r * (2^d * n * log₂ n)^(1/r)`. -/
theorem theorem_4_2 :
    ∃ (C c : ℝ), 0 < C ∧ 0 < c ∧ ∀ (n d r : ℕ), 1 ≤ r →
      ∀ [Fintype (lowDegree (ZMod 2) (Fin n) r)],
      (#(@Finset.filter (lowDegree (ZMod 2) (Fin n) r)
          (fun P => ∀ (k' : ℕ),
            C * (r : ℝ) * ((2 : ℝ) ^ d * n * Real.logb 2 n) ^ ((1 : ℝ) / r) ≤ k' →
            IsExtractor (fun x => decide (P.1 x = 1))
              {X : PMF (BitString n) | IsLocalNOBFSource d k' X}
              ((2 : ℝ) ^ (-c * (C * (r : ℝ) *
                ((2 : ℝ) ^ d * n * Real.logb 2 n) ^ ((1 : ℝ) / r)) / (r : ℝ) ^ 3)))
          (Classical.decPred _) Finset.univ) : ℝ) /
        (Fintype.card (lowDegree (ZMod 2) (Fin n) r) : ℝ) ≥ 99 / 100 := by
  refine ⟨nobfUpperC, nobfUpperc, by norm_num [nobfUpperC], by norm_num [nobfUpperc],
    fun n d r hr _ => ?_⟩
  classical
  by_cases hn : 2 ≤ n
  · have hmain := theorem_4_2_all_k (d := d) hn hr
    have hV_pos : (0 : ℝ) < (Fintype.card (lowDegree (ZMod 2) (Fin n) r) : ℝ) :=
      Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨0⟩)
    refine le_trans hmain (div_le_div_of_nonneg_right ?_ hV_pos.le)
    refine Nat.cast_le.mpr (Finset.card_le_card fun P hP => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP ⊢
    intro k' hk'
    refine isExtractor_mono Set.Subset.rfl ?_ (hP k' hk')
    have hle1 : (2 : ℝ) ^ (-(k' : ℝ) / (64 * (r : ℝ))) / 2 ≤
        (2 : ℝ) ^ (-(k' : ℝ) / (64 * (r : ℝ))) := by
      have : 0 ≤ (2 : ℝ) ^ (-(k' : ℝ) / (64 * (r : ℝ))) := by positivity
      linarith
    refine hle1.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
    have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
    have hr3 : (r : ℝ) ≤ (r : ℝ) ^ 3 := by
      calc
        (r : ℝ) = (r : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (r : ℝ) ^ 3 := pow_le_pow_right₀ hr1 (by omega)
    have hc_le : nobfUpperc * (nobfUpperC * (r : ℝ) *
        ((2 : ℝ) ^ d * n * Real.logb 2 n) ^ ((1 : ℝ) / r)) / (r : ℝ) ^ 3 ≤
        (k' : ℝ) / (64 * (r : ℝ)) := by
      calc
        nobfUpperc * (nobfUpperC * (r : ℝ) *
            ((2 : ℝ) ^ d * n * Real.logb 2 n) ^ ((1 : ℝ) / r)) / (r : ℝ) ^ 3
          ≤ (1 / 128 : ℝ) * (k' : ℝ) / (r : ℝ) ^ 3 := by
              rw [nobfUpperc]
              gcongr
        _ ≤ (1 / 128 : ℝ) * (k' : ℝ) / (r : ℝ) := by gcongr
        _ ≤ (k' : ℝ) / (64 * (r : ℝ)) := by
              have hk0 : (0 : ℝ) ≤ k' := Nat.cast_nonneg k'
              have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              nlinarith
    have hneg_eq : -nobfUpperc * (nobfUpperC * (r : ℝ) *
        ((2 : ℝ) ^ d * n * Real.logb 2 n) ^ ((1 : ℝ) / r)) / (r : ℝ) ^ 3 =
        -(nobfUpperc * (nobfUpperC * (r : ℝ) *
          ((2 : ℝ) ^ d * n * Real.logb 2 n) ^ ((1 : ℝ) / r)) / (r : ℝ) ^ 3) := by ring
    rw [hneg_eq, neg_div]
    linarith
  · have hn1 : n ≤ 1 := by omega
    have hk_zero : nobfUpperC * (r : ℝ) *
        ((2 : ℝ) ^ d * n * Real.logb 2 n) ^ ((1 : ℝ) / r) = 0 := by
      have hne : (r : ℝ)⁻¹ ≠ 0 := by positivity
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn1 with rfl | rfl <;>
        simp [Real.zero_rpow hne]
    have htriv : ∀ P : lowDegree (ZMod 2) (Fin n) r, ∀ k' : ℕ,
        IsExtractor (fun x => decide (P.1 x = 1))
          {X : PMF (BitString n) | IsLocalNOBFSource d k' X}
          ((2 : ℝ) ^ (-nobfUpperc * (nobfUpperC * (r : ℝ) *
            ((2 : ℝ) ^ d * n * Real.logb 2 n) ^ ((1 : ℝ) / r)) / (r : ℝ) ^ 3)) := by
      intro P _ X _
      have herr1 : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-nobfUpperc * (nobfUpperC * (r : ℝ) *
          ((2 : ℝ) ^ d * n * Real.logb 2 n) ^ ((1 : ℝ) / r)) / (r : ℝ) ^ 3) := by
        rw [hk_zero, mul_zero, zero_div, Real.rpow_zero]
        norm_num
      have h01 : 0 ≤ (((X.map (fun x => decide (P.1 x = 1))) true).toReal) ∧
          (((X.map (fun x => decide (P.1 x = 1))) true).toReal) ≤ 1 :=
        ⟨ENNReal.toReal_nonneg, by
          calc
            ((X.map (fun x => decide (P.1 x = 1))) true).toReal ≤ (1 : ENNReal).toReal :=
              ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one _ _)
            _ = 1 := ENNReal.toReal_one⟩
      have habs : |((X.map (fun x => decide (P.1 x = 1))) true).toReal - (1 / 2 : ℝ)| ≤ 1 / 2 :=
        abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
      exact habs.trans herr1
    have hall : Finset.univ.filter (fun P : lowDegree (ZMod 2) (Fin n) r =>
        ∀ (k' : ℕ), nobfUpperC * (r : ℝ) *
          ((2 : ℝ) ^ d * n * Real.logb 2 n) ^ ((1 : ℝ) / r) ≤ k' →
          IsExtractor (fun x => decide (P.1 x = 1))
            {X : PMF (BitString n) | IsLocalNOBFSource d k' X}
            ((2 : ℝ) ^ (-nobfUpperc * (nobfUpperC * (r : ℝ) *
              ((2 : ℝ) ^ d * n * Real.logb 2 n) ^ ((1 : ℝ) / r)) / (r : ℝ) ^ 3))) =
                Finset.univ := by
      ext P
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact fun k' _ => htriv P k'
    rw [hall, Finset.card_univ]
    have hV_pos : (0 : ℝ) < (Fintype.card (lowDegree (ZMod 2) (Fin n) r) : ℝ) :=
      Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨0⟩)
    rw [div_self hV_pos.ne']
    norm_num

/-! ### Theorem 1.1: Technical Upper Bound for `d`-Local Sources -/

/-- **Theorem 1.1** (Technical version of Theorem 1, Upper Bound):
There are universal constants `C, c > 0` such that for all `n, d, r : ℕ` with `1 ≤ d` and `1 ≤ r`,
with probability at least `0.99` over a random `P ∈ lowDegree (ZMod 2) (Fin n) r`, `P` is an
`ε`-extractor for all `d`-local sources with min-entropy
`≥ k = C 2^d d^2 r (2^d n log₂ n)^(1/r)`, where `ε = 2^(-c k / (r^3 2^d d^2))`. -/
theorem theorem_1_1 :
    ∃ (C c : ℝ), 0 < C ∧ 0 < c ∧ ∀ (n d r : ℕ), 1 ≤ d → 1 ≤ r →
      ∀ [Fintype (lowDegree (ZMod 2) (Fin n) r)],
      (#(@Finset.filter (lowDegree (ZMod 2) (Fin n) r)
          (fun P => IsExtractor (fun x => decide (P.1 x = 1))
            {X : PMF (BitString n) | IsLocalSource d X ∧
              C * (2 : ℝ) ^ d * (d : ℝ) ^ 2 * (r : ℝ) *
                ((2 : ℝ) ^ d * n * Real.logb 2 n) ^ ((1 : ℝ) / r) ≤ minEntropy X}
            ((2 : ℝ) ^ (-c * (C * (2 : ℝ) ^ d * (d : ℝ) ^ 2 * (r : ℝ) *
                ((2 : ℝ) ^ d * n * Real.logb 2 n) ^ ((1 : ℝ) / r)) /
              ((r : ℝ) ^ 3 * (2 : ℝ) ^ d * (d : ℝ) ^ 2))))
          (Classical.decPred _) Finset.univ) : ℝ) /
        (Fintype.card (lowDegree (ZMod 2) (Fin n) r) : ℝ) ≥ 99 / 100 := by
  obtain ⟨c₂, hc₂, hthm2⟩ := theorem_2
  let M₀ : ℝ := max nobfUpperC (2 / c₂)
  let C : ℝ := 2 * M₀ / c₂
  let c : ℝ := min (c₂ / 256) (c₂ ^ 2 / 8)
  have hM₀_pos : 0 < M₀ := by positivity
  have hC_pos : 0 < C := by positivity
  have hc_pos : 0 < c := by positivity
  refine ⟨C, c, hC_pos, hc_pos, fun n d r hd hr _ => ?_⟩
  classical
  by_cases hn : 2 ≤ n
  · obtain ⟨_, hlog1, _⟩ := two_pow_le_two_pow_self_mul_logb (d := d) hn
    have hM_ge2 : 2 ≤ (2 : ℝ) ^ d * n * Real.logb 2 n := by
      have h1 : (2 : ℝ) ≤ n := by exact_mod_cast hn
      have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ d := by exact_mod_cast Nat.one_le_two_pow (n := d)
      nlinarith
    have hM_rpow : 1 ≤ ((2 : ℝ) ^ d * n * Real.logb 2 n) ^ ((1 : ℝ) / r) :=
      Real.one_le_rpow (by linarith) (by positivity)
    let k : ℝ := C * (2 : ℝ) ^ d * (d : ℝ) ^ 2 * (r : ℝ) *
      ((2 : ℝ) ^ d * n * Real.logb 2 n) ^ ((1 : ℝ) / r)
    let k'real : ℝ := c₂ * k / ((2 : ℝ) ^ d * (d : ℝ) ^ 2)
    have hk_eq : k'real =
        2 * M₀ * (r : ℝ) * ((2 : ℝ) ^ d * n * Real.logb 2 n) ^ ((1 : ℝ) / r) := by
      have h2d : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
      have hd2 : (0 : ℝ) < (d : ℝ) ^ 2 := by positivity
      dsimp only [k'real, k, C]
      field_simp [hc₂.ne', h2d.ne', hd2.ne']
    have hk'_ge_k₀ : nobfUpperC * (r : ℝ) *
        ((2 : ℝ) ^ d * n * Real.logb 2 n) ^ ((1 : ℝ) / r) ≤ k'real := by
      have hM₀_nobf : nobfUpperC ≤ M₀ := le_max_left _ _
      rw [hk_eq]
      have : nobfUpperC ≤ 2 * M₀ := by linarith
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right this (Nat.cast_nonneg r)) (by positivity)
    have hc₂_k' : 2 ≤ c₂ * k'real := by
      have hk'_ge_2c2 : 2 / c₂ ≤ k'real := by
        have hM₀_c2 : 2 / c₂ ≤ M₀ := le_max_right _ _
        have hhr : (1 : ℝ) ≤ r := by exact_mod_cast hr
        have hprod1 : 1 ≤ (r : ℝ) * ((2 : ℝ) ^ d * n * Real.logb 2 n) ^ ((1 : ℝ) / r) :=
          one_le_mul_of_one_le_of_one_le hhr hM_rpow
        rw [hk_eq]
        nlinarith
      calc
        2 = c₂ * (2 / c₂) := by field_simp [hc₂.ne']
        _ ≤ c₂ * k'real := mul_le_mul_of_nonneg_left hk'_ge_2c2 hc₂.le
    have hnobf := theorem_4_2_all_k (d := d) hn hr
    have hV_pos : (0 : ℝ) < (Fintype.card (lowDegree (ZMod 2) (Fin n) r) : ℝ) :=
      Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨0⟩)
    refine le_trans hnobf (div_le_div_of_nonneg_right ?_ hV_pos.le)
    refine Nat.cast_le.mpr (Finset.card_le_card fun P hP => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP ⊢
    intro X ⟨hX_loc, hkX⟩
    obtain ⟨m, Y, hm_ge, hclose, hY⟩ := hthm2 n d hd X k hX_loc hkX
    change k'real ≤ (m : ℝ) at hm_ge
    change dist X Y ≤ (2 : ℝ) ^ (-c₂ * k'real) at hclose
    change InConvexHull Y {Z | IsLocalNOBFSource d m Z} at hY
    have hm_ge_k₀ : nobfUpperC * (r : ℝ) *
        ((2 : ℝ) ^ d * n * Real.logb 2 n) ^ ((1 : ℝ) / r) ≤ m := hk'_ge_k₀.trans hm_ge
    have hext_nobf := hP m hm_ge_k₀
    refine (isExtractor_of_inConvexHull hclose hY hext_nobf).trans ?_
    let e : ℝ := c * k / ((r : ℝ) ^ 3 * (2 : ℝ) ^ d * (d : ℝ) ^ 2)
    have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
    have hr3 : (r : ℝ) ≤ (r : ℝ) ^ 3 := by
      calc
        (r : ℝ) = (r : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (r : ℝ) ^ 3 := pow_le_pow_right₀ hr1 (by omega)
    have h1_term : (2 : ℝ) ^ (-(m : ℝ) / (64 * (r : ℝ))) / 2 ≤ (2 : ℝ) ^ (-e - 1) := by
      rw [show (2 : ℝ) ^ (-(m : ℝ) / (64 * (r : ℝ))) / 2 =
          (2 : ℝ) ^ (-(m : ℝ) / (64 * (r : ℝ)) - 1) by
        rw [div_eq_mul_inv, show (2 : ℝ)⁻¹ = (2 : ℝ) ^ (-1 : ℝ) by norm_num,
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have hc1 : c ≤ c₂ / 256 := min_le_left _ _
      have he_le : e ≤ (m : ℝ) / (64 * (r : ℝ)) := by
        have h2d : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
        have hd2 : (0 : ℝ) < (d : ℝ) ^ 2 := by positivity
        have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
        have hk'_nn : 0 ≤ k'real := by rw [hk_eq]; positivity
        calc
          e = (c / c₂) * k'real / (r : ℝ) ^ 3 := by
                dsimp only [e, k'real]; field_simp [hc₂.ne', h2d.ne', hd2.ne', hr_pos.ne']
          _ ≤ ((c₂ / 256) / c₂) * (m : ℝ) / (r : ℝ) ^ 3 := by gcongr
          _ = (m : ℝ) / (256 * (r : ℝ) ^ 3) := by
                field_simp [hc₂.ne', hr_pos.ne']
          _ ≤ (m : ℝ) / (64 * (r : ℝ)) := by
                rw [div_le_div_iff₀ (by positivity) (by positivity)]
                nlinarith [show (0 : ℝ) ≤ m from Nat.cast_nonneg m, hr3]
      rw [neg_div]
      linarith
    have h2_term : (2 : ℝ) ^ (-c₂ * k'real) ≤ (2 : ℝ) ^ (-e - 1) := by
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have hc2 : c ≤ c₂ ^ 2 / 8 := min_le_right _ _
      have he_le2 : e ≤ c₂ * k'real / 2 := by
        have h2d : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
        have hd2 : (0 : ℝ) < (d : ℝ) ^ 2 := by positivity
        have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
        have hr3_1 : (1 : ℝ) ≤ (r : ℝ) ^ 3 := by nlinarith [hr3]
        have hk'_nn : 0 ≤ k'real := by rw [hk_eq]; positivity
        calc
          e = (c / c₂) * k'real / (r : ℝ) ^ 3 := by
                dsimp only [e, k'real]; field_simp [hc₂.ne', h2d.ne', hd2.ne', hr_pos.ne']
          _ ≤ ((c₂ ^ 2 / 8) / c₂) * k'real / 1 := by gcongr
          _ = c₂ * k'real / 8 := by field_simp [hc₂.ne']
          _ ≤ c₂ * k'real / 2 := by nlinarith [hc₂.le, hk'_nn]
      linarith
    calc
      (2 : ℝ) ^ (-(m : ℝ) / (64 * (r : ℝ))) / 2 + (2 : ℝ) ^ (-c₂ * k'real)
        ≤ (2 : ℝ) ^ (-e - 1) + (2 : ℝ) ^ (-e - 1) := add_le_add h1_term h2_term
      _ = (2 : ℝ) ^ (-e) := by
        rw [← two_mul, show (2 : ℝ) * (2 : ℝ) ^ (-e - 1) = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-e - 1)
          by simp, ← Real.rpow_add (by norm_num)]
        congr 1; ring
      _ = (2 : ℝ) ^ (-c * (C * (2 : ℝ) ^ d * (d : ℝ) ^ 2 * (r : ℝ) *
            ((2 : ℝ) ^ d * n * Real.logb 2 n) ^ ((1 : ℝ) / r)) /
            ((r : ℝ) ^ 3 * (2 : ℝ) ^ d * (d : ℝ) ^ 2)) := by
        dsimp only [e, k]
        congr 1; ring
  · have hn1 : n ≤ 1 := by omega
    have htriv_exp : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-c * (C * (2 : ℝ) ^ d * (d : ℝ) ^ 2 * (r : ℝ) *
        ((2 : ℝ) ^ d * n * Real.logb 2 n) ^ ((1 : ℝ) / r)) /
        ((r : ℝ) ^ 3 * (2 : ℝ) ^ d * (d : ℝ) ^ 2)) := by
      have hne : (r : ℝ)⁻¹ ≠ 0 := by positivity
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn1 with rfl | rfl <;>
        · simp [Real.zero_rpow hne]; norm_num
    have htriv : ∀ P : lowDegree (ZMod 2) (Fin n) r,
        IsExtractor (fun x => decide (P.1 x = 1))
          {X : PMF (BitString n) | IsLocalSource d X ∧
            C * (2 : ℝ) ^ d * (d : ℝ) ^ 2 * (r : ℝ) *
              ((2 : ℝ) ^ d * n * Real.logb 2 n) ^ ((1 : ℝ) / r) ≤ minEntropy X}
          ((2 : ℝ) ^ (-c * (C * (2 : ℝ) ^ d * (d : ℝ) ^ 2 * (r : ℝ) *
            ((2 : ℝ) ^ d * n * Real.logb 2 n) ^ ((1 : ℝ) / r)) /
            ((r : ℝ) ^ 3 * (2 : ℝ) ^ d * (d : ℝ) ^ 2))) := by
      intro P X _
      have h01 : 0 ≤ (((X.map (fun x => decide (P.1 x = 1))) true).toReal) ∧
          (((X.map (fun x => decide (P.1 x = 1))) true).toReal) ≤ 1 :=
        ⟨ENNReal.toReal_nonneg, by
          calc
            ((X.map (fun x => decide (P.1 x = 1))) true).toReal ≤ (1 : ENNReal).toReal :=
              ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one _ _)
            _ = 1 := ENNReal.toReal_one⟩
      exact (abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩).trans htriv_exp
    have hV_pos : (0 : ℝ) < (Fintype.card (lowDegree (ZMod 2) (Fin n) r) : ℝ) :=
      Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨0⟩)
    have hcard : Finset.univ.filter (fun P : lowDegree (ZMod 2) (Fin n) r =>
        IsExtractor (fun x => decide (P.1 x = 1))
          {X : PMF (BitString n) | IsLocalSource d X ∧
            C * (2 : ℝ) ^ d * (d : ℝ) ^ 2 * (r : ℝ) *
              ((2 : ℝ) ^ d * n * Real.logb 2 n) ^ ((1 : ℝ) / r) ≤ minEntropy X}
          ((2 : ℝ) ^ (-c * (C * (2 : ℝ) ^ d * (d : ℝ) ^ 2 * (r : ℝ) *
            ((2 : ℝ) ^ d * n * Real.logb 2 n) ^ ((1 : ℝ) / r)) /
            ((r : ℝ) ^ 3 * (2 : ℝ) ^ d * (d : ℝ) ^ 2)))) = Finset.univ := by
      ext P
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact htriv P
    rw [hcard, Finset.card_univ, div_self hV_pos.ne']
    norm_num

/-! ### Theorem 1 (Upper Bound, `r = 0` Counterexample, and Combined Main Result) -/

/-- **Theorem 1 (Upper bound, repaired for `r ≥ 1`)**: For fixed `d` and `r ≥ 1`, there exist
constants `C, c > 0` (depending on `d, r`) such that for all `n : ℕ` and `k ≥ C (n log₂ n)^(1/r)`,
there exists a degree-`≤ r` polynomial that is a `2^(-c k)`-extractor for `d`-local sources with
min-entropy `≥ k`. -/
theorem theorem_1_upper_repaired (d r : ℕ) (hr : 1 ≤ r) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (n : ℕ) (k : ℝ),
      C * ((n : ℝ) * Real.logb 2 n) ^ ((1 : ℝ) / r) ≤ k →
      ∃ f : MvPolynomial (Fin n) (ZMod 2), f.totalDegree ≤ r ∧
        IsExtractor (polyEval f) {X : PMF (BitString n) | IsLocalSource d X ∧ k ≤ minEntropy X}
          ((2 : ℝ) ^ (-c * k)) := by
  classical
  obtain ⟨c₂, hc₂, hthm2⟩ := theorem_2
  let M₀ : ℝ := max nobfUpperC (2 / c₂)
  let C₁ : ℝ := 2 * M₀ / c₂
  let d' : ℕ := max d 1
  let factor : ℝ := C₁ * (2 : ℝ) ^ d' * (d' : ℝ) ^ 2 * (r : ℝ) *
    ((2 : ℝ) ^ d') ^ ((1 : ℝ) / r)
  let C : ℝ := max 2 factor
  let c : ℝ := min (min (c₂ / (256 * (r : ℝ) * (2 : ℝ) ^ d' * (d' : ℝ) ^ 2))
    (c₂ ^ 2 / (8 * (2 : ℝ) ^ d' * (d' : ℝ) ^ 2))) (1 / 2)
  have hM₀_pos : 0 < M₀ := by positivity
  have hC₁_pos : 0 < C₁ := by positivity
  have hd'_pos : 1 ≤ d' := le_max_right d 1
  have hfactor_pos : 0 < factor := by positivity
  have hC_pos : 0 < C := by positivity
  have hc_pos : 0 < c := by positivity
  refine ⟨C, c, hC_pos, hc_pos, fun n k hk => ?_⟩
  by_cases hn : 2 ≤ n
  · obtain ⟨_, hlog1, _⟩ := two_pow_le_two_pow_self_mul_logb (d := d') hn
    have hk_ge_k₀ : C₁ * (2 : ℝ) ^ d' * (d' : ℝ) ^ 2 * (r : ℝ) *
        ((2 : ℝ) ^ d' * n * Real.logb 2 n) ^ ((1 : ℝ) / r) ≤ k := by
      have hsplit : ((2 : ℝ) ^ d' * n * Real.logb 2 n) ^ ((1 : ℝ) / r) =
          ((2 : ℝ) ^ d') ^ ((1 : ℝ) / r) * ((n : ℝ) * Real.logb 2 n) ^ ((1 : ℝ) / r) := by
        rw [mul_assoc, Real.mul_rpow (by positivity) (by nlinarith)]
      rw [hsplit]
      calc
        C₁ * (2 : ℝ) ^ d' * (d' : ℝ) ^ 2 * (r : ℝ) *
            (((2 : ℝ) ^ d') ^ ((1 : ℝ) / r) * ((n : ℝ) * Real.logb 2 n) ^ ((1 : ℝ) / r))
          = factor * ((n : ℝ) * Real.logb 2 n) ^ ((1 : ℝ) / r) := by dsimp only [factor]; ring
        _ ≤ C * ((n : ℝ) * Real.logb 2 n) ^ ((1 : ℝ) / r) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
        _ ≤ k := hk
    have hM_ge2 : 2 ≤ (2 : ℝ) ^ d' * n * Real.logb 2 n := by
      have h1 : (2 : ℝ) ≤ n := by exact_mod_cast hn
      have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ d' := by exact_mod_cast Nat.one_le_two_pow (n := d')
      nlinarith
    have hM_rpow : 1 ≤ ((2 : ℝ) ^ d' * n * Real.logb 2 n) ^ ((1 : ℝ) / r) :=
      Real.one_le_rpow (by linarith) (by positivity)
    let k'real : ℝ := c₂ * k / ((2 : ℝ) ^ d' * (d' : ℝ) ^ 2)
    have hk_div_ge : 2 * M₀ * (r : ℝ) *
        ((2 : ℝ) ^ d' * n * Real.logb 2 n) ^ ((1 : ℝ) / r) ≤ k'real := by
      have h2d : (0 : ℝ) < (2 : ℝ) ^ d' := by positivity
      have hd2 : (0 : ℝ) < (d' : ℝ) ^ 2 := by positivity
      dsimp only [k'real]
      rw [le_div_iff₀ (by positivity)]
      calc
        2 * M₀ * (r : ℝ) * ((2 : ℝ) ^ d' * n * Real.logb 2 n) ^ ((1 : ℝ) / r) *
            ((2 : ℝ) ^ d' * (d' : ℝ) ^ 2)
          = c₂ * (C₁ * (2 : ℝ) ^ d' * (d' : ℝ) ^ 2 * (r : ℝ) *
              ((2 : ℝ) ^ d' * n * Real.logb 2 n) ^ ((1 : ℝ) / r)) := by
              dsimp only [C₁]; field_simp [hc₂.ne']
        _ ≤ c₂ * k := mul_le_mul_of_nonneg_left hk_ge_k₀ hc₂.le
    have hk'_ge_k₀ : nobfUpperC * (r : ℝ) *
        ((2 : ℝ) ^ d' * n * Real.logb 2 n) ^ ((1 : ℝ) / r) ≤ k'real := by
      have hM₀_nobf : nobfUpperC ≤ M₀ := le_max_left _ _
      have : nobfUpperC ≤ 2 * M₀ := by linarith
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this
        (Nat.cast_nonneg r)) (by positivity)).trans hk_div_ge
    have h42 := theorem_4_2_all_k (n := n) (d := d') (r := r) hn hr
    have hne : (Finset.univ.filter fun P : lowDegree (ZMod 2) (Fin n) r =>
        ∀ k'' : ℕ, nobfUpperC * (r : ℝ) *
          ((2 : ℝ) ^ d' * n * Real.logb 2 n) ^ ((1 : ℝ) / r) ≤ k'' →
          IsExtractor (fun x => decide (P.1 x = 1))
            {X : PMF (BitString n) | IsLocalNOBFSource d' k'' X}
            ((2 : ℝ) ^ (-(k'' : ℝ) / (64 * (r : ℝ))) / 2)).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div] at h42
      norm_num at h42
    obtain ⟨P, hP⟩ := hne
    have hP_all := (Finset.mem_filter.mp hP).2
    obtain ⟨f, hf_deg, hf_eq⟩ := exists_mvPolynomial_of_mem_lowDegree P.2
    refine ⟨f, hf_deg, fun X ⟨hX_loc, hkX⟩ => ?_⟩
    have hX_loc' : IsLocalSource d' X := isLocalSource_mono (le_max_left d 1) hX_loc
    obtain ⟨m, Y, hm_ge, hclose, hY⟩ := hthm2 n d' hd'_pos X k hX_loc' hkX
    change k'real ≤ (m : ℝ) at hm_ge
    change dist X Y ≤ (2 : ℝ) ^ (-c₂ * k'real) at hclose
    change InConvexHull Y {Z | IsLocalNOBFSource d' m Z} at hY
    have hext_nobf := hP_all m (hk'_ge_k₀.trans hm_ge)
    have hpoly : polyEval f = fun x => decide (P.1 x = 1) := by
      funext x; simp [polyEval_eq_decide, hf_eq]
    rw [hpoly]
    refine (isExtractor_of_inConvexHull hclose hY hext_nobf).trans ?_
    have h1_term : (2 : ℝ) ^ (-(m : ℝ) / (64 * (r : ℝ))) / 2 ≤ (2 : ℝ) ^ (-c * k - 1) := by
      rw [show (2 : ℝ) ^ (-(m : ℝ) / (64 * (r : ℝ))) / 2 =
          (2 : ℝ) ^ (-(m : ℝ) / (64 * (r : ℝ)) - 1) by
        rw [div_eq_mul_inv, show (2 : ℝ)⁻¹ = (2 : ℝ) ^ (-1 : ℝ) by norm_num,
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have hc1 : c ≤ c₂ / (256 * (r : ℝ) * (2 : ℝ) ^ d' * (d' : ℝ) ^ 2) :=
        (min_le_left _ _).trans (min_le_left _ _)
      have hck : c * k ≤ (m : ℝ) / (64 * (r : ℝ)) := by
        have hk0 : 0 ≤ k := hk.trans' (by positivity)
        have h2d : (0 : ℝ) < (2 : ℝ) ^ d' := by positivity
        have hd2 : (0 : ℝ) < (d' : ℝ) ^ 2 := by positivity
        have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
        calc
          c * k ≤ (c₂ / (256 * (r : ℝ) * (2 : ℝ) ^ d' * (d' : ℝ) ^ 2)) * k :=
              mul_le_mul_of_nonneg_right hc1 hk0
          _ = k'real / (256 * (r : ℝ)) := by
              dsimp only [k'real]; field_simp [h2d.ne', hd2.ne', hr_pos.ne']
          _ ≤ (m : ℝ) / (256 * (r : ℝ)) := by gcongr
          _ ≤ (m : ℝ) / (64 * (r : ℝ)) := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              nlinarith [show (0 : ℝ) ≤ m from Nat.cast_nonneg m]
      rw [neg_div]
      linarith
    have h2_term : (2 : ℝ) ^ (-c₂ * k'real) ≤ (2 : ℝ) ^ (-c * k - 1) := by
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have hc2 : c ≤ c₂ ^ 2 / (8 * (2 : ℝ) ^ d' * (d' : ℝ) ^ 2) :=
        (min_le_left _ _).trans (min_le_right _ _)
      have hck : c * k ≤ c₂ * k'real / 2 := by
        have hk0 : 0 ≤ k := hk.trans' (by positivity)
        have h2d : (0 : ℝ) < (2 : ℝ) ^ d' := by positivity
        have hd2 : (0 : ℝ) < (d' : ℝ) ^ 2 := by positivity
        calc
          c * k ≤ (c₂ ^ 2 / (8 * (2 : ℝ) ^ d' * (d' : ℝ) ^ 2)) * k :=
              mul_le_mul_of_nonneg_right hc2 hk0
          _ = (c₂ / 8) * k'real := by
              dsimp only [k'real]; field_simp [h2d.ne', hd2.ne']
          _ ≤ c₂ * k'real / 2 := by
              have hk'_nn : 0 ≤ k'real := by dsimp only [k'real]; positivity
              nlinarith [hc₂.le]
      have hc₂_k' : 2 ≤ c₂ * k'real := by
        have hM₀_c2 : 2 / c₂ ≤ M₀ := le_max_right _ _
        have hhr : (1 : ℝ) ≤ r := by exact_mod_cast hr
        have hprod1 : 1 ≤ (r : ℝ) * ((2 : ℝ) ^ d' * n * Real.logb 2 n) ^ ((1 : ℝ) / r) :=
          one_le_mul_of_one_le_of_one_le hhr hM_rpow
        have hk'1 : M₀ ≤ 2 * M₀ * (r : ℝ) * ((2 : ℝ) ^ d' * n * Real.logb 2 n) ^ ((1 : ℝ) / r) := by
          nlinarith
        calc
          2 = c₂ * (2 / c₂) := by field_simp [hc₂.ne']
          _ ≤ c₂ * k'real := mul_le_mul_of_nonneg_left (hM₀_c2.trans (hk'1.trans hk_div_ge)) hc₂.le
      linarith
    calc
      (2 : ℝ) ^ (-(m : ℝ) / (64 * (r : ℝ))) / 2 + (2 : ℝ) ^ (-c₂ * k'real)
        ≤ (2 : ℝ) ^ (-c * k - 1) + (2 : ℝ) ^ (-c * k - 1) := add_le_add h1_term h2_term
      _ = (2 : ℝ) ^ (-c * k) := by
        rw [← two_mul, show (2 : ℝ) * (2 : ℝ) ^ (-c * k - 1) = (2 : ℝ) ^ (1 : ℝ) *
          (2 : ℝ) ^ (-c * k - 1) by simp, ← Real.rpow_add (by norm_num)]
        congr 1; ring
  · have hn1 : n ≤ 1 := by omega
    refine ⟨0, by simp, fun X ⟨_, hkX⟩ => ?_⟩
    have hX_le : minEntropy X ≤ 1 := by
      have hcard := minEntropy_le_logb_card (p := X)
      have hcard2 : (Fintype.card (BitString n) : ℝ) ≤ 2 := by
        simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
        exact_mod_cast (Nat.pow_le_pow_right (by omega) hn1).trans_eq (by norm_num)
      calc
        minEntropy X ≤ Real.logb 2 (Fintype.card (BitString n)) := hcard
        _ ≤ Real.logb 2 2 := Real.logb_le_logb_of_le (by norm_num) (by positivity) hcard2
        _ = 1 := Real.logb_self_eq_one (by norm_num)
    have hk_le1 : k ≤ 1 := hkX.trans hX_le
    have hlog0 : 0 ≤ Real.logb 2 n := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn1 with rfl | rfl <;> simp
    have hk_nonneg : 0 ≤ k := hk.trans' (by positivity)
    have hc_le_half : c ≤ 1 / 2 := min_le_right _ _
    have hck_le : c * k ≤ 1 / 2 := by nlinarith
    have herr_ge : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-c * k) := by
      have h1 : (2 : ℝ) ^ (-1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-c * k) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have hsq : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-1 / 2 : ℝ) := by
        rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.rpow_neg (by norm_num),
          le_inv_comm₀ (by positivity) (by positivity), ← Real.sqrt_eq_rpow]
        have : Real.sqrt 2 < 2 := by
          rw [Real.sqrt_lt' (by norm_num)]; norm_num
        linarith
      exact hsq.trans h1
    have h01 : 0 ≤ (((X.map (polyEval 0)) true).toReal) ∧
        (((X.map (polyEval 0)) true).toReal) ≤ 1 :=
      ⟨ENNReal.toReal_nonneg, by
        calc
          ((X.map (polyEval 0)) true).toReal ≤ (1 : ENNReal).toReal :=
            ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one _ _)
          _ = 1 := ENNReal.toReal_one⟩
    exact (abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩).trans herr_ge

/-- **Impossibility at `r = 0` (`deg f = 0`)**: For any `d ≥ 1`, `n : ℕ`, `k ≤ n`, and
`ε < 1 / 2`, no degree-`0` polynomial can `ε`-extract from `d`-local sources on `BitString n` with
min-entropy `≥ k`. -/
theorem theorem_1_counterexample_r_eq_zero {d : ℕ} (hd : 1 ≤ d) {n : ℕ} {k : ℝ}
    (hk : k ≤ n) {ε : ℝ} (hε : ε < 1 / 2)
    (f : MvPolynomial (Fin n) (ZMod 2)) (hf : f.totalDegree ≤ 0) :
    ¬IsExtractor (polyEval f)
      {X : PMF (BitString n) | IsLocalSource d X ∧ k ≤ minEntropy X} ε := by
  intro hext
  let U := PMF.uniformOfFintype (BitString n)
  have hU_loc : IsLocalSource d U :=
    ⟨n, id, (PMF.map_id U).symm, fun i => ⟨{i}, by simpa using hd, fun y₁ y₂ hy =>
      hy i (Finset.mem_singleton_self i)⟩⟩
  have hU_ent : (n : ℝ) ≤ minEntropy U := by
    rw [minEntropy_uniformOfFintype, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      Nat.cast_pow, Nat.cast_ofNat, Real.logb_two_pow]
  have hconst : ∃ b : Bool, ∀ x : BitString n, polyEval f x = b := by
    have hf0 : f.totalDegree = 0 := Nat.eq_zero_of_le_zero hf
    have hsupp : ∀ m ∈ f.support, m = 0 := fun m hm => Finsupp.ext fun i => by
      by_contra hi
      have hi0 : m i ≠ 0 := by simpa using hi
      have him : i ∈ m.support := Finsupp.mem_support_iff.mpr hi0
      have hle : m i ≤ f.totalDegree := by
        calc
          m i ≤ m.sum (fun _ e => e) :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) him
          _ ≤ f.totalDegree := MvPolynomial.le_totalDegree hm
      exact hi0 (Nat.le_zero.mp (hle.trans_eq hf0))
    refine ⟨polyEval f 0, fun x => ?_⟩
    simp only [polyEval_eq_decide, evalZMod_eq_eval, MvPolynomial.eval_eq]
    congr 2
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [hsupp m hm]
    simp
  rcases hconst with ⟨b, hb⟩
  have herr := hext U ⟨hU_loc, hk.trans hU_ent⟩
  have hmap_const : U.map (polyEval f) = PMF.pure b := by
    ext y
    rw [PMF.map_apply, PMF.pure_apply]
    simp_rw [hb]
    split_ifs with hy
    · exact U.tsum_coe
    · simp
  rw [hmap_const, PMF.pure_apply] at herr
  cases b <;> simp at herr <;> norm_num at herr <;> linarith

/-- **Counterexample at `r = 1` in Theorem 1**: For any constants `C, c > 0`, for sufficiently
large `n`, no distribution on `BitString n` has min-entropy `≥ c * (n log₂ n)^(1/1) > n`. -/
theorem theorem_1_counterexample_r_eq_one (C c : ℝ) (_hC : 0 < C) (hc : 0 < c) :
    ∃ n : ℕ, 1 ≤ n ∧
      ∀ X : PMF (BitString n),
        ¬(c * ((n : ℝ) * Real.logb 2 n) ^ ((1 : ℝ) / (1 : ℕ)) ≤ minEntropy X) := by
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (1 / c)
  let M : ℕ := M₀ + 1
  have hM_gt : 1 < c * (M : ℝ) := by
    have h1 : 1 / c < (M : ℝ) := hM₀.trans (by exact_mod_cast (by omega : M₀ < M))
    rw [mul_comm]
    exact (div_lt_iff₀ hc).mp h1
  let n : ℕ := 2 ^ M
  have hn1 : 1 ≤ n := Nat.one_le_two_pow
  refine ⟨n, hn1, fun X hle => ?_⟩
  have hlog : Real.logb 2 n = M := by
    rw [show (n : ℝ) = (2 : ℝ) ^ M by norm_cast, Real.logb_pow]
    simp [Real.logb_self_eq_one]
  rw [Nat.cast_one, div_one, Real.rpow_one, hlog] at hle
  have hX_le : minEntropy X ≤ n := by
    have hcard := minEntropy_le_logb_card (p := X)
    simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat,
      Real.logb_pow, Real.logb_self_eq_one] using hcard
  have hn_pos : (0 : ℝ) < n := by positivity
  have h1 : (n : ℝ) < c * (n : ℝ) * (M : ℝ) := by
    calc
      (n : ℝ) = (n : ℝ) * 1 := (mul_one _).symm
      _ < (n : ℝ) * (c * (M : ℝ)) := mul_lt_mul_of_pos_left hM_gt hn_pos
      _ = c * (n : ℝ) * (M : ℝ) := by ring
  linarith

/-- **Counterexample at `d = 0` in Theorem 1**: Every `0`-local source is a point mass with
min-entropy `0`, so for `n ≥ 2` and any `c > 0`, no `0`-local source has min-entropy
`≥ c * (n log₂ n)^(1/r) > 0`. -/
theorem theorem_1_counterexample_d_eq_zero {r : ℕ} (_hr : 1 ≤ r) (C c : ℝ)
    (_hC : 0 < C) (hc : 0 < c) :
    ∃ n : ℕ, 2 ≤ n ∧
      ∀ X : PMF (BitString n), IsLocalSource 0 X →
        ¬(c * ((n : ℝ) * Real.logb 2 n) ^ ((1 : ℝ) / r) ≤ minEntropy X) := by
  refine ⟨2, le_rfl, fun X hX hle => ?_⟩
  rcases hX with ⟨m, g, rfl, hdep⟩
  have hconst : ∀ y : BitString m, g y = g 0 := fun y => funext fun i => by
    obtain ⟨S, hS0, hSi⟩ := hdep i
    have hSe : S = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hS0)
    subst hSe
    exact hSi y 0 fun _ h => False.elim (Finset.notMem_empty _ h)
  have hmap : (PMF.uniformOfFintype (BitString m)).map g = PMF.pure (g 0) := by
    rw [show g = Function.const _ (g 0) from funext hconst, PMF.map_const]
    rfl
  have hmin0 : minEntropy ((PMF.uniformOfFintype (BitString m)).map g) = 0 := by
    rw [hmap]
    simp [minEntropy_pure]
  rw [hmin0] at hle
  have hlog2 : Real.logb 2 (2 : ℝ) = 1 := Real.logb_self_eq_one (by norm_num)
  simp only [Nat.cast_ofNat, hlog2, mul_one] at hle
  have hrpos : 0 < c * (2 : ℝ) ^ ((1 : ℝ) / r) := by positivity
  linarith

/-- **Theorem 1 (Main result, repaired for `1 ≤ d`, `2 ≤ r`)**:
For every fixed `d ≥ 1` and `r ≥ 2`, there exist constants `C, c > 0` such that for all `n : ℕ`:
1. there exists a degree-`≤ r` polynomial extracting from `d`-local sources with min-entropy
   `≥ C (n log₂ n)^(1/r)` with error `2^(-c k)`; and
2. every degree-`≤ r` polynomial is constant on the support of some `d`-local source with
   min-entropy `≥ c (n log₂ n)^(1/r)`. -/
theorem theorem_1_repaired (d r : ℕ) (hd : 1 ≤ d) (hr : 2 ≤ r) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ n : ℕ,
      (∀ k : ℝ, C * ((n : ℝ) * Real.logb 2 n) ^ ((1 : ℝ) / r) ≤ k →
        ∃ f : MvPolynomial (Fin n) (ZMod 2), f.totalDegree ≤ r ∧
          IsExtractor (polyEval f) {X : PMF (BitString n) | IsLocalSource d X ∧ k ≤ minEntropy X}
            ((2 : ℝ) ^ (-c * k))) ∧
      (∀ g : MvPolynomial (Fin n) (ZMod 2), g.totalDegree ≤ r →
        ∃ X : PMF (BitString n), IsLocalSource d X ∧
          c * ((n : ℝ) * Real.logb 2 n) ^ ((1 : ℝ) / r) ≤ minEntropy X ∧
          ∃ a : Bool, ∀ x ∈ X.support, polyEval g x = a) := by
  obtain ⟨C₁, c₁, hC₁, hc₁, hup⟩ := theorem_1_upper_repaired d r (by omega)
  let c_lb : ℝ := lbC * (r : ℝ) * (d : ℝ) ^ ((1 : ℝ) / r)
  have hc_lb_pos : 0 < c_lb := by
    have hr_pos : (0 : ℝ) < r := by positivity
    have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
    have hlbC : 0 < lbC := by norm_num [lbC_eq]
    positivity
  obtain ⟨M₁, hM₁⟩ := exists_nat_gt ((r : ℝ) / lbc)
  obtain ⟨M₂, hM₂⟩ := exists_nat_gt (Real.logb 2 d)
  let M : ℕ := max 1 (max M₁ (M₂ ^ 2))
  let N₀ : ℕ := 2 ^ M
  have hN₀_pos : (0 : ℝ) < N₀ := by positivity
  let c_small : ℝ := 1 / ((N₀ : ℝ) ^ 2)
  have hc_small_pos : 0 < c_small := by positivity
  let c : ℝ := min c₁ (min c_lb c_small)
  have hc_pos : 0 < c := lt_min hc₁ (lt_min hc_lb_pos hc_small_pos)
  refine ⟨C₁, c, hC₁, hc_pos, fun n => ?_⟩
  have hnlog_nn : 0 ≤ (n : ℝ) * Real.logb 2 n := by
    by_cases hn0 : n = 0
    · simp [hn0]
    · exact mul_nonneg (Nat.cast_nonneg n)
        (Real.logb_nonneg (by norm_num) (by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hn0)))
  refine ⟨?_, ?_⟩
  · intro k hk
    obtain ⟨f, hf, hext⟩ := hup n k hk
    refine ⟨f, hf, isExtractor_mono Set.Subset.rfl ?_ hext⟩
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have hk0 : 0 ≤ k := hk.trans' (mul_nonneg hC₁.le (Real.rpow_nonneg hnlog_nn _))
    exact mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) hk0
  · intro g hg
    by_cases hbig : N₀ ≤ n
    · have hlog_ge_M : (M : ℝ) ≤ Real.logb 2 n := by
        have h2Mn : (2 : ℝ) ^ M ≤ n := by exact_mod_cast hbig
        have hlogM : Real.logb 2 ((2 : ℝ) ^ M) = M := by
          rw [Real.logb_pow]; simp [Real.logb_self_eq_one]
        rw [← hlogM]
        exact Real.logb_le_logb_of_le (by norm_num) (by positivity) h2Mn
      have hru : (r : ℝ) ≤ lbc * Real.logb 2 n := by
        have hlbc : 0 < lbc := by norm_num [lbc_eq]
        have hrM : (r : ℝ) / lbc < M := by
          have : (M₁ : ℝ) ≤ M := by exact_mod_cast (le_max_left _ _ |>.trans (le_max_right _ _))
          linarith
        have hlt := (div_lt_iff₀ hlbc).mp hrM
        have hmul : lbc * (M : ℝ) ≤ lbc * Real.logb 2 n :=
          mul_le_mul_of_nonneg_left hlog_ge_M hlbc.le
        linarith [show (r : ℝ) < (M : ℝ) * lbc from hlt]
      have hdu : (d : ℝ) ≤ (2 : ℝ) ^ Real.sqrt (Real.logb 2 n) := by
        have hM₂_sq : (M₂ : ℝ) ^ 2 ≤ Real.logb 2 n := by
          have h1 : (M₂ ^ 2 : ℕ) ≤ M := (le_max_right _ _).trans (le_max_right _ _)
          have h2 : ((M₂ ^ 2 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast h1
          push_cast at h2
          linarith
        have hM₂_sqrt : (M₂ : ℝ) ≤ Real.sqrt (Real.logb 2 n) := by
          rw [← Real.sqrt_sq (Nat.cast_nonneg M₂)]
          exact Real.sqrt_le_sqrt hM₂_sq
        have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
        have hd_le_2M₂ : (d : ℝ) ≤ (2 : ℝ) ^ (M₂ : ℝ) := by
          rw [← Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num) hd_pos]
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hM₂.le
        exact hd_le_2M₂.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hM₂_sqrt)
      obtain ⟨X, hX_loc, hX_ent, a, ha⟩ := theorem_1_2_repaired hd hr hru hdu g hg
      refine ⟨X, hX_loc, le_trans ?_ hX_ent, a, ha⟩
      have hdn_split : ((d : ℝ) * n * Real.logb 2 n) ^ ((1 : ℝ) / r) =
          (d : ℝ) ^ ((1 : ℝ) / r) * ((n : ℝ) * Real.logb 2 n) ^ ((1 : ℝ) / r) := by
        rw [mul_assoc, Real.mul_rpow (by positivity) hnlog_nn]
      have hcle : c ≤ c_lb := (min_le_right _ _).trans (min_le_left _ _)
      have hdn_eq : c_lb * ((n : ℝ) * Real.logb 2 n) ^ ((1 : ℝ) / r) =
          lbC * (r : ℝ) * ((d : ℝ) * n * Real.logb 2 n) ^ ((1 : ℝ) / r) := by
        dsimp only [c_lb]
        rw [hdn_split]
        ring
      rw [← hdn_eq]
      exact mul_le_mul_of_nonneg_right hcle (Real.rpow_nonneg hnlog_nn _)
    · push Not at hbig
      by_cases hn2 : n ≤ 1
      · have hzero : (n : ℝ) * Real.logb 2 n = 0 := by
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn2 with rfl | rfl <;> simp
        have hne0 : ((1 : ℝ) / r) ≠ 0 := by positivity
        refine ⟨PMF.pure 0, isLocalSource_pure d 0, ?_, polyEval g 0, fun x hx => ?_⟩
        · rw [hzero, Real.zero_rpow hne0, mul_zero]
          exact minEntropy_nonneg _
        · rw [PMF.support_pure, Set.mem_singleton_iff] at hx
          subst hx
          rfl
      · push Not at hn2
        have hcard_lt : Fintype.card Bool < Fintype.card (BitString n) := by
          rw [Fintype.card_bool, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
          have h22 : 2 ^ 2 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn2
          omega
        obtain ⟨x₀, x₁, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt (polyEval g) hcard_lt
        let fpair : BitString 1 → BitString n := fun b => if b 0 then x₀ else x₁
        let X : PMF (BitString n) := (PMF.uniformOfFintype (BitString 1)).map fpair
        have hX_loc : IsLocalSource d X := by
          refine ⟨1, fpair, rfl, fun i => ⟨Finset.univ, ?_, fun a b h => ?_⟩⟩
          · simp [hd]
          · have ha0 : a = b := funext fun j => by
              have hj : j = 0 := Fin.eq_zero j
              subst hj
              exact h 0 (Finset.mem_univ _)
            subst ha0
            rfl
        have hX_ent : (1 : ℝ) ≤ minEntropy X := by
          have hinj : Function.Injective fpair := by
            intro a b hab
            by_cases ha0 : a 0 <;> by_cases hb0 : b 0
            · funext j; rw [Fin.eq_zero j, ha0, hb0]
            · simp only [fpair, ha0, hb0, ↓reduceIte, Bool.false_eq_true] at hab
              exact absurd hab hne
            · simp only [fpair, ha0, hb0, ↓reduceIte, Bool.false_eq_true] at hab
              exact absurd hab.symm hne
            · funext j
              rw [Fin.eq_zero j]
              rw [Bool.eq_false_iff.mpr ha0, Bool.eq_false_iff.mpr hb0]
          refine le_trans ?_ (le_minEntropy_map_of_injOn _ hinj.injOn le_rfl)
          rw [minEntropy_uniformOfFintype, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
          simp
        have hbound : c * ((n : ℝ) * Real.logb 2 n) ^ ((1 : ℝ) / r) ≤ 1 := by
          have hlog1 : 1 ≤ Real.logb 2 n := by
            rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
            exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hn2)
          have hlog_le_n : Real.logb 2 n ≤ n := by
            have hn_pos : (0 : ℝ) < n := by positivity
            have hle_pow : (n : ℝ) ≤ (2 : ℝ) ^ n := by
              have : n ≤ 2 ^ n := Nat.lt_two_pow_self.le
              exact_mod_cast this
            calc
              Real.logb 2 n ≤ Real.logb 2 ((2 : ℝ) ^ n) :=
                  Real.logb_le_logb_of_le (by norm_num) hn_pos hle_pow
              _ = n := by rw [Real.logb_pow]; simp [Real.logb_self_eq_one]
          have hnlog_ge1 : 1 ≤ (n : ℝ) * Real.logb 2 n := by
            have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
            nlinarith
          have hrpow_le : ((n : ℝ) * Real.logb 2 n) ^ ((1 : ℝ) / r) ≤
              (n : ℝ) * Real.logb 2 n := by
            have h1r : (1 : ℝ) / r ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ r))
              (by positivity)
            calc
              ((n : ℝ) * Real.logb 2 n) ^ ((1 : ℝ) / r)
                ≤ ((n : ℝ) * Real.logb 2 n) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le hnlog_ge1 h1r
              _ = (n : ℝ) * Real.logb 2 n := Real.rpow_one _
          have hsq : (n : ℝ) * Real.logb 2 n ≤ (N₀ : ℝ) ^ 2 := by
            have hnN : (n : ℝ) ≤ N₀ := by exact_mod_cast hbig.le
            nlinarith
          have hc_le : c ≤ c_small := (min_le_right _ _).trans (min_le_right _ _)
          calc
            c * ((n : ℝ) * Real.logb 2 n) ^ ((1 : ℝ) / r)
              ≤ c_small * ((N₀ : ℝ) ^ 2) :=
                mul_le_mul hc_le (hrpow_le.trans hsq) (by positivity) hc_small_pos.le
            _ = 1 := by dsimp only [c_small]; field_simp
        refine ⟨X, hX_loc, hbound.trans hX_ent, polyEval g x₀, fun x hx => ?_⟩
        rw [PMF.mem_support_map_iff] at hx
        obtain ⟨b, _, rfl⟩ := hx
        dsimp only [fpair]
        split_ifs
        · rfl
        · exact heq.symm

end Papers.lipics_icalp_2022_10

