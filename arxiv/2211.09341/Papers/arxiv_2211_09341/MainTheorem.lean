module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dor Minzer, Kai Zheng, "Approaching the
   Soundness Barrier: A Near Optimal Analysis of the Cube versus Cube Test", arXiv:2211.09341,
   https://arxiv.org/abs/2211.09341. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_09341.PairwiseConsistency

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Soundness of the Cube versus Cube Test (`th: main`)

Formalizes Theorem `th: main` (`main4.tex:195-197, 790-908`) of `arXiv:2211.09341` unconditionally
under standard Lean axioms:

1. **Theorem `th: main`** (`cube_vs_cube_soundness`, `cube_vs_cube_soundness_indep`): if
   `6 ≤ n`, `1 ≤ d`, `(11 * d)^9 < q`, and `cubeTestPassProb T ≥ ε ≥ 10^7 * d^6 / q`, then there
   exists a global degree-`≤ d` polynomial `g ∈ Cslib.Code.reedMuller F n d` agreeing identically
   with `T` on at least an `ε / 30` fraction of all affine 3-cubes.
2. **Joint non-vacuity** (`cube_vs_cube_soundness_nonvacuous`): instantiates every hypothesis of
   `cube_vs_cube_soundness` simultaneously on a non-constant linear table over a prime field
   `ZMod p` with `p > 11^9`, `n = 6`, `d = 1`, `ε = 1`.

## Main results

- `Papers.arxiv_2211_09341.cube_vs_cube_soundness` (Theorem `th: main`)
- `Papers.arxiv_2211_09341.cube_vs_cube_soundness_indep`
- `Papers.arxiv_2211_09341.cube_vs_cube_soundness_nonvacuous`
-/

public section

namespace Papers.arxiv_2211_09341

open Finset Module

/-! ### Main Soundness Theorem (`th: main`) and Joint Non-Vacuity -/

section MainSoundness

variable {F : Type*} [Field F]

/-- `cubeTestPassProb T ≤ 1` for every table `T`. -/
private lemma cubeTestPassProb_le_one [Fintype F] {n d : ℕ} (T : CubesTable F n d) :
    cubeTestPassProb T ≤ 1 := by
  classical
  rw [cubeTestPassProb_eq]
  by_cases h0 : (#(Finset.univ.filter fun p :
      AffSubspace F (Fin n → F) 3 × AffSubspace F (Fin n → F) 3 ↦
      (affineGrassmannGraph F (Fin n → F) 3 2).Adj p.1 p.2) : ℝ) = 0
  · rw [h0, div_zero]; exact zero_le_one
  · have hpos : (0 : ℝ) < (#(Finset.univ.filter fun p :
        AffSubspace F (Fin n → F) 3 × AffSubspace F (Fin n → F) 3 ↦
        (affineGrassmannGraph F (Fin n → F) 3 2).Adj p.1 p.2) : ℝ) :=
      lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm h0)
    rw [div_le_one hpos]
    exact_mod_cast Finset.card_le_card fun p hp ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp.1

/-- Helper: from `pass_fxsig` and `grassmann_expansion` on `Gr(n - 1, 2)`, the average over
distinct `(x, y)` of `∑_{σ, τ ∈ X} μ_{x,y}(F_{x,σ;y,τ})^2` is at least `ε / 4 - 1 / q`. -/
private lemma avg_pair_sq_ge [Fintype F] [DecidableEq F] {n d : ℕ} (hn : 6 ≤ n) (hd : 1 ≤ d)
    (hq : (11 * d) ^ 9 < Fintype.card F) (T : CubesTable F n d) {ε : ℝ}
    (hε : 10 ^ 7 * (d : ℝ) ^ 6 / (Fintype.card F : ℝ) ≤ ε)
    (hpass : cubeTestPassProb T = ε)
    [∀ (x : Fin n → F) (σ : F), Decidable (IsExcellent T ε x σ)] :
    ε / 4 - 1 / (Fintype.card F : ℝ) ≤
      (∑ x : Fin n → F, ∑ y ∈ Finset.univ.erase x, ∑ σ : F, ∑ τ : F,
        if IsExcellent T ε x σ ∧ IsExcellent T ε y τ then
          (muThroughPair x y (agreeCubesPair T x σ y τ)) ^ 2 else 0) /
        ((Fintype.card F : ℝ) ^ n * ((Fintype.card F ^ n - 1 : ℕ) : ℝ)) := by
  classical
  set q := Fintype.card F
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hqposR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hqn_gt1 : 1 < q ^ n := one_lt_pow₀ (by omega) (by omega)
  have hqn_pos : (0 : ℝ) < (q : ℝ) ^ n := by positivity
  have hqn_sub_pos : (0 : ℝ) < ((q ^ n - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hqn_gt1
  set D2 := q * qNum q 2 * qNum q (n - 3)
  have hD2_pos : 0 < D2 :=
    Nat.mul_pos (Nat.mul_pos (by omega) (qNum_pos (by omega))) (qNum_pos (by omega))
  have hpf := pass_fxsig hn hd hq T hε hpass
  -- Express the good event in terms of `(x, y, C₁, C₂)` via `distDProb_eq_avg_xy`
  let Q : (x y : Fin n → F) → cubesThroughPair F x y → cubesThroughPair F x y → Prop :=
    fun x y C₁ C₂ ↦
      ∃ σ τ : F, IsExcellent T ε x σ ∧ IsExcellent T ε y τ ∧
        C₁ ∈ agreeCubesPair T x σ y τ ∧ C₂ ∈ agreeCubesPair T x σ y τ
  have hmono : ε / 4 ≤ distDProb (fun t : ValidTuple F n ↦
      Q t.x t.y ⟨t.C₁, t.hx₁, t.hy₁⟩ ⟨t.C₂, t.hx₂, t.hy₂⟩) := by
    refine hpf.trans (distDProb_mono fun t ht ↦ ?_)
    obtain ⟨_, hex_x, hex_y, h1x, h2x, h1y, h2y⟩ := ht
    exact ⟨t.sigma T, t.tau T, hex_x, hex_y,
      (mem_agreeCubesPair T t.x (t.sigma T) t.y (t.tau T) _).mpr ⟨h1x, h1y⟩,
      (mem_agreeCubesPair T t.x (t.sigma T) t.y (t.tau T) _).mpr ⟨h2x, h2y⟩⟩
  rw [distDProb_eq_avg_xy (by omega) Q] at hmono
  -- Bound each fixed `(x, y)` with `y ≠ x` using `grassmann_expansion` on `Gr(n - 1, 2)`
  have hxy_le : ∀ (x : Fin n → F) (y : Fin n → F), y ≠ x →
      (#(Finset.univ.filter fun p : cubesThroughPair F x y × cubesThroughPair F x y ↦
          (affineGrassmannGraph F (Fin n → F) 3 2).Adj p.1.1 p.2.1 ∧ Q x y p.1 p.2) : ℝ) /
        ((Fintype.card (cubesThroughPair F x y) : ℝ) * (D2 : ℝ)) ≤
      (∑ σ : F, ∑ τ : F,
        if IsExcellent T ε x σ ∧ IsExcellent T ε y τ then
          (muThroughPair x y (agreeCubesPair T x σ y τ)) ^ 2 else 0) + 1 / (q : ℝ) := by
    intro x y hne
    let L : LinSubspace F (Fin n → F) 1 :=
      ⟨Submodule.span F {y - x}, finrank_span_singleton (sub_ne_zero.mpr hne)⟩
    let e1 : cubesThroughPair F x y ≃ {W : LinSubspace F (Fin n → F) 3 // L.carrier ≤ W.carrier} :=
      { toFun := fun C ↦
          ⟨affThroughEquivLin x 3 ⟨C.1, C.2.1⟩, by
            rw [affThroughEquivLin_carrier, Submodule.span_singleton_le_iff_mem]
            exact AffineSubspace.vsub_mem_direction C.2.2 C.2.1⟩
        invFun := fun W ↦
          let C := (affThroughEquivLin x 3).symm W.1
          ⟨C.1, C.2, by
            have hdir : C.1.carrier.direction = W.1.carrier := by
              rw [← affThroughEquivLin_carrier C]
              exact congrArg LinSubspace.carrier ((affThroughEquivLin x 3).apply_symm_apply W.1)
            rw [← AffineSubspace.mk'_eq C.2, AffineSubspace.mem_mk', vsub_eq_sub, hdir]
            exact W.2 (Submodule.subset_span (Set.mem_singleton _))⟩
        left_inv := fun C ↦ Subtype.ext <|
          congrArg (fun D : cubesThrough F x ↦ D.1)
            ((affThroughEquivLin x 3).symm_apply_apply ⟨C.1, C.2.1⟩)
        right_inv := fun W ↦ Subtype.ext <| (affThroughEquivLin x 3).apply_symm_apply W.1 }
    let eQ := e1.trans (linAboveEquivQuot (by omega : 1 ≤ 3) L)
    have hadj_iff : ∀ C₁ C₂ : cubesThroughPair F x y,
        (affineGrassmannGraph F (Fin n → F) 3 2).Adj C₁.1 C₂.1 ↔
          (grassmannGraph F ((Fin n → F) ⧸ L.carrier) 2 1).Adj (eQ C₁) (eQ C₂) := fun C₁ C₂ ↦ by
      rw [show (affineGrassmannGraph F (Fin n → F) 3 2).Adj C₁.1 C₂.1 ↔
            (grassmannGraph F (Fin n → F) 3 2).Adj (e1 C₁).1 (e1 C₂).1 from
            affineGrassmannGraph_through_adj_iff ⟨C₁.1, C₁.2.1⟩ ⟨C₂.1, C₂.2.1⟩]
      exact grassmannGraph_above_adj_iff (by omega : 1 ≤ 3) (by omega : 1 ≤ 2) L (e1 C₁) (e1 C₂)
    have hdimQ : Module.finrank F ((Fin n → F) ⧸ L.carrier) = n - 1 := by
      have h1 := Submodule.finrank_quotient_add_finrank L.carrier
      rw [L.finrank_eq, Module.finrank_fin_fun] at h1; omega
    have hreg : ∀ W : LinSubspace F ((Fin n → F) ⧸ L.carrier) 2,
        (Finset.univ.filter fun W' ↦
          (grassmannGraph F ((Fin n → F) ⧸ L.carrier) 2 1).Adj W W').card = D2 := fun W ↦ by
      have hd := grassmannGraph_pred_degree (F := F) (V := (Fin n → F) ⧸ L.carrier) (k := 2)
        (by omega) (by rw [hdimQ]; omega) W
      rw [hdimQ, show n - 1 - 2 = n - 3 by omega] at hd
      exact hd
    have hNC2_pos : (0 : ℝ) < (Fintype.card (cubesThroughPair F x y) : ℝ) := by
      rw [card_cubesThroughPair_eq (by omega) hne]
      exact_mod_cast card_linSubspace_pos (by rw [Module.finrank_fin_fun]; omega)
    -- Cover good edges by union over `(σ, τ)`
    have hcover : (#(Finset.univ.filter fun p : cubesThroughPair F x y × cubesThroughPair F x y ↦
          (affineGrassmannGraph F (Fin n → F) 3 2).Adj p.1.1 p.2.1 ∧ Q x y p.1 p.2) : ℝ) ≤
        ∑ σ : F, ∑ τ : F,
          if IsExcellent T ε x σ ∧ IsExcellent T ε y τ then
            (#(((agreeCubesPair T x σ y τ).image eQ ×ˢ (agreeCubesPair T x σ y τ).image eQ).filter
              fun p ↦ (grassmannGraph F ((Fin n → F) ⧸ L.carrier) 2 1).Adj p.1 p.2) : ℝ)
          else 0 := by
      have hnat : #(Finset.univ.filter fun p : cubesThroughPair F x y × cubesThroughPair F x y ↦
            (affineGrassmannGraph F (Fin n → F) 3 2).Adj p.1.1 p.2.1 ∧ Q x y p.1 p.2) ≤
          ∑ σ : F, ∑ τ : F,
            if IsExcellent T ε x σ ∧ IsExcellent T ε y τ then
              #(((agreeCubesPair T x σ y τ).image eQ ×ˢ (agreeCubesPair T x σ y τ).image eQ).filter
                fun p ↦ (grassmannGraph F ((Fin n → F) ⧸ L.carrier) 2 1).Adj p.1 p.2)
            else 0 := by
        have hsub : (Finset.univ.filter fun p : cubesThroughPair F x y × cubesThroughPair F x y ↦
              (affineGrassmannGraph F (Fin n → F) 3 2).Adj p.1.1 p.2.1 ∧ Q x y p.1 p.2) ⊆
            (Finset.univ : Finset (F × F)).biUnion fun st ↦
              if IsExcellent T ε x st.1 ∧ IsExcellent T ε y st.2 then
                (agreeCubesPair T x st.1 y st.2 ×ˢ agreeCubesPair T x st.1 y st.2).filter fun p ↦
                  (affineGrassmannGraph F (Fin n → F) 3 2).Adj p.1.1 p.2.1
              else ∅ := by
          intro p hp
          obtain ⟨hadj, σ, τ, hx, hy, h1, h2⟩ := (Finset.mem_filter.mp hp).2
          refine Finset.mem_biUnion.mpr ⟨(σ, τ), Finset.mem_univ _, ?_⟩
          simp only [hx, hy, and_self, ↓reduceIte, Finset.mem_filter, Finset.mem_product]
          exact ⟨⟨h1, h2⟩, hadj⟩
        calc
          _ ≤ ((Finset.univ : Finset (F × F)).biUnion fun st ↦
                if IsExcellent T ε x st.1 ∧ IsExcellent T ε y st.2 then
                  (agreeCubesPair T x st.1 y st.2 ×ˢ agreeCubesPair T x st.1 y st.2).filter fun p ↦
                    (affineGrassmannGraph F (Fin n → F) 3 2).Adj p.1.1 p.2.1
                else ∅).card := Finset.card_le_card hsub
          _ ≤ ∑ st : F × F, (if IsExcellent T ε x st.1 ∧ IsExcellent T ε y st.2 then
                (agreeCubesPair T x st.1 y st.2 ×ˢ agreeCubesPair T x st.1 y st.2).filter fun p ↦
                  (affineGrassmannGraph F (Fin n → F) 3 2).Adj p.1.1 p.2.1
              else ∅).card := Finset.card_biUnion_le
          _ = ∑ σ : F, ∑ τ : F,
                if IsExcellent T ε x σ ∧ IsExcellent T ε y τ then
                  #(((agreeCubesPair T x σ y τ).image eQ ×ˢ
                      (agreeCubesPair T x σ y τ).image eQ).filter
                    fun p ↦ (grassmannGraph F ((Fin n → F) ⧸ L.carrier) 2 1).Adj p.1 p.2)
                else 0 := by
                rw [Fintype.sum_prod_type]
                refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun τ _ ↦ ?_
                split_ifs
                · refine Finset.card_bij (fun p _ ↦ (eQ p.1, eQ p.2))
                    (fun p hp ↦ by
                      obtain ⟨hmem, hadj⟩ := Finset.mem_filter.mp hp
                      obtain ⟨h1, h2⟩ := Finset.mem_product.mp hmem
                      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
                        ⟨Finset.mem_image_of_mem eQ h1, Finset.mem_image_of_mem eQ h2⟩,
                        (hadj_iff p.1 p.2).mp hadj⟩)
                    (fun _ _ _ _ h ↦ Prod.ext (eQ.injective (congrArg Prod.fst h))
                      (eQ.injective (congrArg Prod.snd h)))
                    (fun p hp ↦ by
                      obtain ⟨hmem, hadj⟩ := Finset.mem_filter.mp hp
                      obtain ⟨h1, h2⟩ := Finset.mem_product.mp hmem
                      obtain ⟨C₁, hC₁, hC₁eq⟩ := Finset.mem_image.mp h1
                      obtain ⟨C₂, hC₂, hC₂eq⟩ := Finset.mem_image.mp h2
                      exact ⟨(C₁, C₂), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hC₁, hC₂⟩,
                        (hadj_iff C₁ C₂).mpr (by rwa [hC₁eq, hC₂eq])⟩, Prod.ext hC₁eq hC₂eq⟩)
                · simp
      have hcast : ((#(Finset.univ.filter fun p : cubesThroughPair F x y × cubesThroughPair F x y ↦
            (affineGrassmannGraph F (Fin n → F) 3 2).Adj p.1.1 p.2.1 ∧ Q x y p.1 p.2) : ℕ) : ℝ) ≤
          ((∑ σ : F, ∑ τ : F,
            if IsExcellent T ε x σ ∧ IsExcellent T ε y τ then
              #(((agreeCubesPair T x σ y τ).image eQ ×ˢ (agreeCubesPair T x σ y τ).image eQ).filter
                fun p ↦ (grassmannGraph F ((Fin n → F) ⧸ L.carrier) 2 1).Adj p.1 p.2)
            else 0 : ℕ) : ℝ) := by exact_mod_cast hnat
      simpa [Nat.cast_sum, apply_ite Nat.cast] using hcast
    -- Apply `grassmann_expansion` on each `(σ, τ)`
    have hterm : ∀ σ τ : F,
        (if IsExcellent T ε x σ ∧ IsExcellent T ε y τ then
          (#(((agreeCubesPair T x σ y τ).image eQ ×ˢ (agreeCubesPair T x σ y τ).image eQ).filter
            fun p ↦ (grassmannGraph F ((Fin n → F) ⧸ L.carrier) 2 1).Adj p.1 p.2) : ℝ)
        else 0) / ((Fintype.card (cubesThroughPair F x y) : ℝ) * (D2 : ℝ)) ≤
        (if IsExcellent T ε x σ ∧ IsExcellent T ε y τ then
          (muThroughPair x y (agreeCubesPair T x σ y τ)) ^ 2 else 0) +
        muThroughPair x y (agreeCubesPair T x σ y τ) / (q : ℝ) := fun σ τ ↦ by
      have hμ_nn : 0 ≤ muThroughPair x y (agreeCubesPair T x σ y τ) := by
        rw [muThroughPair_eq]; positivity
      by_cases hex : IsExcellent T ε x σ ∧ IsExcellent T ε y τ
      · simp only [eq_true hex, ↓reduceIte]
        set Fst := agreeCubesPair T x σ y τ
        set A := Fst.image eQ
        by_cases hA : A.Nonempty
        · have hAcard : A.card = Fst.card := Finset.card_image_of_injective Fst eQ.injective
          have h1sub := one_sub_edgeExpansion_eq hreg hD2_pos hA
          have hexp := (grassmann_expansion (F := F) (V := (Fin n → F) ⧸ L.carrier) (k := 2)
            (by omega) (by rw [hdimQ]; omega) A hA).2
          rw [hdimQ, show n - 1 - 2 = n - 3 by omega] at hexp
          have hμA : (A.card : ℝ) / (Fintype.card (LinSubspace F ((Fin n → F) ⧸ L.carrier) 2) : ℝ) =
              muThroughPair x y Fst := by rw [hAcard, muThroughPair_eq, Fintype.card_congr eQ]
          have hrew : (#((A ×ˢ A).filter fun p ↦
                (grassmannGraph F ((Fin n → F) ⧸ L.carrier) 2 1).Adj p.1 p.2) : ℝ) /
              ((Fintype.card (cubesThroughPair F x y) : ℝ) * (D2 : ℝ)) =
              muThroughPair x y Fst *
                (1 - edgeExpansion (grassmannGraph F ((Fin n → F) ⧸ L.carrier) 2 1) D2 A) := by
            have hAposR : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hA
            rw [h1sub, muThroughPair_eq, ← hAcard]; field_simp
          rw [hrew]
          have hle : 1 - edgeExpansion (grassmannGraph F ((Fin n → F) ⧸ L.carrier) 2 1) D2 A ≤
              muThroughPair x y Fst + 1 / (q : ℝ) := by rw [← hμA]; convert hexp using 2
          have hmul := mul_le_mul_of_nonneg_left hle hμ_nn
          have hring : muThroughPair x y Fst * (muThroughPair x y Fst + 1 / (q : ℝ)) =
              (muThroughPair x y Fst) ^ 2 + muThroughPair x y Fst / (q : ℝ) := by ring
          linarith only [hmul, hring]
        · rw [Finset.not_nonempty_iff_eq_empty.mp hA]
          simp only [Finset.empty_product, Finset.filter_empty, Finset.card_empty, Nat.cast_zero,
            zero_div]
          positivity
      · simp only [eq_false hex, ↓reduceIte, zero_div, zero_add]; positivity
    have hsum_μ : ∑ σ : F, ∑ τ : F, muThroughPair x y (agreeCubesPair T x σ y τ) ≤ 1 := by
      simp_rw [muThroughPair_eq, ← Finset.sum_div]
      rw [div_le_one hNC2_pos]
      have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (F × F)) : Set (F × F))
          (fun st : F × F ↦ agreeCubesPair T x st.1 y st.2) := by
        intro st₁ _ st₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro C h1 h2
        have h1' := (mem_agreeCubesPair T x st₁.1 y st₁.2 C).mp h1
        have h2' := (mem_agreeCubesPair T x st₂.1 y st₂.2 C).mp h2
        have hσ : st₁.1 = st₂.1 :=
          ((mem_cubesWithVal T x st₁.1 _).mp (agreeCubes_subset T x st₁.1 h1'.1)).symm.trans
            ((mem_cubesWithVal T x st₂.1 _).mp (agreeCubes_subset T x st₂.1 h2'.1))
        have hτ : st₁.2 = st₂.2 :=
          ((mem_cubesWithVal T y st₁.2 _).mp (agreeCubes_subset T y st₁.2 h1'.2)).symm.trans
            ((mem_cubesWithVal T y st₂.2 _).mp (agreeCubes_subset T y st₂.2 h2'.2))
        exact hne (Prod.ext hσ hτ)
      have hnat : ∑ σ : F, ∑ τ : F, (agreeCubesPair T x σ y τ).card ≤
          Fintype.card (cubesThroughPair F x y) := by
        rw [← Fintype.sum_prod_type (f := fun st : F × F ↦ (agreeCubesPair T x st.1 y st.2).card),
          ← Finset.card_biUnion hdisj]
        exact Finset.card_le_univ _
      exact_mod_cast hnat
    calc
      _ ≤ (∑ σ : F, ∑ τ : F,
            if IsExcellent T ε x σ ∧ IsExcellent T ε y τ then
              (#(((agreeCubesPair T x σ y τ).image eQ ×ˢ (agreeCubesPair T x σ y τ).image eQ).filter
                fun p ↦ (grassmannGraph F ((Fin n → F) ⧸ L.carrier) 2 1).Adj p.1 p.2) : ℝ)
            else 0) / ((Fintype.card (cubesThroughPair F x y) : ℝ) * (D2 : ℝ)) :=
          div_le_div_of_nonneg_right hcover (by positivity)
      _ = ∑ σ : F, ∑ τ : F,
            (if IsExcellent T ε x σ ∧ IsExcellent T ε y τ then
              (#(((agreeCubesPair T x σ y τ).image eQ ×ˢ (agreeCubesPair T x σ y τ).image eQ).filter
                fun p ↦ (grassmannGraph F ((Fin n → F) ⧸ L.carrier) 2 1).Adj p.1 p.2) : ℝ)
            else 0) / ((Fintype.card (cubesThroughPair F x y) : ℝ) * (D2 : ℝ)) := by
          simp_rw [Finset.sum_div]
      _ ≤ ∑ σ : F, ∑ τ : F,
            ((if IsExcellent T ε x σ ∧ IsExcellent T ε y τ then
                (muThroughPair x y (agreeCubesPair T x σ y τ)) ^ 2 else 0) +
              muThroughPair x y (agreeCubesPair T x σ y τ) / (q : ℝ)) :=
          Finset.sum_le_sum fun σ _ ↦ Finset.sum_le_sum fun τ _ ↦ hterm σ τ
      _ = (∑ σ : F, ∑ τ : F,
            if IsExcellent T ε x σ ∧ IsExcellent T ε y τ then
              (muThroughPair x y (agreeCubesPair T x σ y τ)) ^ 2 else 0) +
          (∑ σ : F, ∑ τ : F, muThroughPair x y (agreeCubesPair T x σ y τ)) / (q : ℝ) := by
          simp_rw [Finset.sum_add_distrib, ← Finset.sum_div]
      _ ≤ _ := add_le_add le_rfl (div_le_div_of_nonneg_right hsum_μ (le_of_lt hqposR))
  have hsum_le : (∑ x : Fin n → F, ∑ y ∈ Finset.univ.erase x,
        (#(Finset.univ.filter fun p : cubesThroughPair F x y × cubesThroughPair F x y ↦
            (affineGrassmannGraph F (Fin n → F) 3 2).Adj p.1.1 p.2.1 ∧ Q x y p.1 p.2) : ℝ) /
          ((Fintype.card (cubesThroughPair F x y) : ℝ) * (D2 : ℝ))) /
        ((q : ℝ) ^ n * ((q ^ n - 1 : ℕ) : ℝ)) ≤
      (∑ x : Fin n → F, ∑ y ∈ Finset.univ.erase x, ∑ σ : F, ∑ τ : F,
        if IsExcellent T ε x σ ∧ IsExcellent T ε y τ then
          (muThroughPair x y (agreeCubesPair T x σ y τ)) ^ 2 else 0) /
        ((q : ℝ) ^ n * ((q ^ n - 1 : ℕ) : ℝ)) + 1 / (q : ℝ) := by
    calc
      _ ≤ (∑ x : Fin n → F, ∑ y ∈ Finset.univ.erase x,
            ((∑ σ : F, ∑ τ : F,
              if IsExcellent T ε x σ ∧ IsExcellent T ε y τ then
                (muThroughPair x y (agreeCubesPair T x σ y τ)) ^ 2 else 0) + 1 / (q : ℝ))) /
            ((q : ℝ) ^ n * ((q ^ n - 1 : ℕ) : ℝ)) :=
          div_le_div_of_nonneg_right
            (Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y hy ↦
              hxy_le x y (Finset.mem_erase.mp hy).1)
            (by positivity)
      _ = (∑ x : Fin n → F, ∑ y ∈ Finset.univ.erase x, ∑ σ : F, ∑ τ : F,
            if IsExcellent T ε x σ ∧ IsExcellent T ε y τ then
              (muThroughPair x y (agreeCubesPair T x σ y τ)) ^ 2 else 0) /
            ((q : ℝ) ^ n * ((q ^ n - 1 : ℕ) : ℝ)) + 1 / (q : ℝ) := by
          simp_rw [Finset.sum_add_distrib, Finset.sum_const,
            Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
            Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, add_div]
          congr 1
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_pow, ← mul_assoc, mul_div_cancel_left₀ _ (by positivity)]
  linarith only [hmono, hsum_le]

/-- Private predicate for an even, heavy, mutually-excellent pair `(x, σ), (y, τ)`. -/
private def IsGoodPair [Fintype F] {n d : ℕ} (T : CubesTable F n d) (ε : ℝ)
    (x y : Fin n → F) (σ τ : F) : Prop :=
  IsExcellent T ε x σ ∧ IsExcellent T ε y τ ∧
    ¬ isUneven T x σ y τ ∧ ¬ isUneven T y τ x σ ∧
    ε / 10 ≤ muThroughPair x y (agreeCubesPair T x σ y τ)

/-- Step 1 helper for `cube_vs_cube_soundness_eq`: good pairs contribute at least `ε / 10` to the
average squared pair-density over distinct `(x, y)`. -/
private lemma soundness_good_avg [Fintype F] [DecidableEq F] {n d : ℕ} (hn : 6 ≤ n) (hd : 1 ≤ d)
    (hq : (11 * d) ^ 9 < Fintype.card F) (T : CubesTable F n d) {ε : ℝ}
    (hε : 10 ^ 7 * (d : ℝ) ^ 6 / (Fintype.card F : ℝ) ≤ ε)
    (hpass : cubeTestPassProb T = ε)
    [∀ (x y : Fin n → F) (σ τ : F), Decidable (IsGoodPair T ε x y σ τ)] :
    ε / 10 ≤
      (∑ x : Fin n → F, ∑ y ∈ Finset.univ.erase x, ∑ σ : F, ∑ τ : F,
        if IsGoodPair T ε x y σ τ then (muThroughPair x y (agreeCubesPair T x σ y τ)) ^ 2 else 0) /
        ((Fintype.card F : ℝ) ^ n * ((Fintype.card F ^ n - 1 : ℕ) : ℝ)) := by
  classical
  set q := Fintype.card F
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hqposR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hqn_gt1 : 1 < q ^ n := one_lt_pow₀ (by omega) (by omega)
  have hqn_pos : (0 : ℝ) < (q : ℝ) ^ n := by positivity
  have hqn_sub_pos : (0 : ℝ) < ((q ^ n - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hqn_gt1
  have hε1 : ε ≤ 1 := hpass ▸ cubeTestPassProb_le_one T
  have hεpos : 0 < ε := lt_of_lt_of_le (by positivity) hε
  have hbase : ε / 4 - 1 / (q : ℝ) ≤
      (∑ x : Fin n → F, ∑ y ∈ Finset.univ.erase x, ∑ σ : F, ∑ τ : F,
        if IsExcellent T ε x σ ∧ IsExcellent T ε y τ then
          (muThroughPair x y (agreeCubesPair T x σ y τ)) ^ 2 else 0) /
        ((q : ℝ) ^ n * ((q ^ n - 1 : ℕ) : ℝ)) := by
    convert avg_pair_sq_ge hn hd hq T hε hpass
  have huneven : (∑ x : Fin n → F, ∑ y ∈ Finset.univ.erase x, ∑ σ : F, ∑ τ : F,
        if IsExcellent T ε x σ ∧ IsExcellent T ε y τ ∧
            (isUneven T x σ y τ ∨ isUneven T y τ x σ) then
          (muThroughPair x y (agreeCubesPair T x σ y τ)) ^ 2 else 0) /
        ((q : ℝ) ^ n * ((q ^ n - 1 : ℕ) : ℝ)) ≤
      400 * Real.log (5 / ε) / (q : ℝ) ^ 2 := by
    convert uneven_F hn hd hq T hε hε1
  have hsmall : (∑ x : Fin n → F, ∑ y ∈ Finset.univ.erase x, ∑ σ : F, ∑ τ : F,
        if muThroughPair x y (agreeCubesPair T x σ y τ) < ε / 10 then
          (muThroughPair x y (agreeCubesPair T x σ y τ)) ^ 2 else 0) /
        ((q : ℝ) ^ n * ((q ^ n - 1 : ℕ) : ℝ)) ≤ ε / 10 := by
    have hxy : ∀ (x : Fin n → F), ∀ y ∈ Finset.univ.erase x,
        (∑ σ : F, ∑ τ : F,
          if muThroughPair x y (agreeCubesPair T x σ y τ) < ε / 10 then
            (muThroughPair x y (agreeCubesPair T x σ y τ)) ^ 2 else 0) ≤ ε / 10 := by
      intro x y hy
      have hne : y ≠ x := (Finset.mem_erase.mp hy).1
      have hNC2_pos : (0 : ℝ) < (Fintype.card (cubesThroughPair F x y) : ℝ) := by
        rw [card_cubesThroughPair_eq (by omega) hne]
        exact_mod_cast card_linSubspace_pos (by rw [Module.finrank_fin_fun]; omega)
      have hsum_μ : ∑ σ : F, ∑ τ : F, muThroughPair x y (agreeCubesPair T x σ y τ) ≤ 1 := by
        simp_rw [muThroughPair_eq, ← Finset.sum_div]
        rw [div_le_one hNC2_pos]
        have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (F × F)) : Set (F × F))
            (fun st : F × F ↦ agreeCubesPair T x st.1 y st.2) := by
          intro st₁ _ st₂ _ hne'
          rw [Function.onFun, Finset.disjoint_left]
          intro C h1 h2
          have h1' := (mem_agreeCubesPair T x st₁.1 y st₁.2 C).mp h1
          have h2' := (mem_agreeCubesPair T x st₂.1 y st₂.2 C).mp h2
          exact hne' (Prod.ext
            (((mem_cubesWithVal T x st₁.1 _).mp (agreeCubes_subset T x st₁.1 h1'.1)).symm.trans
              ((mem_cubesWithVal T x st₂.1 _).mp (agreeCubes_subset T x st₂.1 h2'.1)))
            (((mem_cubesWithVal T y st₁.2 _).mp (agreeCubes_subset T y st₁.2 h1'.2)).symm.trans
              ((mem_cubesWithVal T y st₂.2 _).mp (agreeCubes_subset T y st₂.2 h2'.2))))
        have hnat : ∑ σ : F, ∑ τ : F, (agreeCubesPair T x σ y τ).card ≤
            Fintype.card (cubesThroughPair F x y) := by
          rw [← Fintype.sum_prod_type (f := fun st : F × F ↦ (agreeCubesPair T x st.1 y st.2).card),
            ← Finset.card_biUnion hdisj]
          exact Finset.card_le_univ _
        exact_mod_cast hnat
      calc
        _ ≤ ∑ σ : F, ∑ τ : F, (ε / 10) * muThroughPair x y (agreeCubesPair T x σ y τ) := by
              refine Finset.sum_le_sum fun σ _ ↦ Finset.sum_le_sum fun τ _ ↦ ?_
              have hnn : 0 ≤ muThroughPair x y (agreeCubesPair T x σ y τ) := by
                rw [muThroughPair_eq]; positivity
              split_ifs with hlt
              · nlinarith only [hnn, hlt]
              · positivity
        _ = (ε / 10) * ∑ σ : F, ∑ τ : F, muThroughPair x y (agreeCubesPair T x σ y τ) := by
              simp_rw [← Finset.mul_sum]
        _ ≤ (ε / 10) * 1 := mul_le_mul_of_nonneg_left hsum_μ (by positivity)
        _ = ε / 10 := mul_one _
    calc
      _ ≤ (∑ _x : Fin n → F, ∑ _y ∈ Finset.univ.erase _x, (ε / 10)) /
            ((q : ℝ) ^ n * ((q ^ n - 1 : ℕ) : ℝ)) :=
          div_le_div_of_nonneg_right
            (Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y hy ↦ hxy x y hy) (by positivity)
      _ = ε / 10 := by
          simp_rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
            Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_pow, ← mul_assoc, mul_div_cancel_left₀ _ (by positivity)]
  have hsplit : (∑ x : Fin n → F, ∑ y ∈ Finset.univ.erase x, ∑ σ : F, ∑ τ : F,
        if IsExcellent T ε x σ ∧ IsExcellent T ε y τ then
          (muThroughPair x y (agreeCubesPair T x σ y τ)) ^ 2 else 0) ≤
      (∑ x : Fin n → F, ∑ y ∈ Finset.univ.erase x, ∑ σ : F, ∑ τ : F,
        if IsGoodPair T ε x y σ τ then (muThroughPair x y (agreeCubesPair T x σ y τ)) ^ 2 else 0) +
      (∑ x : Fin n → F, ∑ y ∈ Finset.univ.erase x, ∑ σ : F, ∑ τ : F,
        if IsExcellent T ε x σ ∧ IsExcellent T ε y τ ∧
            (isUneven T x σ y τ ∨ isUneven T y τ x σ) then
          (muThroughPair x y (agreeCubesPair T x σ y τ)) ^ 2 else 0) +
      (∑ x : Fin n → F, ∑ y ∈ Finset.univ.erase x, ∑ σ : F, ∑ τ : F,
        if muThroughPair x y (agreeCubesPair T x σ y τ) < ε / 10 then
          (muThroughPair x y (agreeCubesPair T x σ y τ)) ^ 2 else 0) := by
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦
      Finset.sum_le_sum fun σ _ ↦ Finset.sum_le_sum fun τ _ ↦ ?_
    have hsq : 0 ≤ (muThroughPair x y (agreeCubesPair T x σ y τ)) ^ 2 := sq_nonneg _
    by_cases h0 : IsExcellent T ε x σ ∧ IsExcellent T ε y τ
    · simp only [eq_true h0, ↓reduceIte]
      by_cases h1 : IsGoodPair T ε x y σ τ
      · simp only [eq_true h1, ↓reduceIte]; split_ifs <;> linarith only [hsq]
      · simp only [eq_false h1, ↓reduceIte, zero_add]
        by_cases h2 : IsExcellent T ε x σ ∧ IsExcellent T ε y τ ∧
            (isUneven T x σ y τ ∨ isUneven T y τ x σ)
        · simp only [eq_true h2, ↓reduceIte]; split_ifs <;> linarith only [hsq]
        · simp only [eq_false h2, ↓reduceIte, zero_add]
          have h3 : muThroughPair x y (agreeCubesPair T x σ y τ) < ε / 10 := by
            by_contra hge; push Not at hge
            exact h1 ⟨h0.1, h0.2, fun hu ↦ h2 ⟨h0.1, h0.2, Or.inl hu⟩,
              fun hu ↦ h2 ⟨h0.1, h0.2, Or.inr hu⟩, hge⟩
          simp only [eq_true h3, ↓reduceIte]; exact le_rfl
    · simp only [eq_false h0, ↓reduceIte]; split_ifs <;> linarith only [hsq]
  have htail1 : 1 / (q : ℝ) ≤ ε / 100 := by
    have hd6 : (1 : ℝ) ≤ (d : ℝ) ^ 6 := one_le_pow₀ hdR
    have hnum : 1 / (q : ℝ) ≤ 10 ^ 5 * (d : ℝ) ^ 6 / (q : ℝ) :=
      div_le_div_of_nonneg_right (by linarith only [hd6]) (le_of_lt hqposR)
    have h100 : 10 ^ 5 * (d : ℝ) ^ 6 / (q : ℝ) = (10 ^ 7 * (d : ℝ) ^ 6 / (q : ℝ)) / 100 := by ring
    linarith only [hnum, h100, hε]
  have htail2 : 400 * Real.log (5 / ε) / (q : ℝ) ^ 2 ≤ ε / 100 := by
    have hlog_le : Real.log (5 / ε) ≤ 5 / ε := by
      linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 5 / ε)]
    have h1 : 400 * Real.log (5 / ε) / (q : ℝ) ^ 2 ≤ 2000 / (ε * (q : ℝ) ^ 2) := by
      calc
        400 * Real.log (5 / ε) / (q : ℝ) ^ 2
            ≤ 400 * (5 / ε) / (q : ℝ) ^ 2 :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_le (by norm_num))
                (sq_nonneg _)
        _ = 2000 / (ε * (q : ℝ) ^ 2) := by ring
    have h2 : 2000 / (ε * (q : ℝ) ^ 2) ≤ ε / 100 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have hεq : (10 ^ 7 : ℝ) ≤ ε * (q : ℝ) := by
        have hd6 : (1 : ℝ) ≤ (d : ℝ) ^ 6 := one_le_pow₀ hdR
        have h1' := (div_le_iff₀ hqposR).mp hε
        nlinarith only [hd6, h1']
      have hεq_sq : (10 ^ 14 : ℝ) ≤ (ε * (q : ℝ)) ^ 2 := by nlinarith only [hεq]
      nlinarith only [hεq_sq, show (ε * (q : ℝ)) ^ 2 = ε * (ε * (q : ℝ) ^ 2) by ring]
    exact h1.trans h2
  have hdiv := div_le_div_of_nonneg_right hsplit (by positivity : (0 : ℝ) ≤
    (q : ℝ) ^ n * ((q ^ n - 1 : ℕ) : ℝ))
  rw [add_div, add_div] at hdiv
  have hres : ε / 10 ≤
      (∑ x : Fin n → F, ∑ y ∈ Finset.univ.erase x, ∑ σ : F, ∑ τ : F,
        if IsGoodPair T ε x y σ τ then (muThroughPair x y (agreeCubesPair T x σ y τ)) ^ 2 else 0) /
        ((q : ℝ) ^ n * ((q ^ n - 1 : ℕ) : ℝ)) := by
    linarith only [hbase, huneven, hsmall, htail1, htail2, hdiv, hεpos]
  convert hres

/-- Core exact-`ε` soundness theorem: if `cubeTestPassProb T = ε ≥ 10^7 * d^6 / q`, then there
exists `g ∈ Cslib.Code.reedMuller F n d` with `ε / 30 ≤ cubeAgreementFrac T g`. -/
private lemma cube_vs_cube_soundness_eq [Fintype F] {n d : ℕ} (hn : 6 ≤ n) (hd : 1 ≤ d)
    (hq : (11 * d) ^ 9 < Fintype.card F) (T : CubesTable F n d) {ε : ℝ}
    (hε : 10 ^ 7 * (d : ℝ) ^ 6 / (Fintype.card F : ℝ) ≤ ε)
    (hpass : cubeTestPassProb T = ε) :
    ∃ g ∈ Cslib.Code.reedMuller F n d, ε / 30 ≤ cubeAgreementFrac T g := by
  classical
  set q := Fintype.card F
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hqposR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hqn_gt1 : 1 < q ^ n := one_lt_pow₀ (by omega) (by omega)
  have hqn_pos : (0 : ℝ) < (q : ℝ) ^ n := by positivity
  have hqn_sub_pos : (0 : ℝ) < ((q ^ n - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hqn_gt1
  have hε1 : ε ≤ 1 := hpass ▸ cubeTestPassProb_le_one T
  have hεpos : 0 < ε := lt_of_lt_of_le (by positivity) hε
  let GoodPair : (Fin n → F) → (Fin n → F) → F → F → Prop := IsGoodPair T ε
  have hgood_avg : ε / 10 ≤
      (∑ x : Fin n → F, ∑ y ∈ Finset.univ.erase x, ∑ σ : F, ∑ τ : F,
        if GoodPair x y σ τ then (muThroughPair x y (agreeCubesPair T x σ y τ)) ^ 2 else 0) /
        ((q : ℝ) ^ n * ((q ^ n - 1 : ℕ) : ℝ)) := by
    convert soundness_good_avg hn hd hq T hε hpass
  -- Step 2: Pigeonhole over `x : Fin n → F`
  have hex_x : ∃ x : Fin n → F, ε / 10 ≤
      (∑ y ∈ Finset.univ.erase x, ∑ σ : F, ∑ τ : F,
        if GoodPair x y σ τ then (muThroughPair x y (agreeCubesPair T x σ y τ)) ^ 2 else 0) /
        ((q ^ n - 1 : ℕ) : ℝ) := by
    by_contra hall
    push Not at hall
    have hlt : (∑ x : Fin n → F,
          (∑ y ∈ Finset.univ.erase x, ∑ σ : F, ∑ τ : F,
            if GoodPair x y σ τ then (muThroughPair x y (agreeCubesPair T x σ y τ)) ^ 2 else 0) /
            ((q ^ n - 1 : ℕ) : ℝ)) / (q : ℝ) ^ n < ε / 10 := by
      rw [div_lt_iff₀ hqn_pos]
      calc
        _ < ∑ _x : Fin n → F, (ε / 10) :=
            Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun x _ ↦ hall x
        _ = ε / 10 * (q : ℝ) ^ n := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
              nsmul_eq_mul, Nat.cast_pow, mul_comm]
    rw [mul_comm ((q : ℝ) ^ n), ← div_div, Finset.sum_div] at hgood_avg
    linarith
  obtain ⟨x, hx_avg⟩ := hex_x
  -- Step 3: Pigeonhole over excellent `σ` at `x` (there are at most `5 / ε` of them!)
  set ExX := Finset.univ.filter fun σ : F ↦ IsExcellent T ε x σ
  have hExX_card : (ExX.card : ℝ) * (ε / 5) ≤ 1 := by
    have hsum_μ : ∑ σ : F, muThrough x (cubesWithVal T x σ) = 1 := by
      simp_rw [muThrough_eq, ← Finset.sum_div]
      have hNCpos : (0 : ℝ) < (Fintype.card (cubesThrough F x) : ℝ) := by
        rw [card_cubesThrough]
        exact_mod_cast card_linSubspace_pos (F := F) (V := Fin n → F) (k := 3)
          (by rw [Module.finrank_fin_fun]; omega)
      rw [div_eq_one_iff_eq (ne_of_gt hNCpos)]
      have hpart : ∑ σ : F, (cubesWithVal T x σ).card = Fintype.card (cubesThrough F x) := by
        rw [← Finset.card_biUnion]
        · rw [show (Finset.univ.biUnion fun σ : F ↦ cubesWithVal T x σ) = Finset.univ from by
            ext C; simp [mem_cubesWithVal], Finset.card_univ]
        · intro σ₁ _ σ₂ _ hne
          rw [Function.onFun, Finset.disjoint_left]
          intro C h1 h2
          exact hne (((mem_cubesWithVal T x σ₁ C).mp h1).symm.trans
            ((mem_cubesWithVal T x σ₂ C).mp h2))
      exact_mod_cast hpart
    calc
      (ExX.card : ℝ) * (ε / 5) = ∑ _σ ∈ ExX, (ε / 5) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ σ ∈ ExX, muThrough x (cubesWithVal T x σ) :=
            Finset.sum_le_sum fun σ hσ ↦
              ((isExcellent_iff T ε x σ).mp (Finset.mem_filter.mp hσ).2).1
      _ ≤ ∑ σ : F, muThrough x (cubesWithVal T x σ) :=
            Finset.sum_le_univ_sum_of_nonneg fun σ ↦ by rw [muThrough_eq]; positivity
      _ = 1 := hsum_μ
  have hExX_sum : ε / 10 ≤ ∑ σ ∈ ExX,
      (∑ y ∈ Finset.univ.erase x, ∑ τ : F,
        if GoodPair x y σ τ then (muThroughPair x y (agreeCubesPair T x σ y τ)) ^ 2 else 0) /
        ((q ^ n - 1 : ℕ) : ℝ) := by
    rw [← Finset.sum_div]
    refine hx_avg.trans_eq (congrArg (· / ((q ^ n - 1 : ℕ) : ℝ)) ?_)
    rw [Finset.sum_comm]
    refine (Finset.sum_subset (Finset.subset_univ ExX) fun σ _ hnot ↦ ?_).symm
    refine Finset.sum_eq_zero fun y _ ↦ Finset.sum_eq_zero fun τ _ ↦ ?_
    have hnotEx : ¬ IsExcellent T ε x σ := fun h ↦
      hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    simp only [GoodPair, IsGoodPair, eq_false hnotEx, false_and, ↓reduceIte]
  have hExX_ne : ExX.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hExX_sum
    linarith
  have hex_σ : ∃ σ ∈ ExX, ε ^ 2 / 50 ≤
      (∑ y ∈ Finset.univ.erase x, ∑ τ : F,
        if GoodPair x y σ τ then (muThroughPair x y (agreeCubesPair T x σ y τ)) ^ 2 else 0) /
        ((q ^ n - 1 : ℕ) : ℝ) := by
    by_contra hall
    push Not at hall
    have hlt : ∑ σ ∈ ExX,
        (∑ y ∈ Finset.univ.erase x, ∑ τ : F,
          if GoodPair x y σ τ then (muThroughPair x y (agreeCubesPair T x σ y τ)) ^ 2 else 0) /
          ((q ^ n - 1 : ℕ) : ℝ) < (ExX.card : ℝ) * (ε ^ 2 / 50) := by
      calc
        _ < ∑ _σ ∈ ExX, (ε ^ 2 / 50) := Finset.sum_lt_sum_of_nonempty hExX_ne hall
        _ = (ExX.card : ℝ) * (ε ^ 2 / 50) := by rw [Finset.sum_const, nsmul_eq_mul]
    have hle1 : (ExX.card : ℝ) * (ε ^ 2 / 50) ≤ ε / 10 := by
      have : (ExX.card : ℝ) * (ε ^ 2 / 50) = ((ExX.card : ℝ) * (ε / 5)) * (ε / 10) := by ring
      rw [this]; nlinarith
    linarith
  obtain ⟨σ, hσ_mem, hσ_avg⟩ := hex_σ
  have hex_xσ : IsExcellent T ε x σ := (Finset.mem_filter.mp hσ_mem).2
  -- Step 4: Collapse `τ` to `localPoly T x σ y` and apply dyadic pigeonhole on `μ_{x,y}`
  let τOf : (Fin n → F) → F := fun y ↦ localPoly T x σ y
  let mOf : (Fin n → F) → ℝ := fun y ↦ muThroughPair x y (agreeCubesPair T x σ y (τOf y))
  set Y₀ := (Finset.univ.erase x).filter fun y ↦ GoodPair x y σ (τOf y)
  have hY₀_sum : ε ^ 2 / 50 ≤ (∑ y ∈ Y₀, (mOf y) ^ 2) / ((q ^ n - 1 : ℕ) : ℝ) := by
    refine hσ_avg.trans_eq (congrArg (· / ((q ^ n - 1 : ℕ) : ℝ)) ?_)
    have hsingle : ∀ y ∈ Finset.univ.erase x,
        (∑ τ : F, if GoodPair x y σ τ then
            (muThroughPair x y (agreeCubesPair T x σ y τ)) ^ 2 else 0) =
        if GoodPair x y σ (τOf y) then (mOf y) ^ 2 else 0 := fun y _ ↦ by
      refine Finset.sum_eq_single (τOf y) (fun τ _ hne ↦ ?_) (fun h ↦ (h (Finset.mem_univ _)).elim)
      have hemp := agreeCubesPair_eq_empty_of_ne_localPoly T x σ y hne
      have hnot : ¬ GoodPair x y σ τ := fun hg ↦ by
        have hμ := hg.2.2.2.2
        rw [hemp, muThroughPair_eq, Finset.card_empty, Nat.cast_zero, zero_div] at hμ
        linarith
      simp [hnot]
    rw [Finset.sum_congr rfl hsingle, ← Finset.sum_filter]
  have hlog2_pos : 0 < Real.log 2 := by linarith [half_lt_log_two]
  set K := Nat.floor (Real.log (10 / ε) / Real.log 2) + 1
  have hK_pos : 0 < K := Nat.succ_pos _
  have hK_posR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_pos
  let bucket : ℕ → Finset (Fin n → F) := fun j ↦
    Y₀.filter fun y ↦ (2 : ℝ) ^ j * (ε / 10) ≤ mOf y ∧ mOf y ≤ (2 : ℝ) ^ (j + 1) * (ε / 10)
  have hY₀_cover : Y₀ ⊆ (Finset.range K).biUnion bucket := by
    intro y hy
    have hgood := (Finset.mem_filter.mp hy).2
    have hm_lo : ε / 10 ≤ mOf y := hgood.2.2.2.2
    have hm_hi : mOf y ≤ 1 := by
      dsimp only [mOf]; rw [muThroughPair_eq]
      have hNC2_pos : (0 : ℝ) < (Fintype.card (cubesThroughPair F x y) : ℝ) := by
        rw [card_cubesThroughPair_eq (by omega) (Finset.mem_erase.mp (Finset.mem_filter.mp hy).1).1]
        exact_mod_cast card_linSubspace_pos (by rw [Module.finrank_fin_fun]; omega)
      rw [div_le_one hNC2_pos]; exact_mod_cast Finset.card_le_univ _
    set u : ℝ := mOf y / (ε / 10)
    have hu_ge1 : 1 ≤ u := by dsimp only [u]; rw [le_div_iff₀ (by positivity), one_mul]; exact hm_lo
    have hu_le : u ≤ 10 / ε := by
      dsimp only [u]; rw [div_le_div_iff₀ (by positivity) hεpos]; nlinarith only [hm_hi, hεpos]
    set j := Nat.floor (Real.log u / Real.log 2)
    have hj_lt : j < K := by
      have hle : j ≤ Nat.floor (Real.log (10 / ε) / Real.log 2) :=
        Nat.floor_mono (div_le_div_of_nonneg_right (Real.log_le_log (by linarith) hu_le)
          (le_of_lt hlog2_pos))
      omega
    have hj_lo : (2 : ℝ) ^ j * (ε / 10) ≤ mOf y := by
      have hfl : (j : ℝ) ≤ Real.log u / Real.log 2 :=
        Nat.floor_le (div_nonneg (Real.log_nonneg hu_ge1) (le_of_lt hlog2_pos))
      have hmul : (j : ℝ) * Real.log 2 ≤ Real.log u := (le_div_iff₀ hlog2_pos).mp hfl
      have hexp : (2 : ℝ) ^ j ≤ u := by
        rw [← Real.exp_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ j),
          ← Real.exp_log (by linarith : (0 : ℝ) < u), Real.exp_le_exp, Real.log_pow]
        exact hmul
      exact (le_div_iff₀ (by positivity)).mp hexp
    have hj_hi : mOf y ≤ (2 : ℝ) ^ (j + 1) * (ε / 10) := by
      have hlt : Real.log u / Real.log 2 < (j : ℝ) + 1 := Nat.lt_floor_add_one _
      have hmul : Real.log u < ((j + 1 : ℕ) : ℝ) * Real.log 2 := by
        push_cast; exact (div_lt_iff₀ hlog2_pos).mp hlt
      have hexp : u ≤ (2 : ℝ) ^ (j + 1) := by
        rw [← Real.exp_log (by linarith : (0 : ℝ) < u),
          ← Real.exp_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ (j + 1)),
          Real.exp_le_exp, Real.log_pow]
        exact le_of_lt hmul
      exact (div_le_iff₀ (by positivity)).mp hexp
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj_lt,
      Finset.mem_filter.mpr ⟨hy, hj_lo, hj_hi⟩⟩
  have hsum_buckets : ε ^ 2 / 50 ≤
      ∑ j ∈ Finset.range K, (∑ y ∈ bucket j, (mOf y) ^ 2) / ((q ^ n - 1 : ℕ) : ℝ) := by
    rw [← Finset.sum_div]
    refine hY₀_sum.trans (div_le_div_of_nonneg_right ?_ (le_of_lt hqn_sub_pos))
    calc
      ∑ y ∈ Y₀, (mOf y) ^ 2
          ≤ ∑ y ∈ (Finset.range K).biUnion bucket, (mOf y) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hY₀_cover fun _ _ _ ↦ sq_nonneg _
      _ ≤ ∑ j ∈ Finset.range K, ∑ y ∈ bucket j, (mOf y) ^ 2 := by
            have hmem : ∀ y ∈ (Finset.range K).biUnion bucket,
                (mOf y) ^ 2 ≤ ∑ j ∈ Finset.range K, if y ∈ bucket j then (mOf y) ^ 2 else 0 :=
              fun y hy ↦ by
                obtain ⟨j, hj, hyj⟩ := Finset.mem_biUnion.mp hy
                calc
                  (mOf y) ^ 2 = if y ∈ bucket j then (mOf y) ^ 2 else 0 := by simp [hyj]
                  _ ≤ _ := Finset.single_le_sum
                    (f := fun i ↦ if y ∈ bucket i then (mOf y) ^ 2 else 0)
                    (fun i _ ↦ by split_ifs <;> positivity) hj
            calc
              ∑ y ∈ (Finset.range K).biUnion bucket, (mOf y) ^ 2
                  ≤ ∑ y ∈ (Finset.range K).biUnion bucket,
                      ∑ j ∈ Finset.range K, if y ∈ bucket j then (mOf y) ^ 2 else 0 :=
                    Finset.sum_le_sum hmem
              _ = ∑ j ∈ Finset.range K,
                    ∑ y ∈ (Finset.range K).biUnion bucket,
                      if y ∈ bucket j then (mOf y) ^ 2 else 0 := Finset.sum_comm
              _ = ∑ j ∈ Finset.range K, ∑ y ∈ bucket j, (mOf y) ^ 2 := by
                    refine Finset.sum_congr rfl fun j hj ↦ ?_
                    rw [← Finset.sum_filter]
                    congr 1; ext y
                    simp only [Finset.mem_filter, and_iff_right_iff_imp]
                    exact fun hy ↦ Finset.mem_biUnion.mpr ⟨j, hj, hy⟩
  have hex_j : ∃ j ∈ Finset.range K, (ε ^ 2 / 50) / (K : ℝ) ≤
      (∑ y ∈ bucket j, (mOf y) ^ 2) / ((q ^ n - 1 : ℕ) : ℝ) := by
    by_contra hall
    push Not at hall
    have hlt : ∑ j ∈ Finset.range K, (∑ y ∈ bucket j, (mOf y) ^ 2) / ((q ^ n - 1 : ℕ) : ℝ) <
        ε ^ 2 / 50 := by
      calc
        _ < ∑ _j ∈ Finset.range K, (ε ^ 2 / 50) / (K : ℝ) :=
            Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (Nat.ne_of_gt hK_pos)) hall
        _ = ε ^ 2 / 50 := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
              mul_div_cancel₀ _ (ne_of_gt hK_posR)]
    linarith
  obtain ⟨j, _, hj_avg⟩ := hex_j
  set t : ℝ := (2 : ℝ) ^ j * (ε / 10)
  have ht_ge : ε / 10 ≤ t := by
    have : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
    dsimp only [t]; nlinarith
  have ht_pos : 0 < t := lt_of_lt_of_le (by positivity) ht_ge
  set Y' := bucket j
  have hY'_card : ε ^ 2 / (200 * (K : ℝ) * t ^ 2) ≤ (Y'.card : ℝ) / ((q ^ n - 1 : ℕ) : ℝ) := by
    have hsum_le : (∑ y ∈ Y', (mOf y) ^ 2) ≤ (Y'.card : ℝ) * (4 * t ^ 2) := by
      calc
        ∑ y ∈ Y', (mOf y) ^ 2 ≤ ∑ _y ∈ Y', (2 * t) ^ 2 := by
          refine Finset.sum_le_sum fun y hy ↦ ?_
          have hmem := (Finset.mem_filter.mp hy).2
          have h2t : (2 : ℝ) ^ (j + 1) * (ε / 10) = 2 * t := by
            dsimp only [t]; rw [pow_succ']; ring
          have hm_nn : 0 ≤ mOf y := by dsimp only [mOf]; rw [muThroughPair_eq]; positivity
          exact pow_le_pow_left₀ hm_nn (h2t ▸ hmem.2) 2
        _ = (Y'.card : ℝ) * (4 * t ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    have hstep : (ε ^ 2 / 50) / (K : ℝ) ≤
      ((Y'.card : ℝ) / ((q ^ n - 1 : ℕ) : ℝ)) * (4 * t ^ 2) := by
      calc
        (ε ^ 2 / 50) / (K : ℝ) ≤ (∑ y ∈ Y', (mOf y) ^ 2) / ((q ^ n - 1 : ℕ) : ℝ) := hj_avg
        _ ≤ ((Y'.card : ℝ) * (4 * t ^ 2)) / ((q ^ n - 1 : ℕ) : ℝ) :=
              div_le_div_of_nonneg_right hsum_le (le_of_lt hqn_sub_pos)
        _ = ((Y'.card : ℝ) / ((q ^ n - 1 : ℕ) : ℝ)) * (4 * t ^ 2) := by ring
    rw [div_le_iff₀ (by positivity)]
    have hmul := (div_le_iff₀ hK_posR).mp hstep
    have h50 : (Y'.card : ℝ) / ((q ^ n - 1 : ℕ) : ℝ) * (200 * (K : ℝ) * t ^ 2) =
        50 * ((Y'.card : ℝ) / ((q ^ n - 1 : ℕ) : ℝ) * (4 * t ^ 2) * (K : ℝ)) := by ring
    linarith only [hmul, h50]
  have hY'_ne : Y'.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.card_empty, Nat.cast_zero,
      zero_div] at hY'_card
    have : 0 < ε ^ 2 / (200 * (K : ℝ) * t ^ 2) := by positivity
    linarith
  set Y := insert x Y'
  have hx_not_Y' : x ∉ Y' := fun hxmem ↦
    (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hxmem).1).1).1 rfl
  have hY_ne : Y.Nonempty := Finset.insert_nonempty x Y'
  have hY_meas : ε ^ 2 / (200 * (K : ℝ) * t ^ 2) ≤ (Y.card : ℝ) / (q : ℝ) ^ n := by
    refine hY'_card.trans ?_
    rw [Finset.card_insert_of_notMem hx_not_Y', Nat.cast_add, Nat.cast_one,
      div_le_div_iff₀ hqn_sub_pos hqn_pos]
    have hY'_le : (Y'.card : ℝ) ≤ ((q ^ n - 1 : ℕ) : ℝ) := by
      have hsub : Y' ⊆ Finset.univ.erase x := fun y hy ↦
        (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).1
      have hle := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin] at hle
      exact_mod_cast hle
    have hcast : ((q ^ n - 1 : ℕ) : ℝ) = (q : ℝ) ^ n - 1 := by
      rw [Nat.cast_sub (Nat.le_of_lt hqn_gt1), Nat.cast_pow, Nat.cast_one]
    rw [hcast] at hY'_le ⊢
    nlinarith
  -- Step 5: `g := localPoly T x σ` agrees on `≥ t / 2` cubes through every `y ∈ Y`,
  -- then `bipartite_edge_sampling` on transposed `G₅` finishes `cubeAgreementFrac T g ≥ ε / 30`!
  set g := localPoly T x σ
  have hg_rm : g ∈ Cslib.Code.reedMuller F n d := (localPoly_spec hn hd hq T hε x σ hex_xσ).1
  refine ⟨g, hg_rm, ?_⟩
  obtain ⟨hreg5, hsv5⟩ := secondSingularValue_G5 (F := F) (m := n) (by omega)
  set dA5 := Fintype.card (LinSubspace F (Fin n → F) 3)
  set dB5 := q ^ 3
  have hdA5_pos : 0 < dA5 := card_linSubspace_pos (by rw [Module.finrank_fin_fun]; omega)
  have hdB5_pos : 0 < dB5 := pow_pos (by omega) 3
  let E5 : (Fin n → F) → AffSubspace F (Fin n → F) 3 → Prop := fun y C ↦ y ∈ C.carrier
  let E5T : AffSubspace F (Fin n → F) 3 → (Fin n → F) → Prop := fun C y ↦ y ∈ C.carrier
  let GoodEdge : AffSubspace F (Fin n → F) 3 → (Fin n → F) → Prop :=
    fun C _ ↦ ∀ z : C.carrier, T.fn C z = g z.1
  have hsamp := bipartite_edge_sampling (E := E5T) hreg5.symm hdB5_pos hdA5_pos Y hY_ne GoodEdge
  have hcard_fn : (Fintype.card (Fin n → F) : ℝ) = (q : ℝ) ^ n := by
    rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  -- Lower bound `p₁ ≥ t / 2`
  have hp1_ge : t / 2 ≤
      (∑ y ∈ Y, (#(Finset.univ.filter fun C : AffSubspace F (Fin n → F) 3 ↦
          E5T C y ∧ GoodEdge C y) : ℝ)) / ((Y.card : ℝ) * (dA5 : ℝ)) := by
    have hy_ge : ∀ y ∈ Y, t / 2 * (dA5 : ℝ) ≤
        (#(Finset.univ.filter fun C : AffSubspace F (Fin n → F) 3 ↦
          E5T C y ∧ GoodEdge C y) : ℝ) := by
      intro y hy
      rcases Finset.mem_insert.mp hy with hyx | hy'
      · rw [hyx]
        obtain ⟨y₀, hy₀⟩ := hY'_ne
        have hmem0 := Finset.mem_filter.mp hy₀
        have hgood0 := (Finset.mem_filter.mp hmem0.1).2
        have hnotU := hgood0.2.2.1
        rw [isUneven_iff, not_lt] at hnotU
        have ht_le : t ≤ 2 * muThrough x (agreeCubes T x σ) := hmem0.2.1.trans hnotU
        have hcard_le : (agreeCubes T x σ).card ≤
            #(Finset.univ.filter fun C : AffSubspace F (Fin n → F) 3 ↦ E5T C x ∧ GoodEdge C x) := by
          refine Finset.card_le_card_of_injOn Subtype.val (fun C hC ↦ ?_)
            (fun _ _ _ _ h ↦ Subtype.ext h)
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, E5T, GoodEdge]
          exact ⟨C.2, ((mem_agreeCubes T x σ C).mp hC).2⟩
        rw [muThrough_eq, card_cubesThrough] at ht_le
        have hdA5_posR : (0 : ℝ) < (dA5 : ℝ) := by exact_mod_cast hdA5_pos
        have h1 : t / 2 * (dA5 : ℝ) ≤ ((agreeCubes T x σ).card : ℝ) := by
          have := (le_div_iff₀ hdA5_posR).mp (by linarith only [ht_le] : t / 2 ≤
            ((agreeCubes T x σ).card : ℝ) / (dA5 : ℝ))
          linarith only [this]
        exact h1.trans (by exact_mod_cast hcard_le)
      · have hmem := Finset.mem_filter.mp hy'
        have hgood := (Finset.mem_filter.mp hmem.1).2
        have hxy : x ≠ y := (Finset.mem_erase.mp (Finset.mem_filter.mp hmem.1).1).1.symm
        have hnotUy := hgood.2.2.2.1
        rw [isUneven_iff, not_lt, ← muThroughPair_agreeCubesPair_swap T x σ y (τOf y)] at hnotUy
        have ht_le : t ≤ 2 * muThrough y (agreeCubes T y (τOf y)) := hmem.2.1.trans hnotUy
        have hgeq : localPoly T y (τOf y) = g :=
          (equal_g hn hd hq T hε hxy hex_xσ hgood.2.1 hgood.2.2.2.2).symm
        have hcard_le : (agreeCubes T y (τOf y)).card ≤
            #(Finset.univ.filter fun C : AffSubspace F (Fin n → F) 3 ↦ E5T C y ∧ GoodEdge C y) := by
          refine Finset.card_le_card_of_injOn Subtype.val (fun C hC ↦ ?_)
            (fun _ _ _ _ h ↦ Subtype.ext h)
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, E5T, GoodEdge]
          exact ⟨C.2, fun z ↦
            (((mem_agreeCubes T y (τOf y) C).mp hC).2 z).trans (congrFun hgeq z.1)⟩
        rw [muThrough_eq, card_cubesThrough] at ht_le
        have hdA5_posR : (0 : ℝ) < (dA5 : ℝ) := by exact_mod_cast hdA5_pos
        have h1 : t / 2 * (dA5 : ℝ) ≤ ((agreeCubes T y (τOf y)).card : ℝ) := by
          have := (le_div_iff₀ hdA5_posR).mp
            (by linarith only [ht_le] : t / 2 ≤ ((agreeCubes T y (τOf y)).card : ℝ) / (dA5 : ℝ))
          linarith only [this]
        exact h1.trans (by exact_mod_cast hcard_le)
    have hYposR : (0 : ℝ) < (Y.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hY_ne
    have hdA5_posR : (0 : ℝ) < (dA5 : ℝ) := by exact_mod_cast hdA5_pos
    rw [le_div_iff₀ (mul_pos hYposR hdA5_posR)]
    calc
      t / 2 * ((Y.card : ℝ) * (dA5 : ℝ)) = ∑ _y ∈ Y, (t / 2 * (dA5 : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ _ := Finset.sum_le_sum hy_ge
  -- Upper bound `p₂ ≤ cubeAgreementFrac T g`
  have hp2_le : (∑ C : AffSubspace F (Fin n → F) 3,
        if #(Y.filter fun y ↦ E5T C y) = 0 then 0
        else (#(Y.filter fun y ↦ E5T C y ∧ GoodEdge C y) : ℝ) /
          (#(Y.filter fun y ↦ E5T C y) : ℝ)) /
        (Fintype.card (AffSubspace F (Fin n → F) 3) : ℝ) ≤ cubeAgreementFrac T g := by
    rw [cubeAgreementFrac_eq]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_le_sum fun C _ ↦ ?_
    by_cases hC : ∀ z : C.carrier, T.fn C z = g z.1
    · simp only [eq_true hC, ↓reduceIte, Nat.cast_one]
      split_ifs with h0
      · exact zero_le_one
      · have hpos : (0 : ℝ) < (#(Y.filter fun y ↦ E5T C y) : ℝ) := by
          exact_mod_cast Nat.pos_of_ne_zero h0
        rw [div_le_one hpos]
        exact_mod_cast Finset.card_le_card fun y hy ↦ by
          simp only [Finset.mem_filter] at hy ⊢; exact ⟨hy.1, hy.2.1⟩
    · simp only [eq_false hC, ↓reduceIte, Nat.cast_zero]
      split_ifs with h0
      · exact le_rfl
      · have hemp : (Y.filter fun y ↦ E5T C y ∧ GoodEdge C y) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro y hy; exact hC (Finset.mem_filter.mp hy).2.2
        rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div]
  -- Bound the sampling error by `t / 6`
  have herr_le : secondSingularValue E5T dB5 / Real.sqrt ((Y.card : ℝ) / (Fintype.card (Fin n →
    F) : ℝ)) ≤
      t / 6 := by
    have hsym : secondSingularValue E5T dB5 = secondSingularValue E5 dA5 :=
      secondSingularValue_symm hreg5 hdA5_pos hdB5_pos
    rw [hsym, hcard_fn]
    have hμY_pos : 0 < (Y.card : ℝ) / (q : ℝ) ^ n := by
      have : (0 : ℝ) < (Y.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hY_ne
      positivity
    have hK_ub : (K : ℝ) ≤ 21 / ε := by
      have hfl : ((Nat.floor (Real.log (10 / ε) / Real.log 2) : ℕ) : ℝ) ≤
          Real.log (10 / ε) / Real.log 2 :=
        Nat.floor_le (div_nonneg
          (Real.log_nonneg (by rw [le_div_iff₀ hεpos]; linarith only [hε1]))
          (le_of_lt hlog2_pos))
      have hlog_le : Real.log (10 / ε) ≤ 10 / ε := by
        linarith only [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 10 / ε)]
      have hinv := inv_log_two_lt_two
      have hdiv_le : Real.log (10 / ε) / Real.log 2 ≤ 20 / ε := by
        rw [div_eq_mul_one_div]
        have hnn : 0 ≤ Real.log (10 / ε) :=
          Real.log_nonneg (by rw [le_div_iff₀ hεpos]; linarith only [hε1])
        have h20 : (10 / ε) * 2 = 20 / ε := by ring
        nlinarith only [hinv, hlog_le, hnn, h20]
      have h1_le : (1 : ℝ) ≤ 1 / ε := by rw [le_div_iff₀ hεpos]; linarith only [hε1]
      have h21 : 20 / ε + 1 / ε = 21 / ε := by ring
      dsimp only [K]; push_cast; linarith only [hfl, hdiv_le, h1_le, h21]
    have hsq_bound : 200 * (K : ℝ) / ((q : ℝ) ^ 3 * ε ^ 2) ≤ 1 / 36 := by
      have h1 : 200 * (K : ℝ) / ((q : ℝ) ^ 3 * ε ^ 2) ≤ 4200 / ((q : ℝ) ^ 3 * ε ^ 3) := by
        calc
          200 * (K : ℝ) / ((q : ℝ) ^ 3 * ε ^ 2)
              ≤ 200 * (21 / ε) / ((q : ℝ) ^ 3 * ε ^ 2) :=
                div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hK_ub (by norm_num))
                  (by positivity)
          _ = 4200 / ((q : ℝ) ^ 3 * ε ^ 3) := by ring
      have h2 : 4200 / ((q : ℝ) ^ 3 * ε ^ 3) ≤ 1 / 36 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have hqε : (10 ^ 7 : ℝ) ≤ (q : ℝ) * ε := by
          have hd6 : (1 : ℝ) ≤ (d : ℝ) ^ 6 := one_le_pow₀ hdR
          have h1' := (div_le_iff₀ hqposR).mp hε
          nlinarith only [hd6, h1']
        have hqε3 : (10 ^ 21 : ℝ) ≤ ((q : ℝ) * ε) ^ 3 := by
          have hpow : (10 ^ 7 : ℝ) ^ 3 ≤ ((q : ℝ) * ε) ^ 3 :=
            pow_le_pow_left₀ (by norm_num) hqε 3
          linarith only [hpow, show (10 ^ 7 : ℝ) ^ 3 = (10 ^ 21 : ℝ) by norm_num]
        nlinarith only [hqε3, show ((q : ℝ) * ε) ^ 3 = (q : ℝ) ^ 3 * ε ^ 3 by ring]
      exact h1.trans h2
    have hsqrt_ge : Real.sqrt (ε ^ 2 / (200 * (K : ℝ) * t ^ 2)) ≤
        Real.sqrt ((Y.card : ℝ) / (q : ℝ) ^ n) := Real.sqrt_le_sqrt hY_meas
    have hlb_pos : 0 < Real.sqrt (ε ^ 2 / (200 * (K : ℝ) * t ^ 2)) :=
      Real.sqrt_pos.mpr (by positivity)
    have hsv_le : secondSingularValue E5 dA5 ≤ 1 / ((q : ℝ) * Real.sqrt (q : ℝ)) := le_of_lt hsv5
    calc
      secondSingularValue E5 dA5 / Real.sqrt ((Y.card : ℝ) / (q : ℝ) ^ n)
          ≤ (1 / ((q : ℝ) * Real.sqrt (q : ℝ))) / Real.sqrt (ε ^ 2 / (200 * (K : ℝ) * t ^ 2)) :=
            div_le_div₀ (by positivity) hsv_le hlb_pos hsqrt_ge
      _ ≤ t / 6 := by
            rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ t / 6)]
            have hsq_lhs : ((1 / ((q : ℝ) * Real.sqrt (q : ℝ))) /
                Real.sqrt (ε ^ 2 / (200 * (K : ℝ) * t ^ 2))) ^ 2 =
                t ^ 2 * (200 * (K : ℝ) / ((q : ℝ) ^ 3 * ε ^ 2)) := by
              rw [div_pow, div_pow, one_pow, mul_pow, Real.sq_sqrt (le_of_lt hqposR),
                Real.sq_sqrt (by positivity)]
              field_simp
            rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (1 / ((q : ℝ) * Real.sqrt (q : ℝ))) /
                Real.sqrt (ε ^ 2 / (200 * (K : ℝ) * t ^ 2))), hsq_lhs]
            refine Real.sqrt_le_sqrt ?_
            calc
              t ^ 2 * (200 * (K : ℝ) / ((q : ℝ) ^ 3 * ε ^ 2))
                  ≤ t ^ 2 * (1 / 36) := mul_le_mul_of_nonneg_left hsq_bound (sq_nonneg _)
              _ = (t / 6) ^ 2 := by ring
  have habs := abs_sub_le_iff.mp hsamp
  linarith only [habs.1, habs.2, hp1_ge, hp2_le, herr_le, ht_ge]

/-- **Theorem `th: main` (`main4.tex:175-183`) — Near-Optimal Soundness of the Cube vs Cube Test**:
for `6 ≤ n`, `1 ≤ d`, `(11 * d)^9 < q`, and any cube table `T : CubesTable F n d` passing the
cube-vs-cube test with probability at least `ε ≥ 10^7 * d^6 / q`, there exists a global
degree-`≤ d` polynomial `g ∈ Cslib.Code.reedMuller F n d` agreeing identically with `T` on at
least an `ε / 30` fraction of all affine 3-cubes. -/
theorem cube_vs_cube_soundness [Fintype F] {n d : ℕ} (hn : 6 ≤ n) (hd : 1 ≤ d)
    (hq : (11 * d) ^ 9 < Fintype.card F) (T : CubesTable F n d) {ε : ℝ}
    (hε : 10 ^ 7 * (d : ℝ) ^ 6 / (Fintype.card F : ℝ) ≤ ε)
    (hpass : ε ≤ cubeTestPassProb T) :
    ∃ g ∈ Cslib.Code.reedMuller F n d, ε / 30 ≤ cubeAgreementFrac T g := by
  obtain ⟨g, hg, hfrac⟩ := cube_vs_cube_soundness_eq hn hd hq T (hε.trans hpass) rfl
  exact ⟨g, hg, by linarith⟩

/-- Variant of Theorem `th: main` for the independent-pair plane test `cubeTestPassProbIndep T`
($\alpha_{323}(T)$): if `2 * 10^7 * d^6 / q ≤ ε ≤ cubeTestPassProbIndep T`, then there exists
`g ∈ Cslib.Code.reedMuller F n d` with `ε / 31 ≤ cubeAgreementFrac T g`. -/
theorem cube_vs_cube_soundness_indep [Fintype F] {n d : ℕ} (hn : 6 ≤ n) (hd : 1 ≤ d)
    (hq : (11 * d) ^ 9 < Fintype.card F) (T : CubesTable F n d) {ε : ℝ}
    (hε : 2 * 10 ^ 7 * (d : ℝ) ^ 6 / (Fintype.card F : ℝ) ≤ ε)
    (hpass : ε ≤ cubeTestPassProbIndep T) :
    ∃ g ∈ Cslib.Code.reedMuller F n d, ε / 31 ≤ cubeAgreementFrac T g := by
  set q := Fintype.card F
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hqposR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hrel := cubeTestPassProbIndep_le_cubeTestPassProb_add (by omega) T
  have hqnum_ge : (q : ℝ) ≤ (qNum q (n - 2) : ℝ) := by
    have hpow := pow_pred_le_qNum (q := q) (m := n - 2) (by omega)
    have h1 : q ≤ q ^ (n - 2 - 1) := by
      calc q = q ^ 1 := (pow_one q).symm
        _ ≤ q ^ (n - 2 - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    exact_mod_cast h1.trans hpow
  have hinv_le : 1 / (qNum q (n - 2) : ℝ) ≤ ε / 1000 := by
    have h1 : 1 / (qNum q (n - 2) : ℝ) ≤ 1 / (q : ℝ) :=
      one_div_le_one_div_of_le hqposR hqnum_ge
    have hd6 : (1 : ℝ) ≤ (d : ℝ) ^ 6 := one_le_pow₀ hdR
    have h2 : 1 / (q : ℝ) ≤ (2 * 10 ^ 7 * (d : ℝ) ^ 6 / (q : ℝ)) / 1000 := by
      rw [div_div, div_le_div_iff₀ hqposR (by positivity)]
      nlinarith
    linarith
  have hεpos : 0 ≤ ε := le_trans (by positivity) hε
  have hε'_ge : 10 ^ 7 * (d : ℝ) ^ 6 / (q : ℝ) ≤ (30 / 31 : ℝ) * ε := by
    have h2 : 10 ^ 7 * (d : ℝ) ^ 6 / (q : ℝ) = (2 * 10 ^ 7 * (d : ℝ) ^ 6 / (q : ℝ)) / 2 := by ring
    linarith
  have hpass' : (30 / 31 : ℝ) * ε ≤ cubeTestPassProb T := by linarith
  obtain ⟨g, hg, hfrac⟩ := cube_vs_cube_soundness hn hd hq T hε'_ge hpass'
  exact ⟨g, hg, by linarith⟩

/-- **Joint non-vacuity witness for Theorem `th: main` (`cube_vs_cube_soundness`)**:
there exists a finite prime field `ZMod p` with `p > (11 * 1)^9`, dimension `n = 6`, degree `d = 1`,
soundness parameter `ε = 1`, and a non-constant cube table `T : CubesTable (ZMod p) 6 1`
satisfying every hypothesis of `cube_vs_cube_soundness` simultaneously. -/
theorem cube_vs_cube_soundness_nonvacuous :
    ∃ (p : ℕ) (_ : Fact p.Prime) (T : CubesTable (ZMod p) 6 1),
      6 ≤ (6 : ℕ) ∧ 1 ≤ (1 : ℕ) ∧ (11 * 1) ^ 9 < Fintype.card (ZMod p) ∧
      10 ^ 7 * (1 : ℝ) ^ 6 / (Fintype.card (ZMod p) : ℝ) ≤ (1 : ℝ) ∧
      (1 : ℝ) ≤ cubeTestPassProb T ∧
      ∃ (C : AffSubspace (ZMod p) (Fin 6 → ZMod p) 3) (x y : C.carrier),
        T.fn C x ≠ T.fn C y := by
  classical
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes ((11 * 1) ^ 9 + 1)
  have : Fact p.Prime := ⟨hp_prime⟩
  have hg_rm : (fun x : Fin 6 → ZMod p ↦ x 0) ∈ Cslib.Code.reedMuller (ZMod p) 6 1 := by
    rw [Cslib.Code.mem_reedMuller]
    refine ⟨MvPolynomial.X 0, ?_, by funext x; simp⟩
    rw [MvPolynomial.totalDegree_X]
  let T : CubesTable (ZMod p) 6 1 :=
    { fn := fun _ x ↦ x.1 0
      isDegLe := fun C ↦ IsDegLeOnAffSubspace.of_reedMuller hg_rm C.carrier }
  have hp_gt : (11 * 1) ^ 9 < Fintype.card (ZMod p) := by rw [ZMod.card]; omega
  have hε_le : 10 ^ 7 * (1 : ℝ) ^ 6 / (Fintype.card (ZMod p) : ℝ) ≤ 1 := by
    have hpos : (0 : ℝ) < (Fintype.card (ZMod p) : ℝ) := by exact_mod_cast Fintype.card_pos
    rw [div_le_one hpos]
    have hcard : (11 * 1) ^ 9 < Fintype.card (ZMod p) := hp_gt
    have : (10 ^ 7 : ℕ) ≤ Fintype.card (ZMod p) := by
      have : (11 * 1) ^ 9 = 2357947691 := by norm_num
      omega
    exact_mod_cast this
  have hpass1 : cubeTestPassProb T = 1 := by
    rw [cubeTestPassProb_eq]
    have hfilt : (Finset.univ.filter fun p' :
          AffSubspace (ZMod p) (Fin 6 → ZMod p) 3 × AffSubspace (ZMod p) (Fin 6 → ZMod p) 3 ↦
          (affineGrassmannGraph (ZMod p) (Fin 6 → ZMod p) 3 2).Adj p'.1 p'.2 ∧
          T.agreeOn p'.1 p'.2) =
        Finset.univ.filter fun p' :
          AffSubspace (ZMod p) (Fin 6 → ZMod p) 3 × AffSubspace (ZMod p) (Fin 6 → ZMod p) 3 ↦
          (affineGrassmannGraph (ZMod p) (Fin 6 → ZMod p) 3 2).Adj p'.1 p'.2 := by
      ext ⟨C₁, C₂⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_left_iff_imp]
      intro _
      exact (agreeOn_iff T C₁ C₂).mpr fun _ _ _ ↦ rfl
    rw [hfilt]
    have hne : (Finset.univ.filter fun p' :
        AffSubspace (ZMod p) (Fin 6 → ZMod p) 3 × AffSubspace (ZMod p) (Fin 6 → ZMod p) 3 ↦
        (affineGrassmannGraph (ZMod p) (Fin 6 → ZMod p) 3 2).Adj p'.1 p'.2).Nonempty := by
      obtain ⟨W⟩ := Fintype.card_pos_iff.mp
        (card_linSubspace_pos (F := ZMod p) (V := Fin 6 → ZMod p) (k := 3)
          (by rw [Module.finrank_fin_fun]; omega))
      have hdeg := grassmannGraph_pred_degree (F := ZMod p) (V := Fin 6 → ZMod p) (k := 3)
        (by omega) (by rw [Module.finrank_fin_fun]; omega) W
      have hdeg_pos : 0 < Fintype.card (ZMod p) * qNum (Fintype.card (ZMod p)) 3 *
          qNum (Fintype.card (ZMod p)) (Module.finrank (ZMod p) (Fin 6 → ZMod p) - 3) :=
        Nat.mul_pos (Nat.mul_pos Fintype.card_pos (qNum_pos (by omega)))
          (qNum_pos (by rw [Module.finrank_fin_fun]; omega))
      obtain ⟨W', hW'⟩ := Finset.card_pos.mp (hdeg.symm ▸ hdeg_pos)
      have hadj := (Finset.mem_filter.mp hW').2
      let C₁ := (affThroughEquivLin (F := ZMod p) (V := Fin 6 → ZMod p) 0 3).symm W
      let C₂ := (affThroughEquivLin (F := ZMod p) (V := Fin 6 → ZMod p) 0 3).symm W'
      refine ⟨(C₁.1, C₂.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (affineGrassmannGraph_through_adj_iff C₁ C₂).mpr ?_⟩⟩
      change (grassmannGraph (ZMod p) (Fin 6 → ZMod p) 3 2).Adj
        ((affThroughEquivLin 0 3) ((affThroughEquivLin 0 3).symm W))
        ((affThroughEquivLin 0 3) ((affThroughEquivLin 0 3).symm W'))
      rw [(affThroughEquivLin 0 3).apply_symm_apply, (affThroughEquivLin 0 3).apply_symm_apply]
      exact hadj
    exact div_self (by exact_mod_cast Nat.ne_of_gt (Finset.card_pos.mpr hne))
  -- Construct a concrete cube containing `0` and `e₀` where `T` takes values `0 ≠ 1`
  let S : Submodule (ZMod p) (Fin 6 → ZMod p) :=
    Submodule.span (ZMod p) {Pi.single 0 (1 : ZMod p), Pi.single 1 1, Pi.single 2 1}
  have hSdim : Module.finrank (ZMod p) S = 3 := by
    let e : (Fin 3 → ZMod p) ≃ₗ[ZMod p] S :=
      { toFun := fun v ↦ ⟨fun i ↦ if h : i.1 < 3 then v ⟨i.1, h⟩ else 0, by
          have hmem : (fun i : Fin 6 ↦ if h : i.1 < 3 then v ⟨i.1, h⟩ else 0) =
              v 0 • Pi.single 0 (1 : ZMod p) + v 1 • Pi.single 1 (1 : ZMod p) +
              v 2 • Pi.single 2 (1 : ZMod p) := by
            ext i; fin_cases i <;> simp
          rw [hmem]
          exact Submodule.add_mem _ (Submodule.add_mem _
            (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
            (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
            (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))⟩
        map_add' := fun _ _ ↦ Subtype.ext <| funext fun i ↦ by by_cases h : i.1 < 3 <;> simp [h]
        map_smul' := fun _ _ ↦ Subtype.ext <| funext fun i ↦ by by_cases h : i.1 < 3 <;> simp [h]
        invFun := fun x i ↦ x.1 ⟨i.1, by omega⟩
        left_inv := fun v ↦ by ext i; simp [i.2]
        right_inv := fun x ↦ Subtype.ext <| by
          have hx := x.2
          rw [Submodule.mem_span_insert] at hx
          obtain ⟨a, y, hy, hxy⟩ := hx
          rw [Submodule.mem_span_pair] at hy
          obtain ⟨b, c, rfl⟩ := hy
          ext i; fin_cases i <;> simp [hxy] }
    rw [← e.finrank_eq, Module.finrank_fin_fun]
  let C : AffSubspace (ZMod p) (Fin 6 → ZMod p) 3 :=
    ⟨AffineSubspace.mk' 0 S, ⟨0, AffineSubspace.self_mem_mk' 0 S⟩, by
      rw [AffineSubspace.direction_mk', hSdim]⟩
  have h0C : (0 : Fin 6 → ZMod p) ∈ C.carrier := AffineSubspace.self_mem_mk' 0 S
  have he0C : Pi.single (0 : Fin 6) (1 : ZMod p) ∈ C.carrier := by
    change Pi.single 0 1 ∈ AffineSubspace.mk' 0 S
    rw [AffineSubspace.mem_mk', vsub_eq_sub, sub_zero]
    exact Submodule.subset_span (by simp)
  refine ⟨p, inferInstance, T, le_rfl, le_rfl, hp_gt, hε_le, le_of_eq hpass1.symm,
    C, ⟨0, h0C⟩, ⟨Pi.single 0 1, he0C⟩, ?_⟩
  change (0 : ZMod p) ≠ (1 : ZMod p)
  exact zero_ne_one

end MainSoundness

end Papers.arxiv_2211_09341
