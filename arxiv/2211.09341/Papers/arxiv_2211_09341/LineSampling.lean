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

public import Papers.arxiv_2211_09341.LocalAgreement

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Line Sampling inside Cubes and Lagrange Test Failure Bounds

Provides the two reusable line-sampling ingredients for Lemma `lm: close to d`
(`main4.tex:480-534`), proved unconditionally under standard Lean axioms:

1. `bad_lines_in_cube_le`: using $G_6 = G(\mathbb{F}_q^3, \mathcal{L})$ (`secondSingularValue_G6`)
   along the affine chart `affSubspaceChartEquiv C`, shows that if $T(C) \approx_{2\gamma} f|_C$,
   then at most a $\gamma$-fraction of affine lines $\ell \subseteq C$ have
   $\Pr_{y \in \ell}[T(C)(y) \ne f(y)] > 3\gamma$.
2. `interpFailProb_le_of_good_lines`: if at most a $3\gamma$-fraction of affine lines
   $\ell \subseteq \mathbb{F}_q^n$ fail to be $3\gamma$-close to a degree-$\le d$ polynomial,
   then for every injective nonzero tuple $\beta : \mathrm{Fin}(d + 1) \to \mathbb{F}_q^\times$,
   the Lagrange interpolation test failure probability satisfies
   $\mathrm{interpFailProb}(f, \beta) \le 3 (d + 3) \gamma$.

## Main results

- `Papers.arxiv_2211_09341.bad_lines_in_cube_le`
- `Papers.arxiv_2211_09341.interpFailProb_le_of_good_lines`
-/

public section

namespace Papers.arxiv_2211_09341

open Finset Module

section LineSampling

variable {F : Type*} [Field F]

/-- Inside any fixed cube `C`, if `T(C)` is `2 * gamma d`-close to `f|_C`, then at most a
`gamma d` fraction of the `q^2 * [3]_q` affine lines `L ⊆ C` have `T(C)|_L` disagreeing with
`f|_L` on more than a `3 * gamma d` fraction of `L`. -/
theorem bad_lines_in_cube_le [Fintype F] [DecidableEq F] {n d : ℕ} (hd : 1 ≤ d)
    (hq : (11 * d) ^ 9 < Fintype.card F) (T : CubesTable F n d) (f : (Fin n → F) → F)
    (C : AffSubspace F (Fin n → F) 3)
    (hclose : cubeRelClose C (T.fn C) (fun y ↦ f y.1) (2 * gamma d))
    [∀ L : AffSubspace F (Fin n → F) 1, Fintype L.carrier]
    [DecidablePred fun L : AffSubspace F (Fin n → F) 1 ↦
      ∃ h : L.carrier ≤ C.carrier,
        3 * gamma d <
          (#(Finset.univ.filter fun y : L.carrier ↦ T.fn C ⟨y.1, h y.2⟩ ≠ f y.1) : ℝ) /
            (Fintype.card F : ℝ)] :
    (#(Finset.univ.filter fun L : AffSubspace F (Fin n → F) 1 ↦
        ∃ h : L.carrier ≤ C.carrier,
          3 * gamma d <
            (#(Finset.univ.filter fun y : L.carrier ↦ T.fn C ⟨y.1, h y.2⟩ ≠ f y.1) : ℝ) /
              (Fintype.card F : ℝ)) : ℝ) ≤
      gamma d * (Fintype.card F ^ 2 * qNum (Fintype.card F) 3 : ℝ) := by
  classical
  set q := Fintype.card F
  have hq_big : 2357947691 * d ^ 9 < q := by
    have h11 : (11 * d) ^ 9 = 2357947691 * d ^ 9 := by rw [mul_pow]; norm_num
    omega
  have hd_pos : 0 < d := by omega
  have hq_pos : 0 < q := by
    have : 1 ≤ d ^ 9 := Nat.one_le_pow 9 d hd_pos
    omega
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
  have hγpos : 0 < gamma d := gamma_pos hd
  let φ := affSubspaceChart C
  let ePt := affSubspaceChartEquiv C
  have hφ_inj : Function.Injective φ := affSubspaceChart_injective C
  have hφ_lin_inj : Function.Injective φ.linear := fun u v h ↦ by
    have h1 : φ (u +ᵥ (0 : Fin 3 → F)) = φ (v +ᵥ (0 : Fin 3 → F)) := by
      rw [AffineMap.map_vadd, AffineMap.map_vadd, h]
    simpa [vadd_eq_add] using hφ_inj h1
  let eLine : AffSubspace F (Fin 3 → F) 1 ≃
      {L : AffSubspace F (Fin n → F) 1 // L.carrier ≤ C.carrier} :=
    { toFun := fun L ↦
        ⟨⟨L.carrier.map φ,
            by obtain ⟨t, ht⟩ := L.nonempty; exact ⟨φ t, AffineSubspace.mem_map.mpr ⟨t, ht, rfl⟩⟩,
            by
              rw [AffineSubspace.map_direction]
              exact ((Submodule.equivMapOfInjective φ.linear hφ_lin_inj
                L.carrier.direction).symm.finrank_eq).trans L.direction_finrank_eq⟩,
          fun y hy ↦ by
            obtain ⟨t, _, rfl⟩ := AffineSubspace.mem_map.mp hy
            rw [← affSubspaceChartEquiv_val C t]
            exact (ePt t).2⟩
      invFun := fun L ↦
        have hne : ((L.1.carrier.comap φ : AffineSubspace F (Fin 3 → F)) :
            Set (Fin 3 → F)).Nonempty := by
          obtain ⟨y, hy⟩ := L.1.nonempty
          refine ⟨ePt.symm ⟨y, L.2 hy⟩, ?_⟩
          change φ (ePt.symm ⟨y, L.2 hy⟩) ∈ L.1.carrier
          rw [← affSubspaceChartEquiv_val C, Equiv.apply_symm_apply]
          exact hy
        ⟨L.1.carrier.comap φ, hne, by
          rw [direction_comap_of_nonempty hne]
          have hle : L.1.carrier.direction ≤ LinearMap.range φ.linear := by
            intro v hv
            obtain ⟨y, hy⟩ := L.1.nonempty
            have hy' : y + v ∈ L.1.carrier := by
              simpa [add_comm] using AffineSubspace.vadd_mem_of_mem_direction hv hy
            let t₁ := ePt.symm ⟨y, L.2 hy⟩
            let t₂ := ePt.symm ⟨y + v, L.2 hy'⟩
            refine ⟨t₂ - t₁, ?_⟩
            have h1 : φ t₁ = y := by
              rw [← affSubspaceChartEquiv_val C, Equiv.apply_symm_apply]
            have h2 : φ t₂ = y + v := by
              rw [← affSubspaceChartEquiv_val C, Equiv.apply_symm_apply]
            have hvadd := φ.map_vadd t₁ (t₂ - t₁)
            simp only [vadd_eq_add, sub_add_cancel] at hvadd
            rw [h1, h2] at hvadd
            exact add_right_cancel (hvadd.symm.trans (add_comm y v))
          have hfin : Module.finrank F (L.1.carrier.direction.comap φ.linear) =
              Module.finrank F L.1.carrier.direction := by
            have hmap : (L.1.carrier.direction.comap φ.linear).map φ.linear =
                L.1.carrier.direction := Submodule.map_comap_eq_self hle
            have hiso := Submodule.equivMapOfInjective φ.linear hφ_lin_inj
              (L.1.carrier.direction.comap φ.linear)
            rw [hiso.finrank_eq, hmap]
          rw [hfin, L.1.direction_finrank_eq]⟩
      left_inv := fun L ↦ AffSubspace.ext <| by
        ext t
        simp only [AffineSubspace.mem_comap, AffineSubspace.mem_map]
        exact ⟨fun ⟨s, hs, hEq⟩ ↦ hφ_inj hEq ▸ hs, fun ht ↦ ⟨t, ht, rfl⟩⟩
      right_inv := fun L ↦ Subtype.ext <| AffSubspace.ext <| by
        ext y
        simp only [AffineSubspace.mem_map, AffineSubspace.mem_comap]
        constructor
        · rintro ⟨t, ht, rfl⟩; exact ht
        · intro hy
          refine ⟨ePt.symm ⟨y, L.2 hy⟩, ?_, ?_⟩
          · rw [← affSubspaceChartEquiv_val C, Equiv.apply_symm_apply]; exact hy
          · rw [← affSubspaceChartEquiv_val C, Equiv.apply_symm_apply] }
  let A' : Finset (Fin 3 → F) := Finset.univ.filter fun t ↦ T.fn C (ePt t) ≠ f (ePt t).1
  let B' : Finset (AffSubspace F (Fin 3 → F) 1) :=
    Finset.univ.filter fun L ↦
      3 * gamma d < (#(Finset.univ.filter fun t : Fin 3 → F ↦ t ∈ L.carrier ∧ t ∈ A') : ℝ) / (q : ℝ)
  have hcardB_tot : Fintype.card (AffSubspace F (Fin 3 → F) 1) = q ^ 2 * qNum q 3 := by
    rw [card_affSubspace, card_linSubspace_one, Module.finrank_fin_fun]
  have hB'_eq : #(Finset.univ.filter fun L : AffSubspace F (Fin n → F) 1 ↦
        ∃ h : L.carrier ≤ C.carrier,
          3 * gamma d <
            (#(Finset.univ.filter fun y : L.carrier ↦ T.fn C ⟨y.1, h y.2⟩ ≠ f y.1) : ℝ) /
              (q : ℝ)) = B'.card := by
    refine Finset.card_bij
      (fun L hL ↦ eLine.symm ⟨L, (Finset.mem_filter.mp hL).2.choose⟩)
      (fun L hL ↦ ?_)
      (fun L₁ _ L₂ _ heq ↦ congrArg Subtype.val (eLine.symm.injective heq))
      (fun L hL ↦ ⟨(eLine L).1, ?_, by
        have hsub : (⟨(eLine L).1, _⟩ :
            {L : AffSubspace F (Fin n → F) 1 // L.carrier ≤ C.carrier}) = eLine L := rfl
        exact eLine.symm_apply_apply L⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, B'] at hL ⊢
      have hle := hL.choose
      have hlt := hL.choose_spec
      have hcnt : #(Finset.univ.filter fun t : Fin 3 → F ↦
            t ∈ (eLine.symm ⟨L, hle⟩).carrier ∧ t ∈ A') =
          #(Finset.univ.filter fun y : L.carrier ↦ T.fn C ⟨y.1, hle y.2⟩ ≠ f y.1) := by
        refine Finset.card_bij (fun t ht ↦ ⟨φ t, (Finset.mem_filter.mp ht).2.1⟩)
          (fun t ht ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, A'] at ht ⊢
            have hpt : (⟨φ t, hle ht.1⟩ : C.carrier) = ePt t :=
              Subtype.ext (affSubspaceChartEquiv_val C t).symm
            rw [hpt, ← affSubspaceChartEquiv_val C t]
            exact ht.2)
          (fun _ _ _ _ h ↦ hφ_inj (congrArg Subtype.val h))
          (fun y hy ↦ ⟨ePt.symm ⟨y.1, hle y.2⟩, by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, A'] at hy ⊢
            have hval : φ (ePt.symm ⟨y.1, hle y.2⟩) = y.1 := by
              rw [← affSubspaceChartEquiv_val C, Equiv.apply_symm_apply]
            refine ⟨?_, ?_⟩
            · change φ (ePt.symm ⟨y.1, hle y.2⟩) ∈ L.carrier
              rw [hval]; exact y.2
            · simp only [Equiv.apply_symm_apply]; exact hy,
            Subtype.ext (by
              change φ (ePt.symm ⟨y.1, hle y.2⟩) = y.1
              rw [← affSubspaceChartEquiv_val C, Equiv.apply_symm_apply])⟩)
      rw [hcnt]; exact hlt
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, B'] at hL ⊢
      refine ⟨(eLine L).2, ?_⟩
      have hcnt : #(Finset.univ.filter fun y : (eLine L).1.carrier ↦
            T.fn C ⟨y.1, (eLine L).2 y.2⟩ ≠ f y.1) =
          #(Finset.univ.filter fun t : Fin 3 → F ↦ t ∈ L.carrier ∧ t ∈ A') := by
        refine Finset.card_bij (fun y _ ↦ ePt.symm ⟨y.1, (eLine L).2 y.2⟩)
          (fun y hy ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, A'] at hy ⊢
            obtain ⟨t, htL, hty⟩ := AffineSubspace.mem_map.mp y.2
            have ht_eq : ePt.symm ⟨y.1, (eLine L).2 y.2⟩ = t := by
              apply ePt.injective
              rw [Equiv.apply_symm_apply]
              exact Subtype.ext (hty.symm.trans (affSubspaceChartEquiv_val C t).symm)
            rw [ht_eq]
            refine ⟨htL, ?_⟩
            have hpt : ePt t = ⟨y.1, (eLine L).2 y.2⟩ := Subtype.ext (by
              rw [affSubspaceChartEquiv_val C t, hty])
            rw [hpt]; exact hy)
          (fun _ _ _ _ h ↦
            Subtype.ext (congrArg (fun z : C.carrier ↦ z.1) (ePt.symm.injective h)))
          (fun t ht ↦ ⟨⟨φ t, AffineSubspace.mem_map.mpr ⟨t, (Finset.mem_filter.mp ht).2.1, rfl⟩⟩,
            by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, A'] at ht ⊢
              have hpt : (⟨φ t, (eLine L).2 (AffineSubspace.mem_map.mpr ⟨t, ht.1, rfl⟩)⟩ :
                  C.carrier) = ePt t := Subtype.ext (affSubspaceChartEquiv_val C t).symm
              rw [hpt, ← affSubspaceChartEquiv_val C t]; exact ht.2,
            by
              apply ePt.injective
              rw [Equiv.apply_symm_apply]
              exact Subtype.ext (affSubspaceChartEquiv_val C t).symm⟩)
      rw [hcnt]; exact hL
  suffices h : (B'.card : ℝ) ≤ gamma d * (Fintype.card F ^ 2 * qNum (Fintype.card F) 3 : ℝ) by
    exact (congrArg Nat.cast (by convert hB'_eq)).trans_le h
  by_cases hB0 : B'.card = 0
  · rw [hB0, Nat.cast_zero]; positivity
  have hBne : B'.Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero hB0)
  have hBposR : (0 : ℝ) < (B'.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hBne
  obtain ⟨hreg6, hsv6⟩ := secondSingularValue_G6 (F := F)
  have hdA6 : 0 < qNum q 3 := qNum_pos (by omega)
  have hA'_le : (A'.card : ℝ) / (q : ℝ) ^ 3 ≤ 2 * gamma d := by
    have hcl := (cubeRelClose_iff C (T.fn C) (fun y ↦ f y.1) (2 * gamma d)).mp hclose
    have hcardC : Fintype.card C.carrier = q ^ 3 := by
      simpa [Nat.card_eq_fintype_card] using natCard_affSubspace_points C
    have hcardA' : A'.card = #(Finset.univ.filter fun y : C.carrier ↦ T.fn C y ≠ f y.1) := by
      refine Finset.card_bij (fun t _ ↦ ePt t)
        (fun t ht ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2⟩)
        (fun _ _ _ _ h ↦ ePt.injective h)
        (fun y hy ↦ ⟨ePt.symm y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simpa using (Finset.mem_filter.mp hy).2⟩, Equiv.apply_symm_apply _ y⟩)
    rw [hcardA']
    have hcast : (Fintype.card C.carrier : ℝ) = (q : ℝ) ^ 3 := by rw [hcardC]; push_cast; rfl
    rw [← hcast]
    convert hcl using 2
  have hsamp := bipartite_edge_sampling hreg6 hdA6 hq_pos B' hBne
    (fun (t : Fin 3 → F) (_ : AffSubspace F (Fin 3 → F) 1) ↦ t ∈ A')
  set μB : ℝ := (B'.card : ℝ) / (Fintype.card (AffSubspace F (Fin 3 → F) 1) : ℝ)
  have hμB_pos : 0 < μB := div_pos hBposR (by rw [hcardB_tot]; positivity)
  have hp1_gt : 3 * gamma d <
      (∑ L ∈ B', (#(Finset.univ.filter fun t : Fin 3 → F ↦ t ∈ L.carrier ∧ t ∈ A') : ℝ)) /
        ((B'.card : ℝ) * (q : ℝ)) := by
    rw [lt_div_iff₀ (by positivity)]
    calc
      3 * gamma d * ((B'.card : ℝ) * (q : ℝ))
          = ∑ _L ∈ B', (3 * gamma d) * (q : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ < ∑ L ∈ B', (#(Finset.univ.filter fun t : Fin 3 → F ↦ t ∈ L.carrier ∧ t ∈ A') : ℝ) := by
            refine Finset.sum_lt_sum_of_nonempty hBne fun L hL ↦ ?_
            have hlt := (Finset.mem_filter.mp hL).2
            rwa [lt_div_iff₀ hqR] at hlt
  have hp2_le : (∑ t : Fin 3 → F,
        if #(B'.filter fun L ↦ t ∈ L.carrier) = 0 then (0 : ℝ)
        else (#(B'.filter fun L ↦ t ∈ L.carrier ∧ t ∈ A') : ℝ) /
          (#(B'.filter fun L ↦ t ∈ L.carrier) : ℝ)) /
      (Fintype.card (Fin 3 → F) : ℝ) ≤ 2 * gamma d := by
    have hcard3 : (Fintype.card (Fin 3 → F) : ℝ) = (q : ℝ) ^ 3 := by
      rw [Fintype.card_fun, Fintype.card_fin]; push_cast; rfl
    rw [hcard3]
    refine le_trans (div_le_div_of_nonneg_right ?_ (by positivity)) hA'_le
    calc
      ∑ t : Fin 3 → F,
          (if #(B'.filter fun L ↦ t ∈ L.carrier) = 0 then (0 : ℝ)
          else (#(B'.filter fun L ↦ t ∈ L.carrier ∧ t ∈ A') : ℝ) /
            (#(B'.filter fun L ↦ t ∈ L.carrier) : ℝ))
          ≤ ∑ t : Fin 3 → F, if t ∈ A' then (1 : ℝ) else 0 := by
            refine Finset.sum_le_sum fun t _ ↦ ?_
            by_cases ht : t ∈ A'
            · simp only [ht, ↓reduceIte]
              split_ifs with h0
              · exact zero_le_one
              · have hpos : (0 : ℝ) < (#(B'.filter fun L ↦ t ∈ L.carrier) : ℝ) := by
                  exact_mod_cast Nat.pos_of_ne_zero h0
                rw [div_le_one hpos]
                exact_mod_cast Finset.card_le_card fun L hL ↦ by
                  simp only [Finset.mem_filter] at hL ⊢; exact ⟨hL.1, hL.2.1⟩
            · simp only [ht, ↓reduceIte]
              split_ifs
              · exact le_rfl
              · simp
      _ = (A'.card : ℝ) := by
            rw [Finset.sum_boole]
            have : (Finset.univ.filter fun t : Fin 3 → F ↦ t ∈ A') = A' := by ext t; simp
            rw [this]
  have hdiff_lt : gamma d < (1 / Real.sqrt (q : ℝ)) / Real.sqrt μB := by
    have h1 := (le_abs_self _).trans hsamp
    have h2 : secondSingularValue (fun (x : Fin 3 → F) (L : AffSubspace F (Fin 3 → F) 1) ↦
          x ∈ L.carrier) (qNum q 3) / Real.sqrt μB <
        (1 / Real.sqrt (q : ℝ)) / Real.sqrt μB :=
      div_lt_div_of_pos_right hsv6 (Real.sqrt_pos.mpr hμB_pos)
    linarith
  have hsq : (gamma d) ^ 2 < 1 / ((q : ℝ) * μB) := by
    have h1 : (gamma d) ^ 2 < ((1 / Real.sqrt (q : ℝ)) / Real.sqrt μB) ^ 2 :=
      pow_lt_pow_left₀ hdiff_lt (le_of_lt hγpos) (by norm_num)
    have h2 : ((1 / Real.sqrt (q : ℝ)) / Real.sqrt μB) ^ 2 = 1 / ((q : ℝ) * μB) := by
      rw [div_pow, div_pow, one_pow, Real.sq_sqrt (le_of_lt hqR), Real.sq_sqrt (le_of_lt hμB_pos),
        div_div]
    rwa [h2] at h1
  have hμB_le : μB ≤ gamma d := by
    have hμB_lt : μB < 1 / ((q : ℝ) * (gamma d) ^ 2) := by
      rw [lt_div_iff₀ (by positivity)]
      have := (lt_div_iff₀ (by positivity : (0 : ℝ) < (q : ℝ) * μB)).mp hsq
      linarith
    have hbound : 1 / ((q : ℝ) * (gamma d) ^ 2) ≤ gamma d := by
      rw [div_le_iff₀ (by positivity), gamma_eq]
      have hqbigR : (2357947691 : ℝ) * (d : ℝ) ^ 9 < (q : ℝ) := by
        have hcast : ((2357947691 * d ^ 9 : ℕ) : ℝ) < (q : ℝ) := by exact_mod_cast hq_big
        simpa [Nat.cast_mul, Nat.cast_pow] using hcast
      have hden : (0 : ℝ) < (1000 * (d : ℝ) ^ 3) ^ 3 := by positivity
      have hrhs : 1 / (1000 * (d : ℝ) ^ 3) * ((q : ℝ) * (1 / (1000 * (d : ℝ) ^ 3)) ^ 2) =
          (q : ℝ) / ((1000 * (d : ℝ) ^ 3) ^ 3) := by ring
      rw [hrhs, le_div_iff₀ hden]
      have hpow : (1000 * (d : ℝ) ^ 3) ^ 3 = 1000000000 * (d : ℝ) ^ 9 := by ring
      rw [hpow]
      have hd9 : (0 : ℝ) < (d : ℝ) ^ 9 := by positivity
      linarith
    exact le_of_lt (hμB_lt.trans_le hbound)
  have hcardB_cast : (Fintype.card (AffSubspace F (Fin 3 → F) 1) : ℝ) =
      (q : ℝ) ^ 2 * (qNum q 3 : ℝ) := by
    rw [hcardB_tot]; push_cast; rfl
  have hres := (div_le_iff₀ (by rw [hcardB_cast]; positivity)).mp hμB_le
  rw [hcardB_cast] at hres
  exact hres

/-- If at most a `3 * gamma d` fraction of all affine lines `L` fail to be `3 * gamma d`-close
to a degree-`≤ d` polynomial, then for every injective tuple `β : Fin (d + 1) → F`,
`interpFailProb f β ≤ 3 * (d + 3) * gamma d`. -/
theorem interpFailProb_le_of_good_lines [Fintype F] [DecidableEq F] {n d : ℕ} (hn : 1 ≤ n)
    (f : (Fin n → F) → F) [∀ L : AffSubspace F (Fin n → F) 1, Fintype L.carrier]
    [DecidablePred fun L : AffSubspace F (Fin n → F) 1 ↦
      ¬ ∃ u : L.carrier → F, IsDegLeOnAffSubspace L.carrier d u ∧
        (#(Finset.univ.filter fun y : L.carrier ↦ f y.1 ≠ u y) : ℝ) / (Fintype.card F : ℝ) ≤
          3 * gamma d]
    (hlines :
      (#(Finset.univ.filter fun L : AffSubspace F (Fin n → F) 1 ↦
          ¬ ∃ u : L.carrier → F, IsDegLeOnAffSubspace L.carrier d u ∧
            (#(Finset.univ.filter fun y : L.carrier ↦ f y.1 ≠ u y) : ℝ) / (Fintype.card F : ℝ) ≤
              3 * gamma d) : ℝ) /
        (Fintype.card (AffSubspace F (Fin n → F) 1) : ℝ) ≤ 3 * gamma d)
    {β : Fin (d + 1) → F} (hβ_inj : Function.Injective β) :
    interpFailProb f β ≤ 3 * ((d : ℝ) + 3) * gamma d := by
  classical
  set q := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hqposR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  set M := Fintype.card (Fin n → F)
  have hM_eq : M = q ^ n := by dsimp only [M]; rw [Fintype.card_fun, Fintype.card_fin]
  have hMpos : 0 < M := by rw [hM_eq]; exact pow_pos (by omega) n
  have hMposR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hMpos
  have hsum_coeff : ∑ i : Fin (d + 1), lagrangeCoeffZero β i = 1 := by
    have h1 := eval_zero_eq_sum_lagrangeCoeffZero hβ_inj (p := (1 : Polynomial F)) (by simp)
    simpa using h1.symm
  have hzero_ok : ∀ y : Fin n → F, f y = interpEval f β y 0 := fun y ↦ by
    rw [interpEval_eq]
    simp only [smul_zero, add_zero, ← Finset.sum_mul, hsum_coeff, one_mul]
  let BadLines : Finset (AffSubspace F (Fin n → F) 1) :=
    Finset.univ.filter fun L ↦
      ¬ ∃ u : L.carrier → F, IsDegLeOnAffSubspace L.carrier d u ∧
        (#(Finset.univ.filter fun y : L.carrier ↦ f y.1 ≠ u y) : ℝ) / (q : ℝ) ≤ 3 * gamma d
  let FailPairs := Finset.univ.filter fun p : (Fin n → F) × (Fin n → F) ↦
    f p.1 ≠ interpEval f β p.1 p.2
  let NonZero := Finset.univ.filter fun p : (Fin n → F) × (Fin n → F) ↦ p.2 ≠ 0
  have hFail_sub : FailPairs ⊆ NonZero := by
    intro p hp
    simp only [FailPairs, NonZero, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    intro h0; exact hp (h0 ▸ hzero_ok p.1)
  let lineOf : (p : (Fin n → F) × (Fin n → F)) → p.2 ≠ 0 → AffSubspace F (Fin n → F) 1 :=
    fun p hp ↦ ⟨AffineSubspace.mk' p.1 (Submodule.span F {p.2}),
      ⟨p.1, AffineSubspace.self_mem_mk' _ _⟩,
      by rw [AffineSubspace.direction_mk', finrank_span_singleton hp]⟩
  have hfib_card : ∀ L : AffSubspace F (Fin n → F) 1,
      #(NonZero.filter fun p ↦ p.1 ∈ L.carrier ∧ p.2 ∈ L.carrier.direction) = q * (q - 1) := by
    intro L
    have hcardL : Fintype.card L.carrier = q := by
      simpa [Nat.card_eq_fintype_card, pow_one] using natCard_affSubspace_points L
    have hcardD : Fintype.card L.carrier.direction = q := by
      simpa [Nat.card_eq_fintype_card, L.direction_finrank_eq, pow_one] using
        Module.natCard_eq_pow_finrank (K := F) (V := L.carrier.direction)
    have hcardNz : Fintype.card {v : L.carrier.direction // v ≠ 0} = q - 1 := by
      have hc := Fintype.card_subtype_compl (fun v : L.carrier.direction ↦ v = 0)
      have h0 : Fintype.card {v : L.carrier.direction // v = 0} = 1 :=
        Fintype.card_eq_one_iff.mpr ⟨⟨0, rfl⟩, fun ⟨v, hv⟩ ↦ Subtype.ext hv⟩
      rw [hc, hcardD, h0]
    rw [← hcardNz, ← hcardL, ← Fintype.card_prod]
    refine Finset.card_bij
      (fun p hp ↦ (⟨p.1, (Finset.mem_filter.mp hp).2.1⟩,
        ⟨⟨p.2, (Finset.mem_filter.mp hp).2.2⟩,
          fun h0 ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
            (congrArg Subtype.val h0)⟩))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Prod.ext (congrArg (fun z ↦ z.1.1) h) (congrArg (fun z ↦ z.2.1.1) h))
      (fun q' _ ↦ ⟨(q'.1.1, q'.2.1.1), Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h0 ↦ q'.2.2 (Subtype.ext h0)⟩,
          q'.1.2, q'.2.1.2⟩, rfl⟩)
  have huniq : ∀ (p : (Fin n → F) × (Fin n → F)) (hp : p ∈ NonZero),
      ∀ L : AffSubspace F (Fin n → F) 1,
      (p.1 ∈ L.carrier ∧ p.2 ∈ L.carrier.direction) ↔
        L = lineOf p (Finset.mem_filter.mp hp).2 := by
    intro p hp L
    have hp2 : p.2 ≠ 0 := (Finset.mem_filter.mp hp).2
    constructor
    · rintro ⟨hy, hv⟩
      apply AffSubspace.ext
      rw [← AffineSubspace.mk'_eq hy]
      change AffineSubspace.mk' p.1 L.carrier.direction =
        AffineSubspace.mk' p.1 (Submodule.span F {p.2})
      congr 1
      exact (Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).mpr hv)
        (by rw [finrank_span_singleton hp2, L.direction_finrank_eq])).symm
    · rintro rfl
      refine ⟨AffineSubspace.self_mem_mk' _ _, ?_⟩
      change p.2 ∈ (AffineSubspace.mk' p.1 (Submodule.span F {p.2})).direction
      rw [AffineSubspace.direction_mk']
      exact Submodule.subset_span (Set.mem_singleton _)
  have htot_nz : (Fintype.card (AffSubspace F (Fin n → F) 1)) * (q * (q - 1)) = NonZero.card := by
    have hsum : NonZero.card = ∑ L : AffSubspace F (Fin n → F) 1,
        #(NonZero.filter fun p ↦ p.1 ∈ L.carrier ∧ p.2 ∈ L.carrier.direction) := by
      have h1 : ∀ p ∈ NonZero,
          (∑ L : AffSubspace F (Fin n → F) 1,
            if p.1 ∈ L.carrier ∧ p.2 ∈ L.carrier.direction then 1 else 0) = 1 := fun p hp ↦ by
        simp only [huniq p hp, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      calc
        NonZero.card = ∑ p ∈ NonZero, 1 := by simp
        _ = ∑ p ∈ NonZero, ∑ L : AffSubspace F (Fin n → F) 1,
              if p.1 ∈ L.carrier ∧ p.2 ∈ L.carrier.direction then 1 else 0 :=
            (Finset.sum_congr rfl h1).symm
        _ = ∑ L : AffSubspace F (Fin n → F) 1,
              ∑ p ∈ NonZero, if p.1 ∈ L.carrier ∧ p.2 ∈ L.carrier.direction then 1 else 0 :=
            Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun L _ ↦ (Finset.card_filter _ _).symm
    rw [hsum]
    simp_rw [hfib_card, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hFail_part : FailPairs.card = ∑ L : AffSubspace F (Fin n → F) 1,
      #(FailPairs.filter fun p ↦ p.1 ∈ L.carrier ∧ p.2 ∈ L.carrier.direction) := by
    have h1 : ∀ p ∈ FailPairs,
        (∑ L : AffSubspace F (Fin n → F) 1,
          if p.1 ∈ L.carrier ∧ p.2 ∈ L.carrier.direction then 1 else 0) = 1 := fun p hp ↦ by
      simp only [huniq p (hFail_sub hp), Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    calc
      FailPairs.card = ∑ p ∈ FailPairs, 1 := by simp
      _ = ∑ p ∈ FailPairs, ∑ L : AffSubspace F (Fin n → F) 1,
            if p.1 ∈ L.carrier ∧ p.2 ∈ L.carrier.direction then 1 else 0 :=
          (Finset.sum_congr rfl h1).symm
      _ = ∑ L : AffSubspace F (Fin n → F) 1,
            ∑ p ∈ FailPairs, if p.1 ∈ L.carrier ∧ p.2 ∈ L.carrier.direction then 1 else 0 :=
          Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun L _ ↦ (Finset.card_filter _ _).symm
  have hgood_bound : ∀ L : AffSubspace F (Fin n → F) 1, L ∉ BadLines →
      (#(FailPairs.filter fun p ↦ p.1 ∈ L.carrier ∧ p.2 ∈ L.carrier.direction) : ℝ) ≤
        ((q * (q - 1) : ℕ) : ℝ) * (3 * ((d : ℝ) + 2) * gamma d) := by
    intro L hL
    have hex : ∃ u : L.carrier → F, IsDegLeOnAffSubspace L.carrier d u ∧
        (#(Finset.univ.filter fun y : L.carrier ↦ f y.1 ≠ u y) : ℝ) / (q : ℝ) ≤ 3 * gamma d := by
      by_contra hnot
      exact hL (Finset.mem_filter.mpr ⟨Finset.mem_univ L, hnot⟩)
    obtain ⟨u, hu_deg, hu_close⟩ := hex
    obtain ⟨P, hPdeg, hPeval⟩ := (isDegLeOnAffSubspace_iff L.carrier d u).mp hu_deg
    set E := Finset.univ.filter fun y : L.carrier ↦ f y.1 ≠ u y
    have hE_le : (E.card : ℝ) ≤ 3 * gamma d * (q : ℝ) := (div_le_iff₀ hqposR).mp hu_close
    have hfail_cover : ∀ (p : (Fin n → F) × (Fin n → F)),
        p ∈ FailPairs.filter (fun p ↦ p.1 ∈ L.carrier ∧ p.2 ∈ L.carrier.direction) →
        (∃ h0 : p.1 ∈ L.carrier, (⟨p.1, h0⟩ : L.carrier) ∈ E) ∨
        ∃ i : Fin (d + 1), ∃ hi : p.1 + β i • p.2 ∈ L.carrier,
          (⟨p.1 + β i • p.2, hi⟩ : L.carrier) ∈ E := by
      intro p hp
      obtain ⟨hpF, hyL, hvL⟩ := Finset.mem_filter.mp hp
      have hneq := (Finset.mem_filter.mp hpF).2
      by_contra hnot
      push Not at hnot
      obtain ⟨h0, hi⟩ := hnot
      have hf0 : f p.1 = u ⟨p.1, hyL⟩ := by
        have hnotE := h0 hyL
        simp only [E, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnotE
        exact hnotE
      have hfi : ∀ i : Fin (d + 1), f (p.1 + β i • p.2) =
          u ⟨p.1 + β i • p.2, by
            simpa [add_comm] using
              AffineSubspace.vadd_mem_of_mem_direction (L.carrier.direction.smul_mem (β i) hvL) hyL⟩
                :=
        fun i ↦ by
          have hmem : p.1 + β i • p.2 ∈ L.carrier := by
            simpa [add_comm] using
              AffineSubspace.vadd_mem_of_mem_direction (L.carrier.direction.smul_mem (β i) hvL) hyL
          have hnotE := hi i hmem
          simp only [E, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnotE
          exact hnotE
      let poly : Polynomial F := P.restrictAffineLine p.1 p.2
      have hpoly_deg : poly.natDegree ≤ d :=
        (MvPolynomial.natDegree_restrictAffineLine_le P p.1 p.2).trans hPdeg
      have hpoly_0 : poly.eval 0 = f p.1 := by
        rw [MvPolynomial.eval_restrictAffineLine, zero_smul, add_zero, hPeval ⟨p.1, hyL⟩, hf0]
      have hpoly_i : ∀ i : Fin (d + 1), poly.eval (β i) = f (p.1 + β i • p.2) := fun i ↦ by
        have hmem : p.1 + β i • p.2 ∈ L.carrier := by
          simpa [add_comm] using
            AffineSubspace.vadd_mem_of_mem_direction (L.carrier.direction.smul_mem (β i) hvL) hyL
        rw [MvPolynomial.eval_restrictAffineLine, hPeval ⟨p.1 + β i • p.2, hmem⟩, ← hfi i]
      apply hneq
      rw [← hpoly_0, eval_zero_eq_sum_lagrangeCoeffZero hβ_inj hpoly_deg, interpEval_eq]
      exact Finset.sum_congr rfl fun i _ ↦ congrArg (lagrangeCoeffZero β i * ·) (hpoly_i i)
    let Shifted (c : F) : Finset ((Fin n → F) × (Fin n → F)) :=
      (NonZero.filter fun p ↦ p.1 ∈ L.carrier ∧ p.2 ∈ L.carrier.direction).filter fun p ↦
        ∃ h : p.1 + c • p.2 ∈ L.carrier, (⟨p.1 + c • p.2, h⟩ : L.carrier) ∈ E
    have hShift_card : ∀ c : F, (Shifted c).card = (q - 1) * E.card := fun c ↦ by
      have hcardD : Fintype.card L.carrier.direction = q := by
        simpa [Nat.card_eq_fintype_card, L.direction_finrank_eq, pow_one] using
          Module.natCard_eq_pow_finrank (K := F) (V := L.carrier.direction)
      have hcardNz : Fintype.card {v : L.carrier.direction // v ≠ 0} = q - 1 := by
        have hc := Fintype.card_subtype_compl (fun v : L.carrier.direction ↦ v = 0)
        have h0 : Fintype.card {v : L.carrier.direction // v = 0} = 1 :=
          Fintype.card_eq_one_iff.mpr ⟨⟨0, rfl⟩, fun ⟨v, hv⟩ ↦ Subtype.ext hv⟩
        rw [hc, hcardD, h0]
      rw [← hcardNz, ← Finset.card_univ, ← Finset.card_product]
      refine Finset.card_bij
        (fun p hp ↦
          (⟨⟨p.2, (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.2⟩,
            fun h0 ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).2
              (congrArg Subtype.val h0)⟩,
          ⟨p.1 + c • p.2, (Finset.mem_filter.mp hp).2.choose⟩))
        (fun p hp ↦ Finset.mem_product.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp hp).2.choose_spec⟩)
        (fun p₁ _ p₂ _ heq ↦ by
          have hv : p₁.2 = p₂.2 := congrArg (fun z ↦ z.1.1.1) heq
          have hy : p₁.1 + c • p₁.2 = p₂.1 + c • p₂.2 := congrArg (fun z ↦ z.2.1) heq
          rw [hv] at hy
          exact Prod.ext (add_right_cancel hy) hv)
        (fun z hz ↦ by
          have hyE : z.2 ∈ E := (Finset.mem_product.mp hz).2
          have hvL : z.1.1.1 ∈ L.carrier.direction := z.1.1.2
          have hyL : z.2.1 - c • z.1.1.1 ∈ L.carrier := by
            have hneg := L.carrier.direction.neg_mem (L.carrier.direction.smul_mem c hvL)
            simpa [sub_eq_add_neg, add_comm] using
              AffineSubspace.vadd_mem_of_mem_direction hneg z.2.2
          refine ⟨(z.2.1 - c • z.1.1.1, z.1.1.1), ?_, ?_⟩
          · refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h0 ↦ z.1.2 (Subtype.ext h0)⟩,
                hyL, hvL⟩, ?_⟩
            refine ⟨by simp [sub_add_cancel], ?_⟩
            convert hyE using 1
            exact Subtype.ext (sub_add_cancel z.2.1 _)
          · exact Prod.ext rfl (Subtype.ext (sub_add_cancel z.2.1 _)))
    have hsub_union : (FailPairs.filter fun p ↦ p.1 ∈ L.carrier ∧ p.2 ∈ L.carrier.direction) ⊆
        Shifted 0 ∪ Finset.univ.biUnion fun i : Fin (d + 1) ↦ Shifted (β i) := by
      intro p hp
      have hpN : p ∈ NonZero.filter fun p ↦ p.1 ∈ L.carrier ∧ p.2 ∈ L.carrier.direction := by
        have h := Finset.mem_filter.mp hp
        exact Finset.mem_filter.mpr ⟨hFail_sub h.1, h.2⟩
      rcases hfail_cover p hp with ⟨h0, h0E⟩ | ⟨i, hi, hiE⟩
      · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpN, ?_⟩)
        refine ⟨by simpa using h0, ?_⟩
        convert h0E using 1; exact Subtype.ext (by simp)
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
          Finset.mem_filter.mpr ⟨hpN, hi, hiE⟩⟩)
    have hcard_le : #(FailPairs.filter fun p ↦ p.1 ∈ L.carrier ∧ p.2 ∈ L.carrier.direction) ≤
        (d + 2) * ((q - 1) * E.card) := by
      calc
        #(FailPairs.filter fun p ↦ p.1 ∈ L.carrier ∧ p.2 ∈ L.carrier.direction)
            ≤ (Shifted 0 ∪ Finset.univ.biUnion fun i : Fin (d + 1) ↦ Shifted (β i)).card :=
              Finset.card_le_card hsub_union
        _ ≤ (Shifted 0).card + (Finset.univ.biUnion fun i : Fin (d + 1) ↦ Shifted (β i)).card :=
              Finset.card_union_le _ _
        _ ≤ (Shifted 0).card + ∑ i : Fin (d + 1), (Shifted (β i)).card :=
              Nat.add_le_add_left Finset.card_biUnion_le _
        _ = (q - 1) * E.card + (d + 1) * ((q - 1) * E.card) := by
              simp_rw [hShift_card, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                smul_eq_mul]
        _ = (d + 2) * ((q - 1) * E.card) := by ring
    have hcard_leR : (#(FailPairs.filter fun p ↦ p.1 ∈ L.carrier ∧ p.2 ∈ L.carrier.direction) :
        ℝ) ≤ ((d : ℝ) + 2) * (((q - 1 : ℕ) : ℝ) * (E.card : ℝ)) := by
      have hcast : ((#(FailPairs.filter fun p ↦ p.1 ∈ L.carrier ∧ p.2 ∈ L.carrier.direction) : ℕ) :
          ℝ) ≤ (((d + 2) * ((q - 1) * E.card) : ℕ) : ℝ) := by exact_mod_cast hcard_le
      simpa [Nat.cast_mul, Nat.cast_add] using hcast
    calc
      (#(FailPairs.filter fun p ↦ p.1 ∈ L.carrier ∧ p.2 ∈ L.carrier.direction) : ℝ)
          ≤ ((d : ℝ) + 2) * (((q - 1 : ℕ) : ℝ) * (E.card : ℝ)) := hcard_leR
      _ ≤ ((d : ℝ) + 2) * (((q - 1 : ℕ) : ℝ) * (3 * gamma d * (q : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE_le (Nat.cast_nonneg _))
              (by positivity)
      _ = ((q * (q - 1) : ℕ) : ℝ) * (3 * ((d : ℝ) + 2) * gamma d) := by
            push_cast; ring
  have hbad_bound : ∀ L : AffSubspace F (Fin n → F) 1,
      (#(FailPairs.filter fun p ↦ p.1 ∈ L.carrier ∧ p.2 ∈ L.carrier.direction) : ℝ) ≤
        ((q * (q - 1) : ℕ) : ℝ) := fun L ↦ by
    rw [← hfib_card L]
    exact_mod_cast Finset.card_le_card fun p hp ↦ by
      have h := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨hFail_sub h.1, h.2⟩
  set NL := Fintype.card (AffSubspace F (Fin n → F) 1)
  have hNL_pos : 0 < NL := by
    rw [show NL = Fintype.card (AffSubspace F (Fin n → F) 1) from rfl, card_affSubspace]
    exact Nat.mul_pos (pow_pos (by omega) _)
      (card_linSubspace_pos (by rw [Module.finrank_fin_fun]; omega))
  have hNL_posR : (0 : ℝ) < (NL : ℝ) := by exact_mod_cast hNL_pos
  have hBad_card_le : (BadLines.card : ℝ) ≤ 3 * gamma d * (NL : ℝ) := by
    have h1 : (BadLines.card : ℝ) / (NL : ℝ) ≤ 3 * gamma d := by
      dsimp only [BadLines]; convert hlines
    exact (div_le_iff₀ hNL_posR).mp h1
  have hFail_tot : (FailPairs.card : ℝ) ≤
      ((NL * (q * (q - 1)) : ℕ) : ℝ) * (3 * ((d : ℝ) + 3) * gamma d) := by
    have hpartR : (FailPairs.card : ℝ) = ∑ L : AffSubspace F (Fin n → F) 1,
        (#(FailPairs.filter fun p ↦ p.1 ∈ L.carrier ∧ p.2 ∈ L.carrier.direction) : ℝ) := by
      exact_mod_cast hFail_part
    rw [hpartR]
    calc
      ∑ L : AffSubspace F (Fin n → F) 1,
          (#(FailPairs.filter fun p ↦ p.1 ∈ L.carrier ∧ p.2 ∈ L.carrier.direction) : ℝ)
          ≤ ∑ L : AffSubspace F (Fin n → F) 1,
              ((if L ∈ BadLines then ((q * (q - 1) : ℕ) : ℝ) else 0) +
                ((q * (q - 1) : ℕ) : ℝ) * (3 * ((d : ℝ) + 2) * gamma d)) := by
            refine Finset.sum_le_sum fun L _ ↦ ?_
            by_cases hL : L ∈ BadLines
            · simp only [hL, ↓reduceIte]
              have hnn : 0 ≤ ((q * (q - 1) : ℕ) : ℝ) * (3 * ((d : ℝ) + 2) * gamma d) := by
                have hγ : 0 ≤ gamma d := by rw [gamma_eq]; positivity
                positivity
              linarith [hbad_bound L]
            · simp only [hL, ↓reduceIte, zero_add]
              exact hgood_bound L hL
      _ = (BadLines.card : ℝ) * ((q * (q - 1) : ℕ) : ℝ) +
            (NL : ℝ) * (((q * (q - 1) : ℕ) : ℝ) * (3 * ((d : ℝ) + 2) * gamma d)) := by
            rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
              Finset.sum_const, Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul]
      _ ≤ (3 * gamma d * (NL : ℝ)) * ((q * (q - 1) : ℕ) : ℝ) +
            (NL : ℝ) * (((q * (q - 1) : ℕ) : ℝ) * (3 * ((d : ℝ) + 2) * gamma d)) := by
            gcongr
      _ = ((NL * (q * (q - 1)) : ℕ) : ℝ) * (3 * ((d : ℝ) + 3) * gamma d) := by
            push_cast; ring
  have hNZ_le : ((NL * (q * (q - 1)) : ℕ) : ℝ) ≤ (M : ℝ) ^ 2 := by
    rw [htot_nz]
    have hle : NonZero.card ≤ M * M := by
      calc NonZero.card ≤ (Finset.univ : Finset ((Fin n → F) × (Fin n → F))).card :=
            Finset.card_le_univ _
        _ = M * M := by rw [Finset.card_univ, Fintype.card_prod]
    rw [sq]; exact_mod_cast hle
  have hfail_eq : interpFailProb f β = (FailPairs.card : ℝ) / ((M : ℝ) ^ 2) := by
    rw [interpFailProb_eq]
  rw [hfail_eq, div_le_iff₀ (sq_pos_of_pos hMposR)]
  have hγnn : 0 ≤ gamma d := by rw [gamma_eq]; positivity
  calc
    (FailPairs.card : ℝ)
        ≤ ((NL * (q * (q - 1)) : ℕ) : ℝ) * (3 * ((d : ℝ) + 3) * gamma d) := hFail_tot
    _ ≤ (M : ℝ) ^ 2 * (3 * ((d : ℝ) + 3) * gamma d) :=
          mul_le_mul_of_nonneg_right hNZ_le (by positivity)
    _ = 3 * ((d : ℝ) + 3) * gamma d * (M : ℝ) ^ 2 := by ring

end LineSampling

end Papers.arxiv_2211_09341
