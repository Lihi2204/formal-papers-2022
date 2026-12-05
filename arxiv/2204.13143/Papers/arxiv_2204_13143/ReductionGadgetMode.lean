module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hannah Miller Hillberg, Erik Krohn, Alex
   Pahlow, "On the Complexity of Half-Guarding Monotone Polygons", arXiv:2204.13143,
   https://arxiv.org/abs/2204.13143. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_13143.ReductionForcing
public import Papers.arxiv_2204_13143.ReductionCompletenessBand2
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Intra-Gadget Binary Mode Decomposition (`arXiv:2204.13143`)

Proves that in every variable gadget `(r, k)` of a budget-sized half-guard cover, the two
forced slot guards `g1(r, k)` and `g2(r, k)` are the only guards in the polygon that can see
the internal pockets `pE(r, k)` and `pG(r, k)`, and they exclusively partition them into either
TRUE-mode (`g1` sees `pG`, `g2` sees `pE`, neither sees `pF`) or FALSE-mode (`g1` sees `pE`,
`g2` sees `pG`, `g1` sees neither `pD` nor `pF`).

## Main results

* `Papers.arxiv_2204_13143.gad_internal_slope_bounds`: uniform bounds on internal gadget slopes.
* `Papers.arxiv_2204_13143.forced_g1_g2_binary`: binary T-mode / F-mode classification of
  `(g1(r, k), g2(r, k))`.

## References

* Hannah Miller Hillberg, Erik Krohn, Alex Pahlow, *On the Complexity of Half-Guarding Monotone
  Polygons*, arXiv:2204.13143, Section 3.
-/

namespace Papers.arxiv_2204_13143

open Cslib.Logic.PL

public section

/-- Exact slope bounds for `pE`, `pI`, `pH`, `pG` inside gadget `(r, k)`. -/
theorem gad_internal_slope_bounds {n r k : ℕ} {ψ : CNF ℕ} (hn : 1 ≤ n) (hk : k < n) :
    10 * (n : ℝ) ≤ gadSE n k ∧ gadSE n k ≤ 11 * (n : ℝ) ∧
    5999 * (n : ℝ) ^ 2 ≤ gadSI n ψ r k ∧ gadSI n ψ r k ≤ 6000 * (n : ℝ) ^ 2 ∧
    3 * (n : ℝ) ≤ gadSG n ψ r k ∧ gadSG n ψ r k ≤ 4 * (n : ℝ) := by
  have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hdt := gadDT_bounds (ψ := ψ) (r := r) hn hk
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [gadSE_eq, gadYv1_eq, gadYv11_eq]
    rw [le_div_iff₀ (by linarith only [h1])]; nlinarith only [h1]
  · simp only [gadSE_eq, gadYv1_eq, gadYv11_eq]
    rw [div_le_iff₀ (by linarith only [h1])]; nlinarith only [h1]
  · simp only [gadSI_eq, gadYv1_eq, gadYT_eq]; nlinarith only [hdt.2, h1]
  · simp only [gadSI_eq, gadYv1_eq, gadYT_eq]; linarith only [hdt.1]
  · simp only [gadSG_eq, gadYv7_eq, gadYT_eq]; rw [le_div_iff₀ (by linarith only [h1])]
    nlinarith only [hdt.2, h1]
  · simp only [gadSG_eq, gadYv7_eq, gadYT_eq]; rw [div_le_iff₀ (by linarith only [h1])]
    nlinarith only [hdt.1, h1]

/-- Any point `g ∈ region` with `gadBx n r 0 + 1 ≤ g 0 ≤ gadBx n r (n - 1) + 900 * n + 2 * η`
satisfies `yLoc r (g 1) ≤ -10000 * n ^ 2`. -/
theorem round_gadget_zone_yLoc_le {n r : ℕ} {ψ : CNF ℕ} (hn : 1 ≤ n) (hm : 1 ≤ ψ.length)
    (hr : r < ψ.length) {g : EuclideanSpace ℝ (Fin 2)}
    (hg : g ∈ (redChains n ψ hn hm).region)
    (hg1 : gadBx n r 0 + 1 ≤ g 0)
    (hg2 : g 0 ≤ gadBx n r (n - 1) + 900 * (n : ℝ) + 2 * (redEta n : ℝ)) :
    yLoc r (g 1) ≤ -10000 * (n : ℝ) ^ 2 := by
  have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hη0 := redEta_pos hn
  have hη1 := redEta_le hn
  have hC3 := xC3R_eq (n := n) (r := r) hn
  have hE := roundEndX_ge_xC3R (n := n) (m := ψ.length) (r := r) hn
  have hbx0 := gadBx_eq (n := n) (r := r) (k := 0) (by omega)
  simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero] at hbx0
  have hbxL := gadBx_eq (n := n) (r := r) (k := n - 1) (by omega)
  have hsub : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by rw [Nat.cast_sub hn]; push_cast; ring
  have hmem0 : (gadBx n r 0 + 1, yLoc r (gadYv1 n 0)) ∈ roundOppCh n ψ hn hm r :=
    mem_roundOppCh_of_roundOpp hn hm hr (gadgetOpp_vertices_mem_roundOpp (by omega)).1
  have hmemL : (gadBx n r (n - 1) + 900 * (n : ℝ) + 2 * (redEta n : ℝ),
      yLoc r (gadYv7 n (n - 1))) ∈ roundOppCh n ψ hn hm r := by
    have hlist := gadgetOpp_map_eq n ψ r (n - 1); dsimp only at hlist
    have hmL : (gadBx n r (n - 1) + 900 * (n : ℝ) + 2 * (redEta n : ℝ),
        yLoc r (gadYv7 n (n - 1))) ∈ (gadgetOppQ n ψ r (n - 1)).map qToR := by
      rw [hlist]; simp
    rw [List.mem_map] at hmL; rcases hmL with ⟨z, hz, hzeq⟩
    exact hzeq ▸ mem_roundOppCh_of_roundOpp hn hm hr (mem_roundOpp_of_gadgetOpp (by omega) hz)
  refine evalOpp_le hn hm hg hmem0 hmemL hg1 hg2 fun w hw hw1 hw2 ↦ ?_
  have hw_gtP : (redPOf n r : ℝ) < w.1 := by nlinarith only [hw1, hbx0, h1]
  have hw_ltE : w.1 < roundEndX n ψ.length r := by
    nlinarith only [hw2, hbxL, hsub, hC3, hE, hη1, h1]
  rcases mem_roundOpp_in_gadget (mem_roundOpp_of_roundOppCh hn hm hr hw hw_gtP hw_ltE) with
      ha | ⟨j, hj, hm'⟩
  · have hba := (anchorOpp_pairwise_and_bounds (r := r) hn).2 w ha
    exfalso; nlinarith only [hw1, hba.2.1, hbx0, hη1, h1]
  · exact gadgetOpp_y_le_neg10000 hn hj hm'

/-- Only `guardOf (.g1 r k)` or `guardOf (.g2 r k)` can see `pE(r, k)` or `pG(r, k)`. -/
private theorem only_g1_g2_see_pE_or_pG {n : ℕ} {ψ : CNF ℕ} {hn : 1 ≤ n} {hm : 1 ≤ ψ.length}
    {G : Finset (EuclideanSpace ℝ (Fin 2))} (fc : ForcedCover hn hm G)
    (r : Fin ψ.length) (k : Fin n) (s : RedSlot n ψ.length)
    (hsees : HalfSees (redChains n ψ hn hm).toSimplePolygon (fc.guardOf s) (redPtE n r.1 k.1) ∨
      HalfSees (redChains n ψ hn hm).toSimplePolygon (fc.guardOf s) (redPtG n ψ r.1 k.1)) :
    s = .g1 r k ∨ s = .g2 r k := by
  have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hH := redH_cast n
  have hSP := redSPin_cast hn
  have hη0 := redEta_pos hn
  have hη1 := redEta_le hn
  have hbx := gadBx_eq (n := n) (r := r.1) k.2
  have hbx0 := gadBx_eq (n := n) (r := r.1) (k := 0) (by omega)
  simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero] at hbx0
  have hby := gadBy0_bounds hn k.2
  have hsl := gad_internal_slope_bounds (ψ := ψ) (r := r.1) hn k.2
  have hgb := fc.x_bounds s
  have hgy := fc.guardOf_y_bounds s r.1
  set g := fc.guardOf s
  have hx_range : gadBx n r.1 k.1 - 1000 * (n : ℝ) < g 0 ∧
      g 0 ≤ gadBx n r.1 k.1 + 900 * (n : ℝ) + (redEta n : ℝ) := by
    rcases hsees with hE | hG
    · have hvE := (gadgetMain_vertices_mem_roundMain (n := n) (ψ := ψ) (r := r.1) k.2).2.2.1
      have hpk := halfSees_main_pocket_imp hn hm r.2 hη0 hvE hE
      refine ⟨?_, by linarith only [hpk.1, h1]⟩
      by_contra hle; push Not at hle
      have hge := hpk.2 (by linarith only [hle, h1])
      have hdx_ge : 1600 * (n : ℝ) - 1 ≤ gadBx n r.1 k.1 + 600 * (n : ℝ) - 1 - g 0 := by
        linarith only [hle]
      have hm1 := mul_le_mul_of_nonneg_right hsl.1 (by linarith only [hdx_ge, h1])
      have hy_ge : -(redH n : ℝ) + 15000 * (n : ℝ) ^ 2 ≤ yLoc r.1 (g 1) := by
        simp only [gadYv11_eq] at hge; nlinarith only [hge, hm1, hdx_ge, hby.1, h1]
      by_cases hg_left : g 0 < gadBx n r.1 0 + 1
      · by_cases hgP : g 0 ≤ (redPOf n r.1 : ℝ) + 100 * (n : ℝ)
        · have hk0 : (0 : ℝ) ≤ (k.1 : ℝ) := Nat.cast_nonneg _
          have hdx2 : 18000 * (n : ℝ) ^ 2 ≤ gadBx n r.1 k.1 + 600 * (n : ℝ) - 1 - g 0 := by
            nlinarith only [hgP, hbx, hk0, h1]
          have hm2 := mul_le_mul hsl.1 hdx2 (by positivity)
            (by linarith only [hsl.1, h1] : 0 ≤ gadSE n k.1)
          have h1sq : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [h1]
          have h1cu : 180000 * (n : ℝ) ^ 2 ≤ 10 * (n : ℝ) * (18000 * (n : ℝ) ^ 2) := by
            nlinarith only [h1, h1sq]
          simp only [gadYv11_eq] at hge; nlinarith only [hge, hm2, h1cu, hby.1, hgy.2, hH, h1]
        · -- `P_r + 100*n < g 0 < bx(r, 0) + 1`: only possible slot is `s = .g1 r 0`!
          push Not at hgP
          have hbx_ge0 : gadBx n r.1 0 - 1 ≤ g 0 → s = .g1 r ⟨0, by omega⟩ := by
            intro hge0
            cases s with
            | left =>
              have hX0 := redX0_cast n; have hPr : 0 ≤ (redPOf n r.1 : ℝ) := by
                rw [redPOf_cast, hSP]; positivity
              simp only [slotHi_eq] at hgb; exfalso
              nlinarith only [hge0, hgb.2, hbx0, hPr, hX0, h1]
            | start v =>
              have hXv := redXOf_bounds v.2; have hPr : 0 ≤ (redPOf n r.1 : ℝ) := by
                rw [redPOf_cast, hSP]; positivity
              simp only [slotHi_eq] at hgb
              exfalso; nlinarith only [hge0, hgb.2, hbx0, hPr, hXv.1, hη1, h1]
            | anc r' =>
              simp only [slotLo_eq, slotHi_eq] at hgb
              rcases le_or_gt r'.1 r.1 with hle' | hgt'
              · have hPr : (redPOf n r'.1 : ℝ) ≤ (redPOf n r.1 : ℝ) := by
                  rw [redPOf_cast, redPOf_cast]
                  have : (r'.1 : ℝ) ≤ (r.1 : ℝ) := by exact_mod_cast hle'
                  nlinarith only [this, hSP, h1]
                exfalso; nlinarith only [hge0, hgb.2, hbx0, hPr, hη1, h1]
              · have hstep : (redPOf n r.1 : ℝ) + (redSPin n : ℝ) ≤ (redPOf n r'.1 : ℝ) := by
                  rw [redPOf_cast, redPOf_cast]
                  have : (r.1 : ℝ) + 1 ≤ (r'.1 : ℝ) := by exact_mod_cast hgt'
                  nlinarith only [this, hSP, h1]
                exfalso; nlinarith only [hg_left, hgb.1, hstep, hbx0, hSP, h1]
            | g1 r' j =>
              have hbx' := gadBx_eq (n := n) (r := r'.1) j.2
              simp only [slotLo_eq, slotHi_eq] at hgb
              have hr_eq : r' = r := by
                rcases lt_trichotomy r'.1 r.1 with hlt' | heq | hgt'
                · have hstep : (redPOf n r'.1 : ℝ) + (redSPin n : ℝ) ≤ (redPOf n r.1 : ℝ) := by
                    rw [redPOf_cast, redPOf_cast]
                    have : (r'.1 : ℝ) + 1 ≤ (r.1 : ℝ) := by exact_mod_cast hlt'
                    nlinarith only [this, hSP, h1]
                  have hj_le : (j.1 : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast j.2
                  exfalso; nlinarith only [hge0, hgb.2, hstep, hbx0, hbx', hj_le, hSP, hη1, h1]
                · exact Fin.ext heq
                · have hstep : (redPOf n r.1 : ℝ) + (redSPin n : ℝ) ≤ (redPOf n r'.1 : ℝ) := by
                    rw [redPOf_cast, redPOf_cast]
                    have : (r.1 : ℝ) + 1 ≤ (r'.1 : ℝ) := by exact_mod_cast hgt'
                    nlinarith only [this, hSP, h1]
                  have hj0 : (0 : ℝ) ≤ (j.1 : ℝ) := Nat.cast_nonneg _
                  exfalso; nlinarith only [hg_left, hgb.1, hstep, hbx0, hbx', hj0, hSP, h1]
              subst hr_eq
              have hj0 : j.1 = 0 := by
                by_contra hne
                have : (1 : ℝ) ≤ (j.1 : ℝ) := by exact_mod_cast (by omega : 1 ≤ j.1)
                nlinarith only [hg_left, hgb.1, hbx0, hbx', this, h1]
              congr 1; exact Fin.ext hj0
            | g2 r' j =>
              have hbx' := gadBx_eq (n := n) (r := r'.1) j.2
              simp only [slotLo_eq, slotHi_eq] at hgb
              rcases lt_or_ge r'.1 r.1 with hlt' | hge'
              · have hstep : (redPOf n r'.1 : ℝ) + (redSPin n : ℝ) ≤ (redPOf n r.1 : ℝ) := by
                  rw [redPOf_cast, redPOf_cast]
                  have : (r'.1 : ℝ) + 1 ≤ (r.1 : ℝ) := by exact_mod_cast hlt'
                  nlinarith only [this, hSP, h1]
                have hj_le : (j.1 : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast j.2
                exfalso; nlinarith only [hge0, hgb.2, hstep, hbx0, hbx', hj_le, hSP, hη1, h1]
              · have hPr : (redPOf n r.1 : ℝ) ≤ (redPOf n r'.1 : ℝ) := by
                  rw [redPOf_cast, redPOf_cast]
                  have : (r.1 : ℝ) ≤ (r'.1 : ℝ) := by exact_mod_cast hge'
                  nlinarith only [this, hSP, h1]
                have hj0 : (0 : ℝ) ≤ (j.1 : ℝ) := Nat.cast_nonneg _
                exfalso; nlinarith only [hg_left, hgb.1, hPr, hbx0, hbx', hj0, h1]
          by_cases hge0 : gadBx n r.1 0 - 1 ≤ g 0
          · have hs0 := hbx_ge0 hge0; subst hs0
            have hu0 := (gadgetOpp_vertices_mem_roundOpp (n := n) (ψ := ψ) (r := r.1)
              (by omega : 0 < n)).1
            have hpkI := halfSees_opp_pocket_imp hn hm r.2 hη0 hu0
              (fc.sees_target (.g1 r ⟨0, by omega⟩))
            have hle_y := hpkI.2 hg_left
            have hs0 := gad_internal_slope_bounds (ψ := ψ) (r := r.1) hn (by omega : 0 < n)
            have hby0 := gadBy0_bounds hn (by omega : 0 < n)
            have hnn := mul_nonneg (by nlinarith only [hs0.2.2.1, h1] : 0 ≤ gadSI n ψ r.1 0)
              (sub_pos.mpr hg_left).le
            simp only [gadYv1_eq] at hle_y; nlinarith only [hy_ge, hle_y, hnn, hby0.2, h1]
          · push Not at hge0
            -- `P_r + 100*n < g 0 < bx(r, 0) - 1`: impossible for ANY slot `s`!
            cases s with
            | left =>
              have hX0 := redX0_cast n; have hPr : 0 ≤ (redPOf n r.1 : ℝ) := by
                rw [redPOf_cast, hSP]; positivity
              simp only [slotHi_eq] at hgb; nlinarith only [hgP, hgb.2, hPr, hX0, h1]
            | start v =>
              have hXv := redXOf_bounds v.2; have hPr : 0 ≤ (redPOf n r.1 : ℝ) := by
                rw [redPOf_cast, hSP]; positivity
              simp only [slotHi_eq] at hgb; nlinarith only [hgP, hgb.2, hPr, hXv.1, hη1, h1]
            | anc r' =>
              simp only [slotLo_eq, slotHi_eq] at hgb
              rcases le_or_gt r'.1 r.1 with hle' | hgt'
              · have hPr : (redPOf n r'.1 : ℝ) ≤ (redPOf n r.1 : ℝ) := by
                  rw [redPOf_cast, redPOf_cast]
                  have : (r'.1 : ℝ) ≤ (r.1 : ℝ) := by exact_mod_cast hle'
                  nlinarith only [this, hSP, h1]
                linarith only [hgP, hgb.2, hPr, hη1, h1]
              · have hstep : (redPOf n r.1 : ℝ) + (redSPin n : ℝ) ≤ (redPOf n r'.1 : ℝ) := by
                  rw [redPOf_cast, redPOf_cast]
                  have : (r.1 : ℝ) + 1 ≤ (r'.1 : ℝ) := by exact_mod_cast hgt'
                  nlinarith only [this, hSP, h1]
                nlinarith only [hge0, hgb.1, hstep, hbx0, hSP, h1]
            | g1 r' j | g2 r' j =>
              have hbx' := gadBx_eq (n := n) (r := r'.1) j.2
              simp only [slotLo_eq, slotHi_eq] at hgb
              rcases lt_or_ge r'.1 r.1 with hlt' | hge'
              · have hstep : (redPOf n r'.1 : ℝ) + (redSPin n : ℝ) ≤ (redPOf n r.1 : ℝ) := by
                  rw [redPOf_cast, redPOf_cast]
                  have : (r'.1 : ℝ) + 1 ≤ (r.1 : ℝ) := by exact_mod_cast hlt'
                  nlinarith only [this, hSP, h1]
                have hj_le : (j.1 : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast j.2
                nlinarith only [hgP, hgb.2, hstep, hbx', hj_le, hSP, hη1, h1]
              · have hPr : (redPOf n r.1 : ℝ) ≤ (redPOf n r'.1 : ℝ) := by
                  rw [redPOf_cast, redPOf_cast]
                  have : (r.1 : ℝ) ≤ (r'.1 : ℝ) := by exact_mod_cast hge'
                  nlinarith only [this, hSP, h1]
                have hj0 : (0 : ℝ) ≤ (j.1 : ℝ) := Nat.cast_nonneg _
                nlinarith only [hge0, hgb.1, hPr, hbx0, hbx', hj0, h1]
      · -- `bx(r, 0) + 1 ≤ g 0 ≤ bx(r, k) - 1000*n`: bounded by `round_gadget_zone_yLoc_le`
        push Not at hg_left
        have hbxL := gadBx_eq (n := n) (r := r.1) (k := n - 1) (by omega)
        have hk_leL : (k.1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : k.1 ≤ n - 1)
        have hg_ub : g 0 ≤ gadBx n r.1 (n - 1) + 900 * (n : ℝ) + 2 * (redEta n : ℝ) := by
          nlinarith only [hle, hbx, hbxL, hk_leL, hη0, h1]
        have hy_le := round_gadget_zone_yLoc_le hn hm r.2 (fc.guardOf_mem_region s) hg_left hg_ub
        nlinarith only [hy_ge, hy_le, hH, h1]
    · have huG := (gadgetOpp_vertices_mem_roundOpp (n := n) (ψ := ψ) (r := r.1) k.2).2.2.2.2.2.1
      have hpk := halfSees_opp_pocket_imp hn hm r.2 hη0 huG hG
      refine ⟨?_, hpk.1⟩
      by_contra hle; push Not at hle
      have h2' := hpk.2 (by linarith only [hle, h1])
      have hdx_ge : 1900 * (n : ℝ) ≤ gadBx n r.1 k.1 + 900 * (n : ℝ) - g 0 := by linarith only [hle]
      have hm1 := mul_le_mul_of_nonneg_right hsl.2.2.2.2.1 (by linarith only [hdx_ge, h1])
      simp only [gadYv7_eq] at h2'
      nlinarith only [h2', hm1, hdx_ge, hgy.1, hby.2, h1]
  cases s with
  | left =>
    have hX0 := redX0_cast n
    have hPr : 0 ≤ (redPOf n r.1 : ℝ) := by rw [redPOf_cast, hSP]; positivity
    have hk0 : (0 : ℝ) ≤ (k.1 : ℝ) := Nat.cast_nonneg _
    simp only [slotHi_eq] at hgb; nlinarith only [hx_range.1, hgb.2, hbx, hPr, hk0, hX0, h1]
  | start v =>
    have hXv := redXOf_bounds v.2
    have hPr : 0 ≤ (redPOf n r.1 : ℝ) := by rw [redPOf_cast, hSP]; positivity
    have hk0 : (0 : ℝ) ≤ (k.1 : ℝ) := Nat.cast_nonneg _
    simp only [slotHi_eq] at hgb; nlinarith only [hx_range.1, hgb.2, hbx, hPr, hk0, hXv.1, hη1, h1]
  | anc r' =>
    simp only [slotLo_eq, slotHi_eq] at hgb
    rcases le_or_gt r'.1 r.1 with hle | hgt
    · have hPr : (redPOf n r'.1 : ℝ) ≤ (redPOf n r.1 : ℝ) := by
        rw [redPOf_cast, redPOf_cast]
        have : (r'.1 : ℝ) ≤ (r.1 : ℝ) := by exact_mod_cast hle
        nlinarith only [this, hSP, h1]
      have hk0 : (0 : ℝ) ≤ (k.1 : ℝ) := Nat.cast_nonneg _
      exfalso; nlinarith only [hx_range.1, hgb.2, hbx, hPr, hk0, hη1, h1]
    · have hstep : (redPOf n r.1 : ℝ) + (redSPin n : ℝ) ≤ (redPOf n r'.1 : ℝ) := by
        rw [redPOf_cast, redPOf_cast]
        have : (r.1 : ℝ) + 1 ≤ (r'.1 : ℝ) := by exact_mod_cast hgt
        nlinarith only [this, hSP, h1]
      have hk_le : (k.1 : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast k.2
      exfalso; nlinarith only [hx_range.2, hgb.1, hstep, hbx, hk_le, hSP, hη1, h1]
  | g1 r' j =>
    have hbx' := gadBx_eq (n := n) (r := r'.1) j.2
    simp only [slotLo_eq, slotHi_eq] at hgb
    have hr_eq : r' = r := by
      rcases lt_trichotomy r'.1 r.1 with hlt | heq | hgt
      · have hstep : (redPOf n r'.1 : ℝ) + (redSPin n : ℝ) ≤ (redPOf n r.1 : ℝ) := by
          rw [redPOf_cast, redPOf_cast]
          have : (r'.1 : ℝ) + 1 ≤ (r.1 : ℝ) := by exact_mod_cast hlt
          nlinarith only [this, hSP, h1]
        have hj_le : (j.1 : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast j.2
        have hk0 : (0 : ℝ) ≤ (k.1 : ℝ) := Nat.cast_nonneg _
        exfalso; nlinarith only [hx_range.1, hgb.2, hstep, hbx, hbx', hj_le, hk0, hSP, hη1, h1]
      · exact Fin.ext heq
      · have hstep : (redPOf n r.1 : ℝ) + (redSPin n : ℝ) ≤ (redPOf n r'.1 : ℝ) := by
          rw [redPOf_cast, redPOf_cast]
          have : (r.1 : ℝ) + 1 ≤ (r'.1 : ℝ) := by exact_mod_cast hgt
          nlinarith only [this, hSP, h1]
        have hk_le : (k.1 : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast k.2
        have hj0 : (0 : ℝ) ≤ (j.1 : ℝ) := Nat.cast_nonneg _
        exfalso; nlinarith only [hx_range.2, hgb.1, hstep, hbx, hbx', hk_le, hj0, hSP, hη1, h1]
    subst hr_eq
    have hj_eq : j = k := by
      rcases lt_trichotomy j.1 k.1 with hlt | heq | hgt
      · have : (j.1 : ℝ) + 1 ≤ (k.1 : ℝ) := by exact_mod_cast hlt
        exfalso; nlinarith only [hx_range.1, hgb.2, hbx, hbx', this, hη1, h1]
      · exact Fin.ext heq
      · have : (k.1 : ℝ) + 1 ≤ (j.1 : ℝ) := by exact_mod_cast hgt
        exfalso; nlinarith only [hx_range.2, hgb.1, hbx, hbx', this, hη1, h1]
    subst hj_eq; exact Or.inl rfl
  | g2 r' j =>
    have hbx' := gadBx_eq (n := n) (r := r'.1) j.2
    simp only [slotLo_eq, slotHi_eq] at hgb
    have hr_eq : r' = r := by
      rcases lt_trichotomy r'.1 r.1 with hlt | heq | hgt
      · have hstep : (redPOf n r'.1 : ℝ) + (redSPin n : ℝ) ≤ (redPOf n r.1 : ℝ) := by
          rw [redPOf_cast, redPOf_cast]
          have : (r'.1 : ℝ) + 1 ≤ (r.1 : ℝ) := by exact_mod_cast hlt
          nlinarith only [this, hSP, h1]
        have hj_le : (j.1 : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast j.2
        have hk0 : (0 : ℝ) ≤ (k.1 : ℝ) := Nat.cast_nonneg _
        exfalso; nlinarith only [hx_range.1, hgb.2, hstep, hbx, hbx', hj_le, hk0, hSP, hη1, h1]
      · exact Fin.ext heq
      · have hstep : (redPOf n r.1 : ℝ) + (redSPin n : ℝ) ≤ (redPOf n r'.1 : ℝ) := by
          rw [redPOf_cast, redPOf_cast]
          have : (r.1 : ℝ) + 1 ≤ (r'.1 : ℝ) := by exact_mod_cast hgt
          nlinarith only [this, hSP, h1]
        have hk_le : (k.1 : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast k.2
        have hj0 : (0 : ℝ) ≤ (j.1 : ℝ) := Nat.cast_nonneg _
        exfalso; nlinarith only [hx_range.2, hgb.1, hstep, hbx, hbx', hk_le, hj0, hSP, hη1, h1]
    subst hr_eq
    have hj_eq : j = k := by
      rcases lt_trichotomy j.1 k.1 with hlt | heq | hgt
      · have : (j.1 : ℝ) + 1 ≤ (k.1 : ℝ) := by exact_mod_cast hlt
        exfalso; nlinarith only [hx_range.1, hgb.2, hbx, hbx', this, hη1, h1]
      · exact Fin.ext heq
      · have : (k.1 : ℝ) + 1 ≤ (j.1 : ℝ) := by exact_mod_cast hgt
        exfalso; nlinarith only [hx_range.2, hgb.1, hbx, hbx', this, hη1, h1]
    subst hj_eq; exact Or.inr rfl

/-- Binary T-mode / F-mode classification of `(g1(r, k), g2(r, k))` inside gadget `(r, k)`. -/
theorem forced_g1_g2_binary {n : ℕ} {ψ : CNF ℕ} {hn : 1 ≤ n} {hm : 1 ≤ ψ.length}
    {G : Finset (EuclideanSpace ℝ (Fin 2))}
    (hcov : IsHalfGuardCover (redChains n ψ hn hm).toSimplePolygon G)
    (fc : ForcedCover hn hm G) (r : Fin ψ.length) (k : Fin n) :
    let g1 := fc.guardOf (.g1 r k)
    let g2 := fc.guardOf (.g2 r k)
    let bx := gadBx n r.1 k.1
    (HalfSees (redChains n ψ hn hm).toSimplePolygon g1 (redPtG n ψ r.1 k.1) ∧
      HalfSees (redChains n ψ hn hm).toSimplePolygon g2 (redPtE n r.1 k.1) ∧
      g2 0 ≤ bx + 600 * (n : ℝ) - 1 + (redEta n : ℝ) ∧
      yLoc r.1 (g2 1) ≤ gadYv11 n k.1 + gadSH n * (redEta n : ℝ) ∧
      yLoc r.1 (g1 1) ≤ gadYT n ψ r.1 k.1 + gadSG n ψ r.1 k.1 * (g1 0 - bx) ∧
      ¬ HalfSees (redChains n ψ hn hm).toSimplePolygon g1 (redPtF n ψ r.1 k.1) ∧
      ¬ HalfSees (redChains n ψ hn hm).toSimplePolygon g2 (redPtF n ψ r.1 k.1)) ∨
    (HalfSees (redChains n ψ hn hm).toSimplePolygon g1 (redPtE n r.1 k.1) ∧
      HalfSees (redChains n ψ hn hm).toSimplePolygon g2 (redPtG n ψ r.1 k.1) ∧
      bx + 1 ≤ g1 0 ∧ g1 0 ≤ bx + 1 + (redEta n : ℝ) ∧
      gadYv1 n k.1 - gadSE n k.1 * (g1 0 - (bx + 1)) ≤ yLoc r.1 (g1 1) ∧
      bx + 600 * (n : ℝ) - (redDeltaH n : ℝ) / (486 * (n : ℝ)) ≤ g2 0 ∧
      ¬ HalfSees (redChains n ψ hn hm).toSimplePolygon g1 (redPtD n ψ r.1 k.1) ∧
      ¬ HalfSees (redChains n ψ hn hm).toSimplePolygon g1 (redPtF n ψ r.1 k.1)) := by
  have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hH := redH_cast n
  have hη0 := redEta_pos hn
  have hη1 := redEta_le hn
  have hδ0 := redDeltaH_pos hn
  have hby := gadBy0_bounds hn k.2
  have hdt := gadDT_bounds (ψ := ψ) (r := r.1) hn k.2
  have hsl := gad_internal_slope_bounds (ψ := ψ) (r := r.1) hn k.2
  set g1 := fc.guardOf (.g1 r k)
  set g2 := fc.guardOf (.g2 r k)
  set bx := gadBx n r.1 k.1
  have hg1_bnd := fc.x_bounds (.g1 r k); simp only [slotLo_eq, slotHi_eq] at hg1_bnd
  have hg2_bnd := fc.x_bounds (.g2 r k); simp only [slotLo_eq, slotHi_eq] at hg2_bnd
  have hvertsM := gadgetMain_vertices_mem_roundMain (n := n) (ψ := ψ) (r := r.1) k.2
  have hvertsO := gadgetOpp_vertices_mem_roundOpp (n := n) (ψ := ψ) (r := r.1) k.2
  have hreg := (redChains n ψ hn hm).polygonRegion_toSimplePolygon
  obtain ⟨gE, hgEG, hgE⟩ := ((isHalfGuardCover_iff _ _).mp hcov).2 (redPtE n r.1 k.1)
    (hreg ▸ mem_region_of_mem_roundMain hn hm r.2 hvertsM.2.2.2.1)
  obtain ⟨sE, rfl⟩ := fc.surj gE hgEG
  have hsE := only_g1_g2_see_pE_or_pG fc r k sE (Or.inl hgE)
  obtain ⟨gG, hgGG, hgG⟩ := ((isHalfGuardCover_iff _ _).mp hcov).2 (redPtG n ψ r.1 k.1)
    (hreg ▸ mem_region_of_mem_roundOpp hn hm r.2 hvertsO.2.2.2.2.2.2)
  obtain ⟨sG, rfl⟩ := fc.surj gG hgGG
  have hsG := only_g1_g2_see_pE_or_pG fc r k sG (Or.inr hgG)
  have hηH1 : (redEta n : ℝ) * (redH n : ℝ) ≤ 1 := by
    rw [redEta_mul_H hn, div_le_one (by positivity)]; nlinarith only [h1]
  have hsH_eta : gadSH n * (redEta n : ℝ) ≤ 1 := by
    have hδ1 : (redDeltaH n : ℝ) ≤ 1 := by
      have := redDeltaH_mul_sq hn; nlinarith only [this, hδ0, h1]
    have hm := mul_le_mul_of_nonneg_right
      (by simp only [gadSH_eq]; nlinarith only [hδ1, h1] : gadSH n ≤ 501 * (n : ℝ) ^ 2) hη0.le
    nlinarith only [hm, hηH1, hH, hη0]
  have hsG_eta : gadSG n ψ r.1 k.1 * (redEta n : ℝ) ≤ 1 := by
    have hm := mul_le_mul_of_nonneg_right hsl.2.2.2.2.2 hη0.le
    nlinarith only [hm, hηH1, hH, h1]
  have hg1_not_both : ¬ (HalfSees (redChains n ψ hn hm).toSimplePolygon g1 (redPtE n r.1 k.1) ∧
      HalfSees (redChains n ψ hn hm).toSimplePolygon g1 (redPtG n ψ r.1 k.1)) := by
    rintro ⟨hE1, hG1⟩
    have hpE := halfSees_main_pocket_imp hn hm r.2 hη0 hvertsM.2.2.1 hE1
    have hpG := halfSees_opp_pocket_imp hn hm r.2 hη0 hvertsO.2.2.2.2.2.1 hG1
    have hlo1 := hpE.2 (by linarith only [hg1_bnd.2, hη1, h1])
    have hhi1 := hpG.2 (by linarith only [hg1_bnd.2, hη1, h1])
    have h1' : gadYv11 n k.1 + gadSE n k.1 * (600 * (n : ℝ) - 2) = gadYv1 n k.1 := by
      simp only [gadSE_eq]; field_simp [(by linarith only [h1] : 600 * (n : ℝ) - 2 ≠ 0)]; ring
    have h2' : gadYv7 n k.1 - gadSG n ψ r.1 k.1 * (900 * (n : ℝ)) = gadYT n ψ r.1 k.1 := by
      simp only [gadSG_eq]; field_simp [(by linarith only [h1] : 900 * (n : ℝ) ≠ 0)]; ring
    have hmE : gadSE n k.1 * (600 * (n : ℝ) - 2 - (redEta n : ℝ)) ≤
        gadSE n k.1 * (bx + 600 * (n : ℝ) - 1 - g1 0) :=
      mul_le_mul_of_nonneg_left (by linarith only [hg1_bnd.2]) (by linarith only [hsl.1, h1])
    have hmG : gadSG n ψ r.1 k.1 * (900 * (n : ℝ) - 1 - (redEta n : ℝ)) ≤
        gadSG n ψ r.1 k.1 * (bx + 900 * (n : ℝ) - g1 0) :=
      mul_le_mul_of_nonneg_left (by linarith only [hg1_bnd.2])
        (by linarith only [hsl.2.2.2.2.1, h1])
    have hSE_eta : gadSE n k.1 * (redEta n : ℝ) ≤ 1 := by
      have hm := mul_le_mul_of_nonneg_right hsl.2.1 hη0.le
      nlinarith only [hm, hηH1, hH, h1]
    have hSG_1 : gadSG n ψ r.1 k.1 * (1 + (redEta n : ℝ)) ≤ 5 * (n : ℝ) := by
      have hm := mul_le_mul_of_nonneg_right hsl.2.2.2.2.2
        (by linarith only [hη0] : 0 ≤ 1 + (redEta n : ℝ))
      nlinarith only [hm, hη1, h1]
    simp only [gadYv1_eq, gadYT_eq] at h1' h2'
    nlinarith only [hlo1, hhi1, h1', h2', hmE, hmG, hSE_eta, hSG_1, hdt.2, h1]
  have hg2_not_both : ¬ (HalfSees (redChains n ψ hn hm).toSimplePolygon g2 (redPtE n r.1 k.1) ∧
      HalfSees (redChains n ψ hn hm).toSimplePolygon g2 (redPtG n ψ r.1 k.1)) := by
    rintro ⟨hE2, hG2⟩
    have hpE := halfSees_main_pocket_imp hn hm r.2 hη0 hvertsM.2.2.1 hE2
    have hpH := halfSees_opp_pocket_imp hn hm r.2 hη0 hvertsO.2.2.2.1 (fc.sees_target (.g2 r k))
    have hg2_hi : yLoc r.1 (g2 1) ≤ gadYv11 n k.1 + gadSH n * (redEta n : ℝ) := by
      have hle := hpH.2 (by linarith only [hpE.1, hη1, h1])
      have h1' : gadYv4 n k.1 - gadSH n * (7 * (n : ℝ) + 1) = gadYv11 n k.1 := by
        simp only [gadYv4_eq, gadSH_eq]; ring
      have h2' : gadSH n * (7 * (n : ℝ) + 1 - (redEta n : ℝ)) ≤
          gadSH n * (bx + 607 * (n : ℝ) - g2 0) :=
        mul_le_mul_of_nonneg_left (by linarith only [hpE.1])
          (by simp only [gadSH_eq]; linarith only [hδ0, h1])
      linarith only [hle, h1', h2']
    have hblk := halfSees_main_blocker hn hm r.2 hvertsM.2.2.2.2.1 hG2
      (by linarith only [hpE.1, hη1])
      (by simp only [redPtG_eq, mkPlane_zero]; linarith only [hη0, h1])
    simp only [redPtG_eq, mkPlane_zero, mkPlane_one, yLoc_yLoc] at hblk
    have hden : 300 * (n : ℝ) ≤ bx + 900 * (n : ℝ) + (redEta n : ℝ) - g2 0 := by
      linarith only [hpE.1, hη0]
    have hdx_v : bx + 600 * (n : ℝ) - g2 0 ≤ 2 := by linarith only [hg2_bnd.1]
    have hg2_lo : -(redH n : ℝ) - 701 * (n : ℝ) ≤ yLoc r.1 (g2 1) :=
      (fc.guardOf_y_bounds (.g2 r k) r.1).1
    have hdy_le : gadYv7 n k.1 + gadSG n ψ r.1 k.1 * (redEta n : ℝ) - yLoc r.1 (g2 1) ≤
        4200 * (n : ℝ) ^ 2 := by
      simp only [gadYv7_eq]; nlinarith only [hby.2, hsG_eta, hg2_lo, h1]
    have hfrac : (bx + 600 * (n : ℝ) - g2 0) / (bx + 900 * (n : ℝ) + (redEta n : ℝ) - g2 0) ≤
        2 / (300 * (n : ℝ)) := by
      rw [div_le_div_iff₀ (by linarith only [hden, h1]) (by linarith only [h1])]
      nlinarith only [hdx_v, hden, h1]
    have hrise : (gadYv7 n k.1 + gadSG n ψ r.1 k.1 * (redEta n : ℝ) - yLoc r.1 (g2 1)) *
        ((bx + 600 * (n : ℝ) - g2 0) / (bx + 900 * (n : ℝ) + (redEta n : ℝ) - g2 0)) ≤
        28 * (n : ℝ) := by
      have hnn_f : 0 ≤ (bx + 600 * (n : ℝ) - g2 0) /
          (bx + 900 * (n : ℝ) + (redEta n : ℝ) - g2 0) :=
        div_nonneg (by linarith only [hpE.1, hη1]) (by linarith only [hden, h1])
      have hm1 := mul_le_mul hdy_le hfrac hnn_f (by positivity)
      have hn0 : (n : ℝ) ≠ 0 := by linarith only [h1]
      have heq : 4200 * (n : ℝ) ^ 2 * (2 / (300 * (n : ℝ))) = 28 * (n : ℝ) := by
        field_simp [hn0]; ring
      linarith only [hm1, heq]
    simp only [gadYF_eq, gadYv11_eq] at hblk hg2_hi
    linarith only [hblk, hg2_hi, hsH_eta, hrise, h1]
  have hsF_bounds : 9 / 10 ≤ gadSF n ψ r.1 k.1 ∧ gadSF n ψ r.1 k.1 ≤ 2 := by
    have hXrev := redXOf_bounds (by omega : n - 1 - k.1 < n)
    have hsrc1 : (redH n : ℝ) - 1 / 50 ≤ ((gadgetSrcQ n ψ r.1 k.1).1.2 : ℝ) ∧
        ((gadgetSrcQ n ψ r.1 k.1).1.2 : ℝ) ≤ (redH n : ℝ) ∧
        30000 * (n : ℝ) ^ 2 ≤ bx + 600 * (n : ℝ) - ((gadgetSrcQ n ψ r.1 k.1).1.1 : ℝ) ∧
        bx + 600 * (n : ℝ) - ((gadgetSrcQ n ψ r.1 k.1).1.1 : ℝ) ≤ 40000 * (n : ℝ) ^ 2 := by
      by_cases hr0 : r.1 = 0
      · have hP0 : (redPOf n r.1 : ℝ) = 0 := by rw [hr0]; simp [redPOf_cast]
        have hv : redVarAt n 0 k.1 = n - 1 - k.1 := by simp [redVarAt_eq]
        have hbx_e : bx + 600 * (n : ℝ) = (redXOf n (n - 1 - k.1) : ℝ) := by
          simp only [bx, gadBx_val]; rw [hP0]; ring
        simp only [gadgetSrcQ_eq, hr0, ↓reduceIte, hv, Rat.cast_neg]
        rw [hbx_e]; exact ⟨by linarith, le_rfl, by nlinarith only [hXrev.1, h1],
          by nlinarith only [hXrev.2, h1]⟩
      · have hreq : r.1 = (r.1 - 1) + 1 := by omega
        have hPr_diff : (redPOf n r.1 : ℝ) - (redPOf n (r.1 - 1) : ℝ) = (redSPin n : ℝ) := by
          conv_lhs => rw [hreq]
          rw [redPOf_cast, redPOf_cast]; push_cast; ring
        have hSP := redSPin_cast hn
        have hkp : n - 1 - k.1 < n := by omega
        have hsub : n - 1 - (n - 1 - k.1) = k.1 := by omega
        have hby' := gadBy0_bounds hn hkp
        have hdt' := gadDT_bounds (ψ := ψ) (r := r.1 - 1) hn hkp
        have hrev := redXOf_rev k.2
        have hXk := redXOf_cast n k.1
        have hv_eq : redVarAt n (r.1 - 1) (n - 1 - k.1) = redVarAt n r.1 k.1 :=
          redVarAt_prev (by omega) k.2
        simp only [gadgetSrcQ_eq, hr0, ↓reduceIte, hsub]
        have hx : ((redPOf n (r.1 - 1) + redXOf n k.1 - 600 * (n : ℚ) : ℚ) : ℝ) =
            (redPOf n (r.1 - 1) : ℝ) + (redXOf n k.1 : ℝ) - 600 * (n : ℝ) := by push_cast; ring
        have hy : ((-(-redH n + redAlpha n * ((n - (n - 1 - k.1) : ℕ) : ℚ) *
              ((n - (n - 1 - k.1) : ℕ) : ℚ) +
            if redLitInClause ψ (r.1 - 1) (redVarAt n r.1 k.1) true = true then
              redAlpha n * ((n - (n - 1 - k.1) : ℕ) : ℚ) / 2 else 0) : ℚ) : ℝ) =
            -(gadBy0 n (n - 1 - k.1) + gadDT n ψ (r.1 - 1) (n - 1 - k.1)) := by
          simp only [gadBy0_eq, gadDT_eq]; rw [hv_eq]; split_ifs <;> push_cast <;> ring
        rw [hx, hy]
        have hdx : bx + 600 * (n : ℝ) -
            ((redPOf n (r.1 - 1) : ℝ) + (redXOf n k.1 : ℝ) - 600 * (n : ℝ)) =
            2 * (redXOf n (n - 1 - k.1) : ℝ) := by
          simp only [bx, gadBx_val]; nlinarith only [hPr_diff, hSP, hrev, hXk]
        rw [hdx]
        exact ⟨by linarith only [hby'.2, hdt'.2], by linarith only [hby'.1, hdt'.1],
          by nlinarith only [hXrev.1, h1], by nlinarith only [hXrev.2, h1]⟩
    have hden_pos : 0 < bx + 600 * (n : ℝ) - ((gadgetSrcQ n ψ r.1 k.1).1.1 : ℝ) := by
      nlinarith only [hsrc1.2.2.1, h1]
    constructor
    · simp only [gadSF_eq]; rw [le_div_iff₀ hden_pos]; simp only [gadYF_eq]
      nlinarith only [hsrc1.1, hsrc1.2.2.2, hby.2, hH, h1]
    · simp only [gadSF_eq]; rw [div_le_iff₀ hden_pos]; simp only [gadYF_eq]
      nlinarith only [hsrc1.2.1, hsrc1.2.2.1, hby.1, hH, h1]
  rcases hsE with rfl | rfl <;> rcases hsG with rfl | rfl
  · exact absurd ⟨hgE, hgG⟩ hg1_not_both
  · right
    have hpE := halfSees_main_pocket_imp hn hm r.2 hη0 hvertsM.2.2.1 hgE
    have hpI := halfSees_opp_pocket_imp hn hm r.2 hη0 hvertsO.1 (fc.sees_target (.g1 r k))
    have h1' : gadYv11 n k.1 + gadSE n k.1 * (600 * (n : ℝ) - 2) = gadYv1 n k.1 := by
      simp only [gadSE_eq]; field_simp [(by linarith only [h1] : 600 * (n : ℝ) - 2 ≠ 0)]; ring
    have hg1_ge_v1 : bx + 1 ≤ g1 0 := by
      by_contra hlt; push Not at hlt
      have hlo := hpE.2 (by linarith only [hlt, h1])
      have hhi := hpI.2 hlt
      have heqE : gadYv11 n k.1 + gadSE n k.1 * (bx + 600 * (n : ℝ) - 1 - g1 0) =
          gadYv1 n k.1 + gadSE n k.1 * (bx + 1 - g1 0) := by
        linarith only [h1', (by ring : gadSE n k.1 * (bx + 600 * (n : ℝ) - 1 - g1 0) =
          gadSE n k.1 * (600 * (n : ℝ) - 2) + gadSE n k.1 * (bx + 1 - g1 0))]
      have hp1 := mul_pos (by linarith only [hsl.1, h1] : 0 < gadSE n k.1) (sub_pos.mpr hlt)
      have hp2 := mul_pos (by nlinarith only [hsl.2.2.1, h1] : 0 < gadSI n ψ r.1 k.1)
        (sub_pos.mpr hlt)
      linarith only [hlo, hhi, heqE, hp1, hp2]
    have hg1_y_ge : gadYv1 n k.1 - gadSE n k.1 * (g1 0 - (bx + 1)) ≤ yLoc r.1 (g1 1) := by
      have hlo := hpE.2 (by linarith only [hpI.1, hη1, h1])
      have heqE : gadYv11 n k.1 + gadSE n k.1 * (bx + 600 * (n : ℝ) - 1 - g1 0) =
          gadYv1 n k.1 - gadSE n k.1 * (g1 0 - (bx + 1)) := by
        linarith only [h1', (by ring : gadSE n k.1 * (bx + 600 * (n : ℝ) - 1 - g1 0) =
          gadSE n k.1 * (600 * (n : ℝ) - 2) - gadSE n k.1 * (g1 0 - (bx + 1)))]
      linarith only [hlo, heqE]
    have hg2_ge_F : bx + 600 * (n : ℝ) - (redDeltaH n : ℝ) / (486 * (n : ℝ)) ≤ g2 0 := by
      by_contra hlt; push Not at hlt
      have hlt_xF : g2 0 < bx + 600 * (n : ℝ) := by
        have hpos : 0 < (redDeltaH n : ℝ) / (486 * (n : ℝ)) :=
          div_pos hδ0 (by linarith only [h1])
        linarith only [hlt, hpos]
      have hpH := halfSees_opp_pocket_imp hn hm r.2 hη0 hvertsO.2.2.2.1 (fc.sees_target (.g2 r k))
      have h2' := hpH.2 (by linarith only [hlt_xF, h1])
      have hg2_hi : yLoc r.1 (g2 1) ≤
          gadBy0 n k.1 + (redDeltaH n : ℝ) - gadSH n * (bx + 600 * (n : ℝ) - g2 0) := by
        have hid : gadYv4 n k.1 - gadSH n * (bx + 607 * (n : ℝ) - g2 0) =
            gadBy0 n k.1 + (redDeltaH n : ℝ) - gadSH n * (bx + 600 * (n : ℝ) - g2 0) := by
          simp only [gadYv4_eq, gadYv11_eq, gadSH_eq]; ring
        linarith only [h2', hid]
      have hblk := halfSees_main_blocker hn hm r.2 hvertsM.2.2.2.2.1 hgG hlt_xF
        (by simp only [redPtG_eq, mkPlane_zero]; linarith only [hη0, h1])
      simp only [redPtG_eq, mkPlane_zero, mkPlane_one, yLoc_yLoc] at hblk
      set d := bx + 600 * (n : ℝ) - g2 0
      have hd_pos : 0 < d := sub_pos.mpr hlt_xF
      have hd_gt : (redDeltaH n : ℝ) / (486 * (n : ℝ)) < d := by linarith only [hlt]
      have hden_ge : 300 * (n : ℝ) ≤ bx + 900 * (n : ℝ) + (redEta n : ℝ) - g2 0 := by
        linarith only [hlt_xF, hη0]
      have hg2_lo : -(redH n : ℝ) - 701 * (n : ℝ) ≤ yLoc r.1 (g2 1) :=
        (fc.guardOf_y_bounds (.g2 r k) r.1).1
      have hdy_le : gadYv7 n k.1 + gadSG n ψ r.1 k.1 * (redEta n : ℝ) - yLoc r.1 (g2 1) ≤
          4200 * (n : ℝ) ^ 2 := by
        simp only [gadYv7_eq]; nlinarith only [hby.2, hsG_eta, hg2_lo, h1]
      have hfrac : d / (bx + 900 * (n : ℝ) + (redEta n : ℝ) - g2 0) ≤ d / (300 * (n : ℝ)) :=
        div_le_div_of_nonneg_left hd_pos.le (by linarith only [h1]) hden_ge
      have hrise : (gadYv7 n k.1 + gadSG n ψ r.1 k.1 * (redEta n : ℝ) - yLoc r.1 (g2 1)) *
          (d / (bx + 900 * (n : ℝ) + (redEta n : ℝ) - g2 0)) ≤ 14 * (n : ℝ) * d := by
        have hm1 := mul_le_mul hdy_le hfrac (div_nonneg hd_pos.le (by linarith only [hden_ge, h1]))
          (by positivity)
        have hn0 : (n : ℝ) ≠ 0 := by linarith only [h1]
        have heq : 4200 * (n : ℝ) ^ 2 * (d / (300 * (n : ℝ))) = 14 * (n : ℝ) * d := by
          field_simp [hn0]; ring
        linarith only [hm1, heq]
      have h486 : (redDeltaH n : ℝ) < 486 * (n : ℝ) * d := by
        have h := (div_lt_iff₀ (by linarith only [h1] : (0 : ℝ) < 486 * (n : ℝ))).mp hd_gt
        linarith only [h]
      have hSH_d : 500 * (n : ℝ) * d ≤ gadSH n * d :=
        mul_le_mul_of_nonneg_right (by simp only [gadSH_eq]; linarith only [hδ0]) hd_pos.le
      simp only [gadYF_eq] at hblk
      linarith only [hblk, hg2_hi, hrise, hSH_d, h486]
    have hnotD : ¬ HalfSees (redChains n ψ hn hm).toSimplePolygon g1 (redPtD n ψ r.1 k.1) := by
      intro hD
      have hle := ((halfSees_iff _ _ _).mp hD).2.2.1
      simp only [redPtD_eq, mkPlane_zero] at hle
      linarith only [hg1_ge_v1, hle, hη1]
    have hnotF : ¬ HalfSees (redChains n ψ hn hm).toSimplePolygon g1 (redPtF n ψ r.1 k.1) := by
      intro hF
      have hblk := halfSees_opp_blocker hn hm r.2 hvertsO.2.2.1 hF
        (by linarith only [hpI.1, hη1, h1])
        (by simp only [redPtF_eq, mkPlane_zero]; linarith only [hη0, h1])
      simp only [redPtF_eq, mkPlane_zero, mkPlane_one, yLoc_yLoc] at hblk
      set sV3 := (gadYv1 n k.1 - gadYF n k.1) / (600 * (n : ℝ) - 1)
      have hsV3_ge : 10 * (n : ℝ) ≤ sV3 := by
        simp only [sV3, gadYv1_eq, gadYF_eq]; rw [le_div_iff₀ (by linarith only [h1])]
        nlinarith only [h1]
      have hsE_sub : gadSE n k.1 - sV3 ≤ 1 := by
        simp only [gadSE_eq, sV3, gadYv1_eq, gadYv11_eq, gadYF_eq]
        have hd1 : 0 < 600 * (n : ℝ) - 2 := by linarith only [h1]
        have hd2 : 0 < 600 * (n : ℝ) - 1 := by linarith only [h1]
        rw [div_sub_div _ _ hd1.ne' hd2.ne', div_le_one (mul_pos hd1 hd2)]
        nlinarith only [h1]
      set gx := g1 0; set qx := bx + 600 * (n : ℝ) + (redEta n : ℝ); set x3 := bx + 200 * (n : ℝ)
      have hden_q : 0 < qx - gx := by linarith only [hpI.1, hη0, hη1, h1]
      have hmul := mul_le_mul_of_nonneg_right hblk hden_q.le
      have hsimp : (yLoc r.1 (g1 1) + (gadYF n k.1 - gadSF n ψ r.1 k.1 * (redEta n : ℝ) -
          yLoc r.1 (g1 1)) * ((x3 - gx) / (qx - gx))) * (qx - gx) - gadYv3 n k.1 * (qx - gx) =
          (qx - x3) * (yLoc r.1 (g1 1) - gadYv3 n k.1) +
            (x3 - gx) * (gadYF n k.1 - gadSF n ψ r.1 k.1 * (redEta n : ℝ) - gadYv3 n k.1) := by
        field_simp [hden_q.ne']; ring
      have h1_diff : sV3 * (x3 - gx) - (gadSE n k.1 - sV3) * (gx - (bx + 1)) ≤
          yLoc r.1 (g1 1) - gadYv3 n k.1 := by
        have hv3_eq : gadYv1 n k.1 - gadYv3 n k.1 = sV3 * (x3 - (bx + 1)) := by
          simp only [gadYv3_eq, sV3, x3]; ring
        linarith only [hg1_y_ge, hv3_eq,
          (by ring : sV3 * (x3 - (bx + 1)) - gadSE n k.1 * (gx - (bx + 1)) =
            sV3 * (x3 - gx) - (gadSE n k.1 - sV3) * (gx - (bx + 1)))]
      have h2_diff : -sV3 * (qx - x3) + (sV3 - gadSF n ψ r.1 k.1) * (redEta n : ℝ) =
          gadYF n k.1 - gadSF n ψ r.1 k.1 * (redEta n : ℝ) - gadYv3 n k.1 := by
        have hv3_eq : gadYF n k.1 - gadYv3 n k.1 = -sV3 * (bx + 600 * (n : ℝ) - x3) := by
          simp only [gadYv3_eq, sV3, x3]
          have hd : 600 * (n : ℝ) - 1 ≠ 0 := by linarith only [h1]
          field_simp [hd]; ring
        dsimp only [qx]; linarith only [hv3_eq,
          (by ring : -sV3 * (bx + 600 * (n : ℝ) - x3) - gadSF n ψ r.1 k.1 * (redEta n : ℝ) =
            -sV3 * (bx + 600 * (n : ℝ) + (redEta n : ℝ) - x3) +
              (sV3 - gadSF n ψ r.1 k.1) * (redEta n : ℝ))]
      have hpos_qx3 : 0 < qx - x3 := by dsimp only [qx, x3]; linarith only [hη0, h1]
      have hpos_x3g : 0 < x3 - gx := by dsimp only [x3, gx]; linarith only [hpI.1, hη1, h1]
      have hcomb : (x3 - gx) * ((sV3 - gadSF n ψ r.1 k.1) * (redEta n : ℝ)) -
          (qx - x3) * ((gadSE n k.1 - sV3) * (gx - (bx + 1))) ≤ 0 := by
        have hm1 := mul_le_mul_of_nonneg_left h1_diff hpos_qx3.le
        have hcancel : (qx - x3) * (sV3 * (x3 - gx) - (gadSE n k.1 - sV3) * (gx - (bx + 1))) +
            (x3 - gx) * (-sV3 * (qx - x3) + (sV3 - gadSF n ψ r.1 k.1) * (redEta n : ℝ)) =
            (x3 - gx) * ((sV3 - gadSF n ψ r.1 k.1) * (redEta n : ℝ)) -
              (qx - x3) * ((gadSE n k.1 - sV3) * (gx - (bx + 1))) := by ring
        rw [← h2_diff] at hsimp
        linarith only [hmul, hsimp, hm1, hcancel]
      have hterm1 : 197 * (n : ℝ) * (8 * (n : ℝ) * (redEta n : ℝ)) ≤
          (x3 - gx) * ((sV3 - gadSF n ψ r.1 k.1) * (redEta n : ℝ)) := by
        have hx3g_ge : 197 * (n : ℝ) ≤ x3 - gx := by
          dsimp only [x3, gx]; linarith only [hpI.1, hη1, h1]
        have hs_ge : 8 * (n : ℝ) * (redEta n : ℝ) ≤ (sV3 - gadSF n ψ r.1 k.1) * (redEta n : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith only [hsV3_ge, hsF_bounds.2, h1]) hη0.le
        exact mul_le_mul hx3g_ge hs_ge (by positivity) (by positivity)
      have hterm2 : (qx - x3) * ((gadSE n k.1 - sV3) * (gx - (bx + 1))) ≤
          401 * (n : ℝ) * (redEta n : ℝ) := by
        have hqx3_le : qx - x3 ≤ 401 * (n : ℝ) := by dsimp only [qx, x3]; linarith only [hη1, h1]
        have hprod_le : (gadSE n k.1 - sV3) * (gx - (bx + 1)) ≤ (redEta n : ℝ) := by
          have hm := mul_le_mul_of_nonneg_right hsE_sub (sub_nonneg.mpr hg1_ge_v1)
          linarith only [hm, hpI.1]
        have hm1 := mul_le_mul_of_nonneg_left hprod_le hpos_qx3.le
        have hm2 := mul_le_mul_of_nonneg_right hqx3_le hη0.le
        linarith only [hm1, hm2]
      have h1576 : 401 * (n : ℝ) * (redEta n : ℝ) <
          197 * (n : ℝ) * (8 * (n : ℝ) * (redEta n : ℝ)) := by
        have hsq : 401 * (n : ℝ) < 197 * (n : ℝ) * (8 * (n : ℝ)) := by nlinarith only [h1]
        have := mul_lt_mul_of_pos_right hsq hη0
        linarith only [this]
      linarith only [hcomb, hterm1, hterm2, h1576]
    exact ⟨hgE, hgG, hg1_ge_v1, hpI.1, hg1_y_ge, hg2_ge_F, hnotD, hnotF⟩
  · left
    have hpE := halfSees_main_pocket_imp hn hm r.2 hη0 hvertsM.2.2.1 hgE
    have hpG := halfSees_opp_pocket_imp hn hm r.2 hη0 hvertsO.2.2.2.2.2.1 hgG
    have hpH := halfSees_opp_pocket_imp hn hm r.2 hη0 hvertsO.2.2.2.1 (fc.sees_target (.g2 r k))
    have hg2_hi : yLoc r.1 (g2 1) ≤ gadYv11 n k.1 + gadSH n * (redEta n : ℝ) := by
      have hle := hpH.2 (by linarith only [hpE.1, hη1, h1])
      have h1' : gadYv4 n k.1 - gadSH n * (7 * (n : ℝ) + 1) = gadYv11 n k.1 := by
        simp only [gadYv4_eq, gadSH_eq]; ring
      have h2' : gadSH n * (7 * (n : ℝ) + 1 - (redEta n : ℝ)) ≤
          gadSH n * (bx + 607 * (n : ℝ) - g2 0) :=
        mul_le_mul_of_nonneg_left (by linarith only [hpE.1])
          (by simp only [gadSH_eq]; linarith only [hδ0, h1])
      linarith only [hle, h1', h2']
    have hg1_hi : yLoc r.1 (g1 1) ≤ gadYT n ψ r.1 k.1 + gadSG n ψ r.1 k.1 * (g1 0 - bx) := by
      have hle := hpG.2 (by linarith only [hg1_bnd.2, hη1, h1])
      have h2' : gadYv7 n k.1 - gadSG n ψ r.1 k.1 * (900 * (n : ℝ)) = gadYT n ψ r.1 k.1 := by
        simp only [gadSG_eq]; field_simp [(by linarith only [h1] : 900 * (n : ℝ) ≠ 0)]; ring
      linarith only [hle, h2', (by ring : gadSG n ψ r.1 k.1 * (bx + 900 * (n : ℝ) - g1 0) =
        gadSG n ψ r.1 k.1 * (900 * (n : ℝ)) - gadSG n ψ r.1 k.1 * (g1 0 - bx))]
    have hnotF1 : ¬ HalfSees (redChains n ψ hn hm).toSimplePolygon g1 (redPtF n ψ r.1 k.1) := by
      intro hF
      have hpF := halfSees_main_pocket_imp hn hm r.2 hη0 hvertsM.2.2.2.2.1 hF
      have hlo := hpF.2 (by linarith only [hg1_bnd.2, hη1, h1])
      have hm1 := mul_le_mul_of_nonneg_right hsF_bounds.1
        (by linarith only [hg1_bnd.2, hη1, h1] : 0 ≤ bx + 600 * (n : ℝ) - g1 0)
      have hSG_le : gadSG n ψ r.1 k.1 * (g1 0 - bx) ≤ 5 * (n : ℝ) := by
        have hm2 := mul_le_mul_of_nonneg_left (by linarith only [hg1_bnd.2] :
          g1 0 - bx ≤ 1 + (redEta n : ℝ))
          (by linarith only [hsl.2.2.2.2.1, h1] : 0 ≤ gadSG n ψ r.1 k.1)
        have hm3 := mul_le_mul_of_nonneg_right hsl.2.2.2.2.2
          (by linarith only [hη0] : 0 ≤ 1 + (redEta n : ℝ))
        nlinarith only [hm2, hm3, hη1, h1]
      simp only [gadYT_eq, gadYF_eq] at hlo hg1_hi
      linarith only [hlo, hg1_hi, hm1, hSG_le, hg1_bnd.2, hdt.2, hη1, h1]
    have hnotF2 : ¬ HalfSees (redChains n ψ hn hm).toSimplePolygon g2 (redPtF n ψ r.1 k.1) := by
      intro hF
      have hpF := halfSees_main_pocket_imp hn hm r.2 hη0 hvertsM.2.2.2.2.1 hF
      have hlo := hpF.2 (by linarith only [hpE.1, hη1])
      have hnn := mul_nonneg (by linarith only [hsF_bounds.1] : 0 ≤ gadSF n ψ r.1 k.1)
        (by linarith only [hpE.1, hη1] : 0 ≤ bx + 600 * (n : ℝ) - g2 0)
      simp only [gadYF_eq, gadYv11_eq] at hlo hg2_hi
      linarith only [hlo, hg2_hi, hsH_eta, hnn, h1]
    exact ⟨hgG, hgE, hpE.1, hg2_hi, hg1_hi, hnotF1, hnotF2⟩
  · exact absurd ⟨hgE, hgG⟩ hg2_not_both

end

end Papers.arxiv_2204_13143
