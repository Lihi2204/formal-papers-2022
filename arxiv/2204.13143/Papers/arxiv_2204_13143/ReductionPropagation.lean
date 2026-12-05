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

public import Papers.arxiv_2204_13143.ReductionGadgetMode
import Papers.arxiv_2204_13143.ReductionCompletenessBand3a
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Variable-Assignment Propagation in the 3-SAT Reduction (`arXiv:2204.13143`)

Extracts a Boolean assignment `forcedAssign fc` from the starting-zone guards of any budget-sized
half-guard cover `fc : ForcedCover hn hm G` and proves by double induction on `(r, k)` that every
variable gadget `(r, k)` is forced into its TRUE box (`GadgetInTrueState`) when
`forcedAssign fc v = true` and into its FALSE box (`GadgetInFalseState`) when
`forcedAssign fc v = false`.

## Main definitions

* `Papers.arxiv_2204_13143.GadgetInTrueState`, `Papers.arxiv_2204_13143.GadgetInFalseState`:
  exact box invariants for gadget `(r, k)` in TRUE/FALSE state.
* `Papers.arxiv_2204_13143.forcedAssign`: Boolean assignment extracted from the starting guards.

## Main results

* `Papers.arxiv_2204_13143.forced_gadget_states`: double induction propagating starting-zone
  truth assignments faithfully across every variable gadget in all rounds.

## References

* Hannah Miller Hillberg, Erik Krohn, Alex Pahlow, *On the Complexity of Half-Guarding Monotone
  Polygons*, arXiv:2204.13143, Section 3.
-/

namespace Papers.arxiv_2204_13143

open Cslib.Logic.PL

public section

/-! ### Gadget State Predicates and Extracted Assignment -/

/-- Exact TRUE-state box invariants for gadget `(r, k)` in a forced cover `fc`. -/
@[expose] def GadgetInTrueState {n : ℕ} {ψ : CNF ℕ} {hn : 1 ≤ n} {hm : 1 ≤ ψ.length}
    {G : Finset (EuclideanSpace ℝ (Fin 2))} (fc : ForcedCover hn hm G)
    (r : Fin ψ.length) (k : Fin n) : Prop :=
  let g1 := fc.guardOf (.g1 r k)
  let g2 := fc.guardOf (.g2 r k)
  let bx := gadBx n r.1 k.1
  bx ≤ g1 0 ∧ g1 0 ≤ bx + (redEta n : ℝ) ∧
    gadBy0 n k.1 - 1 ≤ yLoc r.1 (g1 1) ∧
    yLoc r.1 (g1 1) ≤ gadYT n ψ r.1 k.1 + gadSG n ψ r.1 k.1 * (redEta n : ℝ) ∧
    bx + 600 * (n : ℝ) - 2 ≤ g2 0 ∧ g2 0 ≤ bx + 600 * (n : ℝ) - 1 + (redEta n : ℝ) ∧
    yLoc r.1 (g2 1) ≤ gadYv11 n k.1 + gadSH n * (redEta n : ℝ)

/-- Exact FALSE-state box invariants for gadget `(r, k)` in a forced cover `fc`. -/
@[expose] def GadgetInFalseState {n : ℕ} {ψ : CNF ℕ} {hn : 1 ≤ n} {hm : 1 ≤ ψ.length}
    {G : Finset (EuclideanSpace ℝ (Fin 2))} (fc : ForcedCover hn hm G)
    (r : Fin ψ.length) (k : Fin n) : Prop :=
  let g1 := fc.guardOf (.g1 r k)
  let g2 := fc.guardOf (.g2 r k)
  let bx := gadBx n r.1 k.1
  bx + 1 ≤ g1 0 ∧ g1 0 ≤ bx + 1 + (redEta n : ℝ) ∧
    gadYv1 n k.1 - gadSE n k.1 * (g1 0 - (bx + 1)) ≤ yLoc r.1 (g1 1) ∧
    bx + 600 * (n : ℝ) - (redDeltaH n : ℝ) / (486 * (n : ℝ)) ≤ g2 0 ∧
    g2 0 ≤ bx + 600 * (n : ℝ) + (redEta n : ℝ) ∧
    gadBy0 n k.1 - 1 ≤ yLoc r.1 (g2 1) ∧
    yLoc r.1 (g2 1) ≤ gadBy0 n k.1 + (redDeltaH n : ℝ) + gadSH n * (redEta n : ℝ)

theorem gadgetInTrueState_iff {n : ℕ} {ψ : CNF ℕ} {hn : 1 ≤ n} {hm : 1 ≤ ψ.length}
    {G : Finset (EuclideanSpace ℝ (Fin 2))} (fc : ForcedCover hn hm G)
    (r : Fin ψ.length) (k : Fin n) :
    GadgetInTrueState fc r k ↔
      let g1 := fc.guardOf (.g1 r k)
      let g2 := fc.guardOf (.g2 r k)
      let bx := gadBx n r.1 k.1
      bx ≤ g1 0 ∧ g1 0 ≤ bx + (redEta n : ℝ) ∧
        gadBy0 n k.1 - 1 ≤ yLoc r.1 (g1 1) ∧
        yLoc r.1 (g1 1) ≤ gadYT n ψ r.1 k.1 + gadSG n ψ r.1 k.1 * (redEta n : ℝ) ∧
        bx + 600 * (n : ℝ) - 2 ≤ g2 0 ∧ g2 0 ≤ bx + 600 * (n : ℝ) - 1 + (redEta n : ℝ) ∧
        yLoc r.1 (g2 1) ≤ gadYv11 n k.1 + gadSH n * (redEta n : ℝ) := Iff.rfl

theorem gadgetInFalseState_iff {n : ℕ} {ψ : CNF ℕ} {hn : 1 ≤ n} {hm : 1 ≤ ψ.length}
    {G : Finset (EuclideanSpace ℝ (Fin 2))} (fc : ForcedCover hn hm G)
    (r : Fin ψ.length) (k : Fin n) :
    GadgetInFalseState fc r k ↔
      let g1 := fc.guardOf (.g1 r k)
      let g2 := fc.guardOf (.g2 r k)
      let bx := gadBx n r.1 k.1
      bx + 1 ≤ g1 0 ∧ g1 0 ≤ bx + 1 + (redEta n : ℝ) ∧
        gadYv1 n k.1 - gadSE n k.1 * (g1 0 - (bx + 1)) ≤ yLoc r.1 (g1 1) ∧
        bx + 600 * (n : ℝ) - (redDeltaH n : ℝ) / (486 * (n : ℝ)) ≤ g2 0 ∧
        g2 0 ≤ bx + 600 * (n : ℝ) + (redEta n : ℝ) ∧
        gadBy0 n k.1 - 1 ≤ yLoc r.1 (g2 1) ∧
        yLoc r.1 (g2 1) ≤ gadBy0 n k.1 + (redDeltaH n : ℝ) + gadSH n * (redEta n : ℝ) := Iff.rfl

/-- Truth assignment extracted from the starting-zone guards of a forced cover `fc`: variable
`v < n` is `true` iff `gStart(v)` does not see `pD(0, n - 1 - v)`. -/
noncomputable def forcedAssign {n : ℕ} {ψ : CNF ℕ} {hn : 1 ≤ n} {hm : 1 ≤ ψ.length}
    {G : Finset (EuclideanSpace ℝ (Fin 2))} (fc : ForcedCover hn hm G) (v : ℕ) : Bool :=
  if hv : v < n then
    @decide (¬ HalfSees (redChains n ψ hn hm).toSimplePolygon
      (fc.guardOf (.start ⟨v, hv⟩)) (redPtD n ψ 0 (n - 1 - v))) (Classical.dec _)
  else false

/-! ### Slope, Pocket-Floor, and Blocker Helpers -/

private theorem gadSD_gadSF_bounds {n r k : ℕ} {ψ : CNF ℕ} (hn : 1 ≤ n) (hk : k < n) :
    1 ≤ gadSD n ψ r k ∧ gadSD n ψ r k ≤ 2 ∧
    9 / 10 ≤ gadSF n ψ r k ∧ gadSF n ψ r k ≤ 2 := by
  have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hH := redH_cast n
  have hSP := redSPin_cast hn
  have hby := gadBy0_bounds hn hk
  have hdt := gadDT_bounds (ψ := ψ) (r := r) hn hk
  have hXrev := redXOf_bounds (by omega : n - 1 - k < n)
  have hsrc :
      (redH n : ℝ) - 1 / 50 ≤ ((gadgetSrcQ n ψ r k).2.2 : ℝ) ∧
      ((gadgetSrcQ n ψ r k).2.2 : ℝ) ≤ (redH n : ℝ) + 700 * (n : ℝ) ∧
      30000 * (n : ℝ) ^ 2 ≤ gadBx n r k - ((gadgetSrcQ n ψ r k).2.1 : ℝ) ∧
      gadBx n r k - ((gadgetSrcQ n ψ r k).2.1 : ℝ) ≤ 40000 * (n : ℝ) ^ 2 - 600 * (n : ℝ) ∧
      (redH n : ℝ) - 1 / 50 ≤ ((gadgetSrcQ n ψ r k).1.2 : ℝ) ∧
      ((gadgetSrcQ n ψ r k).1.2 : ℝ) ≤ (redH n : ℝ) ∧
      30000 * (n : ℝ) ^ 2 ≤ gadBx n r k + 600 * (n : ℝ) - ((gadgetSrcQ n ψ r k).1.1 : ℝ) ∧
      gadBx n r k + 600 * (n : ℝ) - ((gadgetSrcQ n ψ r k).1.1 : ℝ) ≤ 40000 * (n : ℝ) ^ 2 := by
    by_cases hr0 : r = 0
    · subst hr0
      have hv : redVarAt n 0 k = n - 1 - k := by simp [redVarAt_eq]
      have hHF := startHF_bounds hn (by omega : n - 1 - k < n); dsimp only at hHF
      have hP0 : (redPOf n 0 : ℝ) = 0 := by simp [redPOf_cast]
      have hbx_e : gadBx n 0 k = (redXOf n (n - 1 - k) : ℝ) - 600 * (n : ℝ) := by
        simp only [gadBx_val]; rw [hP0]; ring
      simp only [gadgetSrcQ_eq, ↓reduceIte, hv, Rat.cast_neg, Rat.cast_div, Rat.cast_mul,
        Rat.cast_sub, Rat.cast_ofNat, Rat.cast_natCast]
      rw [hbx_e]
      exact ⟨by linarith only [hHF.1, h1], hHF.2, by nlinarith only [hXrev.1, h1],
        by nlinarith only [hXrev.2, h1], by linarith, le_rfl,
        by nlinarith only [hXrev.1, h1], by nlinarith only [hXrev.2, h1]⟩
    · have hreq : r = (r - 1) + 1 := by omega
      have hPr_diff : (redPOf n r : ℝ) - (redPOf n (r - 1) : ℝ) = (redSPin n : ℝ) := by
        conv_lhs => rw [hreq]
        rw [redPOf_cast, redPOf_cast]; push_cast; ring
      have hkp : n - 1 - k < n := by omega
      have hsub : n - 1 - (n - 1 - k) = k := by omega
      have hby' := gadBy0_bounds hn hkp
      have hdt' := gadDT_bounds (ψ := ψ) (r := r - 1) hn hkp
      have hrev := redXOf_rev hk
      have hXk := redXOf_cast n k
      have hv_eq : redVarAt n (r - 1) (n - 1 - k) = redVarAt n r k :=
        redVarAt_prev (by omega) hk
      simp only [gadgetSrcQ_eq, hr0, ↓reduceIte, hsub]
      have hx1 : ((redPOf n (r - 1) + redXOf n k - 600 * (n : ℚ) : ℚ) : ℝ) =
          (redPOf n (r - 1) : ℝ) + (redXOf n k : ℝ) - 600 * (n : ℝ) := by push_cast; ring
      have hx2 : ((redPOf n (r - 1) + redXOf n k - 600 * (n : ℚ) + 600 * (n : ℚ) : ℚ) : ℝ) =
          (redPOf n (r - 1) : ℝ) + (redXOf n k : ℝ) := by push_cast; ring
      have hy1 : ((-(-redH n + redAlpha n * ((n - (n - 1 - k) : ℕ) : ℚ) *
            ((n - (n - 1 - k) : ℕ) : ℚ) +
          if redLitInClause ψ (r - 1) (redVarAt n r k) true = true then
            redAlpha n * ((n - (n - 1 - k) : ℕ) : ℚ) / 2 else 0) : ℚ) : ℝ) =
          -(gadBy0 n (n - 1 - k) + gadDT n ψ (r - 1) (n - 1 - k)) := by
        simp only [gadBy0_eq, gadDT_eq]; rw [hv_eq]; split_ifs <;> push_cast <;> ring
      have hy2 : ((-(-redH n + redAlpha n * ((n - (n - 1 - k) : ℕ) : ℚ) *
            ((n - (n - 1 - k) : ℕ) : ℚ)) : ℚ) : ℝ) = -gadBy0 n (n - 1 - k) := by
        simp only [gadBy0_eq]; push_cast; ring
      rw [hx1, hx2, hy1, hy2]
      have hdx2 : gadBx n r k - ((redPOf n (r - 1) : ℝ) + (redXOf n k : ℝ)) =
          2 * (redXOf n (n - 1 - k) : ℝ) - 1200 * (n : ℝ) := by
        simp only [gadBx_val]; nlinarith only [hPr_diff, hSP, hrev, hXk]
      have hdx1 : gadBx n r k + 600 * (n : ℝ) -
          ((redPOf n (r - 1) : ℝ) + (redXOf n k : ℝ) - 600 * (n : ℝ)) =
          2 * (redXOf n (n - 1 - k) : ℝ) := by
        simp only [gadBx_val]; nlinarith only [hPr_diff, hSP, hrev, hXk]
      rw [hdx1, hdx2]
      exact ⟨by linarith only [hby'.2], by linarith only [hby'.1, h1],
        by nlinarith only [hXrev.1, h1], by nlinarith only [hXrev.2, h1],
        by linarith only [hby'.2, hdt'.2], by linarith only [hby'.1, hdt'.1],
        by nlinarith only [hXrev.1, h1], by nlinarith only [hXrev.2, h1]⟩
  have hdD : 0 < gadBx n r k - ((gadgetSrcQ n ψ r k).2.1 : ℝ) := by nlinarith only [hsrc.2.2.1, h1]
  have hdF : 0 < gadBx n r k + 600 * (n : ℝ) - ((gadgetSrcQ n ψ r k).1.1 : ℝ) := by
    nlinarith only [hsrc.2.2.2.2.2.2.1, h1]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [gadSD_eq]; rw [le_div_iff₀ hdD]; simp only [gadYT_eq]
    nlinarith only [hsrc.1, hsrc.2.2.2.1, hby.2, hdt.2, hH, h1]
  · simp only [gadSD_eq]; rw [div_le_iff₀ hdD]; simp only [gadYT_eq]
    nlinarith only [hsrc.2.1, hsrc.2.2.1, hby.1, hdt.1, hH, h1]
  · simp only [gadSF_eq]; rw [le_div_iff₀ hdF]; simp only [gadYF_eq]
    nlinarith only [hsrc.2.2.2.2.1, hsrc.2.2.2.2.2.2.2, hby.2, hH, h1]
  · simp only [gadSF_eq]; rw [div_le_iff₀ hdF]; simp only [gadYF_eq]
    nlinarith only [hsrc.2.2.2.2.2.1, hsrc.2.2.2.2.2.2.1, hby.1, hH, h1]

/-- Lower bound `gadBy0 n k - 1 ≤ yLoc r (g 1)` on `[bx, bx + η]` (for `g1` in `R_T`). -/
private theorem main_pocketD_yLoc_ge {n r k : ℕ} {ψ : CNF ℕ} (hn : 1 ≤ n) (hm : 1 ≤ ψ.length)
    (hr : r < ψ.length) (hk : k < n) {g : EuclideanSpace ℝ (Fin 2)}
    (hg : g ∈ (redChains n ψ hn hm).region)
    (hg1 : gadBx n r k ≤ g 0) (hg2 : g 0 ≤ gadBx n r k + (redEta n : ℝ)) :
    gadBy0 n k - 1 ≤ yLoc r (g 1) := by
  have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hη0 := redEta_pos hn
  have hη1 := redEta_le hn
  have hdt := gadDT_bounds (ψ := ψ) (r := r) hn hk
  have hs := gadSD_gadSF_bounds (ψ := ψ) (r := r) hn hk
  have hverts := gadgetMain_vertices_mem_roundMain (n := n) (ψ := ψ) (r := r) hk
  have hbx_in := mem_roundMainCh_of_roundMain hn hm hr hverts.1
  have hpD_in := mem_roundMainCh_of_roundMain hn hm hr hverts.2.1
  have hlist := gadgetMain_map_eq n ψ r k; dsimp only at hlist
  have hge := evalMain_ge hn hm hg hbx_in hpD_in hg1 hg2 (m := gadBy0 n k - 1)
    fun w hw hw1 hw2 ↦ ?_
  · exact hge
  · have hg' := mainCh_in_gadk hn hm hr hk hw (by linarith only [hw1, h1])
      (by linarith only [hw2, hη1, h1])
    rw [hlist] at hg'; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg'
    rcases hg' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [yLoc_yLoc]; simp only [gadYT_eq]; linarith only [hdt.1]
    · simp only [yLoc_yLoc]
      have hm1 := mul_le_mul_of_nonneg_right hs.2.1 hη0.le
      simp only [gadYT_eq, gadSD_eq] at hm1 ⊢; linarith only [hdt.1, hm1, hη1]
    all_goals linarith only [hw2, hη0, hη1, h1]

/-- Lower bound `gadBy0 n k - 1 ≤ yLoc r (g 1)` on `[xF, xF + η]` (for `g2` in `R_F`). -/
private theorem main_pocketF_yLoc_ge {n r k : ℕ} {ψ : CNF ℕ} (hn : 1 ≤ n) (hm : 1 ≤ ψ.length)
    (hr : r < ψ.length) (hk : k < n) {g : EuclideanSpace ℝ (Fin 2)}
    (hg : g ∈ (redChains n ψ hn hm).region)
    (hg1 : gadBx n r k + 600 * (n : ℝ) ≤ g 0)
    (hg2 : g 0 ≤ gadBx n r k + 600 * (n : ℝ) + (redEta n : ℝ)) :
    gadBy0 n k - 1 ≤ yLoc r (g 1) := by
  have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hη0 := redEta_pos hn
  have hη1 := redEta_le hn
  have hs := gadSD_gadSF_bounds (ψ := ψ) (r := r) hn hk
  have hverts := gadgetMain_vertices_mem_roundMain (n := n) (ψ := ψ) (r := r) hk
  have hxF_in := mem_roundMainCh_of_roundMain hn hm hr hverts.2.2.2.2.1
  have hpF_in := mem_roundMainCh_of_roundMain hn hm hr hverts.2.2.2.2.2.1
  have hlist := gadgetMain_map_eq n ψ r k; dsimp only at hlist
  refine evalMain_ge hn hm hg hxF_in hpF_in hg1 hg2 (m := gadBy0 n k - 1) fun w hw hw1 hw2 ↦ ?_
  have hg' := mainCh_in_gadk hn hm hr hk hw (by linarith only [hw1, h1])
    (by linarith only [hw2, hη1, h1])
  rw [hlist] at hg'; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg'
  rcases hg' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · linarith only [hw1, h1]
  · linarith only [hw1, hη1, h1]
  · linarith only [hw1, h1]
  · linarith only [hw1, hη1, h1]
  · simp only [yLoc_yLoc]; simp only [gadYF_eq]; linarith
  · simp only [yLoc_yLoc]
    have hm1 := mul_le_mul_of_nonneg_right hs.2.2.2 hη0.le
    simp only [gadYF_eq, gadSF_eq] at hm1 ⊢; linarith only [hm1, hη1]
  · linarith only [hw2, hη1, h1]

/-- A FALSE-state `g1(r, j)` cannot see any point `q` at `q 0 ≥ bx(r, j) + 2000 * n` with
`yLoc r (q 1) ≥ -H - 1` (blocked by `xv3(r, j)` on `oppCh(r)`). -/
theorem g1_false_blocked_same_round {n : ℕ} {ψ : CNF ℕ} {hn : 1 ≤ n} {hm : 1 ≤ ψ.length}
    {G : Finset (EuclideanSpace ℝ (Fin 2))} (fc : ForcedCover hn hm G)
    (r : Fin ψ.length) (j : Fin n) (hF : GadgetInFalseState fc r j)
    {q : EuclideanSpace ℝ (Fin 2)}
    (hqx : gadBx n r.1 j.1 + 2000 * (n : ℝ) ≤ q 0)
    (hqy : -(redH n : ℝ) - 1 ≤ yLoc r.1 (q 1))
    (hsees : HalfSees (redChains n ψ hn hm).toSimplePolygon (fc.guardOf (.g1 r j)) q) : False := by
  have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hH := redH_cast n
  have hη0 := redEta_pos hn
  have hη1 := redEta_le hn
  have hby := gadBy0_bounds hn j.2
  have hv3 := gadYv3_bounds (k := j.1) hn
  have hsl := gad_internal_slope_bounds (ψ := ψ) (r := r.1) hn j.2
  set g1 := fc.guardOf (.g1 r j)
  set bx := gadBx n r.1 j.1
  have hu3 := (gadgetOpp_vertices_mem_roundOpp (n := n) (ψ := ψ) (r := r.1) j.2).2.2.1
  have hblk := halfSees_opp_blocker hn hm r.2 hu3 hsees
    (by linarith only [hF.2.1, hη1, h1]) (by linarith only [hqx, h1])
  have hg1_ge : -(redH n : ℝ) + 5999 * (n : ℝ) ^ 2 ≤ yLoc r.1 (g1 1) := by
    have hηH1 : (redEta n : ℝ) * (redH n : ℝ) ≤ 1 := by
      rw [redEta_mul_H hn, div_le_one (by positivity)]; nlinarith only [h1]
    have hSE_eta : gadSE n j.1 * (g1 0 - (bx + 1)) ≤ 1 := by
      have hm1 := mul_le_mul_of_nonneg_left (by linarith only [hF.2.1] :
        g1 0 - (bx + 1) ≤ (redEta n : ℝ)) (by linarith only [hsl.1, h1] : 0 ≤ gadSE n j.1)
      have hm2 := mul_le_mul_of_nonneg_right hsl.2.1 hη0.le
      nlinarith only [hm1, hm2, hηH1, hH, h1]
    simp only [GadgetInFalseState, gadYv1_eq] at hF; nlinarith only [hF.2.2.1, hSE_eta, hby.1, h1]
  have hden_ge : 1998 * (n : ℝ) ≤ q 0 - g1 0 := by linarith only [hqx, hF.2.1, hη1, h1]
  have hnum_le : bx + 200 * (n : ℝ) - g1 0 ≤ 200 * (n : ℝ) := by linarith only [hF.1]
  have hden_pos : 0 < q 0 - g1 0 := by linarith only [hden_ge, h1]
  have hfrac_le : (bx + 200 * (n : ℝ) - g1 0) / (q 0 - g1 0) ≤ 1 / 9 := by
    rw [div_le_div_iff₀ hden_pos (by norm_num)]; linarith only [hnum_le, hden_ge, h1]
  have hfrac_nn : 0 ≤ (bx + 200 * (n : ℝ) - g1 0) / (q 0 - g1 0) :=
    div_nonneg (by linarith only [hF.2.1, hη1, h1]) hden_pos.le
  -- `y1 + (yq - y1) * t ≥ y1 + (-H - 1 - y1) * (1 / 9)` when `yq ≥ -H - 1`
  have hstep1 : yLoc r.1 (g1 1) + (-(redH n : ℝ) - 1 - yLoc r.1 (g1 1)) *
      ((bx + 200 * (n : ℝ) - g1 0) / (q 0 - g1 0)) ≤
      yLoc r.1 (g1 1) + (yLoc r.1 (q 1) - yLoc r.1 (g1 1)) *
        ((bx + 200 * (n : ℝ) - g1 0) / (q 0 - g1 0)) := by
    have := mul_le_mul_of_nonneg_right (by linarith only [hqy] :
      -(redH n : ℝ) - 1 - yLoc r.1 (g1 1) ≤ yLoc r.1 (q 1) - yLoc r.1 (g1 1)) hfrac_nn
    linarith only [this]
  have hstep2 : (-(redH n : ℝ) - 1 - yLoc r.1 (g1 1)) * (1 / 9) ≤
      (-(redH n : ℝ) - 1 - yLoc r.1 (g1 1)) * ((bx + 200 * (n : ℝ) - g1 0) / (q 0 - g1 0)) :=
    mul_le_mul_of_nonpos_left hfrac_le (by nlinarith only [hg1_ge, h1])
  nlinarith only [hblk, hstep1, hstep2, hg1_ge, hv3.2, hby.2, h1]

private theorem prop_param_pack {n : ℕ} (hn : 1 ≤ n) :
    (1 : ℝ) ≤ (n : ℝ) ∧ (redH n : ℝ) = 20000 * (n : ℝ) ^ 2 ∧
    (redSPin n : ℝ) = 38000 * (n : ℝ) ^ 2 + 1400 * (n : ℝ) ∧
    0 < (redEta n : ℝ) ∧ (redEta n : ℝ) ≤ 1 / 10000000000 :=
  ⟨by exact_mod_cast hn, redH_cast n, redSPin_cast hn, redEta_pos hn, redEta_le hn⟩

/-- A FALSE-state `g1(r - 1, jp)` cannot see any point `q` in round `r` with `yLoc r (q 1) ≤ 0`
(blocked by `xv3(r - 1, jp)` on `oppCh(r - 1) = mainCh(r)`). -/
theorem g1_false_blocked_next_round {n : ℕ} {ψ : CNF ℕ} {hn : 1 ≤ n} {hm : 1 ≤ ψ.length}
    {G : Finset (EuclideanSpace ℝ (Fin 2))} (fc : ForcedCover hn hm G)
    (r : Fin ψ.length) (hr1 : 1 ≤ r.1) (jp : Fin n)
    (hF : GadgetInFalseState fc ⟨r.1 - 1, by omega⟩ jp)
    {q : EuclideanSpace ℝ (Fin 2)} (hqx : (redPOf n r.1 : ℝ) ≤ q 0) (hqy : yLoc r.1 (q 1) ≤ 0)
    (hsees : HalfSees (redChains n ψ hn hm).toSimplePolygon
      (fc.guardOf (.g1 ⟨r.1 - 1, by omega⟩ jp)) q) : False := by
  obtain ⟨h1, hH, hSP, hη0, hη1⟩ := prop_param_pack hn
  have hby := gadBy0_bounds hn jp.2
  have hv3 := gadYv3_bounds (k := jp.1) hn
  have hsl := gad_internal_slope_bounds (ψ := ψ) (r := r.1 - 1) hn jp.2
  set rp : Fin ψ.length := ⟨r.1 - 1, by omega⟩
  set g1 := fc.guardOf (.g1 rp jp)
  set bxp := gadBx n rp.1 jp.1
  have hreq : r.1 = rp.1 + 1 := by dsimp only [rp]; omega
  have hPr_diff : (redPOf n r.1 : ℝ) - (redPOf n rp.1 : ℝ) = (redSPin n : ℝ) := by
    conv_lhs => rw [hreq]
    rw [redPOf_cast, redPOf_cast]; push_cast; ring
  have hbxp := gadBx_eq (n := n) (r := rp.1) jp.2
  have hjp_le : (jp.1 : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast jp.2
  have hg1_x_lt3 : g1 0 < bxp + 200 * (n : ℝ) := by linarith only [hF.2.1, hη1, h1]
  have hx3_ltq : bxp + 200 * (n : ℝ) < q 0 := by
    nlinarith only [hqx, hPr_diff, hSP, hbxp, hjp_le, h1]
  have hgq : g1 0 < q 0 := hg1_x_lt3.trans hx3_ltq
  have hreg := (redChains n ψ hn hm).polygonRegion_toSimplePolygon
  have hg_reg : g1 ∈ (redChains n ψ hn hm).region := hreg ▸ ((halfSees_iff _ _ _).mp hsees).1
  have hq_reg : q ∈ (redChains n ψ hn hm).region := hreg ▸ ((halfSees_iff _ _ _).mp hsees).2.1
  have hverts := (halfSees_iff_vertices (redChains n ψ hn hm) hg_reg hq_reg hgq).mp hsees
  have hu3 := (gadgetOpp_vertices_mem_roundOpp (n := n) (ψ := ψ) (r := rp.1) jp.2).2.2.1
  -- `xv3(r - 1, jp)` lies on `oppCh(r - 1)` = `mainCh(r)`, giving `-yv3 ≤ lineHeightLoc`.
  have hblk : -gadYv3 n jp.1 ≤ lineHeightLoc r.1 g1 q (bxp + 200 * (n : ℝ)) := by
    rw [List.mem_map] at hu3; rcases hu3 with ⟨p, hp, hpe⟩
    by_cases hpar : r.1 % 2 = 0
    · have hodd : rp.1 % 2 ≠ 0 := by dsimp only [rp]; omega
      have hmem : (bxp + 200 * (n : ℝ), -gadYv3 n jp.1) ∈ (redChains n ψ hn hm).floor := by
        have h1' := mem_redFloor_of_round (q := p) rp.2 (by simpa [roundFloorQ_eq, hodd] using hp)
        simpa [redChains_floor, hpe, yLoc_eq, hodd] using h1'
      simpa [lineHeightLoc_eq, lineHeight_eq, yLoc_eq, hpar] using hverts.1 _ hmem hg1_x_lt3 hx3_ltq
    · have heven : rp.1 % 2 = 0 := by dsimp only [rp]; omega
      have hmem : (bxp + 200 * (n : ℝ), gadYv3 n jp.1) ∈ (redChains n ψ hn hm).ceil := by
        have h1' := mem_redCeil_of_round (q := p) rp.2 (by simpa [roundCeilQ_eq, heven] using hp)
        simpa [redChains_ceil, hpe, yLoc_eq, heven] using h1'
      have h2' := hverts.2 _ hmem hg1_x_lt3 hx3_ltq
      simp only [lineHeightLoc_eq, lineHeight_eq, yLoc_eq, hpar, ↓reduceIte] at h2' ⊢
      linarith only [h2']
  have hy_flip : yLoc r.1 (g1 1) = -yLoc rp.1 (g1 1) := by
    conv_lhs => rw [hreq]
    exact yLoc_succ rp.1 (g1 1)
  have hg1_hi : yLoc r.1 (g1 1) ≤ (redH n : ℝ) - 5999 * (n : ℝ) ^ 2 := by
    have hηH1 : (redEta n : ℝ) * (redH n : ℝ) ≤ 1 := by
      rw [redEta_mul_H hn, div_le_one (by positivity)]; nlinarith only [h1]
    have hSE_eta : gadSE n jp.1 * (g1 0 - (bxp + 1)) ≤ 1 := by
      have hm1 := mul_le_mul_of_nonneg_left (by linarith only [hF.2.1] :
        g1 0 - (bxp + 1) ≤ (redEta n : ℝ))
        (by linarith only [hsl.1, h1] : 0 ≤ gadSE n jp.1)
      have hm2 := mul_le_mul_of_nonneg_right hsl.2.1 hη0.le
      nlinarith only [hm1, hm2, hηH1, hH, h1]
    rw [hy_flip]; simp only [GadgetInFalseState, gadYv1_eq] at hF
    nlinarith only [hF.2.2.1, hSE_eta, hby.1, h1]
  have hq_le : yLoc r.1 (q 1) ≤ (redH n : ℝ) - 5999 * (n : ℝ) ^ 2 := by nlinarith only [hqy, hH, h1]
  have hlin := (lineHeightLoc_between hg1_x_lt3.le hx3_ltq.le hgq (min_le_left _ _)
    (min_le_right _ _) hg1_hi hq_le).2
  nlinarith only [hblk, hlin, hv3.2, hby.2, h1]

/-- Pinhole blocker elimination: if `g 0 < P_r < q 0` and `(q 0 - P_r) * yLoc r (g 1) +
(P_r - g 0) * yLoc r (q 1) > 30 * n * (q 0 - g 0)`, then `¬ HalfSees P g q`. -/
theorem pinhole_blocks_cross {n r : ℕ} {ψ : CNF ℕ} (hn : 1 ≤ n) (hm : 1 ≤ ψ.length)
    (hr : r < ψ.length) {g q : EuclideanSpace ℝ (Fin 2)}
    (hgP : g 0 < (redPOf n r : ℝ)) (hPq : (redPOf n r : ℝ) < q 0)
    (hgt : 30 * (n : ℝ) * (q 0 - g 0) <
      yLoc r (g 1) * (q 0 - (redPOf n r : ℝ)) + yLoc r (q 1) * ((redPOf n r : ℝ) - g 0))
    (hsees : HalfSees (redChains n ψ hn hm).toSimplePolygon g q) : False := by
  have hpin : ((redPOf n r : ℝ), yLoc r (30 * (n : ℝ))) ∈ (roundOppQ n ψ r).map qToR := by
    have h0 : redPtQ r (redPOf n r) (30 * (n : ℚ)) ∈ roundOppQ n ψ r := by
      simp [roundOppQ_eq, anchorOppQ_eq]
    convert List.mem_map_of_mem h0 using 1; simp [qToR_redPtQ]
  have hblk := halfSees_opp_blocker hn hm hr hpin hsees hgP hPq
  have hden : 0 < q 0 - g 0 := sub_pos.mpr (hgP.trans hPq)
  have hmul := mul_le_mul_of_nonneg_right hblk hden.le
  have hsimp : (yLoc r (g 1) + (yLoc r (q 1) - yLoc r (g 1)) *
      (((redPOf n r : ℝ) - g 0) / (q 0 - g 0))) * (q 0 - g 0) =
      yLoc r (g 1) * (q 0 - (redPOf n r : ℝ)) + yLoc r (q 1) * ((redPOf n r : ℝ) - g 0) := by
    field_simp [hden.ne']; ring
  linarith only [hmul, hsimp, hgt]

/-! ### Double Induction Classifying All Variable Gadgets -/

private theorem no_external_prev_round_guard {n : ℕ} {ψ : CNF ℕ} {hn : 1 ≤ n} {hm : 1 ≤ ψ.length}
    {G : Finset (EuclideanSpace ℝ (Fin 2))} (fc : ForcedCover hn hm G)
    (r : Fin ψ.length) (hr1 : 1 ≤ r.1) (k : Fin n) (jp : Fin n)
    (ih_prev : ∀ (rp : Fin ψ.length), rp.1 < r.1 → ∀ (jp : Fin n),
      if forcedAssign fc (redVarAt n rp.1 jp.1) = true then GadgetInTrueState fc rp jp
      else GadgetInFalseState fc rp jp)
    (s : RedSlot n ψ.length)
    (hs_jp : s = .g1 ⟨r.1 - 1, by omega⟩ jp ∨ s = .g2 ⟨r.1 - 1, by omega⟩ jp) :
    (forcedAssign fc (redVarAt n r.1 k.1) = true →
      ¬ HalfSees (redChains n ψ hn hm).toSimplePolygon (fc.guardOf s) (redPtD n ψ r.1 k.1)) ∧
    (forcedAssign fc (redVarAt n r.1 k.1) = false →
      ¬ HalfSees (redChains n ψ hn hm).toSimplePolygon (fc.guardOf s) (redPtF n ψ r.1 k.1)) := by
  obtain ⟨h1, hH, hSP, hη0, hη1⟩ := prop_param_pack hn
  have hδ0 := redDeltaH_pos hn
  have hηH1 : (redEta n : ℝ) * (redH n : ℝ) ≤ 1 := by
    rw [redEta_mul_H hn, div_le_one (by positivity)]; nlinarith only [h1]
  have hsH_eta : gadSH n * (redEta n : ℝ) ≤ 1 := by
    have hδ1 : (redDeltaH n : ℝ) ≤ 1 := by
      have := redDeltaH_mul_sq hn; nlinarith only [this, hδ0, h1]
    have hm' := mul_le_mul_of_nonneg_right
      (by simp only [gadSH_eq]; nlinarith only [hδ1, h1] : gadSH n ≤ 501 * (n : ℝ) ^ 2) hη0.le
    nlinarith only [hm', hηH1, hH, hη0]
  have hby := gadBy0_bounds hn k.2
  have hdt := gadDT_bounds (ψ := ψ) (r := r.1) hn k.2
  have hsDF := gadSD_gadSF_bounds (ψ := ψ) (r := r.1) hn k.2
  have hvertsM := gadgetMain_vertices_mem_roundMain (n := n) (ψ := ψ) (r := r.1) k.2
  have hXrev := redXOf_bounds (by omega : n - 1 - k.1 < n)
  set g := fc.guardOf s
  have hgy := fc.guardOf_y_bounds s r.1
  have hcommon : (HalfSees (redChains n ψ hn hm).toSimplePolygon g (redPtD n ψ r.1 k.1) →
      g 0 ≤ gadBx n r.1 k.1 + (redEta n : ℝ) ∧
        (g 0 < gadBx n r.1 k.1 →
          gadYT n ψ r.1 k.1 + gadSD n ψ r.1 k.1 * (gadBx n r.1 k.1 - g 0) ≤ yLoc r.1 (g 1))) ∧
      (HalfSees (redChains n ψ hn hm).toSimplePolygon g (redPtF n ψ r.1 k.1) →
      g 0 ≤ gadBx n r.1 k.1 + 600 * (n : ℝ) + (redEta n : ℝ) ∧
        (g 0 < gadBx n r.1 k.1 + 600 * (n : ℝ) →
          gadYF n k.1 + gadSF n ψ r.1 k.1 * (gadBx n r.1 k.1 + 600 * (n : ℝ) - g 0) ≤
            yLoc r.1 (g 1))) :=
    ⟨fun hD ↦ halfSees_main_pocket_imp hn hm r.2 hη0 hvertsM.1 hD,
     fun hF ↦ halfSees_main_pocket_imp hn hm r.2 hη0 hvertsM.2.2.2.2.1 hF⟩
  have hr0 : r.1 ≠ 0 := by omega
  set rp : Fin ψ.length := ⟨r.1 - 1, by omega⟩
  have hreq : r.1 = rp.1 + 1 := by dsimp only [rp]; omega
  have hPr_diff : (redPOf n r.1 : ℝ) - (redPOf n rp.1 : ℝ) = (redSPin n : ℝ) := by
    conv_lhs => rw [hreq]
    rw [redPOf_cast, redPOf_cast]; push_cast; ring
  have hk0 : (0 : ℝ) ≤ (k.1 : ℝ) := Nat.cast_nonneg _
  have hbx := gadBx_eq (n := n) (r := r.1) k.2
  have hpD_geP : (redPOf n r.1 : ℝ) ≤ (redPtD n ψ r.1 k.1) 0 := by
    simp only [redPtD_eq, mkPlane_zero]; nlinarith only [hbx, hk0, hη0, h1]
  have hpF_geP : (redPOf n r.1 : ℝ) ≤ (redPtF n ψ r.1 k.1) 0 := by
    simp only [redPtF_eq, mkPlane_zero]; nlinarith only [hbx, hk0, hη0, h1]
  have hst := ih_prev rp (by dsimp only [rp]; omega) jp
  have hbxp := gadBx_eq (n := n) (r := rp.1) jp.2
  have hbyp := gadBy0_bounds hn jp.2
  have hdtp := gadDT_bounds (ψ := ψ) (r := rp.1) hn jp.2
  have hjp_le : (jp.1 : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast jp.2
  have hjp0 : (0 : ℝ) ≤ (jp.1 : ℝ) := Nat.cast_nonneg _
  have hy_flip : yLoc r.1 (g 1) = -yLoc rp.1 (g 1) := by
    conv_lhs => rw [hreq]
    exact yLoc_succ rp.1 (g 1)
  have hkp_idx : n - 1 - k.1 < n := by omega
  have hbx_kp := gadBx_eq (n := n) (r := rp.1) hkp_idx
  have hsub_kp : ((n - 1 - k.1 : ℕ) : ℝ) = (n : ℝ) - 1 - (k.1 : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub hn]; simp
  have hPr_sub_bxkp : (redPOf n r.1 : ℝ) - gadBx n rp.1 (n - 1 - k.1) =
      (redXOf n (n - 1 - k.1) : ℝ) := by
    have hXk := redXOf_cast n k.1
    have hrev := redXOf_rev k.2
    have : gadBx n rp.1 (n - 1 - k.1) =
        (redPOf n rp.1 : ℝ) + (redXOf n k.1 : ℝ) - 600 * (n : ℝ) := by
      simp only [gadBx_val]; rw [(by omega : n - 1 - (n - 1 - k.1) = k.1)]
    nlinarith only [this, hPr_diff, hSP, hrev, hXk]
  have hbx_sub_Pr : gadBx n r.1 k.1 - (redPOf n r.1 : ℝ) =
      (redXOf n (n - 1 - k.1) : ℝ) - 600 * (n : ℝ) := by simp only [gadBx_val]; ring
  -- Eliminate `g1(r - 1, jp)` in FALSE state immediately via `xv3(r - 1, jp)`!
  by_cases hAF : forcedAssign fc (redVarAt n rp.1 jp.1) = false ∧ s = .g1 rp jp
  · rcases hAF with ⟨hbf, hs_eq⟩
    have hg_eq : g = fc.guardOf (.g1 rp jp) := by dsimp only [g]; rw [hs_eq]
    rw [hg_eq]
    simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hst
    refine ⟨fun _ hD ↦ g1_false_blocked_next_round fc r hr1 jp hst hpD_geP ?_ hD,
      fun _ hF ↦ g1_false_blocked_next_round fc r hr1 jp hst hpF_geP ?_ hF⟩
    · simp only [redPtD_eq, mkPlane_one, yLoc_yLoc]
      have hnn := mul_nonneg (by linarith only [hsDF.1] : 0 ≤ gadSD n ψ r.1 k.1) hη0.le
      simp only [gadYT_eq]; nlinarith only [hby.2, hdt.2, hH, hnn, h1]
    · simp only [redPtF_eq, mkPlane_one, yLoc_yLoc]
      have hnn := mul_nonneg (by linarith only [hsDF.2.2.1] : 0 ≤ gadSF n ψ r.1 k.1) hη0.le
      simp only [gadYF_eq]; nlinarith only [hby.2, hH, hnn, h1]
  -- In the remaining 3 cases (`R_T`, `R_AT`, `R_F`), `yLoc r (g 1) ≥ H - 2` and
  -- `g 0 ∈ [bxp, bxp + 600*n + η]`.
  have hg_box : gadBx n rp.1 jp.1 - 1 ≤ g 0 ∧
      g 0 ≤ gadBx n rp.1 jp.1 + 600 * (n : ℝ) + (redEta n : ℝ) ∧
      (redH n : ℝ) - 3 ≤ yLoc r.1 (g 1) := by
    by_cases hbt : forcedAssign fc (redVarAt n rp.1 jp.1) = true
    · simp only [hbt, ↓reduceIte] at hst
      have hsG_eta : gadSG n ψ rp.1 jp.1 * (redEta n : ℝ) ≤ 1 := by
        have hm' := mul_le_mul_of_nonneg_right
          (gad_internal_slope_bounds (ψ := ψ) (r := rp.1) hn jp.2).2.2.2.2.2 hη0.le
        nlinarith only [hm', hηH1, hH, h1]
      rcases hs_jp with hs_eq | hs_eq
      · have hg_eq : g = fc.guardOf (.g1 rp jp) := by dsimp only [g]; rw [hs_eq]
        rw [hg_eq] at hy_flip ⊢
        refine ⟨by linarith only [hst.1], by linarith only [hst.2.1, h1], ?_⟩
        rw [hy_flip]; simp only [GadgetInTrueState, gadYT_eq] at hst
        linarith only [hst.2.2.2.1, hbyp.2, hdtp.2, hsG_eta]
      · have hg_eq : g = fc.guardOf (.g2 rp jp) := by dsimp only [g]; rw [hs_eq]
        rw [hg_eq] at hy_flip ⊢
        refine ⟨by linarith only [hst.2.2.2.2.1, h1], by linarith only [hst.2.2.2.2.2.1], ?_⟩
        rw [hy_flip]; simp only [GadgetInTrueState, gadYv11_eq] at hst
        linarith only [hst.2.2.2.2.2.2, hbyp.2, hsH_eta, h1]
    · have hbf : forcedAssign fc (redVarAt n rp.1 jp.1) = false :=
        Bool.eq_false_iff.mpr hbt
      have hs2' : s = .g2 rp jp := by
        rcases hs_jp with h | h
        · exact absurd ⟨hbf, h⟩ hAF
        · exact h
      have hg_eq : g = fc.guardOf (.g2 rp jp) := by dsimp only [g]; rw [hs2']
      rw [hg_eq] at hy_flip ⊢; simp only [hbt] at hst
      have hδ1 : (redDeltaH n : ℝ) ≤ 1 := by
        have := redDeltaH_mul_sq hn; nlinarith only [this, hδ0, h1]
      have hδ_div : (redDeltaH n : ℝ) / (486 * (n : ℝ)) ≤ 1 := by
        rw [div_le_one (by linarith only [h1])]; linarith only [hδ1, h1]
      refine ⟨by linarith only [hst.2.2.2.1, hδ_div, h1], hst.2.2.2.2.1, ?_⟩
      rw [hy_flip]; dsimp only [GadgetInFalseState] at hst
      linarith only [hst.2.2.2.2.2.2, hbyp.2, hδ1, hsH_eta]
  have hg_ltP : g 0 < (redPOf n r.1 : ℝ) := by
    nlinarith only [hg_box.2.1, hPr_diff, hSP, hbxp, hjp_le, hη1, h1]
  have hsrc_r :
      ((gadgetSrcQ n ψ r.1 k.1).1.1 : ℝ) = gadBx n rp.1 (n - 1 - k.1) ∧
      ((gadgetSrcQ n ψ r.1 k.1).2.1 : ℝ) = gadBx n rp.1 (n - 1 - k.1) + 600 * (n : ℝ) ∧
      (redH n : ℝ) - 1 / 50 ≤ ((gadgetSrcQ n ψ r.1 k.1).1.2 : ℝ) ∧
      (redH n : ℝ) - 1 / 50 ≤ ((gadgetSrcQ n ψ r.1 k.1).2.2 : ℝ) := by
    have hsub : n - 1 - (n - 1 - k.1) = k.1 := by omega
    have hbykp := gadBy0_bounds hn hkp_idx
    have hdtkp := gadDT_bounds (ψ := ψ) (r := rp.1) hn hkp_idx
    have hv_eq := redVarAt_prev hr1 k.2
    have hne0 : r.1 ≠ 0 := by omega
    simp only [gadgetSrcQ_eq, hne0, ↓reduceIte, hsub]
    have hx1 : ((redPOf n (r.1 - 1) + redXOf n k.1 - 600 * (n : ℚ) : ℚ) : ℝ) =
        gadBx n rp.1 (n - 1 - k.1) := by
      simp only [gadBx_val, rp]; rw [hsub]; push_cast; ring
    have hx2 : ((redPOf n (r.1 - 1) + redXOf n k.1 - 600 * (n : ℚ) + 600 * (n : ℚ) : ℚ) : ℝ) =
        gadBx n rp.1 (n - 1 - k.1) + 600 * (n : ℝ) := by
      simp only [gadBx_val, rp]; rw [hsub]; push_cast; ring
    have hy1 : ((-(-redH n + redAlpha n * ((n - (n - 1 - k.1) : ℕ) : ℚ) *
          ((n - (n - 1 - k.1) : ℕ) : ℚ) +
        if redLitInClause ψ (r.1 - 1) (redVarAt n r.1 k.1) true = true then
          redAlpha n * ((n - (n - 1 - k.1) : ℕ) : ℚ) / 2 else 0) : ℚ) : ℝ) =
        -(gadBy0 n (n - 1 - k.1) + gadDT n ψ rp.1 (n - 1 - k.1)) := by
      simp only [gadBy0_eq, gadDT_eq, rp]; rw [hv_eq]; split_ifs <;> push_cast <;> ring
    have hy2 : ((-(-redH n + redAlpha n * ((n - (n - 1 - k.1) : ℕ) : ℚ) *
          ((n - (n - 1 - k.1) : ℕ) : ℚ)) : ℚ) : ℝ) = -gadBy0 n (n - 1 - k.1) := by
      simp only [gadBy0_eq]; push_cast; ring
    rw [hx1, hx2, hy1, hy2]
    exact ⟨rfl, rfl, by linarith only [hbykp.2, hdtkp.2], by linarith only [hbykp.2]⟩
  rcases lt_trichotomy jp.1 (n - 1 - k.1) with hlt' | heq' | hgt'
  · -- `jp < n - 1 - k`: `g 0 ≤ bx(rp, kp) - 1400*n + η`, so `pD`/`pF` force
    -- `yLoc r (g 1) ≥ H + 1200*n`.
    have hjp_lt : (jp.1 : ℝ) + 1 ≤ ((n - 1 - k.1 : ℕ) : ℝ) := by exact_mod_cast hlt'
    have hgap_x : g 0 + 1399 * (n : ℝ) ≤ gadBx n rp.1 (n - 1 - k.1) := by
      nlinarith only [hg_box.2.1, hbxp, hbx_kp, hjp_lt, hη1, h1]
    have hdenD : 0 < gadBx n r.1 k.1 - (gadBx n rp.1 (n - 1 - k.1) + 600 * (n : ℝ)) := by
      nlinarith only [hbx_sub_Pr, hPr_sub_bxkp, hXrev.1, h1]
    have hdenF : 0 < gadBx n r.1 k.1 + 600 * (n : ℝ) - gadBx n rp.1 (n - 1 - k.1) := by
      nlinarith only [hbx_sub_Pr, hPr_sub_bxkp, hXrev.1, h1]
    refine ⟨fun _ hD ↦ ?_, fun _ hF ↦ ?_⟩
    · have hge := (hcommon.1 hD).2 (by nlinarith only [hg_ltP, hbx_sub_Pr, hXrev.1, h1])
      have hid : gadYT n ψ r.1 k.1 +
          gadSD n ψ r.1 k.1 * (gadBx n r.1 k.1 - (gadBx n rp.1 (n - 1 - k.1) + 600 * (n : ℝ))) =
          ((gadgetSrcQ n ψ r.1 k.1).2.2 : ℝ) := by
        simp only [gadSD_eq]; rw [hsrc_r.2.1, div_mul_cancel₀ _ hdenD.ne']; ring
      have hm1 := mul_le_mul_of_nonneg_right hsDF.1
        (by linarith only [hgap_x, h1] : 0 ≤ gadBx n rp.1 (n - 1 - k.1) + 600 * (n : ℝ) - g 0)
      have hsplit : gadYT n ψ r.1 k.1 + gadSD n ψ r.1 k.1 * (gadBx n r.1 k.1 - g 0) =
          ((gadgetSrcQ n ψ r.1 k.1).2.2 : ℝ) +
            gadSD n ψ r.1 k.1 * (gadBx n rp.1 (n - 1 - k.1) + 600 * (n : ℝ) - g 0) := by
        linarith only [hid, (by ring : gadSD n ψ r.1 k.1 * (gadBx n r.1 k.1 - g 0) =
          gadSD n ψ r.1 k.1 *
            (gadBx n r.1 k.1 - (gadBx n rp.1 (n - 1 - k.1) + 600 * (n : ℝ))) +
            gadSD n ψ r.1 k.1 * (gadBx n rp.1 (n - 1 - k.1) + 600 * (n : ℝ) - g 0))]
      linarith only [hge, hsplit, hm1, hsrc_r.2.2.2, hgap_x, hgy.2, h1]
    · have hge := (hcommon.2 hF).2 (by nlinarith only [hg_ltP, hbx_sub_Pr, hXrev.1, h1])
      have hid : gadYF n k.1 +
          gadSF n ψ r.1 k.1 * (gadBx n r.1 k.1 + 600 * (n : ℝ) - gadBx n rp.1 (n - 1 - k.1)) =
          ((gadgetSrcQ n ψ r.1 k.1).1.2 : ℝ) := by
        simp only [gadSF_eq]; rw [hsrc_r.1, div_mul_cancel₀ _ hdenF.ne']; ring
      have hm1 := mul_le_mul_of_nonneg_right hsDF.2.2.1
        (by linarith only [hgap_x, h1] : 0 ≤ gadBx n rp.1 (n - 1 - k.1) - g 0)
      have hsplit : gadYF n k.1 + gadSF n ψ r.1 k.1 * (gadBx n r.1 k.1 + 600 * (n : ℝ) - g 0) =
          ((gadgetSrcQ n ψ r.1 k.1).1.2 : ℝ) +
            gadSF n ψ r.1 k.1 * (gadBx n rp.1 (n - 1 - k.1) - g 0) := by
        linarith only [hid, (by ring :
          gadSF n ψ r.1 k.1 * (gadBx n r.1 k.1 + 600 * (n : ℝ) - g 0) =
            gadSF n ψ r.1 k.1 *
              (gadBx n r.1 k.1 + 600 * (n : ℝ) - gadBx n rp.1 (n - 1 - k.1)) +
              gadSF n ψ r.1 k.1 * (gadBx n rp.1 (n - 1 - k.1) - g 0))]
      linarith only [hge, hsplit, hm1, hsrc_r.2.2.1, hgap_x, hgy.2, h1]
  · -- `jp = n - 1 - k`: same variable! Check state mismatch (`true → ¬pD`, `false → ¬pF`)!
    have hv_same : redVarAt n rp.1 jp.1 = redVarAt n r.1 k.1 := by
      have : jp.1 = n - 1 - k.1 := heq'
      rw [this]; exact redVarAt_prev hr1 k.2
    have hbx_eq : gadBx n rp.1 jp.1 = gadBx n rp.1 (n - 1 - k.1) := by rw [heq']
    rw [hv_same] at hst
    refine ⟨fun ht hD ↦ ?_, fun hf hF ↦ ?_⟩
    · simp only [ht, ↓reduceIte] at hst
      rcases hs_jp with hs_eq | hs_eq
      · have hg_eq : g = fc.guardOf (.g1 rp jp) := by dsimp only [g]; rw [hs_eq]
        dsimp only [GadgetInTrueState] at hst; rw [← hg_eq] at hst
        -- `g1 ∈ R_T(r - 1, kp)` cannot see `pD(r, k)` (`yLoc r ≤ H + 1` vs `req ≥ H + 599*n`)!
        have hgy_hi : yLoc r.1 (g 1) ≤ (redH n : ℝ) + 2 := by
          rw [hy_flip]; linarith only [hst.2.2.1, hbyp.1]
        have hlt_bx : g 0 < gadBx n r.1 k.1 := by
          nlinarith only [hg_ltP, hbx_sub_Pr, hXrev.1, h1]
        have hge := (hcommon.1 hD).2 hlt_bx
        have hdenD : 0 < gadBx n r.1 k.1 - (gadBx n rp.1 (n - 1 - k.1) + 600 * (n : ℝ)) := by
          nlinarith only [hbx_sub_Pr, hPr_sub_bxkp, hXrev.1, h1]
        have hid : gadYT n ψ r.1 k.1 +
            gadSD n ψ r.1 k.1 *
              (gadBx n r.1 k.1 - (gadBx n rp.1 (n - 1 - k.1) + 600 * (n : ℝ))) =
            ((gadgetSrcQ n ψ r.1 k.1).2.2 : ℝ) := by
          simp only [gadSD_eq]; rw [hsrc_r.2.1, div_mul_cancel₀ _ hdenD.ne']; ring
        have hdx_ge : 599 * (n : ℝ) ≤ gadBx n rp.1 (n - 1 - k.1) + 600 * (n : ℝ) - g 0 := by
          linarith only [hst.2.1, hbx_eq, hη1, h1]
        have hm1 := mul_le_mul_of_nonneg_right hsDF.1
          (by linarith only [hdx_ge, h1] :
            0 ≤ gadBx n rp.1 (n - 1 - k.1) + 600 * (n : ℝ) - g 0)
        have hsplit : gadYT n ψ r.1 k.1 + gadSD n ψ r.1 k.1 * (gadBx n r.1 k.1 - g 0) =
            ((gadgetSrcQ n ψ r.1 k.1).2.2 : ℝ) +
              gadSD n ψ r.1 k.1 * (gadBx n rp.1 (n - 1 - k.1) + 600 * (n : ℝ) - g 0) := by
          linarith only [hid, (by ring : gadSD n ψ r.1 k.1 * (gadBx n r.1 k.1 - g 0) =
            gadSD n ψ r.1 k.1 *
              (gadBx n r.1 k.1 - (gadBx n rp.1 (n - 1 - k.1) + 600 * (n : ℝ))) +
              gadSD n ψ r.1 k.1 * (gadBx n rp.1 (n - 1 - k.1) + 600 * (n : ℝ) - g 0))]
        linarith only [hge, hsplit, hm1, hsrc_r.2.2.2, hdx_ge, hgy_hi, h1]
      · have hg_eq : g = fc.guardOf (.g2 rp jp) := by dsimp only [g]; rw [hs_eq]
        simp only [GadgetInTrueState, gadYv11_eq] at hst; rw [← hg_eq] at hst
        -- `g2 ∈ R_AT(r - 1, kp)` (`yLoc r ≥ H + 498*n`) blocked from `pD(r, k)` by pinhole!
        have hgy_ge : (redH n : ℝ) + 498 * (n : ℝ) ≤ yLoc r.1 (g 1) := by
          rw [hy_flip]
          linarith only [hst.2.2.2.2.2.2, hbyp.2, hsH_eta, h1]
        have hPg_le : (redPOf n r.1 : ℝ) - g 0 ≤
            (redXOf n (n - 1 - k.1) : ℝ) - 600 * (n : ℝ) + 2 := by
          linarith only [hst.2.2.2.2.1, hbx_eq, hPr_sub_bxkp]
        have hqP_ge : (redXOf n (n - 1 - k.1) : ℝ) - 600 * (n : ℝ) ≤
            (redPtD n ψ r.1 k.1) 0 - (redPOf n r.1 : ℝ) := by
          simp only [redPtD_eq, mkPlane_zero]; linarith only [hbx_sub_Pr, hη0]
        have hqy : -(redH n : ℝ) - 1 ≤ yLoc r.1 ((redPtD n ψ r.1 k.1) 1) := by
          simp only [redPtD_eq, mkPlane_one, yLoc_yLoc]
          have hm1 := mul_le_mul_of_nonneg_right hsDF.2.1 hη0.le
          simp only [gadYT_eq]; linarith only [hby.1, hdt.1, hm1, hη1]
        have h1' : ((redH n : ℝ) + 498 * (n : ℝ)) *
            ((redXOf n (n - 1 - k.1) : ℝ) - 600 * (n : ℝ)) ≤
            yLoc r.1 (g 1) * ((redPtD n ψ r.1 k.1) 0 - (redPOf n r.1 : ℝ)) :=
          mul_le_mul hgy_ge hqP_ge (by nlinarith only [hXrev.1, h1])
            (by nlinarith only [hgy_ge, hH, h1])
        have h2' : (-(redH n : ℝ) - 1) *
            ((redXOf n (n - 1 - k.1) : ℝ) - 600 * (n : ℝ) + 2) ≤
            yLoc r.1 ((redPtD n ψ r.1 k.1) 1) * ((redPOf n r.1 : ℝ) - g 0) :=
          (mul_le_mul_of_nonpos_left hPg_le (by nlinarith only [hH, h1])).trans
            (mul_le_mul_of_nonneg_right hqy (sub_pos.mpr hg_ltP).le)
        have hdx_le : (redPtD n ψ r.1 k.1) 0 - g 0 ≤ 40000 * (n : ℝ) ^ 2 := by
          simp only [redPtD_eq, mkPlane_zero]
          nlinarith only [hbx_sub_Pr, hPg_le, hXrev.2, hη1, h1]
        exact pinhole_blocks_cross hn hm r.2 hg_ltP (by nlinarith only [hqP_ge, hXrev.1, h1])
          (by nlinarith only [h1', h2', hXrev.1, hXrev.2, hH, hdx_le, h1]) hD
    · -- `forcedAssign fc v = false`: `g2 ∈ R_F(r - 1, kp)` blocked from `pF(r, k)` by pinhole!
      have hs2' : s = .g2 rp jp := by
        rcases hs_jp with h | h
        · exfalso; apply hAF; rw [hv_same]; exact ⟨hf, h⟩
        · exact h
      have hg_eq : g = fc.guardOf (.g2 rp jp) := by dsimp only [g]; rw [hs2']
      simp only [hf, Bool.false_eq_true, ↓reduceIte] at hst
      dsimp only [GadgetInFalseState] at hst; rw [← hg_eq] at hst
      have hδ1 : (redDeltaH n : ℝ) ≤ 1 := by
        have := redDeltaH_mul_sq hn; nlinarith only [this, hδ0, h1]
      have hδ_div : (redDeltaH n : ℝ) / (486 * (n : ℝ)) ≤ 1 := by
        rw [div_le_one (by linarith only [h1])]; linarith only [hδ1, h1]
      have hPg_le : (redPOf n r.1 : ℝ) - g 0 ≤
          (redXOf n (n - 1 - k.1) : ℝ) - 600 * (n : ℝ) + 1 := by
        linarith only [hst.2.2.2.1, hbx_eq, hPr_sub_bxkp, hδ_div]
      have hqP_ge : (redXOf n (n - 1 - k.1) : ℝ) ≤
          (redPtF n ψ r.1 k.1) 0 - (redPOf n r.1 : ℝ) := by
        simp only [redPtF_eq, mkPlane_zero]; linarith only [hbx_sub_Pr, hη0]
      have hqy : -(redH n : ℝ) - 1 ≤ yLoc r.1 ((redPtF n ψ r.1 k.1) 1) := by
        simp only [redPtF_eq, mkPlane_one, yLoc_yLoc]
        have hm1 := mul_le_mul_of_nonneg_right hsDF.2.2.2 hη0.le
        simp only [gadYF_eq]; linarith only [hby.1, hm1, hη1]
      have h1' : ((redH n : ℝ) - 3) * (redXOf n (n - 1 - k.1) : ℝ) ≤
          yLoc r.1 (g 1) * ((redPtF n ψ r.1 k.1) 0 - (redPOf n r.1 : ℝ)) :=
        mul_le_mul hg_box.2.2 hqP_ge (by nlinarith only [hXrev.1, h1])
          (by nlinarith only [hg_box.2.2, hH, h1])
      have h2' : (-(redH n : ℝ) - 1) *
          ((redXOf n (n - 1 - k.1) : ℝ) - 600 * (n : ℝ) + 1) ≤
          yLoc r.1 ((redPtF n ψ r.1 k.1) 1) * ((redPOf n r.1 : ℝ) - g 0) :=
        (mul_le_mul_of_nonpos_left hPg_le (by nlinarith only [hH, h1])).trans
          (mul_le_mul_of_nonneg_right hqy (sub_pos.mpr hg_ltP).le)
      have hdx_le : (redPtF n ψ r.1 k.1) 0 - g 0 ≤ 40000 * (n : ℝ) ^ 2 := by
        simp only [redPtF_eq, mkPlane_zero]
        nlinarith only [hbx_sub_Pr, hPg_le, hXrev.2, hη1, h1]
      exact pinhole_blocks_cross hn hm r.2 hg_ltP (by nlinarith only [hqP_ge, hXrev.1, h1])
        (by nlinarith only [h1', h2', hXrev.1, hXrev.2, hH, hdx_le, h1]) hF
  · -- `jp > n - 1 - k`: `P_r - g 0 ≤ X_v - 2000*n + 1`, blocked by pinhole `(P_r, 30 * n)`!
    have hjp_gt : ((n - 1 - k.1 : ℕ) : ℝ) + 1 ≤ (jp.1 : ℝ) := by exact_mod_cast hgt'
    have hPg_le : (redPOf n r.1 : ℝ) - g 0 ≤
        (redXOf n (n - 1 - k.1) : ℝ) - 2000 * (n : ℝ) + 1 := by
      nlinarith only [hg_box.1, hbxp, hbx_kp, hjp_gt, hPr_sub_bxkp, h1]
    refine ⟨fun _ hD ↦ ?_, fun _ hF ↦ ?_⟩
    · have hqP_ge : (redXOf n (n - 1 - k.1) : ℝ) - 600 * (n : ℝ) ≤
          (redPtD n ψ r.1 k.1) 0 - (redPOf n r.1 : ℝ) := by
        simp only [redPtD_eq, mkPlane_zero]; linarith only [hbx_sub_Pr, hη0]
      have hqy : -(redH n : ℝ) - 1 ≤ yLoc r.1 ((redPtD n ψ r.1 k.1) 1) := by
        simp only [redPtD_eq, mkPlane_one, yLoc_yLoc]
        have hm1 := mul_le_mul_of_nonneg_right hsDF.2.1 hη0.le
        simp only [gadYT_eq]; linarith only [hby.1, hdt.1, hm1, hη1]
      have h1' : ((redH n : ℝ) - 3) * ((redXOf n (n - 1 - k.1) : ℝ) - 600 * (n : ℝ)) ≤
          yLoc r.1 (g 1) * ((redPtD n ψ r.1 k.1) 0 - (redPOf n r.1 : ℝ)) :=
        mul_le_mul hg_box.2.2 hqP_ge (by nlinarith only [hXrev.1, h1])
          (by nlinarith only [hg_box.2.2, hH, h1])
      have h2' : (-(redH n : ℝ) - 1) *
          ((redXOf n (n - 1 - k.1) : ℝ) - 2000 * (n : ℝ) + 1) ≤
          yLoc r.1 ((redPtD n ψ r.1 k.1) 1) * ((redPOf n r.1 : ℝ) - g 0) :=
        (mul_le_mul_of_nonpos_left hPg_le (by nlinarith only [hH, h1])).trans
          (mul_le_mul_of_nonneg_right hqy (sub_pos.mpr hg_ltP).le)
      have hdx_le : (redPtD n ψ r.1 k.1) 0 - g 0 ≤ 40000 * (n : ℝ) ^ 2 := by
        simp only [redPtD_eq, mkPlane_zero]
        nlinarith only [hbx_sub_Pr, hPg_le, hXrev.2, hη1, h1]
      exact pinhole_blocks_cross hn hm r.2 hg_ltP (by nlinarith only [hqP_ge, hXrev.1, h1])
        (by nlinarith only [h1', h2', hXrev.1, hXrev.2, hH, hdx_le, h1]) hD
    · have hqP_ge : (redXOf n (n - 1 - k.1) : ℝ) ≤
          (redPtF n ψ r.1 k.1) 0 - (redPOf n r.1 : ℝ) := by
        simp only [redPtF_eq, mkPlane_zero]; linarith only [hbx_sub_Pr, hη0]
      have hqy : -(redH n : ℝ) - 1 ≤ yLoc r.1 ((redPtF n ψ r.1 k.1) 1) := by
        simp only [redPtF_eq, mkPlane_one, yLoc_yLoc]
        have hm1 := mul_le_mul_of_nonneg_right hsDF.2.2.2 hη0.le
        simp only [gadYF_eq]; linarith only [hby.1, hm1, hη1]
      have h1' : ((redH n : ℝ) - 3) * (redXOf n (n - 1 - k.1) : ℝ) ≤
          yLoc r.1 (g 1) * ((redPtF n ψ r.1 k.1) 0 - (redPOf n r.1 : ℝ)) :=
        mul_le_mul hg_box.2.2 hqP_ge (by nlinarith only [hXrev.1, h1])
          (by nlinarith only [hg_box.2.2, hH, h1])
      have h2' : (-(redH n : ℝ) - 1) *
          ((redXOf n (n - 1 - k.1) : ℝ) - 2000 * (n : ℝ) + 1) ≤
          yLoc r.1 ((redPtF n ψ r.1 k.1) 1) * ((redPOf n r.1 : ℝ) - g 0) :=
        (mul_le_mul_of_nonpos_left hPg_le (by nlinarith only [hH, h1])).trans
          (mul_le_mul_of_nonneg_right hqy (sub_pos.mpr hg_ltP).le)
      have hdx_le : (redPtF n ψ r.1 k.1) 0 - g 0 ≤ 40000 * (n : ℝ) ^ 2 := by
        simp only [redPtF_eq, mkPlane_zero]
        nlinarith only [hbx_sub_Pr, hPg_le, hXrev.2, hη1, h1]
      exact pinhole_blocks_cross hn hm r.2 hg_ltP (by nlinarith only [hqP_ge, hXrev.1, h1])
        (by nlinarith only [h1', h2', hXrev.1, hXrev.2, hH, hdx_le, h1]) hF

/-- No external guard `fc.guardOf s` (`s ∉ {.g1 r k, .g2 r k}`) can see `pD(r, k)` when
`forcedAssign fc v = true`, nor `pF(r, k)` when `forcedAssign fc v = false`, assuming all prior
gadgets satisfy their state invariants. -/
private theorem no_external_sees_pD_or_pF {n : ℕ} {ψ : CNF ℕ} {hn : 1 ≤ n} {hm : 1 ≤ ψ.length}
    {G : Finset (EuclideanSpace ℝ (Fin 2))}
    (hcov : IsHalfGuardCover (redChains n ψ hn hm).toSimplePolygon G)
    (fc : ForcedCover hn hm G) (r : Fin ψ.length) (k : Fin n)
    (ih_prev : ∀ (rp : Fin ψ.length), rp.1 < r.1 → ∀ (jp : Fin n),
      if forcedAssign fc (redVarAt n rp.1 jp.1) = true then GadgetInTrueState fc rp jp
      else GadgetInFalseState fc rp jp)
    (ih_cur : ∀ (j : Fin n), j.1 < k.1 →
      if forcedAssign fc (redVarAt n r.1 j.1) = true then GadgetInTrueState fc r j
      else GadgetInFalseState fc r j)
    (s : RedSlot n ψ.length) (hs1 : s ≠ .g1 r k) (hs2 : s ≠ .g2 r k) :
    (forcedAssign fc (redVarAt n r.1 k.1) = true →
      ¬ HalfSees (redChains n ψ hn hm).toSimplePolygon (fc.guardOf s) (redPtD n ψ r.1 k.1)) ∧
    (forcedAssign fc (redVarAt n r.1 k.1) = false →
      ¬ HalfSees (redChains n ψ hn hm).toSimplePolygon (fc.guardOf s) (redPtF n ψ r.1 k.1)) := by
  obtain ⟨h1, hH, hSP, hη0, hη1⟩ := prop_param_pack hn
  have hδ0 := redDeltaH_pos hn
  have hηH1 : (redEta n : ℝ) * (redH n : ℝ) ≤ 1 := by
    rw [redEta_mul_H hn, div_le_one (by positivity)]; nlinarith only [h1]
  have hsH_eta : gadSH n * (redEta n : ℝ) ≤ 1 := by
    have hδ1 : (redDeltaH n : ℝ) ≤ 1 := by
      have := redDeltaH_mul_sq hn; nlinarith only [this, hδ0, h1]
    have hm' := mul_le_mul_of_nonneg_right
      (by simp only [gadSH_eq]; nlinarith only [hδ1, h1] : gadSH n ≤ 501 * (n : ℝ) ^ 2) hη0.le
    nlinarith only [hm', hηH1, hH, hη0]
  have hbx := gadBx_eq (n := n) (r := r.1) k.2
  have hby := gadBy0_bounds hn k.2
  have hdt := gadDT_bounds (ψ := ψ) (r := r.1) hn k.2
  have hsDF := gadSD_gadSF_bounds (ψ := ψ) (r := r.1) hn k.2
  have hvertsM := gadgetMain_vertices_mem_roundMain (n := n) (ψ := ψ) (r := r.1) k.2
  have hXrev := redXOf_bounds (by omega : n - 1 - k.1 < n)
  have hk0 : (0 : ℝ) ≤ (k.1 : ℝ) := Nat.cast_nonneg _
  have hk_le : (k.1 : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast k.2
  set g := fc.guardOf s
  have hgb := fc.x_bounds s
  have hgy := fc.guardOf_y_bounds s r.1
  -- Unified check: any `g` seeing `pD` or `pF` has `g 0 ≤ bx + 600*n + η` and if `g 0 < bx`
  -- then `yLoc r (g 1) ≥ -H + 9/10 * (bx - g 0)`.
  have hcommon : (HalfSees (redChains n ψ hn hm).toSimplePolygon g (redPtD n ψ r.1 k.1) →
      g 0 ≤ gadBx n r.1 k.1 + (redEta n : ℝ) ∧
        (g 0 < gadBx n r.1 k.1 →
          gadYT n ψ r.1 k.1 + gadSD n ψ r.1 k.1 * (gadBx n r.1 k.1 - g 0) ≤ yLoc r.1 (g 1))) ∧
      (HalfSees (redChains n ψ hn hm).toSimplePolygon g (redPtF n ψ r.1 k.1) →
      g 0 ≤ gadBx n r.1 k.1 + 600 * (n : ℝ) + (redEta n : ℝ) ∧
        (g 0 < gadBx n r.1 k.1 + 600 * (n : ℝ) →
          gadYF n k.1 + gadSF n ψ r.1 k.1 * (gadBx n r.1 k.1 + 600 * (n : ℝ) - g 0) ≤
            yLoc r.1 (g 1))) :=
    ⟨fun hD ↦ halfSees_main_pocket_imp hn hm r.2 hη0 hvertsM.1 hD,
     fun hF ↦ halfSees_main_pocket_imp hn hm r.2 hη0 hvertsM.2.2.2.2.1 hF⟩
  -- Eliminate any `s` with `slotRank (.g2 r k) < slotRank s`
  by_cases hright : slotRank (.g2 r k) < slotRank s
  · have hgt := slotHi_lt_slotLo_of_rank_lt hn hright
    simp only [slotHi_eq] at hgt
    exact ⟨fun _ hD ↦ by linarith only [(hcommon.1 hD).1, hgt, hgb.1, h1],
      fun _ hF ↦ by linarith only [(hcommon.2 hF).1, hgt, hgb.1, h1]⟩
  -- Eliminate `s = .anc r`
  by_cases hanc : s = .anc r
  · subst hanc
    have hyA_hi := forced_anc_bounds hcov fc r
    have hyA := yAncR_eq hn
    simp only [slotHi_eq] at hgb
    have hlt_bx : g 0 < gadBx n r.1 k.1 := by nlinarith only [hgb.2, hbx, hk0, hη1, h1]
    refine ⟨fun _ hD ↦ ?_, fun _ hF ↦ ?_⟩
    · have hge := (hcommon.1 hD).2 hlt_bx
      have hm1 := mul_le_mul_of_nonneg_right hsDF.1 (sub_pos.mpr hlt_bx).le
      simp only [gadYT_eq] at hge
      nlinarith only [hge, hm1, hyA_hi, hyA, hgb.2, hbx, hk0, hby.1, hdt.1, hη1, h1]
    · have hge := (hcommon.2 hF).2 (by linarith only [hlt_bx, h1])
      have hm1 := mul_le_mul_of_nonneg_right hsDF.2.2.1
        (by linarith only [hlt_bx, h1] : 0 ≤ gadBx n r.1 k.1 + 600 * (n : ℝ) - g 0)
      simp only [gadYF_eq] at hge
      nlinarith only [hge, hm1, hyA_hi, hyA, hgb.2, hbx, hk0, hby.1, hη1, h1]
  -- Eliminate same-round `s = .g1 r j` or `.g2 r j` with `j < k`
  have hsame_round : ∀ j : Fin n, j.1 < k.1 → (s = .g1 r j ∨ s = .g2 r j) →
      ¬ HalfSees (redChains n ψ hn hm).toSimplePolygon g (redPtD n ψ r.1 k.1) ∧
      ¬ HalfSees (redChains n ψ hn hm).toSimplePolygon g (redPtF n ψ r.1 k.1) := by
    intro j hjk hsj
    have hbxj := gadBx_eq (n := n) (r := r.1) j.2
    have hbyj := gadBy0_bounds hn j.2
    have hdtj := gadDT_bounds (ψ := ψ) (r := r.1) hn j.2
    have hj_lt : (j.1 : ℝ) + 1 ≤ (k.1 : ℝ) := by exact_mod_cast hjk
    have hsG_eta : gadSG n ψ r.1 j.1 * (redEta n : ℝ) ≤ 1 := by
      have hm' := mul_le_mul_of_nonneg_right
        (gad_internal_slope_bounds (ψ := ψ) (r := r.1) hn j.2).2.2.2.2.2 hη0.le
      nlinarith only [hm', hηH1, hH, h1]
    have hst := ih_cur j hjk
    by_cases hbv : forcedAssign fc (redVarAt n r.1 j.1) = true
    · simp only [hbv] at hst
      have hg_lo_y : yLoc r.1 (g 1) ≤ -(redH n : ℝ) + 2 := by
        rcases hsj with rfl | rfl
        · simp only [GadgetInTrueState, gadYT_eq] at hst
          linarith only [hst.2.2.2.1, hbyj.2, hdtj.2, hsG_eta]
        · simp only [GadgetInTrueState, gadYv11_eq] at hst
          linarith only [hst.2.2.2.2.2.2, hbyj.2, hsH_eta, h1]
      have hg_dx : 1390 * (n : ℝ) ≤ gadBx n r.1 k.1 - g 0 := by
        rcases hsj with rfl | rfl <;>
          nlinarith only [hbx, hbxj, hj_lt, hst.2.1, hst.2.2.2.2.2.1, hη1, h1]
      refine ⟨fun hD ↦ ?_, fun hF ↦ ?_⟩
      · have hge := (hcommon.1 hD).2 (by linarith only [hg_dx, h1])
        have hm1 := mul_le_mul_of_nonneg_right hsDF.1
          (by linarith only [hg_dx, h1] : 0 ≤ gadBx n r.1 k.1 - g 0)
        simp only [gadYT_eq] at hge; linarith only [hge, hm1, hg_lo_y, hg_dx, hby.1, hdt.1, h1]
      · have hge := (hcommon.2 hF).2 (by linarith only [hg_dx, h1])
        have hm1 := mul_le_mul_of_nonneg_right hsDF.2.2.1
          (by linarith only [hg_dx, h1] : 0 ≤ gadBx n r.1 k.1 + 600 * (n : ℝ) - g 0)
        simp only [gadYF_eq] at hge; linarith only [hge, hm1, hg_lo_y, hg_dx, hby.1, h1]
    · simp only [hbv] at hst
      rcases hsj with rfl | rfl
      · refine ⟨fun hD ↦ ?_, fun hF ↦ ?_⟩
        · exact g1_false_blocked_same_round fc r j hst
            (by simp only [redPtD_eq, mkPlane_zero]; nlinarith only [hbx, hbxj, hj_lt, hη0, h1])
            (by
              simp only [redPtD_eq, mkPlane_one, yLoc_yLoc]
              have hm1 := mul_le_mul_of_nonneg_right hsDF.2.1 hη0.le
              simp only [gadYT_eq]; linarith only [hby.1, hdt.1, hm1, hη1]) hD
        · exact g1_false_blocked_same_round fc r j hst
            (by simp only [redPtF_eq, mkPlane_zero]; nlinarith only [hbx, hbxj, hj_lt, hη0, h1])
            (by
              simp only [redPtF_eq, mkPlane_one, yLoc_yLoc]
              have hm1 := mul_le_mul_of_nonneg_right hsDF.2.2.2 hη0.le
              simp only [gadYF_eq]; linarith only [hby.1, hm1, hη1]) hF
      · have hδ1 : (redDeltaH n : ℝ) ≤ 1 := by
          have := redDeltaH_mul_sq hn; nlinarith only [this, hδ0, h1]
        have hg_lo_y : yLoc r.1 (g 1) ≤ -(redH n : ℝ) + 3 := by
          linarith only [hst.2.2.2.2.2.2, hbyj.2, hδ1, hsH_eta]
        have hg_dx : 1390 * (n : ℝ) ≤ gadBx n r.1 k.1 - g 0 := by
          nlinarith only [hbx, hbxj, hj_lt, hst.2.2.2.2.1, hη1, h1]
        refine ⟨fun hD ↦ ?_, fun hF ↦ ?_⟩
        · have hge := (hcommon.1 hD).2 (by linarith only [hg_dx, h1])
          have hm1 := mul_le_mul_of_nonneg_right hsDF.1
            (by linarith only [hg_dx, h1] : 0 ≤ gadBx n r.1 k.1 - g 0)
          simp only [gadYT_eq] at hge; linarith only [hge, hm1, hg_lo_y, hg_dx, hby.1, hdt.1, h1]
        · have hge := (hcommon.2 hF).2 (by linarith only [hg_dx, h1])
          have hm1 := mul_le_mul_of_nonneg_right hsDF.2.2.1
            (by linarith only [hg_dx, h1] : 0 ≤ gadBx n r.1 k.1 + 600 * (n : ℝ) - g 0)
          simp only [gadYF_eq] at hge; linarith only [hge, hm1, hg_lo_y, hg_dx, hby.1, h1]
  -- Split on `r = 0` vs `1 ≤ r`
  by_cases hr0 : r.1 = 0
  · have hP0 : (redPOf n r.1 : ℝ) = 0 := by rw [hr0]; simp [redPOf_cast]
    have hv_eq : redVarAt n r.1 k.1 = n - 1 - k.1 := by rw [hr0]; simp [redVarAt_eq]
    have hbx_e : gadBx n r.1 k.1 = (redXOf n (n - 1 - k.1) : ℝ) - 600 * (n : ℝ) := by
      simp only [gadBx_val]; rw [hP0]; ring
    cases s with
    | left =>
      have hX0 := redX0_cast n
      have hg0 : g 0 = -(redX0 n : ℝ) - 1000 := le_antisymm hgb.2 hgb.1
      have hreg := (redChains n ψ hn hm).mem_region_iff.mp (fc.guardOf_mem_region .left)
      have hg1_eq : g 1 = -(redH n : ℝ) := by
        have hL : (redChains n ψ hn hm).xL = -(redX0 n : ℝ) - 1000 := redChains_xL n ψ hn hm
        have hfl := (redChains n ψ hn hm).floorFun_xL
        have hcl := (redChains n ψ hn hm).ceilFun_xL
        have hpt : (redChains n ψ hn hm).leftPt.2 = -(redH n : ℝ) := by
          rw [← (redChains n ψ hn hm).floor_getElem_zero_eq_leftPt]
          simp [redChains_floor, redFloorQ_eq, redLeftPtQ_eq, qToR_eq]
        rw [hg0, ← hL, hfl, hcl, hpt] at hreg; linarith only [hreg.2.2.1, hreg.2.2.2]
      have hg1_loc : yLoc r.1 (g 1) = -(redH n : ℝ) := by simp [yLoc_eq, hr0, hg1_eq]
      have hlt_bx : g 0 < gadBx n r.1 k.1 := by nlinarith only [hg0, hbx_e, hXrev.1, hX0, h1]
      refine ⟨fun _ hD ↦ ?_, fun _ hF ↦ ?_⟩
      · have hge := (hcommon.1 hD).2 hlt_bx
        have hm1 := mul_le_mul_of_nonneg_right hsDF.1 (sub_pos.mpr hlt_bx).le
        simp only [gadYT_eq] at hge
        nlinarith only [hge, hm1, hg1_loc, hg0, hbx_e, hXrev.1, hX0, hby.1, hdt.1, h1]
      · have hge := (hcommon.2 hF).2 (by linarith only [hlt_bx, h1])
        have hm1 := mul_le_mul_of_nonneg_right hsDF.2.2.1
          (by linarith only [hlt_bx, h1] : 0 ≤ gadBx n r.1 k.1 + 600 * (n : ℝ) - g 0)
        simp only [gadYF_eq] at hge
        nlinarith only [hge, hm1, hg1_loc, hg0, hbx_e, hXrev.1, hX0, hby.1, h1]
    | start v' =>
      have hsb := forced_start_bounds hcov fc v'; dsimp only at hsb
      have hXv' := redXOf_bounds v'.2
      have hgy_loc : yLoc r.1 (g 1) = g 1 := by simp [yLoc_eq, hr0]
      rcases lt_trichotomy v'.1 (n - 1 - k.1) with hlt' | heq' | hgt'
      · -- `v' < n - 1 - k`: `X_{v'} ≥ X_v + 2000*n`, so `pD`/`pF` force `g 1 ≥ H + 1700*n`!
        have hXdiff : (redXOf n (n - 1 - k.1) : ℝ) + 2000 * (n : ℝ) ≤ (redXOf n v'.1 : ℝ) := by
          rw [redXOf_cast, redXOf_cast]
          have : (v'.1 : ℝ) + 1 ≤ ((n - 1 - k.1 : ℕ) : ℝ) := by exact_mod_cast hlt'
          nlinarith only [this, h1]
        have hlt_bx : g 0 < gadBx n r.1 k.1 := by
          nlinarith only [hsb.2.1, hbx_e, hXrev.1, hXv'.1, hη1, h1]
        have hHF := startHF_bounds hn (by omega : n - 1 - k.1 < n); dsimp only at hHF
        have hv_eq0 : redVarAt n 0 k.1 = n - 1 - k.1 := by simp [redVarAt_eq]
        have hsrc2 : ((gadgetSrcQ n ψ r.1 k.1).2.1 : ℝ) = -(redXOf n (n - 1 - k.1) : ℝ) ∧
            ((gadgetSrcQ n ψ r.1 k.1).2.2 : ℝ) = startHF n (n - 1 - k.1) := by
          simp [gadgetSrcQ_eq, hr0, hv_eq0, startHF_eq]
        have hsrc1 : ((gadgetSrcQ n ψ r.1 k.1).1.1 : ℝ) = -(redXOf n (n - 1 - k.1) : ℝ) ∧
            ((gadgetSrcQ n ψ r.1 k.1).1.2 : ℝ) = (redH n : ℝ) := by
          simp [gadgetSrcQ_eq, hr0, hv_eq0]
        refine ⟨fun _ hD ↦ ?_, fun _ hF ↦ ?_⟩
        · have hge := (hcommon.1 hD).2 hlt_bx
          have hden : 0 < gadBx n r.1 k.1 - -(redXOf n (n - 1 - k.1) : ℝ) := by
            nlinarith only [hbx_e, hXrev.1, h1]
          have hid : gadYT n ψ r.1 k.1 +
              gadSD n ψ r.1 k.1 * (gadBx n r.1 k.1 - -(redXOf n (n - 1 - k.1) : ℝ)) =
              startHF n (n - 1 - k.1) := by
            simp only [gadSD_eq]; rw [hsrc2.1, hsrc2.2, div_mul_cancel₀ _ hden.ne']; ring
          have hm1 := mul_le_mul_of_nonneg_right hsDF.1
            (by linarith only [hsb.2.1, hXdiff, hη1, h1] :
            0 ≤ -(redXOf n (n - 1 - k.1) : ℝ) - g 0)
          have hsplit : gadYT n ψ r.1 k.1 + gadSD n ψ r.1 k.1 * (gadBx n r.1 k.1 - g 0) =
              startHF n (n - 1 - k.1) +
                gadSD n ψ r.1 k.1 * (-(redXOf n (n - 1 - k.1) : ℝ) - g 0) := by
            linarith only [hid, (by ring : gadSD n ψ r.1 k.1 * (gadBx n r.1 k.1 - g 0) =
              gadSD n ψ r.1 k.1 * (gadBx n r.1 k.1 - -(redXOf n (n - 1 - k.1) : ℝ)) +
                gadSD n ψ r.1 k.1 * (-(redXOf n (n - 1 - k.1) : ℝ) - g 0))]
          simp only [startHF_eq] at hsplit
          linarith only [hge, hsplit, hm1, hHF.1, hgy.2, hsb.2.1, hXdiff, hη1, h1]
        · have hge := (hcommon.2 hF).2 (by linarith only [hlt_bx, h1])
          have hden : 0 < gadBx n r.1 k.1 + 600 * (n : ℝ) - -(redXOf n (n - 1 - k.1) : ℝ) := by
            nlinarith only [hbx_e, hXrev.1, h1]
          have hid : gadYF n k.1 + gadSF n ψ r.1 k.1 *
              (gadBx n r.1 k.1 + 600 * (n : ℝ) - -(redXOf n (n - 1 - k.1) : ℝ)) =
              (redH n : ℝ) := by
            simp only [gadSF_eq]; rw [hsrc1.1, hsrc1.2, div_mul_cancel₀ _ hden.ne']; ring
          have hm1 := mul_le_mul_of_nonneg_right hsDF.2.2.1
            (by linarith only [hsb.2.1, hXdiff, hη1, h1] :
              0 ≤ -(redXOf n (n - 1 - k.1) : ℝ) - g 0)
          have hsplit : gadYF n k.1 + gadSF n ψ r.1 k.1 * (gadBx n r.1 k.1 + 600 * (n : ℝ) - g 0) =
              (redH n : ℝ) + gadSF n ψ r.1 k.1 * (-(redXOf n (n - 1 - k.1) : ℝ) - g 0) := by
            linarith only [hid, (by ring :
              gadSF n ψ r.1 k.1 * (gadBx n r.1 k.1 + 600 * (n : ℝ) - g 0) =
                gadSF n ψ r.1 k.1 *
                  (gadBx n r.1 k.1 + 600 * (n : ℝ) - -(redXOf n (n - 1 - k.1) : ℝ)) +
                  gadSF n ψ r.1 k.1 * (-(redXOf n (n - 1 - k.1) : ℝ) - g 0))]
          linarith only [hge, hsplit, hm1, hgy.2, hsb.2.1, hXdiff, hη1, h1]
      · -- `v' = n - 1 - k`: use the definition of `forcedAssign` and `forced_start_bounds`!
        have hv_fin : v' = ⟨n - 1 - k.1, by omega⟩ := Fin.ext heq'
        have hsub : n - 1 - v'.1 = k.1 := by omega
        have hg_eq : g = fc.guardOf (.start ⟨n - 1 - k.1, by omega⟩) :=
          congrArg (fun x ↦ fc.guardOf (.start x)) hv_fin
        refine ⟨fun ht hD ↦ ?_, fun hf hF ↦ ?_⟩
        · rw [hv_eq] at ht
          simp only [forcedAssign, (by omega : n - 1 - k.1 < n), ↓reduceDIte,
            decide_eq_true_eq] at ht
          rw [show n - 1 - (n - 1 - k.1) = k.1 by omega] at ht
          rw [hr0, hg_eq] at hD; exact ht hD
        · rw [hv_eq] at hf
          simp only [forcedAssign, (by omega : n - 1 - k.1 < n), ↓reduceDIte,
            decide_eq_false_iff_not, not_not] at hf
          rw [show n - 1 - (n - 1 - k.1) = k.1 by omega] at hf
          have hD' : HalfSees (redChains n ψ hn hm).toSimplePolygon g
              (redPtD n ψ 0 (n - 1 - v'.1)) := by
            rw [hg_eq, hsub]; exact hf
          have hF' : HalfSees (redChains n ψ hn hm).toSimplePolygon g
              (redPtF n ψ 0 (n - 1 - v'.1)) := by
            rw [hsub, ← hr0]; exact hF
          exact hsb.2.2.2.2.2 ⟨hD', hF'⟩
      · -- `v' > n - 1 - k`: `X_{v'} ≤ X_v - 2000*n`, blocked by pinhole `(0, 30 * n)`!
        have hXdiff : (redXOf n v'.1 : ℝ) + 2000 * (n : ℝ) ≤ (redXOf n (n - 1 - k.1) : ℝ) := by
          rw [redXOf_cast, redXOf_cast]
          have : ((n - 1 - k.1 : ℕ) : ℝ) + 1 ≤ (v'.1 : ℝ) := by exact_mod_cast hgt'
          nlinarith only [this, h1]
        have hg_ltP : g 0 < (redPOf n r.1 : ℝ) := by
          rw [hP0]; nlinarith only [hsb.2.1, hXv'.1, hη1, h1]
        have h1n : 1 / (1000 * (n : ℝ)) ≤ 1 := by
          rw [div_le_one (by linarith only [h1])]; linarith only [h1]
        have hPg_le : (redPOf n r.1 : ℝ) - g 0 ≤ (redXOf n v'.1 : ℝ) + 1 := by
          rw [hP0]; linarith only [hsb.1, h1n]
        have hg_y_ge : (redH n : ℝ) - 1 ≤ yLoc r.1 (g 1) := by rw [hgy_loc]; exact hsb.2.2.1
        refine ⟨fun _ hD ↦ ?_, fun _ hF ↦ ?_⟩
        · have hqP : (redXOf n (n - 1 - k.1) : ℝ) - 600 * (n : ℝ) ≤
              (redPtD n ψ r.1 k.1) 0 - (redPOf n r.1 : ℝ) := by
            simp only [redPtD_eq, mkPlane_zero]; rw [hP0, hbx_e]; linarith only [hη0]
          have hqy : -(redH n : ℝ) - 1 ≤ yLoc r.1 ((redPtD n ψ r.1 k.1) 1) := by
            simp only [redPtD_eq, mkPlane_one, yLoc_yLoc]
            have hm1 := mul_le_mul_of_nonneg_right hsDF.2.1 hη0.le
            simp only [gadYT_eq]; linarith only [hby.1, hdt.1, hm1, hη1]
          have h1' : ((redH n : ℝ) - 1) * ((redXOf n (n - 1 - k.1) : ℝ) - 600 * (n : ℝ)) ≤
              yLoc r.1 (g 1) * ((redPtD n ψ r.1 k.1) 0 - (redPOf n r.1 : ℝ)) :=
            mul_le_mul hg_y_ge hqP (by nlinarith only [hXrev.1, h1])
              (by nlinarith only [hg_y_ge, hH, h1])
          have h2' : (-(redH n : ℝ) - 1) * ((redXOf n v'.1 : ℝ) + 1) ≤
              yLoc r.1 ((redPtD n ψ r.1 k.1) 1) * ((redPOf n r.1 : ℝ) - g 0) :=
            (mul_le_mul_of_nonpos_left hPg_le (by nlinarith only [hH, h1])).trans
              (mul_le_mul_of_nonneg_right hqy (sub_pos.mpr hg_ltP).le)
          have hdx_le : (redPtD n ψ r.1 k.1) 0 - g 0 ≤ 40000 * (n : ℝ) ^ 2 := by
            simp only [redPtD_eq, mkPlane_zero]
            nlinarith only [hbx_e, hXrev.2, hPg_le, hP0, hXv'.2, hη1, h1]
          exact pinhole_blocks_cross hn hm r.2 hg_ltP (by nlinarith only [hqP, hXrev.1, h1])
            (by nlinarith only [h1', h2', hXdiff, hXrev.1, hXrev.2, hXv'.2, hH, hdx_le, h1]) hD
        · have hqP : (redXOf n (n - 1 - k.1) : ℝ) ≤
              (redPtF n ψ r.1 k.1) 0 - (redPOf n r.1 : ℝ) := by
            simp only [redPtF_eq, mkPlane_zero]; rw [hP0, hbx_e]; linarith only [hη0]
          have hqy : -(redH n : ℝ) - 1 ≤ yLoc r.1 ((redPtF n ψ r.1 k.1) 1) := by
            simp only [redPtF_eq, mkPlane_one, yLoc_yLoc]
            have hm1 := mul_le_mul_of_nonneg_right hsDF.2.2.2 hη0.le
            simp only [gadYF_eq]; linarith only [hby.1, hm1, hη1]
          have h1' : ((redH n : ℝ) - 1) * (redXOf n (n - 1 - k.1) : ℝ) ≤
              yLoc r.1 (g 1) * ((redPtF n ψ r.1 k.1) 0 - (redPOf n r.1 : ℝ)) :=
            mul_le_mul hg_y_ge hqP (by nlinarith only [hXrev.1, h1])
              (by nlinarith only [hg_y_ge, hH, h1])
          have h2' : (-(redH n : ℝ) - 1) * ((redXOf n v'.1 : ℝ) + 1) ≤
              yLoc r.1 ((redPtF n ψ r.1 k.1) 1) * ((redPOf n r.1 : ℝ) - g 0) :=
            (mul_le_mul_of_nonpos_left hPg_le (by nlinarith only [hH, h1])).trans
              (mul_le_mul_of_nonneg_right hqy (sub_pos.mpr hg_ltP).le)
          have hdx_le : (redPtF n ψ r.1 k.1) 0 - g 0 ≤ 40002 * (n : ℝ) ^ 2 := by
            simp only [redPtF_eq, mkPlane_zero]
            nlinarith only [hbx_e, hXrev.2, hPg_le, hP0, hXv'.2, hη1, h1]
          exact pinhole_blocks_cross hn hm r.2 hg_ltP (by nlinarith only [hqP, hXrev.1, h1])
            (by nlinarith only [h1', h2', hXdiff, hXrev.1, hXrev.2, hXv'.2, hH, hdx_le, h1]) hF
    | anc r' =>
      have hr'0 : r'.1 = 0 := by
        by_contra hne; apply hright; simp only [slotRank_eq]; rw [hr0]
        have : (2 * n + 1) * 1 ≤ (2 * n + 1) * r'.1 := Nat.mul_le_mul_left _ (by omega)
        have := k.2; omega
      exact absurd (congrArg RedSlot.anc (Fin.ext (hr'0.trans hr0.symm))) hanc
    | g1 r' j =>
      have hr'0 : r'.1 = 0 := by
        by_contra hne; apply hright; simp only [slotRank_eq]; rw [hr0]
        have : (2 * n + 1) * 1 ≤ (2 * n + 1) * r'.1 := Nat.mul_le_mul_left _ (by omega)
        have := k.2; omega
      have hrr : r' = r := Fin.ext (hr'0.trans hr0.symm); subst r'
      have hjk : j.1 < k.1 := by
        rcases lt_trichotomy j.1 k.1 with h | h | h
        · exact h
        · exact absurd (congrArg (RedSlot.g1 r) (Fin.ext h)) hs1
        · exfalso; apply hright; simp only [slotRank_eq]; omega
      exact ⟨fun _ ↦ (hsame_round j hjk (Or.inl rfl)).1,
        fun _ ↦ (hsame_round j hjk (Or.inl rfl)).2⟩
    | g2 r' j =>
      have hr'0 : r'.1 = 0 := by
        by_contra hne; apply hright; simp only [slotRank_eq]; rw [hr0]
        have : (2 * n + 1) * 1 ≤ (2 * n + 1) * r'.1 := Nat.mul_le_mul_left _ (by omega)
        have := k.2; omega
      have hrr : r' = r := Fin.ext (hr'0.trans hr0.symm); subst r'
      have hjk : j.1 < k.1 := by
        rcases lt_trichotomy j.1 k.1 with h | h | h
        · exact h
        · exact absurd (congrArg (RedSlot.g2 r) (Fin.ext h)) hs2
        · exfalso; apply hright; simp only [slotRank_eq]; omega
      exact ⟨fun _ ↦ (hsame_round j hjk (Or.inr rfl)).1,
        fun _ ↦ (hsame_round j hjk (Or.inr rfl)).2⟩
  · -- `1 ≤ r.1`: eliminate `x ≤ P_{r-1} + 100 * n` via `no_skip_round`, leaving only round `r - 1`
    -- gadgets `(.g1 (r-1) jp)` / `(.g2 (r-1) jp)` and same-round `j < k`!
    have hr1 : 1 ≤ r.1 := by omega
    set rp : Fin ψ.length := ⟨r.1 - 1, by omega⟩
    have hreq : r.1 = rp.1 + 1 := by dsimp only [rp]; omega
    have hPr_diff : (redPOf n r.1 : ℝ) - (redPOf n rp.1 : ℝ) = (redSPin n : ℝ) := by
      conv_lhs => rw [hreq]
      rw [redPOf_cast, redPOf_cast]; push_cast; ring
    have hpD_geP : (redPOf n r.1 : ℝ) ≤ (redPtD n ψ r.1 k.1) 0 := by
      simp only [redPtD_eq, mkPlane_zero]; nlinarith only [hbx, hk0, hη0, h1]
    have hpF_geP : (redPOf n r.1 : ℝ) ≤ (redPtF n ψ r.1 k.1) 0 := by
      simp only [redPtF_eq, mkPlane_zero]; nlinarith only [hbx, hk0, hη0, h1]
    by_cases hskip : g 0 ≤ (redPOf n rp.1 : ℝ) + 100 * (n : ℝ)
    · exact ⟨fun _ hD ↦ no_skip_round hn hm hr1 r.2 hskip hpD_geP hD,
        fun _ hF ↦ no_skip_round hn hm hr1 r.2 hskip hpF_geP hF⟩
    push Not at hskip
    -- Now `s` MUST be `.g1 rp jp`, `.g2 rp jp`, `.g1 r j` (`j < k`), or `.g2 r j` (`j < k`)!
    have hs_prev_or_cur : (∃ jp : Fin n, s = .g1 rp jp ∨ s = .g2 rp jp) ∨
        (∃ j : Fin n, j.1 < k.1 ∧ (s = .g1 r j ∨ s = .g2 r j)) := by
      cases s with
      | left =>
        have hX0 := redX0_cast n
        have hPp : 0 ≤ (redPOf n rp.1 : ℝ) := by rw [redPOf_cast, hSP]; positivity
        simp only [slotHi_eq] at hgb; exfalso; nlinarith only [hskip, hgb.2, hPp, hX0, h1]
      | start v' =>
        have hXv' := redXOf_bounds v'.2
        have hPp : 0 ≤ (redPOf n rp.1 : ℝ) := by rw [redPOf_cast, hSP]; positivity
        simp only [slotHi_eq] at hgb; exfalso; nlinarith only [hskip, hgb.2, hPp, hXv'.1, hη1, h1]
      | anc r' =>
        simp only [slotHi_eq] at hgb
        rcases le_or_gt r'.1 rp.1 with hle | hgt
        · have hP' : (redPOf n r'.1 : ℝ) ≤ (redPOf n rp.1 : ℝ) := by
            rw [redPOf_cast, redPOf_cast]
            have : (r'.1 : ℝ) ≤ (rp.1 : ℝ) := by exact_mod_cast hle
            nlinarith only [this, hSP, h1]
          exfalso; linarith only [hskip, hgb.2, hP', hη1, h1]
        · have hge_r : r.1 ≤ r'.1 := by dsimp only [rp] at hgt; omega
          rcases eq_or_lt_of_le hge_r with heq | hgt2
          · exact absurd (congrArg RedSlot.anc (Fin.ext heq.symm)) hanc
          · exfalso; apply hright; simp only [slotRank_eq]
            have hmul : (2 * n + 1) * (r.1 + 1) ≤ (2 * n + 1) * r'.1 := Nat.mul_le_mul_left _ hgt2
            rw [mul_add, mul_one] at hmul; have := k.2; omega
      | g1 r' j =>
        rcases lt_trichotomy r'.1 rp.1 with hlt | heq | hgt
        · have hstep : (redPOf n r'.1 : ℝ) + (redSPin n : ℝ) ≤ (redPOf n rp.1 : ℝ) := by
            rw [redPOf_cast, redPOf_cast]
            have : (r'.1 : ℝ) + 1 ≤ (rp.1 : ℝ) := by exact_mod_cast hlt
            nlinarith only [this, hSP, h1]
          have hbx' := gadBx_eq (n := n) (r := r'.1) j.2
          have hj_le : (j.1 : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast j.2
          simp only [slotHi_eq] at hgb
          exfalso; nlinarith only [hskip, hgb.2, hstep, hbx', hj_le, hSP, hη1, h1]
        · exact Or.inl ⟨j, Or.inl (congrArg (fun a ↦ RedSlot.g1 a j) (Fin.ext heq))⟩
        · have hge_r : r.1 ≤ r'.1 := by dsimp only [rp] at hgt; omega
          rcases eq_or_lt_of_le hge_r with heq | hgt2
          · have hrr : r' = r := Fin.ext heq.symm; subst r'
            have hjk : j.1 < k.1 := by
              rcases lt_trichotomy j.1 k.1 with h | h | h
              · exact h
              · exact absurd (congrArg (RedSlot.g1 r) (Fin.ext h)) hs1
              · exfalso; apply hright; simp only [slotRank_eq]; omega
            exact Or.inr ⟨j, hjk, Or.inl rfl⟩
          · exfalso; apply hright; simp only [slotRank_eq]
            have hmul : (2 * n + 1) * (r.1 + 1) ≤ (2 * n + 1) * r'.1 := Nat.mul_le_mul_left _ hgt2
            rw [mul_add, mul_one] at hmul; have := k.2; omega
      | g2 r' j =>
        rcases lt_trichotomy r'.1 rp.1 with hlt | heq | hgt
        · have hstep : (redPOf n r'.1 : ℝ) + (redSPin n : ℝ) ≤ (redPOf n rp.1 : ℝ) := by
            rw [redPOf_cast, redPOf_cast]
            have : (r'.1 : ℝ) + 1 ≤ (rp.1 : ℝ) := by exact_mod_cast hlt
            nlinarith only [this, hSP, h1]
          have hbx' := gadBx_eq (n := n) (r := r'.1) j.2
          have hj_le : (j.1 : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast j.2
          simp only [slotHi_eq] at hgb
          exfalso; nlinarith only [hskip, hgb.2, hstep, hbx', hj_le, hSP, hη1, h1]
        · exact Or.inl ⟨j, Or.inr (congrArg (fun a ↦ RedSlot.g2 a j) (Fin.ext heq))⟩
        · have hge_r : r.1 ≤ r'.1 := by dsimp only [rp] at hgt; omega
          rcases eq_or_lt_of_le hge_r with heq | hgt2
          · have hrr : r' = r := Fin.ext heq.symm; subst r'
            have hjk : j.1 < k.1 := by
              rcases lt_trichotomy j.1 k.1 with h | h | h
              · exact h
              · exact absurd (congrArg (RedSlot.g2 r) (Fin.ext h)) hs2
              · exfalso; apply hright; simp only [slotRank_eq]; omega
            exact Or.inr ⟨j, hjk, Or.inr rfl⟩
          · exfalso; apply hright; simp only [slotRank_eq]
            have hmul : (2 * n + 1) * (r.1 + 1) ≤ (2 * n + 1) * r'.1 := Nat.mul_le_mul_left _ hgt2
            rw [mul_add, mul_one] at hmul; have := k.2; omega
    rcases hs_prev_or_cur with ⟨jp, hs_jp⟩ | ⟨j, hjk, hs_j⟩
    · exact no_external_prev_round_guard fc r hr1 k jp ih_prev s hs_jp
    · exact ⟨fun _ ↦ (hsame_round j hjk hs_j).1, fun _ ↦ (hsame_round j hjk hs_j).2⟩

/-- Every variable gadget `(r, k)` in a budget-sized cover is forced into the box matching
`forcedAssign fc (redVarAt n r k)`. -/
theorem forced_gadget_states {n : ℕ} {ψ : CNF ℕ} {hn : 1 ≤ n} {hm : 1 ≤ ψ.length}
    {G : Finset (EuclideanSpace ℝ (Fin 2))}
    (hcov : IsHalfGuardCover (redChains n ψ hn hm).toSimplePolygon G)
    (fc : ForcedCover hn hm G) :
    ∀ (r : Fin ψ.length) (k : Fin n),
      if forcedAssign fc (redVarAt n r.1 k.1) = true then GadgetInTrueState fc r k
      else GadgetInFalseState fc r k := by
  have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hη0 := redEta_pos hn
  have hη1 := redEta_le hn
  have hδ0 := redDeltaH_pos hn
  have hreg := (redChains n ψ hn hm).polygonRegion_toSimplePolygon
  -- Strong induction on `r.1`, then strong induction on `k.1`
  suffices hmain : ∀ r_val : ℕ, ∀ hr : r_val < ψ.length, ∀ k_val : ℕ, ∀ hk : k_val < n,
      if forcedAssign fc (redVarAt n r_val k_val) = true
      then GadgetInTrueState fc ⟨r_val, hr⟩ ⟨k_val, hk⟩
      else GadgetInFalseState fc ⟨r_val, hr⟩ ⟨k_val, hk⟩ from
    fun r k ↦ hmain r.1 r.2 k.1 k.2
  intro r_val
  induction r_val using Nat.strongRecOn with
  | ind r_val ihr =>
    intro hr k_val
    induction k_val using Nat.strongRecOn with
    | ind k_val ihk =>
      intro hk
      set r : Fin ψ.length := ⟨r_val, hr⟩
      set k : Fin n := ⟨k_val, hk⟩
      have hbin := forced_g1_g2_binary hcov fc r k; dsimp only at hbin
      have hvertsM := gadgetMain_vertices_mem_roundMain (n := n) (ψ := ψ) (r := r.1) k.2
      have hvertsO := gadgetOpp_vertices_mem_roundOpp (n := n) (ψ := ψ) (r := r.1) k.2
      have hdt := gadDT_bounds (ψ := ψ) (r := r.1) hn k.2
      have hsl := gad_internal_slope_bounds (ψ := ψ) (r := r.1) hn k.2
      have hsDF := gadSD_gadSF_bounds (ψ := ψ) (r := r.1) hn k.2
      have hno_ext : ∀ s : RedSlot n ψ.length, s ≠ .g1 r k → s ≠ .g2 r k →
          (forcedAssign fc (redVarAt n r.1 k.1) = true →
            ¬ HalfSees (redChains n ψ hn hm).toSimplePolygon (fc.guardOf s) (redPtD n ψ r.1 k.1)) ∧
          (forcedAssign fc (redVarAt n r.1 k.1) = false →
            ¬ HalfSees (redChains n ψ hn hm).toSimplePolygon (fc.guardOf s) (redPtF n ψ r.1 k.1)) :=
        fun s hs1 hs2 ↦ no_external_sees_pD_or_pF hcov fc r k
          (fun rp hrp jp ↦ ihr rp.1 hrp rp.2 jp.1 jp.2)
          (fun j hj ↦ ihk j.1 hj j.2) s hs1 hs2
      change if forcedAssign fc (redVarAt n r.1 k.1) = true then GadgetInTrueState fc r k
        else GadgetInFalseState fc r k
      by_cases ht : forcedAssign fc (redVarAt n r.1 k.1) = true
      · simp only [ht, ↓reduceIte]
        -- `pD(r, k)` must be seen by some guard in `G`, which can ONLY be `g1(r, k)`!
        obtain ⟨gD, hgDG, hgD⟩ := ((isHalfGuardCover_iff _ _).mp hcov).2 (redPtD n ψ r.1 k.1)
          (hreg ▸ mem_region_of_mem_roundMain hn hm r.2 hvertsM.2.1)
        obtain ⟨sD, rfl⟩ := fc.surj gD hgDG
        have hsD_eq : sD = .g1 r k := by
          by_contra hne1
          have hne2 : sD ≠ .g2 r k := by
            rintro rfl
            have hgb2 := fc.x_bounds (.g2 r k); simp only [slotLo_eq] at hgb2
            have hle := ((halfSees_iff _ _ _).mp hgD).2.2.1
            simp only [redPtD_eq, mkPlane_zero] at hle
            linarith only [hgb2.1, hle, hη1, h1]
          exact (hno_ext sD hne1 hne2).1 ht hgD
        subst hsD_eq
        rcases hbin with hT | hF
        · have hpD := halfSees_main_pocket_imp hn hm r.2 hη0 hvertsM.1 hgD
          have hg1_ge_bx : gadBx n r.1 k.1 ≤ (fc.guardOf (.g1 r k)) 0 := by
            by_contra hlt; push Not at hlt
            have hlo := hpD.2 hlt
            have hhi := hT.2.2.2.2.1
            have hp1 := mul_pos (by linarith only [hsDF.1] : 0 < gadSD n ψ r.1 k.1)
              (sub_pos.mpr hlt)
            have hp2 := mul_pos (by linarith only [hsl.2.2.2.2.1, h1] : 0 < gadSG n ψ r.1 k.1)
              (sub_pos.mpr hlt)
            linarith only [hlo, hhi, hp1, hp2]
          have hg1_y_lo := main_pocketD_yLoc_ge hn hm r.2 k.2 (fc.guardOf_mem_region (.g1 r k))
            hg1_ge_bx hpD.1
          have hg1_y_hi : yLoc r.1 ((fc.guardOf (.g1 r k)) 1) ≤
              gadYT n ψ r.1 k.1 + gadSG n ψ r.1 k.1 * (redEta n : ℝ) := by
            have hm1 := mul_le_mul_of_nonneg_left (by linarith only [hpD.1] :
              (fc.guardOf (.g1 r k)) 0 - gadBx n r.1 k.1 ≤ (redEta n : ℝ))
              (by linarith only [hsl.2.2.2.2.1, h1] : 0 ≤ gadSG n ψ r.1 k.1)
            linarith only [hT.2.2.2.2.1, hm1]
          have hgb2 := fc.x_bounds (.g2 r k); simp only [slotLo_eq] at hgb2
          exact ⟨hg1_ge_bx, hpD.1, hg1_y_lo, hg1_y_hi, hgb2.1, hT.2.2.1, hT.2.2.2.1⟩
        · exact absurd hgD hF.2.2.2.2.2.2.1
      · have hf : forcedAssign fc (redVarAt n r.1 k.1) = false := Bool.eq_false_iff.mpr ht
        simp only [ht]
        -- `pF(r, k)` must be seen by some guard in `G`, which can ONLY be `g2(r, k)` in F-mode!
        obtain ⟨gF, hgFG, hgF⟩ := ((isHalfGuardCover_iff _ _).mp hcov).2 (redPtF n ψ r.1 k.1)
          (hreg ▸ mem_region_of_mem_roundMain hn hm r.2 hvertsM.2.2.2.2.2.1)
        obtain ⟨sF, rfl⟩ := fc.surj gF hgFG
        rcases hbin with hT | hF
        · exfalso
          by_cases h1' : sF = .g1 r k
          · subst h1'; exact hT.2.2.2.2.2.1 hgF
          · by_cases h2' : sF = .g2 r k
            · subst h2'; exact hT.2.2.2.2.2.2 hgF
            · exact (hno_ext sF h1' h2').2 hf hgF
        · have hsF_eq : sF = .g2 r k := by
            by_contra hne2
            by_cases h1' : sF = .g1 r k
            · subst h1'; exact hF.2.2.2.2.2.2.2 hgF
            · exact (hno_ext sF h1' hne2).2 hf hgF
          subst hsF_eq
          have hpF := halfSees_main_pocket_imp hn hm r.2 hη0 hvertsM.2.2.2.2.1 hgF
          have hpH := halfSees_opp_pocket_imp hn hm r.2 hη0 hvertsO.2.2.2.1
            (fc.sees_target (.g2 r k))
          have hg2_y_hi : yLoc r.1 ((fc.guardOf (.g2 r k)) 1) ≤
              gadBy0 n k.1 + (redDeltaH n : ℝ) + gadSH n * (redEta n : ℝ) := by
            have hle := hpH.2 (by linarith only [hpF.1, hη1, h1])
            have hid : gadYv4 n k.1 - gadSH n * (7 * (n : ℝ)) =
                gadBy0 n k.1 + (redDeltaH n : ℝ) := by
              simp only [gadYv4_eq, gadYv11_eq, gadSH_eq]; ring
            have hm1 := mul_le_mul_of_nonneg_left (by linarith only [hpF.1] :
              7 * (n : ℝ) - (redEta n : ℝ) ≤
                gadBx n r.1 k.1 + 607 * (n : ℝ) - (fc.guardOf (.g2 r k)) 0)
              (by simp only [gadSH_eq]; linarith only [hδ0, h1] : 0 ≤ gadSH n)
            linarith only [hle, hid, hm1]
          have hg2_y_lo : gadBy0 n k.1 - 1 ≤ yLoc r.1 ((fc.guardOf (.g2 r k)) 1) := by
            by_cases hlt : (fc.guardOf (.g2 r k)) 0 < gadBx n r.1 k.1 + 600 * (n : ℝ)
            · have hlo := hpF.2 hlt
              have hnn := mul_nonneg (by linarith only [hsDF.2.2.1] : 0 ≤ gadSF n ψ r.1 k.1)
                (sub_pos.mpr hlt).le
              simp only [gadYF_eq] at hlo; linarith only [hlo, hnn]
            · push Not at hlt
              exact main_pocketF_yLoc_ge hn hm r.2 k.2 (fc.guardOf_mem_region (.g2 r k)) hlt hpF.1
          exact ⟨hF.2.2.1, hF.2.2.2.1, hF.2.2.2.2.1, hF.2.2.2.2.2.1, hpF.1, hg2_y_lo, hg2_y_hi⟩


end

end Papers.arxiv_2204_13143
