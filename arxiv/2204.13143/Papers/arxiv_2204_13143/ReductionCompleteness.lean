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

public import Papers.arxiv_2204_13143.ReductionCompletenessStart
public import Papers.arxiv_2204_13143.ReductionCompletenessBand3b

/-!
# Completeness of the 3-SAT Reduction (`arXiv:2204.13143`)

Completes the YES direction of Section 3 (Theorem 5, `main.tex:273-401`): proves clause-tail
visibility from the satisfying-literal guard, combines the start zone and Bands 1–3 into a full
half-guard cover `satGuards n ψ σ` of size at most `redBudget n ψ.length`, and deduces
`reduceThreeSAT φ ∈ MonotoneHalfGuardProblem` whenever `φ ∈ Cslib.Complexity.ThreeSAT`.

## Main results

* `Papers.arxiv_2204_13143.satGuards_cover_band3`: complete Band-3 coverage of round `r`.
* `Papers.arxiv_2204_13143.satGuards_isHalfGuardCover`: `satGuards n ψ σ` half-guards the
  entire reduction polygon when `σ` satisfies `ψ` and the boundary dummy variables are `true`.
* `Papers.arxiv_2204_13143.reduceThreeSAT_completeness`: YES direction of the 3-SAT reduction.
-/

public section

namespace Papers.arxiv_2204_13143

open Cslib.Logic.PL

/-! ### Satisfying-Literal Guard Coverage of the Clause Tail -/

private theorem poly_div_le_sub_shift {m m0 a b c num den : ℝ} (hm2 : 2 ≤ m) (hmd : m + 1 ≤ m0)
    (hden : 0 < den)
    (h : ∀ u w : ℝ, 0 ≤ u → 0 ≤ w → m = u + 2 → m0 = u + w + 3 →
      0 ≤ (b - a) * den - c * num) : a ≤ b - c * (num / den) := by
  rw [mul_div_assoc', le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ hden]
  have := h (m - 2) (m0 - m - 1) (by linarith only [hm2]) (by linarith only [hmd])
    (by ring) (by ring)
  linarith only [this]

private theorem poly_A1 {m m0 : ℝ} (hm2 : 2 ≤ m) (hmd : m + 1 ≤ m0) :
    m ^ 2 + m / 2 ≤ (m0 ^ 2 + m0 / 2) -
      (m0 ^ 2 + m0 / 2 - 1) * ((2000 * (m0 - m) + 1) / (2000 * m0 - 1395)) := by
  refine poly_div_le_sub_shift hm2 hmd (by linarith only [hm2, hmd]) fun u w hu hw hm hm0 ↦ ?_
  rw [hm, hm0]
  have hid : ((u + w + 3) ^ 2 + (u + w + 3) / 2 - ((u + 2) ^ 2 + (u + 2) / 2)) *
        (2000 * (u + w + 3) - 1395) -
      ((u + w + 3) ^ 2 + (u + w + 3) / 2 - 1) * (2000 * (u + w + 3 - (u + 2)) + 1) =
      2000 * u ^ 2 * w + 2000 * u * w ^ 2 + 1999 * u ^ 2 + 9208 * u * w +
        2604 * w ^ 2 + (14407 / 2) * u + 8926 * w + 6318 := by ring
  rw [hid]; positivity

private theorem poly_A2 {m m0 : ℝ} (hm2 : 2 ≤ m) (hmd : m + 1 ≤ m0) :
    m ^ 2 + m / 2 ≤ (m0 ^ 2 + m0 / 2) -
      (m0 ^ 2 + m0 / 2) * ((2000 * (m0 - m) + 1) / (2000 * m0)) := by
  refine poly_div_le_sub_shift hm2 hmd (by linarith only [hm2, hmd]) fun u w hu hw hm hm0 ↦ ?_
  rw [hm, hm0]
  have hid : ((u + w + 3) ^ 2 + (u + w + 3) / 2 - ((u + 2) ^ 2 + (u + 2) / 2)) *
        (2000 * (u + w + 3)) -
      ((u + w + 3) ^ 2 + (u + w + 3) / 2) * (2000 * (u + w + 3 - (u + 2)) + 1) =
      2000 * u ^ 2 * w + 2000 * u * w ^ 2 + 1999 * u ^ 2 + 11998 * u * w +
        3999 * w ^ 2 + (19987 / 2) * u + (31987 / 2) * w + (23979 / 2) := by ring
  rw [hid]; positivity

private theorem poly_A3 {m m0 : ℝ} (hm2 : 2 ≤ m) (hmd : m + 1 ≤ m0) :
    m ^ 2 ≤ (m0 ^ 2 + m0 / 2) -
      (m0 ^ 2 + m0 / 2 - 1) * ((2000 * (m0 - m) + 605) / (2000 * m0 - 1395)) := by
  refine poly_div_le_sub_shift hm2 hmd (by linarith only [hm2, hmd]) fun u w hu hw hm hm0 ↦ ?_
  rw [hm, hm0]
  have hid : ((u + w + 3) ^ 2 + (u + w + 3) / 2 - (u + 2) ^ 2) * (2000 * (u + w + 3) - 1395) -
      ((u + w + 3) ^ 2 + (u + w + 3) / 2 - 1) * (2000 * (u + w + 3 - (u + 2)) + 605) =
      2000 * u ^ 2 * w + 2000 * u * w ^ 2 + 2395 * u ^ 2 + 9000 * u * w +
        2000 * w ^ 2 + 7580 * u + 7000 * w + 5185 := by ring
  rw [hid]; positivity

private theorem poly_A4 {m m0 : ℝ} (hm2 : 2 ≤ m) (hmd : m + 1 ≤ m0) :
    m ^ 2 ≤ (m0 ^ 2 + m0 / 2) -
      (m0 ^ 2 + m0 / 2) * ((2000 * (m0 - m) + 605) / (2000 * m0)) := by
  refine poly_div_le_sub_shift hm2 hmd (by linarith only [hm2, hmd]) fun u w hu hw hm hm0 ↦ ?_
  rw [hm, hm0]
  have hid : ((u + w + 3) ^ 2 + (u + w + 3) / 2 - (u + 2) ^ 2) * (2000 * (u + w + 3)) -
      ((u + w + 3) ^ 2 + (u + w + 3) / 2) * (2000 * (u + w + 3 - (u + 2)) + 605) =
      2000 * u ^ 2 * w + 2000 * u * w ^ 2 + 2395 * u ^ 2 + 11790 * u * w +
        3395 * w ^ 2 + (22135 / 2) * u + (28135 / 2) * w + (23295 / 2) := by ring
  rw [hid]; positivity

private theorem poly_B1 {m m0 : ℝ} (hm2 : 2 ≤ m) (hmd : m + 1 ≤ m0) :
    m ^ 2 + m / 2 ≤ m0 ^ 2 -
      (m0 ^ 2 - 1) * ((2000 * (m0 - m) - 599) / (2000 * m0 - 1995)) := by
  refine poly_div_le_sub_shift hm2 hmd (by linarith only [hm2, hmd]) fun u w hu hw hm hm0 ↦ ?_
  rw [hm, hm0]
  have hid : ((u + w + 3) ^ 2 - ((u + 2) ^ 2 + (u + 2) / 2)) * (2000 * (u + w + 3) - 1995) -
      ((u + w + 3) ^ 2 - 1) * (2000 * (u + w + 3 - (u + 2)) - 599) =
      2000 * u ^ 2 * w + 2000 * u * w ^ 2 + 1599 * u ^ 2 + 8208 * u * w +
        2604 * w ^ 2 + (11203 / 2) * u + 7624 * w + 4812 := by ring
  rw [hid]; positivity

private theorem poly_B2 {m m0 : ℝ} (hm2 : 2 ≤ m) (hmd : m + 1 ≤ m0) :
    m ^ 2 + m / 2 ≤ m0 ^ 2 -
      m0 ^ 2 * ((2000 * (m0 - m) - 599) / (2000 * m0 - 600)) := by
  refine poly_div_le_sub_shift hm2 hmd (by linarith only [hm2, hmd]) fun u w hu hw hm hm0 ↦ ?_
  rw [hm, hm0]
  have hid : ((u + w + 3) ^ 2 - ((u + 2) ^ 2 + (u + 2) / 2)) * (2000 * (u + w + 3) - 600) -
      (u + w + 3) ^ 2 * (2000 * (u + w + 3 - (u + 2)) - 599) =
      2000 * u ^ 2 * w + 2000 * u * w ^ 2 + 1599 * u ^ 2 + 10998 * u * w +
        3999 * w ^ 2 + 7694 * u + 13994 * w + 8991 := by ring
  rw [hid]; positivity

private theorem poly_B3 {m m0 : ℝ} (hm2 : 2 ≤ m) (hmd : m + 1 ≤ m0) :
    m ^ 2 ≤ m0 ^ 2 -
      (m0 ^ 2 - 1) * ((2000 * (m0 - m) + 5) / (2000 * m0 - 1995)) := by
  refine poly_div_le_sub_shift hm2 hmd (by linarith only [hm2, hmd]) fun u w hu hw hm hm0 ↦ ?_
  rw [hm, hm0]
  have hid : ((u + w + 3) ^ 2 - (u + 2) ^ 2) * (2000 * (u + w + 3) - 1995) -
      ((u + w + 3) ^ 2 - 1) * (2000 * (u + w + 3 - (u + 2)) + 5) =
      2000 * u ^ 2 * w + 2000 * u * w ^ 2 + 1995 * u ^ 2 + 8000 * u * w +
        2000 * w ^ 2 + 5980 * u + 6000 * w + 3985 := by ring
  rw [hid]; positivity

private theorem poly_B4 {m m0 : ℝ} (hm2 : 2 ≤ m) (hmd : m + 1 ≤ m0) :
    m ^ 2 ≤ m0 ^ 2 -
      m0 ^ 2 * ((2000 * (m0 - m) + 5) / (2000 * m0 - 600)) := by
  refine poly_div_le_sub_shift hm2 hmd (by linarith only [hm2, hmd]) fun u w hu hw hm hm0 ↦ ?_
  rw [hm, hm0]
  have hid : ((u + w + 3) ^ 2 - (u + 2) ^ 2) * (2000 * (u + w + 3) - 600) -
      (u + w + 3) ^ 2 * (2000 * (u + w + 3 - (u + 2)) + 5) =
      2000 * u ^ 2 * w + 2000 * u * w ^ 2 + 1995 * u ^ 2 + 10790 * u * w +
        3395 * w ^ 2 + 8770 * u + 12370 * w + 8955 := by ring
  rw [hid]; positivity

/-- Endpoint clearance for the satisfying-literal guard `g = redGuardHigh n ψ σ r k`: every
main-chain vertex strictly between `g 0` and either `p₁ = (xv14(n - 1), -H + α)` or
`p₂ = (xC3R n r, -H)` lies on or below the corresponding ray from `g`. -/
private theorem satGuard_clear_main_endpoints {n r k : ℕ} {ψ : CNF ℕ} (σ : ℕ → Bool)
    (hn : 1 ≤ n) (hk : k + 1 < n)
    (hnoT_last : redLitInClause ψ r (redVarAt n r (n - 1)) true = false)
    (hsat : (σ (redVarAt n r k) = true ∧ redLitInClause ψ r (redVarAt n r k) true = true) ∨
      (σ (redVarAt n r k) = false ∧ redLitInClause ψ r (redVarAt n r k) false = true)) :
    let g := redGuardHigh n ψ σ r k
    let x1 := gadBx n r (n - 1) + 605 * (n : ℝ)
    let y1 := gadBy0 n (n - 1)
    let x2 := xC3R n r
    let y2 := -(redH n : ℝ)
    ∀ v ∈ (roundMainQ n ψ r).map qToR, g 0 < v.1 →
      (v.1 < x1 → yLoc r v.2 ≤ yLoc r (g 1) + (y1 - yLoc r (g 1)) * ((v.1 - g 0) / (x1 - g 0))) ∧
      (v.1 < x2 → yLoc r v.2 ≤ yLoc r (g 1) +
        (y2 - yLoc r (g 1)) * ((v.1 - g 0) / (x2 - g 0))) := by
  have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hH := redH_cast n
  have hη0 := redEta_pos hn
  have hη1 := redEta_le hn
  have hα0 := redAlpha_pos hn
  have hα2 := redAlpha_mul_sq hn
  have hbxk := gadBx_eq (n := n) (r := r) (by omega : k < n)
  have hC3L := xC3R_eq_gadBx_last (r := r) hn
  have hsub1 : ((n - (n - 1) : ℕ) : ℝ) = 1 := by
    have : n - (n - 1) = 1 := by omega
    rw [this]; simp
  have hbyL : gadBy0 n (n - 1) = -(redH n : ℝ) + (redAlpha n : ℝ) := by
    simp only [gadBy0_eq]; rw [hsub1]; ring
  set m0 : ℝ := ((n - k : ℕ) : ℝ)
  have hm0_ge2 : 2 ≤ m0 := by dsimp only [m0]; exact_mod_cast (by omega : 2 ≤ n - k)
  have hm0_le : m0 ≤ (n : ℝ) := by dsimp only [m0]; exact_mod_cast (by omega : n - k ≤ n)
  have hxC3_bxk : xC3R n r - gadBx n r k = 2000 * (n : ℝ) * m0 := by
    rw [xC3R_eq hn, hbxk]
    have hnk : m0 = (n : ℝ) - (k : ℝ) := by dsimp only [m0]; rw [Nat.cast_sub (by omega)]
    rw [hnk]; ring
  have hx1_bxk : gadBx n r (n - 1) + 605 * (n : ℝ) - gadBx n r k =
      (2000 * m0 - 1395) * (n : ℝ) := by linarith only [hC3L, hxC3_bxk]
  -- Lower bound `sD ≥ 1` and `sF ≥ 9 / 10` for gadget `k` (for `pD` / `pF` self-clearance)
  have hXrev := redXOf_bounds (by omega : n - 1 - k < n)
  have hbyk := gadBy0_bounds hn (by omega : k < n)
  have hdtk := gadDT_bounds (ψ := ψ) (r := r) hn (by omega : k < n)
  have hsD_ge1 : 1 ≤ (((gadgetSrcQ n ψ r k).2.2 : ℝ) - gadYT n ψ r k) /
      (gadBx n r k - ((gadgetSrcQ n ψ r k).2.1 : ℝ)) := by
    have hsrcF : (redH n : ℝ) - 1 / 50 ≤ ((gadgetSrcQ n ψ r k).2.2 : ℝ) ∧
        0 < gadBx n r k - ((gadgetSrcQ n ψ r k).2.1 : ℝ) ∧
        gadBx n r k - ((gadgetSrcQ n ψ r k).2.1 : ℝ) ≤ 40000 * (n : ℝ) ^ 2 - 600 * (n : ℝ) := by
      by_cases hr0 : r = 0
      · subst hr0; have hv : redVarAt n 0 k = n - 1 - k := by simp [redVarAt_eq]
        have hHF := startHF_bounds hn (by omega : n - 1 - k < n); dsimp only at hHF
        have hP0 : (redPOf n 0 : ℝ) = 0 := by simp [redPOf_cast]
        simp only [gadgetSrcQ_eq, ↓reduceIte, hv, Rat.cast_neg, Rat.cast_div, Rat.cast_mul,
          Rat.cast_sub, Rat.cast_ofNat, Rat.cast_natCast]
        have hbx_d : gadBx n 0 k - -(redXOf n (n - 1 - k) : ℝ) =
            2 * (redXOf n (n - 1 - k) : ℝ) - 600 * (n : ℝ) := by
          simp only [gadBx_val]; rw [hP0]; ring
        rw [hbx_d]
        exact ⟨by linarith only [hHF.1, h1], by nlinarith only [hXrev.1, h1],
          by nlinarith only [hXrev.2, h1]⟩
      · have hreq : r = (r - 1) + 1 := by omega
        have hPr_diff : (redPOf n r : ℝ) - (redPOf n (r - 1) : ℝ) = (redSPin n : ℝ) := by
          conv_lhs => rw [hreq]
          rw [redPOf_cast, redPOf_cast]; push_cast; ring
        have hSP := redSPin_cast hn; have hkp : n - 1 - k < n := by omega
        have hsub : n - 1 - (n - 1 - k) = k := by omega
        have hby' := gadBy0_bounds hn hkp; have hrev := redXOf_rev (by omega : k < n)
        have hXk := redXOf_cast n k
        simp only [gadgetSrcQ_eq, hr0, ↓reduceIte, hsub]
        have hx : ((redPOf n (r - 1) + redXOf n k - 600 * (n : ℚ) + 600 * (n : ℚ) : ℚ) : ℝ) =
            (redPOf n (r - 1) : ℝ) + (redXOf n k : ℝ) := by push_cast; ring
        have hy : ((-(-redH n + redAlpha n * ((n - (n - 1 - k) : ℕ) : ℚ) *
              ((n - (n - 1 - k) : ℕ) : ℚ)) : ℚ) : ℝ) = -gadBy0 n (n - 1 - k) := by
          simp only [gadBy0_eq]; push_cast; ring
        rw [hx, hy]
        have hdx : gadBx n r k - ((redPOf n (r - 1) : ℝ) + (redXOf n k : ℝ)) =
            2 * (redXOf n (n - 1 - k) : ℝ) - 1200 * (n : ℝ) := by
          simp only [gadBx_val]; nlinarith only [hPr_diff, hSP, hrev, hXk]
        rw [hdx]
        exact ⟨by linarith only [hby'.2], by nlinarith only [hXrev.1, h1],
          by nlinarith only [hXrev.2, h1]⟩
    rw [le_div_iff₀ hsrcF.2.1]; simp only [gadYT_eq]
    nlinarith only [hsrcF.1, hsrcF.2.2, hbyk.2, hdtk.2, hH, h1]
  have hsF_ge : 9 / 10 ≤ (((gadgetSrcQ n ψ r k).1.2 : ℝ) - gadYF n k) /
      (gadBx n r k + 600 * (n : ℝ) - ((gadgetSrcQ n ψ r k).1.1 : ℝ)) := by
    have hxF_P : gadBx n r k + 600 * (n : ℝ) - (redPOf n r : ℝ) =
        (redXOf n (n - 1 - k) : ℝ) := by simp only [gadBx_val]; ring
    have hsrcT : (redPOf n r : ℝ) - ((gadgetSrcQ n ψ r k).1.1 : ℝ) =
        (redXOf n (n - 1 - k) : ℝ) ∧
        (redH n : ℝ) - 1 / 50 ≤ ((gadgetSrcQ n ψ r k).1.2 : ℝ) := by
      by_cases hr0 : r = 0
      · subst hr0; have hv : redVarAt n 0 k = n - 1 - k := by simp [redVarAt_eq]
        simp only [gadgetSrcQ_eq, ↓reduceIte, hv, Rat.cast_neg, redPOf_cast, Nat.cast_zero,
          zero_mul]
        exact ⟨by ring, by linarith⟩
      · have hreq : r = (r - 1) + 1 := by omega
        have hPr_diff : (redPOf n r : ℝ) - (redPOf n (r - 1) : ℝ) = (redSPin n : ℝ) := by
          conv_lhs => rw [hreq]
          rw [redPOf_cast, redPOf_cast]; push_cast; ring
        have hSP := redSPin_cast hn; have hkp : n - 1 - k < n := by omega
        have hsub : n - 1 - (n - 1 - k) = k := by omega
        have hby' := gadBy0_bounds hn hkp
        have hdt' := gadDT_bounds (ψ := ψ) (r := r - 1) hn hkp
        have hrev := redXOf_rev (by omega : k < n); have hXk := redXOf_cast n k
        have hv_eq : redVarAt n (r - 1) (n - 1 - k) = redVarAt n r k :=
          redVarAt_prev (by omega) (by omega)
        simp only [gadgetSrcQ_eq, hr0, ↓reduceIte, hsub]
        have hx : ((redPOf n (r - 1) + redXOf n k - 600 * (n : ℚ) : ℚ) : ℝ) =
            (redPOf n (r - 1) : ℝ) + (redXOf n k : ℝ) - 600 * (n : ℝ) := by push_cast; ring
        have hy : ((-(-redH n + redAlpha n * ((n - (n - 1 - k) : ℕ) : ℚ) *
              ((n - (n - 1 - k) : ℕ) : ℚ) +
            if redLitInClause ψ (r - 1) (redVarAt n r k) true = true then
              redAlpha n * ((n - (n - 1 - k) : ℕ) : ℚ) / 2 else 0) : ℚ) : ℝ) =
            -(gadBy0 n (n - 1 - k) + gadDT n ψ (r - 1) (n - 1 - k)) := by
          simp only [gadBy0_eq, gadDT_eq]; rw [hv_eq]; split_ifs <;> push_cast <;> ring
        rw [hx, hy]
        exact ⟨by nlinarith only [hPr_diff, hSP, hrev, hXk], by linarith only [hby'.2, hdt'.2]⟩
    have hden_eq : gadBx n r k + 600 * (n : ℝ) - ((gadgetSrcQ n ψ r k).1.1 : ℝ) =
        2 * (redXOf n (n - 1 - k) : ℝ) := by linarith only [hxF_P, hsrcT.1]
    rw [hden_eq, le_div_iff₀ (by nlinarith only [hXrev.1, h1])]
    simp only [gadYF_eq]; nlinarith only [hsrcT.2, hbyk.2, hH, hXrev.2, h1]
  -- Classify any vertex `v ∈ gadgetMainQ j` (`k < j < n`) into 3 clean shape classes
  have hgad_gt_cls : ∀ j (hj : j < n), k < j → ∀ v ∈ (gadgetMainQ n ψ r j).map qToR,
      let m : ℝ := ((n - j : ℕ) : ℝ)
      yLoc r v.2 ≤ -(redH n : ℝ) ∨
      (j = n - 1 ∧ yLoc r v.2 ≤ -(redH n : ℝ) + (redAlpha n : ℝ) ∧
        v.1 ≤ gadBx n r (n - 1) + 605 * (n : ℝ)) ∨
      (2 ≤ m ∧ m + 1 ≤ m0 ∧
        ((v.1 ≤ xC3R n r - 2000 * (n : ℝ) * m + (redEta n : ℝ) ∧
          yLoc r v.2 ≤ -(redH n : ℝ) + (redAlpha n : ℝ) * (m ^ 2 + m / 2)) ∨
        (v.1 ≤ xC3R n r - (2000 * m - 605) * (n : ℝ) ∧
          yLoc r v.2 ≤ -(redH n : ℝ) + (redAlpha n : ℝ) * m ^ 2))) := by
    intro j hj hkj v hv
    by_cases hjl : j = n - 1
    · subst hjl; right; left
      have hgm := (gadgetMain_y_le hn hj hv).1
      have hb := (gadgetMain_pairwise_and_bounds hn hj).2 v hv
      simp only [gadYT_eq, gadDT_eq] at hgm
      simp only [hnoT_last, Bool.false_eq_true, ↓reduceIte, add_zero] at hgm
      exact ⟨rfl, by linarith only [hgm, hbyL], hb.2.1⟩
    · have hm_ge2 : 2 ≤ ((n - j : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n - j)
      have hmd : ((n - j : ℕ) : ℝ) + 1 ≤ m0 := by
        dsimp only [m0]; exact_mod_cast (by omega : n - j + 1 ≤ n - k)
      have hbxj := gadBx_eq (n := n) (r := r) hj
      have hC3 := xC3R_eq (n := n) (r := r) hn
      have hmj : ((n - j : ℕ) : ℝ) = (n : ℝ) - (j : ℝ) := Nat.cast_sub (by omega)
      have hbxj_C3 : gadBx n r j = xC3R n r - 2000 * (n : ℝ) * ((n - j : ℕ) : ℝ) := by
        nlinarith only [hbxj, hC3, hmj]
      have hgm := gadgetMain_y_le hn hj hv
      have hlistj := gadgetMain_map_eq n ψ r j; dsimp only at hlistj
      rw [hlistj] at hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      have hyT_le : gadYT n ψ r j ≤ -(redH n : ℝ) +
          (redAlpha n : ℝ) * (((n - j : ℕ) : ℝ) ^ 2 + ((n - j : ℕ) : ℝ) / 2) := by
        simp only [gadYT_eq, gadBy0_eq, gadDT_eq]; split_ifs
        · exact le_of_eq (by ring)
        · have : 0 ≤ (redAlpha n : ℝ) * (((n - j : ℕ) : ℝ) / 2) := by positivity
          linarith only [this]
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · right; right; exact ⟨hm_ge2, hmd, Or.inl ⟨by linarith only [hbxj_C3, hη0],
          by simp only [yLoc_yLoc]; exact hyT_le⟩⟩
      · right; right; refine ⟨hm_ge2, hmd, Or.inl ⟨by linarith only [hbxj_C3], ?_⟩⟩
        have := hgm.1; exact this.trans hyT_le
      · left; simp only [yLoc_yLoc]; simp only [gadYv11_eq]
        have hbyj := gadBy0_bounds hn hj; linarith only [hbyj.2, h1]
      · left; simp only [yLoc_yLoc]
        have hbyj := gadBy0_bounds hn hj
        have hnn : 0 ≤ (gadYv1 n j - gadYv11 n j) / (600 * (n : ℝ) - 2) * (redEta n : ℝ) :=
          mul_nonneg (div_nonneg (by simp only [gadYv1_eq, gadYv11_eq]; nlinarith only [h1])
            (by linarith only [h1])) hη0.le
        simp only [gadYv11_eq] at hnn ⊢; linarith only [hbyj.2, hnn, h1]
      · right; right; exact ⟨hm_ge2, hmd, Or.inr ⟨by linarith only [hbxj_C3, h1],
          by simp only [yLoc_yLoc, gadYF_eq, gadBy0_eq]; exact le_of_eq (by ring)⟩⟩
      · right; right; refine ⟨hm_ge2, hmd, Or.inr ⟨by linarith only [hbxj_C3, hη1, h1], ?_⟩⟩
        have hgt : gadBx n r j + 600 * (n : ℝ) < gadBx n r j + 600 * (n : ℝ) + (redEta n : ℝ) := by
          linarith only [hη0]
        have h2' := hgm.2.1 hgt; simp only [gadYF_eq, gadBy0_eq] at h2'; exact h2'
      · right; right; refine ⟨hm_ge2, hmd, Or.inr ⟨by linarith only [hbxj_C3], ?_⟩⟩
        have hgt : gadBx n r j + 600 * (n : ℝ) < gadBx n r j + 605 * (n : ℝ) := by
          linarith only [h1]
        have h2' := hgm.2.1 hgt; simp only [gadYF_eq, gadBy0_eq] at h2'; exact h2'
  dsimp only
  intro v hv hgv
  rcases hsat with ⟨hsig, hpos⟩ | ⟨hsig, hneg⟩
  · -- Branch A: `σ = true, pos_in_c = true`, `g = (bx(k), -H + α*(m0^2 + m0/2))`
    have hg0 : (redGuardHigh n ψ σ r k) 0 = gadBx n r k := by
      simp [redGuardHigh_eq, redGuard1_eq, hsig]
    have hg1 : yLoc r ((redGuardHigh n ψ σ r k) 1) =
        -(redH n : ℝ) + (redAlpha n : ℝ) * (m0 ^ 2 + m0 / 2) := by
      simp only [redGuardHigh_eq, redGuard1_eq, hsig, ↓reduceIte, mkPlane_one, yLoc_yLoc,
        gadYT_eq, gadDT_eq,
        hpos, gadBy0_eq, m0]; ring
    have hd1 : 0 < gadBx n r (n - 1) + 605 * (n : ℝ) - gadBx n r k := by
      rw [hx1_bxk]; nlinarith only [hm0_ge2, h1]
    have hd2 : 0 < xC3R n r - gadBx n r k := by rw [hxC3_bxk]; nlinarith only [hm0_ge2, h1]
    rw [hg0] at hgv ⊢; rw [hg1]
    rcases mem_roundMain_in_gadget hv with ha | ⟨j, hj, hm'⟩ | rfl
    · have hb := (anchorMain_pairwise_and_bounds (r := r) hn).2 v ha
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      exfalso; nlinarith only [hgv, hbxk, hb.2.1, hk0, hη1, h1]
    · have hb := (gadgetMain_pairwise_and_bounds hn hj).2 v hm'
      have hkj : k ≤ j := by
        by_contra hlt; push Not at hlt
        have hbxj := gadBx_eq (n := n) (r := r) hj
        have : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hlt
        nlinarith only [hgv, hb.2.1, hbxj, hbxk, this, h1]
      rcases eq_or_lt_of_le hkj with rfl | hlt
      · -- `j = k`: split `pD` vs `xv11..xv14` (`v.1 ≤ bx + 605*n`, `v.2 ≤ by0 = -H + α*m0^2`)
        have hlistk := gadgetMain_map_eq n ψ r k; dsimp only at hlistk
        have hself : (v.1 = gadBx n r k + (redEta n : ℝ) ∧
            yLoc r v.2 ≤ -(redH n : ℝ) + (redAlpha n : ℝ) * (m0 ^ 2 + m0 / 2) - (redEta n : ℝ)) ∨
            (v.1 ≤ gadBx n r k + 605 * (n : ℝ) ∧
              yLoc r v.2 ≤ -(redH n : ℝ) + (redAlpha n : ℝ) * m0 ^ 2) := by
          have hgm := gadgetMain_y_le hn hj hm'
          rw [hlistk] at hm'; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm'
          rcases hm' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · linarith only [hgv]
          · left; refine ⟨rfl, ?_⟩
            simp only [yLoc_yLoc]
            have hyt : gadYT n ψ r k = -(redH n : ℝ) + (redAlpha n : ℝ) * (m0 ^ 2 + m0 / 2) := by
              simp only [gadYT_eq, gadDT_eq, gadBy0_eq, m0]; simp only [hpos, ↓reduceIte]; ring
            have hm1 := mul_le_mul_of_nonneg_right hsD_ge1 hη0.le
            linarith only [hyt, hm1]
          · right; exact ⟨by linarith only [h1], by
              simp only [yLoc_yLoc, gadYv11_eq, gadBy0_eq, m0]; linarith only [h1]⟩
          · right; refine ⟨by linarith only [hη1, h1], ?_⟩
            simp only [yLoc_yLoc]
            have hnn : 0 ≤ (gadYv1 n k - gadYv11 n k) / (600 * (n : ℝ) - 2) * (redEta n : ℝ) :=
              mul_nonneg (div_nonneg (by simp only [gadYv1_eq, gadYv11_eq]; nlinarith only [h1])
                (by linarith only [h1])) hη0.le
            simp only [gadYv11_eq, gadBy0_eq, m0] at hnn ⊢; linarith only [hnn, h1]
          · right; exact ⟨by linarith only [h1],
              by simp only [yLoc_yLoc, gadYF_eq, gadBy0_eq, m0]; exact le_of_eq (by ring)⟩
          · right; refine ⟨by linarith only [hη1, h1], ?_⟩
            have hgt : gadBx n r k + 600 * (n : ℝ) <
                gadBx n r k + 600 * (n : ℝ) + (redEta n : ℝ) := by linarith only [hη0]
            have := hgm.2.1 hgt; simp only [gadYF_eq, gadBy0_eq] at this; exact this
          · right; refine ⟨le_rfl, ?_⟩
            have hgt : gadBx n r k + 600 * (n : ℝ) < gadBx n r k + 605 * (n : ℝ) := by
              linarith only [h1]
            have := hgm.2.1 hgt; simp only [gadYF_eq, gadBy0_eq] at this; exact this
        rcases hself with ⟨hvx, hvy⟩ | ⟨hvx, hvy⟩
        · have hdrop_b1 : -(1 : ℝ) ≤ (gadBy0 n (n - 1) -
              (-(redH n : ℝ) + (redAlpha n : ℝ) * (m0 ^ 2 + m0 / 2))) /
              (gadBx n r (n - 1) + 605 * (n : ℝ) - gadBx n r k) := by
            rw [hbyL, le_div_iff₀ hd1, hx1_bxk]
            have hα_m0 : (redAlpha n : ℝ) * (m0 ^ 2 + m0 / 2) ≤ 1 := by
              have hle : m0 ^ 2 + m0 / 2 ≤ 2 * (n : ℝ) ^ 2 := by
                nlinarith only [hm0_ge2, hm0_le, h1]
              have := mul_le_mul_of_nonneg_left hle hα0.le; linarith only [this, hα2]
            nlinarith only [hα_m0, hα0, hm0_ge2, h1]
          have hdrop_b2 : -(1 : ℝ) ≤ (-(redH n : ℝ) -
              (-(redH n : ℝ) + (redAlpha n : ℝ) * (m0 ^ 2 + m0 / 2))) /
              (xC3R n r - gadBx n r k) := by
            rw [le_div_iff₀ hd2, hxC3_bxk]
            have hα_m0 : (redAlpha n : ℝ) * (m0 ^ 2 + m0 / 2) ≤ 1 := by
              have hle : m0 ^ 2 + m0 / 2 ≤ 2 * (n : ℝ) ^ 2 := by
                nlinarith only [hm0_ge2, hm0_le, h1]
              have := mul_le_mul_of_nonneg_left hle hα0.le; linarith only [this, hα2]
            nlinarith only [hα_m0, hm0_ge2, h1]
          constructor <;> intro _ <;> rw [hvx]
          · have hm1 := mul_le_mul_of_nonneg_right hdrop_b1 hη0.le
            have hsimp : (gadBy0 n (n - 1) - (-(redH n : ℝ) + (redAlpha n : ℝ) *
                (m0 ^ 2 + m0 / 2))) / (gadBx n r (n - 1) + 605 * (n : ℝ) - gadBx n r k) *
                (redEta n : ℝ) =
                (gadBy0 n (n - 1) - (-(redH n : ℝ) + (redAlpha n : ℝ) * (m0 ^ 2 + m0 / 2))) *
                  ((gadBx n r k + (redEta n : ℝ) - gadBx n r k) /
                    (gadBx n r (n - 1) + 605 * (n : ℝ) - gadBx n r k)) := by ring
            linarith only [hvy, hm1, hsimp]
          · have hm1 := mul_le_mul_of_nonneg_right hdrop_b2 hη0.le
            have hsimp : (-(redH n : ℝ) - (-(redH n : ℝ) + (redAlpha n : ℝ) *
                (m0 ^ 2 + m0 / 2))) / (xC3R n r - gadBx n r k) * (redEta n : ℝ) =
                (-(redH n : ℝ) - (-(redH n : ℝ) + (redAlpha n : ℝ) * (m0 ^ 2 + m0 / 2))) *
                  ((gadBx n r k + (redEta n : ℝ) - gadBx n r k) /
                    (xC3R n r - gadBx n r k)) := by ring
            linarith only [hvy, hm1, hsimp]
        · -- `v.1 ≤ bx + 605*n`, `v.2 ≤ -H + α*m0^2`
          have hdx_le : v.1 - gadBx n r k ≤ 605 * (n : ℝ) := by linarith only [hvx]
          constructor <;> intro _
          · rw [hbyL, hx1_bxk]
            have hneg : -(redH n : ℝ) + (redAlpha n : ℝ) -
                (-(redH n : ℝ) + (redAlpha n : ℝ) * (m0 ^ 2 + m0 / 2)) =
                -(redAlpha n : ℝ) * (m0 ^ 2 + m0 / 2 - 1) := by ring
            rw [hneg]
            have hfrac : (v.1 - gadBx n r k) / ((2000 * m0 - 1395) * (n : ℝ)) ≤
                605 / (2000 * m0 - 1395) := by
              rw [div_le_div_iff₀ (by nlinarith only [hm0_ge2, h1]) (by linarith only [hm0_ge2])]
              nlinarith only [hdx_le, hm0_ge2, h1]
            have hmul := mul_le_mul_of_nonneg_left hfrac
              (by nlinarith only [hα0, hm0_ge2] : 0 ≤ (redAlpha n : ℝ) * (m0 ^ 2 + m0 / 2 - 1))
            have hpoly : (m0 ^ 2 + m0 / 2 - 1) * (605 / (2000 * m0 - 1395)) ≤ m0 / 2 := by
              rw [mul_div_assoc', div_le_iff₀ (by linarith only [hm0_ge2])]
              have hu : 0 ≤ m0 - 2 := by linarith only [hm0_ge2]
              nlinarith only [hu]
            have hmul2 := mul_le_mul_of_nonneg_left hpoly hα0.le
            have hsimp : (redAlpha n : ℝ) * (m0 ^ 2 + m0 / 2 - 1) * (605 / (2000 * m0 - 1395)) =
                (redAlpha n : ℝ) * ((m0 ^ 2 + m0 / 2 - 1) * (605 / (2000 * m0 - 1395))) := by ring
            linarith only [hvy, hmul, hmul2, hsimp]
          · rw [hxC3_bxk]
            have hneg : -(redH n : ℝ) - (-(redH n : ℝ) + (redAlpha n : ℝ) * (m0 ^ 2 + m0 / 2)) =
                -(redAlpha n : ℝ) * (m0 ^ 2 + m0 / 2) := by ring
            rw [hneg]
            have hfrac : (v.1 - gadBx n r k) / (2000 * (n : ℝ) * m0) ≤ 605 / (2000 * m0) := by
              rw [div_le_div_iff₀ (by nlinarith only [hm0_ge2, h1]) (by linarith only [hm0_ge2])]
              nlinarith only [hdx_le, hm0_ge2, h1]
            have hmul := mul_le_mul_of_nonneg_left hfrac
              (by nlinarith only [hα0, hm0_ge2] : 0 ≤ (redAlpha n : ℝ) * (m0 ^ 2 + m0 / 2))
            have hpoly : (m0 ^ 2 + m0 / 2) * (605 / (2000 * m0)) ≤ m0 / 2 := by
              rw [mul_div_assoc', div_le_iff₀ (by linarith only [hm0_ge2])]
              nlinarith only [hm0_ge2]
            have hmul2 := mul_le_mul_of_nonneg_left hpoly hα0.le
            have hsimp : (redAlpha n : ℝ) * (m0 ^ 2 + m0 / 2) * (605 / (2000 * m0)) =
                (redAlpha n : ℝ) * ((m0 ^ 2 + m0 / 2) * (605 / (2000 * m0))) := by ring
            linarith only [hvy, hmul, hmul2, hsimp]
      · -- `k < j`: use `hgad_gt_cls`
        have hcls := hgad_gt_cls j hj hlt v hm'; dsimp only at hcls
        set m : ℝ := ((n - j : ℕ) : ℝ)
        rcases hcls with hnegH | ⟨_, hle1, hvx1⟩ | ⟨hm2, hmd, hleft | hright⟩
        · constructor
          · intro hv1
            have ht : (v.1 - gadBx n r k) / (gadBx n r (n - 1) + 605 * (n : ℝ) - gadBx n r k) ≤ 1 :=
              (div_le_one hd1).mpr (by linarith only [hv1])
            have hdn : gadBy0 n (n - 1) -
                (-(redH n : ℝ) + (redAlpha n : ℝ) * (m0 ^ 2 + m0 / 2)) ≤ 0 := by
              rw [hbyL]; nlinarith only [hα0, hm0_ge2]
            have hm1 := mul_le_mul_of_nonpos_left ht hdn
            rw [hbyL] at hm1 ⊢; linarith only [hnegH, hm1, hα0]
          · intro hv2
            have ht : (v.1 - gadBx n r k) / (xC3R n r - gadBx n r k) ≤ 1 :=
              (div_le_one hd2).mpr (by linarith only [hv2])
            have hdn : -(redH n : ℝ) -
                (-(redH n : ℝ) + (redAlpha n : ℝ) * (m0 ^ 2 + m0 / 2)) ≤ 0 := by
              nlinarith only [hα0, hm0_ge2]
            have hm1 := mul_le_mul_of_nonpos_left ht hdn
            linarith only [hnegH, hm1]
        · constructor
          · intro hv1
            have ht : (v.1 - gadBx n r k) / (gadBx n r (n - 1) + 605 * (n : ℝ) - gadBx n r k) ≤ 1 :=
              (div_le_one hd1).mpr (by linarith only [hv1])
            have hdn : gadBy0 n (n - 1) -
                (-(redH n : ℝ) + (redAlpha n : ℝ) * (m0 ^ 2 + m0 / 2)) ≤ 0 := by
              rw [hbyL]; nlinarith only [hα0, hm0_ge2]
            have hm1 := mul_le_mul_of_nonpos_left ht hdn
            rw [hbyL] at hm1 ⊢; linarith only [hle1, hm1]
          · intro _
            have hdx_le : v.1 - gadBx n r k ≤ (2000 * m0 - 1395) * (n : ℝ) := by
              linarith only [hvx1, hx1_bxk]
            rw [hxC3_bxk]
            have hneg : -(redH n : ℝ) - (-(redH n : ℝ) + (redAlpha n : ℝ) * (m0 ^ 2 + m0 / 2)) =
                -(redAlpha n : ℝ) * (m0 ^ 2 + m0 / 2) := by ring
            rw [hneg]
            have hfrac : (v.1 - gadBx n r k) / (2000 * (n : ℝ) * m0) ≤
                (2000 * m0 - 1395) / (2000 * m0) := by
              rw [div_le_div_iff₀ (by nlinarith only [hm0_ge2, h1]) (by linarith only [hm0_ge2])]
              nlinarith only [hdx_le, hm0_ge2, h1]
            have hmul := mul_le_mul_of_nonneg_left hfrac
              (by nlinarith only [hα0, hm0_ge2] : 0 ≤ (redAlpha n : ℝ) * (m0 ^ 2 + m0 / 2))
            have hpoly : 1 ≤ (m0 ^ 2 + m0 / 2) * (1 - (2000 * m0 - 1395) / (2000 * m0)) := by
              have h1' : 1 - (2000 * m0 - 1395) / (2000 * m0) = 1395 / (2000 * m0) := by
                field_simp [(by linarith only [hm0_ge2] : m0 ≠ 0)]; ring
              rw [h1', mul_div_assoc', le_div_iff₀ (by linarith only [hm0_ge2])]
              nlinarith only [hm0_ge2]
            have hmul2 := mul_le_mul_of_nonneg_left hpoly hα0.le
            have hsimp : (redAlpha n : ℝ) * (m0 ^ 2 + m0 / 2) -
                (redAlpha n : ℝ) * (m0 ^ 2 + m0 / 2) * ((2000 * m0 - 1395) / (2000 * m0)) =
                (redAlpha n : ℝ) * ((m0 ^ 2 + m0 / 2) *
                  (1 - (2000 * m0 - 1395) / (2000 * m0))) := by ring
            linarith only [hle1, hmul, hmul2, hsimp]
        · -- `v.1 ≤ xC3 - 2000*n*m + η`, `v.2 ≤ -H + α*(m^2 + m/2)`
          have hdx_le : v.1 - gadBx n r k ≤ (2000 * (m0 - m) + 1) * (n : ℝ) := by
            nlinarith only [hleft.1, hxC3_bxk, hη1, h1]
          constructor <;> intro _
          · rw [hbyL, hx1_bxk]
            have hneg : -(redH n : ℝ) + (redAlpha n : ℝ) -
                (-(redH n : ℝ) + (redAlpha n : ℝ) * (m0 ^ 2 + m0 / 2)) =
                -(redAlpha n : ℝ) * (m0 ^ 2 + m0 / 2 - 1) := by ring
            rw [hneg]
            have hfrac : (v.1 - gadBx n r k) / ((2000 * m0 - 1395) * (n : ℝ)) ≤
                (2000 * (m0 - m) + 1) / (2000 * m0 - 1395) := by
              rw [div_le_div_iff₀ (by nlinarith only [hm0_ge2, h1]) (by linarith only [hm0_ge2])]
              nlinarith only [hdx_le, hm0_ge2, h1]
            have hmul := mul_le_mul_of_nonneg_left hfrac
              (by nlinarith only [hα0, hm0_ge2] : 0 ≤ (redAlpha n : ℝ) * (m0 ^ 2 + m0 / 2 - 1))
            have hpoly := poly_A1 hm2 hmd
            have hmul2 := mul_le_mul_of_nonneg_left hpoly hα0.le
            have hsimp : (redAlpha n : ℝ) * (m0 ^ 2 + m0 / 2) -
                (redAlpha n : ℝ) * (m0 ^ 2 + m0 / 2 - 1) *
                  ((2000 * (m0 - m) + 1) / (2000 * m0 - 1395)) =
                (redAlpha n : ℝ) * ((m0 ^ 2 + m0 / 2) -
                  (m0 ^ 2 + m0 / 2 - 1) * ((2000 * (m0 - m) + 1) / (2000 * m0 - 1395))) := by ring
            linarith only [hleft.2, hmul, hmul2, hsimp]
          · rw [hxC3_bxk]
            have hneg : -(redH n : ℝ) - (-(redH n : ℝ) + (redAlpha n : ℝ) * (m0 ^ 2 + m0 / 2)) =
                -(redAlpha n : ℝ) * (m0 ^ 2 + m0 / 2) := by ring
            rw [hneg]
            have hfrac : (v.1 - gadBx n r k) / (2000 * (n : ℝ) * m0) ≤
                (2000 * (m0 - m) + 1) / (2000 * m0) := by
              rw [div_le_div_iff₀ (by nlinarith only [hm0_ge2, h1]) (by linarith only [hm0_ge2])]
              nlinarith only [hdx_le, hm0_ge2, h1]
            have hmul := mul_le_mul_of_nonneg_left hfrac
              (by nlinarith only [hα0, hm0_ge2] : 0 ≤ (redAlpha n : ℝ) * (m0 ^ 2 + m0 / 2))
            have hpoly := poly_A2 hm2 hmd
            have hmul2 := mul_le_mul_of_nonneg_left hpoly hα0.le
            have hsimp : (redAlpha n : ℝ) * (m0 ^ 2 + m0 / 2) -
                (redAlpha n : ℝ) * (m0 ^ 2 + m0 / 2) * ((2000 * (m0 - m) + 1) / (2000 * m0)) =
                (redAlpha n : ℝ) * ((m0 ^ 2 + m0 / 2) -
                  (m0 ^ 2 + m0 / 2) * ((2000 * (m0 - m) + 1) / (2000 * m0))) := by ring
            linarith only [hleft.2, hmul, hmul2, hsimp]
        · -- `v.1 ≤ xC3 - (2000*m - 605)*n`, `v.2 ≤ -H + α*m^2`
          have hdx_le : v.1 - gadBx n r k ≤ (2000 * (m0 - m) + 605) * (n : ℝ) := by
            linarith only [hright.1, hxC3_bxk]
          constructor <;> intro _
          · rw [hbyL, hx1_bxk]
            have hneg : -(redH n : ℝ) + (redAlpha n : ℝ) -
                (-(redH n : ℝ) + (redAlpha n : ℝ) * (m0 ^ 2 + m0 / 2)) =
                -(redAlpha n : ℝ) * (m0 ^ 2 + m0 / 2 - 1) := by ring
            rw [hneg]
            have hfrac : (v.1 - gadBx n r k) / ((2000 * m0 - 1395) * (n : ℝ)) ≤
                (2000 * (m0 - m) + 605) / (2000 * m0 - 1395) := by
              rw [div_le_div_iff₀ (by nlinarith only [hm0_ge2, h1]) (by linarith only [hm0_ge2])]
              nlinarith only [hdx_le, hm0_ge2, h1]
            have hmul := mul_le_mul_of_nonneg_left hfrac
              (by nlinarith only [hα0, hm0_ge2] : 0 ≤ (redAlpha n : ℝ) * (m0 ^ 2 + m0 / 2 - 1))
            have hpoly := poly_A3 hm2 hmd
            have hmul2 := mul_le_mul_of_nonneg_left hpoly hα0.le
            have hsimp : (redAlpha n : ℝ) * (m0 ^ 2 + m0 / 2) -
                (redAlpha n : ℝ) * (m0 ^ 2 + m0 / 2 - 1) *
                  ((2000 * (m0 - m) + 605) / (2000 * m0 - 1395)) =
                (redAlpha n : ℝ) * ((m0 ^ 2 + m0 / 2) -
                  (m0 ^ 2 + m0 / 2 - 1) * ((2000 * (m0 - m) + 605) / (2000 * m0 - 1395))) := by ring
            linarith only [hright.2, hmul, hmul2, hsimp]
          · rw [hxC3_bxk]
            have hneg : -(redH n : ℝ) - (-(redH n : ℝ) + (redAlpha n : ℝ) * (m0 ^ 2 + m0 / 2)) =
                -(redAlpha n : ℝ) * (m0 ^ 2 + m0 / 2) := by ring
            rw [hneg]
            have hfrac : (v.1 - gadBx n r k) / (2000 * (n : ℝ) * m0) ≤
                (2000 * (m0 - m) + 605) / (2000 * m0) := by
              rw [div_le_div_iff₀ (by nlinarith only [hm0_ge2, h1]) (by linarith only [hm0_ge2])]
              nlinarith only [hdx_le, hm0_ge2, h1]
            have hmul := mul_le_mul_of_nonneg_left hfrac
              (by nlinarith only [hα0, hm0_ge2] : 0 ≤ (redAlpha n : ℝ) * (m0 ^ 2 + m0 / 2))
            have hpoly := poly_A4 hm2 hmd
            have hmul2 := mul_le_mul_of_nonneg_left hpoly hα0.le
            have hsimp : (redAlpha n : ℝ) * (m0 ^ 2 + m0 / 2) -
                (redAlpha n : ℝ) * (m0 ^ 2 + m0 / 2) * ((2000 * (m0 - m) + 605) / (2000 * m0)) =
                (redAlpha n : ℝ) * ((m0 ^ 2 + m0 / 2) -
                  (m0 ^ 2 + m0 / 2) * ((2000 * (m0 - m) + 605) / (2000 * m0))) := by ring
            linarith only [hright.2, hmul, hmul2, hsimp]
    · exact ⟨fun h ↦ by linarith only [h, hC3L, h1], fun h ↦ by linarith only [h]⟩
  · -- Branch B: `σ = false, neg_in_c = true`, `g = (xF(k), -H + α*m0^2)`
    have hg0 : (redGuardHigh n ψ σ r k) 0 = gadBx n r k + 600 * (n : ℝ) := by
      simp [redGuardHigh_eq, redGuard2_eq, hsig]
    have hg1 : yLoc r ((redGuardHigh n ψ σ r k) 1) = -(redH n : ℝ) + (redAlpha n : ℝ) * m0 ^ 2 := by
      simp only [redGuardHigh_eq, redGuard2_eq, hsig, Bool.false_eq_true, ↓reduceIte, mkPlane_one,
        yLoc_yLoc, gadYF_eq, gadBy0_eq, m0]
    have hx1_xF : gadBx n r (n - 1) + 605 * (n : ℝ) - (gadBx n r k + 600 * (n : ℝ)) =
        (2000 * m0 - 1995) * (n : ℝ) := by linarith only [hx1_bxk]
    have hx2_xF : xC3R n r - (gadBx n r k + 600 * (n : ℝ)) = (2000 * m0 - 600) * (n : ℝ) := by
      linarith only [hxC3_bxk]
    have hd1 : 0 < gadBx n r (n - 1) + 605 * (n : ℝ) - (gadBx n r k + 600 * (n : ℝ)) := by
      rw [hx1_xF]; nlinarith only [hm0_ge2, h1]
    have hd2 : 0 < xC3R n r - (gadBx n r k + 600 * (n : ℝ)) := by
      rw [hx2_xF]; nlinarith only [hm0_ge2, h1]
    rw [hg0] at hgv ⊢; rw [hg1]
    rcases mem_roundMain_in_gadget hv with ha | ⟨j, hj, hm'⟩ | rfl
    · have hb := (anchorMain_pairwise_and_bounds (r := r) hn).2 v ha
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      exfalso; nlinarith only [hgv, hbxk, hb.2.1, hk0, hη1, h1]
    · have hb := (gadgetMain_pairwise_and_bounds hn hj).2 v hm'
      have hkj : k ≤ j := by
        by_contra hlt; push Not at hlt
        have hbxj := gadBx_eq (n := n) (r := r) hj
        have : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hlt
        nlinarith only [hgv, hb.2.1, hbxj, hbxk, this, h1]
      rcases eq_or_lt_of_le hkj with rfl | hlt
      · -- `j = k`: `v` is strictly right of `xF`, so `v = pF` or `v = xv14`!
        have hlistk := gadgetMain_map_eq n ψ r k; dsimp only at hlistk
        rw [hlistk] at hm'; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm'
        rcases hm' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exfalso; linarith only [hgv, h1]
        · exfalso; linarith only [hgv, hη1, h1]
        · exfalso; linarith only [hgv]
        · exfalso; linarith only [hgv, hη1]
        · exfalso; linarith only [hgv]
        · -- `v = pF`: `yF - sF*η`, `sF ≥ 9/10 >> drop/η`
          simp only [yLoc_yLoc]
          have hvy : gadYF n k - (((gadgetSrcQ n ψ r k).1.2 : ℝ) - gadYF n k) /
              (gadBx n r k + 600 * (n : ℝ) - ((gadgetSrcQ n ψ r k).1.1 : ℝ)) * (redEta n : ℝ) ≤
              -(redH n : ℝ) + (redAlpha n : ℝ) * m0 ^ 2 - (9 / 10) * (redEta n : ℝ) := by
            have hm1 := mul_le_mul_of_nonneg_right hsF_ge hη0.le
            simp only [gadYF_eq, gadBy0_eq, m0] at hm1 ⊢; linarith only [hm1]
          have hα_m0 : (redAlpha n : ℝ) * m0 ^ 2 ≤ 1 := by
            have hle : m0 ^ 2 ≤ (n : ℝ) ^ 2 := by nlinarith only [hm0_ge2, hm0_le]
            have := mul_le_mul_of_nonneg_left hle hα0.le; linarith only [this, hα2]
          constructor <;> intro _
          · have hdb : -(9 / 10 : ℝ) ≤ (gadBy0 n (n - 1) -
                (-(redH n : ℝ) + (redAlpha n : ℝ) * m0 ^ 2)) /
                (gadBx n r (n - 1) + 605 * (n : ℝ) - (gadBx n r k + 600 * (n : ℝ))) := by
              rw [hbyL, le_div_iff₀ hd1, hx1_xF]; nlinarith only [hα_m0, hα0, hm0_ge2, h1]
            have hm1 := mul_le_mul_of_nonneg_right hdb hη0.le
            have hsimp : (gadBy0 n (n - 1) - (-(redH n : ℝ) + (redAlpha n : ℝ) * m0 ^ 2)) /
                (gadBx n r (n - 1) + 605 * (n : ℝ) - (gadBx n r k + 600 * (n : ℝ))) *
                (redEta n : ℝ) =
                (gadBy0 n (n - 1) - (-(redH n : ℝ) + (redAlpha n : ℝ) * m0 ^ 2)) *
                  ((gadBx n r k + 600 * (n : ℝ) + (redEta n : ℝ) - (gadBx n r k + 600 * (n : ℝ))) /
                    (gadBx n r (n - 1) + 605 * (n : ℝ) - (gadBx n r k + 600 * (n : ℝ)))) := by ring
            linarith only [hvy, hm1, hsimp]
          · have hdb : -(9 / 10 : ℝ) ≤ (-(redH n : ℝ) -
                (-(redH n : ℝ) + (redAlpha n : ℝ) * m0 ^ 2)) /
                (xC3R n r - (gadBx n r k + 600 * (n : ℝ))) := by
              rw [le_div_iff₀ hd2, hx2_xF]; nlinarith only [hα_m0, hm0_ge2, h1]
            have hm1 := mul_le_mul_of_nonneg_right hdb hη0.le
            have hsimp : (-(redH n : ℝ) - (-(redH n : ℝ) + (redAlpha n : ℝ) * m0 ^ 2)) /
                (xC3R n r - (gadBx n r k + 600 * (n : ℝ))) * (redEta n : ℝ) =
                (-(redH n : ℝ) - (-(redH n : ℝ) + (redAlpha n : ℝ) * m0 ^ 2)) *
                  ((gadBx n r k + 600 * (n : ℝ) + (redEta n : ℝ) - (gadBx n r k + 600 * (n : ℝ))) /
                    (xC3R n r - (gadBx n r k + 600 * (n : ℝ)))) := by ring
            linarith only [hvy, hm1, hsimp]
        · -- `v = xv14(k)`: `yv14(k) = -H + α*m0^2 - α*m0/100` (using `hneg`!)
          simp only [yLoc_yLoc]
          have hv14 : gadYv14 n ψ r k = -(redH n : ℝ) + (redAlpha n : ℝ) * (m0 ^ 2 - m0 / 100) := by
            simp only [gadYv14_eq, gadYF_eq, gadBy0_eq, m0]; simp only [hneg, ↓reduceIte]; ring
          rw [hv14]
          have hdx5 : gadBx n r k + 605 * (n : ℝ) -
              (gadBx n r k + 600 * (n : ℝ)) = 5 * (n : ℝ) := by
            ring
          constructor <;> intro _
          · rw [hdx5, hbyL, hx1_xF]
            have hneg' : -(redH n : ℝ) + (redAlpha n : ℝ) -
                (-(redH n : ℝ) + (redAlpha n : ℝ) * m0 ^ 2) = -(redAlpha n : ℝ) * (m0 ^ 2 - 1) := by
              ring
            rw [hneg']
            have hfrac : 5 * (n : ℝ) / ((2000 * m0 - 1995) * (n : ℝ)) = 5 / (2000 * m0 - 1995) := by
              have hn0 : (n : ℝ) ≠ 0 := by linarith only [h1]
              field_simp [hn0]
            rw [hfrac]
            have hpoly : (m0 ^ 2 - 1) * (5 / (2000 * m0 - 1995)) ≤ m0 / 100 := by
              rw [mul_div_assoc', div_le_iff₀ (by linarith only [hm0_ge2])]
              have hu : 0 ≤ m0 - 2 := by linarith only [hm0_ge2]
              nlinarith only [hu]
            have hm2 := mul_le_mul_of_nonneg_left hpoly hα0.le
            have hsimp : (redAlpha n : ℝ) * (m0 ^ 2 - 1) * (5 / (2000 * m0 - 1995)) =
                (redAlpha n : ℝ) * ((m0 ^ 2 - 1) * (5 / (2000 * m0 - 1995))) := by ring
            linarith only [hm2, hsimp]
          · rw [hdx5, hx2_xF]
            have hneg' : -(redH n : ℝ) - (-(redH n : ℝ) + (redAlpha n : ℝ) * m0 ^ 2) =
                -(redAlpha n : ℝ) * m0 ^ 2 := by ring
            rw [hneg']
            have hfrac : 5 * (n : ℝ) / ((2000 * m0 - 600) * (n : ℝ)) = 5 / (2000 * m0 - 600) := by
              have hn0 : (n : ℝ) ≠ 0 := by linarith only [h1]
              field_simp [hn0]
            rw [hfrac]
            have hpoly : m0 ^ 2 * (5 / (2000 * m0 - 600)) ≤ m0 / 100 := by
              rw [mul_div_assoc', div_le_iff₀ (by linarith only [hm0_ge2])]
              nlinarith only [hm0_ge2]
            have hm2 := mul_le_mul_of_nonneg_left hpoly hα0.le
            have hsimp : (redAlpha n : ℝ) * m0 ^ 2 * (5 / (2000 * m0 - 600)) =
                (redAlpha n : ℝ) * (m0 ^ 2 * (5 / (2000 * m0 - 600))) := by ring
            linarith only [hm2, hsimp]
      · -- `k < j` in Branch B: use `hgad_gt_cls`
        have hcls := hgad_gt_cls j hj hlt v hm'; dsimp only at hcls
        set m : ℝ := ((n - j : ℕ) : ℝ)
        rcases hcls with hnegH | ⟨_, hle1, hvx1⟩ | ⟨hm2, hmd, hleft | hright⟩
        · constructor
          · intro hv1
            have ht : (v.1 - (gadBx n r k + 600 * (n : ℝ))) /
                (gadBx n r (n - 1) + 605 * (n : ℝ) - (gadBx n r k + 600 * (n : ℝ))) ≤ 1 :=
              (div_le_one hd1).mpr (by linarith only [hv1])
            have hdn : gadBy0 n (n - 1) - (-(redH n : ℝ) + (redAlpha n : ℝ) * m0 ^ 2) ≤ 0 := by
              have hm0_sq : 4 ≤ m0 ^ 2 := by nlinarith only [hm0_ge2]
              rw [hbyL]; nlinarith only [hα0, hm0_sq]
            have hm1 := mul_le_mul_of_nonpos_left ht hdn
            rw [hbyL] at hm1 ⊢; linarith only [hnegH, hm1, hα0]
          · intro hv2
            have ht : (v.1 - (gadBx n r k + 600 * (n : ℝ))) /
                (xC3R n r - (gadBx n r k + 600 * (n : ℝ))) ≤ 1 :=
              (div_le_one hd2).mpr (by linarith only [hv2])
            have hdn : -(redH n : ℝ) - (-(redH n : ℝ) + (redAlpha n : ℝ) * m0 ^ 2) ≤ 0 := by
              have : 0 ≤ (redAlpha n : ℝ) * m0 ^ 2 := by positivity
              linarith only [this]
            have hm1 := mul_le_mul_of_nonpos_left ht hdn
            linarith only [hnegH, hm1]
        · constructor
          · intro hv1
            have ht : (v.1 - (gadBx n r k + 600 * (n : ℝ))) /
                (gadBx n r (n - 1) + 605 * (n : ℝ) - (gadBx n r k + 600 * (n : ℝ))) ≤ 1 :=
              (div_le_one hd1).mpr (by linarith only [hv1])
            have hdn : gadBy0 n (n - 1) - (-(redH n : ℝ) + (redAlpha n : ℝ) * m0 ^ 2) ≤ 0 := by
              have hm0_sq : 4 ≤ m0 ^ 2 := by nlinarith only [hm0_ge2]
              rw [hbyL]; nlinarith only [hα0, hm0_sq]
            have hm1 := mul_le_mul_of_nonpos_left ht hdn
            rw [hbyL] at hm1 ⊢; linarith only [hle1, hm1]
          · intro _
            have hdx_le : v.1 - (gadBx n r k + 600 * (n : ℝ)) ≤ (2000 * m0 - 1995) * (n : ℝ) := by
              linarith only [hvx1, hx1_xF]
            rw [hx2_xF]
            have hneg' : -(redH n : ℝ) - (-(redH n : ℝ) + (redAlpha n : ℝ) * m0 ^ 2) =
                -(redAlpha n : ℝ) * m0 ^ 2 := by ring
            rw [hneg']
            have hfrac : (v.1 - (gadBx n r k + 600 * (n : ℝ))) / ((2000 * m0 - 600) * (n : ℝ)) ≤
                (2000 * m0 - 1995) / (2000 * m0 - 600) := by
              rw [div_le_div_iff₀ (by nlinarith only [hm0_ge2, h1]) (by linarith only [hm0_ge2])]
              nlinarith only [hdx_le, hm0_ge2, h1]
            have hmul := mul_le_mul_of_nonneg_left hfrac
              (by nlinarith only [hα0, hm0_ge2] : 0 ≤ (redAlpha n : ℝ) * m0 ^ 2)
            have hpoly : 1 ≤ m0 ^ 2 * (1 - (2000 * m0 - 1995) / (2000 * m0 - 600)) := by
              have h1' : 1 - (2000 * m0 - 1995) / (2000 * m0 - 600) = 1395 / (2000 * m0 - 600) := by
                field_simp [(by linarith only [hm0_ge2] : 2000 * m0 - 600 ≠ 0)]; ring
              rw [h1', mul_div_assoc', le_div_iff₀ (by linarith only [hm0_ge2])]
              nlinarith only [hm0_ge2]
            have hmul2 := mul_le_mul_of_nonneg_left hpoly hα0.le
            have hsimp : (redAlpha n : ℝ) * m0 ^ 2 -
                (redAlpha n : ℝ) * m0 ^ 2 * ((2000 * m0 - 1995) / (2000 * m0 - 600)) =
                (redAlpha n : ℝ) *
                  (m0 ^ 2 * (1 - (2000 * m0 - 1995) / (2000 * m0 - 600))) := by ring
            linarith only [hle1, hmul, hmul2, hsimp]
        · -- `v.1 ≤ xC3 - 2000*n*m + η`, `v.2 ≤ -H + α*(m^2 + m/2)`
          have hdx_le : v.1 - (gadBx n r k + 600 * (n : ℝ)) ≤
              (2000 * (m0 - m) - 599) * (n : ℝ) := by
            nlinarith only [hleft.1, hxC3_bxk, hη1, h1]
          constructor <;> intro _
          · rw [hbyL, hx1_xF]
            have hneg' : -(redH n : ℝ) + (redAlpha n : ℝ) -
                (-(redH n : ℝ) + (redAlpha n : ℝ) * m0 ^ 2) = -(redAlpha n : ℝ) * (m0 ^ 2 - 1) := by
              ring
            rw [hneg']
            have hfrac : (v.1 - (gadBx n r k + 600 * (n : ℝ))) / ((2000 * m0 - 1995) * (n : ℝ)) ≤
                (2000 * (m0 - m) - 599) / (2000 * m0 - 1995) := by
              rw [div_le_div_iff₀ (by nlinarith only [hm0_ge2, h1]) (by linarith only [hm0_ge2])]
              nlinarith only [hdx_le, hm0_ge2, h1]
            have hmul := mul_le_mul_of_nonneg_left hfrac
              (mul_nonneg hα0.le (by nlinarith only [hm0_ge2]) :
                0 ≤ (redAlpha n : ℝ) * (m0 ^ 2 - 1))
            have hpoly := poly_B1 hm2 hmd
            have hmul2 := mul_le_mul_of_nonneg_left hpoly hα0.le
            have hsimp : (redAlpha n : ℝ) * m0 ^ 2 -
                (redAlpha n : ℝ) * (m0 ^ 2 - 1) * ((2000 * (m0 - m) - 599) / (2000 * m0 - 1995)) =
                (redAlpha n : ℝ) * (m0 ^ 2 -
                  (m0 ^ 2 - 1) * ((2000 * (m0 - m) - 599) / (2000 * m0 - 1995))) := by ring
            linarith only [hleft.2, hmul, hmul2, hsimp]
          · rw [hx2_xF]
            have hneg' : -(redH n : ℝ) - (-(redH n : ℝ) + (redAlpha n : ℝ) * m0 ^ 2) =
                -(redAlpha n : ℝ) * m0 ^ 2 := by ring
            rw [hneg']
            have hfrac : (v.1 - (gadBx n r k + 600 * (n : ℝ))) / ((2000 * m0 - 600) * (n : ℝ)) ≤
                (2000 * (m0 - m) - 599) / (2000 * m0 - 600) := by
              rw [div_le_div_iff₀ (by nlinarith only [hm0_ge2, h1]) (by linarith only [hm0_ge2])]
              nlinarith only [hdx_le, hm0_ge2, h1]
            have hmul := mul_le_mul_of_nonneg_left hfrac
              (by nlinarith only [hα0, hm0_ge2] : 0 ≤ (redAlpha n : ℝ) * m0 ^ 2)
            have hpoly := poly_B2 hm2 hmd
            have hmul2 := mul_le_mul_of_nonneg_left hpoly hα0.le
            have hsimp : (redAlpha n : ℝ) * m0 ^ 2 -
                (redAlpha n : ℝ) * m0 ^ 2 * ((2000 * (m0 - m) - 599) / (2000 * m0 - 600)) =
                (redAlpha n : ℝ) * (m0 ^ 2 -
                  m0 ^ 2 * ((2000 * (m0 - m) - 599) / (2000 * m0 - 600))) := by ring
            linarith only [hleft.2, hmul, hmul2, hsimp]
        · -- `v.1 ≤ xC3 - (2000*m - 605)*n`, `v.2 ≤ -H + α*m^2`
          have hdx_le : v.1 - (gadBx n r k + 600 * (n : ℝ)) ≤
              (2000 * (m0 - m) + 5) * (n : ℝ) := by linarith only [hright.1, hxC3_bxk]
          constructor <;> intro _
          · rw [hbyL, hx1_xF]
            have hneg' : -(redH n : ℝ) + (redAlpha n : ℝ) -
                (-(redH n : ℝ) + (redAlpha n : ℝ) * m0 ^ 2) = -(redAlpha n : ℝ) * (m0 ^ 2 - 1) := by
              ring
            rw [hneg']
            have hfrac : (v.1 - (gadBx n r k + 600 * (n : ℝ))) / ((2000 * m0 - 1995) * (n : ℝ)) ≤
                (2000 * (m0 - m) + 5) / (2000 * m0 - 1995) := by
              rw [div_le_div_iff₀ (by nlinarith only [hm0_ge2, h1]) (by linarith only [hm0_ge2])]
              nlinarith only [hdx_le, hm0_ge2, h1]
            have hmul := mul_le_mul_of_nonneg_left hfrac
              (mul_nonneg hα0.le (by nlinarith only [hm0_ge2]) :
                0 ≤ (redAlpha n : ℝ) * (m0 ^ 2 - 1))
            have hpoly := poly_B3 hm2 hmd
            have hmul2 := mul_le_mul_of_nonneg_left hpoly hα0.le
            have hsimp : (redAlpha n : ℝ) * m0 ^ 2 -
                (redAlpha n : ℝ) * (m0 ^ 2 - 1) * ((2000 * (m0 - m) + 5) / (2000 * m0 - 1995)) =
                (redAlpha n : ℝ) * (m0 ^ 2 -
                  (m0 ^ 2 - 1) * ((2000 * (m0 - m) + 5) / (2000 * m0 - 1995))) := by ring
            linarith only [hright.2, hmul, hmul2, hsimp]
          · rw [hx2_xF]
            have hneg' : -(redH n : ℝ) - (-(redH n : ℝ) + (redAlpha n : ℝ) * m0 ^ 2) =
                -(redAlpha n : ℝ) * m0 ^ 2 := by ring
            rw [hneg']
            have hfrac : (v.1 - (gadBx n r k + 600 * (n : ℝ))) / ((2000 * m0 - 600) * (n : ℝ)) ≤
                (2000 * (m0 - m) + 5) / (2000 * m0 - 600) := by
              rw [div_le_div_iff₀ (by nlinarith only [hm0_ge2, h1]) (by linarith only [hm0_ge2])]
              nlinarith only [hdx_le, hm0_ge2, h1]
            have hmul := mul_le_mul_of_nonneg_left hfrac
              (by nlinarith only [hα0, hm0_ge2] : 0 ≤ (redAlpha n : ℝ) * m0 ^ 2)
            have hpoly := poly_B4 hm2 hmd
            have hmul2 := mul_le_mul_of_nonneg_left hpoly hα0.le
            have hsimp : (redAlpha n : ℝ) * m0 ^ 2 -
                (redAlpha n : ℝ) * m0 ^ 2 * ((2000 * (m0 - m) + 5) / (2000 * m0 - 600)) =
                (redAlpha n : ℝ) * (m0 ^ 2 -
                  m0 ^ 2 * ((2000 * (m0 - m) + 5) / (2000 * m0 - 600))) := by ring
            linarith only [hright.2, hmul, hmul2, hsimp]
    · exact ⟨fun h ↦ by linarith only [h, hC3L, h1], fun h ↦ by linarith only [h]⟩

/-- Clause-tail coverage: the satisfying-literal guard `redGuardHigh n ψ σ r k` sees every Band-3
point `q` in `(xv14(n - 1), roundEndX n m r]`. -/
private theorem band3_cover_clause {n r k : ℕ} {ψ : CNF ℕ} (σ : ℕ → Bool)
    (hn : 1 ≤ n) (hm : 1 ≤ ψ.length) (hr : r < ψ.length) (hk : k + 1 < n)
    (hnoT_last : redLitInClause ψ r (redVarAt n r (n - 1)) true = false)
    (hnoF_last : redLitInClause ψ r (redVarAt n r (n - 1)) false = false)
    (hsat : (σ (redVarAt n r k) = true ∧ redLitInClause ψ r (redVarAt n r k) true = true) ∨
      (σ (redVarAt n r k) = false ∧ redLitInClause ψ r (redVarAt n r k) false = true))
    {q : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ (redChains n ψ hn hm).region)
    (hq_14 : gadBx n r (n - 1) + 605 * (n : ℝ) < q 0) (hq_hi : q 0 ≤ roundEndX n ψ.length r)
    (hy_lt : yLoc r (q 1) < yAncR n) :
    HalfSees (redChains n ψ hn hm).toSimplePolygon (redGuardHigh n ψ σ r k) q := by
  have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hH := redH_cast n
  have hη1 := redEta_le hn
  have hα0 := redAlpha_pos hn
  have hyA := yAncR_eq hn
  have hbxk := gadBx_eq (n := n) (r := r) (by omega : k < n)
  have hbxL := gadBx_eq (n := n) (r := r) (k := n - 1) (by omega)
  have hC3L := xC3R_eq_gadBx_last (r := r) hn
  have hbyk := gadBy0_bounds hn (by omega : k < n)
  have hdtk := gadDT_bounds (ψ := ψ) (r := r) hn (by omega : k < n)
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  set g := redGuardHigh n ψ σ r k
  have hg_reg := redGuardHigh_mem_region σ hn hm hr (by omega : k < n)
  have hg_x_lo : gadBx n r k ≤ g 0 := by
    simp only [g, redGuardHigh_eq, redGuard1_eq, redGuard2_eq]
    split_ifs <;> (simp only [mkPlane_zero]; linarith only [h1])
  have hg_x_hi : g 0 ≤ gadBx n r k + 600 * (n : ℝ) := by
    simp only [g, redGuardHigh_eq, redGuard1_eq, redGuard2_eq]
    split_ifs <;> (simp only [mkPlane_zero]; linarith only [h1])
  have hPr_g : (redPOf n r : ℝ) ≤ g 0 := by nlinarith only [hg_x_lo, hbxk, hk0, h1]
  have hsub1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn]; simp
  have hk2 : (k : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast hk
  set x1 := gadBx n r (n - 1) + 605 * (n : ℝ)
  set y1 := gadBy0 n (n - 1)
  set x2 := xC3R n r
  set y2 := -(redH n : ℝ)
  have hg_lt_x1 : g 0 < x1 := by nlinarith only [hg_x_hi, hbxk, hbxL, hsub1, hk2, h1]
  have hx1_lt_x2 : x1 < x2 := by linarith only [hC3L, h1]
  have hgq : g 0 < q 0 := hg_lt_x1.trans hq_14
  have hg_y_ge : y2 < yLoc r (g 1) := by
    simp only [g, redGuardHigh_eq, redGuard1_eq, redGuard2_eq]
    split_ifs <;>
      (simp only [mkPlane_one, yLoc_yLoc, gadYT_eq, gadYF_eq]; linarith only [hbyk.1, hdtk.1])
  have hg_y_lt_yAnc : yLoc r (g 1) < yAncR n := by
    simp only [g, redGuardHigh_eq, redGuard1_eq, redGuard2_eq]
    split_ifs
    · simp only [mkPlane_one, yLoc_yLoc]; exact gadYT_lt_yAncR hn (by omega)
    · simp only [mkPlane_one, yLoc_yLoc, gadYF_eq]; rw [hyA]; linarith only [hbyk.2]
  have hlistL := gadgetMain_map_eq n ψ r (n - 1); dsimp only at hlistL
  have hv14L_eq : gadYv14 n ψ r (n - 1) = y1 := by
    simp only [gadYv14_eq, gadYF_eq, y1]; simp [hnoF_last]
  have hx1_in : (x1, yLoc r y1) ∈ roundMainCh n ψ hn hm r := by
    have hm' : (x1, yLoc r y1) ∈ (gadgetMainQ n ψ r (n - 1)).map qToR := by
      rw [hlistL, hv14L_eq]; simp [x1]
    rw [List.mem_map] at hm'; rcases hm' with ⟨z, hz, hzeq⟩
    exact hzeq ▸ mem_roundMainCh_of_roundMain hn hm hr (mem_roundMain_of_gadgetMain (by omega) hz)
  have hx2_in : (x2, yLoc r y2) ∈ roundMainCh n ψ hn hm r := by
    refine mem_roundMainCh_of_roundMain hn hm hr ?_
    have h0 : clauseMainQ n r ∈ roundMainQ n ψ r := by simp [roundMainQ_eq]
    convert List.mem_map_of_mem h0 using 1; simp [clauseMainQ_eq, qToR_redPtQ, x2, y2, xC3R_val]
  have hno_12 : ∀ w ∈ roundMainCh n ψ hn hm r, ¬ (x1 < w.1 ∧ w.1 < x2) := by
    intro w hw ⟨hw1, hw2⟩
    have hE := roundEndX_ge_xC3R (n := n) (m := ψ.length) (r := r) hn
    have hw_gtP : (redPOf n r : ℝ) < w.1 := by
      have : (0 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith only [hw1, hbxL, this, h1]
    rcases mem_roundMain_in_gadget (mem_roundMain_of_roundMainCh hn hm hr hw hw_gtP
      (by linarith only [hw2, hE])) with ha | ⟨j, hj, hm'⟩ | rfl
    · have hb := (anchorMain_pairwise_and_bounds (r := r) hn).2 w ha
      have : (0 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith only [hw1, hbxL, hb.2.1, this, hη1, h1]
    · have hb := (gadgetMain_pairwise_and_bounds hn hj).2 w hm'
      have hbxj := gadBx_eq (n := n) (r := r) hj
      have : (j : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : j ≤ n - 1)
      nlinarith only [hw1, hb.2.1, hbxj, hbxL, this, h1]
    · linarith only [hw2]
  -- Lower bound on the ray slope `(yLoc r (q 1) - g.y) / (q 0 - g 0)` by `min s₁ s₂`
  set s1 := (y1 - yLoc r (g 1)) / (x1 - g 0)
  set s2 := (y2 - yLoc r (g 1)) / (x2 - g 0)
  have hq_ge_negH : y2 ≤ yLoc r (q 1) := by
    by_cases hq2 : q 0 ≤ x2
    · refine evalMain_ge hn hm hq hx1_in hx2_in hq_14.le hq2 fun w hw hw1 hw2 ↦ ?_
      have heq : w.1 = x1 ∨ w.1 = x2 := by
        by_contra hne; push Not at hne
        exact hno_12 w hw ⟨lt_of_le_of_ne hw1 (Ne.symm hne.1), lt_of_le_of_ne hw2 hne.2⟩
      have hev := evalPLField_mem (roundMainCh_sorted hn hm) hw
      rcases heq with h1' | h2'
      · have h := evalPLField_mem (roundMainCh_sorted hn hm) hx1_in
        rw [h1'] at hev; have hy : w.2 = yLoc r y1 := by linarith only [hev, h]
        rw [hy, yLoc_yLoc]; have := gadBy0_bounds hn (k := n - 1) (by omega); linarith only [this.1]
      · have h := evalPLField_mem (roundMainCh_sorted hn hm) hx2_in
        rw [h2'] at hev; have hy : w.2 = yLoc r y2 := by linarith only [hev, h]
        rw [hy, yLoc_yLoc]
    · push Not at hq2
      by_cases hr1 : r + 1 < ψ.length
      · have hq_P1 : q 0 ≤ (redPOf n (r + 1) : ℝ) := by simpa [roundEndX_eq, hr1] using hq_hi
        have hP1_in : ((redPOf n (r + 1) : ℝ), yLoc r (-30 * (n : ℝ))) ∈
            roundMainCh n ψ hn hm r := by
          have h0 : redPtQ (r + 1) (redPOf n (r + 1)) (30 * (n : ℚ)) ∈ roundOppQ n ψ (r + 1) := by
            simp [roundOppQ_eq, anchorOppQ_eq]
          have hq' : qToR (redPtQ (r + 1) (redPOf n (r + 1)) (30 * (n : ℚ))) ∈
              roundMainCh n ψ hn hm r := by
            simp only [roundMainCh_eq]; split_ifs with hpar
            · have hodd : (r + 1) % 2 ≠ 0 := by omega
              rw [redChains_floor]
              exact mem_redFloor_of_round hr1 (by simp [roundFloorQ_eq, hodd, h0])
            · have heven : (r + 1) % 2 = 0 := by omega
              rw [redChains_ceil]
              exact mem_redCeil_of_round hr1 (by simp [roundCeilQ_eq, heven, h0])
          convert hq' using 1
          simp only [qToR_redPtQ, yLoc_succ, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast]
          exact Prod.ext rfl (by simp only [yLoc_eq]; split_ifs <;> ring)
        refine evalMain_ge hn hm hq hx2_in hP1_in hq2.le hq_P1 fun w hw hw1 hw2 ↦ ?_
        have heq : w.1 = x2 ∨ w.1 = (redPOf n (r + 1) : ℝ) := by
          by_contra hne; push Not at hne
          have hgt : x2 < w.1 := lt_of_le_of_ne hw1 (Ne.symm hne.1)
          have hlt : w.1 < (redPOf n (r + 1) : ℝ) := lt_of_le_of_ne hw2 hne.2
          have hM := (roundMain_pairwise_and_bounds (ψ := ψ) (r := r) hn).2 w
            (mem_roundMain_of_roundMainCh hn hm hr hw
              (by have := xC3R_eq (n := n) (r := r) hn; nlinarith only [hgt, this, h1])
              (by simpa [roundEndX_eq, hr1] using hlt))
          linarith only [hgt, hM.2.1]
        have hev := evalPLField_mem (roundMainCh_sorted hn hm) hw
        rcases heq with h1' | h2'
        · have h := evalPLField_mem (roundMainCh_sorted hn hm) hx2_in
          rw [h1'] at hev; have hy : w.2 = yLoc r y2 := by linarith only [hev, h]
          rw [hy, yLoc_yLoc]
        · have h := evalPLField_mem (roundMainCh_sorted hn hm) hP1_in
          rw [h2'] at hev; have hy : w.2 = yLoc r (-30 * (n : ℝ)) := by linarith only [hev, h]
          rw [hy, yLoc_yLoc]; nlinarith only [hH, h1]
      · have hrlast : r = ψ.length - 1 := by omega
        have hq_R : q 0 ≤ x2 + 1000 := by simpa [roundEndX_eq, hr1] using hq_hi
        have hR_in : (x2 + 1000, yLoc r y2) ∈ roundMainCh n ψ hn hm r := by
          have hq' : qToR (redRightPtQ n ψ.length) ∈ roundMainCh n ψ hn hm r := by
            simp only [roundMainCh_eq]; split_ifs
            · rw [redChains_floor]; apply List.mem_map_of_mem; simp [redFloorQ_eq]
            · rw [redChains_ceil]; apply List.mem_map_of_mem; simp [redCeilQ_eq]
          convert hq' using 1
          simp only [redRightPtQ_eq, qToR_eq, x2, y2, xC3R_val, ← hrlast, yLoc_eq]
          split_ifs <;> simp
        refine evalMain_ge hn hm hq hx2_in hR_in hq2.le hq_R fun w hw hw1 hw2 ↦ ?_
        have heq : w.1 = x2 ∨ w.1 = x2 + 1000 := by
          by_contra hne; push Not at hne
          have hgt : x2 < w.1 := lt_of_le_of_ne hw1 (Ne.symm hne.1)
          have hlt : w.1 < x2 + 1000 := lt_of_le_of_ne hw2 hne.2
          have hM := (roundMain_pairwise_and_bounds (ψ := ψ) (r := r) hn).2 w
            (mem_roundMain_of_roundMainCh hn hm hr hw
              (by have := xC3R_eq (n := n) (r := r) hn; nlinarith only [hgt, this, h1])
              (by simpa [roundEndX_eq, hr1] using hlt))
          linarith only [hgt, hM.2.1]
        have hev := evalPLField_mem (roundMainCh_sorted hn hm) hw
        rcases heq with h1' | h2'
        · have h := evalPLField_mem (roundMainCh_sorted hn hm) hx2_in
          rw [h1'] at hev; have hy : w.2 = yLoc r y2 := by linarith only [hev, h]
          rw [hy, yLoc_yLoc]
        · have h := evalPLField_mem (roundMainCh_sorted hn hm) hR_in
          rw [h2'] at hev; have hy : w.2 = yLoc r y2 := by linarith only [hev, h]
          rw [hy, yLoc_yLoc]
  have hslope_ge : min s1 s2 ≤ (yLoc r (q 1) - yLoc r (g 1)) / (q 0 - g 0) := by
    by_cases hq2 : q 0 ≤ x2
    · have hline := evalMain_line hn hm hq hx1_in hx2_in hx1_lt_x2 hno_12 hq_14.le hq2
      simp only [yLoc_yLoc] at hline
      set t := (q 0 - x1) / (x2 - x1)
      have ht0 : 0 ≤ t := div_nonneg (sub_pos.mpr hq_14).le (sub_pos.mpr hx1_lt_x2).le
      have ht1 : t ≤ 1 := (div_le_one (sub_pos.mpr hx1_lt_x2)).mpr (by linarith only [hq2])
      have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
      have hqx : q 0 - g 0 = (1 - t) * (x1 - g 0) + t * (x2 - g 0) := by
        dsimp only [t]; field_simp [(sub_pos.mpr hx1_lt_x2).ne']; ring
      have hqy : (1 - t) * (y1 - yLoc r (g 1)) + t * (y2 - yLoc r (g 1)) ≤
          yLoc r (q 1) - yLoc r (g 1) := by
        have : (1 - t) * (y1 - yLoc r (g 1)) + t * (y2 - yLoc r (g 1)) =
            y1 + (y2 - y1) * t - yLoc r (g 1) := by ring
        linarith only [hline, this]
      rw [le_div_iff₀ (sub_pos.mpr hgq), hqx]
      have hm1 : min s1 s2 * (x1 - g 0) ≤ y1 - yLoc r (g 1) := by
        have := mul_le_mul_of_nonneg_right (min_le_left s1 s2) (sub_pos.mpr hg_lt_x1).le
        have hs : s1 * (x1 - g 0) = y1 - yLoc r (g 1) :=
          div_mul_cancel₀ _ (sub_pos.mpr hg_lt_x1).ne'
        linarith only [this, hs]
      have hm2 : min s1 s2 * (x2 - g 0) ≤ y2 - yLoc r (g 1) := by
        have := mul_le_mul_of_nonneg_right (min_le_right s1 s2)
          (sub_pos.mpr (hg_lt_x1.trans hx1_lt_x2)).le
        have hs : s2 * (x2 - g 0) = y2 - yLoc r (g 1) :=
          div_mul_cancel₀ _ (sub_pos.mpr (hg_lt_x1.trans hx1_lt_x2)).ne'
        linarith only [this, hs]
      have ha := mul_le_mul_of_nonneg_left hm1 h1t
      have hb := mul_le_mul_of_nonneg_left hm2 ht0
      linarith only [ha, hb, hqy]
    · push Not at hq2
      refine le_trans (min_le_right s1 s2) ?_
      have h1' : s2 ≤ (y2 - yLoc r (g 1)) / (q 0 - g 0) := by
        dsimp only [s2]
        rw [div_le_div_iff₀ (sub_pos.mpr (hg_lt_x1.trans hx1_lt_x2)) (sub_pos.mpr hgq)]
        have hneg_dy : y2 - yLoc r (g 1) ≤ 0 := by linarith only [hg_y_ge]
        have := mul_le_mul_of_nonpos_left (by linarith only [hq2] : x2 - g 0 ≤ q 0 - g 0) hneg_dy
        linarith only [this]
      have h2' : (y2 - yLoc r (g 1)) / (q 0 - g 0) ≤ (yLoc r (q 1) - yLoc r (g 1)) / (q 0 - g 0) :=
        div_le_div_of_nonneg_right (by linarith only [hq_ge_negH]) (sub_pos.mpr hgq).le
      exact h1'.trans h2'
  have hend := satGuard_clear_main_endpoints σ hn hk hnoT_last hsat; dsimp only at hend
  refine halfSees_of_round_loc hn hm hr hg_reg hq hPr_g hq_hi hgq ?_ ?_
  · intro v hv hgv hvq
    by_cases hv1 : v.1 < x1
    · have hmul := mul_le_mul_of_nonneg_right hslope_ge (sub_pos.mpr hgv).le
      have hsimp : (yLoc r (q 1) - yLoc r (g 1)) / (q 0 - g 0) * (v.1 - g 0) =
          (yLoc r (q 1) - yLoc r (g 1)) * ((v.1 - g 0) / (q 0 - g 0)) := by ring
      have hep := hend v hv hgv
      simp only [lineHeightLoc_eq]
      rcases le_total s1 s2 with hle | hle
      · rw [min_eq_left hle] at hmul
        have h1' : s1 * (v.1 - g 0) = (y1 - yLoc r (g 1)) * ((v.1 - g 0) / (x1 - g 0)) := by
          dsimp only [s1]; ring
        linarith only [hep.1 hv1, hmul, hsimp, h1']
      · rw [min_eq_right hle] at hmul
        have h2' : s2 * (v.1 - g 0) = (y2 - yLoc r (g 1)) * ((v.1 - g 0) / (x2 - g 0)) := by
          dsimp only [s2]; ring
        linarith only [hep.2 (hv1.trans hx1_lt_x2), hmul, hsimp, h2']
    · push Not at hv1
      by_cases hv_eq1 : v.1 = x1
      · have hmul := mul_le_mul_of_nonneg_right hslope_ge (sub_pos.mpr hgv).le
        have hsimp : (yLoc r (q 1) - yLoc r (g 1)) / (q 0 - g 0) * (v.1 - g 0) =
            (yLoc r (q 1) - yLoc r (g 1)) * ((v.1 - g 0) / (q 0 - g 0)) := by ring
        have hev1 := evalPLField_mem (roundMainCh_sorted hn hm)
          (mem_roundMainCh_of_roundMain hn hm hr hv)
        have hev2 := evalPLField_mem (roundMainCh_sorted hn hm) hx1_in
        rw [hv_eq1] at hev1
        have hvy : yLoc r v.2 = y1 := by
          have : v.2 = yLoc r y1 := by linarith only [hev1, hev2]
          rw [this, yLoc_yLoc]
        have hep2 := (hend v hv hgv).2 (hv_eq1 ▸ hx1_lt_x2)
        simp only [lineHeightLoc_eq]
        rcases le_total s1 s2 with hle | hle
        · rw [min_eq_left hle] at hmul
          have h1' : s1 * (v.1 - g 0) = y1 - yLoc r (g 1) := by
            rw [hv_eq1]; dsimp only [s1]; exact div_mul_cancel₀ _ (sub_pos.mpr hg_lt_x1).ne'
          linarith only [hvy, hmul, hsimp, h1']
        · rw [min_eq_right hle] at hmul
          have h2' : s2 * (v.1 - g 0) = (y2 - yLoc r (g 1)) * ((v.1 - g 0) / (x2 - g 0)) := by
            dsimp only [s2]; ring
          linarith only [hep2, hmul, hsimp, h2']
      · -- `x1 < v.1 < q 0`: must be `v = (x2, yLoc r y2)` (so `yLoc r v.2 = -H ≤ lineHeightLoc`)!
        have hv_gt1 : x1 < v.1 := lt_of_le_of_ne hv1 (Ne.symm hv_eq1)
        have hv_eq2 : v.1 = x2 := by
          have hM := (roundMain_pairwise_and_bounds (ψ := ψ) (r := r) hn).2 v hv
          by_contra hne
          exact hno_12 v (mem_roundMainCh_of_roundMain hn hm hr hv)
            ⟨hv_gt1, lt_of_le_of_ne hM.2.1 hne⟩
        have hev1 := evalPLField_mem (roundMainCh_sorted hn hm)
          (mem_roundMainCh_of_roundMain hn hm hr hv)
        have hev2 := evalPLField_mem (roundMainCh_sorted hn hm) hx2_in
        rw [hv_eq2] at hev1
        have hvy : yLoc r v.2 = y2 := by
          have : v.2 = yLoc r y2 := by linarith only [hev1, hev2]
          rw [this, yLoc_yLoc]
        have hlin := (lineHeightLoc_between hgv.le hvq.le hgq hg_y_ge.le hq_ge_negH
          (le_max_left _ _) (le_max_right _ _)).1
        linarith only [hvy, hlin]
  · intro u hu hgu huq
    have hO := (roundOpp_pairwise_and_bounds (ψ := ψ) (r := r) hn).2 u hu
    have hyA_le : yAncR n ≤ -17000 * (n : ℝ) ^ 2 := by nlinarith only [hyA, hH, h1]
    have hlin := (lineHeightLoc_between hgu.le huq.le hgq (min_le_left _ _) (min_le_right _ _)
      (hg_y_lt_yAnc.le.trans hyA_le) (hy_lt.le.trans hyA_le)).2
    linarith only [hlin, hO.2.2.1]

/-! ### Band-3 Dispatcher and Full Half-Guard Cover -/

/-- Complete Band-3 (`yLoc r (q 1) < yAncR n`) coverage of round `r`. -/
theorem satGuards_cover_band3 {n r : ℕ} {ψ : CNF ℕ} (σ : ℕ → Bool)
    (hn : 1 ≤ n) (hm : 1 ≤ ψ.length) (hr : r < ψ.length)
    (hdummyL : σ (redVarAt n r (n - 1)) = true)
    (hnoT_last : ∀ r' < ψ.length, redLitInClause ψ r' (redVarAt n r (n - 1)) true = false)
    (hnoF_last : redLitInClause ψ r (redVarAt n r (n - 1)) false = false)
    (hsat : ∃ k, k + 1 < n ∧
      ((σ (redVarAt n r k) = true ∧ redLitInClause ψ r (redVarAt n r k) true = true) ∨
       (σ (redVarAt n r k) = false ∧ redLitInClause ψ r (redVarAt n r k) false = true)))
    {q : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ (redChains n ψ hn hm).region)
    (hq_lo : (redPOf n r : ℝ) ≤ q 0) (hq_hi : q 0 ≤ roundEndX n ψ.length r)
    (hy_lt : yLoc r (q 1) < yAncR n) :
    ∃ g ∈ satGuards n ψ σ, HalfSees (redChains n ψ hn hm).toSimplePolygon g q := by
  by_cases hq_anc : q 0 ≤ gadBx n r 0
  · exact ⟨redGuardAnc n r, redGuardAnc_mem_satGuards σ hr,
      band3_cover_anc hn hm hr hq hq_lo hq_anc hq_hi hy_lt⟩
  push Not at hq_anc
  set S := Finset.filter (fun k ↦ gadBx n r k < q 0) (Finset.range n)
  have hSne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hq_anc⟩⟩
  set k := S.max' hSne
  have hk : k < n := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem S hSne)).1
  have hqk_lo : gadBx n r k < q 0 := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
  have hqk_hi : ∀ hkn : k + 1 < n, q 0 ≤ gadBx n r (k + 1) := fun hkn ↦ by
    by_contra hlt; push Not at hlt
    have := Finset.le_max' S (k + 1) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkn, hlt⟩)
    omega
  by_cases hq3a : q 0 ≤ gadBx n r k + 1
  · by_cases hsig : σ (redVarAt n r k) = true
    · have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      exact ⟨redGuard1 n ψ σ r k, redGuard1_mem_satGuards σ hr hk,
        band3_cover_g1_true σ hn hm hr hk hsig hq hqk_lo.le (by linarith only [hq3a, h1])
          hq_hi hy_lt⟩
    · have hsigF : σ (redVarAt n r k) = false := Bool.eq_false_iff.mpr hsig
      exact ⟨redGuardSrc n ψ σ r k, redGuardSrc_mem_satGuards σ hr hk,
        band3_cover_sub3a_false σ hn hm hr hk hsigF hq hqk_lo.le hq3a hq_hi hy_lt⟩
  push Not at hq3a
  by_cases hq3b : q 0 ≤ gadBx n r k + 600 * (n : ℝ) - 1
  · by_cases hsig : σ (redVarAt n r k) = true
    · exact ⟨redGuard1 n ψ σ r k, redGuard1_mem_satGuards σ hr hk,
        band3_cover_g1_true σ hn hm hr hk hsig hq hqk_lo.le hq3b hq_hi hy_lt⟩
    · have hsigF : σ (redVarAt n r k) = false := Bool.eq_false_iff.mpr hsig
      exact ⟨redGuard1 n ψ σ r k, redGuard1_mem_satGuards σ hr hk,
        band3_cover_g1_false σ hn hm hr hk hsigF hq hq3a (by linarith only [hq3b]) hq_hi hy_lt
          (fun h ↦ by linarith only [h, hq3b])⟩
  push Not at hq3b
  by_cases hq3c : q 0 ≤ gadBx n r k + 600 * (n : ℝ)
  · by_cases hsig : σ (redVarAt n r k) = true
    · exact ⟨redGuard2 n σ r k, redGuard2_mem_satGuards σ hr hk,
        band3_cover_sub3c_true σ hn hm hr hk hsig hq hq3b hq3c hq_hi⟩
    · have hsigF : σ (redVarAt n r k) = false := Bool.eq_false_iff.mpr hsig
      by_cases hyF : yLoc r (q 1) ≤ gadYF n k
      · exact ⟨redGuard1 n ψ σ r k, redGuard1_mem_satGuards σ hr hk,
          band3_cover_g1_false σ hn hm hr hk hsigF hq hq3a hq3c hq_hi hy_lt (fun _ ↦ hyF)⟩
      · push Not at hyF
        have hkn : k + 1 < n := by
          by_contra hge; have hkl : k = n - 1 := by omega
          rw [hkl] at hsig; exact hsig hdummyL
        exact ⟨redGuardSrc n ψ σ r (n - 1), redGuardSrc_mem_satGuards σ hr (by omega),
          band3_cover_sub3c_lastSrc σ hn hm hr hkn hdummyL hnoT_last hq hq3b hq3c hq_hi hyF hy_lt⟩
  push Not at hq3c
  by_cases hq3d : q 0 ≤ gadBx n r k + 605 * (n : ℝ)
  · by_cases hsig : σ (redVarAt n r k) = true
    · exact ⟨redGuardSrc n ψ σ r k, redGuardSrc_mem_satGuards σ hr hk,
        band3_cover_sub3d_true σ hn hm hr hk hsig hq hq3c hq3d hq_hi hy_lt⟩
    · have hsigF : σ (redVarAt n r k) = false := Bool.eq_false_iff.mpr hsig
      exact ⟨redGuard2 n σ r k, redGuard2_mem_satGuards σ hr hk,
        band3_cover_sub3d_false σ hn hm hr hk hsigF hq hq3c hq3d hq_hi⟩
  push Not at hq3d
  by_cases hkn : k + 1 < n
  · exact ⟨redGuardSrc n ψ σ r (n - 1), redGuardSrc_mem_satGuards σ hr (by omega),
      band3_cover_sub3e σ hn hm hr hkn hdummyL hnoT_last hq hq3d (hqk_hi hkn) hq_hi hy_lt⟩
  · have hkl : k = n - 1 := by omega
    rw [hkl] at hq3d
    rcases hsat with ⟨ks, hks, hsatk⟩
    exact ⟨redGuardHigh n ψ σ r ks, redGuardHigh_mem_satGuards σ hr (by omega),
      band3_cover_clause σ hn hm hr hks (hnoT_last r hr) hnoF_last hsatk hq hq3d hq_hi hy_lt⟩

/-- Full half-guard cover theorem: under a satisfying assignment `σ` with dummy boundary variables
`0` and `n - 1` set to `true` and absent from `ψ`, `satGuards n ψ σ` half-guards the entire
reduction polygon `(redChains n ψ hn hm).toSimplePolygon`. -/
theorem satGuards_isHalfGuardCover {n : ℕ} {ψ : CNF ℕ} (σ : ℕ → Bool)
    (hn : 2 ≤ n) (hm : 1 ≤ ψ.length)
    (hσ0 : σ 0 = true) (hσL : σ (n - 1) = true)
    (hno_dummy : ∀ r < ψ.length, ∀ b : Bool,
      redLitInClause ψ r 0 b = false ∧ redLitInClause ψ r (n - 1) b = false)
    (hvars : ∀ c ∈ ψ, ∀ l ∈ c, l.1 < n)
    (heval : ψ.eval σ = true) :
    IsHalfGuardCover (redChains n ψ (by omega) hm).toSimplePolygon (satGuards n ψ σ) := by
  have hn1 : 1 ≤ n := by omega
  have hreg := (redChains n ψ hn1 hm).polygonRegion_toSimplePolygon
  rw [isHalfGuardCover_iff]
  refine ⟨fun g hg ↦ hreg ▸ satGuards_subset_region σ hn1 hm g hg, fun q hq ↦ ?_⟩
  rw [hreg] at hq
  by_cases hq0 : q 0 ≤ 0
  · exact satGuards_cover_start σ hn1 hm hq hq0
  · push Not at hq0
    obtain ⟨r, hr, hPr_le, hPr_next⟩ := exists_round_of_nonneg (n := n) hm hq0.le
    have hq_hi : q 0 ≤ roundEndX n ψ.length r := by
      simp only [roundEndX_eq]; split_ifs with hr1
      · exact (hPr_next hr1).le
      · have hrlast : r = ψ.length - 1 := by omega
        have hgb := (redChains n ψ hn1 hm).mem_region_iff.mp hq
        rw [redChains_xR, ← hrlast] at hgb; exact hgb.2.1
    have hdummy_var : ∀ idx : ℕ, idx = 0 ∨ idx = n - 1 →
        redVarAt n r idx = 0 ∨ redVarAt n r idx = n - 1 := by
      intro idx hidx; simp only [redVarAt_eq]; split_ifs <;> omega
    have hdummy0 : σ (redVarAt n r 0) = true := by
      rcases hdummy_var 0 (Or.inl rfl) with h | h <;> simp [h, hσ0, hσL]
    have hdummyL : σ (redVarAt n r (n - 1)) = true := by
      rcases hdummy_var (n - 1) (Or.inr rfl) with h | h <;> simp [h, hσ0, hσL]
    have hnoT_last : ∀ r' < ψ.length, redLitInClause ψ r' (redVarAt n r (n - 1)) true = false := by
      intro r' hr'
      rcases hdummy_var (n - 1) (Or.inr rfl) with h | h <;> rw [h]
      · exact (hno_dummy r' hr' true).1
      · exact (hno_dummy r' hr' true).2
    have hnoF_last : redLitInClause ψ r (redVarAt n r (n - 1)) false = false := by
      rcases hdummy_var (n - 1) (Or.inr rfl) with h | h <;> rw [h]
      · exact (hno_dummy r hr false).1
      · exact (hno_dummy r hr false).2
    by_cases hy1 : yLoc r (q 1) < yAncR n
    · -- Find a satisfied literal in clause `r`, yielding `k` with `k + 1 < n`
      have hsat : ∃ k, k + 1 < n ∧
          ((σ (redVarAt n r k) = true ∧ redLitInClause ψ r (redVarAt n r k) true = true) ∨
           (σ (redVarAt n r k) = false ∧ redLitInClause ψ r (redVarAt n r k) false = true)) := by
        have hcl_eval : ψ[r].eval σ = true := by
          have hall := List.all_eq_true.mp (by simpa [CNF.eval] using heval)
          exact hall ψ[r] (List.getElem_mem hr)
        have hex := (Clause.eval_eq_true_iff σ ψ[r]).mp hcl_eval
        rcases hex with ⟨l, hl_mem, hl_eval⟩
        have hlv : l.1 < n := hvars ψ[r] (List.getElem_mem hr) l hl_mem
        set k := if r % 2 = 0 then n - 1 - l.1 else l.1
        have hk_lt : k < n := by dsimp only [k]; split_ifs <;> omega
        have hvk : redVarAt n r k = l.1 := by simp only [k, redVarAt_eq]; split_ifs <;> omega
        have hlit_in : redLitInClause ψ r l.1 l.2 = true := by
          simp only [redLitInClause_eq]
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr]
          simp only [Option.getD_some, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
          exact ⟨l, hl_mem, rfl, rfl⟩
        have hnot_last : k ≠ n - 1 := by
          intro hkl; rw [hkl] at hvk
          have hno := hno_dummy r hr l.2
          rcases hdummy_var (n - 1) (Or.inr rfl) with h0 | hL
          · rw [hvk] at h0; rw [h0] at hlit_in; simp [hno.1] at hlit_in
          · rw [hvk] at hL; rw [hL] at hlit_in; simp [hno.2] at hlit_in
        refine ⟨k, by omega, ?_⟩
        rw [hvk]
        cases hp : l.2
        · right; rw [hp] at hl_eval hlit_in; exact ⟨hl_eval, hlit_in⟩
        · left; rw [hp] at hl_eval hlit_in; exact ⟨hl_eval, hlit_in⟩
      exact satGuards_cover_band3 σ hn1 hm hr hdummyL hnoT_last hnoF_last hsat hq hPr_le hq_hi hy1
    · push Not at hy1
      by_cases hy2 : yLoc r (q 1) ≤ -17000 * (n : ℝ) ^ 2
      · exact satGuards_cover_band1 σ hn1 hm hr hq hPr_le hq_hi hy1 hy2
      · push Not at hy2
        exact satGuards_cover_band2 σ hn1 hm hr hdummy0 hq hPr_le hq_hi hy2

/-! ### Completeness of `reduceThreeSAT` (YES Direction of Theorem 5) -/

/-- **YES direction of Theorem 5**: every satisfiable 3-CNF formula `φ ∈ Cslib.Complexity.ThreeSAT`
maps under `reduceThreeSAT` into `MonotoneHalfGuardProblem`. -/
theorem reduceThreeSAT_completeness {φ : CNF ℕ} (hφ : φ ∈ Cslib.Complexity.ThreeSAT) :
    reduceThreeSAT φ ∈ MonotoneHalfGuardProblem := by
  rcases hφ with ⟨hw3, hsat⟩
  have hall3 : (φ.all fun c ↦ decide (c.length ≤ 3)) = true := by
    rw [List.all_eq_true]; intro c hc; exact decide_eq_true (hw3 c hc)
  have hno_empty : φ.any List.isEmpty = false := by
    by_contra hne
    have htrue : φ.any List.isEmpty = true := Bool.eq_true_of_not_eq_false hne
    rcases List.any_eq_true.mp htrue with ⟨c, hc, hemp⟩
    have hc_nil : c = [] := List.isEmpty_iff.mp hemp
    rcases hsat with ⟨σ, hσ⟩
    have hcl := List.all_eq_true.mp (by simpa [CNF.eval] using hσ) c hc
    subst hc_nil; simp [Clause.eval] at hcl
  simp only [reduceThreeSAT_eq]
  simp only [hall3, Bool.not_true, hno_empty, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  by_cases hemp : φ.isEmpty = true
  · simp only [hemp, ↓reduceIte]; exact yesInstanceQ_mem
  · simp only [hemp]
    have hm_pos : 1 ≤ φ.length := by
      cases φ with
      | nil => simp at hemp
      | cons _ _ => simp
    set ψ := (CNF.compact φ).relabel (· + 1)
    set n := (CNF.vars φ).length + 2
    have hn2 : 2 ≤ n := by omega
    have hm : 1 ≤ ψ.length := by
      have : ψ.length = φ.length := by simp [ψ, CNF.relabel, CNF.length_compact]
      omega
    obtain ⟨σ0, hσ0⟩ := (CNF.satisfiable_compact φ).mpr hsat
    let σ : ℕ → Bool := fun v ↦ if v = 0 ∨ v = n - 1 then true else σ0 (v - 1)
    have hσ_0 : σ 0 = true := by simp [σ]
    have hσ_L : σ (n - 1) = true := by simp [σ]
    have hvars_range : ∀ c ∈ ψ, ∀ l ∈ c, 1 ≤ l.1 ∧ l.1 ≤ n - 2 := by
      intro c hc l hl
      dsimp only [ψ, CNF.relabel] at hc
      rcases List.mem_map.mp hc with ⟨c0, hc0, rfl⟩
      dsimp only [Clause.relabel] at hl
      rcases List.mem_map.mp hl with ⟨l0, hl0, rfl⟩
      have hv_in : l0.1 ∈ (CNF.compact φ).vars := by
        simp only [CNF.vars, List.mem_map, List.mem_flatten]
        exact ⟨l0, ⟨c0, hc0, hl0⟩, rfl⟩
      have hlt := CNF.mem_vars_compact_lt φ hv_in
      simp only [Prod.map_fst]; omega
    have hno_dummy : ∀ r < ψ.length, ∀ b : Bool,
        redLitInClause ψ r 0 b = false ∧ redLitInClause ψ r (n - 1) b = false := by
      intro r hr b
      have haux : ∀ w : ℕ, (w = 0 ∨ w = n - 1) → redLitInClause ψ r w b = false := by
        intro w hw
        simp only [redLitInClause_eq]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr]
        simp only [Option.getD_some, List.any_eq_false, Bool.and_eq_true, beq_iff_eq, not_and]
        intro l hl heq _
        have hbd := hvars_range ψ[r] (List.getElem_mem hr) l hl
        omega
      exact ⟨haux 0 (Or.inl rfl), haux (n - 1) (Or.inr rfl)⟩
    have heval : ψ.eval σ = true := by
      dsimp only [ψ]; rw [CNF.eval_relabel]
      have hcongr : (CNF.compact φ).eval (σ ∘ (· + 1)) = (CNF.compact φ).eval σ0 := by
        refine CNF.eval_congr fun v hv ↦ ?_
        have hlt := CNF.mem_vars_compact_lt φ hv
        have hneL : v + 1 ≠ n - 1 := by omega
        simp [Function.comp, σ, hneL]
      rw [hcongr]; exact hσ0
    have hcover := satGuards_isHalfGuardCover σ hn2 hm hσ_0 hσ_L hno_dummy
      (fun c hc l hl ↦ by have := hvars_range c hc l hl; omega) heval
    exact (mem_monotoneHalfGuardProblem_of_chains
      (redChains_vertList n ψ (by omega) hm)).mpr
      ⟨satGuards n ψ σ, satGuards_card_le n ψ σ, hcover⟩

end Papers.arxiv_2204_13143
