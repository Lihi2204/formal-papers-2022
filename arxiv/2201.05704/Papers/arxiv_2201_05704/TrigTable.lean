module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ethan Patrick White, "Erd\H{o}s' minimum
   overlap problem", arXiv:2201.05704 (v1), https://arxiv.org/abs/2201.05704. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Verified Trigonometric Taylor Bounds and 65-Entry Interval Table

This module constructs and certifies a 65-entry rational interval table for `cos(n π / 256)` and
`sin(n π / 256)` on `[0, π / 4]` (`≤ 4 * 10^{-7}` width) under standard Lean axioms, and extends
it to all integer multiples `r π / 256` via octant symmetry (`cosLB`, `cosUB`, `sinLB`, `sinUB`).

## Main declarations

* `Papers.arxiv_2201_05704.sinPoly7`, `Papers.arxiv_2201_05704.cosPoly8`,
  `Papers.arxiv_2201_05704.sinPoly9`, `Papers.arxiv_2201_05704.cosPoly10`: alternating Taylor
  polynomial bounds on `[0, ∞)`.
* `Papers.arxiv_2201_05704.cosLB`, `Papers.arxiv_2201_05704.cosUB`,
  `Papers.arxiv_2201_05704.sinLB`, `Papers.arxiv_2201_05704.sinUB`: kernel-reducible
  `10^{-7}`-scale integer bounds for `cos(r π / 256)` and `sin(r π / 256)`.
* `Papers.arxiv_2201_05704.trigRed_real_bounds`: unconditional correctness theorem.
-/

namespace Papers.arxiv_2201_05704

section TaylorBounds

public section

private lemma nonneg_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (hf0 : f 0 = 0) (hc : ContinuousOn f (Set.Icc 0 b))
    (hd : ∀ x ∈ Set.Ioo 0 b, HasDerivAt f (f' x) x)
    (hnn : ∀ x ∈ Set.Ioo 0 b, 0 ≤ f' x) : 0 ≤ f b := by
  rcases eq_or_lt_of_le hb with rfl | hlt
  · exact hf0.symm.le
  · obtain ⟨c, hcI, hfc⟩ := exists_hasDerivAt_eq_slope f f' hlt hc hd
    have h0 : 0 ≤ (f b - f 0) / (b - 0) := hfc ▸ hnn c hcI
    rw [hf0, sub_zero, sub_zero, div_nonneg_iff] at h0
    rcases h0 with ⟨hfb, _⟩ | ⟨_, hneg⟩
    · exact hfb
    · linarith

private lemma cos_le_one_sub_zero (x : ℝ) : 0 ≤ 1 - Real.cos x := by linarith [Real.cos_le_one x]

private lemma sin_le_id_of_nonneg {x : ℝ} (hx : 0 ≤ x) : Real.sin x ≤ x := by
  have h := nonneg_of_hasDerivAt_nonneg (f := fun t ↦ t - Real.sin t)
    (f' := fun t ↦ 1 - Real.cos t) hx (by simp) (by fun_prop)
    (fun t _ ↦ (hasDerivAt_id t).sub (Real.hasDerivAt_sin t))
    (fun t _ ↦ cos_le_one_sub_zero t)
  linarith

private lemma one_sub_sq_div_two_le_cos {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 ≤ Real.cos x := by
  have h := nonneg_of_hasDerivAt_nonneg (f := fun t ↦ Real.cos t - (1 - t ^ 2 / 2))
    (f' := fun t ↦ t - Real.sin t) hx (by simp) (by fun_prop)
    (fun t _ ↦ by
      have hd := (Real.hasDerivAt_cos t).sub
        ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2))
      convert hd using 1; simp; ring)
    (fun t ht ↦ by linarith [sin_le_id_of_nonneg ht.1.le])
  linarith

private lemma sub_cube_div_six_le_sin {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 6 ≤ Real.sin x := by
  have h := nonneg_of_hasDerivAt_nonneg (f := fun t ↦ Real.sin t - (t - t ^ 3 / 6))
    (f' := fun t ↦ Real.cos t - (1 - t ^ 2 / 2)) hx (by simp) (by fun_prop)
    (fun t _ ↦ by
      have hd := (Real.hasDerivAt_sin t).sub
        ((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6))
      convert hd using 1
      · ext s; simp
      · simp; ring)
    (fun t ht ↦ by linarith [one_sub_sq_div_two_le_cos ht.1.le])
  linarith

private lemma cos_le_poly4 {x : ℝ} (hx : 0 ≤ x) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have h := nonneg_of_hasDerivAt_nonneg
    (f := fun t ↦ (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t)
    (f' := fun t ↦ Real.sin t - (t - t ^ 3 / 6)) hx (by simp) (by fun_prop)
    (fun t _ ↦ by
      have hd := (((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
        ((hasDerivAt_pow 4 t).div_const 24)).sub (Real.hasDerivAt_cos t)
      convert hd using 1; simp; ring)
    (fun t ht ↦ by linarith [sub_cube_div_six_le_sin ht.1.le])
  linarith

private lemma sin_le_poly5 {x : ℝ} (hx : 0 ≤ x) :
    Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  have h := nonneg_of_hasDerivAt_nonneg
    (f := fun t ↦ (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t)
    (f' := fun t ↦ (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t) hx (by simp) (by fun_prop)
    (fun t _ ↦ by
      have hd := (((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
        ((hasDerivAt_pow 5 t).div_const 120)).sub (Real.hasDerivAt_sin t)
      convert hd using 1
      · ext s; simp
      · simp; ring)
    (fun t ht ↦ by linarith [cos_le_poly4 ht.1.le])
  linarith

private lemma poly6_le_cos {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ Real.cos x := by
  have h := nonneg_of_hasDerivAt_nonneg
    (f := fun t ↦ Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720))
    (f' := fun t ↦ (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t) hx (by simp) (by fun_prop)
    (fun t _ ↦ by
      have hd := (Real.hasDerivAt_cos t).sub
        ((((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
          ((hasDerivAt_pow 4 t).div_const 24)).sub ((hasDerivAt_pow 6 t).div_const 720))
      convert hd using 1; simp; ring)
    (fun t ht ↦ by linarith [sin_le_poly5 ht.1.le])
  linarith

/-- Degree-7 Taylor polynomial lower bound for `sin x` on `0 ≤ x`. -/
noncomputable def sinPoly7 (x : ℝ) : ℝ := x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040

/-- Degree-8 Taylor polynomial upper bound for `cos x` on `0 ≤ x`. -/
noncomputable def cosPoly8 (x : ℝ) : ℝ :=
  1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320

/-- Degree-9 Taylor polynomial upper bound for `sin x` on `0 ≤ x`. -/
noncomputable def sinPoly9 (x : ℝ) : ℝ := sinPoly7 x + x ^ 9 / 362880

/-- Degree-10 Taylor polynomial lower bound for `cos x` on `0 ≤ x`. -/
noncomputable def cosPoly10 (x : ℝ) : ℝ := cosPoly8 x - x ^ 10 / 3628800

theorem sinPoly7_le_sin {x : ℝ} (hx : 0 ≤ x) : sinPoly7 x ≤ Real.sin x := by
  have h := nonneg_of_hasDerivAt_nonneg
    (f := fun t ↦ Real.sin t - sinPoly7 t)
    (f' := fun t ↦ Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720))
    hx (by simp [sinPoly7]) (by unfold sinPoly7; fun_prop)
    (fun t _ ↦ by
      unfold sinPoly7
      have hd := (Real.hasDerivAt_sin t).sub
        ((((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
          ((hasDerivAt_pow 5 t).div_const 120)).sub ((hasDerivAt_pow 7 t).div_const 5040))
      convert hd using 1
      · ext s; simp
      · simp; ring)
    (fun t ht ↦ by linarith [poly6_le_cos ht.1.le])
  linarith

theorem cos_le_cosPoly8 {x : ℝ} (hx : 0 ≤ x) : Real.cos x ≤ cosPoly8 x := by
  have h := nonneg_of_hasDerivAt_nonneg
    (f := fun t ↦ cosPoly8 t - Real.cos t)
    (f' := fun t ↦ Real.sin t - sinPoly7 t)
    hx (by simp [cosPoly8]) (by unfold cosPoly8; fun_prop)
    (fun t _ ↦ by
      unfold cosPoly8 sinPoly7
      have hd := (((((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
        ((hasDerivAt_pow 4 t).div_const 24)).sub ((hasDerivAt_pow 6 t).div_const 720)).add
          ((hasDerivAt_pow 8 t).div_const 40320)).sub (Real.hasDerivAt_cos t)
      convert hd using 1; simp; ring)
    (fun t ht ↦ by linarith [sinPoly7_le_sin ht.1.le])
  linarith

theorem sin_le_sinPoly9 {x : ℝ} (hx : 0 ≤ x) : Real.sin x ≤ sinPoly9 x := by
  have h := nonneg_of_hasDerivAt_nonneg
    (f := fun t ↦ sinPoly9 t - Real.sin t)
    (f' := fun t ↦ cosPoly8 t - Real.cos t)
    hx (by simp [sinPoly9, sinPoly7]) (by unfold sinPoly9 sinPoly7; fun_prop)
    (fun t _ ↦ by
      unfold sinPoly9 sinPoly7 cosPoly8
      have hd := (((((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
        ((hasDerivAt_pow 5 t).div_const 120)).sub ((hasDerivAt_pow 7 t).div_const 5040)).add
          ((hasDerivAt_pow 9 t).div_const 362880)).sub (Real.hasDerivAt_sin t)
      convert hd using 1
      · ext s; simp
      · simp; ring)
    (fun t ht ↦ by linarith [cos_le_cosPoly8 ht.1.le])
  linarith

theorem cosPoly10_le_cos {x : ℝ} (hx : 0 ≤ x) : cosPoly10 x ≤ Real.cos x := by
  have h := nonneg_of_hasDerivAt_nonneg
    (f := fun t ↦ Real.cos t - cosPoly10 t)
    (f' := fun t ↦ sinPoly9 t - Real.sin t)
    hx (by simp [cosPoly10, cosPoly8]) (by unfold cosPoly10 cosPoly8; fun_prop)
    (fun t _ ↦ by
      unfold cosPoly10 cosPoly8 sinPoly9 sinPoly7
      have hd := (Real.hasDerivAt_cos t).sub
        ((((((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
          ((hasDerivAt_pow 4 t).div_const 24)).sub ((hasDerivAt_pow 6 t).div_const 720)).add
            ((hasDerivAt_pow 8 t).div_const 40320)).sub
              ((hasDerivAt_pow 10 t).div_const 3628800))
      convert hd using 1; simp; ring)
    (fun t ht ↦ by linarith [sin_le_sinPoly9 ht.1.le])
  linarith

end

end TaylorBounds

/-! ### Verified 65-entry rational trig table and octant reduction (`r * π / 256`) -/

section TrigTable

@[expose] public section

/-- Balanced 8-way table lookup helper for trigonometric interval tables. -/
def pick8 (r : ℕ) (a0 a1 a2 a3 a4 a5 a6 a7 : ℤ) : ℤ :=
  if r < 4 then (if r < 2 then (if r = 0 then a0 else a1) else (if r = 2 then a2 else a3))
  else (if r < 6 then (if r = 4 then a4 else a5) else (if r = 6 then a6 else a7))

/-- Lower bound (`10^{-7}` units) for `cos (k * π / 256)`, `0 ≤ k ≤ 64`. -/
def cosLo65 (k : ℕ) : ℤ :=
  if k = 64 then 7071067 else
  let q := k / 8; let r := k % 8
  if q < 4 then
    if q < 2 then if q = 0 then pick8 r 10000000 9999247 9996988 9993223
        9987954 9981181 9972904 9963126
      else pick8 r 9951847 9939069 9924795 9909026
        9891765 9873014 9852776 9831054
    else if q = 2 then pick8 r 9807852 9783173 9757021 9729399
        9700312 9669764 9637760 9604305
      else pick8 r 9569403 9533060 9495281 9456073
        9415440 9373390 9329927 9285060
  else
    if q < 6 then if q = 4 then pick8 r 9238795 9191138 9142097 9091679
        9039892 8986744 8932243 8876396
      else pick8 r 8819212 8760700 8700869 8639728
        8577286 8513551 8448535 8382247
    else if q = 6 then pick8 r 8314696 8245893 8175848 8104571
        8032075 7958369 7883464 7807372
      else pick8 r 7730104 7651672 7572088 7491363
        7409511 7326542 7242470 7157308

/-- Upper bound (`10^{-7}` units) for `cos (k * π / 256)`, `0 ≤ k ≤ 64`. -/
def cosHi65 (k : ℕ) : ℤ :=
  if k = 64 then 7071069 else
  let q := k / 8; let r := k % 8
  if q < 4 then
    if q < 2 then if q = 0 then pick8 r 10000000 9999248 9996989 9993224
        9987955 9981182 9972905 9963127
      else pick8 r 9951848 9939070 9924796 9909027
        9891766 9873015 9852777 9831055
    else if q = 2 then pick8 r 9807853 9783174 9757022 9729400
        9700313 9669765 9637761 9604306
      else pick8 r 9569404 9533061 9495282 9456074
        9415441 9373391 9329928 9285061
  else
    if q < 6 then if q = 4 then pick8 r 9238796 9191139 9142098 9091680
        9039893 8986745 8932244 8876397
      else pick8 r 8819213 8760701 8700870 8639729
        8577287 8513552 8448536 8382248
    else if q = 6 then pick8 r 8314697 8245894 8175849 8104573
        8032076 7958370 7883465 7807373
      else pick8 r 7730105 7651673 7572089 7491365
        7409512 7326543 7242472 7157309

/-- Lower bound (`10^{-7}` units) for `sin (k * π / 256)`, `0 ≤ k ≤ 64`. -/
def sinLo65 (k : ℕ) : ℤ :=
  if k = 64 then 7071064 else
  let q := k / 8; let r := k % 8
  if q < 4 then
    if q < 2 then if q = 0 then pick8 r 0 122715 245412 368072
        490676 613207 735645 857973
      else pick8 r 980171 1102222 1224106 1345807
        1467304 1588581 1709618 1830398
    else if q = 2 then pick8 r 1950903 2071113 2191012 2310581
        2429801 2548656 2667127 2785196
      else pick8 r 2902846 3020059 3136817 3253102
        3368898 3484186 3598950 3713171
  else
    if q < 6 then if q = 4 then pick8 r 3826834 3939920 4052413 4164295
        4275550 4386162 4496113 4605387
      else pick8 r 4713967 4821837 4928981 5035383
        5141027 5245896 5349976 5453249
    else if q = 6 then pick8 r 5555702 5657317 5758081 5857978
        5956992 6055109 6152315 6248594
      else pick8 r 6343931 6438314 6531727 6624156
        6715587 6806007 6895403 6983759

/-- Upper bound (`10^{-7}` units) for `sin (k * π / 256)`, `0 ≤ k ≤ 64`. -/
def sinHi65 (k : ℕ) : ℤ :=
  if k = 64 then 7071068 else
  let q := k / 8; let r := k % 8
  if q < 4 then
    if q < 2 then if q = 0 then pick8 r 0 122716 245413 368073
        490677 613208 735646 857974
      else pick8 r 980172 1102223 1224107 1345808
        1467305 1588582 1709619 1830399
    else if q = 2 then pick8 r 1950904 2071114 2191013 2310582
        2429802 2548657 2667128 2785197
      else pick8 r 2902847 3020060 3136818 3253103
        3368899 3484187 3598951 3713172
  else
    if q < 6 then if q = 4 then pick8 r 3826835 3939921 4052414 4164296
        4275551 4386163 4496114 4605388
      else pick8 r 4713968 4821838 4928982 5035384
        5141028 5245897 5349977 5453250
    else if q = 6 then pick8 r 5555703 5657319 5758082 5857979
        5956994 6055111 6152316 6248595
      else pick8 r 6343933 6438316 6531729 6624158
        6715590 6806010 6895406 6983763

/-- Verified `10^{-7}`-scale lower bound for `cos (r * π / 256)`. -/
def cosLB (r : ℕ) : ℤ :=
  let k := r % 512
  if k ≤ 256 then
    if k ≤ 128 then (if k ≤ 64 then cosLo65 k else sinLo65 (128 - k))
    else let k2 := 256 - k; -(if k2 ≤ 64 then cosHi65 k2 else sinHi65 (128 - k2))
  else let k1 := 512 - k
    if k1 ≤ 128 then (if k1 ≤ 64 then cosLo65 k1 else sinLo65 (128 - k1))
    else let k2 := 256 - k1; -(if k2 ≤ 64 then cosHi65 k2 else sinHi65 (128 - k2))

/-- Verified `10^{-7}`-scale upper bound for `cos (r * π / 256)`. -/
def cosUB (r : ℕ) : ℤ :=
  let k := r % 512
  if k ≤ 256 then
    if k ≤ 128 then (if k ≤ 64 then cosHi65 k else sinHi65 (128 - k))
    else let k2 := 256 - k; -(if k2 ≤ 64 then cosLo65 k2 else sinLo65 (128 - k2))
  else let k1 := 512 - k
    if k1 ≤ 128 then (if k1 ≤ 64 then cosHi65 k1 else sinHi65 (128 - k1))
    else let k2 := 256 - k1; -(if k2 ≤ 64 then cosLo65 k2 else sinLo65 (128 - k2))

/-- Verified `10^{-7}`-scale lower bound for `sin (r * π / 256)`. -/
def sinLB (r : ℕ) : ℤ :=
  let k := r % 512
  if k ≤ 256 then
    if k ≤ 128 then (if k ≤ 64 then sinLo65 k else cosLo65 (128 - k))
    else let k2 := 256 - k; (if k2 ≤ 64 then sinLo65 k2 else cosLo65 (128 - k2))
  else let k1 := 512 - k
    if k1 ≤ 128 then -(if k1 ≤ 64 then sinHi65 k1 else cosHi65 (128 - k1))
    else let k2 := 256 - k1; -(if k2 ≤ 64 then sinHi65 k2 else cosHi65 (128 - k2))

/-- Verified `10^{-7}`-scale upper bound for `sin (r * π / 256)`. -/
def sinUB (r : ℕ) : ℤ :=
  let k := r % 512
  if k ≤ 256 then
    if k ≤ 128 then (if k ≤ 64 then sinHi65 k else cosHi65 (128 - k))
    else let k2 := 256 - k; (if k2 ≤ 64 then sinHi65 k2 else cosHi65 (128 - k2))
  else let k1 := 512 - k
    if k1 ≤ 128 then -(if k1 ≤ 64 then sinLo65 k1 else cosLo65 (128 - k1))
    else let k2 := 256 - k1; -(if k2 ≤ 64 then sinLo65 k2 else cosLo65 (128 - k2))

end

public section

private def piLoZ : ℤ := 314159265
private def piHiZ : ℤ := 314159266
private def trigDenZ : ℤ := 25600000000

private def cosPoly8Num (X : ℤ) : ℤ :=
  let D2 := trigDenZ * trigDenZ
  let D4 := D2 * D2
  let D6 := D4 * D2
  let D8 := D4 * D4
  let X2 := X * X
  let X4 := X2 * X2
  let X6 := X4 * X2
  let X8 := X4 * X4
  40320 * D8 - 20160 * D6 * X2 + 1680 * D4 * X4 - 56 * D2 * X6 + X8

private def cosPoly10Num (X : ℤ) : ℤ :=
  let D2 := trigDenZ * trigDenZ
  90 * D2 * cosPoly8Num X - X ^ 10

private def sinPoly7Num (X : ℤ) : ℤ :=
  let D2 := trigDenZ * trigDenZ
  let D4 := D2 * D2
  let D6 := D4 * D2
  let X2 := X * X
  let X3 := X2 * X
  let X5 := X3 * X2
  let X7 := X5 * X2
  5040 * D6 * X - 840 * D4 * X3 + 42 * D2 * X5 - X7

private def sinPoly9Num (X : ℤ) : ℤ :=
  let D2 := trigDenZ * trigDenZ
  72 * D2 * sinPoly7Num X + X ^ 9

private lemma cosPoly8Num_div (X : ℤ) :
    (cosPoly8Num X : ℝ) / (40320 * (trigDenZ : ℝ) ^ 8) =
      cosPoly8 ((X : ℝ) / (trigDenZ : ℝ)) := by
  unfold cosPoly8Num cosPoly8
  have hD : (trigDenZ : ℝ) ≠ 0 := by norm_num [trigDenZ]
  push_cast
  field_simp [hD]
  ring

private lemma cosPoly10Num_div (X : ℤ) :
    (cosPoly10Num X : ℝ) / (3628800 * (trigDenZ : ℝ) ^ 10) =
      cosPoly10 ((X : ℝ) / (trigDenZ : ℝ)) := by
  unfold cosPoly10Num cosPoly10
  have hD : (trigDenZ : ℝ) ≠ 0 := by norm_num [trigDenZ]
  have h8 := cosPoly8Num_div X
  push_cast
  rw [show (cosPoly8Num X : ℝ) = cosPoly8 ((X : ℝ) / (trigDenZ : ℝ)) *
      (40320 * (trigDenZ : ℝ) ^ 8) by
    rw [← h8]; field_simp [hD]]
  unfold cosPoly8
  field_simp [hD]
  ring

private lemma sinPoly7Num_div (X : ℤ) :
    (sinPoly7Num X : ℝ) / (5040 * (trigDenZ : ℝ) ^ 7) =
      sinPoly7 ((X : ℝ) / (trigDenZ : ℝ)) := by
  unfold sinPoly7Num sinPoly7
  have hD : (trigDenZ : ℝ) ≠ 0 := by norm_num [trigDenZ]
  push_cast
  field_simp [hD]
  ring

private lemma sinPoly9Num_div (X : ℤ) :
    (sinPoly9Num X : ℝ) / (362880 * (trigDenZ : ℝ) ^ 9) =
      sinPoly9 ((X : ℝ) / (trigDenZ : ℝ)) := by
  unfold sinPoly9Num sinPoly9
  have hD : (trigDenZ : ℝ) ≠ 0 := by norm_num [trigDenZ]
  have h7 := sinPoly7Num_div X
  push_cast
  rw [show (sinPoly7Num X : ℝ) = sinPoly7 ((X : ℝ) / (trigDenZ : ℝ)) *
      (5040 * (trigDenZ : ℝ) ^ 7) by
    rw [← h7]; field_simp [hD]]
  unfold sinPoly7
  field_simp [hD]
  ring

private lemma trigTable65_check : ∀ n : Fin 65,
    cosLo65 n.1 * (3628800 * trigDenZ ^ 10) ≤ cosPoly10Num (n.1 * piHiZ) * 10000000 ∧
    cosPoly8Num (n.1 * piLoZ) * 10000000 ≤ cosHi65 n.1 * (40320 * trigDenZ ^ 8) ∧
    sinLo65 n.1 * (5040 * trigDenZ ^ 7) ≤ sinPoly7Num (n.1 * piLoZ) * 10000000 ∧
    sinPoly9Num (n.1 * piHiZ) * 10000000 ≤ sinHi65 n.1 * (362880 * trigDenZ ^ 9) := by
  decide

private lemma trigTable65_real {k : ℕ} (hk : k ≤ 64) :
    (cosLo65 k : ℝ) / 10000000 ≤ Real.cos ((k : ℝ) * Real.pi / 256) ∧
    Real.cos ((k : ℝ) * Real.pi / 256) ≤ (cosHi65 k : ℝ) / 10000000 ∧
    (sinLo65 k : ℝ) / 10000000 ≤ Real.sin ((k : ℝ) * Real.pi / 256) ∧
    Real.sin ((k : ℝ) * Real.pi / 256) ≤ (sinHi65 k : ℝ) / 10000000 := by
  have hchk := trigTable65_check ⟨k, by omega⟩
  have hkR : (k : ℝ) ≤ 64 := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hpi_lo : (piLoZ : ℝ) / 10 ^ 8 < Real.pi := by
    have := Real.pi_gt_d20
    rw [show (piLoZ : ℝ) / 10 ^ 8 = 3.14159265 by norm_num [piLoZ]]
    linarith
  have hpi_hi : Real.pi < (piHiZ : ℝ) / 10 ^ 8 := by
    have := Real.pi_lt_d20
    rw [show (piHiZ : ℝ) / 10 ^ 8 = 3.14159266 by norm_num [piHiZ]]
    linarith
  set uLo : ℝ := (((k : ℤ) * piLoZ : ℤ) : ℝ) / (trigDenZ : ℝ)
  set uHi : ℝ := (((k : ℤ) * piHiZ : ℤ) : ℝ) / (trigDenZ : ℝ)
  set u : ℝ := (k : ℝ) * Real.pi / 256
  have hD_pos : (0 : ℝ) < (trigDenZ : ℝ) := by norm_num [trigDenZ]
  have huLo_eq : uLo = (k : ℝ) * ((piLoZ : ℝ) / 10 ^ 8) / 256 := by
    dsimp [uLo, trigDenZ]; push_cast; ring
  have huHi_eq : uHi = (k : ℝ) * ((piHiZ : ℝ) / 10 ^ 8) / 256 := by
    dsimp [uHi, trigDenZ]; push_cast; ring
  have huLo_nn : 0 ≤ uLo := by
    rw [huLo_eq]; have : 0 ≤ (piLoZ : ℝ) := by norm_num [piLoZ]
    positivity
  have huHi_nn : 0 ≤ uHi := by
    rw [huHi_eq]; have : 0 ≤ (piHiZ : ℝ) := by norm_num [piHiZ]
    positivity
  have hu_nn : 0 ≤ u := by positivity [Real.pi_pos]
  have huLo_le : uLo ≤ u := by rw [huLo_eq]; dsimp [u]; nlinarith
  have hu_leHi : u ≤ uHi := by rw [huHi_eq]; dsimp [u]; nlinarith
  have huHi_le_pi2 : uHi ≤ Real.pi / 2 := by
    rw [huHi_eq]
    have hpi_hi_val : (piHiZ : ℝ) / 10 ^ 8 = 3.14159266 := by norm_num [piHiZ]
    have hpi_lo_val : (piLoZ : ℝ) / 10 ^ 8 = 3.14159265 := by norm_num [piLoZ]
    rw [hpi_hi_val]; linarith [hpi_lo_val ▸ hpi_lo]
  have hcos_anti := Real.antitoneOn_cos
  have hsin_mono := Real.monotoneOn_sin
  have hu_pi : u ∈ Set.Icc (0 : ℝ) Real.pi :=
    ⟨hu_nn, (hu_leHi.trans huHi_le_pi2).trans (by linarith [Real.pi_pos])⟩
  have huLo_pi : uLo ∈ Set.Icc (0 : ℝ) Real.pi :=
    ⟨huLo_nn, (huLo_le.trans (hu_leHi.trans huHi_le_pi2)).trans (by linarith [Real.pi_pos])⟩
  have huHi_pi : uHi ∈ Set.Icc (0 : ℝ) Real.pi :=
    ⟨huHi_nn, huHi_le_pi2.trans (by linarith [Real.pi_pos])⟩
  have hpi2_nn : -(Real.pi / 2) ≤ (0 : ℝ) := by linarith [Real.pi_pos]
  have hc1 : cosPoly10 uHi ≤ Real.cos u :=
    (cosPoly10_le_cos huHi_nn).trans (hcos_anti hu_pi huHi_pi hu_leHi)
  have hc2 : Real.cos u ≤ cosPoly8 uLo :=
    (hcos_anti huLo_pi hu_pi huLo_le).trans (cos_le_cosPoly8 huLo_nn)
  have hs1 : sinPoly7 uLo ≤ Real.sin u :=
    (sinPoly7_le_sin huLo_nn).trans
      (hsin_mono ⟨hpi2_nn.trans huLo_nn, huLo_le.trans (hu_leHi.trans huHi_le_pi2)⟩
        ⟨hpi2_nn.trans hu_nn, hu_leHi.trans huHi_le_pi2⟩ huLo_le)
  have hs2 : Real.sin u ≤ sinPoly9 uHi :=
    (hsin_mono ⟨hpi2_nn.trans hu_nn, hu_leHi.trans huHi_le_pi2⟩
        ⟨hpi2_nn.trans huHi_nn, huHi_le_pi2⟩ hu_leHi).trans
      (sin_le_sinPoly9 huHi_nn)
  have hc1q : (cosLo65 k : ℝ) / 10000000 ≤ cosPoly10 uHi := by
    rw [← cosPoly10Num_div ((k : ℤ) * piHiZ)]
    have h1 : (cosLo65 k : ℝ) * (3628800 * (trigDenZ : ℝ) ^ 10) ≤
        (cosPoly10Num ((k : ℤ) * piHiZ) : ℝ) * 10000000 := by exact_mod_cast hchk.1
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hc2q : cosPoly8 uLo ≤ (cosHi65 k : ℝ) / 10000000 := by
    rw [← cosPoly8Num_div ((k : ℤ) * piLoZ)]
    have h2 : (cosPoly8Num ((k : ℤ) * piLoZ) : ℝ) * 10000000 ≤
        (cosHi65 k : ℝ) * (40320 * (trigDenZ : ℝ) ^ 8) := by exact_mod_cast hchk.2.1
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hs1q : (sinLo65 k : ℝ) / 10000000 ≤ sinPoly7 uLo := by
    rw [← sinPoly7Num_div ((k : ℤ) * piLoZ)]
    have h3 : (sinLo65 k : ℝ) * (5040 * (trigDenZ : ℝ) ^ 7) ≤
        (sinPoly7Num ((k : ℤ) * piLoZ) : ℝ) * 10000000 := by exact_mod_cast hchk.2.2.1
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hs2q : sinPoly9 uHi ≤ (sinHi65 k : ℝ) / 10000000 := by
    rw [← sinPoly9Num_div ((k : ℤ) * piHiZ)]
    have h4 : (sinPoly9Num ((k : ℤ) * piHiZ) : ℝ) * 10000000 ≤
        (sinHi65 k : ℝ) * (362880 * (trigDenZ : ℝ) ^ 9) := by exact_mod_cast hchk.2.2.2
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  exact ⟨hc1q.trans hc1, hc2.trans hc2q, hs1q.trans hs1, hs2.trans hs2q⟩

private lemma quad_bounds {k : ℕ} (hk : k ≤ 128) :
    ((if k ≤ 64 then cosLo65 k else sinLo65 (128 - k) : ℤ) : ℝ) / 10000000 ≤
      Real.cos ((k : ℝ) * Real.pi / 256) ∧
    Real.cos ((k : ℝ) * Real.pi / 256) ≤
      ((if k ≤ 64 then cosHi65 k else sinHi65 (128 - k) : ℤ) : ℝ) / 10000000 ∧
    ((if k ≤ 64 then sinLo65 k else cosLo65 (128 - k) : ℤ) : ℝ) / 10000000 ≤
      Real.sin ((k : ℝ) * Real.pi / 256) ∧
    Real.sin ((k : ℝ) * Real.pi / 256) ≤
      ((if k ≤ 64 then sinHi65 k else cosHi65 (128 - k) : ℤ) : ℝ) / 10000000 := by
  by_cases h64 : k ≤ 64
  · simp only [h64, ↓reduceIte]; exact trigTable65_real h64
  · simp only [h64, ↓reduceIte]
    have hk2 : 128 - k ≤ 64 := by omega
    have h := trigTable65_real hk2
    have harg : (k : ℝ) * Real.pi / 256 =
        Real.pi / 2 - ((128 - k : ℕ) : ℝ) * Real.pi / 256 := by
      rw [Nat.cast_sub hk]; norm_num; ring
    rw [harg, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]
    exact ⟨h.2.2.1, h.2.2.2, h.1, h.2.1⟩

private lemma half_bounds {k : ℕ} (hk : k ≤ 256) :
    ((if k ≤ 128 then (if k ≤ 64 then cosLo65 k else sinLo65 (128 - k))
      else -(if 256 - k ≤ 64 then cosHi65 (256 - k)
        else sinHi65 (128 - (256 - k))) : ℤ) : ℝ) / 10000000 ≤
      Real.cos ((k : ℝ) * Real.pi / 256) ∧
    Real.cos ((k : ℝ) * Real.pi / 256) ≤
    ((if k ≤ 128 then (if k ≤ 64 then cosHi65 k else sinHi65 (128 - k))
      else -(if 256 - k ≤ 64 then cosLo65 (256 - k)
        else sinLo65 (128 - (256 - k))) : ℤ) : ℝ) / 10000000 ∧
    ((if k ≤ 128 then (if k ≤ 64 then sinLo65 k else cosLo65 (128 - k))
      else (if 256 - k ≤ 64 then sinLo65 (256 - k)
        else cosLo65 (128 - (256 - k))) : ℤ) : ℝ) / 10000000 ≤
      Real.sin ((k : ℝ) * Real.pi / 256) ∧
    Real.sin ((k : ℝ) * Real.pi / 256) ≤
    ((if k ≤ 128 then (if k ≤ 64 then sinHi65 k else cosHi65 (128 - k))
      else (if 256 - k ≤ 64 then sinHi65 (256 - k)
        else cosHi65 (128 - (256 - k))) : ℤ) : ℝ) / 10000000 := by
  by_cases h128 : k ≤ 128
  · simp only [h128, ↓reduceIte]; exact quad_bounds h128
  · simp only [h128, ↓reduceIte]
    have hk2 : 256 - k ≤ 128 := by omega
    have h := quad_bounds hk2
    have harg : (k : ℝ) * Real.pi / 256 =
        Real.pi - ((256 - k : ℕ) : ℝ) * Real.pi / 256 := by
      rw [Nat.cast_sub hk]; norm_num; ring
    rw [harg, Real.cos_pi_sub, Real.sin_pi_sub]
    rw [Int.cast_neg, neg_div]
    rw [Int.cast_neg, neg_div]
    exact ⟨by linarith [h.2.1], by linarith [h.1], h.2.2.1, h.2.2.2⟩

/-- Rigorous `10^{-7}`-scale interval bounds for `cos(r * π / 256)` and `sin(r * π / 256)`. -/
theorem trigRed_real_bounds (r : ℕ) :
    (cosLB r : ℝ) / 10000000 ≤ Real.cos ((r : ℝ) * Real.pi / 256) ∧
    Real.cos ((r : ℝ) * Real.pi / 256) ≤ (cosUB r : ℝ) / 10000000 ∧
    (sinLB r : ℝ) / 10000000 ≤ Real.sin ((r : ℝ) * Real.pi / 256) ∧
    Real.sin ((r : ℝ) * Real.pi / 256) ≤ (sinUB r : ℝ) / 10000000 := by
  have hmod : r = r % 512 + 512 * (r / 512) := by
    have := Nat.div_add_mod r 512; omega
  have hper : (r : ℝ) * Real.pi / 256 =
      ((r % 512 : ℕ) : ℝ) * Real.pi / 256 + ((r / 512 : ℕ) : ℤ) * (2 * Real.pi) := by
    have hcast : (r : ℝ) = ((r % 512 : ℕ) : ℝ) + 512 * ((r / 512 : ℕ) : ℝ) := by
      exact_mod_cast hmod
    rw [hcast, Int.cast_natCast]; ring
  rw [hper, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
  have hklt : r % 512 < 512 := Nat.mod_lt r (by decide)
  by_cases h256 : r % 512 ≤ 256
  · have hb := half_bounds h256
    simp only [cosLB, cosUB, sinLB, sinUB, h256, ↓reduceIte]
    exact hb
  · have hk1 : 512 - r % 512 ≤ 256 := by omega
    have hb := half_bounds hk1
    have harg : ((r % 512 : ℕ) : ℝ) * Real.pi / 256 =
        2 * Real.pi - ((512 - r % 512 : ℕ) : ℝ) * Real.pi / 256 := by
      rw [Nat.cast_sub hklt.le]; norm_num; ring
    have hcos_eq : Real.cos (((r % 512 : ℕ) : ℝ) * Real.pi / 256) =
        Real.cos (((512 - r % 512 : ℕ) : ℝ) * Real.pi / 256) := by
      rw [harg, Real.cos_two_pi_sub]
    have hsin_eq : Real.sin (((r % 512 : ℕ) : ℝ) * Real.pi / 256) =
        -Real.sin (((512 - r % 512 : ℕ) : ℝ) * Real.pi / 256) := by
      rw [harg, Real.sin_two_pi_sub]
    rw [hcos_eq, hsin_eq]
    simp only [cosLB, cosUB, sinLB, sinUB, h256, ↓reduceIte]
    rcases hb with ⟨hb1, hb2, hb3, hb4⟩
    split_ifs at hb1 hb2 hb3 hb4 ⊢ <;>
      simp only [Int.cast_neg, neg_div] at hb1 hb2 hb3 hb4 ⊢ <;>
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩

end

end TrigTable

end Papers.arxiv_2201_05704
