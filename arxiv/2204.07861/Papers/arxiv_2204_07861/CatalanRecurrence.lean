module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikhail Dmitriev, "Feynman Checkers with
   Absorption", arXiv:2204.07861 (v1), https://arxiv.org/abs/2204.07861. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Papers.arxiv_2204_07861.Amplitudes

/-!
# First-Return Path Bijection and Catalan Return Amplitudes

Proves the quadratic convolution recurrence for return amplitudes `a(0, 2n bypass 0)` via the
first-return decomposition at `x = 1` and derives closed-form formulas via Catalan numbers.

## Main declarations

* `Papers.arxiv_2204_07861.bypassAmplitude_zero_two_mul_recurrence`: quadratic first-return
  convolution recurrence for `a(0, 2n bypass 0)` (`n > 2`).
* `Papers.arxiv_2204_07861.bypassAmplitude_zero_two_mul_recurrence_sharp_at_two`: sharpness
  counterexample at `n = 2`.
* `Papers.arxiv_2204_07861.bypassAmplitude_zero_four_mul_add_two`: vanishing of
  `a(0, 4k + 2 bypass 0)` for `k > 0`.
* `Papers.arxiv_2204_07861.bypassAmplitude_zero_four_mul_add_four_catalan`,
  `Papers.arxiv_2204_07861.bypassAmplitude_zero_four_mul_add_four`: closed-form Catalan and
  central-binomial evaluation of `a(0, 4k + 4 bypass 0)`.
* `Papers.arxiv_2204_07861.ambainis_bypassAmplitude_zero`: complete piecewise closed-form
  formula for `a(0, t bypass 0)` for `t > 0`.
* `Papers.arxiv_2204_07861.bypassProb_zero_four_mul_add_four`,
  `Papers.arxiv_2204_07861.bypassProb_zero_eq_zero_of_ne`: return absorption probability
  formulas used in total-probability summation.

## Source correspondence

* `article.tex` (`arXiv:2204.07861v1`),  (L148–160,
  L344–361) and  (L304–340).

## Formalization notes

* Proof-step index range `1 ≤ j ≤ n - 2` at `article.tex:313` (`arXiv:2204.07861v1`) vs
  `1 ≤ j ≤ n - 1` at `L328` & `L334` (`Papers/arxiv_2204_07861/Errata.lean`); see `README.md`.
-/

public section
namespace Papers.arxiv_2204_07861

private def ptAt (s : CheckerPath) (k : ℕ) : ℤ × ℤ :=
  if hk : k < s.pts.length then s.pts[k]'hk else (0, 0)

private theorem ptAt_eq {s : CheckerPath} {k : ℕ} (hk : k < s.pts.length) :
    ptAt s k = s.pts[k]'hk := by simp [ptAt, hk]

private theorem eq_of_ptAt_eq {s₁ s₂ : CheckerPath} (h : s₁.stepsCount = s₂.stepsCount)
    (hpt : ∀ k ≤ s₁.stepsCount, ptAt s₁ k = ptAt s₂ k) : s₁ = s₂ := by
  ext1; refine List.ext_getElem (by rw [s₁.length_pts_eq, s₂.length_pts_eq, h]) fun k hk1 hk2 ↦ ?_
  rw [← ptAt_eq hk1, ← ptAt_eq hk2]; exact hpt k (by rw [s₁.length_pts_eq] at hk1; omega)

private theorem ptAt_valid_step (s : CheckerPath) {k : ℕ} (hk : k < s.stepsCount) :
    IsCheckerStep (ptAt s (k + 1) - ptAt s k) := by
  rw [ptAt_eq (by rw [s.length_pts_eq]; omega), ptAt_eq (by rw [s.length_pts_eq]; omega)]
  exact s.valid_step k (by rw [s.length_pts_eq]; omega)

private def mkPath (L : ℕ) (f : ℕ → ℤ × ℤ) (hf : ∀ k < L, IsCheckerStep (f (k + 1) - f k)) :
    CheckerPath where
  pts := (List.range (L + 1)).map f; pts_ne_nil := by simp
  valid_step k hk := by
    simp only [List.length_map, List.length_range] at hk
    simpa only [List.getElem_map, List.getElem_range] using hf k (by omega)

@[simp] private theorem mkPath_stepsCount {L : ℕ} {f : ℕ → ℤ × ℤ}
    {hf : ∀ k < L, IsCheckerStep (f (k + 1) - f k)} : (mkPath L f hf).stepsCount = L := by
  simp [mkPath, CheckerPath.stepsCount_def]

private theorem ptAt_mkPath {L : ℕ} {f : ℕ → ℤ × ℤ}
    {hf : ∀ k < L, IsCheckerStep (f (k + 1) - f k)} {k : ℕ} (hk : k ≤ L) :
    ptAt (mkPath L f hf) k = f k := by simp [ptAt, mkPath, show k < L + 1 by omega]

private theorem IsBypassPath.ptAt_zero {x t x₀ : ℤ} {s : CheckerPath} (hs : IsBypassPath x t x₀ s) :
    ptAt s 0 = (0, 0) := by
  rw [ptAt_eq s.length_pts_pos, s.getElem_zero_eq_startPt, ((isBypassPath_def x t x₀ s).mp hs).1]

private theorem IsBypassPath.ptAt_one {x t x₀ : ℤ} {s : CheckerPath} (hs : IsBypassPath x t x₀ s) :
    ptAt s 1 = (1, 1) := by
  rcases (isBypassPath_iff_getElem x t x₀ s).mp hs with ⟨_, _, ⟨hk1, hp1⟩, _⟩; rw [ptAt_eq hk1, hp1]

private theorem IsBypassPath.ptAt_end {x t x₀ : ℤ} {s : CheckerPath}
    (hs : IsBypassPath x t x₀ s) {n : ℕ} (hn : (n : ℤ) = t) : ptAt s n = (x, t) := by
  have hsc : s.stepsCount = n := by have := hs.stepsCount_eq; omega
  have h := s.endPt_eq_getElem_stepsCount; simp only [hsc] at h
  rw [ptAt_eq (by rw [s.length_pts_eq]; omega), ← h, ((isBypassPath_def x t x₀ s).mp hs).2.1]

private theorem IsBypassPath.ptAt_snd {x t x₀ : ℤ} {s : CheckerPath}
    (hs : IsBypassPath x t x₀ s) {k : ℕ} (hk : k ≤ s.stepsCount) : (ptAt s k).2 = k := by
  have hlen : k < s.pts.length := by rw [s.length_pts_eq]; omega
  rw [ptAt_eq hlen, s.pts_snd_eq k hlen, ((isBypassPath_def x t x₀ s).mp hs).1, zero_add]

private theorem isBypassPath_zero_iff_ptAt {t : ℤ} {n : ℕ} (hn : 1 ≤ n) (ht : (n : ℤ) = t)
    {s : CheckerPath} (hsc : s.stepsCount = n) :
    IsBypassPath 0 t 0 s ↔ ptAt s 0 = (0, 0) ∧ ptAt s n = (0, t) ∧ ptAt s 1 = (1, 1) ∧
      ∀ k, 0 < k → k < n → (ptAt s k).1 ≠ 0 := by
  have hlen : s.pts.length = n + 1 := by rw [s.length_pts_eq, hsc]
  rw [isBypassPath_iff_getElem, s.startPt_def, s.endPt_eq_getElem_stepsCount]
  simp only [hsc, ← ptAt_eq (by omega : 0 < s.pts.length), ← ptAt_eq (by omega : n < s.pts.length)]
  refine ⟨fun ⟨h0, he, ⟨hk1, h1⟩, hb⟩ ↦ ⟨h0, he, by rwa [ptAt_eq hk1], fun k hk0 hkn ↦ ?_⟩,
    fun ⟨h0, he, h1, hb⟩ ↦ ⟨h0, he, ⟨by omega, by rwa [← ptAt_eq (by omega)]⟩, fun k hk ↦ ?_⟩⟩
  · rw [ptAt_eq (by omega)]; exact hb k (by omega) hk0 hkn
  · rw [← ptAt_eq hk]; exact hb k

private theorem one_le_ptAt_fst {t : ℤ} {s : CheckerPath} (hs : IsBypassPath 0 t 0 s)
    {k : ℕ} (hk0 : 0 < k) (hk1 : k < s.stepsCount) : 1 ≤ (ptAt s k).1 := by
  rcases (isBypassPath_iff_getElem 0 t 0 s).mp hs with ⟨_, _, ⟨hk_one, hp1⟩, hbyp⟩
  have hk_len : k < s.pts.length := by rw [s.length_pts_eq]; omega
  rw [ptAt_eq hk_len]
  have hiff := s.fst_lt_iff_of_forall_ne (a := 1) (b := k) (x₀ := 0) (by omega) hk_len
    (fun j hj _ _ ↦ hbyp j hj (by omega) (by omega))
  have h1 : ¬ (s.pts[1]'hk_one).1 < 0 := by rw [hp1]; omega
  have := hbyp k hk_len hk0 hk1; have : ¬ (s.pts[k]'hk_len).1 < 0 := fun h ↦ h1 (hiff.mpr h); omega

private theorem ptAt_two_eq {t : ℤ} {s : CheckerPath} (hs : IsBypassPath 0 t 0 s)
    (hsc : 2 < s.stepsCount) : ptAt s 2 = (2, 2) := by
  have hge := one_le_ptAt_fst hs (k := 2) (by omega) hsc
  have hstep := (ptAt_valid_step s (k := 1) (by omega)).fst_cases
  simp only [Nat.reduceAdd, Prod.fst_sub, hs.ptAt_one] at hstep
  have hy := hs.ptAt_snd hsc.le; ext <;> omega

private theorem ptAt_pred_end_eq {N : ℕ} {s : CheckerPath}
    (hs : IsBypassPath 0 (2 * (N : ℤ)) 0 s) (hN : 1 ≤ N) :
    ptAt s (2 * N - 1) = (1, 2 * (N : ℤ) - 1) := by
  have hsc : s.stepsCount = 2 * N := by have := hs.stepsCount_eq; omega
  have hge := one_le_ptAt_fst hs (k := 2 * N - 1) (by omega) (by omega)
  have hstep := (ptAt_valid_step s (k := 2 * N - 1) (by omega)).fst_cases
  rw [show 2 * N - 1 + 1 = 2 * N by omega, Prod.fst_sub, hs.ptAt_end (by push_cast; rfl)] at hstep
  have hy := hs.ptAt_snd (k := 2 * N - 1) (by omega); ext <;> omega

/-! ### First-return index at `x = 1` and path decomposition -/

private def returnIndices (N : ℕ) (p : CheckerPath) : Finset ℕ :=
  (Finset.Icc 1 (N - 1)).filter fun j ↦ (ptAt p (2 * j + 1)).1 = 1

private theorem returnIndices_nonempty {N : ℕ} {p : CheckerPath}
    (hp : IsBypassPath 0 (2 * (N : ℤ)) 0 p) (hN : 2 ≤ N) : (returnIndices N p).Nonempty :=
  ⟨N - 1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, le_refl _⟩, by
    rw [show 2 * (N - 1) + 1 = 2 * N - 1 by omega, ptAt_pred_end_eq hp (by omega)]⟩⟩

private def firstReturnIdx {N : ℕ} {p : CheckerPath} (hp : IsBypassPath 0 (2 * (N : ℤ)) 0 p)
    (hN : 2 ≤ N) : ℕ := (returnIndices N p).min' (returnIndices_nonempty hp hN)

private theorem firstReturnIdx_bounds {N : ℕ} {p : CheckerPath}
    (hp : IsBypassPath 0 (2 * (N : ℤ)) 0 p) (hN : 2 ≤ N) :
    1 ≤ firstReturnIdx hp hN ∧ firstReturnIdx hp hN < N := by
  rcases Finset.mem_Icc.mp (Finset.mem_filter.mp
    (Finset.min'_mem (returnIndices N p) (returnIndices_nonempty hp hN))).1 with ⟨h1, h2⟩
  change firstReturnIdx hp hN ≤ N - 1 at h2; exact ⟨h1, by omega⟩

private theorem ptAt_firstReturn {N : ℕ} {p : CheckerPath}
    (hp : IsBypassPath 0 (2 * (N : ℤ)) 0 p) (hN : 2 ≤ N) :
    ptAt p (2 * firstReturnIdx hp hN + 1) = (1, 2 * (firstReturnIdx hp hN : ℤ) + 1) := by
  have hj := firstReturnIdx_bounds hp hN
  have hx : (ptAt p (2 * firstReturnIdx hp hN + 1)).1 = 1 :=
    (Finset.mem_filter.mp (Finset.min'_mem (returnIndices N p) (returnIndices_nonempty hp hN))).2
  have hy := hp.ptAt_snd (k := 2 * firstReturnIdx hp hN + 1) (by have := hp.stepsCount_eq; omega)
  ext; · exact hx
  · push_cast at hy; exact hy

private theorem two_le_fst_before_firstReturn {N : ℕ} {p : CheckerPath}
    (hp : IsBypassPath 0 (2 * (N : ℤ)) 0 p) (hN : 2 ≤ N) {k : ℕ}
    (hk2 : 2 ≤ k) (hkj : k ≤ 2 * firstReturnIdx hp hN) : 2 ≤ (ptAt p k).1 := by
  have hj := firstReturnIdx_bounds hp hN
  have hk_len : k < p.pts.length := by have := hp.stepsCount_eq; rw [p.length_pts_eq]; omega
  have hge1 := one_le_ptAt_fst hp (k := k) (by omega) (by have := hp.stepsCount_eq; omega)
  by_contra hlt; have hx1 : (p.pts[k]'hk_len).1 = 1 := by rw [← ptAt_eq hk_len]; omega
  rcases p.pts_coord_sum_even_sub k hk_len with ⟨r, hr⟩
  have hy := p.pts_snd_eq k hk_len; have h0 := ((isBypassPath_def 0 (2 * (N : ℤ)) 0 p).mp hp).1
  rw [h0, hx1] at hr; rw [h0] at hy; simp only [zero_add, sub_zero] at hr hy
  have hj'_mem : k / 2 ∈ returnIndices N p := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
    ⟨by omega, by omega⟩, by rw [show 2 * (k / 2) + 1 = k by omega, ptAt_eq hk_len, hx1]⟩
  have := Finset.min'_le _ _ hj'_mem; change firstReturnIdx hp hN ≤ k / 2 at this; omega

private def splitLeft {N : ℕ} {p : CheckerPath} (hp : IsBypassPath 0 (2 * (N : ℤ)) 0 p)
    (hN : 2 ≤ N) : CheckerPath :=
  mkPath (2 * firstReturnIdx hp hN) (fun r ↦ ptAt p (r + 1) - ((1 : ℤ), 1)) fun k hk ↦ by
    have := (firstReturnIdx_bounds hp hN).2; have := hp.stepsCount_eq
    rw [sub_sub_sub_cancel_right]; exact ptAt_valid_step p (by omega)

private theorem splitLeft_isBypassPath {N : ℕ} {p : CheckerPath}
    (hp : IsBypassPath 0 (2 * (N : ℤ)) 0 p) (hN : 2 ≤ N) :
    IsBypassPath 0 (2 * (firstReturnIdx hp hN : ℤ)) 0 (splitLeft hp hN) := by
  have hj := firstReturnIdx_bounds hp hN
  have hsc : p.stepsCount = 2 * N := by have := hp.stepsCount_eq; omega
  rw [isBypassPath_zero_iff_ptAt (n := 2 * firstReturnIdx hp hN) (by omega) (by push_cast; rfl)
    (by simp [splitLeft])]
  dsimp only [splitLeft]; refine ⟨?_, ?_, ?_, fun k hk0 hk_lt ↦ ?_⟩
  · rw [ptAt_mkPath (Nat.zero_le _), hp.ptAt_one]; ext <;> simp
  · rw [ptAt_mkPath (le_refl _), ptAt_firstReturn hp hN]; ext <;> simp
  · rw [ptAt_mkPath (by omega), ptAt_two_eq hp (by omega)]; ext <;> simp
  · rw [ptAt_mkPath hk_lt.le, Prod.fst_sub]
    have := two_le_fst_before_firstReturn hp hN (k := k + 1) (by omega) (by omega); omega

private def splitRight {N : ℕ} {p : CheckerPath} (hp : IsBypassPath 0 (2 * (N : ℤ)) 0 p)
    (hN : 2 ≤ N) : CheckerPath :=
  mkPath (2 * (N - firstReturnIdx hp hN)) (fun r ↦ if r = 0 then (0, 0)
    else ptAt p (2 * firstReturnIdx hp hN + r) - ((0 : ℤ), 2 * (firstReturnIdx hp hN : ℤ)))
    fun k hk ↦ by
      have := firstReturnIdx_bounds hp hN; have := hp.stepsCount_eq
      by_cases hk0 : k = 0
      · subst hk0; simp [ptAt_firstReturn hp hN]
      · simp only [Nat.succ_ne_zero, hk0, ↓reduceIte, ← Nat.add_assoc, sub_sub_sub_cancel_right]
        exact ptAt_valid_step p (by omega)

private theorem splitRight_isBypassPath {N : ℕ} {p : CheckerPath}
    (hp : IsBypassPath 0 (2 * (N : ℤ)) 0 p) (hN : 2 ≤ N) :
    IsBypassPath 0 (2 * ((N - firstReturnIdx hp hN : ℕ) : ℤ)) 0 (splitRight hp hN) := by
  have hj := firstReturnIdx_bounds hp hN
  have hsc : p.stepsCount = 2 * N := by have := hp.stepsCount_eq; omega
  rw [isBypassPath_zero_iff_ptAt (n := 2 * (N - firstReturnIdx hp hN)) (by omega)
    (by push_cast; rfl) (by simp [splitRight])]
  dsimp only [splitRight]
  refine ⟨by rw [ptAt_mkPath (Nat.zero_le _)]; simp, ?_, ?_, fun k hk0 hk_lt ↦ ?_⟩
  · rw [ptAt_mkPath (le_refl _)]
    simp only [show 2 * (N - firstReturnIdx hp hN) ≠ 0 by omega, ↓reduceIte,
      show 2 * firstReturnIdx hp hN + 2 * (N - firstReturnIdx hp hN) = 2 * N by omega,
      hp.ptAt_end (n := 2 * N) (by push_cast; rfl)]
    ext; · simp
    · simp only [Prod.snd_sub]; omega
  · rw [ptAt_mkPath (by omega)]; simp [ptAt_firstReturn hp hN]
  · rw [ptAt_mkPath hk_lt.le]; simp only [show k ≠ 0 by omega, ↓reduceIte, Prod.fst_sub, sub_zero]
    rw [ptAt_eq (by rw [p.length_pts_eq]; omega)]
    exact ((isBypassPath_iff_getElem 0 (2 * (N : ℤ)) 0 p).mp hp).2.2.2 _ _ (by omega) (by omega)

/-! ### Inverse gluing map, path bijection, and turn relation -/

private theorem turns_eq_sum_range (s : CheckerPath) :
    s.turns = ∑ r ∈ Finset.range (s.stepsCount - 1), if s.IsTurnIndex (r + 1) then 1 else 0 := by
  rw [s.turns_eq_card_Ioo, Finset.card_filter]
  refine Finset.sum_nbij' (· - 1) (· + 1)
    (fun k hk ↦ by rcases Finset.mem_Ioo.mp hk; exact Finset.mem_range.mpr (by omega))
    (fun r hr ↦ by have := Finset.mem_range.mp hr; exact Finset.mem_Ioo.mpr ⟨by omega, by omega⟩)
    (fun k hk ↦ by rcases Finset.mem_Ioo.mp hk; omega) (fun _ _ ↦ Nat.add_sub_cancel _ _)
    (fun k hk ↦ by have := Finset.mem_Ioo.mp hk; rw [show k - 1 + 1 = k by omega])

private theorem isTurnIndex_iff_ptAt_fst_eq (s : CheckerPath) {k : ℕ} (hk0 : 0 < k)
    (hk1 : k + 1 < s.pts.length) : s.IsTurnIndex k ↔ (ptAt s (k + 1)).1 = (ptAt s (k - 1)).1 := by
  rw [s.isTurnIndex_iff_fst_eq hk0 hk1, ptAt_eq hk1, ptAt_eq (by omega)]

private theorem ofReal_two_rpow_add (a b : ℝ) :
    (((2 : ℝ) ^ a : ℝ) : ℂ) * (((2 : ℝ) ^ b : ℝ) : ℂ) = (((2 : ℝ) ^ (a + b) : ℝ) : ℂ) := by
  exact_mod_cast (Real.rpow_add two_pos a b).symm

private theorem sqrt_two_eq_rpow_c : (Real.sqrt 2 : ℂ) = (((2 : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
  exact_mod_cast Real.sqrt_eq_rpow 2

private def gluePt (j : ℕ) (m l : CheckerPath) (k : ℕ) : ℤ × ℤ :=
  if k = 0 then (0, 0) else if k ≤ 2 * j + 1 then ptAt l (k - 1) + ((1 : ℤ), 1)
  else ptAt m (k - 2 * j) + ((0 : ℤ), 2 * (j : ℤ))

private theorem gluePt_left {j k : ℕ} (m l : CheckerPath) (hk1 : 1 ≤ k) (hk2 : k ≤ 2 * j + 1) :
    gluePt j m l k = ptAt l (k - 1) + ((1 : ℤ), 1) := by
  rw [gluePt]; simp only [show k ≠ 0 by omega, hk2, ↓reduceIte]

private theorem gluePt_right {N j r : ℕ} {m l : CheckerPath}
    (hm : IsBypassPath 0 (2 * ((N - j : ℕ) : ℤ)) 0 m) (hl : IsBypassPath 0 (2 * (j : ℤ)) 0 l)
    (hr1 : 1 ≤ r) : gluePt j m l (2 * j + r) = ptAt m r + ((0 : ℤ), 2 * (j : ℤ)) := by
  by_cases hr_one : r = 1
  · subst hr_one; rw [gluePt_left m l (by omega) (le_refl _)]
    simp only [Nat.add_sub_cancel, hl.ptAt_end (n := 2 * j) (by push_cast; rfl), hm.ptAt_one]
    ext; · simp
    · simp only [Prod.snd_add]; omega
  · rw [gluePt]; simp only [show 2 * j + r ≠ 0 by omega,
      show ¬ (2 * j + r ≤ 2 * j + 1) by omega, ↓reduceIte, Nat.add_sub_cancel_left]

private def gluePaths {N j : ℕ} (hj1 : 1 ≤ j) (hj2 : j < N) {m l : CheckerPath}
    (hm : IsBypassPath 0 (2 * ((N - j : ℕ) : ℤ)) 0 m)
    (hl : IsBypassPath 0 (2 * (j : ℤ)) 0 l) : CheckerPath :=
  mkPath (2 * N) (gluePt j m l) fun k hk ↦ by
    have hscm : m.stepsCount = 2 * (N - j) := by have := hm.stepsCount_eq; omega
    have hscl : l.stepsCount = 2 * j := by have := hl.stepsCount_eq; omega
    by_cases hk0 : k = 0
    · subst hk0; simp [gluePt, show 1 ≤ 2 * j + 1 by omega, hl.ptAt_zero]
    · by_cases hkl : k + 1 ≤ 2 * j + 1
      · rw [gluePt_left m l (by omega) hkl, gluePt_left m l (by omega) (by omega),
          Nat.add_sub_cancel, add_sub_add_right_eq_sub]
        simpa only [show k - 1 + 1 = k by omega] using ptAt_valid_step l (k := k - 1) (by omega)
      · have h1 := gluePt_right hm hl (r := k - 2 * j + 1) (by omega)
        have h2 := gluePt_right hm hl (r := k - 2 * j) (by omega)
        rw [show 2 * j + (k - 2 * j + 1) = k + 1 by omega] at h1
        rw [show 2 * j + (k - 2 * j) = k by omega] at h2
        rw [h1, h2, add_sub_add_right_eq_sub]; exact ptAt_valid_step m (by omega)

section Glue
variable {N j : ℕ} (hj1 : 1 ≤ j) (hj2 : j < N) {m l : CheckerPath}
  (hm : IsBypassPath 0 (2 * ((N - j : ℕ) : ℤ)) 0 m) (hl : IsBypassPath 0 (2 * (j : ℤ)) 0 l)

private theorem ptAt_gluePaths {k : ℕ} (hk : k ≤ 2 * N) :
    ptAt (gluePaths hj1 hj2 hm hl) k = gluePt j m l k := ptAt_mkPath hk

private theorem gluePaths_isBypassPath :
    IsBypassPath 0 (2 * (N : ℤ)) 0 (gluePaths hj1 hj2 hm hl) := by
  rw [isBypassPath_zero_iff_ptAt (n := 2 * N) (by omega) (by push_cast; rfl)
    (by simp [gluePaths])]
  refine ⟨by rw [ptAt_gluePaths hj1 hj2 hm hl (Nat.zero_le _)]; rfl, ?_, ?_, fun k hk0 hk_lt ↦ ?_⟩
  · rw [ptAt_gluePaths hj1 hj2 hm hl (le_refl _), show 2 * N = 2 * j + 2 * (N - j) by omega,
      gluePt_right hm hl (by omega), hm.ptAt_end (n := 2 * (N - j)) (by push_cast; rfl)]
    ext; · simp
    · simp only [Prod.snd_add]; omega
  · rw [ptAt_gluePaths hj1 hj2 hm hl (by omega), gluePt_left m l (le_refl _) (by omega),
      hl.ptAt_zero]; simp
  · rw [ptAt_gluePaths hj1 hj2 hm hl hk_lt.le]
    by_cases hk1 : k = 1
    · subst hk1; rw [gluePt_left m l (le_refl _) (by omega), hl.ptAt_zero]; simp
    · by_cases hkl : k ≤ 2 * j
      · rw [gluePt_left m l (by omega) (by omega)]
        have := one_le_ptAt_fst hl (k := k - 1) (by omega) (by have := hl.stepsCount_eq; omega)
        simp only [Prod.fst_add]; omega
      · rw [show k = 2 * j + (k - 2 * j) by omega, gluePt_right hm hl (by omega)]
        simp only [Prod.fst_add, add_zero]; have := hm.stepsCount_eq
        rw [ptAt_eq (by rw [m.length_pts_eq]; omega)]
        exact ((isBypassPath_iff_getElem 0 (2 * ((N - j : ℕ) : ℤ)) 0 m).mp hm).2.2.2 _ _
          (by omega) (by omega)

private theorem firstReturnIdx_gluePaths (hN : 2 ≤ N) :
    firstReturnIdx (gluePaths_isBypassPath hj1 hj2 hm hl) hN = j := by
  refine le_antisymm (Finset.min'_le _ j (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj1, by omega⟩,
    by rw [ptAt_gluePaths hj1 hj2 hm hl (by omega), gluePt_right hm hl (r := 1) (le_refl _),
      hm.ptAt_one]; simp⟩)) (Finset.le_min' _ _ j fun j' hj' ↦ ?_)
  rcases Finset.mem_filter.mp hj' with ⟨hj'_icc, hx1⟩
  have := (Finset.mem_Icc.mp hj'_icc).1; by_contra hlt
  rw [ptAt_gluePaths hj1 hj2 hm hl (by omega),
    gluePt_left m l (k := 2 * j' + 1) (by omega) (by omega)] at hx1
  have := one_le_ptAt_fst hl (k := 2 * j') (by omega) (by have := hl.stepsCount_eq; omega)
  simp only [Nat.add_sub_cancel, Prod.fst_add] at hx1; omega

private theorem gluePaths_turns_relation :
    if j < N - 1 then (gluePaths hj1 hj2 hm hl).turns = l.turns + m.turns + 1
    else (gluePaths hj1 hj2 hm hl).turns + 1 = l.turns + m.turns := by
  let gp := gluePaths hj1 hj2 hm hl
  have hlen : gp.pts.length = 2 * N + 1 := by simp [gp, gluePaths, mkPath]
  have hsc_l : l.stepsCount = 2 * j := by have := hl.stepsCount_eq; omega
  have hsc_m : m.stepsCount = 2 * (N - j) := by have := hm.stepsCount_eq; omega
  have hnot_one : ¬ gp.IsTurnIndex 1 := by
    rw [isTurnIndex_iff_ptAt_fst_eq _ Nat.one_pos (by omega),
      ptAt_gluePaths hj1 hj2 hm hl (by omega), ptAt_gluePaths hj1 hj2 hm hl (Nat.zero_le _),
      gluePt_left m l (by omega) (by omega), hl.ptAt_one]; simp [gluePt]
  have hleft_sum : (∑ r ∈ Finset.range (2 * j - 1),
      if gp.IsTurnIndex (1 + r + 1) then 1 else 0) = l.turns := by
    rw [turns_eq_sum_range l, hsc_l]; refine Finset.sum_congr rfl fun r hr ↦ if_congr ?_ rfl rfl
    have := Finset.mem_range.mp hr
    rw [isTurnIndex_iff_ptAt_fst_eq _ (by omega) (by omega),
      isTurnIndex_iff_ptAt_fst_eq l (by omega) (by rw [l.length_pts_eq]; omega),
      ptAt_gluePaths hj1 hj2 hm hl (by omega), ptAt_gluePaths hj1 hj2 hm hl (by omega),
      gluePt_left m l (by omega) (by omega), gluePt_left m l (by omega) (by omega)]
    simp [Nat.add_comm 1 r]
  have hright_sum : (∑ r ∈ Finset.range (2 * (N - j) - 2),
        if gp.IsTurnIndex (1 + (2 * j - 1) + (1 + r) + 1) then 1 else 0) =
      ∑ r ∈ Finset.range (2 * (N - j) - 2), if m.IsTurnIndex (1 + r + 1) then 1 else 0 := by
    refine Finset.sum_congr rfl fun r hr ↦ if_congr ?_ rfl rfl
    have := Finset.mem_range.mp hr
    rw [show 1 + (2 * j - 1) + (1 + r) + 1 = 2 * j + (r + 2) by omega,
      show 1 + r + 1 = r + 2 by omega, isTurnIndex_iff_ptAt_fst_eq _ (by omega) (by omega),
      isTurnIndex_iff_ptAt_fst_eq m (by omega) (by rw [m.length_pts_eq]; omega),
      ptAt_gluePaths hj1 hj2 hm hl (by omega), ptAt_gluePaths hj1 hj2 hm hl (by omega),
      Nat.add_assoc, gluePt_right hm hl (r := r + 3) (by omega),
      show 2 * j + (r + 2) - 1 = 2 * j + (r + 1) by omega,
      gluePt_right hm hl (r := r + 1) (by omega)]; simp
  have hp_turns : gp.turns = l.turns + (if gp.IsTurnIndex (2 * j + 1) then 1 else 0) +
      ∑ r ∈ Finset.range (2 * (N - j) - 2), if m.IsTurnIndex (1 + r + 1) then 1 else 0 := by
    rw [turns_eq_sum_range, show gp.stepsCount = 2 * N by simp [gp, gluePaths],
      show 2 * N - 1 = (1 + (2 * j - 1)) + (1 + (2 * (N - j) - 2)) by omega, Finset.sum_range_add,
      Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_one, Finset.sum_range_one,
      hleft_sum, hright_sum]
    simp only [zero_add, hnot_one, ↓reduceIte, show 1 + (2 * j - 1) + 1 = 2 * j + 1 by omega]; omega
  have hm_turns : m.turns = (if m.IsTurnIndex 1 then 1 else 0) +
      ∑ r ∈ Finset.range (2 * (N - j) - 2), if m.IsTurnIndex (1 + r + 1) then 1 else 0 := by
    rw [turns_eq_sum_range, hsc_m, show 2 * (N - j) - 1 = 1 + (2 * (N - j) - 2) by omega,
      Finset.sum_range_add, Finset.sum_range_one, zero_add]
  have hjp_iff : gp.IsTurnIndex (2 * j + 1) ↔ (ptAt m 2).1 = 2 := by
    rw [isTurnIndex_iff_ptAt_fst_eq _ (by omega) (by omega),
      ptAt_gluePaths hj1 hj2 hm hl (by omega), ptAt_gluePaths hj1 hj2 hm hl (by omega),
      Nat.add_assoc, gluePt_right hm hl (r := 2) (by omega), Nat.add_sub_cancel,
      gluePt_left m l (k := 2 * j) (by omega) (by omega), ptAt_pred_end_eq hl hj1]; simp
  have hm1_iff : m.IsTurnIndex 1 ↔ (ptAt m 2).1 = 0 := by
    rw [isTurnIndex_iff_ptAt_fst_eq m Nat.one_pos (by rw [m.length_pts_eq]; omega), Nat.sub_self,
      hm.ptAt_zero]
  split_ifs with hjlt
  · have hm2 := ptAt_two_eq hm (by omega); have hjt := hjp_iff.mpr (by simp [hm2])
    have hmt : ¬ m.IsTurnIndex 1 := by rw [hm1_iff, hm2]; decide
    simp only [gp, hp_turns, hm_turns, hjt, hmt, ↓reduceIte]; omega
  · have hm2 : ptAt m 2 = (0, 2) := by
      rw [hm.ptAt_end (n := 2) (by omega)]; ext; · rfl
      · simp only; omega
    have hjt : ¬ gp.IsTurnIndex (2 * j + 1) := by rw [hjp_iff, hm2]; decide
    have hmt : m.IsTurnIndex 1 := hm1_iff.mpr (by simp [hm2])
    simp only [gp, hp_turns, hm_turns, hjt, hmt, ↓reduceIte]; omega

private theorem gluePaths_pathAmplitude :
    -(Real.sqrt 2 : ℂ) * pathAmplitude (gluePaths hj1 hj2 hm hl) =
      if j < N - 1 then pathAmplitude m * pathAmplitude l
      else -(pathAmplitude m * pathAmplitude l) := by
  let gp := gluePaths hj1 hj2 hm hl
  have hsc_p : (gp.stepsCount : ℝ) = 2 * (N : ℝ) := by simp [gp, gluePaths]
  have hsc_m : (m.stepsCount : ℝ) = 2 * ((N - j : ℕ) : ℝ) := by exact_mod_cast hm.stepsCount_eq
  have hsc_l : (l.stepsCount : ℝ) = 2 * (j : ℝ) := by exact_mod_cast hl.stepsCount_eq
  have hturns := gluePaths_turns_relation hj1 hj2 hm hl
  change if j < N - 1 then gp.turns = l.turns + m.turns + 1 else gp.turns + 1 = l.turns + m.turns
    at hturns
  rw [pathAmplitude_def gp, pathAmplitude_def m, pathAmplitude_def l, hsc_p, hsc_m, hsc_l]
  set Rm : ℂ := (((2 : ℝ) ^ (((1 : ℝ) - 2 * ((N - j : ℕ) : ℝ)) / 2) : ℝ) : ℂ)
  set Rl : ℂ := (((2 : ℝ) ^ (((1 : ℝ) - 2 * (j : ℝ)) / 2) : ℝ) : ℂ)
  have hrpow_c : (Real.sqrt 2 : ℂ) * (((2 : ℝ) ^ (((1 : ℝ) - 2 * (N : ℝ)) / 2) : ℝ) : ℂ) =
      Rm * Rl := by
    rw [sqrt_two_eq_rpow_c, ofReal_two_rpow_add, ofReal_two_rpow_add]; congr 2
    have : ((N - j : ℕ) : ℝ) + (j : ℝ) = (N : ℝ) := by exact_mod_cast Nat.sub_add_cancel hj2.le
    linarith
  split_ifs with hjlt
  · simp only [hjlt, ↓reduceIte] at hturns; rw [hturns, pow_succ, pow_add]
    linear_combination -Complex.I * (-Complex.I) ^ l.turns * (-Complex.I) ^ m.turns *
      (-Complex.I) * hrpow_c
  · simp only [hjlt, ↓reduceIte] at hturns
    have hpow : (-Complex.I) ^ m.turns * (-Complex.I) ^ l.turns =
        (-Complex.I) ^ gp.turns * (-Complex.I) := by
      rw [← pow_add, show m.turns + l.turns = gp.turns + 1 by omega, pow_succ]
    linear_combination -Complex.I * (-Complex.I) ^ gp.turns * hrpow_c +
      Rm * Rl * Complex.I ^ 2 * hpow - Rm * Rl * Complex.I * (-Complex.I) ^ gp.turns * Complex.I_sq
end Glue

private theorem gluePaths_split_cancel {N : ℕ} {p : CheckerPath}
    (hp : IsBypassPath 0 (2 * (N : ℤ)) 0 p) (hN : 2 ≤ N) :
    gluePaths (firstReturnIdx_bounds hp hN).1 (firstReturnIdx_bounds hp hN).2
      (splitRight_isBypassPath hp hN) (splitLeft_isBypassPath hp hN) = p := by
  have hj := firstReturnIdx_bounds hp hN; refine eq_of_ptAt_eq (by
    simp only [gluePaths, mkPath_stepsCount]; have := hp.stepsCount_eq; omega) fun k hk ↦ ?_
  have hle : k ≤ 2 * N := by simp only [gluePaths, mkPath_stepsCount] at hk; exact hk
  rw [ptAt_gluePaths hj.1 hj.2 _ _ hle]
  by_cases hk0 : k = 0
  · subst hk0; rw [hp.ptAt_zero]; rfl
  · by_cases hkl : k ≤ 2 * firstReturnIdx hp hN + 1
    · rw [gluePt_left _ _ (by omega) hkl]; dsimp only [splitLeft]
      rw [ptAt_mkPath (by omega)]; simp [show k - 1 + 1 = k by omega]
    · conv_lhs => rw [show k = 2 * firstReturnIdx hp hN + (k - 2 * firstReturnIdx hp hN) by omega]
      rw [gluePt_right (splitRight_isBypassPath hp hN) (splitLeft_isBypassPath hp hN) (by omega)]
      dsimp only [splitRight]; rw [ptAt_mkPath (by omega)]
      simp [show k - 2 * firstReturnIdx hp hN ≠ 0 by omega,
        show 2 * firstReturnIdx hp hN + (k - 2 * firstReturnIdx hp hN) = k by omega]

/-! ### Quadratic recurrence for return amplitudes -/

/-- For every integer `n > 2`, the return amplitude `a(0, 2n bypass 0)` satisfies the quadratic
convolution recurrence over `2 ≤ j ≤ n - 2` with prefactor `-1 / √2`. -/
theorem bypassAmplitude_zero_two_mul_recurrence (n : ℤ) (hn : 2 < n) :
    bypassAmplitude 0 (2 * n) 0 = (-1 / (Real.sqrt 2 : ℂ)) * ∑ j ∈ Finset.Icc (2 : ℤ) (n - 2),
      bypassAmplitude 0 (2 * (n - j)) 0 * bypassAmplitude 0 (2 * j) 0 := by
  let N : ℕ := n.toNat; have hN : 3 ≤ N := by omega
  have hN2 : 2 ≤ N := by omega
  have hN_eq : (N : ℤ) = n := Int.toNat_of_nonneg (by omega)
  let S := (Finset.Icc 1 (N - 1)).sigma fun j ↦
    bypassPaths 0 (2 * ((N - j : ℕ) : ℤ)) 0 ×ˢ bypassPaths 0 (2 * (j : ℤ)) 0
  have hbij : ∑ p ∈ bypassPaths 0 (2 * (N : ℤ)) 0, -(Real.sqrt 2 : ℂ) * pathAmplitude p =
      ∑ x ∈ S, if x.1 < N - 1 then pathAmplitude x.2.1 * pathAmplitude x.2.2
        else -(pathAmplitude x.2.1 * pathAmplitude x.2.2) := by
    symm; refine Finset.sum_bij (fun x hx ↦
      have hx1 := Finset.mem_Icc.mp (Finset.mem_sigma.mp hx).1
      have hx2 := Finset.mem_product.mp (Finset.mem_sigma.mp hx).2
      gluePaths hx1.1 (by omega) ((mem_bypassPaths _ _ _ _).mp hx2.1)
        ((mem_bypassPaths _ _ _ _).mp hx2.2))
      (fun _ _ ↦ (mem_bypassPaths _ _ _ _).mpr (gluePaths_isBypassPath _ _ _ _)) ?_ ?_
      (fun _ _ ↦ (gluePaths_pathAmplitude _ _ _ _).symm)
    · rintro ⟨j₁, m₁, l₁⟩ hx₁ ⟨j₂, m₂, l₂⟩ hx₂ hglue
      simp only [S, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_product, mem_bypassPaths]
        at hx₁ hx₂
      rcases hx₁ with ⟨⟨hj₁1, _⟩, hm₁, hl₁⟩; rcases hx₂ with ⟨⟨hj₂1, _⟩, hm₂, hl₂⟩
      dsimp only at hglue; have hj_eq : j₁ = j₂ := by
        rw [← firstReturnIdx_gluePaths hj₁1 (by omega) hm₁ hl₁ hN2,
          ← firstReturnIdx_gluePaths hj₂1 (by omega) hm₂ hl₂ hN2]; congr 1
      subst hj_eq; have hl_eq : l₁ = l₂ := eq_of_ptAt_eq
        (by have := hl₁.stepsCount_eq; have := hl₂.stepsCount_eq; omega) fun r hr ↦ by
        have := hl₁.stepsCount_eq; have hpt := congrArg (ptAt · (r + 1)) hglue
        rw [ptAt_gluePaths hj₁1 (by omega) hm₁ hl₁ (by omega),
          ptAt_gluePaths hj₂1 (by omega) hm₂ hl₂ (by omega),
          gluePt_left m₁ l₁ (by omega) (by omega), gluePt_left m₂ l₂ (by omega) (by omega)] at hpt
        simpa using add_right_cancel hpt
      have hm_eq : m₁ = m₂ := eq_of_ptAt_eq
        (by have := hm₁.stepsCount_eq; have := hm₂.stepsCount_eq; omega) fun r hr ↦ by
        by_cases hr0 : r = 0
        · subst hr0; rw [hm₁.ptAt_zero, hm₂.ptAt_zero]
        · have := hm₁.stepsCount_eq; have hpt := congrArg (ptAt · (2 * j₁ + r)) hglue
          rw [ptAt_gluePaths hj₁1 (by omega) hm₁ hl₁ (by omega),
            ptAt_gluePaths hj₂1 (by omega) hm₂ hl₂ (by omega),
            gluePt_right hm₁ hl₁ (by omega), gluePt_right hm₂ hl₂ (by omega)] at hpt
          exact add_right_cancel hpt
      simp [hm_eq, hl_eq]
    · intro p hp
      have hp' := (mem_bypassPaths _ _ _ _).mp hp; have hj := firstReturnIdx_bounds hp' hN2
      refine ⟨⟨firstReturnIdx hp' hN2, splitRight hp' hN2, splitLeft hp' hN2⟩, ?_,
        gluePaths_split_cancel hp' hN2⟩
      simp only [S, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_product, mem_bypassPaths]
      exact ⟨⟨hj.1, by omega⟩, splitRight_isBypassPath hp' hN2, splitLeft_isBypassPath hp' hN2⟩
  have hprod (j : ℕ) :
      ∑ y ∈ bypassPaths 0 (2 * ((N - j : ℕ) : ℤ)) 0 ×ˢ bypassPaths 0 (2 * (j : ℤ)) 0,
        pathAmplitude y.1 * pathAmplitude y.2 =
          bypassAmplitude 0 (2 * ((N - j : ℕ) : ℤ)) 0 * bypassAmplitude 0 (2 * (j : ℤ)) 0 := by
    rw [bypassAmplitude_eq_sum_pathAmplitude, bypassAmplitude_eq_sum_pathAmplitude,
      Finset.sum_mul_sum, ← Finset.sum_product']
  have hs1 : Finset.Icc 1 (N - 1) = insert (N - 1) (insert 1 (Finset.Icc 2 (N - 2))) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hmid : (∑ j ∈ Finset.Icc 2 (N - 2),
      ∑ y ∈ bypassPaths 0 (2 * ((N - j : ℕ) : ℤ)) 0 ×ˢ bypassPaths 0 (2 * (j : ℤ)) 0,
        if j < N - 1 then pathAmplitude y.1 * pathAmplitude y.2
        else -(pathAmplitude y.1 * pathAmplitude y.2)) = ∑ j ∈ Finset.Icc 2 (N - 2),
      bypassAmplitude 0 (2 * ((N - j : ℕ) : ℤ)) 0 * bypassAmplitude 0 (2 * (j : ℤ)) 0 :=
    Finset.sum_congr rfl fun j hj ↦ by
      simp only [show j < N - 1 by have := (Finset.mem_Icc.mp hj).2; omega, ↓reduceIte, hprod]
  have hsum_eq : -(Real.sqrt 2 : ℂ) * bypassAmplitude 0 (2 * (N : ℤ)) 0 =
      ∑ j ∈ Finset.Icc 2 (N - 2),
        bypassAmplitude 0 (2 * ((N - j : ℕ) : ℤ)) 0 * bypassAmplitude 0 (2 * (j : ℤ)) 0 := by
    rw [bypassAmplitude_eq_sum_pathAmplitude, Finset.mul_sum, hbij, Finset.sum_sigma, hs1,
      Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
      Finset.sum_insert (by simp), hmid]
    simp only [lt_irrefl, show 1 < N - 1 by omega, ↓reduceIte, Finset.sum_neg_distrib]
    rw [hprod (N - 1), hprod 1, show N - (N - 1) = 1 by omega]; simp only [Nat.cast_one, mul_one]
    ring
  have hsqrt_ne : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast Real.sqrt_ne_zero'.mpr two_pos
  have hnat : bypassAmplitude 0 (2 * (N : ℤ)) 0 = (-1 / (Real.sqrt 2 : ℂ)) *
      ∑ j ∈ Finset.Icc 2 (N - 2),
        bypassAmplitude 0 (2 * ((N - j : ℕ) : ℤ)) 0 * bypassAmplitude 0 (2 * (j : ℤ)) 0 := by
    rw [← hsum_eq]; field_simp [hsqrt_ne]
  rw [← hN_eq, hnat]; congr 1
  refine Finset.sum_nbij (fun j : ℕ ↦ (j : ℤ))
    (fun j hj ↦ by rcases Finset.mem_Icc.mp hj; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    (fun _ _ _ _ hab ↦ Int.ofNat.inj hab) (fun j hj ↦ by
      rcases Finset.mem_Icc.mp hj; exact ⟨j.toNat, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
        Int.toNat_of_nonneg (by omega)⟩)
    (fun j hj ↦ by rw [Int.ofNat_sub (by have := (Finset.mem_Icc.mp hj).2; omega)])

/-- Sharpness of `2 < n` in `bypassAmplitude_zero_two_mul_recurrence` at `n = 2`. -/
theorem bypassAmplitude_zero_two_mul_recurrence_sharp_at_two :
    bypassAmplitude 0 (2 * (2 : ℤ)) 0 ≠ (-1 / (Real.sqrt 2 : ℂ)) *
      ∑ j ∈ Finset.Icc (2 : ℤ) ((2 : ℤ) - 2),
        bypassAmplitude 0 (2 * ((2 : ℤ) - j)) 0 * bypassAmplitude 0 (2 * j) 0 := by
  have hIcc : Finset.Icc (2 : ℤ) ((2 : ℤ) - 2) = ∅ := by decide
  rw [show (2 : ℤ) * 2 = 4 by norm_num, bypassAmplitude_zero_four, hIcc, Finset.sum_empty, mul_zero]
  exact one_div_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.sqrt_ne_zero'.mpr two_pos))

/-! ### Closed-form Catalan evaluation and return probabilities -/

/-- For every positive integer `k`, the return amplitude `a(0, 4k + 2 bypass 0)` vanishes. -/
theorem bypassAmplitude_zero_four_mul_add_two (k : ℕ) (hk : 0 < k) :
    bypassAmplitude 0 (4 * (k : ℤ) + 2) 0 = 0 := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    let n : ℤ := 2 * (k : ℤ) + 1
    rw [show 4 * (k : ℤ) + 2 = 2 * n by omega, bypassAmplitude_zero_two_mul_recurrence n (by omega),
      Finset.sum_eq_zero fun j hj ↦ ?_, mul_zero]
    rcases Finset.mem_Icc.mp hj with ⟨hj1, hj2⟩
    rcases Int.even_or_odd j with ⟨r, hr⟩ | ⟨r, hr⟩
    · rw [show 2 * (n - j) = 4 * (((k : ℤ) - r).toNat : ℤ) + 2 by omega,
        ih ((k : ℤ) - r).toNat (by omega) (by omega), zero_mul]
    · rw [show 2 * j = 4 * (r.toNat : ℤ) + 2 by omega, ih r.toNat (by omega) (by omega), mul_zero]

/-- Closed-form return amplitude `a(0, 4k + 4 bypass 0)` in terms of `catalan k`. -/
theorem bypassAmplitude_zero_four_mul_add_four_catalan (k : ℕ) :
    bypassAmplitude 0 (4 * (k : ℤ) + 4) 0 =
      ((-1 : ℂ) ^ k * (catalan k : ℂ)) / (((2 : ℝ) ^ (2 * (k : ℝ) + 3 / 2) : ℝ) : ℂ) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    rcases k with _ | m
    · simp only [Nat.cast_zero, mul_zero, zero_add, pow_zero, catalan_zero, Nat.cast_one, mul_one,
        bypassAmplitude_zero_four, sqrt_two_eq_rpow_c]
      rw [show (2 : ℂ) = (((2 : ℝ) ^ (1 : ℝ) : ℝ) : ℂ) by norm_num, ofReal_two_rpow_add]; norm_num
    · let n : ℤ := 2 * (m : ℤ) + 4; let e : Fin (m + 1) → ℤ := fun i ↦ 2 * (i.1 : ℤ) + 2
      rw [show 4 * ((m + 1 : ℕ) : ℤ) + 4 = 2 * n by push_cast; omega,
        bypassAmplitude_zero_two_mul_recurrence n (by omega)]
      have hsub : Finset.univ.image e ⊆ Finset.Icc (2 : ℤ) (n - 2) := fun j hj ↦ by
        rcases Finset.mem_image.mp hj with ⟨i, _, rfl⟩; have := i.2
        exact Finset.mem_Icc.mpr ⟨by dsimp only [e]; omega, by dsimp only [e, n]; omega⟩
      have hzero : ∀ j ∈ Finset.Icc (2 : ℤ) (n - 2), j ∉ Finset.univ.image e →
          bypassAmplitude 0 (2 * (n - j)) 0 * bypassAmplitude 0 (2 * j) 0 = 0 := by
        intro j hj hnotMem; rcases Finset.mem_Icc.mp hj with ⟨hj1, hj2⟩
        rcases Int.even_or_odd j with ⟨r, hr⟩ | ⟨r, hr⟩
        · exact absurd (Finset.mem_image.mpr ⟨⟨(r - 1).toNat, by omega⟩, Finset.mem_univ _,
            by dsimp only [e]; omega⟩) hnotMem
        · rw [show 2 * j = 4 * (r.toNat : ℤ) + 2 by omega,
            bypassAmplitude_zero_four_mul_add_two r.toNat (by omega), mul_zero]
      rw [← Finset.sum_subset hsub hzero, Finset.sum_image (fun i₁ _ i₂ _ h ↦ by
        ext; dsimp only [e] at h; omega)]
      let Dm : ℂ := (((2 : ℝ) ^ (2 * (m : ℝ) + 3) : ℝ) : ℂ)
      have hterm (i : Fin (m + 1)) :
          bypassAmplitude 0 (2 * (n - e i)) 0 * bypassAmplitude 0 (2 * e i) 0 =
            ((-1 : ℂ) ^ m / Dm) * ((catalan i.1 : ℂ) * (catalan (m - i.1) : ℂ)) := by
        have hi_le : i.1 ≤ m := Nat.lt_succ_iff.mp i.2
        rw [show 2 * (n - e i) = 4 * ((m - i.1 : ℕ) : ℤ) + 4 by dsimp only [n, e]; omega,
          show 2 * e i = 4 * (i.1 : ℤ) + 4 by dsimp only [e]; omega,
          ih (m - i.1) (by omega), ih i.1 i.2, div_mul_div_comm, ofReal_two_rpow_add]
        have hr : 2 * ((m - i.1 : ℕ) : ℝ) + 3 / 2 + (2 * (i.1 : ℝ) + 3 / 2) = 2 * (m : ℝ) + 3 := by
          linarith [show ((m - i.1 : ℕ) : ℝ) + i.1 = m by exact_mod_cast Nat.sub_add_cancel hi_le]
        have hpow_neg : (-1 : ℂ) ^ (m - i.1) * (-1 : ℂ) ^ i.1 = (-1 : ℂ) ^ m := by
          rw [← pow_add, Nat.sub_add_cancel hi_le]
        dsimp only [Dm]; rw [hr]
        linear_combination (catalan i.1 : ℂ) * (catalan (m - i.1) : ℂ) * Dm⁻¹ * hpow_neg
      simp only [hterm, ← Finset.mul_sum]
      have hcat : (∑ i : Fin (m + 1), (catalan i.1 : ℂ) * (catalan (m - i.1) : ℂ)) =
          (catalan (m + 1) : ℂ) := by exact_mod_cast (catalan_succ m).symm
      have hdenom : (Real.sqrt 2 : ℂ) * Dm =
          (((2 : ℝ) ^ (2 * ((m + 1 : ℕ) : ℝ) + 3 / 2) : ℝ) : ℂ) := by
        dsimp only [Dm]; rw [sqrt_two_eq_rpow_c, ofReal_two_rpow_add]; congr 2; push_cast; linarith
      have hd1 : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast Real.sqrt_ne_zero'.mpr two_pos
      have hd2 : Dm ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos two_pos _).ne'
      rw [hcat, pow_succ, ← hdenom]; field_simp [hd1, hd2]

/-- Closed-form return amplitude `a(0, 4k + 4 bypass 0)` via `(2 * k).choose k`. -/
theorem bypassAmplitude_zero_four_mul_add_four (k : ℕ) :
    bypassAmplitude 0 (4 * (k : ℤ) + 4) 0 = ((-1 : ℂ) ^ k * ((2 * k).choose k : ℂ)) /
      (((k : ℂ) + 1) * (((2 : ℝ) ^ (2 * (k : ℝ) + 3 / 2) : ℝ) : ℂ)) := by
  rw [bypassAmplitude_zero_four_mul_add_four_catalan]
  have hcat : ((k : ℂ) + 1) * (catalan k : ℂ) = ((2 * k).choose k : ℂ) := by
    exact_mod_cast (by rw [succ_mul_catalan_eq_centralBinom, Nat.centralBinom_eq_two_mul_choose] :
      (k + 1) * catalan k = (2 * k).choose k)
  rw [← hcat]; field_simp [show (k : ℂ) + 1 ≠ 0 by exact_mod_cast Nat.succ_ne_zero k]

/-- For positive `t ≠ 2` not of the form `4 * k + 4`, `a(0, t bypass 0) = 0`. -/
theorem bypassAmplitude_zero_eq_zero_of_ne (t : ℤ) (ht : 0 < t) (h2 : t ≠ 2)
    (h4 : ¬ ∃ k : ℤ, t = 4 * k + 4) : bypassAmplitude 0 t 0 = 0 := by
  by_cases hev : Even (0 + t)
  · rcases hev with ⟨n, hn⟩; simp only [zero_add] at hn
    rcases Int.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact absurd ⟨k - 1, by omega⟩ h4
    · rw [show t = 4 * (k.toNat : ℤ) + 2 by omega]
      exact bypassAmplitude_zero_four_mul_add_two k.toNat (by omega)
  · exact bypassAmplitude_eq_zero_of_not_even hev

/-- Scoped decidability of `∃ k : ℤ, t = 4 * k + 4` via divisibility modulo `4`. -/
scoped instance instDecidableExistsFourMulAddFour (t : ℤ) : Decidable (∃ k : ℤ, t = 4 * k + 4) :=
  decidable_of_iff (t % 4 = 0) ⟨fun h ↦ ⟨t / 4 - 1, by omega⟩, fun ⟨k, hk⟩ ↦ by omega⟩

/-- Complete piecewise closed-form formula for `a(0, t bypass 0)` for `t > 0`. -/
theorem ambainis_bypassAmplitude_zero (t : ℤ) (ht : 0 < t) :
    bypassAmplitude 0 t 0 = if t = 2 then 1 / (Real.sqrt 2 : ℂ)
      else if ∃ k : ℤ, t = 4 * k + 4 then
        let k : ℕ := ((t - 4) / 4).toNat
        ((-1 : ℂ) ^ k * ((2 * k).choose k : ℂ)) /
          (((k : ℂ) + 1) * (((2 : ℝ) ^ (2 * (k : ℝ) + 3 / 2) : ℝ) : ℂ))
      else 0 := by
  split_ifs with h2 h4
  · subst h2; exact bypassAmplitude_zero_two
  · rcases h4 with ⟨k₀, hk₀⟩; dsimp only
    conv_lhs => rw [show t = 4 * (((t - 4) / 4).toNat : ℤ) + 4 by omega]
    exact bypassAmplitude_zero_four_mul_add_four ((t - 4) / 4).toNat
  · exact bypassAmplitude_zero_eq_zero_of_ne t ht h2 h4

/-- Return absorption probability `P(0, 4k + 4 bypass 0) = (1 / 8) * (catalan k / 4^k)^2`. -/
theorem bypassProb_zero_four_mul_add_four (k : ℕ) :
    bypassProb 0 (4 * (k : ℤ) + 4) 0 = (1 / 8 : ℝ) * ((catalan k : ℝ) / 4 ^ k) ^ 2 := by
  rw [bypassProb_def, bypassAmplitude_zero_four_mul_add_four_catalan, norm_div, norm_mul,
    norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_natCast, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos two_pos _), div_pow]
  have hdenom : ((2 : ℝ) ^ (2 * (k : ℝ) + 3 / 2)) ^ 2 = 8 * ((4 : ℝ) ^ k) ^ 2 := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul zero_le_two,
      show (2 * (k : ℝ) + 3 / 2) * ((2 : ℕ) : ℝ) = ((4 * k + 3 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast, pow_add, pow_mul, show (2 : ℝ) ^ 4 = 4 ^ 2 by norm_num,
      ← pow_mul, mul_comm 2 k, pow_mul]; ring
  rw [hdenom, div_pow]; ring

/-- For positive `t ≠ 2` not of the form `4 * k + 4`, `P(0, t bypass 0) = 0`. -/
theorem bypassProb_zero_eq_zero_of_ne (t : ℤ) (ht : 0 < t) (h2 : t ≠ 2)
    (h4 : ¬ ∃ k : ℤ, t = 4 * k + 4) : bypassProb 0 t 0 = 0 := by
  rw [bypassProb_def, bypassAmplitude_zero_eq_zero_of_ne t ht h2 h4]; simp

end Papers.arxiv_2204_07861
