module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, Matteo Mazzamurro,
   "Resolution of Yan's conjecture on entropy of graphs", arXiv:2205.03357,
   https://arxiv.org/abs/2205.03357. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Papers.arxiv_2205_03357.Defs

/-!
# Shifted Entropy Potential and First-Difference Calculus

Analytic properties of `shiftedMulLog c x = (x + c) * Real.log (x + c)` and its unit backward
difference `deltaShiftedMulLog c x = shiftedMulLog c x - shiftedMulLog c (x - 1)` in
`namespace Papers.arxiv_2205_03357`.
-/

public section

open scoped Topology

namespace Papers.arxiv_2205_03357

section ShiftedMulLog

/-- For every `c : ℝ`, `shiftedMulLog c` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_shiftedMulLog (c : ℝ) : Continuous (shiftedMulLog c) := by
  have heq : shiftedMulLog c = fun x : ℝ ↦ (x + c) * Real.log (x + c) :=
    funext (shiftedMulLog_def c)
  rw [heq]
  exact Real.continuous_mul_log.comp (continuous_id.add continuous_const)

/-- Away from `x + c = 0`, `shiftedMulLog c` has derivative `Real.log (x + c) + 1` at `x`. -/
theorem hasDerivAt_shiftedMulLog {c x : ℝ} (hx : x + c ≠ 0) :
    HasDerivAt (shiftedMulLog c) (Real.log (x + c) + 1) x := by
  have heq : shiftedMulLog c = fun y : ℝ ↦ (y + c) * Real.log (y + c) :=
    funext (shiftedMulLog_def c)
  rw [heq]
  have h := (Real.hasDerivAt_mul_log hx).comp x ((hasDerivAt_id x).add_const c)
  simpa only [Function.comp_def, id_eq, mul_one] using h

/-- For every `c : ℝ`, `shiftedMulLog c` is strictly convex on `Set.Ici (-c)`. -/
theorem strictConvexOn_shiftedMulLog (c : ℝ) :
    StrictConvexOn ℝ (Set.Ici (-c)) (shiftedMulLog c) := by
  have h := Real.strictConvexOn_mul_log.translate_left c
  have hset : (fun z : ℝ ↦ c + z) ⁻¹' Set.Ici (0 : ℝ) = Set.Ici (-c) := by
    ext z
    simp only [Set.mem_preimage, Set.mem_Ici]
    exact ⟨fun hz ↦ by linarith, fun hz ↦ by linarith⟩
  have hfn : (fun x : ℝ ↦ x * Real.log x) ∘ (fun z ↦ z + c) = shiftedMulLog c := by
    ext z
    simp only [Function.comp_def, shiftedMulLog_def]
  rwa [hset, hfn] at h

/-- When `0 ≤ c`, `shiftedMulLog c` is strictly convex on `Set.Ici (0 : ℝ)`. -/
theorem strictConvexOn_shiftedMulLog_nonneg {c : ℝ} (hc : 0 ≤ c) :
    StrictConvexOn ℝ (Set.Ici (0 : ℝ)) (shiftedMulLog c) :=
  (strictConvexOn_shiftedMulLog c).subset (Set.Ici_subset_Ici.2 (neg_nonpos.2 hc))
    (convex_Ici 0)

/-- When `0 ≤ c`, `shiftedMulLog c` is convex on `Set.Ici (0 : ℝ)`. -/
theorem convexOn_shiftedMulLog_nonneg {c : ℝ} (hc : 0 ≤ c) :
    ConvexOn ℝ (Set.Ici (0 : ℝ)) (shiftedMulLog c) :=
  (strictConvexOn_shiftedMulLog_nonneg hc).convexOn

end ShiftedMulLog

section StrictConvexTransfer

private lemma strictConvexOn_add_lt_add_of_sum_eq {f : ℝ → ℝ} {s : Set ℝ}
    (hf : StrictConvexOn ℝ s f) {x y a b : ℝ} (hx : x ∈ s) (hy : y ∈ s)
    (hxa : x < a) (hay : a < y) (hab : a + b = x + y) :
    f a + f b < f x + f y := by
  have hxy : x ≠ y := (hxa.trans hay).ne
  have hden : 0 < y - x := sub_pos.mpr (hxa.trans hay)
  have hp : 0 < (a - x) / (y - x) := div_pos (sub_pos.mpr hxa) hden
  have hq : 0 < (y - a) / (y - x) := div_pos (sub_pos.mpr hay) hden
  have hpq : (a - x) / (y - x) + (y - a) / (y - x) = 1 := by
    field_simp
    ring
  have h1 := hf.2 hx hy hxy hq hp (by linarith)
  have h2 := hf.2 hx hy hxy hp hq hpq
  have ha : (y - a) / (y - x) * x + (a - x) / (y - x) * y = a := by
    field_simp
    ring
  have hb : (a - x) / (y - x) * x + (y - a) / (y - x) * y = b := by
    field_simp
    linear_combination -hab * (y - x)
  simp_rw [smul_eq_mul] at h1 h2
  rw [ha] at h1
  rw [hb] at h2
  have hsum := add_lt_add h1 h2
  have hfx : (y - a) / (y - x) * f x + (a - x) / (y - x) * f x = f x := by
    rw [← add_mul, add_comm ((y - a) / (y - x)), hpq, one_mul]
  have hfy : (a - x) / (y - x) * f y + (y - a) / (y - x) * f y = f y := by
    rw [← add_mul, hpq, one_mul]
  linarith

/-- For a strictly convex function `f` on `s : Set ℝ`, moving two ordered points `b ≤ a` one unit
apart strictly increases `f a + f b`, provided `b - 1 ∈ s` and `a + 1 ∈ s`. -/
theorem strictConvexOn_add_one_add_sub_one_lt {f : ℝ → ℝ} {s : Set ℝ}
    (hf : StrictConvexOn ℝ s f) {a b : ℝ} (ha_mem : a + 1 ∈ s) (hb_mem : b - 1 ∈ s)
    (hba : b ≤ a) :
    f a + f b < f (a + 1) + f (b - 1) := by
  have h := strictConvexOn_add_lt_add_of_sum_eq hf hb_mem ha_mem (by linarith) (by linarith)
    (by ring : b + a = (b - 1) + (a + 1))
  linarith

/-- For a strictly convex function `f` on `s : Set ℝ` with `0 ∈ s` and `a + b ∈ s`, positive
terms `0 < a` and `0 < b` satisfy `f a + f b < f (a + b) + f 0`. -/
theorem strictConvexOn_add_lt_add_zero {f : ℝ → ℝ} {s : Set ℝ}
    (hf : StrictConvexOn ℝ s f) {a b : ℝ} (h0 : (0 : ℝ) ∈ s) (hab_mem : a + b ∈ s)
    (ha : 0 < a) (hb : 0 < b) :
    f a + f b < f (a + b) + f 0 := by
  have h := strictConvexOn_add_lt_add_of_sum_eq hf h0 hab_mem ha (by linarith)
    (by ring : a + b = 0 + (a + b))
  linarith

/-- For a strictly convex function `f` on `[0, ∞)` and `0 ≤ a < b, c` with `b + c = a + d`,
`f b + f c < f a + f d`. -/
theorem strictConvexOn_sum_lt_of_spread {f : ℝ → ℝ} (hf : StrictConvexOn ℝ (Set.Ici 0) f)
    {a b c d : ℝ} (ha : 0 ≤ a) (hab : a < b) (hac : a < c) (heq : b + c = a + d) :
    f b + f c < f a + f d :=
  strictConvexOn_add_lt_add_of_sum_eq hf ha (ha.trans (by linarith : a ≤ d)) hab (by linarith) heq

/-- Specialization of `strictConvexOn_add_one_add_sub_one_lt` to `shiftedMulLog c` on
`Set.Ici (-c)` under the domain condition `1 - c ≤ b`. -/
theorem shiftedMulLog_add_one_add_sub_one_lt {c a b : ℝ} (hb : 1 - c ≤ b) (hba : b ≤ a) :
    shiftedMulLog c a + shiftedMulLog c b <
      shiftedMulLog c (a + 1) + shiftedMulLog c (b - 1) :=
  strictConvexOn_add_one_add_sub_one_lt (strictConvexOn_shiftedMulLog c)
    (by change -c ≤ a + 1; linarith) (by change -c ≤ b - 1; linarith) hba

/-- Specialization of `strictConvexOn_add_one_add_sub_one_lt` to `shiftedMulLog c` for `0 ≤ c`
and `1 ≤ b`. -/
theorem shiftedMulLog_add_one_add_sub_one_lt_nonneg {c a b : ℝ} (hc : 0 ≤ c) (hb : 1 ≤ b)
    (hba : b ≤ a) :
    shiftedMulLog c a + shiftedMulLog c b <
      shiftedMulLog c (a + 1) + shiftedMulLog c (b - 1) :=
  shiftedMulLog_add_one_add_sub_one_lt (by linarith) hba

/-- Specialization of `strictConvexOn_add_lt_add_zero` to `shiftedMulLog c` for `0 ≤ c` and
positive arguments `0 < a`, `0 < b`. -/
theorem shiftedMulLog_add_lt_add_zero {c a b : ℝ} (hc : 0 ≤ c) (ha : 0 < a) (hb : 0 < b) :
    shiftedMulLog c a + shiftedMulLog c b < shiftedMulLog c (a + b) + shiftedMulLog c 0 :=
  strictConvexOn_add_lt_add_zero (strictConvexOn_shiftedMulLog_nonneg hc)
    (Set.mem_Ici.mpr le_rfl) (by change (0 : ℝ) ≤ a + b; linarith) ha hb

end StrictConvexTransfer

section DeltaShiftedMulLog

/-- For every `c : ℝ`, `deltaShiftedMulLog c` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_deltaShiftedMulLog (c : ℝ) : Continuous (deltaShiftedMulLog c) := by
  have heq : deltaShiftedMulLog c = fun x : ℝ ↦ shiftedMulLog c x - shiftedMulLog c (x - 1) :=
    funext (deltaShiftedMulLog_def c)
  rw [heq]
  exact (continuous_shiftedMulLog c).sub
    ((continuous_shiftedMulLog c).comp (continuous_id.sub continuous_const))

/-- Integral representation `Δ_c(x) = 1 + ∫ t in (x + c - 1)..(x + c), Real.log t`. -/
theorem deltaShiftedMulLog_eq_one_add_integral (c x : ℝ) :
    deltaShiftedMulLog c x = 1 + ∫ t in (x + c - 1)..(x + c), Real.log t := by
  rw [deltaShiftedMulLog_def, shiftedMulLog_def, shiftedMulLog_def, integral_log]
  rw [show x - 1 + c = x + c - 1 by ring]
  ring

/-- Shifted integral representation `Δ_c(x) = 1 + ∫ t in (c - 1)..c, Real.log (t + x)`. -/
theorem deltaShiftedMulLog_eq_one_add_integral_shift (c x : ℝ) :
    deltaShiftedMulLog c x = 1 + ∫ t in (c - 1)..c, Real.log (t + x) := by
  rw [deltaShiftedMulLog_eq_one_add_integral, intervalIntegral.integral_comp_add_right Real.log x]
  rw [show c - 1 + x = x + c - 1 by ring, show c + x = x + c by ring]

/-- Away from `x + c = 0` and `x + c - 1 = 0`, `deltaShiftedMulLog c` has derivative
`Real.log (x + c) - Real.log (x + c - 1)` at `x`. -/
theorem hasDerivAt_deltaShiftedMulLog {c x : ℝ} (h1 : x + c ≠ 0) (h2 : x + c - 1 ≠ 0) :
    HasDerivAt (deltaShiftedMulLog c) (Real.log (x + c) - Real.log (x + c - 1)) x := by
  have heq : deltaShiftedMulLog c = fun y : ℝ ↦ shiftedMulLog c y - shiftedMulLog c (y - 1) :=
    funext (deltaShiftedMulLog_def c)
  rw [heq]
  have h2' : (x - 1) + c ≠ 0 := by
    intro h
    apply h2
    linarith
  have hd1 := hasDerivAt_shiftedMulLog h1
  have hd2 := (hasDerivAt_shiftedMulLog h2').comp x ((hasDerivAt_id x).sub_const 1)
  have hsub := hd1.fun_sub hd2
  have harg : (x - 1) + c = x + c - 1 := by ring
  simpa only [Function.comp_def, id_eq, mul_one, harg, add_sub_add_right_eq_sub] using hsub

/-- For every `c : ℝ`, `deltaShiftedMulLog c` is strictly increasing on `Set.Ici (1 - c)`. -/
theorem strictMonoOn_deltaShiftedMulLog (c : ℝ) :
    StrictMonoOn (deltaShiftedMulLog c) (Set.Ici (1 - c)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici (1 - c))
    (continuous_deltaShiftedMulLog c).continuousOn fun x hx ↦ ?_
  rw [interior_Ici, Set.mem_Ioi] at hx
  have h1 : 0 < x + c := by linarith
  have h2 : 0 < x + c - 1 := by linarith
  have hd := hasDerivAt_deltaShiftedMulLog h1.ne' h2.ne'
  rw [hd.deriv, sub_pos]
  exact Real.log_lt_log h2 (by linarith)

/-- When `1 ≤ c`, `deltaShiftedMulLog c` is strictly increasing on `Set.Ici (0 : ℝ)`. -/
theorem strictMonoOn_deltaShiftedMulLog_nonneg {c : ℝ} (hc : 1 ≤ c) :
    StrictMonoOn (deltaShiftedMulLog c) (Set.Ici (0 : ℝ)) :=
  (strictMonoOn_deltaShiftedMulLog c).mono (Set.Ici_subset_Ici.2 (by linarith))

private lemma hasDerivAt_deltaShiftedMulLog_deriv {c x : ℝ} (hx : x ∈ Set.Ioi (1 - c)) :
    HasDerivAt (deriv (deltaShiftedMulLog c)) (1 / (x + c) - 1 / (x + c - 1)) x := by
  have hx1 : 0 < x + c := by
    rw [Set.mem_Ioi] at hx
    linarith
  have hx2 : 0 < x + c - 1 := by
    rw [Set.mem_Ioi] at hx
    linarith
  have hd_log1 : HasDerivAt (fun y : ℝ ↦ Real.log (y + c)) (1 / (x + c)) x :=
    ((hasDerivAt_id x).add_const c).log hx1.ne'
  have hd_log2 : HasDerivAt (fun y : ℝ ↦ Real.log (y + c - 1)) (1 / (x + c - 1)) x :=
    (((hasDerivAt_id x).add_const c).sub_const 1).log hx2.ne'
  have heq : deriv (deltaShiftedMulLog c) =ᶠ[𝓝 x]
      fun y ↦ Real.log (y + c) - Real.log (y + c - 1) := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
    rw [Set.mem_Ioi] at hy
    exact (hasDerivAt_deltaShiftedMulLog (by linarith) (by linarith)).deriv
  exact (hd_log1.sub hd_log2).congr_of_eventuallyEq heq

/-- For every `c : ℝ`, `deltaShiftedMulLog c` is strictly concave on `Set.Ici (1 - c)`. -/
theorem strictConcaveOn_deltaShiftedMulLog (c : ℝ) :
    StrictConcaveOn ℝ (Set.Ici (1 - c)) (deltaShiftedMulLog c) := by
  refine strictConcaveOn_of_deriv2_neg (convex_Ici (1 - c))
    (continuous_deltaShiftedMulLog c).continuousOn fun x hx ↦ ?_
  rw [interior_Ici] at hx
  have hd2 := hasDerivAt_deltaShiftedMulLog_deriv hx
  rw [Function.iterate_succ_apply', Function.iterate_one, hd2.deriv, sub_neg]
  rw [Set.mem_Ioi] at hx
  exact one_div_lt_one_div_of_lt (by linarith) (by linarith)

/-- For every `c : ℝ`, `deltaShiftedMulLog c` is concave on `Set.Ici (1 - c)`. -/
theorem concaveOn_deltaShiftedMulLog (c : ℝ) :
    ConcaveOn ℝ (Set.Ici (1 - c)) (deltaShiftedMulLog c) :=
  (strictConcaveOn_deltaShiftedMulLog c).concaveOn

/-- When `1 ≤ c`, `deltaShiftedMulLog c` is concave on `Set.Ici (0 : ℝ)`. -/
theorem concaveOn_deltaShiftedMulLog_nonneg {c : ℝ} (hc : 1 ≤ c) :
    ConcaveOn ℝ (Set.Ici (0 : ℝ)) (deltaShiftedMulLog c) :=
  (concaveOn_deltaShiftedMulLog c).subset (Set.Ici_subset_Ici.2 (by linarith)) (convex_Ici 0)

/-- For every `c : ℝ` and `0 < s`, the forward difference
`x ↦ deltaShiftedMulLog c (x + s) - deltaShiftedMulLog c x` is strictly antitone on
`Set.Ici (1 - c)`. -/
theorem strictAntiOn_deltaShiftedMulLog_add_sub {c s : ℝ} (hs : 0 < s) :
    StrictAntiOn (fun x ↦ deltaShiftedMulLog c (x + s) - deltaShiftedMulLog c x)
      (Set.Ici (1 - c)) := by
  intro x hx y hy hxy
  have hy_mem : y + s ∈ Set.Ici (1 - c) := by
    change 1 - c ≤ y + s
    have : 1 - c ≤ y := hy
    linarith
  have h := strictConvexOn_add_lt_add_of_sum_eq (strictConcaveOn_deltaShiftedMulLog c).neg
    hx hy_mem hxy (by linarith) (by ring : y + (x + s) = x + (y + s))
  change -deltaShiftedMulLog c y + -deltaShiftedMulLog c (x + s) <
    -deltaShiftedMulLog c x + -deltaShiftedMulLog c (y + s) at h
  linarith

end DeltaShiftedMulLog

end Papers.arxiv_2205_03357
