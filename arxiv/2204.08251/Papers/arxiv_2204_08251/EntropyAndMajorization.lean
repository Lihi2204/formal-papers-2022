module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, Matteo Mazzamurro, "Extremal
   entropy for graphs with given size", arXiv:2204.08251, https://arxiv.org/abs/2204.08251.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.StrictMajorization
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Fintype.EquivFin

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# First Degree-Based Graph Entropy, Majorization, and Balanced Sequences

This module formalizes the foundational analytic and majorization machinery for the first
degree-based Shannon entropy of finite simple graphs:

1. **The entropy term `f(x) = x \log x`**: `entropyTerm`, basic sign and boundary values,
   superadditivity `entropyTerm_add_lt`, strict convexity `strictConvexOn_entropyTerm` on
   `[0, ∞)`, strict monotonicity and strict concavity of `z ↦ entropyTerm (z + ℓ) - entropyTerm z`
   on `[0, ∞)` for `ℓ > 0` (`strictMonoOn_entropyTerm_add`, `strictConcaveOn_entropyDiff`), and
   discrete convexity `entropyTerm_add_one_add_sub_lt`.
2. **Degree-based graph entropy `I(G)` and help sum `h(G)`**: `degreeEntropySum`, `degreeEntropy`,
   isomorphism invariance, the identity `degreeEntropy_eq_log_sub_div` relating `I(G)` and
   `h(G)` via the handshaking lemma, and order-reversal equivalence
   `degreeEntropy_le_iff_degreeEntropySum_le`.
3. **Maximum entropy of matchings `m K_2`**: `matchingGraph`, regularity `degree_matchingGraph`,
   edge count `card_edgeFinset_matchingGraph`, vanishing help sum `degreeEntropySum_matchingGraph`,
   and global entropy maximality `degreeEntropy_le_matchingGraph`.
4. **Karamata's inequality for degree sequences**: zero-padded degree tuples `paddedDegreeTuple`,
   sum decomposition `sum_comp_paddedDegreeTuple`, and monotonicity/strict monotonicity of `h(G)`
   and `I(G)` under `TauCeti.MajorizedBy`.
5. **Balanced sequences maximizing `∑ (f(z_j + ℓ) - f(z_j))`**: real uniform maximizer
   (`sum_entropyDiff_le_uniform`, `sum_entropyDiff_eq_uniform_iff`), integer balanced sequence
   `balancedNatSeq` with majorization `majorizedBy_balancedNatSeq` and discrete optimality
   (`sum_entropyDiff_le_balanced_nat`, `sum_entropyDiff_eq_balanced_nat_iff`), and the
   counterexample `not_exists_const_nat_maximizer_witness` when `n ∤ t`.

## Main declarations

* `Papers.arxiv_2204_08251.entropyTerm`, `Papers.arxiv_2204_08251.strictConvexOn_entropyTerm`,
  `Papers.arxiv_2204_08251.strictMonoOn_entropyTerm_add`,
  `Papers.arxiv_2204_08251.strictConcaveOn_entropyDiff`,
  `Papers.arxiv_2204_08251.entropyTerm_add_one_add_sub_lt`
* `Papers.arxiv_2204_08251.degreeEntropySum`, `Papers.arxiv_2204_08251.degreeEntropy`,
  `Papers.arxiv_2204_08251.degreeEntropy_eq_log_sub_div`,
  `Papers.arxiv_2204_08251.degreeEntropy_le_iff_degreeEntropySum_le`
* `Papers.arxiv_2204_08251.matchingGraph`,
  `Papers.arxiv_2204_08251.degreeEntropy_le_matchingGraph`
* `Papers.arxiv_2204_08251.paddedDegreeTuple`,
  `Papers.arxiv_2204_08251.degreeEntropySum_le_of_majorizedBy`,
  `Papers.arxiv_2204_08251.degreeEntropySum_lt_of_majorizedBy`,
  `Papers.arxiv_2204_08251.degreeEntropy_le_of_majorizedBy`
* `Papers.arxiv_2204_08251.sum_entropyDiff_le_uniform`,
  `Papers.arxiv_2204_08251.sum_entropyDiff_eq_uniform_iff`,
  `Papers.arxiv_2204_08251.balancedNatSeq`,
  `Papers.arxiv_2204_08251.majorizedBy_balancedNatSeq`,
  `Papers.arxiv_2204_08251.sum_entropyDiff_le_balanced_nat`,
  `Papers.arxiv_2204_08251.sum_entropyDiff_eq_balanced_nat_iff`,
  `Papers.arxiv_2204_08251.not_exists_const_nat_maximizer_witness`

## Source correspondence

In `EntropyPaper1_update.tex` (`arXiv:2204.08251`):
* **Definition 1 & lines 54–62**: `degreeEntropy`, `entropyTerm`, `degreeEntropySum`,
  `degreeEntropy_eq_log_sub_div`, `degreeEntropy_le_iff_degreeEntropySum_le`.
* **Line 69 (`m K_2` maximum)**: `matchingGraph`, `degreeEntropySum_matchingGraph`,
  `degreeEntropy_le_matchingGraph`, `degreeEntropy_eq_matchingGraph_iff`.
* **Definition 3 & Theorem 4 (, lines 103–112)**: majorization and Karamata's
  inequality via `TauCeti.MajorizedBy` and `paddedDegreeTuple`.
* **Corollary 5 (, lines 115–122)**:
  `degreeEntropySum_le_of_majorizedBy`, `degreeEntropySum_lt_of_majorizedBy`,
  `degreeEntropy_le_of_majorizedBy`, `degreeEntropy_lt_of_majorizedBy`.
* **Lemma 6 (, lines 126–135)**:
  `strictConcaveOn_entropyDiff`, `sum_entropyDiff_le_uniform`, `sum_entropyDiff_eq_uniform_iff`,
  `balancedNatSeq`, `majorizedBy_balancedNatSeq`, `sum_entropyDiff_le_balanced_nat`,
  `sum_entropyDiff_eq_balanced_nat_iff`.

## Formalization Notes

In Lemma 6 (, lines 126–135), when `t` is a positive integer not
divisible by `n`, no constant natural-number tuple `(c, …, c)` sums to `t`; see
`Papers.arxiv_2204_08251.not_exists_const_nat_maximizer_witness` (for real tuples the maximizer
is `t / n`, and for natural-number tuples it is `balancedNatSeq n t`) and
`README.md#formalization-notes`.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2204_08251

/-! ### 1. Help function `f(x) = x \log x` -/

section EntropyTerm

/-- The entropy summand `f(x) = x \log x`, with the standard convention `0 \log 0 = 0`. -/
noncomputable def entropyTerm (x : ℝ) : ℝ :=
  x * Real.log x

/-- Unfolding identity for `entropyTerm`. -/
theorem entropyTerm_def (x : ℝ) : entropyTerm x = x * Real.log x := rfl

@[simp, grind =]
theorem entropyTerm_apply (x : ℝ) : entropyTerm x = x * Real.log x := rfl

/-- Boundary value `entropyTerm 0 = 0`. -/
theorem entropyTerm_zero : entropyTerm 0 = 0 := by simp

/-- Boundary value `entropyTerm 1 = 0`. -/
theorem entropyTerm_one : entropyTerm 1 = 0 := by simp

/-- Nonnegativity of `entropyTerm x` for `1 ≤ x`. -/
theorem entropyTerm_nonneg_of_one_le {x : ℝ} (hx : 1 ≤ x) : 0 ≤ entropyTerm x :=
  mul_nonneg (zero_le_one.trans hx) (Real.log_nonneg hx)

/-- Nonnegativity of `entropyTerm` on natural numbers. -/
theorem entropyTerm_nonneg_of_nat (n : ℕ) : 0 ≤ entropyTerm n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact entropyTerm_nonneg_of_one_le (Nat.one_le_cast.mpr hn)

/-- Strict positivity of `entropyTerm x` for `1 < x`. -/
theorem entropyTerm_pos_of_one_lt {x : ℝ} (hx : 1 < x) : 0 < entropyTerm x :=
  mul_pos (zero_lt_one.trans hx) (Real.log_pos hx)

/-- Characterization of natural numbers where `entropyTerm` vanishes. -/
theorem entropyTerm_nat_eq_zero_iff (n : ℕ) : entropyTerm n = 0 ↔ n = 0 ∨ n = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · by_contra hne
    push Not at hne
    exact (entropyTerm_pos_of_one_lt (Nat.one_lt_cast.mpr (by omega))).ne' h
  · rcases h with rfl | rfl <;> simp

/-- Strict superadditivity of `entropyTerm` on positive reals:
`f(x) + f(y) < f(x + y)` for `0 < x` and `0 < y`. -/
theorem entropyTerm_add_lt {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    entropyTerm x + entropyTerm y < entropyTerm (x + y) := by
  have h1 : x * Real.log x < x * Real.log (x + y) :=
    mul_lt_mul_of_pos_left (Real.log_lt_log hx (by linarith)) hx
  have h2 : y * Real.log y < y * Real.log (x + y) :=
    mul_lt_mul_of_pos_left (Real.log_lt_log hy (by linarith)) hy
  simp only [entropyTerm_apply]
  linarith

private lemma hasDerivAt_entropyTerm {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt entropyTerm (Real.log x + 1) x := by
  have h := (hasDerivAt_id x).mul (Real.hasDerivAt_log hx)
  have hval : 1 * Real.log x + x * x⁻¹ = Real.log x + 1 := by
    rw [one_mul, mul_inv_cancel₀ hx]
  exact hval ▸ h

private lemma strictConvexOn_Ioi_entropyTerm : StrictConvexOn ℝ (Set.Ioi 0) entropyTerm := by
  refine strictConvexOn_of_deriv2_pos' (convex_Ioi 0)
    Real.continuous_mul_log.continuousOn fun x hx ↦ ?_
  have hx_pos : 0 < x := hx
  have heq : deriv entropyTerm =ᶠ[nhds x] fun y ↦ Real.log y + 1 :=
    Filter.eventuallyEq_of_mem (Ioi_mem_nhds hx_pos) fun y hy ↦
      (hasDerivAt_entropyTerm (ne_of_gt hy)).deriv
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
  rw [heq.deriv_eq, ((Real.hasDerivAt_log hx_pos.ne').add_const 1).deriv]
  exact inv_pos.mpr hx_pos

private lemma entropyTerm_zero_left_lt {u a b : ℝ} (hu : 0 < u) (ha : 0 < a) (hb : 0 < b)
    (hab : a + b = 1) :
    entropyTerm (a • 0 + b • u) < a • entropyTerm 0 + b • entropyTerm u := by
  have hlogb : Real.log b < 0 := Real.log_neg hb (by linarith)
  have hterm : b * u * Real.log b < 0 := mul_neg_of_pos_of_neg (mul_pos hb hu) hlogb
  have hmul : Real.log (b * u) = Real.log b + Real.log u := Real.log_mul hb.ne' hu.ne'
  simp only [smul_eq_mul, mul_zero, zero_add, entropyTerm_apply, Real.log_zero]
  nlinarith

/-- Strict convexity of `entropyTerm` on `[0, ∞)`. -/
theorem strictConvexOn_entropyTerm : StrictConvexOn ℝ (Set.Ici 0) entropyTerm := by
  refine ⟨convex_Ici 0, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  rcases lt_or_eq_of_le hx with hx_pos | rfl
  · rcases lt_or_eq_of_le hy with hy_pos | rfl
    · exact strictConvexOn_Ioi_entropyTerm.2 hx_pos hy_pos hxy ha hb hab
    · simpa only [add_comm] using entropyTerm_zero_left_lt hx_pos hb ha (by linarith)
  · rcases lt_or_eq_of_le hy with hy_pos | rfl
    · exact entropyTerm_zero_left_lt hy_pos ha hb hab
    · exact False.elim (hxy rfl)

/-- Convexity of `entropyTerm` on `[0, ∞)`. -/
theorem convexOn_entropyTerm : ConvexOn ℝ (Set.Ici 0) entropyTerm :=
  strictConvexOn_entropyTerm.convexOn

/-- Strict monotonicity of `x ↦ entropyTerm (x + ℓ) - entropyTerm x` on `[0, ∞)` for `ℓ > 0`. -/
theorem strictMonoOn_entropyTerm_add {ℓ : ℝ} (hℓ : 0 < ℓ) :
    StrictMonoOn (fun x : ℝ ↦ entropyTerm (x + ℓ) - entropyTerm x) (Set.Ici 0) := by
  intro x hx y hy hxy
  have hmaj : TauCeti.MajorizedBy ![x + ℓ, y] ![x, y + ℓ] := by
    rw [TauCeti.majorizedBy_fin2_iff]
    refine ⟨le_min (by linarith [min_le_left x (y + ℓ)])
      (by linarith [min_le_left x (y + ℓ)]), by ring⟩
  have hne : TauCeti.decSort ![x + ℓ, y] ≠ TauCeti.decSort ![x, y + ℓ] := by
    intro heq
    have h0 := congr_fun heq 0
    rw [TauCeti.decSort_fin2, TauCeti.decSort_fin2] at h0
    simp only [Matrix.cons_val_zero] at h0
    linarith [max_lt (by linarith : x + ℓ < y + ℓ) (by linarith : y < y + ℓ),
      max_eq_right (by linarith : x ≤ y + ℓ)]
  have hy_mem : ∀ i : Fin 2, ![x, y + ℓ] i ∈ Set.Ici (0 : ℝ) := fun i ↦ by
    fin_cases i
    · exact hx
    · dsimp
      exact Set.mem_Ici.mpr (by linarith [show (0 : ℝ) ≤ y from hy])
  have hlt := hmaj.sum_comp_lt_of_strictConvexOn strictConvexOn_entropyTerm hy_mem hne
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hlt
  linarith

/-- Strict concavity of `z ↦ entropyTerm (z + ℓ) - entropyTerm z` on `[0, ∞)` for `ℓ > 0`. -/
theorem strictConcaveOn_entropyDiff {ℓ : ℝ} (hℓ : 0 < ℓ) :
    StrictConcaveOn ℝ (Set.Ici 0) (fun z : ℝ ↦ entropyTerm (z + ℓ) - entropyTerm z) := by
  set g : ℝ → ℝ := fun z ↦ entropyTerm (z + ℓ) - entropyTerm z
  have hg_cont : ContinuousOn g (Set.Ici 0) :=
    ((Real.continuous_mul_log.comp (continuous_id.add continuous_const)).sub
      Real.continuous_mul_log).continuousOn
  refine strictConcaveOn_of_deriv2_neg (convex_Ici 0) hg_cont fun x hx ↦ ?_
  rw [interior_Ici] at hx
  have hx_pos : 0 < x := hx
  have hd1 : ∀ y ∈ Set.Ioi (0 : ℝ),
      HasDerivAt g (Real.log (y + ℓ) - Real.log y) y := fun y hy ↦ by
    have hy_pos : 0 < y := hy
    have hlin : HasDerivAt (fun z : ℝ ↦ z + ℓ) 1 y := by
      simpa using (hasDerivAt_id y).add_const ℓ
    have hadd : HasDerivAt (fun z : ℝ ↦ entropyTerm (z + ℓ)) (Real.log (y + ℓ) + 1) y := by
      simpa only [Function.comp_def, mul_one] using
        (hasDerivAt_entropyTerm (by linarith : y + ℓ ≠ 0)).comp y hlin
    convert hadd.sub (hasDerivAt_entropyTerm hy_pos.ne') using 1
    ring
  have heq : deriv g =ᶠ[nhds x] fun y ↦ Real.log (y + ℓ) - Real.log y :=
    Filter.eventuallyEq_of_mem (Ioi_mem_nhds hx_pos) fun y hy ↦ (hd1 y hy).deriv
  have hd2 : HasDerivAt (fun y ↦ Real.log (y + ℓ) - Real.log y) ((x + ℓ)⁻¹ - x⁻¹) x := by
    have hlinx : HasDerivAt (fun z : ℝ ↦ z + ℓ) 1 x := by
      simpa using (hasDerivAt_id x).add_const ℓ
    have hlog1 : HasDerivAt (fun y ↦ Real.log (y + ℓ)) (x + ℓ)⁻¹ x := by
      simpa only [Function.comp_def, mul_one] using
        (Real.hasDerivAt_log (by linarith : x + ℓ ≠ 0)).comp x hlinx
    exact hlog1.sub (Real.hasDerivAt_log hx_pos.ne')
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
  rw [heq.deriv_eq, hd2.deriv]
  exact sub_neg.mpr (inv_strictAnti₀ hx_pos (by linarith))

/-- Discrete strict convexity inequality for `entropyTerm` on natural numbers:
`f(a) + f(b) < f(a + 1) + f(b - 1)` whenever `1 ≤ b ≤ a`. -/
theorem entropyTerm_add_one_add_sub_lt {a b : ℕ} (hab : b ≤ a) (hb : 1 ≤ b) :
    entropyTerm a + entropyTerm b < entropyTerm (a + 1) + entropyTerm (b - 1) := by
  have hmono := strictMonoOn_entropyTerm_add zero_lt_one
    (Nat.cast_nonneg (b - 1)) (Nat.cast_nonneg a) (Nat.cast_lt.mpr (by omega))
  dsimp only at hmono
  have hcast_b : ((b - 1 : ℕ) : ℝ) = (b : ℝ) - 1 := by rw [Nat.cast_sub hb, Nat.cast_one]
  rw [hcast_b, sub_add_cancel] at hmono
  linarith

end EntropyTerm

/-! ### 2. First degree-based graph entropy `I(G)` and help sum `h(G)` -/

section GraphEntropy

/-- The auxiliary degree-entropy sum `h(G) = ∑ v, d(v) \log d(v)` of a finite simple graph. -/
noncomputable def degreeEntropySum {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ℝ :=
  ∑ v : V, entropyTerm (G.degree v)

/-- Unfolding identity for `degreeEntropySum`. -/
theorem degreeEntropySum_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    degreeEntropySum G = ∑ v : V, entropyTerm (G.degree v) := rfl

@[simp, grind =]
theorem degreeEntropySum_eq_sum {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    degreeEntropySum G = ∑ v : V, entropyTerm (G.degree v) := rfl

/-- Graph isomorphisms preserve `degreeEntropySum`. -/
theorem degreeEntropySum_congr_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) :
    degreeEntropySum G = degreeEntropySum H := by
  simp only [degreeEntropySum_eq_sum]
  refine Fintype.sum_equiv e.toEquiv _ _ fun v ↦ ?_
  change entropyTerm (G.degree v) = entropyTerm (H.degree (e v))
  rw [e.degree_eq v]

/-- The first degree-based Shannon entropy `I(G)` of a finite simple graph `G` with `m` edges:
`I(G) = -∑ v, (d(v) / (2m)) \log (d(v) / (2m))`. -/
noncomputable def degreeEntropy {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ℝ :=
  -∑ v : V, ((G.degree v : ℝ) / (2 * (#G.edgeFinset : ℝ))) *
    Real.log ((G.degree v : ℝ) / (2 * (#G.edgeFinset : ℝ)))

/-- Unfolding identity for `degreeEntropy`. -/
theorem degreeEntropy_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    degreeEntropy G =
      -∑ v : V, ((G.degree v : ℝ) / (2 * (#G.edgeFinset : ℝ))) *
        Real.log ((G.degree v : ℝ) / (2 * (#G.edgeFinset : ℝ))) := rfl

@[simp, grind =]
theorem degreeEntropy_apply {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    degreeEntropy G =
      -∑ v : V, ((G.degree v : ℝ) / (2 * (#G.edgeFinset : ℝ))) *
        Real.log ((G.degree v : ℝ) / (2 * (#G.edgeFinset : ℝ))) := rfl

/-- Fundamental identity relating `degreeEntropy` and `degreeEntropySum` for graphs with at
least one edge: `I(G) = \log(2m) - h(G) / (2m)`. -/
theorem degreeEntropy_eq_log_sub_div {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hm : 0 < #G.edgeFinset) :
    degreeEntropy G =
      Real.log (2 * (#G.edgeFinset : ℝ)) - degreeEntropySum G / (2 * (#G.edgeFinset : ℝ)) := by
  set M : ℝ := 2 * (#G.edgeFinset : ℝ)
  have hM_ne : M ≠ 0 := (mul_pos two_pos (Nat.cast_pos.mpr hm)).ne'
  have hterm : ∀ v : V, ((G.degree v : ℝ) / M) * Real.log ((G.degree v : ℝ) / M) =
      (entropyTerm (G.degree v) - (G.degree v : ℝ) * Real.log M) / M := fun v ↦ by
    rcases Nat.eq_zero_or_pos (G.degree v) with hd0 | hdpos
    · simp [hd0]
    · rw [Real.log_div (Nat.cast_pos.mpr hdpos).ne' hM_ne, entropyTerm_apply]
      ring
  have hdeg_sum : ∑ v : V, (G.degree v : ℝ) = M := by
    simp only [M]
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  rw [degreeEntropy_def, degreeEntropySum_eq_sum]
  change -∑ v : V, ((G.degree v : ℝ) / M) * Real.log ((G.degree v : ℝ) / M) =
    Real.log M - (∑ v : V, entropyTerm (G.degree v)) / M
  simp_rw [hterm, ← sum_div, sum_sub_distrib, ← sum_mul, hdeg_sum, sub_div,
    mul_div_cancel_left₀ _ hM_ne]
  ring

/-- Graph isomorphisms preserve `degreeEntropy`. -/
theorem degreeEntropy_congr_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) :
    degreeEntropy G = degreeEntropy H := by
  simp only [degreeEntropy_apply, e.card_edgeFinset_eq]
  congr 1
  refine Fintype.sum_equiv e.toEquiv _ _ fun v ↦ ?_
  change ((G.degree v : ℝ) / (2 * (#H.edgeFinset : ℝ))) *
      Real.log ((G.degree v : ℝ) / (2 * (#H.edgeFinset : ℝ))) =
    ((H.degree (e v) : ℝ) / (2 * (#H.edgeFinset : ℝ))) *
      Real.log ((H.degree (e v) : ℝ) / (2 * (#H.edgeFinset : ℝ)))
  rw [e.degree_eq v]

/-- For graphs of the same positive size `m`, comparing `I(G)` is equivalent to reversing the
comparison on `h(G)`. -/
theorem degreeEntropy_le_iff_degreeEntropySum_le {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    {m : ℕ} (hG : #G.edgeFinset = m) (hH : #H.edgeFinset = m) (hm : 0 < m) :
    degreeEntropy G ≤ degreeEntropy H ↔ degreeEntropySum H ≤ degreeEntropySum G := by
  rw [degreeEntropy_eq_log_sub_div G (hG ▸ hm), degreeEntropy_eq_log_sub_div H (hH ▸ hm),
    hG, hH, sub_le_sub_iff_left]
  exact div_le_div_iff_of_pos_right (mul_pos two_pos (Nat.cast_pos.mpr hm))

/-- Strict order-reversal equivalence between `degreeEntropy` and `degreeEntropySum` for graphs
of the same positive size `m`. -/
theorem degreeEntropy_lt_iff_degreeEntropySum_lt {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    {m : ℕ} (hG : #G.edgeFinset = m) (hH : #H.edgeFinset = m) (hm : 0 < m) :
    degreeEntropy G < degreeEntropy H ↔ degreeEntropySum H < degreeEntropySum G := by
  rw [degreeEntropy_eq_log_sub_div G (hG ▸ hm), degreeEntropy_eq_log_sub_div H (hH ▸ hm),
    hG, hH, sub_lt_sub_iff_left]
  exact div_lt_div_iff_of_pos_right (mul_pos two_pos (Nat.cast_pos.mpr hm))

end GraphEntropy

/-! ### 3. Maximum entropy graph `m K_2` -/

section MatchingGraph

/-- The matching graph `m K_2` consisting of `m` vertex-disjoint edges on `Fin m × Fin 2`. -/
def matchingGraph (m : ℕ) : SimpleGraph (Fin m × Fin 2) where
  Adj u v := u.1 = v.1 ∧ u.2 ≠ v.2
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.2 rfl⟩

/-- Decidable adjacency instance for `matchingGraph m`. -/
instance instDecidableRelMatchingGraphAdj (m : ℕ) : DecidableRel (matchingGraph m).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u.1 = v.1 ∧ u.2 ≠ v.2))

/-- Unfolding identity for adjacency in `matchingGraph m`. -/
theorem matchingGraph_def (m : ℕ) (u v : Fin m × Fin 2) :
    (matchingGraph m).Adj u v ↔ u.1 = v.1 ∧ u.2 ≠ v.2 := Iff.rfl

@[simp, grind =]
theorem matchingGraph_adj (m : ℕ) (u v : Fin m × Fin 2) :
    (matchingGraph m).Adj u v ↔ u.1 = v.1 ∧ u.2 ≠ v.2 := Iff.rfl

@[simp]
theorem degree_matchingGraph (m : ℕ) (u : Fin m × Fin 2) :
    (matchingGraph m).degree u = 1 := by
  rw [SimpleGraph.degree_eq_one_iff_existsUnique_adj]
  refine ⟨(u.1, ⟨1 - u.2.1, by omega⟩), ⟨rfl, fun h ↦ ?_⟩, fun y hy ↦ ?_⟩
  · have hv := congrArg Fin.val h
    dsimp at hv
    omega
  · rcases hy with ⟨h1, h2⟩
    ext : 1
    · exact h1.symm
    · ext
      dsimp
      omega

@[simp]
theorem card_edgeFinset_matchingGraph (m : ℕ) : #(matchingGraph m).edgeFinset = m := by
  have hsum := (matchingGraph m).sum_degrees_eq_twice_card_edges
  simp only [degree_matchingGraph, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin,
    smul_eq_mul, mul_one] at hsum
  omega

/-- The degree-entropy sum of `matchingGraph m` vanishes. -/
theorem degreeEntropySum_matchingGraph (m : ℕ) :
    degreeEntropySum (matchingGraph m) = 0 := by
  simp [degreeEntropySum_eq_sum]

/-- Nonnegativity of `degreeEntropySum G` for every finite simple graph `G`. -/
theorem degreeEntropySum_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    0 ≤ degreeEntropySum G :=
  sum_nonneg fun v _ ↦ entropyTerm_nonneg_of_nat (G.degree v)

/-- `degreeEntropySum G = 0` iff every vertex of `G` has degree at most `1`. -/
theorem degreeEntropySum_eq_zero_iff {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    degreeEntropySum G = 0 ↔ ∀ v : V, G.degree v ≤ 1 := by
  rw [degreeEntropySum_eq_sum,
    sum_eq_zero_iff_of_nonneg fun v _ ↦ entropyTerm_nonneg_of_nat (G.degree v)]
  refine ⟨fun h v ↦ ?_, fun h v _ ↦ ?_⟩
  · have hv := (entropyTerm_nat_eq_zero_iff (G.degree v)).mp (h v (mem_univ v))
    omega
  · exact (entropyTerm_nat_eq_zero_iff (G.degree v)).mpr (by have := h v; omega)

/-- Among all graphs of positive size `m`, the matching `m K_2` maximizes `degreeEntropy`. -/
theorem degreeEntropy_le_matchingGraph {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (m : ℕ) (hm_eq : #G.edgeFinset = m) (hm : 0 < m) :
    degreeEntropy G ≤ degreeEntropy (matchingGraph m) := by
  rw [degreeEntropy_le_iff_degreeEntropySum_le hm_eq (card_edgeFinset_matchingGraph m) hm,
    degreeEntropySum_matchingGraph]
  exact degreeEntropySum_nonneg G

private lemma iso_matchingGraph_succ {W W' : Type*}
    (H : SimpleGraph W) (H' : SimpleGraph W')
    {n : ℕ} {u₀ v₀ : W} (hne0 : u₀ ≠ v₀) (hadj0 : H.Adj u₀ v₀)
    (toW' : ∀ w : W, w ≠ u₀ → w ≠ v₀ → W')
    (valW' : W' → W)
    (hnot0 : ∀ w : W', ¬ H.Adj u₀ (valW' w) ∧ ¬ H.Adj v₀ (valW' w))
    (hval_ne : ∀ w : W', valW' w ≠ u₀ ∧ valW' w ≠ v₀)
    (hto_val : ∀ w (hu : w ≠ u₀) (hv : w ≠ v₀), valW' (toW' w hu hv) = w)
    (hval_to : ∀ (w : W') (hu : valW' w ≠ u₀) (hv : valW' w ≠ v₀), toW' (valW' w) hu hv = w)
    (hadj_iff : ∀ x y : W', H'.Adj x y ↔ H.Adj (valW' x) (valW' y))
    (e' : H' ≃g matchingGraph n) :
    Nonempty (H ≃g matchingGraph (n + 1)) := by
  classical
  let toF : W → Fin (n + 1) × Fin 2 := fun w ↦
    if hu : w = u₀ then (⟨n, Nat.lt_succ_self n⟩, 0)
    else if hv : w = v₀ then (⟨n, Nat.lt_succ_self n⟩, 1)
    else ((e' (toW' w hu hv)).1.castSucc, (e' (toW' w hu hv)).2)
  let invF : Fin (n + 1) × Fin 2 → W := fun p ↦
    if hp : p.1.1 < n then valW' (e'.symm (⟨p.1.1, hp⟩, p.2))
    else if p.2 = 0 then u₀ else v₀
  have hto_u₀ : toF u₀ = (⟨n, Nat.lt_succ_self n⟩, 0) := dite_eq_left rfl
  have hto_v₀ : toF v₀ = (⟨n, Nat.lt_succ_self n⟩, 1) :=
    (dite_eq_right hne0.symm).trans (dite_eq_left rfl)
  have hto_of : ∀ (w : W) (hu : w ≠ u₀) (hv : w ≠ v₀),
      toF w = ((e' (toW' w hu hv)).1.castSucc, (e' (toW' w hu hv)).2) := fun w hu hv ↦
    (dite_eq_right hu).trans (dite_eq_right hv)
  refine ⟨{
    toFun := toF
    invFun := invF
    left_inv := fun w ↦ by
      by_cases hu : w = u₀
      · rw [hu, hto_u₀]; simp [invF]
      · by_cases hv : w = v₀
        · rw [hv, hto_v₀]; simp [invF]
        · rw [hto_of w hu hv]
          dsimp only [invF]
          have hlt : (e' (toW' w hu hv)).1.castSucc.1 < n := (e' (toW' w hu hv)).1.isLt
          rw [dite_eq_left hlt]
          have hpair : (⟨(e' (toW' w hu hv)).1.castSucc.1, hlt⟩,
              (e' (toW' w hu hv)).2) = e' (toW' w hu hv) := by ext <;> rfl
          rw [hpair, e'.symm_apply_apply, hto_val]
    right_inv := fun p ↦ by
      rcases p with ⟨⟨i, hi⟩, b⟩
      by_cases hin : i < n
      · dsimp only [invF]; rw [dite_eq_left hin]
        set w' := e'.symm (⟨i, hin⟩, b)
        rw [hto_of (valW' w') (hval_ne w').1 (hval_ne w').2, hval_to, e'.apply_symm_apply]
        ext <;> rfl
      · have hieq : i = n := by omega
        subst hieq
        rcases Fin.exists_fin_two.mp ⟨b, rfl⟩ with rfl | rfl
        · simp [invF, hto_u₀]
        · simp [invF, hto_v₀]
    map_rel_iff' {x y} := by
      change (matchingGraph (n + 1)).Adj (toF x) (toF y) ↔ H.Adj x y
      have hne_n : ∀ z : W',
          (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ≠ (e' z).1.castSucc := fun z h ↦ by
        have hv : ((⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) : ℕ) = ((e' z).1.castSucc : ℕ) :=
          congrArg Fin.val h
        dsimp at hv
        have := (e' z).1.isLt
        omega
      by_cases hxu : x = u₀
      · rw [hxu, hto_u₀]
        by_cases hyu : y = u₀
        · rw [hyu, hto_u₀, matchingGraph_adj]; simp
        · by_cases hyv : y = v₀
          · rw [hyv, hto_v₀, matchingGraph_adj]; simp [hadj0]
          · rw [hto_of y hyu hyv, matchingGraph_adj]
            have hnot_adj : ¬ H.Adj u₀ y :=
              hto_val y hyu hyv ▸ (hnot0 (toW' y hyu hyv)).1
            simp [hne_n (toW' y hyu hyv), hnot_adj]
      · by_cases hxv : x = v₀
        · rw [hxv, hto_v₀]
          by_cases hyu : y = u₀
          · rw [hyu, hto_u₀, matchingGraph_adj]; simp [hadj0.symm]
          · by_cases hyv : y = v₀
            · rw [hyv, hto_v₀, matchingGraph_adj]; simp
            · rw [hto_of y hyu hyv, matchingGraph_adj]
              have hnot_adj : ¬ H.Adj v₀ y :=
                hto_val y hyu hyv ▸ (hnot0 (toW' y hyu hyv)).2
              simp [hne_n (toW' y hyu hyv), hnot_adj]
        · by_cases hyu : y = u₀
          · rw [hyu, hto_u₀, hto_of x hxu hxv, matchingGraph_adj]
            have hadj_xy : ¬ H.Adj x u₀ := fun h ↦
              (hnot0 (toW' x hxu hxv)).1 ((hto_val x hxu hxv).symm ▸ h.symm)
            simp [(hne_n (toW' x hxu hxv)).symm, hadj_xy]
          · by_cases hyv : y = v₀
            · rw [hyv, hto_v₀, hto_of x hxu hxv, matchingGraph_adj]
              have hadj_xy : ¬ H.Adj x v₀ := fun h ↦
                (hnot0 (toW' x hxu hxv)).2 ((hto_val x hxu hxv).symm ▸ h.symm)
              simp [(hne_n (toW' x hxu hxv)).symm, hadj_xy]
            · rw [hto_of x hxu hxv, hto_of y hyu hyv, matchingGraph_adj, Fin.castSucc_inj]
              have h := e'.map_rel_iff (a := toW' x hxu hxv) (b := toW' y hyu hyv)
              rw [matchingGraph_adj, hadj_iff, hto_val, hto_val] at h
              exact h
  }⟩

private lemma iso_matchingGraph_of_degree_eq_one :
    ∀ (m : ℕ) {W : Type*} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
      (∀ w : W, H.degree w = 1) → #H.edgeFinset = m →
      Nonempty (H ≃g matchingGraph m)
  | 0, W, _, H, _, hdeg, hedge => by
    have hsum := H.sum_degrees_eq_twice_card_edges
    simp only [hdeg, sum_const, card_univ, smul_eq_mul, mul_one, hedge, mul_zero] at hsum
    have hempty : IsEmpty W := Fintype.card_eq_zero_iff.mp hsum
    exact ⟨{ toEquiv := Equiv.equivOfIsEmpty W (Fin 0 × Fin 2)
             map_rel_iff' := fun {a _} ↦ isEmptyElim a }⟩
  | n + 1, W, _, H, _, hdeg, hedge => by
    classical
    have hpos : 0 < #H.edgeFinset := by omega
    obtain ⟨e₀, he₀⟩ := card_pos.mp hpos
    rcases e₀ with ⟨u₀, v₀⟩
    have hadj0 : H.Adj u₀ v₀ := H.mem_edgeFinset.mp he₀
    have hne0 : u₀ ≠ v₀ := hadj0.ne
    have hNu₀ : H.neighborFinset u₀ = {v₀} := (eq_of_subset_of_card_le
      (singleton_subset_iff.mpr ((H.mem_neighborFinset u₀ v₀).mpr hadj0)) (by
        rw [card_singleton, H.card_neighborFinset_eq_degree, hdeg u₀])).symm
    have hNv₀ : H.neighborFinset v₀ = {u₀} := (eq_of_subset_of_card_le
      (singleton_subset_iff.mpr ((H.mem_neighborFinset v₀ u₀).mpr hadj0.symm)) (by
        rw [card_singleton, H.card_neighborFinset_eq_degree, hdeg v₀])).symm
    let W' := {w : W // w ≠ u₀ ∧ w ≠ v₀}
    let H' : SimpleGraph W' := H.induce {w : W | w ≠ u₀ ∧ w ≠ v₀}
    have hnot0 : ∀ w : W', ¬ H.Adj u₀ w.1 ∧ ¬ H.Adj v₀ w.1 := fun w ↦
      ⟨fun h ↦ w.2.2 (by
        have hm := (H.mem_neighborFinset u₀ w.1).mpr h
        rw [hNu₀, mem_singleton] at hm; exact hm),
       fun h ↦ w.2.1 (by
        have hm := (H.mem_neighborFinset v₀ w.1).mpr h
        rw [hNv₀, mem_singleton] at hm; exact hm)⟩
    have hdeg' : ∀ w : W', H'.degree w = 1 := fun w ↦ by
      rw [← H'.card_neighborFinset_eq_degree, ← hdeg w.1, ← H.card_neighborFinset_eq_degree]
      refine card_bij (fun x _ ↦ x.1)
        (fun x hx ↦ (H.mem_neighborFinset w.1 x.1).mpr ((H'.mem_neighborFinset w x).mp hx))
        (fun _ _ _ _ h ↦ Subtype.ext h) (fun x hx ↦ ?_)
      have hadj : H.Adj w.1 x := (H.mem_neighborFinset w.1 x).mp hx
      have hx_mem : x ≠ u₀ ∧ x ≠ v₀ :=
        ⟨fun h ↦ (hnot0 w).1 (h ▸ hadj.symm), fun h ↦ (hnot0 w).2 (h ▸ hadj.symm)⟩
      exact ⟨⟨x, hx_mem⟩, (H'.mem_neighborFinset w ⟨x, hx_mem⟩).mpr hadj, rfl⟩
    have hedge' : #H'.edgeFinset = n := by
      have h2H := H.sum_degrees_eq_twice_card_edges
      have h2H' := H'.sum_degrees_eq_twice_card_edges
      simp only [hdeg, hdeg', sum_const, card_univ, smul_eq_mul, mul_one, hedge] at h2H h2H'
      have hsdiff := card_sdiff_of_subset (subset_univ ({u₀, v₀} : Finset W))
      rw [card_univ, card_pair hne0] at hsdiff
      have hbij : (univ \ ({u₀, v₀} : Finset W)).card = Fintype.card W' := by
        rw [← card_univ]
        refine card_bij (fun w hw ↦ ⟨w, by
          have hnot := (mem_sdiff.mp hw).2
          rw [mem_insert, mem_singleton, not_or] at hnot
          exact hnot⟩) (fun _ _ ↦ mem_univ _) (fun _ _ _ _ h ↦ Subtype.ext_iff.mp h)
          (fun w _ ↦ ⟨w.1, mem_sdiff.mpr ⟨mem_univ _, by
            rw [mem_insert, mem_singleton, not_or]; exact w.2⟩, rfl⟩)
      omega
    obtain ⟨e'⟩ := iso_matchingGraph_of_degree_eq_one n H' hdeg' hedge'
    exact iso_matchingGraph_succ H H' hne0 hadj0
      (fun w hu hv ↦ ⟨w, ⟨hu, hv⟩⟩) Subtype.val hnot0 (fun w ↦ w.2)
      (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ Subtype.ext rfl) (fun _ _ ↦ Iff.rfl) e'

/-- Uniqueness of `m K_2` (help sum form): for a graph `G` with `m` edges,
`degreeEntropySum G = 0` iff the non-isolated induced subgraph of `G` is isomorphic to
`matchingGraph m`. -/
theorem degreeEntropySum_eq_zero_iff_iso_matchingGraph {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (m : ℕ) (hm_eq : #G.edgeFinset = m) :
    degreeEntropySum G = 0 ↔
      Nonempty (G.induce {v : V | 0 < G.degree v} ≃g matchingGraph m) := by
  classical
  have hdeg_H : ∀ u : {v : V // 0 < G.degree v},
      (G.induce {v : V | 0 < G.degree v}).degree u = G.degree u.1 := fun u ↦ by
    rw [← (G.induce {v : V | 0 < G.degree v}).card_neighborFinset_eq_degree,
      ← G.card_neighborFinset_eq_degree]
    refine card_bij (fun x _ ↦ x.1)
      (fun x hx ↦ (G.mem_neighborFinset u.1 x.1).mpr
        (((G.induce {v : V | 0 < G.degree v}).mem_neighborFinset u x).mp hx))
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun x hx ↦ ?_)
    have hadj : G.Adj u.1 x := (G.mem_neighborFinset u.1 x).mp hx
    have hx_pos : 0 < G.degree x := G.card_neighborFinset_eq_degree x ▸
      card_pos.mpr ⟨u.1, (G.mem_neighborFinset x u.1).mpr hadj.symm⟩
    exact ⟨⟨x, hx_pos⟩,
      ((G.induce {v : V | 0 < G.degree v}).mem_neighborFinset u ⟨x, hx_pos⟩).mpr hadj, rfl⟩
  have hedge_H : #(G.induce {v : V | 0 < G.degree v}).edgeFinset = m := by
    have h2G : ∑ v : V, G.degree v = 2 * m := hm_eq ▸ G.sum_degrees_eq_twice_card_edges
    have h2H : (∑ u : {v : V // 0 < G.degree v},
        (G.induce {v : V | 0 < G.degree v}).degree u) =
        2 * #(G.induce {v : V | 0 < G.degree v}).edgeFinset := by
      convert (G.induce {v : V | 0 < G.degree v}).sum_degrees_eq_twice_card_edges
    have hsum : ∑ u : {v : V // 0 < G.degree v},
        (G.induce {v : V | 0 < G.degree v}).degree u = ∑ v : V, G.degree v := by
      have h1 : ∑ u : {v : V // 0 < G.degree v},
          (G.induce {v : V | 0 < G.degree v}).degree u =
          ∑ v ∈ univ.filter (fun v : V ↦ 0 < G.degree v), G.degree v := by
        simp_rw [hdeg_H]
        exact (sum_subtype (univ.filter fun v : V ↦ 0 < G.degree v)
          (fun _ ↦ by simp) (fun v ↦ G.degree v)).symm
      have hsplit := (sum_filter_add_sum_filter_not univ
        (fun v : V ↦ 0 < G.degree v) (fun v ↦ G.degree v)).symm
      have h0 : ∑ v ∈ univ.filter (fun v : V ↦ ¬ 0 < G.degree v), G.degree v = 0 :=
        sum_eq_zero fun v hv ↦ Nat.eq_zero_of_not_pos (mem_filter.mp hv).2
      omega
    omega
  refine ⟨fun h0 ↦ ?_, fun ⟨e⟩ ↦ ?_⟩
  · have hle1 := (degreeEntropySum_eq_zero_iff G).mp h0
    have hdeg1 : ∀ u : {v : V // 0 < G.degree v},
        (G.induce {v : V | 0 < G.degree v}).degree u = 1 := fun u ↦ by
      rw [hdeg_H]; have := hle1 u.1; have := u.2; omega
    exact iso_matchingGraph_of_degree_eq_one m (G.induce {v : V | 0 < G.degree v}) hdeg1 hedge_H
  · rw [degreeEntropySum_eq_zero_iff]
    intro v
    by_cases hv : 0 < G.degree v
    · have h1 : G.degree v = 1 :=
        (hdeg_H ⟨v, hv⟩).symm.trans
          ((e.degree_eq ⟨v, hv⟩).symm.trans (degree_matchingGraph m (e ⟨v, hv⟩)))
      omega
    · exact Nat.le_of_lt (lt_of_eq_of_lt (Nat.eq_zero_of_not_pos hv) zero_lt_one)

/-- Uniqueness of `m K_2` among graphs of positive size `m`: `I(G) = I(m K_2)` iff the
non-isolated induced subgraph of `G` is isomorphic to `matchingGraph m`. -/
theorem degreeEntropy_eq_matchingGraph_iff {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (m : ℕ) (hm_eq : #G.edgeFinset = m) (hm : 0 < m) :
    degreeEntropy G = degreeEntropy (matchingGraph m) ↔
      Nonempty (G.induce {v : V | 0 < G.degree v} ≃g matchingGraph m) := by
  rw [← degreeEntropySum_eq_zero_iff_iso_matchingGraph G m hm_eq]
  have h1 : degreeEntropy G =
      Real.log (2 * (m : ℝ)) - degreeEntropySum G / (2 * (m : ℝ)) := by
    have h := degreeEntropy_eq_log_sub_div G (hm_eq ▸ hm)
    rwa [hm_eq] at h
  have h2 : degreeEntropy (matchingGraph m) = Real.log (2 * (m : ℝ)) := by
    have h := degreeEntropy_eq_log_sub_div (matchingGraph m)
      ((card_edgeFinset_matchingGraph m).symm ▸ hm)
    rw [card_edgeFinset_matchingGraph m, degreeEntropySum_matchingGraph, zero_div, sub_zero] at h
    exact h
  have hm_ne : (2 * (m : ℝ)) ≠ 0 := by positivity
  constructor
  · intro heq
    have hdiv : degreeEntropySum G / (2 * (m : ℝ)) = 0 := by linarith
    exact (div_eq_zero_iff.mp hdiv).resolve_right hm_ne
  · intro heq
    rw [h1, h2, heq, zero_div, sub_zero]

/-- Uniqueness of `m K_2` for isolated-free graphs of positive size `m`: `I(G) = I(m K_2)` iff
`G ≃g matchingGraph m`. -/
theorem degreeEntropy_eq_matchingGraph_iff_of_pos_degree {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (m : ℕ) (hm_eq : #G.edgeFinset = m)
    (hm : 0 < m) (hpos : ∀ v : V, 0 < G.degree v) :
    degreeEntropy G = degreeEntropy (matchingGraph m) ↔ Nonempty (G ≃g matchingGraph m) := by
  rw [degreeEntropy_eq_matchingGraph_iff G m hm_eq hm]
  let e₀ : G ≃g G.induce {v : V | 0 < G.degree v} :=
    { toEquiv := (Equiv.subtypeUnivEquiv hpos).symm, map_rel_iff' := Iff.rfl }
  exact ⟨fun ⟨e⟩ ↦ ⟨e₀.trans e⟩, fun ⟨e⟩ ↦ ⟨e₀.symm.trans e⟩⟩

end MatchingGraph

/-! ### 4. Majorization and Karamata's inequality for degree sequences -/

section DegreeMajorization

private lemma card_filter_fin_lt {n m : ℕ} (hm : m ≤ n) :
    #(univ.filter fun i : Fin n ↦ i.1 < m) = m := by
  have hbij : (univ.filter fun i : Fin n ↦ i.1 < m) = univ.map (Fin.castLEEmb hm) := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_map, Fin.castLEEmb_apply]
    exact ⟨fun hi ↦ ⟨⟨i, hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
  rw [hbij, card_map, card_fin]

/-- Zero-padded real degree sequence of length `N ≥ Fintype.card V` for a finite simple graph. -/
noncomputable def paddedDegreeTuple {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (N : ℕ) (hN : Fintype.card V ≤ N) : Fin N → ℝ :=
  fun i ↦ if hi : i.1 < Fintype.card V then
    (G.degree ((Fintype.equivFin V).symm ⟨(Fin.castLE hN ⟨i.1, hi⟩).1, hi⟩) : ℝ)
  else 0

/-- Unfolding identity for `paddedDegreeTuple`. -/
theorem paddedDegreeTuple_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (N : ℕ) (hN : Fintype.card V ≤ N) (i : Fin N) :
    paddedDegreeTuple G N hN i =
      if hi : i.1 < Fintype.card V then
        (G.degree ((Fintype.equivFin V).symm ⟨i.1, hi⟩) : ℝ) else 0 := rfl

@[simp, grind =]
theorem paddedDegreeTuple_apply {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (N : ℕ) (hN : Fintype.card V ≤ N) (i : Fin N) :
    paddedDegreeTuple G N hN i =
      if hi : i.1 < Fintype.card V then
        (G.degree ((Fintype.equivFin V).symm ⟨i.1, hi⟩) : ℝ) else 0 := rfl

/-- All coordinates of `paddedDegreeTuple` are nonnegative. -/
theorem paddedDegreeTuple_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (N : ℕ) (hN : Fintype.card V ≤ N) (i : Fin N) :
    0 ≤ paddedDegreeTuple G N hN i := by
  rw [paddedDegreeTuple_def]
  split_ifs
  · exact Nat.cast_nonneg _
  · exact le_rfl

/-- Sum of `φ` composed with `paddedDegreeTuple G N hN`, separating the `Fintype.card V` vertex
terms from the `N - Fintype.card V` zero-padded coordinates. -/
theorem sum_comp_paddedDegreeTuple {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (N : ℕ) (hN : Fintype.card V ≤ N) (φ : ℝ → ℝ) :
    ∑ i : Fin N, φ (paddedDegreeTuple G N hN i) =
      ∑ v : V, φ (G.degree v) + ((N - Fintype.card V : ℕ) : ℝ) * φ 0 := by
  set e := Fintype.equivFin V
  set S₁ : Finset (Fin N) := univ.filter fun i : Fin N ↦ i.1 < Fintype.card V
  set S₂ : Finset (Fin N) := univ.filter fun i : Fin N ↦ ¬ i.1 < Fintype.card V
  have hsplit := (sum_filter_add_sum_filter_not univ (fun i : Fin N ↦ i.1 < Fintype.card V)
    (fun i ↦ φ (paddedDegreeTuple G N hN i))).symm
  have hS₁ : ∑ i ∈ S₁, φ (paddedDegreeTuple G N hN i) = ∑ v : V, φ (G.degree v) := by
    refine sum_bij (fun i hi ↦ e.symm ⟨i.1, (mem_filter.mp hi).2⟩) (fun _ _ ↦ mem_univ _)
      (fun i₁ h₁ i₂ h₂ heq ↦ Fin.ext (Fin.mk.inj (e.symm.injective heq)))
      (fun v _ ↦ ⟨⟨(e v).1, lt_of_lt_of_le (e v).isLt hN⟩,
        mem_filter.mpr ⟨mem_univ _, (e v).isLt⟩, by simp⟩)
      (fun i hi ↦ by have hi' := (mem_filter.mp hi).2; rw [paddedDegreeTuple_def]; split_ifs; rfl)
  have hcard₁ : S₁.card = Fintype.card V := card_filter_fin_lt hN
  have hcard_sum : S₁.card + S₂.card = N := by
    simpa [S₁, S₂] using card_filter_add_card_filter_not
      (s := (univ : Finset (Fin N))) (p := fun i : Fin N ↦ i.1 < Fintype.card V)
  have hcard₂ : S₂.card = N - Fintype.card V := by omega
  have hS₂ : ∑ i ∈ S₂, φ (paddedDegreeTuple G N hN i) =
      ((N - Fintype.card V : ℕ) : ℝ) * φ 0 := by
    have hconst : ∑ i ∈ S₂, φ (paddedDegreeTuple G N hN i) = ∑ _i ∈ S₂, φ 0 :=
      sum_congr rfl fun i hi ↦ by
        have hnot := (mem_filter.mp hi).2
        rw [paddedDegreeTuple_def]
        split_ifs
        rfl
    rw [hconst, sum_const, hcard₂, nsmul_eq_mul]
  rw [hsplit, hS₁, hS₂]

/-- Summing `entropyTerm` over any zero-padded degree tuple recovers `degreeEntropySum`. -/
theorem sum_entropyTerm_paddedDegreeTuple {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (N : ℕ) (hN : Fintype.card V ≤ N) :
    ∑ i : Fin N, entropyTerm (paddedDegreeTuple G N hN i) = degreeEntropySum G := by
  rw [sum_comp_paddedDegreeTuple, entropyTerm_zero, mul_zero, add_zero, degreeEntropySum_eq_sum]

/-- Karamata's inequality for degree sequences: if the padded degree sequence of `G'` is
majorized by that of `G`, then `h(G') ≤ h(G)`. -/
theorem degreeEntropySum_le_of_majorizedBy {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {G' : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel G'.Adj]
    {N : ℕ} {hN : Fintype.card V ≤ N} {hN' : Fintype.card W ≤ N}
    (hmaj : TauCeti.MajorizedBy (paddedDegreeTuple G' N hN') (paddedDegreeTuple G N hN)) :
    degreeEntropySum G' ≤ degreeEntropySum G := by
  have hkar := hmaj.sum_comp_le_of_convexOn convexOn_entropyTerm
    (paddedDegreeTuple_nonneg G N hN)
  simpa only [sum_entropyTerm_paddedDegreeTuple] using hkar

/-- Strict Karamata inequality for degree sequences: if `G'` is majorized by `G` and their
sorted padded degree sequences differ, then `h(G') < h(G)`. -/
theorem degreeEntropySum_lt_of_majorizedBy {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {G' : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel G'.Adj]
    {N : ℕ} {hN : Fintype.card V ≤ N} {hN' : Fintype.card W ≤ N}
    (hmaj : TauCeti.MajorizedBy (paddedDegreeTuple G' N hN') (paddedDegreeTuple G N hN))
    (hne : TauCeti.decSort (paddedDegreeTuple G' N hN') ≠
      TauCeti.decSort (paddedDegreeTuple G N hN)) :
    degreeEntropySum G' < degreeEntropySum G := by
  have hkar := hmaj.sum_comp_lt_of_strictConvexOn strictConvexOn_entropyTerm
    (paddedDegreeTuple_nonneg G N hN) hne
  simpa only [sum_entropyTerm_paddedDegreeTuple] using hkar

/-- Entropy comparison under degree majorization: for two graphs of the same positive size `m`,
if `G'` is majorized by `G`, then `I(G) ≤ I(G')`. -/
theorem degreeEntropy_le_of_majorizedBy {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {G' : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel G'.Adj]
    {N m : ℕ} {hN : Fintype.card V ≤ N} {hN' : Fintype.card W ≤ N}
    (hG : #G.edgeFinset = m) (hG' : #G'.edgeFinset = m) (hm : 0 < m)
    (hmaj : TauCeti.MajorizedBy (paddedDegreeTuple G' N hN') (paddedDegreeTuple G N hN)) :
    degreeEntropy G ≤ degreeEntropy G' := by
  rw [degreeEntropy_le_iff_degreeEntropySum_le hG hG' hm]
  exact degreeEntropySum_le_of_majorizedBy hmaj

/-- Strict entropy comparison under degree majorization: for two graphs of the same positive size
`m`, if `G'` is majorized by `G` with distinct sorted degree tuples, then `I(G) < I(G')`. -/
theorem degreeEntropy_lt_of_majorizedBy {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {G' : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel G'.Adj]
    {N m : ℕ} {hN : Fintype.card V ≤ N} {hN' : Fintype.card W ≤ N}
    (hG : #G.edgeFinset = m) (hG' : #G'.edgeFinset = m) (hm : 0 < m)
    (hmaj : TauCeti.MajorizedBy (paddedDegreeTuple G' N hN') (paddedDegreeTuple G N hN))
    (hne : TauCeti.decSort (paddedDegreeTuple G' N hN') ≠
      TauCeti.decSort (paddedDegreeTuple G N hN)) :
    degreeEntropy G < degreeEntropy G' := by
  rw [degreeEntropy_lt_iff_degreeEntropySum_lt hG hG' hm]
  exact degreeEntropySum_lt_of_majorizedBy hmaj hne

end DegreeMajorization

/-! ### 5. Balanced sequences and discrete concavity bounds -/

section BalancedSequences

private lemma majorizedBy_uniform_real {n : ℕ} (hn : 0 < n) {t : ℝ} (z : Fin n → ℝ)
    (hz_sum : ∑ j, z j = t) :
    TauCeti.MajorizedBy (fun _ : Fin n ↦ t / n) z := by
  set u : Fin n → ℝ := fun _ ↦ t / n
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hu_anti : Antitone u := fun _ _ _ ↦ le_rfl
  rw [TauCeti.majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq]
  refine ⟨TauCeti.weaklySubmajorizedBy_def.mpr fun k ↦ ?_, ?_⟩
  · rw [← TauCeti.prefixSum_min k, ← TauCeti.prefixSum_min k (TauCeti.decSort z),
      TauCeti.decSort_eq_self_of_antitone hu_anti, TauCeti.prefixSum_def, TauCeti.prefixSum_def]
    set m := min k n
    have hm_le : m ≤ n := min_le_right k n
    have hu_sum : ∑ i ∈ univ.filter (fun i : Fin n ↦ i.1 < m), u i = (m : ℝ) * (t / n) := by
      rw [sum_const, card_filter_fin_lt hm_le, nsmul_eq_mul]
    rw [hu_sum]
    rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
    · simp [hm0]
    · set A : Finset (Fin n) := univ.filter fun i : Fin n ↦ i.1 < m
      set B : Finset (Fin n) := univ.filter fun i : Fin n ↦ ¬ i.1 < m
      set S_A : ℝ := ∑ i ∈ A, TauCeti.decSort z i
      set S_B : ℝ := ∑ i ∈ B, TauCeti.decSort z i
      have hAB_sum : S_A + S_B = t := by
        dsimp only [S_A, S_B, A, B]
        rw [sum_filter_add_sum_filter_not univ (fun i : Fin n ↦ i.1 < m)
          (TauCeti.decSort z), TauCeti.sum_decSort, hz_sum]
      have hcardA : A.card = m := card_filter_fin_lt hm_le
      have hcardAB : A.card + B.card = n := by
        simpa [A, B] using card_filter_add_card_filter_not
          (s := (univ : Finset (Fin n))) (p := fun i : Fin n ↦ i.1 < m)
      have hcardB : B.card = n - m := by omega
      set i₀ : Fin n := ⟨m - 1, by omega⟩
      have hA_lb : (m : ℝ) * TauCeti.decSort z i₀ ≤ S_A := by
        have h1 := card_nsmul_le_sum A (TauCeti.decSort z) (TauCeti.decSort z i₀) fun i hi ↦
          TauCeti.decSort_antitone z (Fin.le_def.mpr (by
            have := (mem_filter.mp hi).2; simp only [i₀]; omega))
        simpa [hcardA, nsmul_eq_mul] using h1
      have hB_ub : S_B ≤ ((n - m : ℕ) : ℝ) * TauCeti.decSort z i₀ := by
        have h1 := sum_le_card_nsmul B (TauCeti.decSort z) (TauCeti.decSort z i₀) fun i hi ↦
          TauCeti.decSort_antitone z (Fin.le_def.mpr (by
            have := (mem_filter.mp hi).2; simp only [i₀]; omega))
        simpa [hcardB, nsmul_eq_mul] using h1
      have hcross1 := mul_le_mul_of_nonneg_left hA_lb (Nat.cast_nonneg (n - m))
      have hcross2 := mul_le_mul_of_nonneg_left hB_ub (Nat.cast_nonneg m)
      have hn_eq : ((n - m : ℕ) : ℝ) + (m : ℝ) = (n : ℝ) := by
        rw [← Nat.cast_add, Nat.sub_add_cancel hm_le]
      have hmul_le : (m : ℝ) * t ≤ S_A * (n : ℝ) := by
        have h1 : (m : ℝ) * t = (m : ℝ) * S_A + (m : ℝ) * S_B := by rw [← hAB_sum]; ring
        have h2 : (m : ℝ) * (((n - m : ℕ) : ℝ) * TauCeti.decSort z i₀) =
            ((n - m : ℕ) : ℝ) * ((m : ℝ) * TauCeti.decSort z i₀) := by ring
        have h3 : S_A * (((n - m : ℕ) : ℝ) + (m : ℝ)) = S_A * (n : ℝ) := by rw [hn_eq]
        linarith
      rw [mul_div_assoc']
      exact (div_le_iff₀ (Nat.cast_pos.mpr hn)).mpr hmul_le
  · simp [u, hz_sum, mul_div_cancel₀ t hn_ne]

/-- Real uniform maximizer for `∑ j, (entropyTerm (z j + ℓ) - entropyTerm (z j))` over
nonnegative tuples `z : Fin n → ℝ` with fixed sum `t`. -/
theorem sum_entropyDiff_le_uniform {n : ℕ} (hn : 0 < n) {t ℓ : ℝ} (ht : 0 ≤ t) (hℓ : 0 < ℓ)
    (z : Fin n → ℝ) (hz_nonneg : ∀ j, 0 ≤ z j) (hz_sum : ∑ j, z j = t) :
    ∑ j, (entropyTerm (z j + ℓ) - entropyTerm (z j)) ≤
      n * (entropyTerm (t / n + ℓ) - entropyTerm (t / n)) := by
  rcases eq_or_lt_of_le ht with rfl | _ht_pos
  · have hz0 : ∀ j, z j = 0 := fun j ↦
      (sum_eq_zero_iff_of_nonneg fun i _ ↦ hz_nonneg i).mp hz_sum j (mem_univ j)
    simp [hz0]
  · have hkar := (majorizedBy_uniform_real hn z hz_sum).sum_comp_ge_of_concaveOn
      (strictConcaveOn_entropyDiff hℓ).concaveOn hz_nonneg
    have hu_sum : ∑ _j : Fin n, (entropyTerm (t / n + ℓ) - entropyTerm (t / n)) =
        n * (entropyTerm (t / n + ℓ) - entropyTerm (t / n)) := by
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact hkar.trans_eq hu_sum

/-- Equality characterization for `sum_entropyDiff_le_uniform`: equality holds iff all
coordinates `z j` equal `t / n`. -/
theorem sum_entropyDiff_eq_uniform_iff {n : ℕ} (hn : 0 < n) {t ℓ : ℝ} (ht : 0 ≤ t) (hℓ : 0 < ℓ)
    (z : Fin n → ℝ) (hz_nonneg : ∀ j, 0 ≤ z j) (hz_sum : ∑ j, z j = t) :
    ∑ j, (entropyTerm (z j + ℓ) - entropyTerm (z j)) =
      n * (entropyTerm (t / n + ℓ) - entropyTerm (t / n)) ↔ ∀ j, z j = t / n := by
  rcases eq_or_lt_of_le ht with rfl | _ht_pos
  · have hz0 : ∀ j, z j = 0 := fun j ↦
      (sum_eq_zero_iff_of_nonneg fun i _ ↦ hz_nonneg i).mp hz_sum j (mem_univ j)
    simp [hz0]
  · set u : Fin n → ℝ := fun _ ↦ t / n
    have hmaj := majorizedBy_uniform_real hn z hz_sum
    have heq_iff := hmaj.sum_comp_eq_iff_decSort_eq_of_strictConcaveOn
      (strictConcaveOn_entropyDiff hℓ) hz_nonneg
    have hu_const_sum : ∑ j : Fin n, (entropyTerm (u j + ℓ) - entropyTerm (u j)) =
        n * (entropyTerm (t / n + ℓ) - entropyTerm (t / n)) := by
      simp only [u, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [eq_comm, hu_const_sum] at heq_iff
    rw [heq_iff, eq_comm, TauCeti.decSort_eq_iff_exists_perm]
    refine ⟨fun ⟨σ, hσ⟩ j ↦ ?_, fun hz ↦ ⟨Equiv.refl _, funext hz⟩⟩
    simpa [u] using congr_fun hσ j

/-- The balanced natural-number sequence of length `n` and sum `t`, whose first `t % n` entries
equal `t / n + 1` and remaining entries equal `t / n`. -/
def balancedNatSeq (n t : ℕ) (j : Fin n) : ℕ :=
  t / n + if j.1 < t % n then 1 else 0

/-- Unfolding identity for `balancedNatSeq`. -/
theorem balancedNatSeq_def (n t : ℕ) (j : Fin n) :
    balancedNatSeq n t j = t / n + if j.1 < t % n then 1 else 0 := rfl

@[simp, grind =]
theorem balancedNatSeq_apply (n t : ℕ) (j : Fin n) :
    balancedNatSeq n t j = t / n + if j.1 < t % n then 1 else 0 := rfl

/-- `balancedNatSeq n t` is antitone (nonincreasing). -/
theorem balancedNatSeq_antitone (n t : ℕ) : Antitone (balancedNatSeq n t) := by
  intro i j hij
  simp only [balancedNatSeq_apply]
  split_ifs with hj hi1 hi2
  · exact le_rfl
  · exact False.elim (hi1 (lt_of_le_of_lt (Fin.le_def.mp hij) hj))
  · omega
  · exact le_rfl

/-- Total sum of `balancedNatSeq n t` when `0 < n`. -/
theorem sum_balancedNatSeq (n t : ℕ) (hn : 0 < n) :
    ∑ j : Fin n, balancedNatSeq n t j = t := by
  simp only [balancedNatSeq_apply, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
    smul_eq_mul, sum_boole, Nat.cast_id]
  rw [card_filter_fin_lt (Nat.mod_lt t hn).le, Nat.div_add_mod]

/-- Any two entries of `balancedNatSeq n t` differ by at most `1`. -/
theorem balancedNatSeq_sub_le_one (n t : ℕ) (i j : Fin n) :
    (balancedNatSeq n t i : ℤ) - (balancedNatSeq n t j : ℤ) ≤ 1 := by
  simp only [balancedNatSeq_apply]
  split_ifs <;> omega

private lemma sum_filter_lt_balancedNatSeq {n t m : ℕ} (hm : m ≤ n) :
    ∑ j ∈ univ.filter (fun j : Fin n ↦ j.1 < m), balancedNatSeq n t j =
      m * (t / n) + min m (t % n) := by
  simp only [balancedNatSeq_apply, sum_add_distrib, sum_const, card_filter_fin_lt hm,
    smul_eq_mul, sum_boole, Nat.cast_id]
  congr 1
  have hfilt : (univ.filter fun j : Fin n ↦ j.1 < m).filter (fun x : Fin n ↦ x.1 < t % n) =
      univ.filter fun j : Fin n ↦ j.1 < min m (t % n) := by
    ext j; simp only [mem_filter, mem_univ, true_and]; omega
  rw [hfilt, card_filter_fin_lt ((min_le_left m (t % n)).trans hm)]

private lemma prefixSum_nat_le_of_antitone {n t m : ℕ} (hn : 0 < n) (hm : m ≤ n)
    (y : Fin n → ℕ) (hy_anti : Antitone y) (hy_sum : ∑ j, y j = t) :
    ∑ j ∈ univ.filter (fun j : Fin n ↦ j.1 < m), balancedNatSeq n t j ≤
      ∑ j ∈ univ.filter (fun j : Fin n ↦ j.1 < m), y j := by
  rw [sum_filter_lt_balancedNatSeq hm]
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · simp
  · rcases eq_or_lt_of_le hm with rfl | hm_lt
    · rw [min_eq_right (Nat.mod_lt t hn).le, Nat.div_add_mod]
      rw [filter_true_of_mem fun j (_ : j ∈ univ) ↦ j.isLt, hy_sum]
    · by_contra hlt
      push Not at hlt
      set q := t / n
      set r := t % n
      have hr_lt : r < n := Nat.mod_lt t hn
      set A : Finset (Fin n) := univ.filter fun j : Fin n ↦ j.1 < m
      set B : Finset (Fin n) := univ.filter fun j : Fin n ↦ ¬ j.1 < m
      have hcardA : A.card = m := card_filter_fin_lt hm
      have hcardAB : A.card + B.card = n := by
        simpa [A, B] using card_filter_add_card_filter_not
          (s := (univ : Finset (Fin n))) (p := fun j : Fin n ↦ j.1 < m)
      have hcardB : B.card = n - m := by omega
      set i₀ : Fin n := ⟨m - 1, by omega⟩
      rcases le_or_gt (y i₀) q with hy_le | hy_gt
      · have hB_le : ∑ j ∈ B, y j ≤ (n - m) * q := by
          have h1 := sum_le_card_nsmul B y (y i₀) fun j hj ↦
            hy_anti (Fin.le_def.mpr (by have := (mem_filter.mp hj).2; simp only [i₀]; omega))
          rw [hcardB, smul_eq_mul] at h1
          exact h1.trans (Nat.mul_le_mul_left (n - m) hy_le)
        have hsum_split : ∑ j ∈ A, y j + ∑ j ∈ B, y j = t := by
          dsimp only [A, B]
          rw [sum_filter_add_sum_filter_not univ (fun j : Fin n ↦ j.1 < m) y, hy_sum]
        have ht_eq : n * q + r = t := Nat.div_add_mod t n
        have hnm : m * q + (n - m) * q = n * q := by rw [← Nat.add_mul, Nat.add_sub_of_le hm]
        omega
      · have hA_ge : m * (q + 1) ≤ ∑ j ∈ A, y j := by
          have h1 := card_nsmul_le_sum A y (q + 1) fun j hj ↦ le_trans hy_gt
            (hy_anti (Fin.le_def.mpr (by have := (mem_filter.mp hj).2; simp only [i₀]; omega)))
          simpa [hcardA, smul_eq_mul] using h1
        have hlt_m : ∑ j ∈ A, y j < m * q + m :=
          lt_of_lt_of_le hlt (Nat.add_le_add_left (min_le_left m r) (m * q))
        have hmul_eq : m * (q + 1) = m * q + m := by ring
        omega

private lemma sortDescNat_antitone {n : ℕ} (z : Fin n → ℕ) :
    Antitone (z ∘ Tuple.sortDesc (fun j ↦ (z j : ℝ))) := fun i j hij ↦ by
  have hreal : (z (Tuple.sortDesc (fun k ↦ (z k : ℝ)) j) : ℝ) ≤
      (z (Tuple.sortDesc (fun k ↦ (z k : ℝ)) i) : ℝ) := by
    simpa [TauCeti.decSort_eq_comp_sortDesc] using
      TauCeti.decSort_antitone (fun k ↦ (z k : ℝ)) hij
  exact Nat.cast_le.mp hreal

private lemma majorizedBy_balancedNatSeq_of_pos {n t : ℕ} (hn : 0 < n) (z : Fin n → ℕ)
    (hz : ∑ j : Fin n, z j = t) :
    TauCeti.MajorizedBy (fun j ↦ (balancedNatSeq n t j : ℝ)) (fun j ↦ (z j : ℝ)) := by
  set bR : Fin n → ℝ := fun j ↦ (balancedNatSeq n t j : ℝ)
  set zR : Fin n → ℝ := fun j ↦ (z j : ℝ)
  have hb_anti : Antitone bR := Nat.mono_cast.comp_antitone (balancedNatSeq_antitone n t)
  have hsum_eq : ∑ j, bR j = ∑ j, zR j := by
    have hcast_b : ∑ j, bR j = (t : ℝ) := by
      simp only [bR]; exact_mod_cast sum_balancedNatSeq n t hn
    have hcast_z : ∑ j, zR j = (t : ℝ) := by simp only [zR]; exact_mod_cast hz
    exact hcast_b.trans hcast_z.symm
  rw [TauCeti.majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq]
  refine ⟨TauCeti.weaklySubmajorizedBy_def.mpr fun k ↦ ?_, hsum_eq⟩
  rw [← TauCeti.prefixSum_min k, ← TauCeti.prefixSum_min k (TauCeti.decSort zR),
    TauCeti.decSort_eq_self_of_antitone hb_anti, TauCeti.prefixSum_def, TauCeti.prefixSum_def]
  set m := min k n
  set yNat : Fin n → ℕ := z ∘ Tuple.sortDesc zR
  have hyNat_sum : ∑ j, yNat j = t := by
    change ∑ j, z (Tuple.sortDesc zR j) = t
    rw [Equiv.sum_comp (Tuple.sortDesc zR) z, hz]
  have hnat_le := prefixSum_nat_le_of_antitone hn (min_le_right k n) yNat
    (sortDescNat_antitone z) hyNat_sum
  have hreal_le : (∑ j ∈ univ.filter (fun j : Fin n ↦ j.1 < m), bR j) ≤
      ∑ j ∈ univ.filter (fun j : Fin n ↦ j.1 < m), (yNat j : ℝ) := by
    simp only [bR]; exact_mod_cast hnat_le
  have hdec_eq : ∑ j ∈ univ.filter (fun j : Fin n ↦ j.1 < m), TauCeti.decSort zR j =
      ∑ j ∈ univ.filter (fun j : Fin n ↦ j.1 < m), (yNat j : ℝ) :=
    sum_congr rfl fun j _ ↦ by rw [TauCeti.decSort_eq_comp_sortDesc]; rfl
  exact hdec_eq ▸ hreal_le

/-- Every natural-number sequence `z : Fin n → ℕ` with sum `t` majorizes `balancedNatSeq n t`. -/
theorem majorizedBy_balancedNatSeq (n t : ℕ) (z : Fin n → ℕ) (hz : ∑ j : Fin n, z j = t) :
    TauCeti.MajorizedBy (fun j ↦ (balancedNatSeq n t j : ℝ)) (fun j ↦ (z j : ℝ)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [TauCeti.majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq]
    refine ⟨TauCeti.weaklySubmajorizedBy_def.mpr fun k ↦ ?_, by simp⟩
    simp [TauCeti.prefixSum_def]
  · exact majorizedBy_balancedNatSeq_of_pos hn z hz

/-- Discrete concavity upper bound: among all `z : Fin n → ℕ` with `∑ j, z j = t`, the sum
`∑ j, (entropyTerm (z j + ℓ) - entropyTerm (z j))` is maximized at `balancedNatSeq n t`. -/
theorem sum_entropyDiff_le_balanced_nat {n t : ℕ} (hn : 0 < n) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (z : Fin n → ℕ) (hz : ∑ j : Fin n, z j = t) :
    ∑ j : Fin n, (entropyTerm (z j + ℓ) - entropyTerm (z j)) ≤
      ∑ j : Fin n, (entropyTerm (balancedNatSeq n t j + ℓ) -
        entropyTerm (balancedNatSeq n t j)) :=
  (majorizedBy_balancedNatSeq_of_pos hn z hz).sum_comp_ge_of_concaveOn
    (strictConcaveOn_entropyDiff hℓ).concaveOn fun j ↦ Nat.cast_nonneg (z j)

private lemma antitone_near_const_eq_balancedNatSeq {n t : ℕ} (hn : 0 < n)
    (y : Fin n → ℕ) (hy_anti : Antitone y) (hy_sum : ∑ j, y j = t)
    (hdiff : ∀ i j : Fin n, (y i : ℤ) - (y j : ℤ) ≤ 1) :
    y = balancedNatSeq n t := by
  set lastIdx : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  set m₀ : ℕ := y lastIdx
  have hy_bounds : ∀ i : Fin n, y i = m₀ ∨ y i = m₀ + 1 := fun i ↦ by
    have hle : m₀ ≤ y i := hy_anti (Fin.le_def.mpr (by simp only [lastIdx]; omega))
    have hd : (y i : ℤ) - (m₀ : ℤ) ≤ 1 := hdiff i lastIdx
    omega
  set S : Finset (Fin n) := univ.filter fun i : Fin n ↦ y i = m₀ + 1
  set k : ℕ := S.card
  have hk_lt : k < n := by
    have hsub : S ⊆ univ.erase lastIdx := fun i hi ↦
      mem_erase.mpr ⟨fun h ↦ by simp only [S, mem_filter, mem_univ, true_and, m₀, h] at hi; omega,
        mem_univ i⟩
    have hle := card_le_card hsub
    rw [card_erase_of_mem (mem_univ lastIdx), card_fin] at hle
    omega
  have hS_sub : S ⊆ univ.filter (fun i : Fin n ↦ i.1 < k) := by
    intro i hi
    simp only [mem_filter, mem_univ, true_and]
    have hi_eq : y i = m₀ + 1 := (mem_filter.mp hi).2
    have hsub_le : univ.filter (fun j : Fin n ↦ j.1 ≤ i.1) ⊆ S := fun j hj ↦ by
      have hj_ge : m₀ + 1 ≤ y j := hi_eq ▸ hy_anti (Fin.le_def.mpr (mem_filter.mp hj).2)
      rcases hy_bounds j with hj0 | hj1
      · omega
      · exact mem_filter.mpr ⟨mem_univ j, hj1⟩
    have hcard_le : #(univ.filter fun j : Fin n ↦ j.1 ≤ i.1) ≤ k := card_le_card hsub_le
    have hfilt_le : (univ.filter fun j : Fin n ↦ j.1 ≤ i.1) =
        univ.filter (fun j : Fin n ↦ j.1 < i.1 + 1) := by
      ext j; simp only [mem_filter, mem_univ, true_and]; omega
    rw [hfilt_le, card_filter_fin_lt (by omega : i.1 + 1 ≤ n)] at hcard_le
    omega
  have hS_eq : S = univ.filter (fun i : Fin n ↦ i.1 < k) :=
    eq_of_subset_of_card_le hS_sub (card_filter_fin_lt hk_lt.le).le
  have hy_form : ∀ i : Fin n, y i = m₀ + if i.1 < k then 1 else 0 := fun i ↦ by
    have hik : i ∈ S ↔ i.1 < k := by rw [hS_eq]; simp
    by_cases h : i.1 < k
    · simp [(mem_filter.mp (hik.mpr h)).2, h]
    · have hiS := mt hik.mp h
      simp only [S, mem_filter, mem_univ, true_and] at hiS
      rcases hy_bounds i with hi0 | hi1 <;> simp_all
  have ht_eq : t = n * m₀ + k := by
    have hsum1 : ∑ i : Fin n, y i = ∑ i : Fin n, (m₀ + if i.1 < k then 1 else 0) :=
      sum_congr rfl fun i _ ↦ hy_form i
    rw [hy_sum, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
      sum_boole, Nat.cast_id, card_filter_fin_lt hk_lt.le] at hsum1
    exact hsum1
  have hdiv : t / n = m₀ := by rw [ht_eq, Nat.mul_add_div hn, Nat.div_eq_of_lt hk_lt, add_zero]
  have hmod : t % n = k := by rw [ht_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hk_lt]
  ext i
  rw [hy_form i, balancedNatSeq_apply, hdiv, hmod]

/-- Equality characterization for `sum_entropyDiff_le_balanced_nat`: equality holds iff all
entries `z i` and `z j` differ by at most `1`. -/
theorem sum_entropyDiff_eq_balanced_nat_iff {n t : ℕ} (hn : 0 < n) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (z : Fin n → ℕ) (hz : ∑ j : Fin n, z j = t) :
    ∑ j : Fin n, (entropyTerm (z j + ℓ) - entropyTerm (z j)) =
      ∑ j : Fin n, (entropyTerm (balancedNatSeq n t j + ℓ) -
        entropyTerm (balancedNatSeq n t j)) ↔
      ∀ i j : Fin n, (z i : ℤ) - (z j : ℤ) ≤ 1 := by
  set bR : Fin n → ℝ := fun j ↦ (balancedNatSeq n t j : ℝ)
  set zR : Fin n → ℝ := fun j ↦ (z j : ℝ)
  have hmaj := majorizedBy_balancedNatSeq_of_pos hn z hz
  have heq_iff := hmaj.sum_comp_eq_iff_decSort_eq_of_strictConcaveOn
    (strictConcaveOn_entropyDiff hℓ) fun j ↦ Nat.cast_nonneg (z j)
  rw [eq_comm] at heq_iff
  rw [heq_iff]
  have hb_anti : Antitone bR := Nat.mono_cast.comp_antitone (balancedNatSeq_antitone n t)
  rw [TauCeti.decSort_eq_self_of_antitone hb_anti]
  refine ⟨fun hdec i j ↦ ?_, fun hdiff ↦ ?_⟩
  · have hdec' : TauCeti.decSort zR = TauCeti.decSort bR := by
      rw [TauCeti.decSort_eq_self_of_antitone hb_anti]; exact hdec.symm
    rcases TauCeti.decSort_eq_iff_exists_perm.mp hdec' with ⟨σ, hσ⟩
    rw [Nat.cast_injective (congr_fun hσ i), Nat.cast_injective (congr_fun hσ j)]
    exact balancedNatSeq_sub_le_one n t (σ i) (σ j)
  · set σ := Tuple.sortDesc zR
    set yNat : Fin n → ℕ := z ∘ σ
    have hyNat_sum : ∑ j, yNat j = t := by
      change ∑ j, z (σ j) = t; rw [Equiv.sum_comp σ z, hz]
    have hyNat_eq : yNat = balancedNatSeq n t :=
      antitone_near_const_eq_balancedNatSeq hn yNat (sortDescNat_antitone z) hyNat_sum
        fun i j ↦ hdiff (σ i) (σ j)
    ext j
    have h1 : TauCeti.decSort zR j = (yNat j : ℝ) := by
      rw [TauCeti.decSort_eq_comp_sortDesc]; rfl
    rw [h1, hyNat_eq]

/-- Counterexample witness at `n = 2, t = 1, ℓ = 1` showing that when `n ∤ t`, no constant
natural-number tuple `fun _ ↦ c` satisfies `∑ j : Fin 2, c = 1` or achieves the feasible
integer maximum `2 * Real.log 2 > 0` attained by `![1, 0]`. -/
theorem not_exists_const_nat_maximizer_witness :
    (∀ c : ℕ, ∑ j : Fin 2, Function.const (Fin 2) c j ≠ 1) ∧
    (∑ j : Fin 2, (![1, 0] : Fin 2 → ℕ) j = 1) ∧
    (∑ j : Fin 2,
      (entropyTerm (((![1, 0] : Fin 2 → ℕ) j : ℝ) + 1) -
        entropyTerm ((![1, 0] : Fin 2 → ℕ) j : ℝ)) = 2 * Real.log 2) ∧
    (0 < 2 * Real.log 2) ∧
    (∑ j : Fin 2,
      (entropyTerm ((Function.const (Fin 2) (0 : ℕ) j : ℝ) + 1) -
        entropyTerm (Function.const (Fin 2) (0 : ℕ) j : ℝ)) = 0) ∧
    (∀ c : ℕ,
      ∑ j : Fin 2, (entropyTerm ((Function.const (Fin 2) c j : ℝ) + 1) -
        entropyTerm (Function.const (Fin 2) c j : ℝ)) ≠ 2 * Real.log 2) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨fun c ↦ by simp, by decide, ?_, mul_pos two_pos hlog2, ?_, fun c ↦ ?_⟩
  · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_one,
      Nat.cast_zero, zero_add, entropyTerm_apply, Real.log_one, mul_zero, Real.log_zero,
      sub_self, add_zero]
    norm_num
  · simp only [Fin.sum_univ_two, Function.const_apply, Nat.cast_zero, zero_add, entropyTerm_one,
      entropyTerm_zero, sub_self, add_zero]
  · simp only [Fin.sum_univ_two, Function.const_apply]
    rcases Nat.eq_zero_or_pos c with rfl | hc
    · simp only [Nat.cast_zero, zero_add, entropyTerm_one, entropyTerm_zero, sub_self, add_zero]
      linarith
    · have h1c : (1 : ℝ) ≤ c := Nat.one_le_cast.mpr hc
      have hmono := (strictMonoOn_entropyTerm_add zero_lt_one).monotoneOn
        zero_le_one (zero_le_one.trans h1c) h1c
      have hg1 : entropyTerm ((1 : ℝ) + 1) - entropyTerm 1 = 2 * Real.log 2 := by
        simp only [entropyTerm_apply]; norm_num
      linarith

end BalancedSequences

end Papers.arxiv_2204_08251
