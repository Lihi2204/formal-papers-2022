module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zulkarnain, H. Susanto, C. G. Antonopoulos,
   "Energy-recurrence Breakdown and Chaos in Disordered Fermi-Pasta-Ulam-Tsingou Lattices",
   arXiv:2212.05644, https://arxiv.org/abs/2212.05644v1, DOI:
   https://doi.org/10.1016/j.chaos.2022.112850. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_05644.NormalModes

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Lowest-Mode Sinusoidal Initial Data and Certified Energy Enclosures

Formalization of the lowest-mode sinusoidal initial datum `\eqref{initxi}`, its equivalence with
the single-mode normal-coordinate excitation, vanishing of the cubic nonlinearity by palindrome
anti-symmetry, exact `α`-independent initial energy formula, strict monotonicity in lattice size
`N`, and certified energy enclosures for `N = 4, 8, 16, 32, 64` (lines 163–189 and line 582) from
Zulkarnain, H. Susanto, and C. G. Antonopoulos (`arXiv:2212.05644v1`).

## Main declarations

* `Papers.arxiv_2212_05644.fputSineInit`,
  `Papers.arxiv_2212_05644.fputSineInit_eq_discreteSineMode`,
  `Papers.arxiv_2212_05644.toNormalMode_fputSineInit_zero`,
  `Papers.arxiv_2212_05644.toNormalMode_fputSineInit_ne_zero`,
  `Papers.arxiv_2212_05644.fromNormalMode_eq_fputSineInit`,
  `Papers.arxiv_2212_05644.fromNormalMode_eq_fputSineInit_iff`: sinusoidal lowest-mode datum
  and exact DST-I modal representation.
* `Papers.arxiv_2212_05644.bondStretch_fputSineInit_rev`,
  `Papers.arxiv_2212_05644.fputNonlinearPotential_fputSineInit`,
  `Papers.arxiv_2212_05644.fputHamiltonian_fputSineInit`,
  `Papers.arxiv_2212_05644.fputHamiltonian_fputSineInit_strictAnti`: anti-symmetric cubic
  vanishing, `α`-independent energy formula, and strict decrease in `N`.
* `Papers.arxiv_2212_05644.fputHamiltonian_fputSineInit_bounds_table`: certified numerical energy
  enclosures for `N = 4, 8, 16, 32, 64` (lines 169 and 582).

## Source correspondence

* `fput_csf_arXiv.tex`, lines 163–189 and line 582:
  * `\eqref{initxi}`: `fputSineInit`, `toNormalMode_fputSineInit_zero`,
    `toNormalMode_fputSineInit_ne_zero`, `fromNormalMode_eq_fputSineInit`.
  * Lines 169 and 582: `fputHamiltonian_fputSineInit`, `fputHamiltonian_fputSineInit_strictAnti`,
    `fputHamiltonian_fputSineInit_bounds_table`.

## Formalization Notes

* Line 165 (`\eqref{initxi}`): minor typographical index slip (`\sin(\pi i / (N + 1))` for
  `j = 1, …, N`, where `i` stands for `j`); `fputSineInit` indexes uniformly by `j`.
* Line 582 vs line 169: for `N = 64`, `65 * sin(π / 130)^2 ≈ 0.0379526` lies in
  `(0.03795, 0.03796)` (rounding to `0.03795` on line 169, whereas line 582 prints `0.0379` by
  truncation rather than rounding to `0.0380`).
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2212_05644

/-! ### 1. Lowest-Mode Sinusoidal Initial Condition and Exact Energy Formula -/

section InitialCondition

/-- Lowest-mode sinusoidal initial displacement `x_j = sin(((j + 1) π) / (N + 1))` for
`j : Fin N`. -/
noncomputable def fputSineInit (N : ℕ) : Fin N → ℝ :=
  fun j ↦ Real.sin (((j.1 + 1 : ℝ) * Real.pi) / ((N : ℝ) + 1))

/-- Definitional unfolding of `fputSineInit`. -/
theorem fputSineInit_def (N : ℕ) :
    fputSineInit N = fun j ↦ Real.sin (((j.1 + 1 : ℝ) * Real.pi) / ((N : ℝ) + 1)) :=
  rfl

/-- Component formula for `fputSineInit`. -/
@[simp, grind =]
theorem fputSineInit_apply (N : ℕ) (j : Fin N) :
    fputSineInit N j = Real.sin (((j.1 + 1 : ℝ) * Real.pi) / ((N : ℝ) + 1)) :=
  rfl

/-- For `N > 0`, `fputSineInit N` coincides with the `0`-th discrete sine mode
`Matrix.discreteSineMode N ⟨0, hN⟩`. -/
theorem fputSineInit_eq_discreteSineMode {N : ℕ} (hN : 0 < N) :
    fputSineInit N = Matrix.discreteSineMode N ⟨0, hN⟩ := by
  ext j
  simp only [fputSineInit_apply, Matrix.discreteSineMode_apply, zero_add, mul_one]
  push_cast
  rfl

private lemma toNormalMode_fputSineInit_eq_dot {N : ℕ} (hN : 0 < N) (k : Fin N) :
    toNormalMode (fputSineInit N) k =
      Real.sqrt (2 / ((N : ℝ) + 1)) *
        dotProduct (Matrix.discreteSineMode N k) (Matrix.discreteSineMode N ⟨0, hN⟩) := by
  rw [toNormalMode_apply, fputSineInit_eq_discreteSineMode hN, Matrix.mulVec, dotProduct,
    dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsym : Matrix.dstOneMatrix N k j =
      Real.sqrt (2 / ((N : ℝ) + 1)) * Matrix.discreteSineMode N k j := by
    rw [← (Matrix.isSymm_dstOneMatrix N).apply k j, Matrix.dstOneMatrix_apply]
  rw [hsym, mul_assoc]

/-- First normal-mode coordinate of `fputSineInit N` equals `√((N + 1) / 2)`. -/
theorem toNormalMode_fputSineInit_zero {N : ℕ} (hN : 0 < N) :
    toNormalMode (fputSineInit N) ⟨0, hN⟩ = Real.sqrt (((N : ℝ) + 1) / 2) := by
  rw [toNormalMode_fputSineInit_eq_dot hN, Matrix.dotProduct_discreteSineMode_self]
  have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  symm
  rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), mul_pow,
    Real.sq_sqrt (by positivity)]
  field_simp

/-- All higher normal-mode coordinates (`k ≠ 0`) of `fputSineInit N` vanish. -/
theorem toNormalMode_fputSineInit_ne_zero {N : ℕ} (hN : 0 < N) {k : Fin N}
    (hk : k ≠ ⟨0, hN⟩) : toNormalMode (fputSineInit N) k = 0 := by
  rw [toNormalMode_fputSineInit_eq_dot hN, Matrix.dotProduct_discreteSineMode_eq_zero hk, mul_zero]

/-- Conversely, exciting only mode `0` with amplitude `√((N + 1) / 2)` recovers `fputSineInit N`
in real space. -/
theorem fromNormalMode_eq_fputSineInit {N : ℕ} (hN : 0 < N) {Q : Fin N → ℝ}
    (hQ0 : Q ⟨0, hN⟩ = Real.sqrt (((N : ℝ) + 1) / 2))
    (hQk : ∀ k, k ≠ ⟨0, hN⟩ → Q k = 0) :
    fromNormalMode Q = fputSineInit N := by
  have hQ : Q = toNormalMode (fputSineInit N) := by
    ext k
    by_cases hk : k = ⟨0, hN⟩
    · subst hk; rw [hQ0, toNormalMode_fputSineInit_zero hN]
    · rw [hQk k hk, toNormalMode_fputSineInit_ne_zero hN hk]
  rw [hQ, fromNormalMode_toNormalMode]

/-- Exact bidirectional equivalence between `fromNormalMode Q = fputSineInit N` and the
single-mode normal-coordinate datum. -/
theorem fromNormalMode_eq_fputSineInit_iff {N : ℕ} (hN : 0 < N) (Q : Fin N → ℝ) :
    fromNormalMode Q = fputSineInit N ↔
      Q ⟨0, hN⟩ = Real.sqrt (((N : ℝ) + 1) / 2) ∧ ∀ k, k ≠ ⟨0, hN⟩ → Q k = 0 := by
  constructor
  · intro h
    have hQ : Q = toNormalMode (fputSineInit N) := by
      rw [← h, toNormalMode_fromNormalMode]
    rw [hQ]
    exact ⟨toNormalMode_fputSineInit_zero hN, fun k hk ↦ toNormalMode_fputSineInit_ne_zero hN hk⟩
  · rintro ⟨hQ0, hQk⟩
    exact fromNormalMode_eq_fputSineInit hN hQ0 hQk

private lemma padDisp_fputSineInit {N r : ℕ} (hr : r ≤ N + 1) :
    padDisp (fputSineInit N) r = Real.sin ((r : ℝ) * Real.pi / ((N : ℝ) + 1)) := by
  rcases eq_or_lt_of_le hr with rfl | hlt
  · rw [padDisp_succ_self]
    have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
    have harg : (((N + 1 : ℕ) : ℝ) * Real.pi) / ((N : ℝ) + 1) = Real.pi := by
      push_cast; field_simp
    rw [harg, Real.sin_pi]
  · cases r with
    | zero => simp
    | succ r' =>
      have hr' : r' < N := by omega
      have hfin := padDisp_succ_fin (fputSineInit N) ⟨r', hr'⟩
      simpa only [fputSineInit_apply, Nat.cast_add, Nat.cast_one] using hfin

/-- Palindrome anti-symmetry of bond stretches for `fputSineInit N`: reversing the bond index
negates the stretch. -/
theorem bondStretch_fputSineInit_rev {N : ℕ} (j : Fin (N + 1)) :
    bondStretch (fputSineInit N) j.rev = -bondStretch (fputSineInit N) j := by
  rw [bondStretch_apply, bondStretch_apply]
  have h1 : j.rev.1 + 1 ≤ N + 1 := j.rev.isLt
  have h2 : j.rev.1 ≤ N + 1 := j.rev.isLt.le
  have h3 : j.1 + 1 ≤ N + 1 := j.isLt
  have h4 : j.1 ≤ N + 1 := j.isLt.le
  rw [padDisp_fputSineInit h1, padDisp_fputSineInit h2,
    padDisp_fputSineInit h3, padDisp_fputSineInit h4]
  have hsym : ∀ k : ℕ, k ≤ N + 1 →
      Real.sin ((((N + 1 - k : ℕ) : ℝ) * Real.pi) / ((N : ℝ) + 1)) =
        Real.sin (((k : ℝ) * Real.pi) / ((N : ℝ) + 1)) := fun k hk ↦ by
    have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
    have hcast : ((N + 1 - k : ℕ) : ℝ) = (N : ℝ) + 1 - (k : ℝ) := by
      rw [Nat.cast_sub hk]
      push_cast
      ring
    have harg : (((N + 1 - k : ℕ) : ℝ) * Real.pi) / ((N : ℝ) + 1) =
        Real.pi - ((k : ℝ) * Real.pi) / ((N : ℝ) + 1) := by
      rw [hcast]; field_simp
    rw [harg, Real.sin_pi_sub]
  have hrev1 : j.rev.1 + 1 = N + 1 - j.1 := by simp [Fin.val_rev]; omega
  have hrev2 : j.rev.1 = N + 1 - (j.1 + 1) := by simp [Fin.val_rev]
  rw [hrev1, hrev2, hsym j.1 h4, hsym (j.1 + 1) h3]
  ring

/-- Vanishing of the cubic nonlinear potential on the lowest-mode sinusoidal datum `fputSineInit N`
for every `α : ℝ`. -/
theorem fputNonlinearPotential_fputSineInit {N : ℕ} (α : ℝ) :
    fputNonlinearPotential α (fputSineInit N) = 0 := by
  rw [fputNonlinearPotential_apply]
  set S : ℝ := ∑ j : Fin (N + 1), (bondStretch (fputSineInit N) j) ^ 3
  have hrev : S = -S := by
    calc S
        = ∑ j : Fin (N + 1), (bondStretch (fputSineInit N) j.rev) ^ 3 := by
          symm
          exact Equiv.sum_comp (Equiv.ofBijective Fin.rev Fin.rev_involutive.bijective)
            fun j ↦ (bondStretch (fputSineInit N) j) ^ 3
      _ = ∑ j : Fin (N + 1), -(bondStretch (fputSineInit N) j) ^ 3 := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [bondStretch_fputSineInit_rev]
          ring
      _ = -S := Finset.sum_neg_distrib _
  have hS : S = 0 := by linarith
  rw [hS, mul_zero]

/-- **Initial energy independent of `α`**: for `N > 0`, the FPUT-`α` Hamiltonian at
`(fputSineInit N, 0)` equals `(N + 1) * sin(π / (2(N + 1)))^2` for all `α : ℝ`. -/
theorem fputHamiltonian_fputSineInit {N : ℕ} (hN : 0 < N) (α : ℝ) :
    fputHamiltonian α (fputSineInit N) 0 =
      ((N : ℝ) + 1) * (Real.sin (Real.pi / (2 * ((N : ℝ) + 1)))) ^ 2 := by
  let Q : Fin N → ℝ := toNormalMode (fputSineInit N)
  have hx : fromNormalMode Q = fputSineInit N := fromNormalMode_toNormalMode _
  have hp : fromNormalMode (0 : Fin N → ℝ) = 0 := by
    simp [fromNormalMode_def]
  rw [← hx, ← hp, fputHamiltonian_fromNormalMode, hx, fputNonlinearPotential_fputSineInit, add_zero]
  rw [Finset.sum_eq_single ⟨0, hN⟩]
  · simp only [fputModeEnergy_apply, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_add]
    have hQ0 : Q ⟨0, hN⟩ = Real.sqrt (((N : ℝ) + 1) / 2) := toNormalMode_fputSineInit_zero hN
    have hsq : (Q ⟨0, hN⟩) ^ 2 = ((N : ℝ) + 1) / 2 := by
      rw [hQ0, Real.sq_sqrt (by positivity)]
    rw [hsq, fputFreq_apply]
    simp only [Nat.cast_zero, zero_add, one_mul]
    ring
  · intro k _ hk
    dsimp only [Q]
    rw [fputModeEnergy_apply, Pi.zero_apply, toNormalMode_fputSineInit_ne_zero hN hk]
    ring
  · intro abs
    exact (abs (Finset.mem_univ _)).elim

/-! ### 2. Certified Taylor Bounds and Monotonicity of Initial Energies -/

private lemma cos_lt_taylor4 {x : ℝ} (hx : 0 < x) :
    Real.cos x < 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  let f : ℝ → ℝ := fun t ↦ (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t
  let f' : ℝ → ℝ := fun t ↦ Real.sin t - (t - t ^ 3 / 6)
  have hmono : StrictMonoOn f (Set.Ici 0) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 0) (f' := f') ?_ ?_ ?_
    · exact (((continuousOn_const.sub (continuousOn_pow 2 |>.div_const 2)).add
        (continuousOn_pow 4 |>.div_const 24)).sub Real.continuous_cos.continuousOn)
    · intro t _
      have hp : HasDerivAt (fun s : ℝ ↦ 1 - s ^ 2 / 2 + s ^ 4 / 24) (-t + t ^ 3 / 6) t := by
        have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
          convert (hasDerivAt_pow 2 t).div_const 2 using 1; ring
        have h4 : HasDerivAt (fun s : ℝ ↦ s ^ 4 / 24) (t ^ 3 / 6) t := by
          convert (hasDerivAt_pow 4 t).div_const 24 using 1; ring
        convert ((hasDerivAt_const t (1 : ℝ)).sub h2).add h4 using 1; ring
      exact (hp.sub (Real.hasDerivAt_cos t)).congr_deriv (by dsimp [f']; ring)
        |>.hasDerivWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      exact sub_pos.mpr (Real.sin_gt_sub_cube ht)
  have h0 : f 0 < f x := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx.le) hx
  simp only [f, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, sub_zero,
    add_zero, Real.cos_zero, sub_self] at h0
  linarith

private lemma sin_lt_taylor5 {x : ℝ} (hx : 0 < x) :
    Real.sin x < x - x ^ 3 / 6 + x ^ 5 / 120 := by
  let f : ℝ → ℝ := fun t ↦ (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t
  let f' : ℝ → ℝ := fun t ↦ (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t
  have hmono : StrictMonoOn f (Set.Ici 0) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 0) (f' := f') ?_ ?_ ?_
    · exact (((continuousOn_id.sub (continuousOn_pow 3 |>.div_const 6)).add
        (continuousOn_pow 5 |>.div_const 120)).sub Real.continuous_sin.continuousOn)
    · intro t _
      have hp : HasDerivAt (fun s : ℝ ↦ s - s ^ 3 / 6 + s ^ 5 / 120)
          (1 - t ^ 2 / 2 + t ^ 4 / 24) t := by
        have h3 : HasDerivAt (fun s : ℝ ↦ s ^ 3 / 6) (t ^ 2 / 2) t := by
          convert (hasDerivAt_pow 3 t).div_const 6 using 1; ring
        have h5 : HasDerivAt (fun s : ℝ ↦ s ^ 5 / 120) (t ^ 4 / 24) t := by
          convert (hasDerivAt_pow 5 t).div_const 120 using 1; ring
        exact ((hasDerivAt_id t).sub h3).add h5
      exact (hp.sub (Real.hasDerivAt_sin t)).hasDerivWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      exact sub_pos.mpr (cos_lt_taylor4 ht)
  have h0 : f 0 < f x := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx.le) hx
  simp only [f, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    add_zero, Real.sin_zero, sub_self] at h0
  linarith

private lemma sin_gt_taylor7 {x : ℝ} (hx : 0 < x) :
    x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 < Real.sin x := by
  let c : ℝ → ℝ := fun t ↦ Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720)
  let c' : ℝ → ℝ := fun t ↦ (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t
  have hc : ∀ t : ℝ, 0 < t → 0 < c t := fun t ht ↦ by
    have hmono : StrictMonoOn c (Set.Ici 0) := by
      refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 0) (f' := c') ?_ ?_ ?_
      · exact (Real.continuous_cos.continuousOn.sub (((continuousOn_const.sub
          (continuousOn_pow 2 |>.div_const 2)).add (continuousOn_pow 4 |>.div_const 24)).sub
          (continuousOn_pow 6 |>.div_const 720)))
      · intro s _
        have hp : HasDerivAt (fun u : ℝ ↦ 1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720)
            (-s + s ^ 3 / 6 - s ^ 5 / 120) s := by
          have h2 : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) s s := by
            convert (hasDerivAt_pow 2 s).div_const 2 using 1; ring
          have h4 : HasDerivAt (fun u : ℝ ↦ u ^ 4 / 24) (s ^ 3 / 6) s := by
            convert (hasDerivAt_pow 4 s).div_const 24 using 1; ring
          have h6 : HasDerivAt (fun u : ℝ ↦ u ^ 6 / 720) (s ^ 5 / 120) s := by
            convert (hasDerivAt_pow 6 s).div_const 720 using 1; ring
          convert (((hasDerivAt_const s (1 : ℝ)).sub h2).add h4).sub h6 using 1; ring
        exact ((Real.hasDerivAt_cos s).sub hp).congr_deriv (by dsimp [c']; ring)
          |>.hasDerivWithinAt
      · intro s hs
        rw [interior_Ici] at hs
        exact sub_pos.mpr (sin_lt_taylor5 hs)
    have h0 : c 0 < c t := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht.le) ht
    simpa [c] using h0
  let sfun : ℝ → ℝ := fun t ↦ Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040)
  have hmono : StrictMonoOn sfun (Set.Ici 0) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 0)
      (f' := fun t ↦ Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720)) ?_ ?_ ?_
    · exact (Real.continuous_sin.continuousOn.sub (((continuousOn_id.sub
        (continuousOn_pow 3 |>.div_const 6)).add (continuousOn_pow 5 |>.div_const 120)).sub
        (continuousOn_pow 7 |>.div_const 5040)))
    · intro t _
      have hp : HasDerivAt (fun u : ℝ ↦ u - u ^ 3 / 6 + u ^ 5 / 120 - u ^ 7 / 5040)
          (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720) t := by
        have h3 : HasDerivAt (fun u : ℝ ↦ u ^ 3 / 6) (t ^ 2 / 2) t := by
          convert (hasDerivAt_pow 3 t).div_const 6 using 1; ring
        have h5 : HasDerivAt (fun u : ℝ ↦ u ^ 5 / 120) (t ^ 4 / 24) t := by
          convert (hasDerivAt_pow 5 t).div_const 120 using 1; ring
        have h7 : HasDerivAt (fun u : ℝ ↦ u ^ 7 / 5040) (t ^ 6 / 720) t := by
          convert (hasDerivAt_pow 7 t).div_const 5040 using 1; ring
        exact (((hasDerivAt_id t).sub h3).add h5).sub h7
      exact ((Real.hasDerivAt_sin t).sub hp).hasDerivWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      exact hc t ht
  have h0 : sfun 0 < sfun x := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx.le) hx
  simpa [sfun] using h0

private lemma sine_init_energy_bracket {N : ℕ} (hN : 4 ≤ N) {lo hi : ℝ}
    (hlo_le : lo ≤ ((3.141592 : ℝ) / (2 * ((N : ℝ) + 1)) -
        ((3.141592 : ℝ) / (2 * ((N : ℝ) + 1))) ^ 3 / 6 +
        ((3.141592 : ℝ) / (2 * ((N : ℝ) + 1))) ^ 5 / 120 -
        ((3.141592 : ℝ) / (2 * ((N : ℝ) + 1))) ^ 7 / 5040) ^ 2 * ((N : ℝ) + 1))
    (hhi_ge : ((3.141593 : ℝ) / (2 * ((N : ℝ) + 1)) -
        ((3.141593 : ℝ) / (2 * ((N : ℝ) + 1))) ^ 3 / 6 +
        ((3.141593 : ℝ) / (2 * ((N : ℝ) + 1))) ^ 5 / 120) ^ 2 * ((N : ℝ) + 1) ≤ hi) :
    ∀ α : ℝ, lo < fputHamiltonian α (fputSineInit N) 0 ∧
      fputHamiltonian α (fputSineInit N) 0 < hi := fun α ↦ by
  have hN0 : 0 < N := by omega
  rw [fputHamiltonian_fputSineInit hN0 α]
  have hN5 : (5 : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast (by omega : 5 ≤ N + 1)
  let x : ℝ := Real.pi / (2 * ((N : ℝ) + 1))
  let xL : ℝ := 3.141592 / (2 * ((N : ℝ) + 1))
  let xU : ℝ := 3.141593 / (2 * ((N : ℝ) + 1))
  have hxL_pos : 0 < xL := by dsimp [xL]; positivity
  have hxL_lt : xL < x := div_lt_div_of_pos_right Real.pi_gt_d6 (by positivity)
  have hx_lt_xU : x < xU := div_lt_div_of_pos_right Real.pi_lt_d6 (by positivity)
  have hxU_lt_one : xU < 1 := by dsimp [xU]; rw [div_lt_one (by positivity)]; linarith
  have hp_mono : ∀ {a b : ℝ}, 0 < a → a < b → b < 1 →
      (a - a ^ 3 / 6 + a ^ 5 / 120 - a ^ 7 / 5040) <
        (b - b ^ 3 / 6 + b ^ 5 / 120 - b ^ 7 / 5040) := by
    intro a b ha hab hb
    let g : ℝ → ℝ := fun t ↦ t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040
    let g' : ℝ → ℝ := fun t ↦ 1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720
    have hm : StrictMonoOn g (Set.Icc a b) := by
      refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc a b) (f' := g') ?_ ?_ ?_
      · exact (((continuousOn_id.sub (continuousOn_pow 3 |>.div_const 6)).add
          (continuousOn_pow 5 |>.div_const 120)).sub (continuousOn_pow 7 |>.div_const 5040))
      · intro t _
        have h3 : HasDerivAt (fun u : ℝ ↦ u ^ 3 / 6) (t ^ 2 / 2) t := by
          convert (hasDerivAt_pow 3 t).div_const 6 using 1; ring
        have h5 : HasDerivAt (fun u : ℝ ↦ u ^ 5 / 120) (t ^ 4 / 24) t := by
          convert (hasDerivAt_pow 5 t).div_const 120 using 1; ring
        have h7 : HasDerivAt (fun u : ℝ ↦ u ^ 7 / 5040) (t ^ 6 / 720) t := by
          convert (hasDerivAt_pow 7 t).div_const 5040 using 1; ring
        exact ((((hasDerivAt_id t).sub h3).add h5).sub h7).hasDerivWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have ht0 : 0 ≤ t := ha.le.trans ht.1.le
        have ht1 : t ≤ 1 := ht.2.le.trans hb.le
        dsimp [g']
        have h1 : 0 < 1 - t ^ 2 / 2 := by nlinarith
        have h2 : 0 ≤ t ^ 4 / 24 - t ^ 6 / 720 := by
          rw [show t ^ 4 / 24 - t ^ 6 / 720 = (t ^ 4 / 24) * (1 - t ^ 2 / 30) by ring]
          exact mul_nonneg (by positivity) (by nlinarith)
        linarith
    exact hm (Set.left_mem_Icc.mpr hab.le) (Set.right_mem_Icc.mpr hab.le) hab
  have hp5_mono : ∀ {a b : ℝ}, 0 < a → a < b → b < 1 →
      (a - a ^ 3 / 6 + a ^ 5 / 120) < (b - b ^ 3 / 6 + b ^ 5 / 120) := by
    intro a b ha hab hb
    let g : ℝ → ℝ := fun t ↦ t - t ^ 3 / 6 + t ^ 5 / 120
    let g' : ℝ → ℝ := fun t ↦ 1 - t ^ 2 / 2 + t ^ 4 / 24
    have hm : StrictMonoOn g (Set.Icc a b) := by
      refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc a b) (f' := g') ?_ ?_ ?_
      · exact ((continuousOn_id.sub (continuousOn_pow 3 |>.div_const 6)).add
          (continuousOn_pow 5 |>.div_const 120))
      · intro t _
        have h3 : HasDerivAt (fun u : ℝ ↦ u ^ 3 / 6) (t ^ 2 / 2) t := by
          convert (hasDerivAt_pow 3 t).div_const 6 using 1; ring
        have h5 : HasDerivAt (fun u : ℝ ↦ u ^ 5 / 120) (t ^ 4 / 24) t := by
          convert (hasDerivAt_pow 5 t).div_const 120 using 1; ring
        exact (((hasDerivAt_id t).sub h3).add h5).hasDerivWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have ht1 : t ≤ 1 := ht.2.le.trans hb.le
        have ht0 : 0 ≤ t := ha.le.trans ht.1.le
        dsimp [g']
        nlinarith [sq_nonneg t, pow_nonneg ht0 4]
    exact hm (Set.left_mem_Icc.mpr hab.le) (Set.right_mem_Icc.mpr hab.le) hab
  have hs_lo : xL - xL ^ 3 / 6 + xL ^ 5 / 120 - xL ^ 7 / 5040 < Real.sin x :=
    (hp_mono hxL_pos hxL_lt (hx_lt_xU.trans hxU_lt_one)).trans
      (sin_gt_taylor7 (hxL_pos.trans hxL_lt))
  have hs_hi : Real.sin x < xU - xU ^ 3 / 6 + xU ^ 5 / 120 :=
    (sin_lt_taylor5 (hxL_pos.trans hxL_lt)).trans
      (hp5_mono (hxL_pos.trans hxL_lt) hx_lt_xU hxU_lt_one)
  have hL_pos : 0 < xL - xL ^ 3 / 6 + xL ^ 5 / 120 - xL ^ 7 / 5040 := by
    have hxL1 : xL ≤ 1 := (hxL_lt.trans hx_lt_xU |>.trans hxU_lt_one).le
    have h1 : 0 < xL * (1 - xL ^ 2 / 6) := mul_pos hxL_pos (by nlinarith)
    have h2 : 0 ≤ (xL ^ 5 / 120) * (1 - xL ^ 2 / 42) := by
      exact mul_nonneg (by positivity) (by nlinarith)
    linarith [show xL - xL ^ 3 / 6 + xL ^ 5 / 120 - xL ^ 7 / 5040 =
      xL * (1 - xL ^ 2 / 6) + (xL ^ 5 / 120) * (1 - xL ^ 2 / 42) by ring]
  have hsin_pos : 0 < Real.sin x := hL_pos.trans hs_lo
  have hsq_lo : (xL - xL ^ 3 / 6 + xL ^ 5 / 120 - xL ^ 7 / 5040) ^ 2 < Real.sin x ^ 2 := by
    nlinarith
  have hsq_hi : Real.sin x ^ 2 < (xU - xU ^ 3 / 6 + xU ^ 5 / 120) ^ 2 := by nlinarith
  have h_lo_strict : ((N : ℝ) + 1) * (xL - xL ^ 3 / 6 + xL ^ 5 / 120 - xL ^ 7 / 5040) ^ 2 <
      ((N : ℝ) + 1) * Real.sin x ^ 2 := by nlinarith
  have h_hi_strict : ((N : ℝ) + 1) * Real.sin x ^ 2 <
      ((N : ℝ) + 1) * (xU - xU ^ 3 / 6 + xU ^ 5 / 120) ^ 2 := by nlinarith
  have hlo' : lo < ((N : ℝ) + 1) * Real.sin x ^ 2 := by
    dsimp only [xL] at h_lo_strict
    linarith
  have hhi' : ((N : ℝ) + 1) * Real.sin x ^ 2 < hi := by
    dsimp only [xU] at h_hi_strict
    linarith
  exact ⟨hlo', hhi'⟩

/-- Strict monotonicity of the lowest-mode sinusoidal initial energy: increasing `N ≥ 1` strictly
decreases `fputHamiltonian α (fputSineInit N) 0` (matching the monotone sequence in line 582). -/
theorem fputHamiltonian_fputSineInit_strictAnti {M N : ℕ} (hM : 1 ≤ M) (hMN : M < N) (α : ℝ) :
    fputHamiltonian α (fputSineInit N) 0 < fputHamiltonian α (fputSineInit M) 0 := by
  have hM0 : 0 < M := by omega
  have hN0 : 0 < N := by omega
  rw [fputHamiltonian_fputSineInit hN0 α, fputHamiltonian_fputSineInit hM0 α]
  let g : ℝ → ℝ := fun u ↦ u * (Real.sin (Real.pi / (2 * u))) ^ 2
  let g' : ℝ → ℝ := fun u ↦
    (Real.sin (Real.pi / (2 * u))) ^ 2 - (Real.pi / (2 * u)) * Real.sin (Real.pi / u)
  have hg_cont : ContinuousOn g (Set.Ici 2) := by
    refine continuousOn_id.mul ((Real.continuous_sin.comp_continuousOn ?_).pow 2)
    exact continuousOn_const.div (continuousOn_const.mul continuousOn_id) fun u hu ↦ by
      have hu2 : (2 : ℝ) ≤ u := hu
      positivity
  have hg_deriv : ∀ u ∈ interior (Set.Ici (2 : ℝ)), HasDerivAt g (g' u) u := by
    intro u hu
    rw [interior_Ici] at hu
    have hu2 : (2 : ℝ) < u := hu
    have hu0 : u ≠ 0 := by linarith
    have harg : HasDerivAt (fun s : ℝ ↦ Real.pi / (2 * s)) (-Real.pi / (2 * u ^ 2)) u := by
      have hdiv : HasDerivAt (fun s : ℝ ↦ (Real.pi / 2) * s⁻¹) ((Real.pi / 2) * (-(u ^ 2)⁻¹)) u :=
        (hasDerivAt_inv hu0).const_mul (Real.pi / 2)
      refine hdiv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by ring)
        |>.congr_deriv ?_
      field_simp [hu0]
    have hsin2 : HasDerivAt (fun s : ℝ ↦ (Real.sin (Real.pi / (2 * s))) ^ 2)
        (2 * Real.sin (Real.pi / (2 * u)) *
          (Real.cos (Real.pi / (2 * u)) * (-Real.pi / (2 * u ^ 2)))) u := by
      convert (harg.sin).pow 2 using 1
      ring
    refine ((hasDerivAt_id u).mul hsin2).congr_deriv ?_
    dsimp only [g']
    have h2 : Real.pi / u = 2 * (Real.pi / (2 * u)) := by ring
    rw [h2, Real.sin_two_mul]
    simp only [id_eq]
    field_simp [hu0]
    ring
  have hg_anti : StrictAntiOn g (Set.Ici 2) := by
    refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ici 2) hg_cont
      (fun u hu ↦ (hg_deriv u hu).hasDerivWithinAt) fun u hu ↦ ?_
    rw [interior_Ici] at hu
    have hu2 : (2 : ℝ) < u := hu
    let θ : ℝ := Real.pi / (2 * u)
    have hθ_pos : 0 < θ := by dsimp [θ]; positivity
    have hθ_lt_pi4 : θ < Real.pi / 4 := by
      dsimp [θ]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith [Real.pi_pos]
    have hθ_lt_pi2 : θ < Real.pi / 2 := hθ_lt_pi4.trans (by linarith [Real.pi_pos])
    have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos
      (hθ_lt_pi2.trans (by linarith [Real.pi_pos]))
    have hcos_pos : 0 < Real.cos θ :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ_lt_pi2⟩
    have htan_lt : Real.tan θ < 2 * θ := by
      let k : ℝ → ℝ := fun t ↦ 2 * t - Real.tan t
      have hk_mono : StrictMonoOn k (Set.Icc 0 (Real.pi / 4)) := by
        refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 (Real.pi / 4))
          (f' := fun t ↦ 2 - 1 / Real.cos t ^ 2) ?_ ?_ ?_
        · refine (continuousOn_const.mul continuousOn_id).sub
            (Real.continuousOn_tan.mono fun t ht ↦ ?_)
          exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, ht.1],
            ht.2.trans_lt (by linarith [Real.pi_pos])⟩).ne'
        · intro t ht
          rw [interior_Icc] at ht
          have hcos_t : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo
            ⟨by linarith [Real.pi_pos, ht.1], ht.2.trans (by linarith [Real.pi_pos])⟩
          have hd : HasDerivAt k (2 - 1 / Real.cos t ^ 2) t :=
            ((hasDerivAt_id t).const_mul 2).sub (Real.hasDerivAt_tan hcos_t.ne') |>.congr_deriv
              (by ring)
          exact hd.hasDerivWithinAt
        · intro t ht
          rw [interior_Icc] at ht
          have hcos_t : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo
            ⟨by linarith [Real.pi_pos, ht.1], ht.2.trans (by linarith [Real.pi_pos])⟩
          have hcos_t_sq : 1 / 2 < Real.cos t ^ 2 := by
            have hlt_s : Real.sin t < Real.sqrt 2 / 2 := by
              rw [← Real.sin_pi_div_four]
              exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos, ht.1])
                (by linarith [Real.pi_pos]) ht.2
            have hs_pos : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht.1
              (ht.2.trans (by linarith [Real.pi_pos]))
            have hsq := Real.cos_sq_add_sin_sq t
            have hs_sq : Real.sin t ^ 2 < 1 / 2 := by
              nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
            linarith
          rw [sub_pos, div_lt_iff₀ (sq_pos_of_pos hcos_t)]
          linarith
      have hk0 : k 0 < k θ := hk_mono (Set.left_mem_Icc.mpr (by positivity))
        ⟨hθ_pos.le, hθ_lt_pi4.le⟩ hθ_pos
      simpa [k] using hk0
    rw [Real.tan_eq_sin_div_cos, div_lt_iff₀ hcos_pos] at htan_lt
    have h2 : Real.pi / u = 2 * θ := by dsimp [θ]; ring
    dsimp only [g']
    rw [show Real.pi / (2 * u) = θ from rfl, h2, Real.sin_two_mul]
    nlinarith
  have hM2 : (2 : ℝ) ≤ (M : ℝ) + 1 := by exact_mod_cast (by omega : 2 ≤ M + 1)
  have hN2 : (2 : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast (by omega : 2 ≤ N + 1)
  have hMN_r : ((M : ℝ) + 1) < (N : ℝ) + 1 := by exact_mod_cast Nat.succ_lt_succ hMN
  exact hg_anti hM2 hN2 hMN_r

/-- **Certified initial-energy table (`lines 169, 582`)**: tight interval bounds for the exact
lowest-mode sinusoidal initial energy at `N = 4, 8, 16, 32, 64` (matching `0.4775, 0.2714, 0.1447,
0.0747` on line 582 and `0.03795` on line 169) together with strict ordering across these
lattice sizes. -/
theorem fputHamiltonian_fputSineInit_bounds_table (α : ℝ) :
    (0.47745 < fputHamiltonian α (fputSineInit 4) 0 ∧
      fputHamiltonian α (fputSineInit 4) 0 < 0.47746) ∧
    (0.27138 < fputHamiltonian α (fputSineInit 8) 0 ∧
      fputHamiltonian α (fputSineInit 8) 0 < 0.27139) ∧
    (0.14472 < fputHamiltonian α (fputSineInit 16) 0 ∧
      fputHamiltonian α (fputSineInit 16) 0 < 0.14473) ∧
    (0.07471 < fputHamiltonian α (fputSineInit 32) 0 ∧
      fputHamiltonian α (fputSineInit 32) 0 < 0.07472) ∧
    (0.03795 < fputHamiltonian α (fputSineInit 64) 0 ∧
      fputHamiltonian α (fputSineInit 64) 0 < 0.03796) ∧
    fputHamiltonian α (fputSineInit 64) 0 < fputHamiltonian α (fputSineInit 32) 0 ∧
    fputHamiltonian α (fputSineInit 32) 0 < fputHamiltonian α (fputSineInit 16) 0 ∧
    fputHamiltonian α (fputSineInit 16) 0 < fputHamiltonian α (fputSineInit 8) 0 ∧
    fputHamiltonian α (fputSineInit 8) 0 < fputHamiltonian α (fputSineInit 4) 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_,
    fputHamiltonian_fputSineInit_strictAnti (by omega) (by omega) α,
    fputHamiltonian_fputSineInit_strictAnti (by omega) (by omega) α,
    fputHamiltonian_fputSineInit_strictAnti (by omega) (by omega) α,
    fputHamiltonian_fputSineInit_strictAnti (by omega) (by omega) α⟩
  · exact sine_init_energy_bracket (N := 4) (by omega) (by norm_num) (by norm_num) α
  · exact sine_init_energy_bracket (N := 8) (by omega) (by norm_num) (by norm_num) α
  · exact sine_init_energy_bracket (N := 16) (by omega) (by norm_num) (by norm_num) α
  · exact sine_init_energy_bracket (N := 32) (by omega) (by norm_num) (by norm_num) α
  · exact sine_init_energy_bracket (N := 64) (by omega) (by norm_num) (by norm_num) α

end InitialCondition

end Papers.arxiv_2212_05644
