module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Manuj Verma, Amit Priyadarshi, and
Saurabh Verma, "Fractal dimension for a class of complex-valued fractal interpolation
functions", arXiv:2204.03622 (v1), https://arxiv.org/abs/2204.03622. Original paper
copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2204_03622.AlphaFractal
public import Papers.arxiv_2204_03622.OscillationDimension

/-!
# Inverse Read–Bajraktarević Perturbations and `α`-Fractal Box-Dimension Counterexamples

This module constructs an inverse Read–Bajraktarević germ-function perturbation on the canonical
two-subinterval dyadic partition `0 < 1 / 2 < 1` of `[0, 1]` that realizes any prescribed
endpoint-compatible continuous complex-valued target function `g` as the associated `α`-fractal
function `f^α` on `[0, 1]` while preserving `1/2`-Hölder continuity with quantitative smallness
control. Specializing this construction to the sparse-active and alternating multiscale base-`65536`
lacunary series from `OscillationDimension.lean` yields two non-degenerate `α`-fractal
counterexamples satisfying every standing and local assumption of the `α`-fractal framework and box
dimension theorem in Verma, Priyadarshi, and Verma (`arXiv:2204.03622v1`).

## Main declarations

- `Dynamics.dyadicThreeNode`, `Dynamics.dyadicThreeNode_def`, `Dynamics.strictMono_dyadicThreeNode`,
  `Dynamics.fifScaleCoeff_dyadicThreeNode`: canonical two-subinterval dyadic partition
  `0 < 1 / 2 < 1` of `[0, 1]` with uniform scale coefficients `1 / 2`.
- `Dynamics.invAlphaGerm`, `Dynamics.invAlphaGerm_def`, `Dynamics.continuous_invAlphaGerm`,
  `Dynamics.isAlphaFractalData_invAlphaGerm`, `Dynamics.eqOn_alphaFractal_invAlphaGerm`,
  `Dynamics.norm_invAlphaGerm_sub_target_le`, `Dynamics.norm_invAlphaGerm_sub_le`: inverse
  Read–Bajraktarević germ perturbation realizing `g` as `alphaFractal h` on `[0, 1]` with explicit
  `1/2`-Hölder bounds.
- `Dynamics.exists_alphaFractal_pointwise_oscillation_lowerBoxDim_eq_one`: non-degenerate
  two-subinterval complex-valued `α`-fractal system satisfying every standing condition,
  `1/2`-Hölder hypothesis, smallness inequality, and strict `|t₁ - t₂| ^ (1 / 2)` componentwise
  lower oscillation, yet having `lowerBoxDim = 1 < 3 / 2` on both component graphs and on the
  complex graph.
- `Dynamics.exists_alphaFractal_repaired_oscillation_not_hasBoxDim_complex`: non-degenerate
  two-subinterval complex-valued `α`-fractal system satisfying every standing condition,
  `1/2`-Hölder hypothesis, smallness inequality, and repaired Falconer `δ ^ (1 / 2)` uniform lower
  oscillation on both components (with exact component box dimensions `3 / 2`), yet failing to admit
  a two-sided box-counting dimension on the complex graph (`lowerBoxDim = 3 / 2 < 27 / 16 ≤
  upperBoxDim`).

## Source correspondence

Formalizes clarifying counterexamples for `arXiv:2204.03622v1` (`main.tex`, lines 194–218 and
453–519):
- Section 2.3 (lines 194–218):
  `Dynamics.dyadicThreeNode`, `Dynamics.invAlphaGerm`, `Dynamics.isAlphaFractalData_invAlphaGerm`,
  `Dynamics.eqOn_alphaFractal_invAlphaGerm`.
- Section 3, Theorem 3.11 (lines 453–519):
  `Dynamics.exists_alphaFractal_pointwise_oscillation_lowerBoxDim_eq_one`,
  `Dynamics.exists_alphaFractal_repaired_oscillation_not_hasBoxDim_complex`.

## Formalization Notes

- In Section 3, Theorem 3.11 (`arXiv:2204.03622v1`, `main.tex` line 463), the
  lower oscillation hypothesis writes `|f_i(t₁) - f_i(t₂)| ≥ l_{f_i} |t₁ - t₂| ^ σ` rather than
  Falconer's uniform scale bound `|f_i(t₁) - f_i(t₂)| ≥ l_{f_i} δ ^ σ` used on lines 501–516;
  `Dynamics.exists_alphaFractal_pointwise_oscillation_lowerBoxDim_eq_one` shows that even under all
  standing `α`-fractal assumptions (`b ≠ f`, nonzero `α_k`, `σ = 1 / 2`, positive Hölder constants,
  strict `t₂ ≠ t₁` separation, and the smallness inequality of line 464), the literal
  `|t₁ - t₂| ^ (1 / 2)` condition permits `lowerBoxDim(G(f^α_i)) = 1 < 3 / 2`.
- In Section 3, Theorem 3.11 (`arXiv:2204.03622v1`, `main.tex` line 464), writing
  `1 ≤ dim_H(G(f^α)) ≤ dim_B(G(f^α)) ≥ 2 - σ` implicitly asserts existence of the two-sided
  box-counting dimension `dim_B(G(f^α))` of the complex graph;
  `Dynamics.exists_alphaFractal_repaired_oscillation_not_hasBoxDim_complex` shows that even after
  strengthening the oscillation hypothesis to Falconer's uniform `δ ^ (1 / 2)` bound so that both
  component graphs satisfy `dim_B(G(f^α_i)) = 3 / 2`, the complex graph can still satisfy
  `lowerBoxDim(G(f^α)) = 3 / 2 < 27 / 16 ≤ upperBoxDim(G(f^α))`.
-/

public section

open Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2204_03622

namespace Dynamics

open _root_.Dynamics

/-! ### 1. Inverse Read–Bajraktarević Germ Perturbation on `[0, 1]` -/

/-- Canonical two-subinterval dyadic partition `n ↦ n / 2` (`0 < 1 / 2 < 1`) of `[0, 1]`. -/
@[expose] noncomputable def dyadicThreeNode (n : Fin 3) : ℝ := (n : ℝ) / 2
theorem dyadicThreeNode_def (n : Fin 3) : dyadicThreeNode n = (n : ℝ) / 2 := rfl
@[simp, grind =] theorem dyadicThreeNode_zero : dyadicThreeNode 0 = 0 := by
  norm_num [dyadicThreeNode]
@[simp, grind =] theorem dyadicThreeNode_one : dyadicThreeNode 1 = 1 / 2 := by
  norm_num [dyadicThreeNode]
@[simp, grind =] theorem dyadicThreeNode_last : dyadicThreeNode (Fin.last 2) = 1 := by
  norm_num [dyadicThreeNode, Fin.last]
/-- The dyadic partition `Dynamics.dyadicThreeNode` is strictly increasing. -/
theorem strictMono_dyadicThreeNode : StrictMono dyadicThreeNode := fun i j hij ↦ by
  dsimp [dyadicThreeNode]; linarith [show (i : ℝ) < (j : ℝ) from Nat.cast_lt.mpr hij]
@[grind =] theorem fifScaleCoeff_dyadicThreeNode (k : Fin 2) :
    fifScaleCoeff dyadicThreeNode k = 1 / 2 := by
  fin_cases k <;> rw [fifScaleCoeff_apply] <;> norm_num [dyadicThreeNode, Fin.last]

private lemma fifSubMap_dyadicThreeNode_zero (t : ℝ) :
    fifSubMap dyadicThreeNode 0 t = t / 2 := by
  rw [fifSubMap_apply, fifShiftCoeff_apply, fifScaleCoeff_dyadicThreeNode]
  norm_num [dyadicThreeNode]; ring
private lemma fifSubMap_dyadicThreeNode_one (t : ℝ) :
    fifSubMap dyadicThreeNode 1 t = (t + 1) / 2 := by
  rw [fifSubMap_apply, fifShiftCoeff_apply, fifScaleCoeff_dyadicThreeNode]
  change 1 / 2 * t + (dyadicThreeNode 1 - 1 / 2 * dyadicThreeNode 0) = (t + 1) / 2
  rw [dyadicThreeNode_one, dyadicThreeNode_zero]; ring

/-- Inverse Read–Bajraktarević germ function on `[0, 1]` associated with target `g : ℝ → ℂ`, base
function `b : ℝ → ℂ`, and constant scaling `ε : ℝ` over `Dynamics.dyadicThreeNode`. -/
@[expose] noncomputable def invAlphaGerm (g b : ℝ → ℂ) (ε : ℝ) (t : ℝ) : ℂ :=
  if t ≤ 1 / 2 then g t - (ε : ℂ) * (g (2 * t) - b (2 * t))
  else g t - (ε : ℂ) * (g (2 * t - 1) - b (2 * t - 1))
theorem invAlphaGerm_def (g b : ℝ → ℂ) (ε : ℝ) (t : ℝ) :
    invAlphaGerm g b ε t =
      if t ≤ 1 / 2 then g t - (ε : ℂ) * (g (2 * t) - b (2 * t))
      else g t - (ε : ℂ) * (g (2 * t - 1) - b (2 * t - 1)) := rfl

private noncomputable def invAlphaPert (g b : ℝ → ℂ) (ε : ℝ) (t : ℝ) : ℂ :=
  if t ≤ 1 / 2 then (ε : ℂ) * (g (2 * t) - b (2 * t))
  else (ε : ℂ) * (g (2 * t - 1) - b (2 * t - 1))
private lemma invAlphaGerm_eq_sub_pert (g b : ℝ → ℂ) (ε : ℝ) (t : ℝ) :
    invAlphaGerm g b ε t = g t - invAlphaPert g b ε t := by
  rw [invAlphaGerm_def]; dsimp [invAlphaPert]; split_ifs <;> rfl
private lemma invAlphaPert_of_le (g b : ℝ → ℂ) (ε : ℝ) {t : ℝ} (ht : t ≤ 1 / 2) :
    invAlphaPert g b ε t = (ε : ℂ) * (g (2 * t) - b (2 * t)) := by
  dsimp [invAlphaPert]; split_ifs with h
  · rfl
  · linarith
private lemma invAlphaPert_of_gt (g b : ℝ → ℂ) (ε : ℝ) {t : ℝ} (ht : 1 / 2 < t) :
    invAlphaPert g b ε t = (ε : ℂ) * (g (2 * t - 1) - b (2 * t - 1)) := by
  dsimp [invAlphaPert]; split_ifs with h
  · linarith
  · rfl
private lemma continuous_invAlphaPert {g b : ℝ → ℂ} (hg : Continuous g) (hb : Continuous b)
    (h0 : g 0 = b 0) (h1 : g 1 = b 1) (ε : ℝ) :
    Continuous (invAlphaPert g b ε) := by
  refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const fun t ht ↦ ?_
  subst ht; rw [(by norm_num : (2 : ℝ) * (1 / 2) = 1), sub_self, h1, h0]; ring

/-- Global continuity of `Dynamics.invAlphaGerm` when `g` and `b` are continuous and agree at `0`
and `1`. -/
@[fun_prop] theorem continuous_invAlphaGerm {g b : ℝ → ℂ} (hg : Continuous g) (hb : Continuous b)
    (h0 : g 0 = b 0) (h1 : g 1 = b 1) (ε : ℝ) :
    Continuous (invAlphaGerm g b ε) := by
  rw [funext (invAlphaGerm_eq_sub_pert g b ε)]
  exact hg.sub (continuous_invAlphaPert hg hb h0 h1 ε)

/-- Endpoint compatibility and standing `α`-fractal assumptions for `Dynamics.invAlphaGerm` on
`Dynamics.dyadicThreeNode` with constant scaling `(ε : ℂ)` (`0 ≤ ε < 1`). -/
theorem isAlphaFractalData_invAlphaGerm {g b : ℝ → ℂ} {ε : ℝ} (hg : Continuous g)
    (hb : Continuous b) (h0 : g 0 = b 0) (h1 : g 1 = b 1) (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    IsAlphaFractalData dyadicThreeNode (invAlphaGerm g b ε) b (fun _ _ ↦ (ε : ℂ)) := by
  rw [isAlphaFractalData_iff]
  refine ⟨strictMono_dyadicThreeNode, (continuous_invAlphaGerm hg hb h0 h1 ε).continuousOn,
    hb.continuousOn, ?_, ?_, fun _ ↦ continuousOn_const, fun _ _ _ ↦ ?_⟩
  · rw [dyadicThreeNode_zero, invAlphaGerm_eq_sub_pert, invAlphaPert_of_le _ _ _ (by norm_num),
      mul_zero, h0, sub_self, mul_zero, sub_zero]
  · rw [dyadicThreeNode_last, invAlphaGerm_eq_sub_pert, invAlphaPert_of_gt _ _ _ (by norm_num),
      (by norm_num : (2 : ℝ) * 1 - 1 = 1), h1, sub_self, mul_zero, sub_zero]
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hε0]; exact hε1

/-- The `α`-fractal function generated by `Dynamics.invAlphaGerm g b ε` coincides with `g` at every
point of `[0, 1]`. -/
theorem eqOn_alphaFractal_invAlphaGerm {g b : ℝ → ℂ} {ε : ℝ} (hg : Continuous g)
    (hb : Continuous b) (h0 : g 0 = b 0) (h1 : g 1 = b 1) (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    EqOn g (alphaFractal (isAlphaFractalData_invAlphaGerm hg hb h0 h1 hε0 hε1)) (Icc 0 1) := by
  have hIcc : Icc (dyadicThreeNode 0) (dyadicThreeNode (Fin.last 2)) = Icc (0 : ℝ) 1 := by
    rw [dyadicThreeNode_zero, dyadicThreeNode_last]
  rw [← hIcc, eqOn_alphaFractal_iff _ (hIcc ▸ hg.continuousOn), hIcc]
  intro k t ht
  fin_cases k
  · change g (fifSubMap dyadicThreeNode 0 t) =
      invAlphaGerm g b ε (fifSubMap dyadicThreeNode 0 t) + (ε : ℂ) * (g t - b t)
    rw [fifSubMap_dyadicThreeNode_zero, invAlphaGerm_eq_sub_pert,
      invAlphaPert_of_le _ _ _ (by linarith [ht.2]), (by ring : 2 * (t / 2) = t)]; ring
  · change g (fifSubMap dyadicThreeNode 1 t) =
      invAlphaGerm g b ε (fifSubMap dyadicThreeNode 1 t) + (ε : ℂ) * (g t - b t)
    rw [fifSubMap_dyadicThreeNode_one, invAlphaGerm_eq_sub_pert]
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · rw [(by norm_num : ((0 : ℝ) + 1) / 2 = 1 / 2), invAlphaPert_of_le _ _ _ le_rfl,
        (by norm_num : (2 : ℝ) * (1 / 2) = 1), h1, h0]; ring
    · rw [invAlphaPert_of_gt _ _ _ (by linarith), (by ring : 2 * ((t + 1) / 2) - 1 = t)]; ring

private lemma two_rpow_half_le_two : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 :=
  (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans_eq
    (Real.rpow_one 2)
private lemma scale_two_rpow_half_le {u v : ℝ} :
    |2 * u - 2 * v| ^ (1 / 2 : ℝ) ≤ 2 * |u - v| ^ (1 / 2 : ℝ) := by
  rw [(by ring : 2 * u - 2 * v = 2 * (u - v)), abs_mul, abs_of_pos two_pos,
    Real.mul_rpow zero_le_two (abs_nonneg _)]
  exact mul_le_mul_of_nonneg_right two_rpow_half_le_two (Real.rpow_nonneg (abs_nonneg _) _)
private lemma mul_holder_scale_two_le {ε C u v d : ℝ} (hε : 0 ≤ ε) (hC : 0 ≤ C)
    (hd : |u - v| ≤ d) {z : ℂ} (hz : ‖z‖ ≤ C * |2 * u - 2 * v| ^ (1 / 2 : ℝ)) :
    ε * ‖z‖ ≤ 2 * ε * C * d ^ (1 / 2 : ℝ) := by
  have hd_rpow : |u - v| ^ (1 / 2 : ℝ) ≤ d ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow (abs_nonneg _) hd (by norm_num)
  calc
    ε * ‖z‖ ≤ ε * (C * |2 * u - 2 * v| ^ (1 / 2 : ℝ)) := mul_le_mul_of_nonneg_left hz hε
    _ ≤ (ε * C) * (2 * |u - v| ^ (1 / 2 : ℝ)) := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_left scale_two_rpow_half_le (mul_nonneg hε hC)
    _ = 2 * ε * C * |u - v| ^ (1 / 2 : ℝ) := by ring
    _ ≤ 2 * ε * C * d ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left hd_rpow (by positivity)

/-- Explicit `1/2`-Hölder perturbation bound on `[0, 1]` for `invAlphaGerm g b ε - g`. -/
theorem norm_invAlphaGerm_sub_target_le {g b : ℝ → ℂ} {ε C : ℝ} (h0 : g 0 = b 0) (h1 : g 1 = b 1)
    (hε : 0 ≤ ε) (hC : 0 ≤ C)
    (hgb : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(g s - b s) - (g t - b t)‖ ≤ C * |s - t| ^ (1 / 2 : ℝ))
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc (0 : ℝ) 1) (ht₂ : t₂ ∈ Icc (0 : ℝ) 1) :
    ‖(invAlphaGerm g b ε t₁ - g t₁) - (invAlphaGerm g b ε t₂ - g t₂)‖ ≤
      4 * ε * C * |t₁ - t₂| ^ (1 / 2 : ℝ) := by
  have hordered : ∀ {s t : ℝ}, s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 → s ≤ t →
      ‖invAlphaPert g b ε s - invAlphaPert g b ε t‖ ≤ 4 * ε * C * |s - t| ^ (1 / 2 : ℝ) := by
    intro s t hs ht hst
    have hnn : 0 ≤ 2 * ε * C * |s - t| ^ (1 / 2 : ℝ) := by positivity
    rcases le_or_gt t (1 / 2) with ht_lo | ht_hi
    · rw [invAlphaPert_of_le _ _ _ (hst.trans ht_lo), invAlphaPert_of_le _ _ _ ht_lo,
        ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hε]
      linarith [mul_holder_scale_two_le hε hC le_rfl
        (hgb (2 * s) ⟨by linarith [hs.1], by linarith⟩ (2 * t) ⟨by linarith [ht.1], by linarith⟩)]
    · rcases lt_or_ge (1 / 2) s with hs_hi | hs_lo
      · rw [invAlphaPert_of_gt _ _ _ hs_hi, invAlphaPert_of_gt _ _ _ ht_hi,
          ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hε]
        have hsub := hgb (2 * s - 1) ⟨by linarith, by linarith [hs.2]⟩
          (2 * t - 1) ⟨by linarith, by linarith [ht.2]⟩
        rw [(by ring : (2 * s - 1) - (2 * t - 1) = 2 * s - 2 * t)] at hsub
        linarith [mul_holder_scale_two_le hε hC le_rfl hsub]
      · have hleft : ‖invAlphaPert g b ε s‖ ≤ 2 * ε * C * |s - t| ^ (1 / 2 : ℝ) := by
          rw [invAlphaPert_of_le _ _ _ hs_lo, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg hε, ← sub_zero (g (2 * s) - b (2 * s)), ← sub_eq_zero.mpr h1]
          have hsub := hgb (2 * s) ⟨by linarith [hs.1], by linarith⟩ 1 ⟨zero_le_one, le_rfl⟩
          rw [(by ring : 2 * s - 1 = 2 * s - 2 * (1 / 2))] at hsub
          exact mul_holder_scale_two_le hε hC
            (by rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith) hsub
        have hright : ‖invAlphaPert g b ε t‖ ≤ 2 * ε * C * |s - t| ^ (1 / 2 : ℝ) := by
          rw [invAlphaPert_of_gt _ _ _ ht_hi, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg hε, ← sub_zero (g (2 * t - 1) - b (2 * t - 1)), ← sub_eq_zero.mpr h0]
          have hsub := hgb (2 * t - 1) ⟨by linarith, by linarith [ht.2]⟩ 0 ⟨le_rfl, zero_le_one⟩
          rw [(by ring : (2 * t - 1) - 0 = 2 * t - 2 * (1 / 2))] at hsub
          exact mul_holder_scale_two_le hε hC
            (by rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]; linarith) hsub
        exact (norm_sub_le _ _).trans (by linarith)
  rw [invAlphaGerm_eq_sub_pert, invAlphaGerm_eq_sub_pert,
    show (g t₁ - invAlphaPert g b ε t₁ - g t₁) - (g t₂ - invAlphaPert g b ε t₂ - g t₂) =
      -(invAlphaPert g b ε t₁ - invAlphaPert g b ε t₂) by ring, norm_neg]
  rcases le_total t₁ t₂ with hle | hge
  · exact hordered ht₁ ht₂ hle
  · rw [norm_sub_rev, abs_sub_comm]; exact hordered ht₂ ht₁ hge

/-- Global `1/2`-Hölder bound on `[0, 1]` for `Dynamics.invAlphaGerm g b ε` when `g` and `b` are
`1/2`-Hölder on `[0, 1]` and agree at `0` and `1`. -/
theorem norm_invAlphaGerm_sub_le {g b : ℝ → ℂ} {ε C_g C_b : ℝ} (h0 : g 0 = b 0) (h1 : g 1 = b 1)
    (hε : 0 ≤ ε) (hCg : 0 ≤ C_g) (hCb : 0 ≤ C_b)
    (hg : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ‖g s - g t‖ ≤ C_g * |s - t| ^ (1 / 2 : ℝ))
    (hb : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ‖b s - b t‖ ≤ C_b * |s - t| ^ (1 / 2 : ℝ))
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc (0 : ℝ) 1) (ht₂ : t₂ ∈ Icc (0 : ℝ) 1) :
    ‖invAlphaGerm g b ε t₁ - invAlphaGerm g b ε t₂‖ ≤
      (C_g + 4 * ε * (C_g + C_b)) * |t₁ - t₂| ^ (1 / 2 : ℝ) := by
  have hpert := norm_invAlphaGerm_sub_target_le h0 h1 hε (add_nonneg hCg hCb) (fun s hs t ht ↦ by
    rw [show (g s - b s) - (g t - b t) = (g s - g t) - (b s - b t) by ring]
    exact (norm_sub_le _ _).trans
      ((add_le_add (hg s hs t ht) (hb s hs t ht)).trans_eq (by ring))) ht₁ ht₂
  rw [show invAlphaGerm g b ε t₁ - invAlphaGerm g b ε t₂ =
    (g t₁ - g t₂) + ((invAlphaGerm g b ε t₁ - g t₁) - (invAlphaGerm g b ε t₂ - g t₂)) by ring]
  exact (norm_add_le _ _).trans ((add_le_add (hg t₁ ht₁ t₂ ht₂) hpert).trans_eq (by ring))

/-! ### 2. Shared Quadratic Base Profile and Quantitative Smallness Engine -/

section SharedInverseEngine

private lemma graphOn_eq_of_eqOn {Y : Type*} {f₁ f₂ : ℝ → Y} {s : Set ℝ} (h : EqOn f₁ f₂ s) :
    Set.graphOn f₁ s = Set.graphOn f₂ s :=
  image_congr fun _ hx ↦ Prod.ext rfl (h hx)
private lemma norm_ofReal_add_mul_I_le (u v : ℝ) :
    ‖(u : ℂ) + (v : ℂ) * Complex.I‖ ≤ |u| + |v| :=
  (norm_add_le _ _).trans_eq <| by
    rw [Complex.norm_real, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
      Real.norm_eq_abs, Real.norm_eq_abs]
private lemma re_im_sub_lower_of_pert {f g : ℝ → ℂ} {t₁ t₂ B : ℝ}
    (hp : ‖(f t₁ - g t₁) - (f t₂ - g t₂)‖ ≤ B) :
    |(g t₁).re - (g t₂).re| - B ≤ |(f t₁).re - (f t₂).re| ∧
      |(g t₁).im - (g t₂).im| - B ≤ |(f t₁).im - (f t₂).im| := by
  have hp_re := (Complex.abs_re_le_norm ((f t₁ - g t₁) - (f t₂ - g t₂))).trans hp
  have hp_im := (Complex.abs_im_le_norm ((f t₁ - g t₁) - (f t₂ - g t₂))).trans hp
  have hrev_re := abs_sub ((f t₁).re - (f t₂).re) (((f t₁ - g t₁) - (f t₂ - g t₂)).re)
  rw [show ((f t₁).re - (f t₂).re) - ((f t₁ - g t₁) - (f t₂ - g t₂)).re =
    (g t₁).re - (g t₂).re by simp only [Complex.sub_re]; ring] at hrev_re
  have hrev_im := abs_sub ((f t₁).im - (f t₂).im) (((f t₁ - g t₁) - (f t₂ - g t₂)).im)
  rw [show ((f t₁).im - (f t₂).im) - ((f t₁ - g t₁) - (f t₂ - g t₂)).im =
    (g t₁).im - (g t₂).im by simp only [Complex.sub_im]; ring] at hrev_im
  exact ⟨by linarith, by linarith⟩

private noncomputable def quadComplexBase (t : ℝ) : ℂ :=
  ((t * (1 - t) : ℝ) : ℂ) + ((t * (1 - t) : ℝ) : ℂ) * Complex.I
private lemma continuous_quadComplexBase : Continuous quadComplexBase := by
  unfold quadComplexBase; fun_prop
private lemma quadComplexBase_zero : quadComplexBase 0 = 0 := by simp [quadComplexBase]
private lemma quadComplexBase_one : quadComplexBase 1 = 0 := by simp [quadComplexBase]
private lemma norm_quadComplexBase_le_one {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖quadComplexBase t‖ ≤ 1 := by
  have hprod_nn : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (sub_nonneg.mpr ht.2)
  have hprod_le : t * (1 - t) ≤ 1 / 2 := by nlinarith [sq_nonneg (t - 1 / 2)]
  calc
    ‖quadComplexBase t‖ ≤ |t * (1 - t)| + |t * (1 - t)| := norm_ofReal_add_mul_I_le _ _
    _ = 2 * (t * (1 - t)) := by rw [abs_of_nonneg hprod_nn]; ring
    _ ≤ 1 := by linarith
private lemma norm_quadComplexBase_sub_le {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc (0 : ℝ) 1)
    (ht₂ : t₂ ∈ Icc (0 : ℝ) 1) :
    ‖quadComplexBase t₁ - quadComplexBase t₂‖ ≤ 2 * |t₁ - t₂| ^ (1 / 2 : ℝ) := by
  have hq : |t₁ * (1 - t₁) - t₂ * (1 - t₂)| ≤ |t₁ - t₂| := by
    rw [(by ring : t₁ * (1 - t₁) - t₂ * (1 - t₂) = (t₁ - t₂) * (1 - t₁ - t₂)), abs_mul]
    nlinarith [abs_nonneg (t₁ - t₂),
      (abs_le.mpr ⟨by linarith [ht₁.2, ht₂.2], by linarith [ht₁.1, ht₂.1]⟩ : |1 - t₁ - t₂| ≤ 1)]
  have hd_le_one : |t₁ - t₂| ≤ 1 :=
    abs_le.mpr ⟨by linarith [ht₁.1, ht₂.2], by linarith [ht₁.2, ht₂.1]⟩
  have hd_le_rpow : |t₁ - t₂| ≤ |t₁ - t₂| ^ (1 / 2 : ℝ) := by
    rcases eq_or_lt_of_le (abs_nonneg (t₁ - t₂)) with h0 | hpos
    · rw [← h0]; norm_num
    · exact (Real.rpow_one |t₁ - t₂|).symm.trans_le
        (Real.rpow_le_rpow_of_exponent_ge hpos hd_le_one (by norm_num))
  rw [show quadComplexBase t₁ - quadComplexBase t₂ =
    ((t₁ * (1 - t₁) - t₂ * (1 - t₂) : ℝ) : ℂ) +
      ((t₁ * (1 - t₁) - t₂ * (1 - t₂) : ℝ) : ℂ) * Complex.I by
    dsimp [quadComplexBase]; push_cast; ring]
  exact (norm_ofReal_add_mul_I_le _ _).trans (by linarith)

private lemma lacunaryGen_le_one_hundredth {c : ℕ → ℝ} (hc : ∀ k, 0 ≤ c k ∧ c k ≤ 1)
    (e : ℕ → ℕ) (t : ℝ) : Real.lacunaryGen c e t ≤ 1 / 100 := by
  have hB_inv_nn : (0 : ℝ) ≤ (Real.lacBase : ℝ)⁻¹ := by rw [Real.lacBase_def]; positivity
  have hB_inv_lt : (Real.lacBase : ℝ)⁻¹ < 1 := by rw [Real.lacBase_def]; norm_num
  have hgeom : Summable (fun k : ℕ ↦ ((1 / 2 : ℝ) * (Real.lacBase : ℝ)⁻¹) *
      ((Real.lacBase : ℝ)⁻¹) ^ k) :=
    (summable_geometric_of_lt_one hB_inv_nn hB_inv_lt).mul_left _
  rw [Real.lacunaryGen_def]
  refine (Summable.tsum_le_tsum (fun k ↦ ?_)
    (Real.summable_lacunaryGen_term hc e t) hgeom).trans ?_
  · have hp : 0 ≤ ((Real.lacBase : ℝ)⁻¹) ^ (k + 1) := pow_nonneg hB_inv_nn _
    exact (mul_le_mul (mul_le_mul_of_nonneg_right (hc k).2 hp)
      (Real.triWave_le_half _) (Real.triWave_nonneg _) (by positivity)).trans_eq
      (by rw [pow_succ']; ring)
  · rw [tsum_mul_left, tsum_geometric_of_lt_one hB_inv_nn hB_inv_lt, Real.lacBase_def]; norm_num
private lemma lacunaryPair_norm_and_holder {c₁ c₂ : ℕ → ℝ} {e₁ e₂ : ℕ → ℕ}
    (hc₁ : ∀ k, 0 ≤ c₁ k ∧ c₁ k ≤ 1) (he₁ : ∀ k, e₁ k = 2 * k + 1 ∨ e₁ k = 2 * k + 2)
    (hc₂ : ∀ k, 0 ≤ c₂ k ∧ c₂ k ≤ 1) (he₂ : ∀ k, e₂ k = 2 * k + 1 ∨ e₂ k = 2 * k + 2) :
    let g : ℝ → ℂ := fun t ↦
      (Real.lacunaryGen c₁ e₁ t : ℂ) + (Real.lacunaryGen c₂ e₂ t : ℂ) * Complex.I
    (∀ t ∈ Icc (0 : ℝ) 1, ‖g t‖ ≤ 1 / 50) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        ‖g s - g t‖ ≤ (4 * (Real.lacBase : ℝ) + 2) * |s - t| ^ (1 / 2 : ℝ) := by
  intro g; refine ⟨fun t _ ↦ ?_, fun s _ t _ ↦ ?_⟩
  · have h1 := Real.lacunaryGen_nonneg hc₁ e₁ t; have h2 := Real.lacunaryGen_nonneg hc₂ e₂ t
    exact (norm_ofReal_add_mul_I_le _ _).trans <| by
      rw [abs_of_nonneg h1, abs_of_nonneg h2]
      linarith [lacunaryGen_le_one_hundredth hc₁ e₁ t, lacunaryGen_le_one_hundredth hc₂ e₂ t]
  · rw [show g s - g t = ((Real.lacunaryGen c₁ e₁ s - Real.lacunaryGen c₁ e₁ t : ℝ) : ℂ) +
      ((Real.lacunaryGen c₂ e₂ s - Real.lacunaryGen c₂ e₂ t : ℝ) : ℂ) * Complex.I by
      dsimp [g]; push_cast; ring]
    exact (norm_ofReal_add_mul_I_le _ _).trans <| by
      linarith [Real.abs_lacunaryGen_sub_le_rpow_half hc₁ he₁ s t,
        Real.abs_lacunaryGen_sub_le_rpow_half hc₂ he₂ s t]

private lemma alphaSupNorm_const_eq {ε : ℝ} (hε : 0 ≤ ε) :
    alphaSupNorm dyadicThreeNode (fun (_ : Fin 2) (_ : ℝ) ↦ (ε : ℂ)) = ε := by
  have hIcc : Icc (dyadicThreeNode 0) (dyadicThreeNode (Fin.last 2)) = Icc (0 : ℝ) 1 := by
    rw [dyadicThreeNode_zero, dyadicThreeNode_last]
  have hsup : supNormOn (Icc (dyadicThreeNode 0) (dyadicThreeNode (Fin.last 2)))
      (fun _ ↦ (ε : ℂ)) = ε := by
    rw [hIcc]
    refine le_antisymm
      ((supNormOn_le_iff isCompact_Icc (nonempty_Icc.mpr zero_le_one) continuousOn_const).mpr
        fun _ _ ↦ by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hε]) ?_
    have h0 := norm_le_supNormOn isCompact_Icc (g := fun _ ↦ (ε : ℂ)) continuousOn_const
      (left_mem_Icc.mpr zero_le_one)
    rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hε] at h0
  rw [alphaSupNorm_def]; simp_rw [hsup]
  have hfin : (Finset.univ.sup fun _ : Fin 2 ↦ Real.toNNReal ε) = Real.toNNReal ε :=
    le_antisymm (Finset.sup_le fun _ _ ↦ le_rfl)
      (Finset.le_sup (f := fun _ : Fin 2 ↦ Real.toNNReal ε) (Finset.mem_univ 0))
  rw [hfin, Real.coe_toNNReal ε hε]
private lemma smallness_ineq_of_sup_le_six {C_g L₀ η l_α S k_fba α_sem : ℝ}
    (hCg : 0 < C_g) (hL₀ : 0 < L₀)
    (hη_def : η = (1 / 4 : ℝ) * min (1 / 10 : ℝ) (L₀ / (4 * (C_g + 2))))
    (hlα_def : l_α = min (η / 2) (L₀ / 48)) (hS_le : S ≤ 6)
    (hk_nn : 0 ≤ k_fba) (hk_le : k_fba ≤ C_g) (hα_le : α_sem ≤ l_α) :
    η / 2 + α_sem <
      (1 / 2 : ℝ) ^ (1 / 2 : ℝ) *
        min 1 ((L₀ - 2 * S * l_α * (1 / 2 : ℝ) ^ (-(1 / 2 : ℝ))) / (2 * (k_fba + 2))) := by
  let M₀ : ℝ := L₀ / (4 * (C_g + 2))
  have hM₀_pos : 0 < M₀ := by positivity
  have hη_pos : 0 < η := by rw [hη_def]; positivity
  have hlα_pos : 0 < l_α := by rw [hlα_def]; exact lt_min (half_pos hη_pos) (by positivity)
  have hsum_le_η : η / 2 + α_sem ≤ η := by
    have : l_α ≤ η / 2 := by rw [hlα_def]; exact min_le_left _ _
    linarith
  have hneg_half_le : (1 / 2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 2 := by
    rw [Real.rpow_neg (by norm_num), ← Real.inv_rpow (by norm_num),
      (by norm_num : ((1 / 2 : ℝ)⁻¹) = 2)]
    exact two_rpow_half_le_two
  have hhalf_le_rpow : (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) ^ (1 / 2 : ℝ) :=
    (Real.rpow_one (1 / 2 : ℝ)).symm.trans_le
      (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num))
  have hterm_le : 2 * S * l_α * (1 / 2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ L₀ / 2 := by
    have hlα_48 : l_α ≤ L₀ / 48 := by rw [hlα_def]; exact min_le_right _ _
    have h2 : (2 * S * l_α) * (1 / 2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (12 * l_α) * 2 :=
      mul_le_mul (by nlinarith) hneg_half_le (by positivity) (by positivity)
    linarith
  have hden_pos : 0 < 2 * (k_fba + 2) := by linarith
  have hfrac_ge : M₀ ≤
      (L₀ - 2 * S * l_α * (1 / 2 : ℝ) ^ (-(1 / 2 : ℝ))) / (2 * (k_fba + 2)) := by
    have hm_eq : M₀ = (L₀ / 2) / (2 * (C_g + 2)) := by
      dsimp [M₀]; rw [div_div, (by ring : 2 * (2 * (C_g + 2)) = 4 * (C_g + 2))]
    rw [hm_eq]
    exact (div_le_div_of_nonneg_left (by positivity) hden_pos (by linarith)).trans
      (div_le_div_of_nonneg_right (by linarith) hden_pos.le)
  have hmin_ge := min_le_min_left 1 hfrac_ge
  have hmin_pos : 0 < min 1 M₀ := lt_min zero_lt_one hM₀_pos
  have hη_lt : η < (1 / 2 : ℝ) * min 1 M₀ := by
    have hη_le : η ≤ (1 / 4 : ℝ) * min 1 M₀ := by
      rw [hη_def]
      exact mul_le_mul_of_nonneg_left (min_le_min_right M₀ (by norm_num)) (by norm_num)
    linarith
  exact (hsum_le_η.trans_lt hη_lt).trans_le
    (mul_le_mul hhalf_le_rpow hmin_ge hmin_pos.le (by positivity))

private lemma exists_invAlphaFractal_engine {g : ℝ → ℂ} {C_g L₀ : ℝ}
    (hg_cont : Continuous g) (hg0 : g 0 = 0) (hg1 : g 1 = 0)
    (hg_norm : ∀ t ∈ Icc (0 : ℝ) 1, ‖g t‖ ≤ 1 / 50) (hCg_pos : 0 < C_g)
    (hg_hold : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ‖g s - g t‖ ≤ C_g * |s - t| ^ (1 / 2 : ℝ))
    (hL₀ : 0 < L₀) :
    ∃ (f b : ℝ → ℂ) (α : Fin 2 → ℝ → ℂ) (h : IsAlphaFractalData dyadicThreeNode f b α)
      (l_f l_b l_α K_g : ℝ),
      EqOn g (alphaFractal h) (Icc 0 1) ∧
      (∃ t ∈ Icc (0 : ℝ) 1, b t ≠ f t) ∧ (∃ t ∈ Icc (0 : ℝ) 1, alphaFractal h t ≠ f t) ∧
      (∀ k : Fin 2, ∀ t ∈ Icc (0 : ℝ) 1, α k t ≠ 0) ∧ 0 < l_f ∧ 0 < l_b ∧ 0 < l_α ∧ 0 < K_g ∧
      (∀ t₁ ∈ Icc (0 : ℝ) 1, ∀ t₂ ∈ Icc (0 : ℝ) 1, ‖f t₁ - f t₂‖ ≤ l_f * |t₁ - t₂| ^ (1 / 2 : ℝ)) ∧
      (∀ t₁ ∈ Icc (0 : ℝ) 1, ∀ t₂ ∈ Icc (0 : ℝ) 1, ‖b t₁ - b t₂‖ ≤ l_b * |t₁ - t₂| ^ (1 / 2 : ℝ)) ∧
      (∀ k : Fin 2, ∀ t₁ ∈ Icc (0 : ℝ) 1, ∀ t₂ ∈ Icc (0 : ℝ) 1,
        ‖α k t₁ - α k t₂‖ ≤ l_α * |t₁ - t₂| ^ (1 / 2 : ℝ)) ∧
      (∀ t₁ ∈ Icc (0 : ℝ) 1, ∀ t₂ ∈ Icc (0 : ℝ) 1,
        ‖alphaFractal h t₁ - alphaFractal h t₂‖ ≤ K_g * |t₁ - t₂| ^ (1 / 2 : ℝ)) ∧
      (∀ t₁ ∈ Icc (0 : ℝ) 1, ∀ t₂ ∈ Icc (0 : ℝ) 1,
        ‖(f t₁ - g t₁) - (f t₂ - g t₂)‖ ≤ L₀ * |t₁ - t₂| ^ (1 / 2 : ℝ)) ∧
      (∀ k_fba : ℝ, 0 ≤ k_fba → k_fba ≤ K_g → ∀ α_sem : ℝ, 0 ≤ α_sem → α_sem ≤ l_α →
        alphaSupNorm dyadicThreeNode α + α_sem <
          (1 / 2 : ℝ) ^ (1 / 2 : ℝ) *
            min 1 ((L₀ -
              2 * (supNormOn (Icc 0 1) b + alphaFractalSupBound dyadicThreeNode f b α) *
                l_α * (1 / 2 : ℝ) ^ (-(1 / 2 : ℝ))) / (2 * (k_fba + l_b)))) := by
  let b := quadComplexBase
  let η : ℝ := (1 / 4 : ℝ) * min (1 / 10 : ℝ) (L₀ / (4 * (C_g + 2)))
  have hη_pos : 0 < η := by positivity
  let ε : ℝ := η / 2; let l_α : ℝ := min (η / 2) (L₀ / 48)
  have hε_pos : 0 < ε := half_pos hη_pos
  have hlα_pos : 0 < l_α := lt_min hε_pos (by positivity)
  have hε_le_tenth : ε ≤ 1 / 10 := by
    have hle : η ≤ (1 / 4 : ℝ) * (1 / 10 : ℝ) :=
      mul_le_mul_of_nonneg_left (min_le_left (1 / 10 : ℝ) _) (by norm_num)
    dsimp [ε]; linarith
  have hε_lt_one : ε < 1 := by linarith
  have h0_eq : g 0 = b 0 := hg0.trans quadComplexBase_zero.symm
  have h1_eq : g 1 = b 1 := hg1.trans quadComplexBase_one.symm
  let f := invAlphaGerm g b ε; let α : Fin 2 → ℝ → ℂ := fun _ _ ↦ (ε : ℂ)
  let h : IsAlphaFractalData dyadicThreeNode f b α :=
    isAlphaFractalData_invAlphaGerm hg_cont continuous_quadComplexBase h0_eq h1_eq hε_pos.le
      hε_lt_one
  have heq : EqOn g (alphaFractal h) (Icc 0 1) :=
    eqOn_alphaFractal_invAlphaGerm hg_cont continuous_quadComplexBase h0_eq h1_eq hε_pos.le
      hε_lt_one
  have h4ε_le : 4 * ε * (C_g + 2) ≤ L₀ := by
    have hη_cg : η ≤ (1 / 4 : ℝ) * (L₀ / (4 * (C_g + 2))) :=
      mul_le_mul_of_nonneg_left (min_le_right (1 / 10 : ℝ) _) (by norm_num)
    have hpos_cg : 0 < 4 * (C_g + 2) := by positivity
    have hmul := mul_le_mul_of_nonneg_right hη_cg hpos_cg.le
    rw [show (1 / 4 : ℝ) * (L₀ / (4 * (C_g + 2))) * (4 * (C_g + 2)) =
      (1 / 4 : ℝ) * ((L₀ / (4 * (C_g + 2))) * (4 * (C_g + 2))) by ring,
      div_mul_cancel₀ _ hpos_cg.ne'] at hmul
    dsimp [ε]; linarith
  have hpert_norm : ∀ t ∈ Icc (0 : ℝ) 1, ‖invAlphaPert g b ε t‖ ≤ ε * (1 / 50 + 1) := by
    intro t ht; dsimp [invAlphaPert]; split_ifs with hle
    · have h2t : 2 * t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith⟩
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hε_pos.le]
      exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
        (add_le_add (hg_norm _ h2t) (norm_quadComplexBase_le_one h2t))) hε_pos.le
    · have h2t1 : 2 * t - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [ht.2]⟩
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hε_pos.le]
      exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
        (add_le_add (hg_norm _ h2t1) (norm_quadComplexBase_le_one h2t1))) hε_pos.le
  have hb_quarter_re : (b (1 / 4)).re = 3 / 16 := by dsimp [b, quadComplexBase]; norm_num
  have hbf_ne : b (1 / 4) ≠ f (1 / 4) := fun heq_bf ↦ by
    have hfnorm : ‖f (1 / 4)‖ ≤ 1 / 50 + (1 / 10 : ℝ) * (1 / 50 + 1) := by
      dsimp [f]; rw [invAlphaGerm_eq_sub_pert]
      linarith [norm_sub_le (g (1 / 4)) (invAlphaPert g b ε (1 / 4)),
        hg_norm (1 / 4) (by norm_num), hpert_norm (1 / 4) (by norm_num)]
    have hre := (Complex.abs_re_le_norm (f (1 / 4))).trans hfnorm
    rw [← heq_bf, hb_quarter_re] at hre; norm_num at hre
  have haf_ne : alphaFractal h (1 / 8) ≠ f (1 / 8) := by
    rw [← heq (by norm_num : (1 / 8 : ℝ) ∈ Icc (0 : ℝ) 1)]; intro heq_af
    have hp0 : invAlphaPert g b ε (1 / 8) = 0 := by
      have hp_eq : invAlphaPert g b ε (1 / 8) = g (1 / 8) - f (1 / 8) := by
        dsimp [f]; rw [invAlphaGerm_eq_sub_pert]; ring
      rw [hp_eq, heq_af, sub_self]
    rw [invAlphaPert_of_le _ _ _ (by norm_num), (by norm_num : (2 : ℝ) * (1 / 8) = 1 / 4)] at hp0
    rcases mul_eq_zero.mp hp0 with hε0 | hsub0
    · exact (Complex.ofReal_ne_zero.mpr hε_pos.ne') hε0
    · have hre := (Complex.abs_re_le_norm (g (1 / 4))).trans (hg_norm (1 / 4) (by norm_num))
      rw [sub_eq_zero.mp hsub0, hb_quarter_re] at hre; norm_num at hre
  have hsup_total : supNormOn (Icc 0 1) b + alphaFractalSupBound dyadicThreeNode f b α ≤ 6 := by
    have hIcc : Icc (dyadicThreeNode 0) (dyadicThreeNode (Fin.last 2)) = Icc (0 : ℝ) 1 := by
      rw [dyadicThreeNode_zero, dyadicThreeNode_last]
    have hne01 : (Icc (0 : ℝ) 1).Nonempty := nonempty_Icc.mpr zero_le_one
    have hf_cont := continuous_invAlphaGerm hg_cont continuous_quadComplexBase h0_eq h1_eq ε
    have hb_sup : supNormOn (Icc 0 1) b ≤ 1 :=
      (supNormOn_le_iff isCompact_Icc hne01 continuous_quadComplexBase.continuousOn).mpr
        fun _ ht ↦ norm_quadComplexBase_le_one ht
    have hf_pt : ∀ t ∈ Icc (0 : ℝ) 1, ‖f t‖ ≤ 2 := fun t ht ↦ by
      dsimp [f]; rw [invAlphaGerm_eq_sub_pert]
      linarith [norm_sub_le (g t) (invAlphaPert g b ε t), hg_norm t ht, hpert_norm t ht]
    have hf_sup : supNormOn (Icc 0 1) f ≤ 2 :=
      (supNormOn_le_iff isCompact_Icc hne01 hf_cont.continuousOn).mpr hf_pt
    have hfb_sup : supNormOn (Icc 0 1) (f - b) ≤ 3 :=
      (supNormOn_le_iff isCompact_Icc hne01
        (hf_cont.sub continuous_quadComplexBase).continuousOn).mpr fun t ht ↦
        (norm_sub_le (f t) (b t)).trans (by linarith [hf_pt t ht, norm_quadComplexBase_le_one ht])
    rw [alphaFractalSupBound_def, hIcc, alphaSupNorm_const_eq hε_pos.le]
    have hdiv_le : ε / (1 - ε) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have hfb_nn := supNormOn_nonneg isCompact_Icc hne01
      (hf_cont.sub continuous_quadComplexBase).continuousOn
    nlinarith
  refine ⟨f, b, α, h, C_g + 4 * ε * (C_g + 2), 2, l_α, C_g, heq,
    ⟨1 / 4, by norm_num, hbf_ne⟩, ⟨1 / 8, by norm_num, haf_ne⟩,
    fun _ _ _ ↦ Complex.ofReal_ne_zero.mpr hε_pos.ne',
    by positivity, zero_lt_two, hlα_pos, hCg_pos,
    fun t₁ ht₁ t₂ ht₂ ↦ norm_invAlphaGerm_sub_le h0_eq h1_eq hε_pos.le hCg_pos.le zero_le_two
      hg_hold (fun _ hs _ ht ↦ norm_quadComplexBase_sub_le hs ht) ht₁ ht₂,
    fun _ hs _ ht ↦ norm_quadComplexBase_sub_le hs ht,
    fun _ _ _ _ _ ↦ by simp only [α, sub_self, norm_zero]; positivity,
    fun t₁ ht₁ t₂ ht₂ ↦ by rw [← heq ht₁, ← heq ht₂]; exact hg_hold t₁ ht₁ t₂ ht₂,
    fun t₁ ht₁ t₂ ht₂ ↦ (norm_invAlphaGerm_sub_target_le h0_eq h1_eq hε_pos.le (by positivity)
      (fun s hs t ht ↦ by
        rw [show (g s - b s) - (g t - b t) = (g s - g t) - (b s - b t) by ring]
        exact (norm_sub_le _ _).trans ((add_le_add (hg_hold s hs t ht)
          (norm_quadComplexBase_sub_le hs ht)).trans_eq (by ring))) ht₁ ht₂).trans
      (mul_le_mul_of_nonneg_right h4ε_le (Real.rpow_nonneg (abs_nonneg _) _)),
    fun k_fba hk_nn hk_le α_sem _ hα_le ↦ ?_⟩
  rw [alphaSupNorm_const_eq hε_pos.le]
  exact smallness_ineq_of_sup_le_six hCg_pos hL₀ rfl rfl hsup_total hk_nn hk_le hα_le

end SharedInverseEngine

/-! ### 3. Counterexample 1: Pointwise `|t₁ - t₂| ^ (1 / 2)` Oscillation Allows `lowerBoxDim = 1` -/

/-- Non-degenerate two-subinterval complex-valued `α`-fractal counterexample on `[0, 1]` satisfying
every standing `α`-fractal assumption (`b ≠ f`, `f^α ≠ f`, nonzero `α_k`), all `1/2`-Hölder bounds,
strict `t₂ ≠ t₁` componentwise `|t₁ - t₂| ^ (1 / 2)` lower oscillation, and the smallness
inequality across all admissible Hölder seminorms, yet having lower box-counting dimension `1`
(hence failing `HasBoxDim · (ENNReal.ofReal (2 - 1 / 2))`) on both real/imaginary component graphs
and on the complex graph. -/
theorem exists_alphaFractal_pointwise_oscillation_lowerBoxDim_eq_one :
    ∃ (x : Fin 3 → ℝ) (f b : ℝ → ℂ) (α : Fin 2 → ℝ → ℂ)
      (h : IsAlphaFractalData x f b α) (l_f l_b l_α K_g : ℝ),
      x 0 = 0 ∧ x 1 = 1 / 2 ∧ x (Fin.last 2) = 1 ∧ (∀ k : Fin 2, fifScaleCoeff x k = 1 / 2) ∧
      (∃ t ∈ Icc (0 : ℝ) 1, b t ≠ f t) ∧ (∃ t ∈ Icc (0 : ℝ) 1, alphaFractal h t ≠ f t) ∧
      (∀ k : Fin 2, ∀ t ∈ Icc (0 : ℝ) 1, α k t ≠ 0) ∧ 0 < l_f ∧ 0 < l_b ∧ 0 < l_α ∧ 0 < K_g ∧
      (∀ t₁ ∈ Icc (0 : ℝ) 1, ∀ t₂ ∈ Icc (0 : ℝ) 1, ‖f t₁ - f t₂‖ ≤ l_f * |t₁ - t₂| ^ (1 / 2 : ℝ)) ∧
      (∀ t₁ ∈ Icc (0 : ℝ) 1, ∀ t₂ ∈ Icc (0 : ℝ) 1, ‖b t₁ - b t₂‖ ≤ l_b * |t₁ - t₂| ^ (1 / 2 : ℝ)) ∧
      (∀ k : Fin 2, ∀ t₁ ∈ Icc (0 : ℝ) 1, ∀ t₂ ∈ Icc (0 : ℝ) 1,
        ‖α k t₁ - α k t₂‖ ≤ l_α * |t₁ - t₂| ^ (1 / 2 : ℝ)) ∧
      (∀ t₁ ∈ Icc (0 : ℝ) 1, ∀ t₂ ∈ Icc (0 : ℝ) 1,
        ‖alphaFractal h t₁ - alphaFractal h t₂‖ ≤ K_g * |t₁ - t₂| ^ (1 / 2 : ℝ)) ∧
      (∀ t₁ ∈ Icc (0 : ℝ) 1, ∀ δ : ℝ, 0 < δ →
        ∃ t₂ ∈ Icc (0 : ℝ) 1, t₂ ≠ t₁ ∧ |t₁ - t₂| ≤ δ ∧
          (1 / 10 : ℝ) * |t₁ - t₂| ^ (1 / 2 : ℝ) ≤ |(f t₁).re - (f t₂).re| ∧
          (1 / 10 : ℝ) * |t₁ - t₂| ^ (1 / 2 : ℝ) ≤ |(f t₁).im - (f t₂).im|) ∧
      (∀ k_fba : ℝ, 0 ≤ k_fba → k_fba ≤ K_g → ∀ α_sem : ℝ, 0 ≤ α_sem → α_sem ≤ l_α →
        alphaSupNorm x α + α_sem <
          (1 / 2 : ℝ) ^ (1 / 2 : ℝ) *
            min 1 (((1 / 10 : ℝ) -
              2 * (supNormOn (Icc 0 1) b + alphaFractalSupBound x f b α) *
                l_α * (1 / 2 : ℝ) ^ (-(1 / 2 : ℝ))) / (2 * (k_fba + l_b)))) ∧
      Metric.lowerBoxDim (Set.graphOn (fun t ↦ (alphaFractal h t).re) (Icc 0 1)) = 1 ∧
      Metric.lowerBoxDim (Set.graphOn (fun t ↦ (alphaFractal h t).im) (Icc 0 1)) = 1 ∧
      Metric.lowerBoxDim (Set.graphOn (alphaFractal h) (Icc 0 1)) = 1 ∧
      ¬ Metric.HasBoxDim (Set.graphOn (fun t ↦ (alphaFractal h t).re) (Icc 0 1))
          (ENNReal.ofReal (2 - 1 / 2)) ∧
      ¬ Metric.HasBoxDim (Set.graphOn (fun t ↦ (alphaFractal h t).im) (Icc 0 1))
          (ENNReal.ofReal (2 - 1 / 2)) := by
  let g : ℝ → ℂ := fun t ↦
    (Real.sparseLacunary t : ℂ) + (Real.sparseLacunary t : ℂ) * Complex.I
  have hg_cont : Continuous g :=
    (Complex.continuous_ofReal.comp Real.continuous_sparseLacunary).add
      ((Complex.continuous_ofReal.comp Real.continuous_sparseLacunary).mul continuous_const)
  have hpair := lacunaryPair_norm_and_holder Real.sparseCoeff_bounds (fun _ ↦ Or.inr rfl)
    Real.sparseCoeff_bounds (fun _ ↦ Or.inr rfl)
  rw [← Real.sparseLacunary_def] at hpair
  obtain ⟨f, b, α, h, l_f, l_b, l_α, K_g, heq, hbf, haf, hα_ne, hlf_pos, hlb_pos, hlα_pos, hKg_pos,
      hf_hold, hb_hold, hα_hold, hfr_hold, hpert_le, hsmall⟩ :=
    exists_invAlphaFractal_engine hg_cont (by simp [g]) (by simp [g]) hpair.1
      (by rw [Real.lacBase_def]; norm_num) hpair.2 (by norm_num : (0 : ℝ) < 1 / 10)
  have hgr_re : Set.graphOn (fun t ↦ (alphaFractal h t).re) (Icc 0 1) =
      Set.graphOn Real.sparseLacunary (Icc 0 1) :=
    graphOn_eq_of_eqOn fun t ht ↦ by rw [← heq ht]; simp [g]
  have hgr_im : Set.graphOn (fun t ↦ (alphaFractal h t).im) (Icc 0 1) =
      Set.graphOn Real.sparseLacunary (Icc 0 1) :=
    graphOn_eq_of_eqOn fun t ht ↦ by rw [← heq ht]; simp [g]
  have hdim_re : Metric.lowerBoxDim (Set.graphOn (fun t ↦ (alphaFractal h t).re) (Icc 0 1)) = 1 :=
    hgr_re ▸ Real.lowerBoxDim_graphOn_sparseLacunary
  have hdim_im : Metric.lowerBoxDim (Set.graphOn (fun t ↦ (alphaFractal h t).im) (Icc 0 1)) = 1 :=
    hgr_im ▸ Real.lowerBoxDim_graphOn_sparseLacunary
  have hdim_cplx : Metric.lowerBoxDim (Set.graphOn (alphaFractal h) (Icc 0 1)) = 1 := by
    refine le_antisymm ?_ (Metric.one_le_lowerBoxDim_graphOn_Icc zero_lt_one (alphaFractal h))
    let Φ : ℝ × ℝ → ℝ × ℂ := fun p ↦ (p.1, (p.2 : ℂ) + (p.2 : ℂ) * Complex.I)
    have hΦ_lip : LipschitzWith 2 Φ := LipschitzWith.of_dist_le_mul fun p q ↦ by
      rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, dist_eq_norm, NNReal.coe_ofNat]
      have h2 : ‖(Φ p).2 - (Φ q).2‖ ≤ 2 * |p.2 - q.2| := by
        rw [show (Φ p).2 - (Φ q).2 =
          ((p.2 - q.2 : ℝ) : ℂ) + ((p.2 - q.2 : ℝ) : ℂ) * Complex.I by dsimp [Φ]; push_cast; ring]
        exact (norm_ofReal_add_mul_I_le _ _).trans_eq (by ring)
      exact max_le (by linarith [abs_nonneg (p.1 - q.1), le_max_left |p.1 - q.1| |p.2 - q.2|])
        (h2.trans (mul_le_mul_of_nonneg_left (le_max_right |p.1 - q.1| |p.2 - q.2|) zero_le_two))
    have himg : Φ '' Set.graphOn Real.sparseLacunary (Icc 0 1) =
        Set.graphOn (alphaFractal h) (Icc 0 1) := by
      rw [← graphOn_eq_of_eqOn heq]
      change Φ '' ((fun x ↦ (x, Real.sparseLacunary x)) '' Icc 0 1) =
        (fun x ↦ (x, g x)) '' Icc 0 1
      rw [← image_comp]; rfl
    rw [← himg]
    exact (LipschitzWith.lowerBoxDim_image_le hΦ_lip _).trans_eq
      Real.lowerBoxDim_graphOn_sparseLacunary
  have hne_32 : (1 : ℝ≥0∞) ≠ ENNReal.ofReal (2 - 1 / 2) := by
    rw [← ENNReal.ofReal_one]; intro heq_d
    linarith [(ENNReal.ofReal_eq_ofReal_iff zero_le_one (by norm_num)).mp heq_d]
  refine ⟨dyadicThreeNode, f, b, α, h, l_f, l_b, l_α, K_g,
    dyadicThreeNode_zero, dyadicThreeNode_one, dyadicThreeNode_last,
    fifScaleCoeff_dyadicThreeNode, hbf, haf, hα_ne, hlf_pos, hlb_pos, hlα_pos, hKg_pos,
    hf_hold, hb_hold, hα_hold, hfr_hold, fun t₁ ht₁ δ hδ ↦ ?_, hsmall,
    hdim_re, hdim_im, hdim_cplx,
    fun hbox ↦ hne_32 (hdim_re.symm.trans hbox.lowerBoxDim_eq),
    fun hbox ↦ hne_32 (hdim_im.symm.trans hbox.lowerBoxDim_eq)⟩
  obtain ⟨t₂, ht₂, hne, hdist, hosc⟩ := Real.exists_strict_oscillation_sparseLacunary t₁ ht₁ δ hδ
  obtain ⟨hlo_re, hlo_im⟩ := re_im_sub_lower_of_pert (hpert_le t₁ ht₁ t₂ ht₂)
  simp only [g, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im, Complex.mul_im,
    zero_add] at hlo_re hlo_im
  exact ⟨t₂, ht₂, hne, hdist, by linarith, by linarith⟩

/-! ### 4. Counterexample 2: Non-Existence of Two-Sided Complex `dim_B(G(f^α))` -/

/-- Non-degenerate two-subinterval complex-valued `α`-fractal counterexample on `[0, 1]` satisfying
every standing `α`-fractal assumption (`b ≠ f`, `f^α ≠ f`, nonzero `α_k`), all `1/2`-Hölder bounds,
Falconer's uniform `δ ^ (1 / 2)` lower oscillation on both real and imaginary components of `f`,
and the smallness inequality across all admissible Hölder seminorms, for which both component graphs
have exact box-counting dimension `3 / 2` while the complex graph satisfies
`lowerBoxDim = 3 / 2 < 27 / 16 ≤ upperBoxDim` and hence admits no two-sided box dimension. -/
theorem exists_alphaFractal_repaired_oscillation_not_hasBoxDim_complex :
    ∃ (x : Fin 3 → ℝ) (f b : ℝ → ℂ) (α : Fin 2 → ℝ → ℂ)
      (h : IsAlphaFractalData x f b α) (l_f l_b l_α c₀ δ₀ K_g : ℝ),
      x 0 = 0 ∧ x 1 = 1 / 2 ∧ x (Fin.last 2) = 1 ∧ (∀ k : Fin 2, fifScaleCoeff x k = 1 / 2) ∧
      (∃ t ∈ Icc (0 : ℝ) 1, b t ≠ f t) ∧ (∃ t ∈ Icc (0 : ℝ) 1, alphaFractal h t ≠ f t) ∧
      (∀ k : Fin 2, ∀ t ∈ Icc (0 : ℝ) 1, α k t ≠ 0) ∧
      0 < l_f ∧ 0 < l_b ∧ 0 < l_α ∧ 0 < c₀ ∧ 0 < δ₀ ∧ 0 < K_g ∧
      (∀ t₁ ∈ Icc (0 : ℝ) 1, ∀ t₂ ∈ Icc (0 : ℝ) 1, ‖f t₁ - f t₂‖ ≤ l_f * |t₁ - t₂| ^ (1 / 2 : ℝ)) ∧
      (∀ t₁ ∈ Icc (0 : ℝ) 1, ∀ t₂ ∈ Icc (0 : ℝ) 1, ‖b t₁ - b t₂‖ ≤ l_b * |t₁ - t₂| ^ (1 / 2 : ℝ)) ∧
      (∀ k : Fin 2, ∀ t₁ ∈ Icc (0 : ℝ) 1, ∀ t₂ ∈ Icc (0 : ℝ) 1,
        ‖α k t₁ - α k t₂‖ ≤ l_α * |t₁ - t₂| ^ (1 / 2 : ℝ)) ∧
      (∀ t₁ ∈ Icc (0 : ℝ) 1, ∀ t₂ ∈ Icc (0 : ℝ) 1,
        ‖alphaFractal h t₁ - alphaFractal h t₂‖ ≤ K_g * |t₁ - t₂| ^ (1 / 2 : ℝ)) ∧
      (∀ t₁ ∈ Icc (0 : ℝ) 1, ∀ δ : ℝ, 0 < δ → δ < δ₀ →
        ∃ t₂ ∈ Icc (0 : ℝ) 1, |t₁ - t₂| ≤ δ ∧ c₀ * δ ^ (1 / 2 : ℝ) ≤ |(f t₁).re - (f t₂).re|) ∧
      (∀ t₁ ∈ Icc (0 : ℝ) 1, ∀ δ : ℝ, 0 < δ → δ < δ₀ →
        ∃ t₂ ∈ Icc (0 : ℝ) 1, |t₁ - t₂| ≤ δ ∧ c₀ * δ ^ (1 / 2 : ℝ) ≤ |(f t₁).im - (f t₂).im|) ∧
      (∀ k_fba : ℝ, 0 ≤ k_fba → k_fba ≤ K_g → ∀ α_sem : ℝ, 0 ≤ α_sem → α_sem ≤ l_α →
        alphaSupNorm x α + α_sem <
          (1 / 2 : ℝ) ^ (1 / 2 : ℝ) *
            min 1 ((c₀ -
              2 * (supNormOn (Icc 0 1) b + alphaFractalSupBound x f b α) *
                l_α * (1 / 2 : ℝ) ^ (-(1 / 2 : ℝ))) / (2 * (k_fba + l_b)))) ∧
      Metric.HasBoxDim (Set.graphOn (fun t ↦ (alphaFractal h t).re) (Icc 0 1))
        (ENNReal.ofReal (3 / 2)) ∧
      Metric.HasBoxDim (Set.graphOn (fun t ↦ (alphaFractal h t).im) (Icc 0 1))
        (ENNReal.ofReal (3 / 2)) ∧
      Metric.lowerBoxDim (Set.graphOn (alphaFractal h) (Icc 0 1)) = ENNReal.ofReal (3 / 2) ∧
      ENNReal.ofReal (27 / 16) ≤ Metric.upperBoxDim (Set.graphOn (alphaFractal h) (Icc 0 1)) ∧
      Metric.lowerBoxDim (Set.graphOn (alphaFractal h) (Icc 0 1)) ≠
        Metric.upperBoxDim (Set.graphOn (alphaFractal h) (Icc 0 1)) ∧
      (∀ d : ℝ≥0∞, ¬ Metric.HasBoxDim (Set.graphOn (alphaFractal h) (Icc 0 1)) d) := by
  obtain ⟨c₁, hc₁, δ₁, hδ₁, hosc₁⟩ := Real.exists_lower_oscillation_altLacunaryOne
  obtain ⟨c₂, hc₂, δ₂, hδ₂, hosc₂⟩ := Real.exists_lower_oscillation_altLacunaryTwo
  let c₀ : ℝ := min c₁ c₂ / 2; let δ₀ : ℝ := min δ₁ δ₂
  have hc₀_pos : 0 < c₀ := half_pos (lt_min hc₁ hc₂)
  have hpair := lacunaryPair_norm_and_holder (c₁ := fun _ ↦ 1) (e₁ := fun k ↦ 2 * k + 2)
    (fun _ ↦ ⟨zero_le_one, le_rfl⟩) (fun _ ↦ Or.inr rfl) Real.altCoeffTwo_bounds
    Real.altExpTwo_choice
  rw [← Real.lacunaryHalfHolder_def, ← Real.altLacunaryOne_def, ← Real.altLacunaryTwo_def,
    show (fun t ↦ (Real.altLacunaryOne t : ℂ) + (Real.altLacunaryTwo t : ℂ) * Complex.I) =
      Complex.altLacunaryComplex from funext fun t ↦ (Complex.altLacunaryComplex_def t).symm]
    at hpair
  obtain ⟨f, b, α, h, l_f, l_b, l_α, K_g, heq, hbf, haf, hα_ne, hlf_pos, hlb_pos, hlα_pos, hKg_pos,
      hf_hold, hb_hold, hα_hold, hfr_hold, hpert_le, hsmall⟩ :=
    exists_invAlphaFractal_engine Complex.continuous_altLacunaryComplex
      Complex.altLacunaryComplex_zero Complex.altLacunaryComplex_one hpair.1
      (by rw [Real.lacBase_def]; norm_num) hpair.2 hc₀_pos
  have hgr_re : Set.graphOn (fun t ↦ (alphaFractal h t).re) (Icc 0 1) =
      Set.graphOn Real.altLacunaryOne (Icc 0 1) :=
    graphOn_eq_of_eqOn fun t ht ↦ by rw [← heq ht, Complex.altLacunaryComplex_re]
  have hgr_im : Set.graphOn (fun t ↦ (alphaFractal h t).im) (Icc 0 1) =
      Set.graphOn Real.altLacunaryTwo (Icc 0 1) :=
    graphOn_eq_of_eqOn fun t ht ↦ by rw [← heq ht, Complex.altLacunaryComplex_im]
  have hgr_cplx : Set.graphOn (alphaFractal h) (Icc 0 1) =
      Set.graphOn Complex.altLacunaryComplex (Icc 0 1) := (graphOn_eq_of_eqOn heq).symm
  refine ⟨dyadicThreeNode, f, b, α, h, l_f, l_b, l_α, c₀, δ₀, K_g,
    dyadicThreeNode_zero, dyadicThreeNode_one, dyadicThreeNode_last,
    fifScaleCoeff_dyadicThreeNode, hbf, haf, hα_ne,
    hlf_pos, hlb_pos, hlα_pos, hc₀_pos, lt_min hδ₁ hδ₂, hKg_pos,
    hf_hold, hb_hold, hα_hold, hfr_hold,
    fun t₁ ht₁ δ hδ_pos hδ_lt ↦ ?_, fun t₁ ht₁ δ hδ_pos hδ_lt ↦ ?_, hsmall,
    hgr_re ▸ Real.hasBoxDim_graphOn_altLacunaryOne,
    hgr_im ▸ Real.hasBoxDim_graphOn_altLacunaryTwo,
    hgr_cplx ▸ Complex.lowerBoxDim_graphOn_altLacunaryComplex,
    hgr_cplx ▸ Complex.upperBoxDim_graphOn_altLacunaryComplex_ge,
    fun heq_lu ↦ ?_,
    fun d ↦ hgr_cplx ▸ Complex.not_hasBoxDim_graphOn_altLacunaryComplex d⟩
  · obtain ⟨t₂, ht₂, hdist, hosc⟩ := hosc₁ t₁ ht₁ δ hδ_pos (hδ_lt.trans_le (min_le_left _ _))
    have hp := (hpert_le t₁ ht₁ t₂ ht₂).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hdist (by norm_num)) hc₀_pos.le)
    have hlo := (re_im_sub_lower_of_pert hp).1
    rw [Complex.altLacunaryComplex_re, Complex.altLacunaryComplex_re] at hlo
    have h2c₀ : 2 * c₀ ≤ c₁ := by dsimp [c₀]; linarith [min_le_left c₁ c₂]
    exact ⟨t₂, ht₂, hdist, by nlinarith [Real.rpow_nonneg hδ_pos.le (1 / 2 : ℝ)]⟩
  · obtain ⟨t₂, ht₂, hdist, hosc⟩ := hosc₂ t₁ ht₁ δ hδ_pos (hδ_lt.trans_le (min_le_right _ _))
    have hp := (hpert_le t₁ ht₁ t₂ ht₂).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hdist (by norm_num)) hc₀_pos.le)
    have hlo := (re_im_sub_lower_of_pert hp).2
    rw [Complex.altLacunaryComplex_im, Complex.altLacunaryComplex_im] at hlo
    have h2c₀ : 2 * c₀ ≤ c₂ := by dsimp [c₀]; linarith [min_le_right c₁ c₂]
    exact ⟨t₂, ht₂, hdist, by nlinarith [Real.rpow_nonneg hδ_pos.le (1 / 2 : ℝ)]⟩
  · exact Complex.not_hasBoxDim_graphOn_altLacunaryComplex
      (Metric.lowerBoxDim (Set.graphOn (alphaFractal h) (Icc 0 1)))
      (hgr_cplx ▸ Metric.hasBoxDim_iff.mpr ⟨rfl, heq_lu.symm⟩)

end Dynamics

end Papers.arxiv_2204_03622

end
