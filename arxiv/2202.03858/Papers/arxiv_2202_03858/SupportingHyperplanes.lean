module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chung-Han Hsieh, "On Solving Robust
   Log-Optimal Portfolio: A Supporting Hyperplane Approximation Approach", arXiv:2202.03858,
   https://arxiv.org/abs/2202.03858, DOI: https://doi.org/10.1016/j.ejor.2023.09.040. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Supporting Hyperplane Envelope for $\log(1 + x)$

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the
tangent supporting hyperplanes and piecewise-linear upper envelope for $x \mapsto \log(1 + x)$
from Section 3.1 of Chung-Han Hsieh, *On Solving Robust Log-Optimal Portfolio: A Supporting
Hyperplane Approximation Approach* (`arXiv:2202.03858v1`,
`main.tex`).

## Main declarations

- `logTangentSlope`, `logTangentIntercept`, `logSupportingHyperplane`, `hyperplaneEnvelope`.
- `logSupportingHyperplane_eq_div_add_log_sub_one`, `logSupportingHyperplane_self`,
  `log_one_add_le_logSupportingHyperplane`, `logSupportingHyperplane_eq_log_iff`.
- `log_one_add_le_hyperplaneEnvelope`, `hyperplaneEnvelope_le_logSupportingHyperplane`,
  `hyperplaneEnvelope_apply_node`, `concaveOn_hyperplaneEnvelope`,
  `strictMono_hyperplaneEnvelope`, `hyperplaneEnvelope_eq_min_adjacent`.

## Source correspondence

- `main.tex` (`arXiv:2202.03858v1`):
  - Section 3.1 (,
    , `lines 682–697`, and
    Figure , `lines 698–738`): `logTangentSlope`,
    `logTangentIntercept`, `logSupportingHyperplane`, `hyperplaneEnvelope`,
    `log_one_add_le_hyperplaneEnvelope`, `concaveOn_hyperplaneEnvelope`,
    `strictMono_hyperplaneEnvelope`, `hyperplaneEnvelope_eq_min_adjacent`.
-/

@[expose] public section

namespace Papers.arxiv_2202_03858

/-! ### Private real-analytic foundation -/

private noncomputable def logResidual (u : ℝ) : ℝ := u - Real.log u - 1

private lemma logResidual_one : logResidual 1 = 0 := by simp [logResidual]

private lemma logResidual_nonneg {u : ℝ} (hu : 0 < u) : 0 ≤ logResidual u := by
  have h := Real.log_le_sub_one_of_pos hu
  linarith [show logResidual u = u - Real.log u - 1 from rfl]

private lemma logResidual_pos_of_ne_one {u : ℝ} (hu : 0 < u) (hne : u ≠ 1) :
    0 < logResidual u := by
  have h := Real.log_lt_sub_one_of_pos hu hne
  linarith [show logResidual u = u - Real.log u - 1 from rfl]

private lemma logResidual_eq_zero_iff {u : ℝ} (hu : 0 < u) : logResidual u = 0 ↔ u = 1 := by
  refine ⟨fun h0 ↦ ?_, fun h1 ↦ h1 ▸ logResidual_one⟩
  by_contra hne
  exact (logResidual_pos_of_ne_one hu hne).ne' h0

private lemma hasDerivAt_logResidual {u : ℝ} (hu : u ≠ 0) :
    HasDerivAt logResidual (1 - u⁻¹) u := by
  unfold logResidual
  simpa using ((hasDerivAt_id u).sub (Real.hasDerivAt_log hu)).sub_const 1

private lemma continuousOn_logResidual_Ioi : ContinuousOn logResidual (Set.Ioi 0) :=
  fun _ hu ↦ ((hasDerivAt_logResidual (ne_of_gt hu)).continuousAt).continuousWithinAt

private lemma strictAntiOn_logResidual_Ioc : StrictAntiOn logResidual (Set.Ioc 0 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioc 0 1)
    (continuousOn_logResidual_Ioi.mono Set.Ioc_subset_Ioi_self) fun u hu ↦ ?_
  rw [interior_Ioc] at hu
  rw [(hasDerivAt_logResidual (ne_of_gt hu.1)).deriv]
  linarith [one_lt_inv₀ hu.1 |>.mpr hu.2]

private lemma strictMonoOn_logResidual_Ici : StrictMonoOn logResidual (Set.Ici 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 1)
    (continuousOn_logResidual_Ioi.mono fun _ hx ↦ lt_of_lt_of_le zero_lt_one hx) fun u hu ↦ ?_
  rw [interior_Ici] at hu
  have hupos : 0 < u := lt_trans zero_lt_one hu
  rw [(hasDerivAt_logResidual (ne_of_gt hupos)).deriv]
  linarith [inv_lt_one_of_one_lt₀ hu]


/-! ### Supporting hyperplane envelope for $\log(1 + x)$ -/

/-- Slope $1 / (1 + z)$ of the tangent line to $x \mapsto \log(1 + x)$ at $z$. -/
noncomputable def logTangentSlope (z : ℝ) : ℝ := 1 / (1 + z)

lemma logTangentSlope_def : logTangentSlope = fun z ↦ 1 / (1 + z) := by rfl

@[simp, grind =]
lemma logTangentSlope_apply (z : ℝ) : logTangentSlope z = 1 / (1 + z) := by rfl

/-- Intercept $\log(1 + z) - z / (1 + z)$ of the tangent line to $x \mapsto \log(1 + x)$ at $z$. -/
noncomputable def logTangentIntercept (z : ℝ) : ℝ := Real.log (1 + z) - logTangentSlope z * z

lemma logTangentIntercept_def :
    logTangentIntercept = fun z ↦ Real.log (1 + z) - logTangentSlope z * z := by rfl

@[simp, grind =]
lemma logTangentIntercept_apply (z : ℝ) :
    logTangentIntercept z = Real.log (1 + z) - logTangentSlope z * z := by rfl

/-- Supporting affine function $x \mapsto a(z) x + b(z)$ tangent to $\log(1 + x)$ at $z$. -/
noncomputable def logSupportingHyperplane (z x : ℝ) : ℝ :=
  logTangentSlope z * x + logTangentIntercept z

lemma logSupportingHyperplane_def :
    logSupportingHyperplane = fun z x ↦ logTangentSlope z * x + logTangentIntercept z := by rfl

@[simp, grind =]
lemma logSupportingHyperplane_apply (z x : ℝ) :
    logSupportingHyperplane z x = logTangentSlope z * x + logTangentIntercept z := by rfl

/-- Pointwise minimum envelope $\min_{l} h_{z_l}(x)$ of $M > 0$ supporting hyperplanes to
$\log(1 + x)$ at tangency points $z : \mathrm{Fin}\, M \to \mathbb{R}$. -/
noncomputable def hyperplaneEnvelope {M : ℕ} (hM : 0 < M) (z : Fin M → ℝ) (x : ℝ) : ℝ :=
  Finset.univ.inf' ⟨⟨0, hM⟩, Finset.mem_univ _⟩ (fun l ↦ logSupportingHyperplane (z l) x)

lemma hyperplaneEnvelope_def {M : ℕ} (hM : 0 < M) (z : Fin M → ℝ) :
    hyperplaneEnvelope hM z =
      fun x ↦ Finset.univ.inf' ⟨⟨0, hM⟩, Finset.mem_univ _⟩
        (fun l ↦ logSupportingHyperplane (z l) x) := by rfl

@[simp, grind =]
lemma hyperplaneEnvelope_apply {M : ℕ} (hM : 0 < M) (z : Fin M → ℝ) (x : ℝ) :
    hyperplaneEnvelope hM z x =
      Finset.univ.inf' ⟨⟨0, hM⟩, Finset.mem_univ _⟩
        (fun l ↦ logSupportingHyperplane (z l) x) := by rfl

/-- For any tangency point $z > -1$, the supporting hyperplane takes the normalized form
$(1 + x) / (1 + z) + \log(1 + z) - 1$. -/
theorem logSupportingHyperplane_eq_div_add_log_sub_one {z : ℝ} (hz : -1 < z) (x : ℝ) :
    logSupportingHyperplane z x = (1 + x) / (1 + z) + Real.log (1 + z) - 1 := by
  have hz1 : 1 + z ≠ 0 := by linarith
  simp only [logSupportingHyperplane_apply, logTangentIntercept_apply, logTangentSlope_apply]
  field_simp [hz1]; ring

private lemma logSupportingHyperplane_sub_log_eq_logResidual {z x : ℝ}
    (hz : -1 < z) (hx : -1 < x) :
    logSupportingHyperplane z x - Real.log (1 + x) = logResidual ((1 + x) / (1 + z)) := by
  have hz1 : 0 < 1 + z := by linarith
  have hx1 : 0 < 1 + x := by linarith
  rw [logSupportingHyperplane_eq_div_add_log_sub_one hz]
  unfold logResidual
  rw [Real.log_div (ne_of_gt hx1) (ne_of_gt hz1)]; ring

/-- Each supporting hyperplane agrees with $\log(1 + z)$ at its own tangency point $z > -1$. -/
theorem logSupportingHyperplane_self {z : ℝ} (hz : -1 < z) :
    logSupportingHyperplane z z = Real.log (1 + z) := by
  rw [logSupportingHyperplane_eq_div_add_log_sub_one hz, div_self (by linarith)]; ring

/-- Every supporting hyperplane at $z > -1$ globally majorizes $\log(1 + x)$ on $(-1, \infty)$. -/
theorem log_one_add_le_logSupportingHyperplane {z x : ℝ} (hz : -1 < z) (hx : -1 < x) :
    Real.log (1 + x) ≤ logSupportingHyperplane z x := by
  have hnn := logResidual_nonneg (div_pos (by linarith : 0 < 1 + x) (by linarith : 0 < 1 + z))
  linarith [logSupportingHyperplane_sub_log_eq_logResidual hz hx]

/-- On $(-1, \infty)$, the supporting hyperplane at $z > -1$ equals $\log(1 + x)$ if and only if
$x = z$. -/
theorem logSupportingHyperplane_eq_log_iff {z x : ℝ} (hz : -1 < z) (hx : -1 < x) :
    logSupportingHyperplane z x = Real.log (1 + x) ↔ x = z := by
  have hz1 : 0 < 1 + z := by linarith
  have hx1 : 0 < 1 + x := by linarith
  calc
    logSupportingHyperplane z x = Real.log (1 + x) ↔
        logSupportingHyperplane z x - Real.log (1 + x) = 0 := sub_eq_zero.symm
    _ ↔ logResidual ((1 + x) / (1 + z)) = 0 := by
      rw [logSupportingHyperplane_sub_log_eq_logResidual hz hx]
    _ ↔ (1 + x) / (1 + z) = 1 := logResidual_eq_zero_iff (div_pos hx1 hz1)
    _ ↔ 1 + x = 1 + z := div_eq_one_iff_eq (ne_of_gt hz1)
    _ ↔ x = z := add_left_cancel_iff

/-- When all tangency points satisfy $z_l > -1$, the piecewise-linear envelope majorizes
$\log(1 + x)$ at every $x > -1$. -/
theorem log_one_add_le_hyperplaneEnvelope {M : ℕ} (hM : 0 < M) {z : Fin M → ℝ}
    (hz : ∀ l, -1 < z l) {x : ℝ} (hx : -1 < x) :
    Real.log (1 + x) ≤ hyperplaneEnvelope hM z x := by
  rw [hyperplaneEnvelope_apply]
  exact Finset.le_inf' _ _ fun l _ ↦ log_one_add_le_logSupportingHyperplane (hz l) hx

/-- The envelope is bounded above by each constituent supporting hyperplane. -/
theorem hyperplaneEnvelope_le_logSupportingHyperplane {M : ℕ} (hM : 0 < M)
    (z : Fin M → ℝ) (l : Fin M) (x : ℝ) :
    hyperplaneEnvelope hM z x ≤ logSupportingHyperplane (z l) x := by
  rw [hyperplaneEnvelope_apply]
  exact Finset.inf'_le _ (Finset.mem_univ l)

/-- At every tangency node $z_l$ of a family inside $(-1, \infty)$, the envelope agrees exactly
with $\log(1 + z_l)$. -/
theorem hyperplaneEnvelope_apply_node {M : ℕ} (hM : 0 < M) {z : Fin M → ℝ}
    (hz : ∀ k, -1 < z k) (l : Fin M) :
    hyperplaneEnvelope hM z (z l) = Real.log (1 + z l) :=
  le_antisymm
    ((hyperplaneEnvelope_le_logSupportingHyperplane hM z l (z l)).trans_eq
      (logSupportingHyperplane_self (hz l)))
    (log_one_add_le_hyperplaneEnvelope hM hz (hz l))

/-- On any convex set $s \subseteq \mathbb{R}$, the supporting hyperplane envelope is concave. -/
theorem concaveOn_hyperplaneEnvelope {M : ℕ} (hM : 0 < M) (z : Fin M → ℝ)
    {s : Set ℝ} (hs : Convex ℝ s) :
    ConcaveOn ℝ s (hyperplaneEnvelope hM z) := by
  refine ⟨hs, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  nth_rw 3 [hyperplaneEnvelope_apply]
  refine Finset.le_inf' _ _ fun l _ ↦ ?_
  have hx_le := hyperplaneEnvelope_le_logSupportingHyperplane hM z l x
  have hy_le := hyperplaneEnvelope_le_logSupportingHyperplane hM z l y
  have hlin : a * logSupportingHyperplane (z l) x + b * logSupportingHyperplane (z l) y =
      logSupportingHyperplane (z l) (a * x + b * y) := by
    simp only [logSupportingHyperplane_apply]
    calc
      a * (logTangentSlope (z l) * x + logTangentIntercept (z l)) +
          b * (logTangentSlope (z l) * y + logTangentIntercept (z l)) =
        logTangentSlope (z l) * (a * x + b * y) + (a + b) * logTangentIntercept (z l) := by ring
      _ = logTangentSlope (z l) * (a * x + b * y) + logTangentIntercept (z l) := by
        rw [hab, one_mul]
  linarith [mul_le_mul_of_nonneg_left hx_le ha, mul_le_mul_of_nonneg_left hy_le hb]

/-- When every tangency point satisfies $z_l > -1$, all tangent slopes are strictly positive, so
the supporting hyperplane envelope is strictly increasing on $\mathbb{R}$. -/
theorem strictMono_hyperplaneEnvelope {M : ℕ} (hM : 0 < M) {z : Fin M → ℝ}
    (hz : ∀ l, -1 < z l) :
    StrictMono (hyperplaneEnvelope hM z) := by
  intro x y hxy
  nth_rw 2 [hyperplaneEnvelope_apply]
  refine (Finset.lt_inf'_iff _).mpr fun l _ ↦ ?_
  refine (hyperplaneEnvelope_le_logSupportingHyperplane hM z l x).trans_lt ?_
  simp only [logSupportingHyperplane_apply, logTangentSlope_apply]
  have hslope : 0 < 1 / (1 + z l) := div_pos one_pos (by linarith [hz l])
  linarith [mul_lt_mul_of_pos_left hxy hslope]

private lemma tangency_le_of_le_left {t₁ t₂ x : ℝ} (ht₁ : -1 < t₁) (hle : t₁ ≤ t₂) (ht₂ : t₂ ≤ x) :
    logSupportingHyperplane t₂ x ≤ logSupportingHyperplane t₁ x := by
  have hx : -1 < x := by linarith
  have ht₂_gt : -1 < t₂ := by linarith
  have ht₁1 : 0 < 1 + t₁ := by linarith
  have ht₂1 : 0 < 1 + t₂ := by linarith
  have hdiv_le : (1 + x) / (1 + t₂) ≤ (1 + x) / (1 + t₁) :=
    div_le_div_of_nonneg_left (by linarith) ht₁1 (by linarith)
  have hres : logResidual ((1 + x) / (1 + t₂)) ≤ logResidual ((1 + x) / (1 + t₁)) :=
    strictMonoOn_logResidual_Ici.monotoneOn ((one_le_div ht₂1).mpr (by linarith))
      ((one_le_div ht₁1).mpr (by linarith)) hdiv_le
  linarith [logSupportingHyperplane_sub_log_eq_logResidual ht₁ hx,
    logSupportingHyperplane_sub_log_eq_logResidual ht₂_gt hx]

private lemma tangency_le_of_le_right {x t₁ t₂ : ℝ} (hx : -1 < x) (ht₁ : x ≤ t₁) (hle : t₁ ≤ t₂) :
    logSupportingHyperplane t₁ x ≤ logSupportingHyperplane t₂ x := by
  have ht₁_gt : -1 < t₁ := by linarith
  have ht₂_gt : -1 < t₂ := by linarith
  have hx1 : 0 < 1 + x := by linarith
  have ht₁1 : 0 < 1 + t₁ := by linarith
  have ht₂1 : 0 < 1 + t₂ := by linarith
  have hdiv_le : (1 + x) / (1 + t₂) ≤ (1 + x) / (1 + t₁) :=
    div_le_div_of_nonneg_left hx1.le ht₁1 (by linarith)
  have hres : logResidual ((1 + x) / (1 + t₁)) ≤ logResidual ((1 + x) / (1 + t₂)) :=
    strictAntiOn_logResidual_Ioc.antitoneOn ⟨div_pos hx1 ht₂1, (div_le_one ht₂1).mpr (by linarith)⟩
      ⟨div_pos hx1 ht₁1, (div_le_one ht₁1).mpr (by linarith)⟩ hdiv_le
  linarith [logSupportingHyperplane_sub_log_eq_logResidual ht₁_gt hx,
    logSupportingHyperplane_sub_log_eq_logResidual ht₂_gt hx]

/-- On each subinterval $[z_j, z_{j+1}]$ of a strictly increasing node sequence inside
$(-1, \infty)$, the global supporting hyperplane envelope reduces to the minimum of the two
adjacent supporting hyperplanes at $z_j$ and $z_{j+1}$. -/
theorem hyperplaneEnvelope_eq_min_adjacent {L : ℕ} {z : Fin (L + 1) → ℝ}
    (hz_mono : StrictMono z) (hz₀ : -1 < z 0) (j : Fin L) {x : ℝ}
    (hx : x ∈ Set.Icc (z j.castSucc) (z j.succ)) :
    hyperplaneEnvelope (Nat.succ_pos L) z x =
      min (logSupportingHyperplane (z j.castSucc) x) (logSupportingHyperplane (z j.succ) x) := by
  have hz_gt : ∀ k : Fin (L + 1), -1 < z k := fun k ↦
    lt_of_lt_of_le hz₀ (hz_mono.monotone (Fin.zero_le k))
  have hx_gt : -1 < x := lt_of_lt_of_le (hz_gt j.castSucc) hx.1
  apply le_antisymm
  · exact le_min
      (hyperplaneEnvelope_le_logSupportingHyperplane (Nat.succ_pos L) z j.castSucc x)
      (hyperplaneEnvelope_le_logSupportingHyperplane (Nat.succ_pos L) z j.succ x)
  · rw [hyperplaneEnvelope_apply]
    refine Finset.le_inf' _ _ fun k _ ↦ ?_
    by_cases hkj : (k : ℕ) ≤ j
    · have hk_le : k ≤ j.castSucc := Fin.le_def.mpr (by simpa [Fin.val_castSucc] using hkj)
      exact (min_le_left _ _).trans
        (tangency_le_of_le_left (hz_gt k) (hz_mono.monotone hk_le) hx.1)
    · have hk_ge : j.succ ≤ k := Fin.le_def.mpr (by simp [Fin.val_succ]; omega)
      exact (min_le_right _ _).trans
        (tangency_le_of_le_right hx_gt hx.2 (hz_mono.monotone hk_ge))

end Papers.arxiv_2202_03858
